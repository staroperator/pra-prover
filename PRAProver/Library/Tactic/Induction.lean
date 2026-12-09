module

public meta import PRAProver.Library.Tactic.Logic

/-!
# Induction and local reasoning in PRA

Tactics for induction, local definitions, and goal conversion in the PRA language:

- `induction x₁ … xₖ (using e)? (with …)?` proves the goal by induction on `x₁ … xₖ`, with the
  built-in rule or with the induction theorem `e`.
- `have h : P := proof` and `have h := proof` bind a local proof `h` for the remaining goal.
- `let x := value` and `let x : T := value` define a local number, function, predicate, or proof.
  `let _ := value` and `let _ : T := value` check the value with an anonymous binder.
- `change P` replaces the goal target with a definitionally equal formula `P`.

`induction n` proves a goal about the number `n` with the built-in induction rule. It leaves two
goals, one for `0` and one for a successor, and the goal must be quantifier-free (`QFProp`). Any
other kind of induction is a theorem that proves `∀ y₁ … yₖ, P y₁ … yₖ` for every predicate `P`,
and `induction x₁ … xₖ using e` applies such a theorem with the current goal as `P`. Here `e` is
the theorem followed by its other arguments, as in
`induction A d using inductionWithDepth_of_bool _ L (by decide)`, and every premise that `e`
leaves out becomes a goal. In both forms, `with x y …` names the variables and hypotheses that
the new goals introduce, in order: `induction n with k ih` names the predecessor `k` and the
induction hypothesis `ih` of the successor goal. A hypothesis that mentions an induction variable
has to be part of the goal when `induction` is called, so introduce it afterwards.
-/

public meta section

namespace PRAProver.Library.Tactic

open Lean Elab PRAProver.Surface PRAProver.Surface.Tactic

/-- Apply numerical induction, or a specified induction theorem, to the given terms. -/
syntax (name := inductionTac) "induction" (ppSpace colGt praExpr:max)+ (" using " praExpr)?
  (" with" (ppSpace colGt ident)+)? : praTactic
/-- Add a local hypothesis with the given type and proof. -/
syntax (name := haveTypedTac) "have " ident " : " praExpr " := " praExpr : praTactic
/-- Add a local hypothesis with its type inferred from the proof. -/
syntax (name := haveTac) "have " ident " := " praExpr : praTactic
/-- Add a local definition with the given type. -/
syntax (name := letTypedTac) "let " ident " : " praExpr " := " praExpr : praTactic
/-- Add a local definition with its type inferred from the value. -/
syntax (name := letTac) "let " ident " := " praExpr : praTactic
/-- Add an unnamed local definition with the given type. -/
syntax (name := letAnonymousTypedTac) "let " "_" " : " praExpr " := " praExpr : praTactic
/-- Add an unnamed local definition with an inferred type. -/
syntax (name := letAnonymousTac) "let " "_" " := " praExpr : praTactic
/-- Replace the goal with a definitionally equal formula. -/
syntax (name := changeTac) "change " praExpr : praTactic

/-- Elaborate local bindings and conversion into PRA proof refinements. -/
@[pra_tactic haveTypedTac,
  pra_tactic haveTac, pra_tactic letTypedTac, pra_tactic letTac,
  pra_tactic letAnonymousTypedTac, pra_tactic letAnonymousTac, pra_tactic changeTac]
def evalLocal : Tactic := fun stx => do
  match stx with
  | `(praTactic| have $h:ident : $p:praExpr := $proof:praExpr) =>
    Tactic.refine (← `(praExpr| let $h:ident : $p := $proof; ?_))
  | `(praTactic| have $h:ident := $proof:praExpr) =>
    Tactic.refine (← `(praExpr| let $h:ident := $proof; ?_))
  | `(praTactic| let $id:ident : $type:praExpr := $value:praExpr) =>
    Tactic.refine (← `(praExpr| let $id:ident : $type := $value; ?_))
  | `(praTactic| let $id:ident := $value:praExpr) =>
    Tactic.refine (← `(praExpr| let $id:ident := $value; ?_))
  | `(praTactic| let _ : $type:praExpr := $value:praExpr) =>
    let id := mkIdentFrom stx .anonymous
    Tactic.refine (← `(praExpr| let $id:ident : $type := $value; ?_))
  | `(praTactic| let _ := $value:praExpr) =>
    let id := mkIdentFrom stx .anonymous
    Tactic.refine (← `(praExpr| let $id:ident := $value; ?_))
  | `(praTactic| change $p:praExpr) =>
    Tactic.refine (← `(praExpr| (?_ : $p)))
  | _ => throwUnsupportedSyntax

/-- Split an application into its head and its arguments. -/
partial def applicationSpine (stx : TSyntax `praExpr) :
    TSyntax `praExpr × List (TSyntax `praExpr) :=
  match stx with
  | `(praExpr| $f:praExpr $a:praExpr) =>
    let (head, arguments) := applicationSpine f
    (head, arguments ++ [a])
  | _ => (stx, [])

/-- Read the statement of an induction theorem: the binders in front of the conclusion, the
index of the predicate parameter that the conclusion applies, and the number of variables it is
applied to. A binder is `none` for a quantified number and `some n` for a premise, where `n` is
the number of variables and hypotheses that the premise introduces when it is a case of the
induction, and `0` for any other premise. The conclusion must apply the predicate to exactly the
last quantified variables, in order. -/
private def inductionStatement (type : Core.Predicate) : Option (List (Option Nat) × Nat × Nat) :=
  let rec binders : Core.Predicate → List (Option Core.Predicate) × Core.Predicate
    | .all (.lam _ body) => let (rest, conclusion) := binders body; (none :: rest, conclusion)
    | .imp domain result =>
      let (rest, conclusion) := binders result; (some domain :: rest, conclusion)
    | conclusion => ([], conclusion)
  let rec spine : Core.Predicate → Option (Nat × List Core.Term)
    | .parameter i => some (i, [])
    | .app p a => (spine p).map fun (i, arguments) => (i, arguments ++ [a])
    | _ => none
  let (prefixes, conclusion) := binders type
  match spine conclusion with
  | some (index, arguments) =>
    let k := arguments.length
    if k ≤ prefixes.length && (prefixes.drop (prefixes.length - k)).all (·.isNone) &&
        arguments == (List.range k).reverse.map Core.Term.bvar then
      let introduced (premise : Core.Predicate) : Nat :=
        let (inner, result) := binders premise
        if (spine result).any (·.1 == index) then inner.length else 0
      some ((prefixes.take (prefixes.length - k)).map (·.map introduced), index, k)
    else none
  | none => none

open Metavariable in
/-- Whether `p` mentions one of `variables`, each a local number or a numerical declaration
parameter. -/
def mentionsVariable (variables : List Metavariable.Term) (p : Predicate) : Bool :=
  let marker := (predicateMetas p).1.foldl max 0 + 1
  let marked := p.transform
    (fun depth i =>
      if depth ≤ i && variables.contains (.bvar (i - depth)) then .mvar marker else .bvar i)
    (fun _ i => if variables.contains (.parameter i) then .mvar marker else .parameter i)
    (fun _ i => .parameter i)
  (predicateMetas marked).1.contains marker

open Metavariable in
/-- Elaborate the induction variables `xs`: distinct numbers, each introduced or a declaration
parameter, which no hypothesis mentions. -/
def inductionVariables (tactic : String) (xs : Array (TSyntax `praExpr)) :
    TacticM (List Metavariable.Term) := do
  let goal ← getGoal
  let mut indices : List Metavariable.Term := []
  for x in xs do
    let value ← Tactic.elaborateTerm x
    unless value matches .bvar _ | .parameter _ do
      throwErrorAt x "{tactic} with `using` expects variables"
    if indices.contains value then throwErrorAt x "induction variables must be distinct"
    indices := indices ++ [value]
  for (type, h) in goal.context.proofs.zip goal.names.proofs do
    if mentionsVariable indices type then
      throwError "the hypothesis `{h}` mentions an induction variable; introduce it after \
        `{tactic}`, so that it is part of the goal"
  return indices

open Metavariable in
/-- Abstract `variables` in `p`. The result is meant to be put under one binder per variable,
with the last variable as the innermost binder. -/
def abstractVariables (variables : List Metavariable.Term) (p : Predicate) : Predicate :=
  let count := variables.length
  p.transform (fun depth i =>
      if i < depth then .bvar i
      else match variables.idxOf? (.bvar (i - depth)) with
        | some position => .bvar (depth + (count - 1 - position))
        | none => .bvar (i + count))
    (fun depth i => match variables.idxOf? (.parameter i) with
      | some position => .bvar (depth + (count - 1 - position))
      | none => .parameter i)
    (fun _ i => .parameter i)

/-- The binder name that an induction variable gives to the predicate. -/
def binderName (x : TSyntax `praExpr) : Name :=
  if x.raw.isIdent then x.raw.getId.eraseMacroScopes else .anonymous

open Metavariable in
/-- Values for the function parameters of an induction theorem, taken in order from
`arguments`. Implicit parameters are inferred, and the parameters at the positions `skip` are
left as `0`, for the caller to fill. The theorem must have the single predicate parameter at
`motiveIndex`. Returns the values and the arguments left over. -/
def parameterValues (declaration : Core.TheoremDefinition) (motiveIndex : Nat) (skip : List Nat)
    (arguments : List (TSyntax `praExpr)) :
    TacticM (List Metavariable.Term × List (TSyntax `praExpr)) := do
  let mut arguments := arguments
  let mut functions : List Metavariable.Term := []
  let mut predicateIndex := 0
  for parameter in declaration.parameters do
    match parameter with
    | .function binder arity =>
      let value ← if skip.contains functions.length then pure .zero
        else if binder.isImplicit then Tactic.elaborateTerm (← `(praExpr| _)) arity
        else match arguments with
          | argument :: rest => arguments := rest; Tactic.elaborateTerm argument arity
          | [] => throwError "`{declaration.name}` needs a value for `{binder.name}`"
      functions := functions ++ [value]
    | .predicate binder _ =>
      unless predicateIndex == motiveIndex do
        throwError "`{declaration.name}` has a second predicate parameter `{binder.name}`; \
          apply the theorem with `apply`"
      predicateIndex := predicateIndex + 1
  return (functions, arguments)

open Metavariable in
/-- Apply the induction theorem at the head of `rule` to the goal, read as a predicate of the
variables `xs`. The other declaration parameters and the leading quantified numbers and premises
of the theorem take the arguments of `rule` in order; the premises left over become the new
goals. The result lists, for each new goal, the number of variables and hypotheses that it
introduces as a case of the induction. -/
private def inductionUsing (xs : Array (TSyntax `praExpr)) (rule : TSyntax `praExpr) :
    TacticM (List Nat) := do
  let goal ← getGoal
  let (head, arguments) := applicationSpine rule
  let `(praExpr| $name:ident) := head
    | throwErrorAt head "induction expects the name of a theorem after `using`"
  let some (.theoremE declaration) ← resolveDeclaration? goal.environment name.getId
    | throwErrorAt name "unknown PRA theorem `{name.getId}`"
  let some (binders, motiveIndex, count) := inductionStatement declaration.type
    | throwErrorAt name "the statement of `{declaration.name}` must end in \
        `∀ y₁ … yₖ, P y₁ … yₖ` for a predicate parameter `P`"
  unless count == xs.size do
    throwError "`{declaration.name}` is an induction on {count} variable(s); {xs.size} given"
  let indices ← inductionVariables "induction" xs
  let motive := xs.foldr (fun x p => Predicate.lam (binderName x) p)
    (abstractVariables indices (Bridge.betaReducePredicate goal.projection goal.maxDepth
      goal.target))
  let (functions, arguments) ← parameterValues declaration motiveIndex [] arguments
  let mut arguments := arguments
  let reduce := Bridge.betaReducePredicate goal.projection goal.maxDepth
  let mut type := reduce ((Predicate.ofCore declaration.type).instantiate functions [motive])
  let mut proof : Proof := .theoremE declaration.name functions [motive]
  let mut premises : List Predicate := []
  let mut cases : List Nat := []
  for premise in binders do
    match premise, type with
    | none, .all predicate =>
      let argument :: rest := arguments
        | throwError "`{declaration.name}` needs a value for a quantified number before its \
            remaining premises"
      arguments := rest
      let value ← Tactic.elaborateTerm argument
      proof := .forallElim proof value
      type := reduce (.app predicate value)
    | some introduced, .imp domain result =>
      match arguments with
      | argument :: rest =>
        arguments := rest
        -- The premise is the goal of the argument, so a tactic block or a lambda can prove it.
        proof := .impElim proof (← Tactic.prove domain argument (Tactic.refine argument))
      | [] =>
        premises := premises ++ [domain]
        cases := cases ++ [introduced]
      type := result
    | _, _ => throwError "induction could not read the statement of `{declaration.name}`"
  if let argument :: _ := arguments then
    throwErrorAt argument "`{declaration.name}` takes no further argument"
  -- Inside the binders of the new goals, premise `m` of `n` is the hypothesis `n - 1 - m`.
  let n := premises.length
  let mut step := proof.shift 0 n
  for m in [:n] do step := .impElim step (.hyp (n - 1 - m))
  for x in indices do step := .forallElim step x
  let rule := premises.foldr (fun premise p => Proof.impIntro `h premise p) step
  Tactic.applyProof rule premises
  return cases

/-- Apply the built-in rule `induction` to the number `n`. The case for `0` introduces nothing;
the successor case introduces its variable and the induction hypothesis. -/
private def builtinInduction (targets : Array (TSyntax `praExpr)) : TacticM (List Nat) := do
  let #[n] := targets
    | throwError "induction without `using` takes one number"
  Tactic.refine (← `(praExpr| _root_.induction ?_ ?_ $n))
  return [0, 2]

/-- Introduce `names` in the first goal, attaching editor information to each name. -/
def introduceNames (names : Array Syntax) : TacticM Unit := do
  if names.isEmpty then return
  let binders ← names.mapM fun x => do
    let binder ← `(praFunBinder| $(⟨x⟩):ident)
    pure (⟨binder.raw.setInfo x.getHeadInfo⟩ : TSyntax `praFunBinder)
  Tactic.refine (← `(praExpr| fun $binders:praFunBinder* => ?_))

/-- Elaborate `induction x₁ … xₖ (using e)? (with …)?`. The principle is applied first and leaves
its cases as goals; the names after `with` then go, in order, to what the cases introduce. -/
@[pra_tactic inductionTac]
def evalInduction : Tactic := fun stx => do
  let targets : Array (TSyntax `praExpr) := stx[1].getArgs.map (⟨·⟩)
  let rest := (← get).drop 1
  set [← mainGoal]
  let cases ← if stx[2].isNone then builtinInduction targets
    else inductionUsing targets ⟨stx[2][1]⟩
  let goals ← get
  unless goals.length == cases.length do throwError "induction lost a case"
  let mut names := stx[3][1].getArgs.toList
  let mut result := []
  for (goal, introduced) in goals.zip cases do
    set [goal]
    introduceNames (names.take introduced).toArray
    names := names.drop introduced
    result := result ++ (← get)
  if let name :: _ := names then
    throwErrorAt name "the cases of this induction introduce no further name"
  set (result ++ rest)

end PRAProver.Library.Tactic
