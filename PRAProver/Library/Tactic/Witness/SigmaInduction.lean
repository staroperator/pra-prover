module

public meta import PRAProver.Library.Tactic.Witness.Compiler
public meta import PRAProver.Library.Tactic.Induction

/-!
# Induction for existential PRA goals

`sigma_induction` proves a goal `∃ w, R x₁ … xₖ w` whose body `R` is quantifier-free. Each case is
proved with ordinary tactics in a bullet that belongs to the tactic. The witness compiler turns
the proof of each case into a numerical function, and a recursion combines these functions into
the witness. The completed proof passes through the PRA checker.

`sigma_induction n` uses primitive recursion on the number `n`. Its two cases are `∃ w, R 0 w` and
`∀ k, (∃ w, R k w) → ∃ w, R (S k) w`. With `using e`, it uses a theorem that a recursion keeps a
predicate `P`: the statement ends in `∀ y₁ … yₖ, P y₁ … yₖ t`, where `t` is a term built from
function parameters of the theorem, and each case is a premise that ends in `P s (W v₁ … vₘ)`,
where `W` is one of those function parameters and `v₁ … vₘ` are the variables of the premise.
`covrec_induction` and `Primrec.Code.fold_induction` are of this form. The tactic reads the goal
as `P`, and `e` is the theorem followed by its other arguments, as for `induction`: for example
`sigma_induction e using Primrec.Code.fold_induction _ (by decide)`. Each case is shown as its
premise with the witness replaced by `∃`, so the case for `onPair` reads
`∀ f g a b, P f a → P g b → ∃ c, P (pair f g) c`. In both forms, `with x y …` names what the
cases introduce, in order. A hypothesis that mentions an induction variable has to be part of the
goal, so introduce it afterwards. The proof of a case may use introductions, existential
eliminations, local `let` and `have`, equality transport, falsity elimination, and theorems whose
witnesses can be compiled.

For a theorem `t`, the tactic names the base and step cases `t.induction.base` and
`t.induction.step`. With `using`, the cases are `t.induction.case0`, `t.induction.case1`, and
so on. A case that needs a separate witness has declarations `.witness` and `.witness_correct`
under its case name. Further inductions in the same proof use `t.induction2`, `t.induction3`,
and so on.
-/

public meta section

namespace PRAProver.Library.Tactic

open Lean Elab Command PRAProver.Surface PRAProver.Surface.Tactic
open PRAProver.Library.Tactic.Construction

/-- Prove an existential goal by compiling witnesses for the induction cases. -/
syntax (name := sigmaInductionTac) "sigma_induction" (ppSpace colGt praExpr:max)+
  (" using " praExpr)? (" with" (ppSpace colGt ident)+)?
  (ppLine colGe "· " ppIndent(colGt praTacticSeq))+ : praTactic

private def complete (result : Except Metavariable.Failure α) : CommandElabM α :=
  match result with
  | .ok value => pure value
  | .error error => throwError "sigma_induction needs resolved arguments: {error}"

private def checked (result : Core.CheckResult α) : CommandElabM α :=
  match result with
  | .ok value => pure value
  | .error error => throwError "sigma_induction: {error.message}"

-- Substitute local definitions so branch tactics can match expressions beneath their binders.
private def inlineTermLets : Core.Term → Core.Term
  | .letE _ value body => (inlineTermLets body).subst0 (inlineTermLets value)
  | .lam n body => .lam n (inlineTermLets body)
  | .app f a => .app (inlineTermLets f) (inlineTermLets a)
  | .primrec b s => .primrec (inlineTermLets b) (inlineTermLets s)
  | .definition n fs => .definition n (fs.map inlineTermLets)
  | term => term

private def inlinePredicateLets : Core.Predicate → Core.Predicate
  | .lam n body => .lam n (inlinePredicateLets body)
  | .app p a => .app (inlinePredicateLets p) (inlineTermLets a)
  | .equal a b => .equal (inlineTermLets a) (inlineTermLets b)
  | .imp a b => .imp (inlinePredicateLets a) (inlinePredicateLets b)
  | .and a b => .and (inlinePredicateLets a) (inlinePredicateLets b)
  | .or a b => .or (inlinePredicateLets a) (inlinePredicateLets b)
  | .all p => .all (inlinePredicateLets p)
  | .ex p => .ex (inlinePredicateLets p)
  | .definition n fs ps => .definition n (fs.map inlineTermLets) (ps.map inlinePredicateLets)
  | predicate => predicate

private def abstractIndex (context : Core.Context) (index : Core.Term)
    (target : Core.Predicate) : CommandElabM Core.Predicate := do
  match index with
  | .bvar i => return target.rename fun j => if j == i then 0 else j + 1
  | .parameter i =>
    let functions := (List.range context.functions.length).map fun j =>
      if j == i then Core.Term.bvar 0 else .parameter j
    let predicates := (List.range context.predicates.length).map Core.Predicate.parameter
    return target.shift.instantiate functions predicates
  | _ => throwError "sigma_induction requires a numerical variable or declaration parameter"

private def existential (depth : Nat) (type : Core.Predicate) : CommandElabM Core.Predicate := do
  let env := CoreEnvironment.getState (← getEnv)
  let .ex motive ← checked (Core.whnfPredicate depth env type) |
    throwError "sigma_induction requires an existential goal with a quantifier-free body"
  return motive

/-- The context of a goal, without unknowns, as the witness compiler needs it. -/
private def compilerContext (goal : Goal) : TacticM Core.Context := do
  return {
    locals := goal.context.locals
    functions := goal.context.functions.take goal.projection.functions
    predicates := goal.context.predicates.take goal.projection.predicates
    proofs := ← goal.context.proofs.mapM fun p =>
      complete (Metavariable.Frontend.completePredicate p) }

-- Give outer values distinct names before introducing the binders of a case.
private def protect (binders : List Name) : TacticM Unit := do
  for name in binders.eraseDups do
    let names := (← getGoal).names
    if names.used.contains name then
      let reserved := { names with locals := binders ++ names.locals }
      Tactic.rename name (reserved.freshName name.toString name)

/-- Compile the base and step witnesses and close the goal by quantifier-free PRA induction. -/
private def builtinSigmaInduction (n k ih : Ident) (base step : TSyntax ``praTacticSeq) :
    TacticM Unit := do
  let index ← complete (Metavariable.Frontend.completeTerm
    (← Tactic.elaborateTerm (← `(praExpr| $n:ident))))
  let goal ← getGoal
  let target := inlinePredicateLets
    (← complete (Metavariable.Frontend.completePredicate goal.target))
  let context ← compilerContext goal
  let family := Core.Predicate.lam n.getId (← abstractIndex context index target)
  let atIndex (value : Core.Term) := Core.betaReducePredicate goal.maxDepth (.app family value)
  let motive ← existential goal.maxDepth (.app family.shift (.bvar 0))
  let signature ← checked (Core.inferPredicate goal.maxDepth goal.environment
    context.pushLocal motive)
  unless signature == ⟨1, .qf⟩ do
    throwError "sigma_induction requires an existential goal with a quantifier-free body"
  let root ← (← read).freshAuxName `induction
  let view := goal.projection
  let baseType := atIndex .zero
  let baseProof ← Tactic.prove (view.decodePredicate baseType) base do
    protect [n.getId.eraseMacroScopes]
    Tactic.refine (← `(praExpr| let $n:ident := 0; ?_))
    Tactic.evalTacticSeq base
  let baseProof ← complete (Metavariable.Frontend.completeProof baseProof)
  let (baseCode, _, baseChecked) ← Witness.Compiler.compileProof
    (root ++ `base) context baseType baseProof
  let previous := Core.betaReducePredicate goal.maxDepth (.app family.shift (.bvar 0))
  let next := Core.Predicate.app family.shift (.app .succ (.bvar 0))
  let stepType := Core.Predicate.all (.lam k.getId (.imp previous next))
  let stepProof ← Tactic.prove (view.decodePredicate stepType) step do
    protect [n.getId.eraseMacroScopes, k.getId.eraseMacroScopes, ih.getId.eraseMacroScopes]
    Tactic.refine (← `(praExpr| fun $k:ident $ih:ident => ?_))
    if n.getId.eraseMacroScopes != k.getId.eraseMacroScopes &&
        n.getId.eraseMacroScopes != ih.getId.eraseMacroScopes then
      Tactic.refine (← `(praExpr| let $n:ident := S $k:ident; ?_))
    Tactic.evalTacticSeq step
  let stepProof ← complete (Metavariable.Frontend.completeProof stepProof)
  let (stepCode, _, stepChecked) ← Witness.Compiler.compileProof
    (root ++ `step) context stepType stepProof
  let code := Core.Term.app (.primrec baseCode stepCode) index
  let previousCode := Core.Term.app (.primrec baseCode.shift stepCode.shift) (.bvar 0)
  let invariant := Core.Predicate.lam k.getId (.app motive previousCode)
  let stepCheck := Core.Proof.impElim
    (.forallElim (.forallElim (shiftProof stepChecked 1 1) (.bvar 0)) previousCode) (.hyp 0)
  let premise := Core.Predicate.app invariant.shift (.bvar 0)
  let conclusion := Core.Predicate.app invariant.shift (.app .succ (.bvar 0))
  let branch := Core.Proof.forallIntro k.getId (.lam k.getId (.imp premise conclusion))
    (.impIntro ih.getId premise stepCheck)
  let proof := Core.Proof.forallElim
    (.impElim (.impElim (.induction invariant) baseChecked) branch) index
  let goalMotive ← existential goal.maxDepth target
  Tactic.close (goal.projection.decodeProof (.existsIntro goalMotive code proof))

/-- The shape of a recursion theorem: the binders of its statement in front of the conclusion,
the index of its predicate parameter, the number of induction variables, and the function
parameters that make up the witness. A binder is `none` for a quantified number, and otherwise a
premise; when the premise is a case, it comes with the function parameter that gives its witness
and the number of binders of the premise. -/
private structure RecursionStatement where
  binders : List (Option (Core.Predicate × Option (Nat × Nat)))
  motiveIndex : Nat
  count : Nat
  witnessFunctions : List Nat

private def termParameters : Core.Term → List Nat
  | .parameter i => [i]
  | .lam _ b => termParameters b
  | .app f a | .primrec f a => termParameters f ++ termParameters a
  | .definition _ fs => fs.flatMap termParameters
  | _ => []

private def predicateSpine : Core.Predicate → Option (Nat × List Core.Term)
  | .parameter i => some (i, [])
  | .app p a => (predicateSpine p).map fun (i, arguments) => (i, arguments ++ [a])
  | _ => none

private def termSpine : Core.Term → Core.Term × List Core.Term
  | .app f a => let (head, arguments) := termSpine f; (head, arguments ++ [a])
  | t => (t, [])

/-- The function parameter that gives the witness of a case: the premise is
`∀ v₁ … vₘ, H₁ → … → P s (W v₁ … vₘ)` with `W` one of `witnessFunctions`, and the quantifiers come
before the hypotheses. Returns the index of `W` and the number of binders of the premise. -/
private def caseWitness (motiveIndex : Nat) (witnessFunctions : List Nat)
    (premise : Core.Predicate) : Option (Nat × Nat) :=
  let rec peel (numbers hypotheses : Nat) : Core.Predicate → Option (Nat × Nat)
    | .all (.lam _ body) => if hypotheses == 0 then peel (numbers + 1) 0 body else none
    | .imp _ result => peel numbers (hypotheses + 1) result
    | conclusion => do
      let (index, arguments) ← predicateSpine conclusion
      unless index == motiveIndex do none
      let witness ← arguments.getLast?
      let (.parameter j, applied) := termSpine witness | none
      unless witnessFunctions.contains j do none
      unless applied == (List.range numbers).reverse.map Core.Term.bvar do none
      some (j, numbers + hypotheses)
  peel 0 0 premise

private def recursionStatement (type : Core.Predicate) : Option RecursionStatement := do
  let rec binders : Core.Predicate → List (Option Core.Predicate) × Core.Predicate
    | .all (.lam _ body) => let (rest, conclusion) := binders body; (none :: rest, conclusion)
    | .imp domain result =>
      let (rest, conclusion) := binders result; (some domain :: rest, conclusion)
    | conclusion => ([], conclusion)
  let (prefixes, conclusion) := binders type
  let (index, arguments) ← predicateSpine conclusion
  let witness ← arguments.getLast?
  let k := arguments.length - 1
  unless k ≤ prefixes.length && (prefixes.drop (prefixes.length - k)).all (·.isNone) &&
      arguments.dropLast == (List.range k).reverse.map Core.Term.bvar do none
  let witnessFunctions := (termParameters witness).eraseDups
  let leading := (prefixes.take (prefixes.length - k)).map fun binder =>
    binder.map fun premise => (premise, caseWitness index witnessFunctions premise)
  some ⟨leading, index, k, witnessFunctions⟩

/-- Replace the conclusion `P s c` of a case by `∃ c, P s c`. -/
private def existentialCase : Core.Predicate → Core.Predicate
  | .all (.lam n body) => .all (.lam n (existentialCase body))
  | .imp domain result => .imp domain (existentialCase result)
  | conclusion =>
    match predicateSpine conclusion with
    | some (index, arguments) =>
      let applied := arguments.dropLast.foldl (fun p a => Core.Predicate.app p a.shift)
        (Core.Predicate.parameter index)
      .ex (.lam `w (.app applied (.bvar 0)))
    | none => conclusion

open Metavariable in
/-- `sigma_induction x₁ … xₖ using rule`: read the goal `∃ w, R x₁ … xₖ w` as the predicate of the
recursion theorem at the head of `rule`, compile a witness for each case from its bullet, and
apply the theorem with these witnesses. -/
private def sigmaInductionUsing (xs : Array (TSyntax `praExpr)) (rule : TSyntax `praExpr)
    (names : List Syntax) (bullets : Array (TSyntax ``praTacticSeq)) : TacticM Unit := do
  let goal ← getGoal
  let (head, arguments) := applicationSpine rule
  let `(praExpr| $name:ident) := head
    | throwErrorAt head "sigma_induction expects the name of a theorem after `using`"
  let some (.theoremE declaration) ← resolveDeclaration? goal.environment name.getId
    | throwErrorAt name "unknown PRA theorem `{name.getId}`"
  let some shape := recursionStatement declaration.type
    | throwErrorAt name "the statement of `{declaration.name}` must end in \
        `∀ y₁ … yₖ, P y₁ … yₖ t` for a predicate parameter `P` and a term `t`"
  unless shape.count == xs.size do
    throwError "`{declaration.name}` is an induction on {shape.count} variable(s); \
      {xs.size} given"
  let cases := shape.binders.filter fun | some (_, some _) => true | _ => false
  unless cases.length == bullets.size do
    throwError "`{declaration.name}` has {cases.length} cases; {bullets.size} bullets are given"
  let indices ← inductionVariables "sigma_induction" xs
  let reduce := Bridge.betaReducePredicate goal.projection goal.maxDepth
  let .ex goalMotive ← headPredicate goal goal.target
    | throwError "sigma_induction expects an existential goal"
  let motive := xs.foldr (fun x p => Predicate.lam (binderName x) p)
    (abstractVariables indices goalMotive)
  let (functions, arguments) ←
    parameterValues declaration shape.motiveIndex shape.witnessFunctions arguments
  let context ← compilerContext goal
  let root ← (← read).freshAuxName `induction
  -- First pass: elaborate the quantified numbers, and compile the witness of each case.
  let instantiate (p : Core.Predicate) (fs : List Metavariable.Term) : Predicate :=
    reduce ((Predicate.ofCore p).instantiate fs [motive])
  let mut type := instantiate (shape.binders.foldr (fun binder p => match binder with
      | none => .all (.lam .anonymous p)
      | some (premise, none) => .imp premise p
      | some (premise, some _) => .imp (existentialCase premise) p)
    .true) functions
  let mut arguments := arguments
  let mut numbers : List Metavariable.Term := []
  let mut supplied : List (TSyntax `praExpr) := []
  let mut witnesses : List (Nat × Metavariable.Term) := []
  let mut checks : List Metavariable.Proof := []
  let mut names := names
  let mut caseIndex := 0
  for binder in shape.binders do
    match binder, type with
    | none, .all predicate =>
      let argument :: rest := arguments
        | throwError "`{declaration.name}` needs a value for a quantified number before its \
            cases"
      arguments := rest
      let value ← Tactic.elaborateTerm argument
      numbers := numbers ++ [value]
      type := reduce (.app predicate value)
    | some (_, none), .imp _ result =>
      let argument :: rest := arguments
        | throwError "`{declaration.name}` has a premise that is no case of the recursion; \
            supply it after the theorem"
      arguments := rest
      supplied := supplied ++ [argument]
      type := result
    | some (_, some (function, introduced)), .imp domain result =>
      let bullet := bullets[caseIndex]!
      let caseNames := names.take introduced
      names := names.drop introduced
      let proof ← Tactic.prove domain bullet do
        protect (caseNames.map (·.getId.eraseMacroScopes))
        introduceNames caseNames.toArray
        Tactic.evalTacticSeq bullet
      let coreType ← complete (Metavariable.Frontend.completePredicate domain)
      let coreProof ← complete (Metavariable.Frontend.completeProof proof)
      let (code, _, checked) ← Witness.Compiler.compileProof
        (root ++ .mkSimple s!"case{caseIndex}") context coreType coreProof
      witnesses := witnesses ++ [(function, goal.projection.decodeTerm code)]
      checks := checks ++ [goal.projection.decodeProof checked]
      caseIndex := caseIndex + 1
      type := result
    | _, _ => throwError "sigma_induction could not read the statement of `{declaration.name}`"
  if let argument :: _ := arguments then
    throwErrorAt argument "`{declaration.name}` takes no further argument"
  if let name :: _ := names then
    throwErrorAt name "the cases of this induction introduce no further name"
  -- Second pass: apply the theorem with the compiled witnesses.
  let functions := functions.zipIdx.map fun ((value : Metavariable.Term), (i : Nat)) =>
    match witnesses.find? (fun (j, _) => j == i) with
    | some (_, code) => code
    | none => value
  type := instantiate declaration.type functions
  let mut proof : Proof := .theoremE declaration.name functions [motive]
  let numbers0 := numbers
  for binder in shape.binders do
    match binder, type with
    | none, .all predicate =>
      let value :: rest := numbers | throwError "sigma_induction lost a number"
      numbers := rest
      proof := .forallElim proof value
      type := reduce (.app predicate value)
    | some (_, none), .imp domain result =>
      let argument :: rest := supplied | throwError "sigma_induction lost a premise"
      supplied := rest
      -- The premise is the goal of the argument, so a tactic block can prove it.
      proof := .impElim proof (← Tactic.prove domain argument (Tactic.refine argument))
      type := result
    | some (_, some _), .imp _ result =>
      let checked :: rest := checks | throwError "sigma_induction lost a case"
      checks := rest
      proof := .impElim proof checked
      type := result
    | _, _ => throwError "sigma_induction could not read the statement of `{declaration.name}`"
  for x in indices do proof := .forallElim proof x
  -- The witness is the last argument of the conclusion at the given numbers and variables.
  let mut conclusion := (Predicate.ofCore declaration.type).instantiate functions []
  let mut values := numbers0
  for binder in shape.binders do
    match binder, conclusion with
    | none, .all (.lam _ body) =>
      let value :: rest := values | throwError "sigma_induction lost a number"
      values := rest
      conclusion := body.subst0 value
    | some _, .imp _ result => conclusion := result
    | _, _ => throwError "sigma_induction could not read the statement of `{declaration.name}`"
  for x in indices do
    let .all (.lam _ body) := conclusion
      | throwError "sigma_induction could not read the statement of `{declaration.name}`"
    conclusion := body.subst0 x
  let .app _ witness := conclusion
    | throwError "sigma_induction could not read the statement of `{declaration.name}`"
  Tactic.close (.existsIntro goalMotive witness proof)

/-- Elaborate `sigma_induction x₁ … xₖ (using e)? (with …)?` followed by one bullet per case. -/
@[pra_tactic sigmaInductionTac]
def evalSigmaInduction : Tactic := fun stx => do
  let targets : Array (TSyntax `praExpr) := stx[1].getArgs.map (⟨·⟩)
  let names := stx[3][1].getArgs.toList
  let bullets : Array (TSyntax ``praTacticSeq) := stx[4].getArgs.map (⟨·[1]⟩)
  if stx[2].isNone then
    let #[n] := targets | throwError "sigma_induction without `using` takes one number"
    let `(praExpr| $n:ident) := n | throwErrorAt n "sigma_induction expects a variable"
    let #[base, step] := bullets
      | throwError "sigma_induction without `using` has two cases; {bullets.size} bullets given"
    let k := (names[0]?.map (⟨·⟩)).getD (mkIdent `k)
    let ih := (names[1]?.map (⟨·⟩)).getD (mkIdent `ih)
    if let name :: _ := names.drop 2 then
      throwErrorAt name "the cases of this induction introduce no further name"
    builtinSigmaInduction n k ih base step
  else
    sigmaInductionUsing targets ⟨stx[2][1]⟩ names bullets

end PRAProver.Library.Tactic
