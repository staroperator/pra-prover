module

public meta import PRAProver.Library.Tactic.Logic

/-!
# Equality and equivalence rewriting in PRA proofs

`rw [h₁, ← h₂]` rewrites the goal using numerical equalities and equivalences, then tries
beta-only reflexivity.
Universally quantified rules are instantiated from the first matching numerical subterm.
Equality-rule matching contracts lambda applications and ignores binder names. Definitions, lets,
recursor equations, and eta expansion keep their explicit form during matching. Each rule replaces
all occurrences of that instance, including occurrences beneath binders.
An instance must be expressible in the current goal context; introduce a bound variable before
using a rule whose instance depends on it. `rw [h] at hp` replaces `hp` with its rewritten
version, preserving its name and position in the context.

A rule that proves an equivalence `A ↔ B` replaces the formula `A` by `B`. The rule is
instantiated from the first matching subformula, searching from the outside in, and every
occurrence of that instance is replaced. The search and the replacement pass through
implications, conjunctions, disjunctions, and quantifiers, which covers negations and
equivalences as well. Formulas inside the arguments of a defined predicate stay as written;
unfold the definition to rewrite there. As with an equality, the instance must be expressible in
the current goal context.

A definition name in `rw [f]` unfolds the first matching application and its other occurrences.
Function and predicate parameters come from that application. Lambda applications and exposed head
lets are reduced; other definitions and primitive recursion expressions stay available for later
rules. Local names take precedence over global definitions. Definition unfolding proceeds forward;
use an equality lemma for reverse rewriting.

`unfold f g` opens every occurrence of `f`, then every occurrence of `g`, in the goal.
Use `unfold f at hp` to open a definition in a hypothesis. The tactic leaves the resulting
goal open, even when reflexivity would prove it.

- `rewrite` handles one rule. For an equality it constructs a unary predicate describing the
  replaced occurrences and refines the goal with equality substitution. For an equivalence it
  proves that the goal is equivalent to the rewritten goal and refines the goal with that proof.
- `evalRewrite` implements the syntax, rule ordering, and final reflexivity attempt.

Matching and motive construction operate on PRA expressions. The resulting proof uses checked
equality substitution and the PRA library's symmetry theorem. An equivalence reaches the whole
formula through the congruence theorems of `Library.Logic`: `imp_congr`, `and_congr`,
`or_congr`, `forall_congr`, and `exists_congr`, with `iff_refl` for the parts that stay the same
and `iff_symm` for a rule used from right to left. For a numerical definition instance
in scope, `rw` proves its defining equation by reflexivity. Predicates, partial applications, and
instances depending on an enclosing binder use a change of type, as does `unfold`.
-/

public meta section

namespace PRAProver.Library.Tactic

open Lean Elab PRAProver.Surface PRAProver.Surface.Tactic

open Metavariable hiding Term

declare_syntax_cat praRewriteRule

syntax praExpr : praRewriteRule
syntax "← " praExpr : praRewriteRule
syntax (name := rwTac) "rw" " [" praRewriteRule,+ "]" (" at " ident)? : praTactic
syntax (name := unfoldTac) "unfold " (ppSpace colGt ident)+ (" at " ident)? : praTactic

private def matchingTerm : Metavariable.Term → Metavariable.Term
  | .lam _ body => .lam .anonymous (matchingTerm body)
  | .app f a => .app (matchingTerm f) (matchingTerm a)
  | .letE _ a b => .letE .anonymous (matchingTerm a) (matchingTerm b)
  | .primrec b s => .primrec (matchingTerm b) (matchingTerm s)
  | .definition n fs => .definition n (fs.map matchingTerm)
  | t => t

private def betaEqual (goal : Goal) (a b : Metavariable.Term) : Bool :=
  matchingTerm (Bridge.betaReduceTerm goal.projection goal.maxDepth a) ==
    matchingTerm (Bridge.betaReduceTerm goal.projection goal.maxDepth b)

-- Two applications with distinct rigid heads cannot become equal by beta reduction alone.
-- Terms headed by lambdas, lets, recursors, or metavariables return `none` and stay as candidates.
private def fixedHead : Metavariable.Term → Option Metavariable.Term
  | .app f _ => fixedHead f
  | .definition n _ => some (.definition n [])
  | .parameter i => some (.parameter i)
  | .zero => some .zero
  | .succ => some .succ
  | _ => none

-- A proof argument can determine an omitted term by conversion. Elaborating the rule against a
-- candidate can then choose that candidate's spelling for the term.
private def hasOnlyTermArguments : Metavariable.Proof → Bool
  | .theoremE .. | .hyp _ => true
  | .forallElim proof _ => hasOnlyTermArguments proof
  | _ => false

-- The pattern's only unknowns stand for quantified numbers. Substituting a number preserves
-- application nodes, so each fixed argument must already agree with the candidate.
private def matchesFixedArguments : Metavariable.Term → Metavariable.Term → Bool
  | .app f x, .app g y => matchesFixedArguments f g && matchesFixedArguments x y
  | pattern, candidate =>
    if pattern.isComplete then pattern == candidate
    else
      -- Filling a numerical argument cannot change the function applied to it.
      match fixedHead pattern, fixedHead candidate with
      | some a, some b => a == b
      | _, _ => true

private def lowerTerm (count : Nat) (t : Metavariable.Term) : Option Metavariable.Term := do
  let marker := (termMetas t).foldl max 0 + 1
  let result := t.transform (fun depth i =>
    if i < depth then .bvar i
    else if i < depth + count then .mvar marker else .bvar (i - count))
    (fun _ i => .parameter i)
  if (termMetas result).contains marker then none else some result

private def termCandidates (depth : Nat) (t : Metavariable.Term) : List Metavariable.Term :=
  (lowerTerm depth t).toList ++ match t with
  | .lam _ body => termCandidates (depth + 1) body
  | .app f a => termCandidates depth f ++ termCandidates depth a
  | .letE _ a b => termCandidates depth a ++ termCandidates (depth + 1) b
  | .primrec b s => termCandidates depth b ++ termCandidates depth s
  | .definition _ fs => fs.flatMap (termCandidates depth)
  | _ => []

private def predicateCandidates (depth : Nat) : Predicate → List Metavariable.Term
  | .equal a b => termCandidates depth a ++ termCandidates depth b
  | .imp a b | .and a b | .or a b | .letPredicate _ a b =>
    predicateCandidates depth a ++ predicateCandidates depth b
  | .all p | .ex p => predicateCandidates depth p
  | .lam _ p => predicateCandidates (depth + 1) p
  | .app p a | .letTerm _ a p => predicateCandidates depth p ++ termCandidates depth a
  | .definition _ fs ps =>
    fs.flatMap (termCandidates depth) ++ ps.flatMap (predicateCandidates depth)
  | _ => []

private def abstractTerm (source : Metavariable.Term) (depth : Nat)
    (t : Metavariable.Term) : Metavariable.Term :=
  if matchingTerm t == matchingTerm (source.shift depth) then .bvar depth else match t with
  | .bvar i => .bvar (if i < depth then i else i + 1)
  | .lam n b => .lam n (abstractTerm source (depth + 1) b)
  | .app f a => .app (abstractTerm source depth f) (abstractTerm source depth a)
  | .letE n a b => .letE n (abstractTerm source depth a) (abstractTerm source (depth + 1) b)
  | .primrec b s => .primrec (abstractTerm source depth b) (abstractTerm source depth s)
  | .definition n fs => .definition n (fs.map (abstractTerm source depth))
  | other => other

private def abstractPredicate (source : Metavariable.Term) (depth : Nat) : Predicate → Predicate
  | .equal a b => .equal (abstractTerm source depth a) (abstractTerm source depth b)
  | .imp a b => .imp (abstractPredicate source depth a) (abstractPredicate source depth b)
  | .and a b => .and (abstractPredicate source depth a) (abstractPredicate source depth b)
  | .or a b => .or (abstractPredicate source depth a) (abstractPredicate source depth b)
  | .all p => .all (abstractPredicate source depth p)
  | .ex p => .ex (abstractPredicate source depth p)
  | .lam n p => .lam n (abstractPredicate source (depth + 1) p)
  | .app p a => .app (abstractPredicate source depth p) (abstractTerm source depth a)
  | .letTerm n a p => .letTerm n (abstractTerm source depth a) (abstractPredicate source depth p)
  | .letPredicate n a b =>
    .letPredicate n (abstractPredicate source depth a) (abstractPredicate source depth b)
  | .definition n fs ps => .definition n (fs.map (abstractTerm source depth))
      (ps.map (abstractPredicate source depth))
  | other => other

private def symmetry (x y : Metavariable.Term) (p : Metavariable.Proof) : Metavariable.Proof :=
  .impElim (.forallElim (.forallElim (.theoremE `eq_symm [] []) x) y) p

private def applyEquality (goal : Goal) (target : Predicate) (candidate source destination :
    Metavariable.Term) (equality : Metavariable.Proof) (location : Option (TSyntax `ident)) :
    TacticM Unit := do
  let body := abstractPredicate candidate 0 target
  if body == target.shift then throwError "rw found no occurrence"
  let motive : Predicate := .lam (goal.names.freshName "rw") body
  let transport (x y : Metavariable.Term) (p : Metavariable.Proof) : Metavariable.Proof :=
    .impElim (.forallElim (.forallElim (.eqSubst motive) x) y) p
  let result := Bridge.betaReducePredicate goal.projection goal.maxDepth (.app motive destination)
  match location with
  | none =>
    Tactic.applyProof (transport destination source (symmetry source destination equality)) [result]
  | some h =>
    let (hypothesis, _) ← Tactic.elaborateProof (← `(praExpr| $h:ident))
    let .hyp index := hypothesis | throwErrorAt h "expected a local proof hypothesis"
    Tactic.replaceHypothesis index result (.impElim (transport source destination equality) hypothesis) h

private def matchingPredicate : Predicate → Predicate
  | .equal a b => .equal (matchingTerm a) (matchingTerm b)
  | .imp a b => .imp (matchingPredicate a) (matchingPredicate b)
  | .and a b => .and (matchingPredicate a) (matchingPredicate b)
  | .or a b => .or (matchingPredicate a) (matchingPredicate b)
  | .all p => .all (matchingPredicate p)
  | .ex p => .ex (matchingPredicate p)
  | .lam _ p => .lam .anonymous (matchingPredicate p)
  | .app p a => .app (matchingPredicate p) (matchingTerm a)
  | .letTerm _ a p => .letTerm .anonymous (matchingTerm a) (matchingPredicate p)
  | .letPredicate _ p q => .letPredicate .anonymous (matchingPredicate p) (matchingPredicate q)
  | .definition n fs ps => .definition n (fs.map matchingTerm) (ps.map matchingPredicate)
  | p => p

private def iff (a b : Predicate) : Predicate :=
  .and (.imp a b) (.imp b a)

-- The outermost connective, defined name, or parameter of a formula. Two formulas with distinct
-- heads cannot become equal by beta reduction alone. Formulas headed by lambdas, lets, or
-- metavariables return `none` and stay as candidates.
private def fixedFormulaHead : Predicate → Option Predicate
  | .app p _ => fixedFormulaHead p
  | .definition n _ _ => some (.definition n [] [])
  | .parameter i => some (.parameter i)
  | .false => some .false
  | .true => some .true
  | .equal _ _ => some (.equal .zero .zero)
  | .imp _ _ => some (.imp .true .true)
  | .and _ _ => some (.and .true .true)
  | .or _ _ => some (.or .true .true)
  | .all _ => some (.all .true)
  | .ex _ => some (.ex .true)
  | _ => none

private def lowerPredicate (count : Nat) (p : Predicate) : Option Predicate := do
  let marker := (predicateMetas p).1.foldl max 0 + 1
  let result := p.transform (fun depth i =>
    if i < depth then .bvar i
    else if i < depth + count then .mvar marker else .bvar (i - count))
    (fun _ i => .parameter i) (fun _ i => .parameter i)
  if (predicateMetas result).1.contains marker then none else some result

-- The subformulas that an equivalence can replace, from the outside in: the formula itself and
-- the parts reached through implications, conjunctions, disjunctions, and quantifiers. A part
-- that mentions a variable bound on the way is left out.
private def formulaCandidates (depth : Nat) (p : Predicate) : List Predicate :=
  (lowerPredicate depth p).toList ++ match p with
  | .imp a b | .and a b | .or a b => formulaCandidates depth a ++ formulaCandidates depth b
  | .all (.lam _ body) | .ex (.lam _ body) => formulaCandidates (depth + 1) body
  | _ => []

private def congruence (theoremName : Name) (make : Predicate → Predicate → Predicate)
    (a b : Predicate) : Option (Predicate × Metavariable.Proof) →
    Option (Predicate × Metavariable.Proof) → Option (Predicate × Metavariable.Proof)
  | none, none => none
  | left, right =>
    let (a', proofA) := left.getD (a, .theoremE `iff_refl [] [a])
    let (b', proofB) := right.getD (b, .theoremE `iff_refl [] [b])
    some (make a' b',
      .impElim (.impElim (.theoremE theoremName [] [a, b, a', b']) proofA) proofB)

private def quantifierCongruence (theoremName : Name) (make : Predicate → Predicate)
    (n : Core.BinderInfo) (body : Predicate) :
    Predicate × Metavariable.Proof → Predicate × Metavariable.Proof
  | (body', proof) =>
    (make (.lam n body'), .impElim (.theoremE theoremName [] [.lam n body, .lam n body'])
      (.forallIntro n.name (.lam n (iff body body')) proof))

-- Replace `source` by `destination` in a formula beneath `depth` binders. The result is the new
-- formula with a proof that the original formula is equivalent to it, built from `equivalence`,
-- a proof of `source ↔ destination`, and the congruence theorems of `Library.Logic`. A formula
-- without an occurrence gives `none`.
private def replaceFormula (source destination : Predicate) (equivalence : Metavariable.Proof)
    (depth : Nat) (p : Predicate) : Option (Predicate × Metavariable.Proof) :=
  if matchingPredicate p == matchingPredicate (source.shift depth) then
    some (destination.shift depth, equivalence.shift depth 0)
  else match p with
  | .imp a b => congruence `imp_congr .imp a b
      (replaceFormula source destination equivalence depth a)
      (replaceFormula source destination equivalence depth b)
  | .and a b => congruence `and_congr .and a b
      (replaceFormula source destination equivalence depth a)
      (replaceFormula source destination equivalence depth b)
  | .or a b => congruence `or_congr .or a b
      (replaceFormula source destination equivalence depth a)
      (replaceFormula source destination equivalence depth b)
  | .all (.lam n body) => (replaceFormula source destination equivalence (depth + 1) body).map
      (quantifierCongruence `forall_congr .all n body)
  | .ex (.lam n body) => (replaceFormula source destination equivalence (depth + 1) body).map
      (quantifierCongruence `exists_congr .ex n body)
  | _ => none

private def applyEquivalence (target candidate destination : Predicate)
    (equivalence : Metavariable.Proof) (location : Option (TSyntax `ident)) : TacticM Unit := do
  let some (result, proof) := replaceFormula candidate destination equivalence 0 target
    | throwError "rw found no occurrence"
  match location with
  | none =>
    Tactic.applyProof
      (.impElim (.andRight (.imp target result) (.imp result target)) proof) [result]
  | some h =>
    let (hypothesis, _) ← Tactic.elaborateProof (← `(praExpr| $h:ident))
    let .hyp index := hypothesis | throwErrorAt h "expected a local proof hypothesis"
    Tactic.replaceHypothesis index result
      (.impElim (.impElim (.andLeft (.imp target result) (.imp result target)) proof) hypothesis)
      h

/-- Rewrite the goal or one hypothesis with an equality or an equivalence in the requested
direction. -/
def rewrite (rule : TSyntax `praExpr) (reverse : Bool) (location : Option (TSyntax `ident)) :
    TacticM Unit := do
  let goal ← getGoal
  let target ← match location with
    | none => pure goal.target
    | some h => infer (← `(praExpr| $h:ident))
  let target := Bridge.betaReducePredicate goal.projection goal.maxDepth target
  let restoreInspection ← saveState
  -- The inner parentheses keep a rule that is a single name in its ordinary form, so that its
  -- implicit declaration parameters are inferred. The explicit form then applies to the binders
  -- of the statement only.
  let mut equation ← `(praExpr| @(($rule)))
  let (ruleProof, ruleType) ← Tactic.elaborateProof equation
  let mut type := ruleType
  let mut count := 0
  repeat
    let .all motive := Bridge.betaReducePredicate goal.projection goal.maxDepth type | break
    count := count + 1
    if count > goal.maxDepth then throwError "rw rule binder limit exhausted"
    type := Bridge.betaReducePredicate goal.projection goal.maxDepth
      (.app motive (← Tactic.unknownTerm))
    equation ← `(praExpr| $equation _)
  type := Bridge.betaReducePredicate goal.projection goal.maxDepth type
  if let .and (.imp patternLeft patternRight) (.imp _ _) := type then
    let pattern := if reverse then patternRight else patternLeft
    restoreInspection
    for candidate in (formulaCandidates 0 target).eraseDups do
      if let (some a, some b) := (fixedFormulaHead pattern, fixedFormulaHead candidate) then
        if a != b then continue
      let restore ← saveState
      try
        let other ← Tactic.unknownFormula
        let (proof, instanceType) ← Tactic.elaborateProofAs equation
          (if reverse then iff other candidate else iff candidate other)
        let .and (.imp a b) (.imp _ _) :=
            Bridge.betaReducePredicate goal.projection goal.maxDepth instanceType
          | throwError "rw expects a numerical equality or an equivalence"
        let (source, destination) := if reverse then (b, a) else (a, b)
        unless source.isComplete && destination.isComplete do
          throwError "rw could not infer the rule's arguments"
        unless matchingPredicate source == matchingPredicate candidate do
          throwError "rw occurrence does not match by beta reduction"
        let equivalence := if reverse then .impElim (.theoremE `iff_symm [] [a, b]) proof
          else proof
        applyEquivalence target candidate destination equivalence location
        return
      catch ex =>
        if ex.isInterrupt then throw ex
        restore
    throwError "rw found no matching occurrence; supply explicit rule arguments if needed"
  let .equal patternLeft patternRight := type
    | throwError "rw expects a numerical equality or an equivalence"
  let pattern := matchingTerm (Bridge.betaReduceTerm goal.projection goal.maxDepth
    (if reverse then patternRight else patternLeft))
  let checkArguments := if count == 0 then pattern.isComplete
    else ruleType.isComplete && hasOnlyTermArguments ruleProof
  restoreInspection
  for candidate in (predicateCandidates 0 target).eraseDups do
    if let (some a, some b) := (fixedHead pattern, fixedHead candidate) then
      if a != b then continue
    if checkArguments && candidate.isComplete then
      let candidateForm := matchingTerm
        (Bridge.betaReduceTerm goal.projection goal.maxDepth candidate)
      unless matchesFixedArguments pattern candidateForm do continue
    let .ok 0 := Bridge.termType goal.projection goal.maxDepth goal.environment goal.context
        candidate
      | continue
    let restore ← saveState
    try
      let other ← Tactic.unknownTerm
      let (proof, instanceType) ← Tactic.elaborateProofAs equation
        (if reverse then .equal other candidate else .equal candidate other)
      let instanceType := Bridge.betaReducePredicate goal.projection goal.maxDepth instanceType
      let .equal a b := instanceType
        | throwError "rw expects a numerical equality"
      let (source, destination) := if reverse then (b, a) else (a, b)
      unless source.isComplete && destination.isComplete do
        throwError "rw could not infer the rule's arguments"
      unless betaEqual goal source candidate do
        throwError "rw occurrence does not match by beta reduction"
      let equality := if reverse then symmetry a b proof else proof
      applyEquality goal target candidate source destination equality location
      return
    catch ex =>
      if ex.isInterrupt then throw ex
      restore
  throwError "rw found no matching occurrence; supply explicit rule arguments if needed"

private def predicateHead : Predicate → Option Name
  | .definition n _ _ => some n
  | .app p _ => predicateHead p
  | _ => none

-- Contract the lambda applications and head lets exposed by unfolding, leaving other definitions
-- and primitive recursion expressions available for subsequent rewrite rules.
private def reduceUnfoldedTerm (goal : Goal) : Nat → Metavariable.Term → Metavariable.Term
  | 0, t => t
  | fuel + 1, t =>
    let t := Bridge.betaReduceTerm goal.projection goal.maxDepth t
    match t with
    | .letE _ value body => reduceUnfoldedTerm goal fuel (body.subst0 value)
    | _ => t

private def reduceUnfoldedPredicate (goal : Goal) : Nat → Predicate → Predicate
  | 0, p => p
  | fuel + 1, p =>
    let p := Bridge.betaReducePredicate goal.projection goal.maxDepth p
    match p with
    | .letTerm _ _ body | .letPredicate _ _ body => reduceUnfoldedPredicate goal fuel body
    | _ => p

private inductive UnfoldOccurrence where
  | term (depth : Nat) (value : Metavariable.Term)
  | predicate (depth : Nat) (value : Predicate)

private abbrev UnfoldM := StateT (Option UnfoldOccurrence) TacticM

private def selectUnfoldTerm (depth : Nat) (t : Metavariable.Term) : UnfoldM Bool := do
  match (← get : Option UnfoldOccurrence) with
  | none => set (some (UnfoldOccurrence.term depth t)); return true
  | some (.term savedDepth source) =>
    return matchingTerm (source.shift (depth - savedDepth)) ==
      matchingTerm (t.shift (savedDepth - depth))
  | _ => return false

private def selectUnfoldPredicate (depth : Nat) (p : Predicate) : UnfoldM Bool := do
  match (← get : Option UnfoldOccurrence) with
  | none => set (some (UnfoldOccurrence.predicate depth p)); return true
  | some (.predicate savedDepth source) =>
    return matchingPredicate (source.shift (depth - savedDepth)) ==
      matchingPredicate (p.shift (savedDepth - depth))
  | _ => return false

private partial def unfoldTermOccurrences (goal : Goal) (name : Name) (allOccurrences : Bool)
    (depth : Nat) (t : Metavariable.Term) : UnfoldM Metavariable.Term := do
  let visit := unfoldTermOccurrences goal name allOccurrences depth
  if fixedHead t == some (.definition name []) then
    if ← selectUnfoldTerm depth t <||> pure allOccurrences then
      -- Visit the arguments before unfolding, so nested calls are opened once too.
      let rec visitSpine : Metavariable.Term → UnfoldM Metavariable.Term
        | .app f a => return .app (← visitSpine f) (← visit a)
        | .definition n fs => return .definition n (← fs.mapM visit)
        | t => pure t
      let occurrence ← if allOccurrences then visitSpine t else pure t
      let .ok body := Bridge.exposeTerm goal.projection goal.maxDepth goal.environment occurrence
        | throwError "could not unfold definition `{name}`"
      return reduceUnfoldedTerm goal goal.maxDepth body
  match t with
  | .lam n body =>
    return .lam n (← unfoldTermOccurrences goal name allOccurrences (depth + 1) body)
  | .app f a => return .app (← visit f) (← visit a)
  | .letE n a b =>
    return .letE n (← visit a) (← unfoldTermOccurrences goal name allOccurrences (depth + 1) b)
  | .primrec b s => return .primrec (← visit b) (← visit s)
  | .definition n fs => return .definition n (← fs.mapM visit)
  | t => return t

private partial def unfoldPredicateOccurrences (goal : Goal) (name : Name) (allOccurrences : Bool)
    (depth : Nat) (p : Predicate) : UnfoldM Predicate := do
  let term := unfoldTermOccurrences goal name allOccurrences depth
  let visit := unfoldPredicateOccurrences goal name allOccurrences depth
  if predicateHead p == some name then
    if ← selectUnfoldPredicate depth p <||> pure allOccurrences then
      let rec visitSpine : Predicate → UnfoldM Predicate
        | .app f a => return .app (← visitSpine f) (← term a)
        | .definition n fs ps => return .definition n (← fs.mapM term) (← ps.mapM visit)
        | p => pure p
      let occurrence ← if allOccurrences then visitSpine p else pure p
      let .ok body := Bridge.exposePredicate goal.projection goal.maxDepth goal.environment occurrence
        | throwError "could not unfold definition `{name}`"
      return reduceUnfoldedPredicate goal goal.maxDepth body
  match p with
  | .equal a b => return .equal (← term a) (← term b)
  | .imp a b => return .imp (← visit a) (← visit b)
  | .and a b => return .and (← visit a) (← visit b)
  | .or a b => return .or (← visit a) (← visit b)
  | .all p => return .all (← visit p)
  | .ex p => return .ex (← visit p)
  | .lam n p =>
    return .lam n (← unfoldPredicateOccurrences goal name allOccurrences (depth + 1) p)
  | .app p a => return .app (← visit p) (← term a)
  | .letTerm n a p => return .letTerm n (← term a) (← visit p)
  | .letPredicate n p q => return .letPredicate n (← visit p) (← visit q)
  | .definition n fs ps => return .definition n (← fs.mapM term) (← ps.mapM visit)
  | p => return p

private def unfoldDefinition (decl : Core.Declaration) (location : Option (TSyntax `ident))
    (allOccurrences : Bool := false) : TacticM Unit := do
  let goal ← getGoal
  let target ← match location with
    | none => pure goal.target
    | some h => infer (← `(praExpr| $h:ident))
  let target := Bridge.betaReducePredicate goal.projection goal.maxDepth target
  let (unfolded, occurrence) ←
    (unfoldPredicateOccurrences goal decl.name allOccurrences 0 target).run none
  if occurrence.isNone then
    throwError "found no matching occurrence of definition `{decl.name}`"
  unless allOccurrences do
    if let some (.term depth value) := occurrence then
      if let some source := lowerTerm depth value then
        if let .ok 0 := Bridge.termType goal.projection goal.maxDepth goal.environment
            goal.context source then
          let .ok body := Bridge.exposeTerm goal.projection goal.maxDepth goal.environment source
            | throwError "could not unfold definition `{decl.name}`"
          let dest := reduceUnfoldedTerm goal goal.maxDepth body
          let equation := Metavariable.Proof.ascribe (.equal source dest) (.forallElim .eqRefl source)
          applyEquality goal target source source dest equation location
          return
  match location with
  | none => Tactic.change unfolded
  | some h =>
    let (proof, _) ← Tactic.elaborateProof (← `(praExpr| $h:ident))
    let .hyp index := proof | throwErrorAt h "expected a local proof hypothesis"
    Tactic.replaceHypothesis index unfolded proof h

/-- Open the requested definitions in the target or a named hypothesis. -/
@[pra_tactic unfoldTac]
def evalUnfold : Tactic := fun stx => do
  let `(praTactic| unfold $names:ident* $[at $location:ident]?) := stx
    | throwUnsupportedSyntax
  for id in names do
    withRef id do
      let goal ← getGoal
      let some decl ← resolveDeclaration? goal.environment id.getId
        | throwError "unknown PRA definition `{id.getId}`"
      match decl with
      | .function _ | .predicate _ =>
        addDeclarationInfo id decl
        unfoldDefinition decl location true
      | .theoremE _ => throwError "expected a PRA definition, got theorem `{id.getId}`"

private def rewriteRule (rule : TSyntax `praExpr) (reverse : Bool)
    (location : Option (TSyntax `ident)) : TacticM Unit := do
  let id? := match rule with
    | `(praExpr| $id:ident) | `(praExpr| @$id:ident) => some id
    | _ => none
  if let some id := id? then
    let goal ← getGoal
    unless goal.names.used.contains id.getId do
      if let some decl ← resolveDeclaration? goal.environment id.getId then
        match decl with
        | .function _ | .predicate _ =>
          if reverse then
            throwError "rw cannot unfold a definition backwards; use an equality lemma to fold it"
          addDeclarationInfo id decl
          unfoldDefinition decl location
          return
        | .theoremE _ => pure ()
  rewrite rule reverse location

/-- Apply equality rewrites and definition unfoldings in order, then try beta-only reflexivity. -/
@[pra_tactic rwTac]
def evalRewrite : Tactic := fun stx => do
  let `(praTactic| rw [$rules:praRewriteRule,*] $[at $location:ident]?) := stx
    | throwUnsupportedSyntax
  withTacticInfo (mkNullNode #[stx[0], stx[1]]) (pure ())
  let elems := rules.getElems
  for i in [:elems.size] do
    let rule := elems[i]!
    let sep := rules.elemsAndSeps.getD (2 * i + 1) .missing
    -- Include the comma and its trailing whitespace in the preceding rule's goal snapshot.
    withTacticInfo (mkNullNode #[rule.raw, sep]) <| withRef rule do
      match rule with
      | `(praRewriteRule| ← $p:praExpr) => rewriteRule p true location
      | `(praRewriteRule| $p:praExpr) => rewriteRule p false location
      | _ => throwUnsupportedSyntax
  withTacticInfo stx[3] <| withRef stx[3] do
    if location.isNone then
      let goal ← getGoal
      if let .equal a b := Bridge.betaReducePredicate goal.projection goal.maxDepth goal.target then
        if betaEqual goal a b then discard <| attempt (Tactic.close (.forallElim .eqRefl a))

end PRAProver.Library.Tactic
