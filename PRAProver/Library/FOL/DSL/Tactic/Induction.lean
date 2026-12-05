module

public meta import PRAProver.Library.FOL.DSL.Tactic.Context

/-!
# Induction in declared FOL theories

`pinduction x₁ … xₖ using thm(t₁, …)` applies an induction theorem `thm` to the goal:

- The goal, read as a formula in the introduced variables `x₁, …, xₖ`, fills the formula
  parameter of `thm`.
- The terms in parentheses fill the universal quantifiers of `thm` that stand before the induction
  variables.
- Every first-order premise of `thm` becomes a goal, in the order of the statement.

`thm` is a proved theorem or the theorem of an induction axiom schema. Without `using`, the
tactic takes the single induction schema among the axioms of the goal's theory and its parents.
It recognizes a schema in one variable of the form `P(b) → (∀ x, P(x) → P(t)) → ∀ y, P(y)` or
`(∀ x, H → P(x)) → ∀ y, P(y)`; any other induction theorem is named with `using`.
A restriction of the schema, such as quantifier-freeness of the formula, is a PRA antecedent of
its theorem. It is discharged like any PRA antecedent, from the local PRA hypotheses or by
calculation.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean Elab Command PRAProver.Core
open PRAProver.Surface PRAProver.Surface.Tactic
open PRAProver.Library.Tactic.Construction
open TacticSupport

/-- Whether an axiom schema states induction for its formula parameter `P`: either
`P(b) → (∀ x, P(x) → P(t)) → ∀ y, P(y)` for a closed term `b` and a term `t` in `x`, or
`(∀ x, H → P(x)) → ∀ y, P(y)` for an induction hypothesis `H`. -/
private def isInduction (info : AxiomInfo) : Bool :=
  info.parameters.size == 1 && info.parameters[0]!.arity == 1 &&
    info.parameters[0]!.isFormula && !info.parameters[0]!.isNumeric &&
  match info.template with
  | .imp (.parameter 0 [base])
      (.imp (.all x (.imp (.parameter 0 [.var z]) (.parameter 0 [next])))
        (.all y (.parameter 0 [.var w]))) =>
    x == z && y == w && base.variables.isEmpty && next.variables.all (· == x)
  | .imp (.all x (.imp _ (.parameter 0 [.var z]))) (.all y (.parameter 0 [.var w])) =>
    x == z && y == w
  | _ => false

/-- The theorems of the induction schemas among the axioms of the theory and its parents. -/
private def inductionSchemas (T : TheoryInfo) : CommandElabM (List Name) := do
  let mut choices := []
  let mut theory := some T
  while let some current := theory do
    for info in current.axioms.toList.drop current.inherited do
      if isInduction info then choices := choices ++ [current.name ++ info.name]
    theory ← current.parent.mapM findTheoryByName
  return choices

/-- The induction theorem that `pinduction` applies: the one named after `using`, or the single
induction schema of the theory. -/
private def selectInduction (T : TheoryInfo) (selected : Option Ident) : TacticM Name := do
  if let some selected := selected then
    let name := selected.getId.eraseMacroScopes
    let some (.theoremE declaration) ← resolveDeclaration? (← getGoal).environment name |
      throwErrorAt selected "unknown induction theorem `{name}`"
    return declaration.name
  match ← inductionSchemas T with
  | [name] => return name
  | [] => throwError "this theory has no induction schema of a recognized shape; name an \
      induction theorem with `using`"
  | _ => throwError "this theory has several induction schemas of a recognized shape; select \
      one with `using`"

/-- The outline of a first-order statement: `true` for each universal quantifier and `false` for
each premise that stands in front of its conclusion, in order. -/
private partial def outline (code : Core.Term) : List Bool :=
  match getAppFnArgs code with
  | (.definition `FOL.Formula.all [], [body]) => true :: outline body
  | (.definition `FOL.Formula.imp [], [_, rest]) => false :: outline rest
  | _ => []

/-- The code of the first-order statement of a theorem, behind its PRA antecedents. As in
`dischargeAntecedents`, an antecedent that is itself a provability statement ends the search. -/
private partial def statementCode? (depth : Nat) (type : Predicate) : Option Core.Term :=
  match provabilityParts? depth type with
  | some (_, _, code, _) => some code
  | none =>
    match Core.betaReducePredicate depth type with
    | .imp premise rest =>
      if (provabilityParts? depth premise).isSome then none else statementCode? depth rest
    | _ => none

/-- Apply an induction theorem to the goal at the variables `targets`.

The theorem has one parameter, a formula with as many places as there are targets. The goal,
read as a formula in the targets, is supplied for it. The universal quantifiers in front of the
conclusion of the theorem are instantiated in order: the last ones at the targets, and the ones
before them at the terms `extras`. Every first-order premise of the theorem becomes a goal, in
order: the cases of the induction and any side condition. -/
private def inductionGoals (g : ProofGoal) (targets : Array Ident) (selected : Option Ident)
    (extras : Array (TSyntax `folTerm)) : TacticM Unit := do
  let ref : Syntax := match selected with
    | some selected => selected.raw
    | none => targets[0]!.raw
  let name ← selectInduction g.theory selected
  let some (.theoremE declaration) := (← getGoal).environment.lookup name |
    throwErrorAt ref "unknown induction theorem `{name}`"
  let kinds := (((theoremParameters.getState (← getEnv)).find?
    (·.1 == declaration.name)).map (·.2)).getD #[]
  unless declaration.parameters.length == 1 && kinds.size == 1 && kinds[0]!.isFormula do
    throwErrorAt ref "an induction theorem has one parameter, a formula with places for \
      the induction variables"
  unless kinds[0]!.arity == targets.size do
    throwErrorAt ref "the formula parameter of `{name}` takes {kinds[0]!.arity} variables, but \
      {targets.size} induction variables are given"
  let aliases := (← getGoal).names.termAliases
  let variables ← targets.toList.mapM fun x => do
    -- `pintro` and `free` mark the names of object variables.
    let some (_, .letE `_folBoundVariable _ (.bvar 0)) :=
        aliases.find? (·.1 == x.getId.eraseMacroScopes) |
      throwErrorAt x "induction requires an introduced FOL variable"
    let code ← coreTerm (← `(praExpr| $x:ident))
    let .var y ← readTerm g.theory.language [] g.free code |
      throwErrorAt x "induction requires an introduced FOL variable"
    pure y
  unless variables.eraseDups.length == variables.length do
    throwError "the induction variables must be distinct"
  -- The motive is the goal with fresh names in place of the induction variables.
  let fresh ← variables.mapM fun y => liftCoreM (mkFreshUserName y.eraseMacroScopes)
  let motive := g.formula.substitute (variables.zip (fresh.map TermView.var))
  let L := languageTerm g.theory.language
  let motiveCode ← (Actual.formula motive fresh).encode L [] g.free
  let proof := Core.Proof.theoremE declaration.name [motiveCode] []
  let type := declaration.type.instantiate [motiveCode] []
  let (proof, type) ← dischargeAntecedents ref m!"{name}" proof type
  -- The outline is read from the statement with its formula parameter left open, so that the
  -- quantifiers and premises of the supplied formula are not counted.
  let some code := statementCode? (← Surface.getMaxDepth) declaration.type |
    throwErrorAt ref "the statement of `{name}` is not a provability statement behind PRA \
      antecedents"
  let shape := outline code
  let quantifiers := (shape.filter id).length
  unless targets.size ≤ quantifiers do
    throwErrorAt ref "the statement of `{name}`, as it is written, has {quantifiers} universal \
      quantifiers in front of its conclusion, fewer than the induction variables"
  unless extras.size + targets.size == quantifiers do
    throwErrorAt ref "`{name}` has {quantifiers - targets.size} universal quantifiers before \
      the induction variables, but {extras.size} terms are given in parentheses after its name"
  let terms := (← extras.toList.mapM (termArgument g)) ++ variables.map TermView.var
  let (proof, type) ← normalizeProvable proof type
  let initial ← proofRule g proof type
  refineDerivation g do
    let p ← initial
    -- Follow the outline on the statement: a quantifier takes the next term, and a premise
    -- becomes a goal.
    let mut statement ← conclusion p
    let mut premises : List FormulaView := []
    let mut rest := terms
    for quantifier in shape do
      if quantifier then
        let .all x a := statement | throwError "unexpected shape of the induction theorem"
        let t :: later := rest | throwError "unexpected shape of the induction theorem"
        statement := a.replace x t
        rest := later
      else
        let .imp a b := statement | throwError "unexpected shape of the induction theorem"
        premises := premises ++ [a]
        statement := b
    -- What remains is the goal, as the calculation states it. `refineDerivation` checks
    -- that it is the goal's formula.
    return (premises, fun inputs => do
      let mut q := p
      let mut proofs := inputs
      let mut rest := terms
      for quantifier in shape do
        if quantifier then
          let t :: later := rest | throwError "unexpected shape of the induction theorem"
          q ← instantiate q t
          rest := later
        else
          let r :: later := proofs | throwError "missing goal of the induction"
          q ← mp q r
          proofs := later
      return q)

/-- Apply induction by a theorem or an axiom schema. Its premises become the goals. -/
@[pra_tactic pinductionTac]
def evalInductionTactic : Tactic := fun stx => do
  match stx with
  | `(praTactic| pinduction $targets:ident*
      $[using $selected:ident $[($extras:folTerm,*)]?]?) =>
    inductionGoals (← currentGoal) targets selected
      (((extras.bind id).map (·.getElems)).getD #[])
  | _ => throwUnsupportedSyntax

end PRAProver.Library.FOL.DSL
