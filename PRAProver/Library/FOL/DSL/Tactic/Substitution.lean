module

public import PRAProver.Library.FOL.Common.Proof.Congruence
public meta import PRAProver.Library.FOL.DSL.Tactic.ProofTerm

/-!
# Equality substitution in first-order formulas

`psubst h` uses an equation `x = t` to replace the object variable `x` in the goal. It applies
`FOL.Equality.substitution_congruence` for the goal’s language and theory, including quoted
formulas. The assumptions and object-variable context stay available.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean Elab Command PRAProver.Surface PRAProver.Surface.Tactic
open TacticSupport
open PRAProver.Library.Tactic.Construction

/-- Replace a first-order variable `x` with `t` in the goal using a proof of `x = t`. -/
syntax (name := psubstTac) "psubst " folProof : praTactic

/-- Substitute an equal term using the checked formula-substitution theorem. -/
@[pra_tactic psubstTac]
def evalSubst : Tactic := closedFirst fun stx => do
  let `(praTactic| psubst $ref:folProof) := stx | throwUnsupportedSyntax
  let g ← currentGoal
  let target := g.formula
  let equation ← proofTerm g ref
  let (p, graph) ← equation.run {}
  let .equal (.var x) t := graph.nodes[p]!.formula |
    throwError "psubst expects an equation with a variable on the left"
  let L := languageTerm g.theory.language
  let T := g.theory.axiomTest
  let arguments := [L, T, ← (TermView.var x).encode L [] g.free, ← t.encode L [] g.free,
    ← target.encode L [x] g.free]
  let congruence := `FOL.Equality.substitution_congruence
  let some (.theoremE declaration) := (← getGoal).environment.lookup congruence |
    throwError "unknown theorem {congruence}"
  let transport ← proofRule g (.theoremE congruence arguments [])
    (declaration.type.instantiate arguments [])
  -- The new goal is the formula as the congruence theorem states it, which can number the
  -- arguments of a closed definition differently from a direct replacement in `target`.
  let (backward, graph) ← (do conjunctionRight (← mp (← transport) p)).run graph
  let .imp next _ := graph.nodes[backward]!.formula | throwError "invalid substitution result"
  refineDerivation g do
    set graph
    return ([next], fun proofs => mp backward proofs[0]!)

end PRAProver.Library.FOL.DSL
