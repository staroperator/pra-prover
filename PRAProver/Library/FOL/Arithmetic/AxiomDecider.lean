module

public import PRAProver.Library.FOL.Arithmetic.Defs
meta import PRAProver.Library.FOL.DSL.AxiomDecider

/-!
# Formula-only axiom deciders for Q, PA

This module derives `Q.isAxiom`, `Q.decidedBy_isAxiom`, `PA.isAxiom`, and `PA.decidedBy_isAxiom`.
For each theory, `isAxiom A` tests whether a witness `w` satisfies `isAxiomOf A w = 1`, and
`decidedBy_isAxiom` proves that `isAxiom` decides axiom membership.
-/

pra

namespace FOL

derive_fol_axiom_decider Q

derive_fol_axiom_decider PA

end FOL

end
