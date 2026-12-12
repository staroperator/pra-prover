module

public import PRAProver.Library.FOL.Arithmetic.Defs
meta import PRAProver.Library.FOL.DSL.AxiomDecider

/-!
# Deciding axiom membership in arithmetic

For each of `ArithmeticBase`, `Q`, `ISigma₁`, and `PA`, the test `isAxiom A` takes only the
formula code `A`. The theorem `decidedBy_isAxiom` proves that the test returns `1` exactly when
some witness `w` satisfies `isAxiomOf A w = 1`.
-/

pra

namespace FOL

derive_fol_axiom_decider ArithmeticBase

derive_fol_axiom_decider Q

derive_fol_axiom_decider ISigma₁

derive_fol_axiom_decider PA

end FOL

end
