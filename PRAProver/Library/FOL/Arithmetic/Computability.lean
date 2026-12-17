module

public import PRAProver.Library.FOL.Arithmetic.Numeral
public import PRAProver.Library.FOL.Common.Computability

/-!
# Primitive-recursive arithmetic numerals and axiom-witness checkers

`Arithmetic.num` constructs the numeral term for a natural number, and `Arithmetic.hasHierarchy`
checks the formula restriction for Σ₁ induction. Each of `ArithmeticBase`, `Q`, `ISigma₁`, and
`PA` has a binary axiom-witness checker `isAxiomOf A w` that tests whether `w` certifies `A` as
an axiom of the theory. This module uses `derive_primrec` to compile these functions to
primitive-recursive program codes with verified computation trees.
-/

namespace FOL

pra

derive_primrec Arithmetic.language Arithmetic.language.zero Arithmetic.language.succ

derive_primrec Arithmetic.language.add Arithmetic.language.mul Arithmetic.language.lt

derive_primrec Arithmetic.num

derive_primrec Arithmetic.Hierarchy.isSigma Arithmetic.Hierarchy.dual
  Arithmetic.Hierarchy.allBodyLevelCode Arithmetic.Hierarchy.exBodyLevelCode
  Arithmetic.Hierarchy.isBound Arithmetic.Hierarchy.isBoundedAll Arithmetic.Hierarchy.isBoundedEx
  Arithmetic.hasHierarchy Arithmetic.isSigma₁

derive_primrec ArithmeticBase.succ_ne_zero.formula ArithmeticBase.succ_injective.formula
  ArithmeticBase.add_zero.formula ArithmeticBase.add_succ.formula ArithmeticBase.mul_zero.formula
  ArithmeticBase.mul_succ.formula ArithmeticBase.lt_iff_exists_add.formula ArithmeticBase.isAxiomOf
  Q.zero_or_succ.formula Q.isAxiomOf
  ISigma₁.sigma₁_induction.formula ISigma₁.isAxiomOf PA.induction.formula PA.isAxiomOf

end

end FOL
