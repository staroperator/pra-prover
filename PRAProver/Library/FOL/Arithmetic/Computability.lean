module

public import PRAProver.Library.FOL.Arithmetic.Defs
public import PRAProver.Library.FOL.Common.Computability

/-!
# Primitive-recursive axiom membership for arithmetic

`Q.isAxiomOf.primrec` and `PA.isAxiomOf.primrec` give primitive-recursive programs for the
witness-checking axiom tests of `Q` and `PA`, including `PA`'s induction schema. The reflection
command constructs numerical programs, computation-tree builders, and correctness proofs checked in
PRA. Their names are `Q.isAxiomOf.code`, `Q.isAxiomOf.trace`, and `Q.isAxiomOf.computedBy`, and
likewise for `PA`. Both checkers use the common first-order programs for the operations they share.
-/

namespace FOL

pra

derive_primrec Arithmetic.language Arithmetic.language.zero Arithmetic.language.succ

derive_primrec Arithmetic.language.add Arithmetic.language.mul

derive_primrec Q.succ_ne_zero.formula Q.succ_injective.formula Q.zero_or_succ.formula
  Q.add_zero.formula Q.add_succ.formula Q.mul_zero.formula Q.mul_succ.formula Q.isAxiomOf
  PA.induction.formula PA.isAxiomOf

end

end FOL
