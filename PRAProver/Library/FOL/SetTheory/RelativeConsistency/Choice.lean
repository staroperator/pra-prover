module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Constructible
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Choice

/-!
# Relative consistency of ZFC over ZF

This module combines the relative consistency of `ZF + V = L` over `ZF` with the derivation of
the Axiom of Choice in `ZF + V = L` to prove Gödel's relative-consistency theorem for `ZFC`
within the PRA language.

- `ZFC.consistent_of_ZF` proves `Con(ZF) → Con(ZFC)`.
- `ZF.not_provable_neg_AC_of_consistent` shows that a consistent `ZF` cannot refute the
  Axiom of Choice.
-/

pra

namespace FOL

namespace ZFC

/-- Consistency of ZF implies consistency of ZFC. -/
theorem consistent_of_ZF :
    Consistent SetTheory.language ZF.isAxiomOf → Consistent SetTheory.language isAxiomOf := by
  intro consistent
  exact Consistent.of_subtheory SetTheory.language isAxiomOf ZFL.isAxiomOf subtheory_ZFL
    (ZFL.consistent_of_ZF consistent)

end ZFC

namespace ZF

/-- If ZF is consistent, ZF cannot prove the negation of choice. -/
theorem not_provable_neg_AC_of_consistent :
    Consistent SetTheory.language isAxiomOf →
    ¬ Provable SetTheory.language isAxiomOf (Formula.neg SetTheory.AC) := by
  intro consistent refutation
  exact Consistent.not_both SetTheory.language ZFC.isAxiomOf (ZFC.consistent_of_ZF consistent)
    SetTheory.AC ZFC.AC (subtheory_ZFC _ refutation)

end ZF

end FOL

end
