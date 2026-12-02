module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Constructible
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Choice

/-!
# Relative consistency of ZFC over ZF

This module combines the relative consistency of `ZF + V = L` over `ZF` with the derivation of
the Axiom of Choice in `ZF + V = L` to prove Gödel's relative-consistency theorem for `ZFC`
within the PRA language.

- `ZFC.consistent_of_ZF` proves `Con(ZF) → Con(ZFC)`.
- `ZF.not_provable_neg_choice_of_consistent` shows that a consistent `ZF` cannot refute the
  Axiom of Choice.
-/

pra

namespace FOL

namespace ZFC

/-- Consistency of ZF implies consistency of ZFC. -/
theorem consistent_of_ZF :
    Consistent SetTheory.language ZF.isAxiom → Consistent SetTheory.language isAxiom := by
  intro consistent
  exact Consistent.of_subtheory SetTheory.language isAxiom ZFL.isAxiom subtheory_ZFL
    (ZFL.consistent_of_ZF consistent)

end ZFC

namespace ZF

/-- If ZF is consistent, ZF cannot prove the negation of choice. -/
theorem not_provable_neg_choice_of_consistent :
    Consistent SetTheory.language isAxiom →
    ¬ Provable SetTheory.language isAxiom (Formula.neg SetTheory.choice) := by
  intro consistent refutation
  exact Consistent.not_both SetTheory.language ZFC.isAxiom (ZFC.consistent_of_ZF consistent)
    SetTheory.choice ZFC.choice (subtheory_ZFC _ refutation)

end ZF

end FOL

end
