module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Constructible
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Choice

/-!
# Relative consistency of ZFC over ZF

This module combines the relative consistency of `ZF + V = L` over `ZF` with the derivation of
the Axiom of Choice in `ZF + V = L` to prove Gödel's relative-consistency theorem for `ZFC`
within the PRA language.

- `ZFC.subtheory_ZFL` replaces every occurrence of the Axiom of Choice in a `ZFC` proof tree
  with its derivation `ZFL.choice` in `ZF + V = L`.
- `ZFC.consistent_of_ZF` proves `Con(ZF) → Con(ZFC)`.
- `ZF.not_provable_neg_choice_of_consistent` shows that a consistent `ZF` cannot refute the
  Axiom of Choice.
-/

pra

namespace FOL

namespace ZFC

/-- Every ZFC theorem is provable in ZF + V = L. -/
theorem subtheory_ZFL : Subtheory SetTheory.language isAxiom ZFL.isAxiom := by
  rcases ZFL.choice with (p, hp)
  apply subtheory_of_isProofOf SetTheory.language isAxiom ZFL.isAxiom
    (fun A => ite (ZF.isAxiom A) (Proof.hypothesis A) p)
  intro A h
  by_cases parent : ZF.isAxiom A = 0
  · rw [parent, ite_zero]
    have recognition : isAxiom A =
        bor (ZF.isAxiom A) (bor (eqb A SetTheory.choice) 0) := rfl
    have recognizesChoice : ¬ eqb A SetTheory.choice = 0 := by
      intro noChoice
      rw [recognition, parent, noChoice] at h
      exact zero_ne_succ 0 h
    have equal := and_left (eqb_ne_zero A SetTheory.choice) recognizesChoice
    exact eq_subst (fun B => IsProofOf SetTheory.language ZFL.isAxiom B p)
      (eq_symm equal) hp
  · rw [ite_of_ne_zero _ _ _ parent]
    have zf := and_right (bool_eq_one (ZF.isAxiom A) (ZF.isAxiom_bool A)) parent
    exact (isProof_hypothesis SetTheory.language ZFL.isAxiom A (ZFL.isAxiom_of_parent A zf),
      Proof.conclusion_hypothesis A)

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
