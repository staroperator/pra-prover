module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Assignment
public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Syntax

/-!
# Satisfaction for coded formulas

- `extensionEntry` records an assignment length, formula code, and truth set.
- `extensionRule` gives the truth-set equation for each formula constructor.
- `formulaExtension` requires a set of entries in which each entry satisfies a rule.
-/

pra

namespace FOL

namespace SetTheory

fol_def extensionEntry over SetTheory : term → term → term → term → formula := fun h n e r =>
  ∃ p, orderedPair n e p ∧ valueAt h p r

/-- The truth set `r` is computed from the immediate subformula entries in `h`.
The length `n` bounds variable indices, and both quantifiers evaluate their
bodies on assignments with one new first coordinate. -/
fol_def extensionRule over SetTheory : term → term → term → term → term → formula :=
  fun a h n e r =>
  natZero e ∧ empty r ∨
  (verumCode e ∧ ∀ s, s ∈ r ↔ assignment a n s) ∨
  (∃ i j, equalCode i j e ∧ i ∈ n ∧ j ∈ n ∧
    ∀ s, s ∈ r ↔ assignment a n s ∧ equalEntries s i j) ∨
  (∃ i j, memCode i j e ∧ i ∈ n ∧ j ∈ n ∧
    ∀ s, s ∈ r ↔ assignment a n s ∧ memberEntries s i j) ∨
  (∃ p q u v, impCode p q e ∧ extensionEntry h n p u ∧
    extensionEntry h n q v ∧
    ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u → s ∈ v)) ∨
  (∃ p q u v, conjCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
    ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∧ s ∈ v)) ∨
  (∃ p q u v, disjCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
    ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∨ s ∈ v)) ∨
  (∃ p m u, allCode p e ∧ successor n m ∧ extensionEntry h m p u ∧
    ∀ s, s ∈ r ↔
      assignment a n s ∧ ∀ x t, x ∈ a → prependAssignment s x t →
        assignment a m t → t ∈ u) ∨
  ∃ p m u, exCode p e ∧ successor n m ∧ extensionEntry h m p u ∧
    ∀ s, s ∈ r ↔ assignment a n s ∧
      ∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u

/-- There is a set of justified entries containing `(n, e, r)`. The truth set `r` consists
of the assignments of length `n` in `a` that satisfy the formula coded by `e`. -/
fol_def formulaExtension over SetTheory : term → term → term → term → formula := fun a n e r =>
  ∃ h, extensionEntry h n e r ∧
    ∀ m p u, extensionEntry h m p u → finiteOrdinal m ∧
      extensionRule a h m p u

end SetTheory

end FOL

end
