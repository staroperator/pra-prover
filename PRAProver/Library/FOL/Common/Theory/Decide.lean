module

public import PRAProver.Library.FOL.Common.Theory

/-!
# Deciding theory axiom membership

`IsAxiom T A` holds when `T A w = 1` for some witness `w`. When each axiom schema of `T` has at most
one candidate witness determined by `A`, testing those candidates and taking their boolean
disjunction decides `IsAxiom T A` from `A` alone.
-/

@[expose] public section

pra

namespace FOL

namespace AxiomDecider

theorem empty : DecidedBy (∃ w, 0 = 1) 0 := by
  constructor
  · intro h
    exact false_elim (h rfl)
  · rintro ⟨w, h⟩
    exact false_elim (zero_ne_succ 0 h)

theorem candidate (f : Nat → Nat) : ∀ c,
    (∀ w, f w = 1 → c = w) → DecidedBy (∃ w, f w = 1) (eqb (f c) 1) := by
  intro c unique
  apply DecidedBy.of_eq_one (eqb_bool (f c) 1)
  constructor
  · intro h
    exact ⟨c, and_left (eqb_eq_one (f c) 1) h⟩
  · rintro ⟨w, h⟩
    rw [unique w h, h, eqb_self]

theorem union (f g : Nat → Nat) : ∀ a b,
    (∀ w, IsBool (f w)) → (∀ w, IsBool (g w)) →
    DecidedBy (∃ w, f w = 1) a → DecidedBy (∃ w, g w = 1) b →
    DecidedBy (∃ w, bor (f w) (g w) = 1) (bor a b) := by
  intro a b hf hg da db
  have equivalence : ((∃ w, f w = 1) ∨ (∃ w, g w = 1)) ↔
      (∃ w, bor (f w) (g w) = 1) := by
    constructor
    · rintro (⟨w, h⟩ | ⟨w, h⟩)
      · exact ⟨w, bor_eq_one_of_left_eq_one _ _ h⟩
      · exact ⟨w, bor_eq_one_of_right_eq_one _ _ h⟩
    · rintro ⟨w, h⟩
      rcases and_left (bor_eq_one_of_bool _ _ (hf w) (hg w)) h with h | h
      · exact or_left ⟨w, h⟩
      · exact or_right ⟨w, h⟩
  exact DecidedBy.of_iff equivalence (DecidedBy.or da db)

theorem tag_eq : ∀ a b x, band (eqb a b) x = 1 → a = b := fun a b x h =>
  and_left (decidedBy_eqb a b) (and_left (and_left (band_eq_one _ _) h))

theorem formula_eq : ∀ t a b, band t (eqb a b) = 1 → a = b := fun t a b h =>
  and_left (decidedBy_eqb a b) (and_right (and_left (band_eq_one _ _) h))

theorem guarded_formula_eq : ∀ t a b g, band t (band (eqb a b) g) = 1 → a = b := by
  intro t a b g h
  have accepts := and_right (and_left (band_eq_one _ _) h)
  exact tag_eq a b g (and_right (bool_eq_one _ (band_bool _ _)) accepts)

theorem zero_bool : IsBool 0 := or_left rfl

end AxiomDecider

end FOL

end
