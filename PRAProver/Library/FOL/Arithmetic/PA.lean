module

public import PRAProver.Library.FOL.Arithmetic.ISigma1

/-!
# Induction principles and finite bounds in PA

- `ISigma₁.subtheory_PA` and `Q.subtheory_PA` show that PA proves every theorem of IΣ₁ and Q.
  By `Q.consistent_of_PA`, consistency of PA implies consistency of Q.
- `PA.strong_ind` proves strong induction for any formula. Its induction variable is at position
  zero, and the formula may have further parameters.
- `PA.exists_min` proves that every formula with a witness has a least witness.
- `PA.bounded_induction` proves induction up to `l`. The step only needs to hold below `l`.
- `PA.finite_witness_bound` proves that if each `i < l` has a witness, then there is a single
  bound `b` such that each `i < l` has a witness at most `b`.
-/

namespace FOL

pra

namespace ISigma₁

open Arithmetic

/-- Every theorem of `ISigma₁` is a theorem of `PA`. -/
theorem subtheory_PA : Subtheory language isAxiomOf PA.isAxiomOf := by
  apply subtheory_of_axiom_inclusion language isAxiomOf PA.isAxiomOf
  intro A w h
  have hz : IsBool 0 := by left; rfl
  rw [isAxiomOf, bor_eq_one_of_bool _ _ (bor_bool _ _) (bor_bool _ _),
    bor_eq_one_of_bool _ _ (band_bool _ _) hz] at h
  rcases h with base | inductionCase | impossible
  · exact PA.isAxiomOf_of_parent A w base
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (band_bool _ _)) inductionCase
    have shape := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) (and_right both)
    exact bor_eq_one_of_right_eq_one _ _ (bor_eq_one_of_left_eq_one _ _
      (band_eq_one_of_eq_one _ _ (and_left both) (and_left shape)))
  · exact false_elim (zero_ne_succ 0 impossible)

register_fol_subtheory subtheory_PA

end ISigma₁

namespace Q

open Arithmetic

/-- Every theorem of `Q` is a theorem of `PA`. -/
theorem subtheory_PA : Subtheory language isAxiomOf PA.isAxiomOf :=
  Subtheory.trans language isAxiomOf ISigma₁.isAxiomOf PA.isAxiomOf
    subtheory_ISigma₁ ISigma₁.subtheory_PA

/-- If `PA` is consistent, then `Q` is consistent. -/
theorem consistent_of_PA : Consistent language PA.isAxiomOf → Consistent language isAxiomOf :=
  Consistent.of_subtheory language isAxiomOf PA.isAxiomOf subtheory_PA

end Q

namespace Arithmetic

/-- The strong-induction schema for `p`. To prove `p(x)` for every `x`, it suffices to prove
`p(x)` assuming `p(y)` for all `y < x`. -/
fol_def strongInduction over Arithmetic (p : formula of 1) : formula :=
  (∀ x, (∀ y, y < x → p(y)) → p(x)) → ∀ x, p(x)

/-- The least-number principle for `p`. If some `x` satisfies `p`, then there is such an `x`
with no smaller witness. -/
fol_def leastNumber over Arithmetic (p : formula of 1) : formula :=
  (∃ x, p(x)) → ∃ x, p(x) ∧ ∀ y, y < x → ¬ p(y)

/-- `(boundedWitnesses p)(l, b)` states that every index below `l` has a witness for `p` at most
`b`. -/
fol_def boundedWitnesses over Arithmetic (p : formula of 2) : formula of 2 := fun l b =>
  ∀ i, i < l → ∃ r, p(i, r) ∧ r ≤ b

end Arithmetic

namespace PA

open Arithmetic

fol_theorem strong_ind_bounded (p : formula of 1) : PA ⊢
    (∀ x, (∀ y, y < x → p(y)) → p(x)) → ∀ x y, y < x → p(y) := by
  pintro hs x
  pinduction x
  · pintro y hy
    pexact false_elim[Q.not_lt_zero(y)[hy]]
  · pintro k ih y hy
    papply hs(y)
    pintro z hz
    pexact ih(z)[ISigma₁.lt_of_lt_of_le(z, y, k)[hz, hy]]

/-- Strong induction in `PA` for any formula code `p`, with position `0` as the induction variable
and later positions as surrounding parameters. -/
fol_theorem strong_ind (p : formula of 1) : PA ⊢ strongInduction p := by
  pintro hs
  phave hb : ∀ x y, y < x → p(y) := (strong_ind_bounded p)[hs]
  pintro x
  pexact hb(succ(x), x)[ISigma₁.lt_succ_self(x)]

/-- The least-number principle in `PA`: every inhabited formula `p` has a least witness. -/
fol_theorem exists_min (p : formula of 1) : PA ⊢ leastNumber p := by
  pintro hex
  pcontradiction
  pintro hnone
  phave noElements : ∀ x, ¬ p(x)
  · papply strong_ind (fun x => ¬ p(x))
    pintro x ih hp
    papply hnone
    pexact ⟨x, hp, ih⟩
  pcases hex with ⟨x, hx⟩
  pexact noElements(x)[hx]

/-- Induction in `PA` up to a bound `l`, requiring the step hypothesis only for `k < l`. -/
fol_theorem bounded_induction (p : formula of 1) : PA ⊢
    ∀ l n, p(0) → (∀ k, k < l → p(k) → p(succ(k))) → n ≤ l → p(n) := by
  pintro l n
  pinduction n
  · pintro hzero hstep hbound
    passumption
  · pintro k ih hzero hstep hbound
    papply hstep(k)[and_left[Q.succ_le_iff_lt(k, l), hbound]]
    pexact ih[hzero, hstep, ISigma₁.le_trans(k, succ(k), l)[ISigma₁.le_succ_self(k), hbound]]

/-- In `PA`, if every index `i < l` has a witness for `p`, then some `b` bounds a witness for each
`i < l`. -/
fol_theorem finite_witness_bound (p : formula of 2) : PA ⊢
    ∀ l, (∀ i, i < l → ∃ r, p(i, r)) → ∃ b, (boundedWitnesses p)(l, b) := by
  pintro l
  pinduction l
  · pintro h
    pexists 0
    pintro i hi
    pexact false_elim[Q.not_lt_zero(i)[hi]]
  · pintro k ih h
    phave hb : ∃ b, (boundedWitnesses p)(k, b)
    · papply ih
      pintro i hi
      pexact h(i)[ISigma₁.lt_of_lt_of_le(i, k, succ(k))[hi, ISigma₁.le_succ_self(k)]]
    pcases hb with ⟨b, hbound⟩
    pcases h(k)[ISigma₁.lt_succ_self(k)] with ⟨r, hpr⟩
    pexists b + r
    pintro i hi
    pcases and_left[ISigma₁.lt_succ_iff_lt_or_eq(i, k), hi] with hik | he
    · pcases hbound(i)[hik] with ⟨w, hpw, hwb⟩
      pexact ⟨w, hpw, ISigma₁.le_add_of_le_right(w, b, r)[hwb]⟩
    · psubst he
      pexact ⟨r, hpr, ISigma₁.le_add_left(r, b)⟩

end PA

extract_witness FOL.PA.strong_ind_bounded FOL.PA.strong_ind FOL.PA.exists_min
  FOL.PA.bounded_induction FOL.PA.finite_witness_bound

end

end FOL
