module

public import PRAProver.Library.FOL.Arithmetic.Division
public import PRAProver.Library.FOL.DSL.Tactic

/-!
# Bounded induction and finite bounds in PA

This module proves bounded induction, finite witness bounding, and the existence of a positive
common multiple on initial intervals in `PA`:

- `(FOL.Arithmetic.boundedWitnesses p)(l, b)` states that every `i < l` has a witness `r ≤ b`
  satisfying `p(i, r)`.
- `FOL.PA.bounded_induction` propagates a unary formula code `p` up to `l` from `p[0]` and the step
  `∀ k, k < l → p[k] → p[succ(k)]`.
- `FOL.PA.finite_witness_bound` proves that if every `i < l` has a witness for `p`, then a single
  bound `b` bounds witnesses for all `i < l`.
- `FOL.PA.finite_common_multiple` proves that every bound `l` has a positive common multiple `a`
  divisible by all `i` with `0 < i ≤ l`.

In `bounded_induction`, position `0` in `p` is the index variable. In `finite_witness_bound`,
position `0` in `p` is the witness `r` and position `1` is the index `i`. Later positions are
surrounding parameters.
-/

namespace FOL

pra

namespace Arithmetic

/-- `(boundedWitnesses p)(l, b)` states that every index below `l` has a witness for `p` at most
`b`, defined as `∀ i, i < l → ∃ r, p(i, r) ∧ r ≤ b`. -/
fol_def boundedWitnesses over Arithmetic (p : formula of 2) : formula of 2 := fun l b =>
  ∀ i, i < l → ∃ r, p(i, r) ∧ r ≤ b

end Arithmetic

namespace PA

open Arithmetic

/-- Induction in `PA` up to a bound `l`, requiring the step hypothesis only for `k < l`. -/
fol_theorem bounded_induction (p : formula of 1) : PA ⊢
    ∀ l n, p(0) → (∀ k, k < l → p(k) → p(succ(k))) → n ≤ l → p(n) := by
  pintro l n
  pinduction n
  · pintro hzero hstep hbound
    passumption
  · pintro k ih hzero hstep hbound
    papply hstep(k)[and_left[Q.succ_le_iff_lt(k, l), hbound]]
    pexact ih[hzero, hstep, le_trans(k, succ(k), l)[le_succ_self(k), hbound]]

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
      pexact h(i)[lt_of_lt_of_le(i, k, succ(k))[hi, le_succ_self(k)]]
    pcases hb with ⟨b, hbound⟩
    pcases h(k)[lt_succ_self(k)] with ⟨r, hpr⟩
    pexists b + r
    pintro i hi
    pcases and_left[lt_succ_iff_lt_or_eq(i, k), hi] with hik | he
    · pcases hbound(i)[hik] with ⟨w, hpw, hwb⟩
      pexact ⟨w, hpw, le_add_of_le_right(w, b, r)[hwb]⟩
    · psubst he
      pexact ⟨r, hpr, le_add_left(r, b)⟩

/-- In `PA`, every bound `l` has a positive common multiple `a` divisible by all `i` with
`0 < i ≤ l`. -/
fol_theorem finite_common_multiple : PA ⊢
    ∀ l, ∃ a, 0 < a ∧ ∀ i, 0 < i → i ≤ l → divides i a := by
  pintro l
  pinduction l
  · pexists 1
    pconstructor
    · pexact Q.zero_lt_succ(0)
    · pintro i hi hle
      pexact false_elim[not_lt_of_ge(0, i)[hle, hi]]
  · pintro k ⟨a, hapos, hall⟩
    pexists a * succ(k)
    pconstructor
    · pexact and_right[mul_pos_iff(a, succ(k)), ⟨hapos, Q.zero_lt_succ(k)⟩]
    · pintro i hi hle
      pcases and_left[le_iff_lt_or_eq(i, succ(k)), hle] with hik | he
      · pcases hall(i)[hi, and_left[Q.lt_succ_iff_le(i, k), hik]] with ⟨q, he⟩
        pexists q * succ(k)
        prw [he, mul_assoc]
      · pexists a
        prw [he, mul_comm(a, succ(k))]

end PA

extract_witness FOL.PA.bounded_induction FOL.PA.finite_common_multiple FOL.PA.finite_witness_bound

end

end FOL
