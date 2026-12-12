module

public import PRAProver.Library.FOL.Arithmetic.Tactic.Ring

/-!
# Divisibility and division with remainder in IΣ₁

- `Arithmetic.divides a b` states that `b = a * q` for some `q`.
- `Arithmetic.remainder r b m` states that `r < m` and `b = m * q + r` for some `q`.
- `ISigma₁.remainder_total` and `ISigma₁.remainder_unique` prove that every number has exactly
  one remainder modulo a positive `m`.
- `ISigma₁.remainder_add_multiple` and `ISigma₁.remainder_add_divisible` show that adding a
  multiple of the modulus preserves the remainder.
- `ISigma₁.finite_common_multiple` gives a positive number divisible by every `i` with `0 < i ≤ l`.
-/

namespace FOL

pra

namespace Arithmetic

/-- `remainder r b m` states that `r` is the Euclidean remainder of `b` modulo `m`. -/
fol_def remainder over Arithmetic : term → term → term → formula := fun r b m =>
  r < m ∧ ∃ q, b = m * q + r

/-- `divides a b` states that `a` divides `b`. -/
fol_def divides over Arithmetic : term → term → formula := fun a b => ∃ q, b = a * q

end Arithmetic

namespace ISigma₁

open Arithmetic

fol_theorem divides_refl : ISigma₁ ⊢ ∀ a, divides a a := by
  pintro a
  pexact ⟨1, eq_symm[mul_one(a)]⟩

fol_theorem divides_one : ISigma₁ ⊢ ∀ a, divides 1 a := by
  pintro a
  pexact ⟨a, eq_symm[one_mul(a)]⟩

fol_theorem divides_mul_right : ISigma₁ ⊢
    ∀ a b c, divides a b → divides a (b * c) := by
  pintro a b c ⟨q, he⟩
  pexists q * c
  prw [he, mul_assoc]

fol_theorem divides_trans : ISigma₁ ⊢
    ∀ a b c, divides a b → divides b c → divides a c := by
  pintro a b c ⟨q, he⟩ ⟨t, hf⟩
  pexists q * t
  prw [he, hf, mul_assoc]

fol_theorem remainder_self : ISigma₁ ⊢ ∀ b m, b < m → remainder b b m := by
  pintro b m h
  pconstructor
  · passumption
  · pexists 0
    prw [ArithmeticBase.mul_zero, zero_add]

/-- In `ISigma₁`, every dividend `b` has a remainder modulo any positive modulus `m`. -/
fol_theorem remainder_total : ISigma₁ ⊢ ∀ m b, 0 < m → ∃ r, remainder r b m := by
  pintro m b
  pinduction b
  · pintro hm
    pexists 0
    pexact remainder_self(0, m)[hm]
  · pintro k ih hm
    pcases ih[hm] with ⟨r, hlt, q, heq⟩
    phave he : succ(k) = m * q + succ(r)
    · prw [heq, ArithmeticBase.add_succ]
    pcases and_left[le_iff_lt_or_eq(succ(r), m), and_right[Q.succ_le_iff_lt(r, m), hlt]]
        with hsr | hse
    · pexact ⟨succ(r), hsr, q, he⟩
    · pexists 0
      pconstructor
      · passumption
      · pexists succ(q)
        prw [ArithmeticBase.mul_succ, ArithmeticBase.add_zero, he, hse]

fol_theorem quotient_not_lt : ISigma₁ ⊢
    ∀ m b q r u s, r < m → b = m * q + r → b = m * u + s → ¬ q < u := by
  pintro m b q r u s hr hq hu hqu
  phave hupper : b < m * succ(q)
  · papply lt_of_eq_left(b, m * q + r, m * succ(q))[hq]
    pexact lt_of_eq_right(..)[and_right[add_lt_add_iff_left(r, m, m * q), hr],
        eq_symm[ArithmeticBase.mul_succ(m, q)]]
  phave hmul := mul_le_mul_left(succ(q), u, m)[and_right[Q.succ_le_iff_lt(q, u), hqu]]
  phave hlower : m * succ(q) ≤ b :=
      le_of_eq_right(..)[le_trans(..)[hmul, le_add_right(m * u, s)], eq_symm[hu]]
  pexact not_lt_of_ge(b, m * succ(q))[hlower, hupper]

fol_theorem quotient_ge : ISigma₁ ⊢ ∀ m b q r u s, r < m → b = m * q + r → b = m * u + s
    → u ≤ q := by
  pintro m b q r u s hr hq hu
  pcases lt_or_ge(q, u) with hlt | hle
  · pexact false_elim[quotient_not_lt(m, b, q, r, u, s)[hr, hq, hu, hlt]]
  · passumption

/-- In `ISigma₁`, any two remainders of the same dividend `b` and modulus `m` are equal. -/
fol_theorem remainder_unique : ISigma₁ ⊢
    ∀ r s b m, remainder r b m → remainder s b m → r = s := by
  pintro r s b m ⟨hrlt, q, hq⟩ ⟨hslt, u, hu⟩
  phave he : q = u :=
      le_antisymm(q, u)[quotient_ge(..)[hslt, hu, hq], quotient_ge(..)[hrlt, hq, hu]]
  prw [he] at hq
  papply add_left_cancel(r, s, m * u)
  prw [← hq, hu]

fol_theorem remainder_add_multiple : ISigma₁ ⊢
    ∀ r b m t, remainder r b m → remainder r (b + m * t) m := by
  pintro r b m t ⟨hlt, q, he⟩
  pconstructor
  · passumption
  · pexists q + t
    psubst he
    pring

fol_theorem remainder_add_divisible : ISigma₁ ⊢
    ∀ r b m d t, remainder r b m → divides m d →
    remainder r (b + d * t) m := by
  pintro r b m d t ⟨hlt, q, he⟩ ⟨u, hdq⟩
  pconstructor
  · passumption
  · pexists q + u * t
    psubst he
    psubst hdq
    pring

fol_theorem exists_common_multiple : ISigma₁ ⊢
    ∀ l, ∃ a, 0 < a ∧ ∀ i, i ≤ l → 0 < i → divides i a := by
  pintro l
  pinduction l
  · pexists 1
    pconstructor
    · pexact Q.zero_lt_succ(0)
    · pintro i hle hi
      pexact false_elim[not_lt_of_ge(0, i)[hle, hi]]
  · pintro k ⟨a, hapos, hall⟩
    pexists a * succ(k)
    pconstructor
    · pexact and_right[mul_pos_iff(a, succ(k)), ⟨hapos, Q.zero_lt_succ(k)⟩]
    · pintro i hle hi
      pcases and_left[le_iff_lt_or_eq(i, succ(k)), hle] with hik | he
      · pcases hall(i)[and_left[Q.lt_succ_iff_le(i, k), hik], hi] with ⟨q, he⟩
        pexists q * succ(k)
        prw [he, mul_assoc]
      · pexists a
        prw [he, mul_comm(a, succ(k))]

/-- For every `l`, some positive number is divisible by every `i` with `0 < i ≤ l`. -/
fol_theorem finite_common_multiple : ISigma₁ ⊢
    ∀ l, ∃ a, 0 < a ∧ ∀ i, 0 < i → i ≤ l → divides i a := by
  pintro l
  pcases exists_common_multiple(l) with ⟨a, ha, hall⟩
  pexists a
  pconstructor
  · pexact ha
  · pintro i hi hle
    pexact hall(i)[hle, hi]

end ISigma₁

extract_witness FOL.ISigma₁.divides_mul_right FOL.ISigma₁.quotient_ge FOL.ISigma₁.quotient_not_lt
  FOL.ISigma₁.remainder_self FOL.ISigma₁.remainder_total FOL.ISigma₁.remainder_unique
  FOL.ISigma₁.remainder_add_divisible FOL.ISigma₁.finite_common_multiple

end

end FOL
