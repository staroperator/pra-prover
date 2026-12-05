module

public import PRAProver.Library.FOL.Arithmetic.Tactic.Ring

/-!
# Divisibility and division with remainder in PA

This module defines divisibility and Euclidean remainder in the language of arithmetic and proves
their existence, uniqueness, and remainder-preservation properties in `PA`:

- `FOL.Arithmetic.divides a b` states that `b = a * q` for some `q`.
- `FOL.Arithmetic.remainder r b m` states that `r < m` and `b = m * q + r` for some quotient
  `q`.
- `FOL.PA.divides_refl`, `FOL.PA.divides_one`, `FOL.PA.divides_mul_right`, and
  `FOL.PA.divides_trans` establish basic divisibility properties.
- `FOL.PA.remainder_total` proves that every dividend `b` has a remainder modulo any positive `m`.
- `FOL.PA.remainder_unique` proves that the remainder of `b` modulo `m` is unique by comparing
  quotients (`FOL.PA.quotient_ge`).
- `FOL.PA.remainder_add_multiple` and `FOL.PA.remainder_add_divisible` show that adding a
  multiple of the modulus preserves a remainder.
-/

namespace FOL

pra

namespace Arithmetic

/-- `remainder r b m` states that `r` is the Euclidean remainder of `b` modulo `m`, defined as
`r < m ∧ ∃ q, b = m * q + r`. -/
fol_def remainder over Arithmetic : term → term → term → formula := fun r b m =>
  r < m ∧ ∃ q, b = m * q + r

/-- `divides a b` states that `a` divides `b`, defined as `∃ q, b = a * q`. -/
fol_def divides over Arithmetic : term → term → formula := fun a b => ∃ q, b = a * q

end Arithmetic

namespace PA

open Arithmetic

fol_theorem divides_refl : PA ⊢ ∀ a, divides a a := by
  pintro a
  pexact ⟨1, eq_symm[mul_one(a)]⟩

fol_theorem divides_one : PA ⊢ ∀ a, divides 1 a := by
  pintro a
  pexact ⟨a, eq_symm[one_mul(a)]⟩

fol_theorem divides_mul_right : PA ⊢
    ∀ a b c, divides a b → divides a (b * c) := by
  pintro a b c ⟨q, he⟩
  pexists q * c
  prw [he, mul_assoc]

fol_theorem divides_trans : PA ⊢
    ∀ a b c, divides a b → divides b c → divides a c := by
  pintro a b c ⟨q, he⟩ ⟨t, hf⟩
  pexists q * t
  prw [he, hf, mul_assoc]

fol_theorem remainder_self : PA ⊢ ∀ b m, b < m → remainder b b m := by
  pintro b m h
  pconstructor
  · passumption
  · pexists 0
    prw [Q.mul_zero, zero_add]

/-- In `PA`, every dividend `b` has a remainder modulo any positive modulus `m`. -/
fol_theorem remainder_total : PA ⊢ ∀ m b, 0 < m → ∃ r, remainder r b m := by
  pintro m b
  pinduction b
  · pintro hm
    pexists 0
    pexact remainder_self(0, m)[hm]
  · pintro k ih hm
    pcases ih[hm] with ⟨r, hlt, q, heq⟩
    phave he : succ(k) = m * q + succ(r)
    · prw [heq, Q.add_succ]
    pcases and_left[le_iff_lt_or_eq(succ(r), m), and_right[Q.succ_le_iff_lt(r, m), hlt]]
        with hsr | hse
    · pexact ⟨succ(r), hsr, q, he⟩
    · pexists 0
      pconstructor
      · passumption
      · pexists succ(q)
        prw [Q.mul_succ, Q.add_zero, he, hse]

fol_theorem quotient_not_lt : PA ⊢
    ∀ m b q r u s, r < m → b = m * q + r → b = m * u + s → ¬ q < u := by
  pintro m b q r u s hr hq hu hqu
  phave hupper : b < m * succ(q)
  · papply lt_of_eq_left(b, m * q + r, m * succ(q))[hq]
    pexact lt_of_eq_right(..)[and_right[add_lt_add_iff_left(r, m, m * q), hr],
        eq_symm[Q.mul_succ(m, q)]]
  phave hmul := mul_le_mul_left(succ(q), u, m)[and_right[Q.succ_le_iff_lt(q, u), hqu]]
  phave hlower : m * succ(q) ≤ b :=
      le_of_eq_right(..)[le_trans(..)[hmul, le_add_right(m * u, s)], eq_symm[hu]]
  pexact not_lt_of_ge(b, m * succ(q))[hlower, hupper]

fol_theorem quotient_ge : PA ⊢ ∀ m b q r u s, r < m → b = m * q + r → b = m * u + s → u ≤ q := by
  pintro m b q r u s hr hq hu
  pcases lt_or_ge(q, u) with hlt | hle
  · pexact false_elim[quotient_not_lt(m, b, q, r, u, s)[hr, hq, hu, hlt]]
  · passumption

/-- In `PA`, any two remainders of the same dividend `b` and modulus `m` are equal. -/
fol_theorem remainder_unique : PA ⊢
    ∀ r s b m, remainder r b m → remainder s b m → r = s := by
  pintro r s b m ⟨hrlt, q, hq⟩ ⟨hslt, u, hu⟩
  phave he : q = u :=
      le_antisymm(q, u)[quotient_ge(..)[hslt, hu, hq], quotient_ge(..)[hrlt, hq, hu]]
  prw [he] at hq
  papply add_left_cancel(r, s, m * u)
  prw [← hq, hu]

fol_theorem remainder_add_multiple : PA ⊢
    ∀ r b m t, remainder r b m → remainder r (b + m * t) m := by
  pintro r b m t ⟨hlt, q, he⟩
  pconstructor
  · passumption
  · pexists q + t
    psubst he
    pring

fol_theorem remainder_add_divisible : PA ⊢
    ∀ r b m d t, remainder r b m → divides m d →
    remainder r (b + d * t) m := by
  pintro r b m d t ⟨hlt, q, he⟩ ⟨u, hdq⟩
  pconstructor
  · passumption
  · pexists q + u * t
    psubst he
    psubst hdq
    pring

end PA

extract_witness FOL.PA.divides_mul_right FOL.PA.quotient_ge FOL.PA.quotient_not_lt
  FOL.PA.remainder_self FOL.PA.remainder_total FOL.PA.remainder_unique
  FOL.PA.remainder_add_divisible

end

end FOL
