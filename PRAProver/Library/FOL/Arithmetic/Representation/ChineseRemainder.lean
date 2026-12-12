module

public import PRAProver.Library.FOL.Arithmetic.Division
public import PRAProver.Library.FOL.Arithmetic.PA

/-!
# The Chinese remainder theorem for beta moduli

The modulus at index `i` is `Arithmetic.betaModulus c i = 1 + (i + 1) * c`. A formula
`p(i, r)` specifies which remainders `r` are allowed at that index. The goal is to find one
number whose remainder satisfies `p` at every index below a bound.

- `Arithmetic.bezout a m` states that `a * x = 1 + m * y` for some natural numbers `x` and `y`.
  Given this identity and a remainder `r < m`, `ISigma₁.exists_remainder_add_mul` shows how to
  add a multiple of `a` to a number to give it remainder `r` modulo `m`.
- `Arithmetic.remainderPrefix p c n b` says that the remainders of `b` satisfy `p` at the first
  `n` indices. To extend this to the next index, `ISigma₁.remainderPrefix_succ` adds a multiple
  of all the earlier moduli, so their remainders stay the same.
- `ISigma₁.chinese_remainder` assumes that each index below the bound has an allowed remainder
  and that `bezout` holds between the moduli at every pair of indices `i < j` below the bound.
  It proves the result for Σ₁ formulas `p`. `PA.chinese_remainder` allows any formula.
-/

namespace FOL

set_option pra.maxDepth 2048

pra

namespace Arithmetic

/-- `bezout a m` states that `a * x = 1 + m * y` for some natural numbers `x` and `y`.
The equation is oriented: the multiple of `a` exceeds the multiple of `m` by one.
In particular, `bezout 0 m` is always false.

These witnesses supply the modular inverse used in the Chinese remainder construction.
They let `exists_remainder_add_mul` choose a multiple of `a` to add to a number so that it has a
prescribed remainder modulo `m`, while preserving its remainders modulo divisors of `a`.
Using this witness condition directly lets the construction work in natural-number arithmetic
before developing general gcd theory and Bézout's theorem for coprime numbers. -/
fol_def bezout over Arithmetic : term → term → formula := fun a m =>
  ∃ x y, a * x = 1 + m * y

/-- `betaModulus c i` is the modulus at position `i` of a beta code with parameter `c`. -/
fol_def betaModulus over Arithmetic : term → term → term := fun c i => succ(succ(i) * c)

/-- `(remainderPrefix p c n b)` states that `b` supplies a residue satisfying `p` at each
index below `n`. -/
fol_def remainderPrefix over Arithmetic (p : formula of 2) : term → term → term → formula :=
  fun c n b =>
  ∀ i, i < n → ∃ r, p(i, r) ∧ remainder r b (betaModulus c i)

end Arithmetic

namespace ISigma₁

open Arithmetic

fol_theorem bezout_one : ISigma₁ ⊢ ∀ m, bezout 1 m := by
  pintro m
  pexists 1, 0
  pring

fol_theorem bezout_mul : ISigma₁ ⊢
    ∀ a b m, bezout a m → bezout b m → bezout (a * b) m := by
  pintro a b m ⟨x, y, he⟩ ⟨u, v, hf⟩
  pexists x * u, y + v + m * y * v
  ptrans a * x * (b * u)
  · pring
  · ptrans (1 + m * y) * (1 + m * v)
    · prw [he, hf]
    · pring

/-- Adjust a residue using a Bézout identity and a multiple with the required remainder. -/
fol_theorem remainder_adjust_eq : ISigma₁ ⊢ ∀ b d m r x y w,
    d * x = 1 + m * y → b + w = m * b + r → b + d * (x * w) = m * (b + y * w) + r := by
  pintro b d m r x y w he hw
  ptrans b + w + m * (y * w)
  · prw [← mul_assoc(d, x, w), he, right_distrib, one_mul, mul_assoc, add_assoc]
  · prw [hw, add_right_comm(m * b, r, m * (y * w)), left_distrib]

/-- Given `bezout d m` and `r < m`, some multiple `d * t` adjusts `b` so that
`b + d * t` has remainder `r` modulo `m`. -/
fol_theorem exists_remainder_add_mul : ISigma₁ ⊢
    ∀ b d m r, 0 < m → r < m → bezout d m → ∃ t,
    remainder r (b + d * t) m := by
  pintro b d m r hm hr ⟨x, y, he⟩
  pcases positive_predecessor(m)[hm] with ⟨k, hk⟩
  pexists x * (r + k * b)
  pconstructor
  · pexact hr
  · pexists b + y * (r + k * b)
    papply remainder_adjust_eq(b, d, m, r, x, y, r + k * b)[he]
    ptrans succ(k) * b + r
    · pring
    · prw [hk]

fol_theorem remainderPrefix_succ_add_mul (p : formula of 2) : ISigma₁ ⊢
    ∀ c k b d t r, remainderPrefix p c k b →
    (∀ i, i < k → divides (betaModulus c i) d) → p(k, r) →
    remainder r (b + d * t) (betaModulus c k) →
    remainderPrefix p c succ(k) (b + d * t) := by
  pintro c k b d t r hcode hmultiple hr hrem i hi
  pcases and_left[lt_succ_iff_lt_or_eq(i, k), hi] with hik | he
  · pcases hcode(i)[hik] with ⟨w, hpw, hremw⟩
    pexact ⟨w, hpw, remainder_add_divisible(..)[hremw, hmultiple(i)[hik]]⟩
  · psubst he
    pexact ⟨r, hr, hrem⟩

fol_theorem divides_betaModulus_mul_of_lt_succ : ISigma₁ ⊢
    ∀ c k d, (∀ i, i < k → divides (betaModulus c i) d) →
    ∀ i, i < succ(k) → divides (betaModulus c i) (d * (betaModulus c k)) := by
  pintro c k d h i hi
  pcases and_left[lt_succ_iff_lt_or_eq(i, k), hi] with hik | he
  · pexact divides_mul_right(betaModulus c i, d, betaModulus c k)[h(i)[hik]]
  · psubst he
    pexact ⟨d, mul_comm(d, betaModulus c k)⟩

fol_theorem bezout_mul_betaModulus_of_le : ISigma₁ ⊢
    ∀ c k l d, (∀ i j, i < j → j < l → (bezout (betaModulus c i)
    (betaModulus c j))) → (∀ j, k ≤ j → j < l → bezout d (betaModulus c j)) →
    ∀ j, succ(k) ≤ j → j < l → bezout (d * (betaModulus c k)) (betaModulus c j) := by
  pintro c k l d hpairs hfuture j hkj hjl
  phave hk : k ≤ j := le_trans(k, succ(k), j)[le_succ_self(k), hkj]
  phave hlt : k < j := and_left[Q.succ_le_iff_lt(k, j), hkj]
  pexact bezout_mul(d, betaModulus c k, betaModulus c j)[hfuture(j)[hk, hjl],
      hpairs(k, j)[hlt, hjl]]

/-- Pairwise Bézout relations give the multiplier needed at each stage of finite coding. -/
fol_theorem exists_divides_betaModulus_and_bezout : ISigma₁ ⊢
    ∀ c l n, (∀ i j, i < j → j < l → (bezout (betaModulus c i)
    (betaModulus c j))) → ∃ d, (∀ i, i < n → divides (betaModulus c i) d) ∧
    ∀ j, n ≤ j → j < l → bezout d (betaModulus c j) := by
  pintro c l n
  pintro hpairs
  phave allProducts : ∀ k, ∃ d, (∀ i, i < k → divides (betaModulus c i) d) ∧
      ∀ j, j < l → k ≤ j → bezout d (betaModulus c j)
  · pintro k
    pinduction k
    · pexists 1
      pconstructor
      · pintro i hi
        pexact false_elim[Q.not_lt_zero(i)[hi]]
      · pintro j hjl hj
        pexact bezout_one(betaModulus c j)
    · pintro k ⟨d, hmultiple, hfuture⟩
      pexists d * betaModulus c k
      pconstructor
      · pexact divides_betaModulus_mul_of_lt_succ(c, k, d)[hmultiple]
      · pintro j hjl hkj
        phave future : ∀ i, k ≤ i → i < l → bezout d (betaModulus c i)
        · pintro i hki hil
          pexact hfuture(i)[hil, hki]
        pexact bezout_mul_betaModulus_of_le(c, k, l, d)[hpairs, future](j)[hkj, hjl]
  pcases allProducts(n) with ⟨d, hm, hf⟩
  pexists d
  pconstructor
  · pexact hm
  · pintro j hj hjl
    pexact hf(j)[hjl, hj]

fol_theorem remainderPrefix_zero (p : formula of 2) : ISigma₁ ⊢
    ∀ c, ∃ b, remainderPrefix p c 0 b := by
  pintro c
  pexists 0
  pintro i hi
  pexact false_elim[Q.not_lt_zero(i)[hi]]

fol_theorem remainderPrefix_succ_of_bezout (p : formula of 2) : ISigma₁ ⊢
    ∀ c k b d r, remainderPrefix p c k b →
    (∀ i, i < k → divides (betaModulus c i) d) →
    bezout d (betaModulus c k) → p(k, r) → r <
    betaModulus c k → ∃ b, remainderPrefix p c succ(k) b := by
  pintro c k b d r hcode hmultiple hbezout hpr hrlt
  pcases exists_remainder_add_mul(b, d, betaModulus c k, r)[Q.zero_lt_succ(succ(k) * c), hrlt,
      hbezout] with ⟨t, ht⟩
  pexists b + d * t
  pexact (remainderPrefix_succ_add_mul (fun i r => p(i, r)))(c, k, b, d, t, r)[hcode,
      hmultiple, hpr, ht]

fol_theorem remainderPrefix_succ (p : formula of 2) : ISigma₁ ⊢
    ∀ c l k, (∀ i j, i < j → j < l → (bezout (betaModulus c i)
    (betaModulus c j))) → k < l → (∃ r, p(k, r) ∧ r < betaModulus c k) →
    (∃ b, remainderPrefix p c k b) → ∃ b, remainderPrefix p c succ(k) b := by
  pintro c l k hpairs hkl ⟨r, hpr, hrlt⟩ ⟨b, hb⟩
  pcases exists_divides_betaModulus_and_bezout(c, l, k)[hpairs] with ⟨d, hmultiple, hfuture⟩
  pexact (remainderPrefix_succ_of_bezout (fun i r => p(i, r)))(c, k, b, d, r)[hb, hmultiple,
      hfuture(k)[le_refl(k), hkl], hpr, hrlt]

/-- Suppose each modulus below the index bound has a remainder allowed by the Σ₁ formula `p`,
and the moduli satisfy the pairwise Bézout identities. Then some number has an allowed
remainder at every index below the bound. -/
theorem chinese_remainder (p : Nat) : isSigma₁ p = 1 →
    (ISigma₁ ⊢ ∀ c l, (∀ i, i < l → ∃ r, ${p}(i, r) ∧ r < betaModulus c i) →
      (∀ i j, i < j → j < l → bezout (betaModulus c i) (betaModulus c j)) →
      ∃ b, remainderPrefix ${p} c l b) := by
  intro hp
  pintro c l choices pairs
  phave prefixes : ∀ k, k ≤ l → ∃ b, remainderPrefix ${p} c k b
  · pintro k
    pinduction k
    · pintro _
      pexact (remainderPrefix_zero ${p})(c)
    · pintro k ih hk
      phave hkl := and_left[Q.succ_le_iff_lt(k, l), hk]
      pexact (remainderPrefix_succ ${p})(c, l, k)[pairs, hkl, choices(k)[hkl],
        ih[le_of_lt(k, l)[hkl]]]
  pexact prefixes(l)[le_refl(l)]

end ISigma₁

namespace PA

open Arithmetic

fol_theorem remainderPrefix_total (p : formula of 2) : PA ⊢
    ∀ c l n, (∀ i, i < l → ∃ r, p(i, r) ∧ r < betaModulus c i) → (∀ i j, i < j → j <
    l → bezout (betaModulus c i) (betaModulus c j)) → n
    ≤ l → ∃ b, remainderPrefix p c n b := by
  pintro c l n hchoices hpairs hn
  pinduction n using PA.bounded_induction(l)
  · papply (ISigma₁.remainderPrefix_zero (fun i r => p(i, r)))(c)
  · pintro k hkl ih
    pexact (ISigma₁.remainderPrefix_succ (fun i r => p(i, r)))(c, l, k)[hpairs, hkl,
        hchoices(k)[hkl], ih]
  · pexact hn

/-- PA realizes a finite family of admissible residues by one number. -/
fol_theorem chinese_remainder (p : formula of 2) : PA ⊢
    ∀ c l, (∀ i, i < l → ∃ r, p(i, r) ∧ r < betaModulus c i) → (∀ i j, i < j → j < l
    → bezout (betaModulus c i) (betaModulus c j)) → ∃ b,
    remainderPrefix p c l b := by
  pintro c l hchoices hpairs
  pexact (PA.remainderPrefix_total (fun i r => p(i, r)))(c, l, l)[hchoices, hpairs,
      ISigma₁.le_refl(l)]

end PA

extract_witness FOL.PA.chinese_remainder FOL.ISigma₁.remainderPrefix_succ_add_mul
  FOL.ISigma₁.remainderPrefix_succ FOL.ISigma₁.remainderPrefix_succ_of_bezout
  FOL.PA.remainderPrefix_total
  FOL.ISigma₁.remainderPrefix_zero FOL.ISigma₁.bezout_mul_betaModulus_of_le
  FOL.ISigma₁.exists_divides_betaModulus_and_bezout FOL.ISigma₁.divides_betaModulus_mul_of_lt_succ
  FOL.ISigma₁.exists_remainder_add_mul FOL.ISigma₁.bezout_mul FOL.ISigma₁.bezout_one

end

end FOL
