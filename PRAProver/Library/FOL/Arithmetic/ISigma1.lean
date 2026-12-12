module

public import PRAProver.Library.FOL.Arithmetic.Hierarchy
public import PRAProver.Library.FOL.Arithmetic.Q

/-!
# Arithmetic in IΣ₁

- `ISigma₁.zero_or_succ` proves by Σ₁ induction that every number is zero or a successor.
  This gives `Q.subtheory_ISigma₁`, since the other axioms of Q belong to `ArithmeticBase`.
- Addition and multiplication are associative and commutative, and multiplication distributes
  over addition. `ISigma₁.add_left_cancel` and `ISigma₁.add_right_cancel` give cancellation for
  addition.
- `ISigma₁.le_total` compares any two numbers. `ISigma₁.lt_iff_le_not_ge` characterizes strict
  order in terms of `≤`. Addition and multiplication preserve `≤`.
-/

namespace FOL

pra

namespace ISigma₁

open Arithmetic

fol_theorem zero_or_succ : ISigma₁ ⊢ ∀ x, x = 0 ∨ ∃ y, x = succ(y) := by
  pintro x
  pinduction x
  · pleft
    prefl
  · pintro k ih
    pright
    pexact ⟨k, rfl⟩

end ISigma₁

namespace Q

open Arithmetic

/-- Every theorem of `Q` is a theorem of `ISigma₁`. -/
theorem subtheory_ISigma₁ : Subtheory language isAxiomOf ISigma₁.isAxiomOf := by
  rcases ISigma₁.zero_or_succ with ⟨p, hp⟩
  apply subtheory_of_isProofOf language isAxiomOf ISigma₁.isAxiomOf
    (fun A w => ite (ArithmeticBase.isAxiomOf A w) (Proof.hypothesis A w) p)
  intro A w h
  by_cases parent : ArithmeticBase.isAxiomOf A w = 0
  · rw [parent, ite_zero]
    have hz : IsBool 0 := by left; rfl
    rw [isAxiomOf, parent, bor_eq_one_of_bool _ _ hz (bor_bool _ _),
      bor_eq_one_of_bool _ _ (band_bool _ _) hz] at h
    rcases h with h | h | h
    · exact false_elim (zero_ne_succ 0 h)
    · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
      rw [and_left (eqb_eq_one _ _) (and_right both)]
      exact hp
    · exact false_elim (zero_ne_succ 0 h)
  · rw [ite_of_ne_zero _ _ _ parent]
    have accepted := ISigma₁.isAxiomOf_of_parent A w
      (and_right (bool_eq_one _ (bor_bool _ _)) parent)
    exact ⟨isProof_hypothesis language ISigma₁.isAxiomOf A w accepted,
      Proof.conclusion_hypothesis A w⟩

register_fol_subtheory subtheory_ISigma₁

end Q

namespace ISigma₁

open Arithmetic

fol_theorem zero_add : ISigma₁ ⊢ ∀ y, 0 + y = y := by
  pintro y
  pinduction y
  · prw [ArithmeticBase.add_zero]
  · pintro k ih
    prw [ArithmeticBase.add_succ, ih]

fol_theorem succ_add : ISigma₁ ⊢ ∀ x y, succ(x) + y = succ(x + y) := by
  pintro x y
  pinduction y
  · prw [ArithmeticBase.add_zero]
  · pintro k ih
    prw [ArithmeticBase.add_succ, ih]

fol_theorem add_assoc : ISigma₁ ⊢ ∀ x y z, x + y + z = x + (y + z) := by
  pintro x y z
  pinduction z
  · prw [ArithmeticBase.add_zero]
  · pintro k ih
    prw [ArithmeticBase.add_succ, ih]

fol_theorem add_comm : ISigma₁ ⊢ ∀ x y, x + y = y + x := by
  pintro x y
  pinduction y
  · prw [ArithmeticBase.add_zero, zero_add]
  · pintro k ih
    prw [ArithmeticBase.add_succ, ih, succ_add]

fol_theorem one_add_comm : ISigma₁ ⊢ free x | 1 + x = x + 1 := by
  pexact add_comm(1, x)

fol_theorem one_add : ISigma₁ ⊢ ∀ x, 1 + x = succ(x) := by
  pintro x
  prw [add_comm(1, x), ArithmeticBase.add_succ, ArithmeticBase.add_zero]

fol_theorem add_right_comm : ISigma₁ ⊢ ∀ x y z, x + y + z = x + z + y := by
  pintro x y z
  prw [add_assoc, add_comm(y, z)]

fol_theorem add_left_comm : ISigma₁ ⊢ ∀ x y z, x + (y + z) = y + (x + z) := by
  pintro x y z
  prw [← add_assoc, add_comm(x, y)]

fol_theorem add_right_cancel : ISigma₁ ⊢ ∀ x y z, x + z = y + z → x = y := by
  pintro x y z
  pinduction z
  · pintro h
    prw [ArithmeticBase.add_zero, h]
  · pintro k ih h
    papply ih
    papply Q.succ_inj(x + k, y + k)
    prw [ArithmeticBase.add_succ, h]

fol_theorem add_left_cancel : ISigma₁ ⊢ ∀ x y z, z + x = z + y → x = y := by
  pintro x y z h
  papply ISigma₁.add_right_cancel(x, y, z)
  prw [add_comm(z, x), add_comm(z, y), h]

fol_theorem zero_mul : ISigma₁ ⊢ ∀ y, 0 * y = 0 := by
  pintro y
  pinduction y
  · prw [ArithmeticBase.mul_zero]
  · pintro k ih
    prw [ArithmeticBase.mul_succ, ih, ArithmeticBase.add_zero]

fol_theorem succ_mul : ISigma₁ ⊢ ∀ x y, succ(x) * y = x * y + y := by
  pintro x y
  pinduction y
  · prw [ArithmeticBase.mul_zero, ArithmeticBase.add_zero]
  · pintro k ih
    prw [ArithmeticBase.mul_succ, ih, ArithmeticBase.add_succ, add_right_comm(x * k, k, x)]

fol_theorem mul_comm : ISigma₁ ⊢ ∀ x y, x * y = y * x := by
  pintro x y
  pinduction y
  · prw [ArithmeticBase.mul_zero, zero_mul]
  · pintro k ih
    prw [ArithmeticBase.mul_succ, succ_mul, ih]

fol_theorem one_mul : ISigma₁ ⊢ ∀ y, 1 * y = y := by
  pintro y
  pinduction y
  · prw [ArithmeticBase.mul_zero]
  · pintro k ih
    prw [ArithmeticBase.mul_succ, ih, ArithmeticBase.add_succ, ArithmeticBase.add_zero]

fol_theorem mul_add : ISigma₁ ⊢ ∀ x y z, x * (y + z) = x * y + x * z := by
  pintro x y z
  pinduction z
  · prw [ArithmeticBase.add_zero, ArithmeticBase.mul_zero]
  · pintro k ih
    prw [ArithmeticBase.add_succ, ArithmeticBase.mul_succ, ih, add_assoc]

fol_theorem left_distrib : ISigma₁ ⊢ ∀ x y z, x * (y + z) = x * y + x * z := by
  pexact mul_add

fol_theorem right_distrib : ISigma₁ ⊢ ∀ x y z, (x + y) * z = x * z + y * z := by
  pintro x y z
  prw [mul_comm(x + y, z), mul_comm(x, z), mul_comm(y, z), mul_add]

fol_theorem mul_assoc : ISigma₁ ⊢ ∀ x y z, x * y * z = x * (y * z) := by
  pintro x y z
  pinduction z
  · prw [ArithmeticBase.mul_zero]
  · pintro k ih
    prw [ArithmeticBase.mul_succ, ih, mul_add]

fol_theorem mul_right_comm : ISigma₁ ⊢ ∀ x y z, x * y * z = x * z * y := by
  pintro x y z
  prw [mul_assoc, mul_comm(y, z)]

fol_theorem mul_one : ISigma₁ ⊢ ∀ x, x * 1 = x := by
  pintro x
  prw [ArithmeticBase.mul_succ, ArithmeticBase.mul_zero, zero_add]

fol_theorem le_refl : ISigma₁ ⊢ ∀ x, x ≤ x := by
  pintro x
  papply Q.le_of_add_eq(0, _, _)
  prw [zero_add]

fol_theorem le_trans : ISigma₁ ⊢ ∀ x y z, x ≤ y → y ≤ z → x ≤ z := by
  pintro x y z hxy hyz
  pcases ArithmeticBase.exists_add_of_le(..)[hxy] with ⟨a, ha⟩
  pcases ArithmeticBase.exists_add_of_le(..)[hyz] with ⟨b, hb⟩
  papply Q.le_of_add_eq(b + a, _, _)
  prw [add_assoc, ha, hb]

fol_theorem le_succ_self : ISigma₁ ⊢ ∀ x, x ≤ succ(x) := by
  pintro x
  papply Q.le_of_add_eq(1, _, _)
  prw [one_add]

fol_theorem lt_succ_self : ISigma₁ ⊢ ∀ x, x < succ(x) := by
  pintro x
  pexact le_refl(x)

fol_theorem le_antisymm : ISigma₁ ⊢ ∀ x y, x ≤ y → y ≤ x → x = y := by
  pintro x y hxy hyx
  pcases ArithmeticBase.exists_add_of_le(..)[hxy] with ⟨a, ha⟩
  pcases ArithmeticBase.exists_add_of_le(..)[hyx] with ⟨b, hb⟩
  phave hsum : b + a = 0
  · papply ISigma₁.add_right_cancel(b + a, 0, x)
    prw [add_assoc, ha, hb, zero_add]
  pcases and_left[Q.add_eq_zero_iff(b, a), hsum] with ⟨hb0, ha0⟩
  prw [ha0, zero_add, ha]

fol_theorem lt_iff_le_not_ge : ISigma₁ ⊢ ∀ x y, x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  pintro x y
  pconstructor
  · pintro h
    pcases ArithmeticBase.exists_add_of_lt(..)[h] with ⟨a, ha⟩
    pconstructor
    · papply Q.le_of_add_eq(succ(a), _, _)
      prw [succ_add, ArithmeticBase.add_succ, ha]
    · pintro h
      pcases ArithmeticBase.exists_add_of_le(..)[h] with ⟨b, hb⟩
      papply ArithmeticBase.succ_ne_zero(b + a)
      papply ISigma₁.add_right_cancel(succ(b + a), 0, x)
      phave hs : b + a + succ(x) = x
      · prw [add_assoc, ha, hb]
      prw [hs, succ_add, ArithmeticBase.add_succ, zero_add]
  · pintro ⟨hle, hng⟩
    pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨a, ha⟩
    pcases Q.zero_or_succ(a) with ha0 | ⟨b, hb⟩
    · pexfalso
      papply hng
      papply Q.le_of_add_eq(0, _, _)
      prw [ha0, zero_add, ha]
    · papply Q.lt_of_add_eq(b, _, _)
      prw [hb, ha, succ_add, ArithmeticBase.add_succ]

fol_theorem le_total : ISigma₁ ⊢ ∀ x y, x ≤ y ∨ y ≤ x := by
  pintro x y
  pinduction x
  · pexact or_left[Q.zero_le(y)]
  · pintro k (hky | hyk)
    · pcases ArithmeticBase.exists_add_of_le(..)[hky] with ⟨a, ha⟩
      pcases Q.zero_or_succ(a) with ha0 | ⟨b, hb⟩
      · pright
        papply Q.le_of_add_eq(1, _, _)
        prw [ha0, ha, zero_add, one_add]
      · pleft
        papply Q.le_of_add_eq(b, _, _)
        prw [hb, ha, succ_add, ArithmeticBase.add_succ]
    · pexact or_right[le_trans(y, k, succ(k))[hyk, le_succ_self(k)]]

fol_theorem le_succ_of_le : ISigma₁ ⊢ ∀ x y, x ≤ y → x ≤ succ(y) := by
  pintro x y h
  pexact le_trans(x, y, succ(y))[h, le_succ_self(y)]

fol_theorem lt_succ_of_lt : ISigma₁ ⊢ ∀ x y, x < y → x < succ(y) := by
  pintro x y
  pintro h
  pexact and_left[and_left[lt_iff_le_not_ge(x, y), h]]

fol_theorem add_le_add : ISigma₁ ⊢ ∀ x y z w, x ≤ y → z ≤ w → x + z ≤ y + w := by
  pintro x y z w hxy hzw
  pcases ArithmeticBase.exists_add_of_le(..)[hxy] with ⟨a, ha⟩
  pcases ArithmeticBase.exists_add_of_le(..)[hzw] with ⟨b, hb⟩
  papply Q.le_of_add_eq(a + b, _, _)
  prw [← add_assoc, add_right_comm(a, b, x), ← ha, ← hb]

fol_theorem add_le_add_iff_left : ISigma₁ ⊢ ∀ x y z, z + x ≤ z + y ↔ x ≤ y := by
  pintro x y z
  pconstructor
  · pintro h
    pcases ArithmeticBase.exists_add_of_le(..)[h] with ⟨a, ha⟩
    papply Q.le_of_add_eq(a, _, _)
    papply ISigma₁.add_left_cancel(a + x, y, z)
    prw [add_left_comm(z, a, x), ha]
  · pintro h
    pexact add_le_add(z, z, x, y)[le_refl(z), h]

fol_theorem add_le_add_iff_right : ISigma₁ ⊢ ∀ x y z, x + z ≤ y + z ↔ x ≤ y := by
  pintro x y z
  pconstructor
  · pintro h
    pcases ArithmeticBase.exists_add_of_le(..)[h] with ⟨a, ha⟩
    papply Q.le_of_add_eq(a, _, _)
    papply ISigma₁.add_right_cancel(a + x, y, z)
    prw [add_assoc, ha]
  · pintro h
    pexact add_le_add(x, y, z, z)[h, le_refl(z)]

fol_theorem le_add_of_le_left : ISigma₁ ⊢ ∀ x y z, x ≤ y → x ≤ z + y := by
  pintro x y z h
  pcases ArithmeticBase.exists_add_of_le(..)[h] with ⟨a, ha⟩
  papply Q.le_of_add_eq(z + a, _, _)
  prw [add_assoc, ha]

fol_theorem le_add_of_le_right : ISigma₁ ⊢ ∀ x y z, x ≤ y → x ≤ y + z := by
  pintro x y z h
  pcases ArithmeticBase.exists_add_of_le(..)[h] with ⟨a, ha⟩
  papply Q.le_of_add_eq(a + z, _, _)
  prw [add_right_comm(a, z, x), ha]

fol_theorem le_add_left : ISigma₁ ⊢ ∀ x y, x ≤ y + x := by
  pintro x y
  pexact Q.le_of_add_eq(y, _, _)[rfl]

fol_theorem le_add_right : ISigma₁ ⊢ ∀ x y, x ≤ x + y := by
  pintro x y
  pexact Q.le_of_add_eq(y, _, _)[add_comm(y, x)]

fol_theorem add_lt_add_of_le_of_lt : ISigma₁ ⊢ ∀ x y z w, x ≤ y → z < w → x + z < y + w := by
  pintro x y z w hxy hzw
  pcases ArithmeticBase.exists_add_of_le(..)[hxy] with ⟨a, ha⟩
  pcases ArithmeticBase.exists_add_of_lt(..)[hzw] with ⟨b, hb⟩
  papply Q.lt_of_add_eq(a + b, _, _)
  prw [ArithmeticBase.add_succ, ← add_assoc, add_right_comm(a, b, x), ← ha, ← hb]

fol_theorem add_lt_add_of_lt_of_le : ISigma₁ ⊢ ∀ x y z w, x < y → z ≤ w → x + z < y + w := by
  pintro x y z w hxy hzw
  pcases ArithmeticBase.exists_add_of_lt(..)[hxy] with ⟨a, ha⟩
  pcases ArithmeticBase.exists_add_of_le(..)[hzw] with ⟨b, hb⟩
  papply Q.lt_of_add_eq(a + b, _, _)
  prw [succ_add, ArithmeticBase.add_succ, ← add_assoc, add_right_comm(a, b, x), ← ha, ← hb]

fol_theorem lt_add_of_lt_left : ISigma₁ ⊢ ∀ x y z, x < y → x < z + y := by
  pintro x y z
  prw [← Q.succ_le_iff_lt(x, y), ← Q.succ_le_iff_lt(x, z + y)]
  pexact le_add_of_le_left(succ(x), y, z)

fol_theorem lt_add_of_lt_right : ISigma₁ ⊢ ∀ x y z, x < y → x < y + z := by
  pintro x y z
  prw [← Q.succ_le_iff_lt(x, y), ← Q.succ_le_iff_lt(x, y + z)]
  pexact le_add_of_le_right(succ(x), y, z)

fol_theorem mul_le_mul : ISigma₁ ⊢ ∀ x y z w, x ≤ y → z ≤ w → x * z ≤ y * w := by
  pintro x y z w hxy hzw
  pcases ArithmeticBase.exists_add_of_le(..)[hxy] with ⟨a, ha⟩
  pcases ArithmeticBase.exists_add_of_le(..)[hzw] with ⟨b, hb⟩
  papply Q.le_of_add_eq(a * b + x * b + a * z, _, _)
  prw [add_assoc, left_distrib(a + x, b, z), right_distrib, ← ha, ← hb]

fol_theorem mul_le_mul_left : ISigma₁ ⊢ ∀ x y z, x ≤ y → z * x ≤ z * y := by
  pintro x y z h
  pexact mul_le_mul(z, z, x, y)[le_refl(z), h]

fol_theorem mul_le_mul_right : ISigma₁ ⊢ ∀ x y z, x ≤ y → x * z ≤ y * z := by
  pintro x y z h
  pexact mul_le_mul(x, y, z, z)[h, le_refl(z)]

fol_theorem le_iff_lt_or_eq : ISigma₁ ⊢ ∀ x y, x ≤ y ↔ x < y ∨ x = y := by
  pintro x y
  pconstructor
  · pintro h
    pcontradiction
    pintro hn
    phave hng : ¬ y ≤ x
    · pintro hback
      pexact hn[or_right[le_antisymm(x, y)[h, hback]]]
    pexact hn[or_left[and_right[lt_iff_le_not_ge(x, y), ⟨h, hng⟩]]]
  · pintro (hlt | he)
    · pexact and_left[and_left[lt_iff_le_not_ge(x, y), hlt]]
    · prw [he]
      pexact le_refl(y)

fol_theorem lt_succ_iff_lt_or_eq : ISigma₁ ⊢ ∀ x y, x < succ(y) ↔ x < y ∨ x = y := by
  pintro x y
  pexact le_iff_lt_or_eq(x, y)

fol_theorem succ_not_le_self : ISigma₁ ⊢ ∀ x, ¬ succ(x) ≤ x := by
  pintro x h
  pcases and_left[lt_iff_le_not_ge(x, x), and_left[Q.succ_le_iff_lt(x, x), h]] with ⟨hy, hn⟩
  pcontradiction

fol_theorem succ_ne_self : ISigma₁ ⊢ ∀ x, succ(x) ≠ x := by
  pintro x h
  papply succ_not_le_self(x)
  papply Q.le_of_add_eq(0, _, _)
  prw [zero_add, h]

fol_theorem lt_of_lt_of_le : ISigma₁ ⊢ ∀ x y z, x < y → y ≤ z → x < z := by
  pintro x y z
  prw [← Q.succ_le_iff_lt(x, y), ← Q.succ_le_iff_lt(x, z)]
  pexact le_trans(succ(x), y, z)

fol_theorem lt_of_le_of_lt : ISigma₁ ⊢ ∀ x y z, x ≤ y → y < z → x < z := by
  pintro x y z hxy hyz
  papply and_left[Q.succ_le_iff_lt(x, z)]
  pexact le_trans(succ(x), succ(y), z)[and_right[Q.succ_le_succ_iff(x, y), hxy],
    and_right[Q.succ_le_iff_lt(y, z), hyz]]

fol_theorem pos_of_lt : ISigma₁ ⊢ ∀ x y, x < y → 0 < y := by
  pintro x y h
  pexact lt_of_le_of_lt(0, x, y)[Q.zero_le(x), h]

fol_theorem zero_or_pos : ISigma₁ ⊢ ∀ x, x = 0 ∨ 0 < x := by
  pintro x
  pcases Q.zero_or_succ(x) with h | ⟨a, ha⟩
  · pexact or_left[h]
  · pright
    papply Q.lt_of_add_eq(a, _, _)
    prw [Q.add_one, ha]

fol_theorem add_lt_add_iff_left : ISigma₁ ⊢ ∀ x y z, z + x < z + y ↔ x < y := by
  pintro x y z
  pconstructor
  · pintro h
    pcases ArithmeticBase.exists_add_of_lt(..)[h] with ⟨a, ha⟩
    papply Q.lt_of_add_eq(a, _, _)
    papply ISigma₁.add_left_cancel(a + succ(x), y, z)
    prw [add_left_comm(z, a, succ(x)), ArithmeticBase.add_succ, ha]
  · pintro h
    pexact add_lt_add_of_le_of_lt(z, z, x, y)[le_refl(z), h]

fol_theorem add_lt_add_iff_right : ISigma₁ ⊢ ∀ x y z, x + z < y + z ↔ x < y := by
  pintro x y z
  pconstructor
  · pintro h
    pcases ArithmeticBase.exists_add_of_lt(..)[h] with ⟨a, ha⟩
    papply Q.lt_of_add_eq(a, _, _)
    papply ISigma₁.add_right_cancel(a + succ(x), y, z)
    prw [add_assoc, succ_add, ha]
  · pintro h
    pexact add_lt_add_of_lt_of_le(x, y, z, z)[h, le_refl(z)]

fol_theorem lt_add_of_pos_left : ISigma₁ ⊢ ∀ x z, 0 < z → x < z + x := by
  pintro x z h
  pcases ArithmeticBase.exists_add_of_lt(..)[h] with ⟨a, ha⟩
  papply Q.lt_of_add_eq(a, _, _)
  prw [Q.add_one, ← ha, ArithmeticBase.add_succ, succ_add]

fol_theorem lt_add_of_pos_right : ISigma₁ ⊢ ∀ x z, 0 < z → x < x + z := by
  pintro x z h
  pcases ArithmeticBase.exists_add_of_lt(..)[h] with ⟨a, ha⟩
  papply Q.lt_of_add_eq(a, _, _)
  prw [add_comm(x, z), Q.add_one, ← ha, ArithmeticBase.add_succ, succ_add]

fol_theorem le_mul_of_le_left : ISigma₁ ⊢ ∀ x y z, 0 < z → x ≤ y → x ≤ z * y := by
  pintro x y z hz hxy
  phave h := mul_le_mul(1, z, x, y)[and_right[Q.one_le_iff_zero_lt(z), hz], hxy]
  prw [one_mul] at h
  pexact h

fol_theorem le_mul_of_le_right : ISigma₁ ⊢ ∀ x y z, 0 < z → x ≤ y → x ≤ y * z := by
  pintro x y z hz hxy
  phave h := mul_le_mul(x, y, 1, z)[hxy, and_right[Q.one_le_iff_zero_lt(z), hz]]
  prw [mul_one] at h
  pexact h

fol_theorem le_mul_left : ISigma₁ ⊢ ∀ x z, 0 < z → x ≤ z * x := by
  pintro x z hz
  pexact le_mul_of_le_left(x, x, z)[hz, le_refl(x)]

fol_theorem le_mul_right : ISigma₁ ⊢ ∀ x z, 0 < z → x ≤ x * z := by
  pintro x z hz
  pexact le_mul_of_le_right(x, x, z)[hz, le_refl(x)]

fol_theorem mul_lt_mul_left : ISigma₁ ⊢ ∀ x y z, 0 < z → x < y → z * x < z * y := by
  pintro x y z hz hxy
  papply lt_of_lt_of_le(z * x, z * succ(x), z * y)
  · pcases ArithmeticBase.exists_add_of_lt(..)[hz] with ⟨a, ha⟩
    papply Q.lt_of_add_eq(a, _, _)
    ptrans succ(a) + z * x
    · prw [ArithmeticBase.add_succ, succ_add]
    · prw [Q.add_one, ha, ArithmeticBase.mul_succ, add_comm(z, z * x)]
  · pexact mul_le_mul_left(succ(x), y, z)[and_right[Q.succ_le_iff_lt(x, y), hxy]]

fol_theorem mul_lt_mul_right : ISigma₁ ⊢ ∀ x y z, 0 < z → x < y → x * z < y * z := by
  pintro x y z hz hxy
  phave h := mul_lt_mul_left(x, y, z)[hz, hxy]
  prw [mul_comm(z, x), mul_comm(z, y)] at h
  pexact h

fol_theorem lt_mul_left : ISigma₁ ⊢ ∀ x z, 0 < x → 1 < z → x < z * x := by
  pintro x z hx hz
  phave h := mul_lt_mul_right(1, z, x)[hx, hz]
  prw [one_mul] at h
  pexact h

fol_theorem lt_mul_right : ISigma₁ ⊢ ∀ x z, 0 < x → 1 < z → x < x * z := by
  pintro x z hx hz
  phave h := mul_lt_mul_left(1, z, x)[hx, hz]
  prw [mul_one] at h
  pexact h

fol_theorem mul_le_mul_iff_left : ISigma₁ ⊢ ∀ x y z, 0 < z → (z * x ≤ z * y ↔ x ≤ y) := by
  pintro x y z hz
  pconstructor
  · pintro hp
    pcontradiction
    pintro hn
    pcases le_total(x, y) with hxy | hyx
    · pexact hn[hxy]
    · phave hlt : z * y < z * x :=
          mul_lt_mul_left(y, x, z)[hz, and_right[lt_iff_le_not_ge(y, x), ⟨hyx, hn⟩]]
      pexact and_right[and_left[lt_iff_le_not_ge(z * y, z * x), hlt], hp]
  · pexact mul_le_mul_left(x, y, z)

fol_theorem mul_le_mul_iff_right : ISigma₁ ⊢ ∀ x y z, 0 < z → (x * z ≤ y * z ↔ x ≤ y) := by
  pintro x y z hz
  pconstructor
  · pintro h
    papply and_left[mul_le_mul_iff_left(x, y, z)[hz]]
    prw [mul_comm(z, x), mul_comm(z, y)]
    pexact h
  · pexact mul_le_mul_right(x, y, z)

fol_theorem mul_pos_iff : ISigma₁ ⊢ ∀ x y, 0 < x * y ↔ 0 < x ∧ 0 < y := by
  pintro x y
  pconstructor
  · pintro hp
    pcases zero_or_pos(x) with hx | hx
    · prw [hx, zero_mul] at hp
      pexact false_elim[Q.not_lt_zero(0)[hp]]
    · pcases zero_or_pos(y) with hy | hy
      · prw [hy, ArithmeticBase.mul_zero] at hp
        pexact false_elim[Q.not_lt_zero(0)[hp]]
      · pexact ⟨hx, hy⟩
  · pintro ⟨hx, hy⟩
    phave h := mul_le_mul(1, x, 1, y)[and_right[Q.one_le_iff_zero_lt(x), hx],
      and_right[Q.one_le_iff_zero_lt(y), hy]]
    prw [one_mul] at h
    pexact and_left[Q.one_le_iff_zero_lt(x * y), h]

fol_theorem mul_eq_zero_iff : ISigma₁ ⊢ ∀ x y, x * y = 0 ↔ x = 0 ∨ y = 0 := by
  pintro x y
  pconstructor
  · pintro h
    pcases Q.zero_or_succ(x) with hx | ⟨a, ha⟩
    · pexact or_left[hx]
    · pcases Q.zero_or_succ(y) with hy | ⟨b, hb⟩
      · pexact or_right[hy]
      · prw [ha, hb, ArithmeticBase.mul_succ, ArithmeticBase.add_succ] at h
        pexact false_elim[ArithmeticBase.succ_ne_zero(succ(a) * b + a)[h]]
  · pintro (hx | hy)
    · prw [hx, zero_mul]
    · prw [hy, ArithmeticBase.mul_zero]

fol_theorem mul_eq_one_iff : ISigma₁ ⊢ ∀ x y, x * y = 1 ↔ x = 1 ∧ y = 1 := by
  pintro x y
  pconstructor
  · pintro h
    phave positive : 0 < x ∧ 0 < y
    · papply mul_pos_iff(x, y)
      papply Q.lt_of_add_eq(0, _, _)
      prw [ArithmeticBase.add_succ, ArithmeticBase.add_zero, h]
    pcases positive with ⟨hx, hy⟩
    pconstructor
    · phave hle := le_mul_right(x, y)[hy]
      prw [h] at hle
      pexact le_antisymm(x, 1)[hle, and_right[Q.one_le_iff_zero_lt(x), hx]]
    · phave hle := le_mul_left(y, x)[hx]
      prw [h] at hle
      pexact le_antisymm(y, 1)[hle, and_right[Q.one_le_iff_zero_lt(y), hy]]
  · pintro ⟨hx, hy⟩
    prw [hx, hy, mul_one]

fol_theorem lt_irrefl : ISigma₁ ⊢ ∀ x, ¬ x < x := by
  pintro x h
  pexact and_right[and_left[lt_iff_le_not_ge(x, x), h], le_refl(x)]

fol_theorem not_lt_of_ge : ISigma₁ ⊢ ∀ x y, y ≤ x → ¬ x < y := by
  pintro x y hle hlt
  pexact and_right[and_left[lt_iff_le_not_ge(x, y), hlt], hle]

fol_theorem le_of_eq_left : ISigma₁ ⊢ ∀ a b c, a = b → b ≤ c → a ≤ c := by
  pintro a b c he h
  prw [he]
  pexact h

fol_theorem le_of_eq_right : ISigma₁ ⊢ ∀ a b c, a ≤ b → b = c → a ≤ c := by
  pintro a b c h he
  prw [he] at h
  pexact h

fol_theorem lt_of_eq_left : ISigma₁ ⊢ ∀ a b c, a = b → b < c → a < c := by
  pintro a b c he h
  prw [he]
  pexact h

fol_theorem lt_of_eq_right : ISigma₁ ⊢ ∀ a b c, a < b → b = c → a < c := by
  pintro a b c h he
  prw [he] at h
  pexact h

fol_theorem le_of_lt : ISigma₁ ⊢ ∀ x y, x < y → x ≤ y := by
  pexact lt_succ_of_lt

fol_theorem lt_trans : ISigma₁ ⊢ ∀ x y z, x < y → y < z → x < z := by
  pintro x y z hxy hyz
  pexact lt_of_lt_of_le(x, y, z)[hxy, le_of_lt(y, z)[hyz]]

fol_theorem lt_or_ge : ISigma₁ ⊢ ∀ x y, x < y ∨ y ≤ x := by
  pintro x y
  pcases le_total(x, y) with h | h
  · pcases and_left[le_iff_lt_or_eq(x, y), h] with hlt | he
    · pexact or_left[hlt]
    · pright
      prw [he]
      pexact le_refl(y)
  · pexact or_right[h]

fol_theorem positive_predecessor : ISigma₁ ⊢ ∀ m, 0 < m → ∃ k, m = succ(k) := by
  pintro m h
  pcases ArithmeticBase.exists_add_of_lt(..)[h] with ⟨k, hk⟩
  pexists k
  prw [ArithmeticBase.add_succ, ArithmeticBase.add_zero, hk]

end ISigma₁

extract_witness FOL.ISigma₁.add_assoc FOL.ISigma₁.add_comm FOL.ISigma₁.add_left_cancel
  FOL.ISigma₁.add_left_comm FOL.ISigma₁.add_lt_add_iff_left FOL.ISigma₁.add_lt_add_of_le_of_lt
  FOL.ISigma₁.add_right_cancel FOL.ISigma₁.add_right_comm FOL.ISigma₁.le_add_left
  FOL.ISigma₁.le_add_of_le_right FOL.ISigma₁.le_add_right FOL.ISigma₁.le_antisymm
  FOL.ISigma₁.le_iff_lt_or_eq FOL.ISigma₁.le_mul_left FOL.ISigma₁.le_mul_of_le_left
  FOL.ISigma₁.le_refl FOL.ISigma₁.le_succ_of_le FOL.ISigma₁.le_succ_self FOL.ISigma₁.le_total
  FOL.ISigma₁.le_trans FOL.ISigma₁.lt_iff_le_not_ge FOL.ISigma₁.lt_of_lt_of_le
  FOL.ISigma₁.lt_succ_iff_lt_or_eq FOL.ISigma₁.lt_succ_of_lt FOL.ISigma₁.lt_succ_self
  FOL.ISigma₁.mul_add FOL.ISigma₁.mul_assoc FOL.ISigma₁.mul_comm FOL.ISigma₁.mul_le_mul
  FOL.ISigma₁.mul_le_mul_iff_left FOL.ISigma₁.mul_le_mul_iff_right FOL.ISigma₁.mul_le_mul_left
  FOL.ISigma₁.mul_le_mul_right FOL.ISigma₁.mul_lt_mul_left FOL.ISigma₁.mul_one
  FOL.ISigma₁.mul_pos_iff FOL.ISigma₁.one_add FOL.ISigma₁.one_mul FOL.ISigma₁.right_distrib
  FOL.ISigma₁.succ_add FOL.ISigma₁.succ_mul FOL.ISigma₁.zero_add FOL.ISigma₁.zero_mul
  FOL.ISigma₁.zero_or_pos FOL.ISigma₁.le_of_eq_right FOL.ISigma₁.le_of_lt FOL.ISigma₁.lt_of_eq_left
  FOL.ISigma₁.lt_of_eq_right FOL.ISigma₁.lt_or_ge FOL.ISigma₁.not_lt_of_ge
  FOL.ISigma₁.positive_predecessor

end

end FOL
