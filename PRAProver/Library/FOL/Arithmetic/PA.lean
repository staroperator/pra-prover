module

public import PRAProver.Library.FOL.Arithmetic.Q

/-!
# Arithmetic in PA

This module establishes the basic algebraic, order, and induction laws of Peano arithmetic (`PA`)
as checked derivations using its first-order induction schema:

- Addition and multiplication laws (`FOL.PA.add_assoc`, `FOL.PA.add_comm`, `FOL.PA.mul_assoc`,
  `FOL.PA.mul_comm`, `FOL.PA.left_distrib`, and `FOL.PA.right_distrib`) together with additive
  cancellation (`FOL.PA.add_right_cancel` and `FOL.PA.add_left_cancel`).
- Linear order properties of `≤` and `<` (`FOL.PA.le_refl`, `FOL.PA.le_trans`,
  `FOL.PA.le_antisymm`, `FOL.PA.le_total`, `FOL.PA.lt_iff_le_not_ge`, and `FOL.PA.lt_or_ge`) and
  monotonicity of addition and multiplication.
- `FOL.PA.ind` and `FOL.PA.strong_ind` prove ordinary and strong induction for arbitrary formula
  codes `p`, where position `0` is the induction variable and later positions are parameters.
- `FOL.PA.exists_min` proves the least-number principle (`FOL.Arithmetic.leastNumber p`).
-/

namespace FOL

pra

namespace Arithmetic

/-- `belowAll p` states that the formula code `p` holds at all `y` below the variable `x` at
position `0`, defined as `∀ y, y < x → p(y)`. -/
fol_def belowAll over Arithmetic (p : Nat) : formula :=
  ${FOL.Formula.all (FOL.Formula.imp
    (lt (FOL.Term.var language 0) (FOL.Term.var language 1))
    (FOL.Formula.subst
      (FOL.consSubst (FOL.Term.var language 0) (FOL.shiftSubst language 2)) language p))}

/-- `strongInduction p` encodes the strong-induction schema for the unary formula code `p`,
defined as `(∀ x, (∀ y, y < x → p(y)) → p(x)) → ∀ x, p(x)`. -/
fol_def strongInduction over Arithmetic (p : Nat) : formula :=
  ${FOL.Formula.imp
    (FOL.Formula.all (FOL.Formula.imp (belowAll p) p)) (FOL.Formula.all p)}

/-- `leastNumber p` encodes the least-number principle for `p`: if `p` has a witness, it has one
with no smaller witness, defined as `(∃ x, p(x)) → ∃ x, p(x) ∧ ∀ y, y < x → ¬ p(y)`. -/
fol_def leastNumber over Arithmetic (p : Nat) : formula :=
  ${FOL.Formula.imp (FOL.Formula.ex p)
    (FOL.Formula.ex (FOL.Formula.conj p (belowAll (FOL.Formula.neg p))))}

end Arithmetic

namespace PA

open Arithmetic

theorem isAxiom_eq : ∀ A, PA.isAxiom A =
    bor (Q.isAxiom A) (bor (PA.induction.isAxiom A) 0) := fun A => rfl

theorem isAxiom_of_induction : ∀ A, PA.induction.isAxiom A = 1 → PA.isAxiom A = 1 := by
  intro A h
  rw [isAxiom_eq]
  exact bor_eq_one_of_right_eq_one (Q.isAxiom A) (bor (PA.induction.isAxiom A) 0)
    (bor_eq_one_of_left_eq_one (PA.induction.isAxiom A) 0 h)

/-- Every numerical formula code `p` yields a `PA` proof of its first-order induction instance.
Position `0` in `p` is the induction variable, and later positions are surrounding parameters. -/
fol_theorem ind (p : Nat) : PA ⊢ ${PA.induction.formula p} := by
  exact FOL.Provable.hypothesis language PA.isAxiom (PA.induction.formula p)
    (isAxiom_of_induction (PA.induction.formula p) (PA.induction.isAxiom_of_instance p))

fol_theorem zero_add : PA ⊢ ∀ y, 0 + y = y := by
  pintro y
  pinduction y
  · prw [Q.add_zero]
  · pintro k ih
    prw [Q.add_succ, ih]

fol_theorem succ_add : PA ⊢ ∀ x y, succ(x) + y = succ(x + y) := by
  pintro x y
  pinduction y
  · prw [Q.add_zero]
  · pintro k ih
    prw [Q.add_succ, ih]

fol_theorem add_assoc : PA ⊢ ∀ x y z, x + y + z = x + (y + z) := by
  pintro x y z
  pinduction z
  · prw [Q.add_zero]
  · pintro k ih
    prw [Q.add_succ, ih]

fol_theorem add_comm : PA ⊢ ∀ x y, x + y = y + x := by
  pintro x y
  pinduction y
  · prw [Q.add_zero, zero_add]
  · pintro k ih
    prw [Q.add_succ, ih, succ_add]

fol_theorem one_add_comm : PA ⊢ free x | 1 + x = x + 1 := by
  pexact add_comm(1, x)

fol_theorem one_add : PA ⊢ ∀ x, 1 + x = succ(x) := by
  pintro x
  prw [add_comm(1, x), Q.add_succ, Q.add_zero]

fol_theorem add_right_comm : PA ⊢ ∀ x y z, x + y + z = x + z + y := by
  pintro x y z
  prw [add_assoc, add_comm(y, z)]

fol_theorem add_left_comm : PA ⊢ ∀ x y z, x + (y + z) = y + (x + z) := by
  pintro x y z
  prw [← add_assoc, add_comm(x, y)]

fol_theorem add_right_cancel : PA ⊢ ∀ x y z, x + z = y + z → x = y := by
  pintro x y z
  pinduction z
  · pintro h
    prw [Q.add_zero, h]
  · pintro k ih h
    papply ih
    papply Q.succ_inj(x + k, y + k)
    prw [Q.add_succ, h]

fol_theorem add_left_cancel : PA ⊢ ∀ x y z, z + x = z + y → x = y := by
  pintro x y z h
  papply PA.add_right_cancel(x, y, z)
  prw [add_comm(z, x), add_comm(z, y), h]

fol_theorem zero_mul : PA ⊢ ∀ y, 0 * y = 0 := by
  pintro y
  pinduction y
  · prw [Q.mul_zero]
  · pintro k ih
    prw [Q.mul_succ, ih, Q.add_zero]

fol_theorem succ_mul : PA ⊢ ∀ x y, succ(x) * y = x * y + y := by
  pintro x y
  pinduction y
  · prw [Q.mul_zero, Q.add_zero]
  · pintro k ih
    prw [Q.mul_succ, ih, Q.add_succ, add_right_comm(x * k, k, x)]

fol_theorem mul_comm : PA ⊢ ∀ x y, x * y = y * x := by
  pintro x y
  pinduction y
  · prw [Q.mul_zero, zero_mul]
  · pintro k ih
    prw [Q.mul_succ, succ_mul, ih]

fol_theorem one_mul : PA ⊢ ∀ y, 1 * y = y := by
  pintro y
  pinduction y
  · prw [Q.mul_zero]
  · pintro k ih
    prw [Q.mul_succ, ih, Q.add_succ, Q.add_zero]

fol_theorem mul_add : PA ⊢ ∀ x y z, x * (y + z) = x * y + x * z := by
  pintro x y z
  pinduction z
  · prw [Q.add_zero, Q.mul_zero]
  · pintro k ih
    prw [Q.add_succ, Q.mul_succ, ih, add_assoc]

fol_theorem left_distrib : PA ⊢ ∀ x y z, x * (y + z) = x * y + x * z := by
  pexact mul_add

fol_theorem right_distrib : PA ⊢ ∀ x y z, (x + y) * z = x * z + y * z := by
  pintro x y z
  prw [mul_comm(x + y, z), mul_comm(x, z), mul_comm(y, z), mul_add]

fol_theorem mul_assoc : PA ⊢ ∀ x y z, x * y * z = x * (y * z) := by
  pintro x y z
  pinduction z
  · prw [Q.mul_zero]
  · pintro k ih
    prw [Q.mul_succ, ih, mul_add]

fol_theorem mul_right_comm : PA ⊢ ∀ x y z, x * y * z = x * z * y := by
  pintro x y z
  prw [mul_assoc, mul_comm(y, z)]

fol_theorem mul_one : PA ⊢ ∀ x, x * 1 = x := by
  pintro x
  prw [Q.mul_succ, Q.mul_zero, zero_add]

fol_theorem le_refl : PA ⊢ ∀ x, x ≤ x := by
  pintro x
  pexists 0
  prw [zero_add]

fol_theorem le_trans : PA ⊢ ∀ x y z, x ≤ y → y ≤ z → x ≤ z := by
  pintro x y z ⟨a, ha⟩ ⟨b, hb⟩
  pexists b + a
  prw [add_assoc, ha, hb]

fol_theorem le_succ_self : PA ⊢ ∀ x, x ≤ succ(x) := by
  pintro x
  pexists 1
  prw [one_add]

fol_theorem lt_succ_self : PA ⊢ ∀ x, x < succ(x) := by
  pintro x
  pexact le_refl(succ(x))

fol_theorem le_antisymm : PA ⊢ ∀ x y, x ≤ y → y ≤ x → x = y := by
  pintro x y ⟨a, ha⟩ ⟨b, hb⟩
  phave hsum : b + a = 0
  · papply PA.add_right_cancel(b + a, 0, x)
    prw [add_assoc, ha, hb, zero_add]
  pcases and_left[Q.add_eq_zero_iff(b, a), hsum] with ⟨hb0, ha0⟩
  prw [ha0, zero_add, ha]

fol_theorem lt_iff_le_not_ge : PA ⊢ ∀ x y, x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  pintro x y
  pconstructor
  · pintro ⟨a, ha⟩
    pconstructor
    · pexists succ(a)
      prw [succ_add, Q.add_succ, ha]
    · pintro ⟨b, hb⟩
      papply Q.succ_ne_zero(b + a)
      papply PA.add_right_cancel(succ(b + a), 0, x)
      phave hs : b + a + succ(x) = x
      · prw [add_assoc, ha, hb]
      prw [hs, succ_add, Q.add_succ, zero_add]
  · pintro ⟨⟨a, ha⟩, hng⟩
    pcases Q.zero_or_succ(a) with ha0 | ⟨b, hb⟩
    · pexfalso
      papply hng
      pexists 0
      prw [ha0, zero_add, ha]
    · pexists b
      prw [hb, ha, succ_add, Q.add_succ]

fol_theorem le_total : PA ⊢ ∀ x y, x ≤ y ∨ y ≤ x := by
  pintro x y
  pinduction x
  · pexact or_left[Q.zero_le(y)]
  · pintro k (⟨a, ha⟩ | hyk)
    · pcases Q.zero_or_succ(a) with ha0 | ⟨b, hb⟩
      · pright
        pexists 1
        prw [ha0, ha, zero_add, one_add]
      · pleft
        pexists b
        prw [hb, ha, succ_add, Q.add_succ]
    · pexact or_right[le_trans(y, k, succ(k))[hyk, le_succ_self(k)]]

fol_theorem le_succ_of_le : PA ⊢ ∀ x y, x ≤ y → x ≤ succ(y) := by
  pintro x y h
  pexact le_trans(x, y, succ(y))[h, le_succ_self(y)]

fol_theorem lt_succ_of_lt : PA ⊢ ∀ x y, x < y → x < succ(y) := by
  pintro x y
  pexact le_succ_of_le(succ(x), y)

fol_theorem add_le_add : PA ⊢ ∀ x y z w, x ≤ y → z ≤ w → x + z ≤ y + w := by
  pintro x y z w ⟨a, ha⟩ ⟨b, hb⟩
  pexists a + b
  prw [← add_assoc, add_right_comm(a, b, x), ← ha, ← hb]

fol_theorem add_le_add_iff_left : PA ⊢ ∀ x y z, z + x ≤ z + y ↔ x ≤ y := by
  pintro x y z
  pconstructor
  · pintro ⟨a, ha⟩
    pexists a
    papply PA.add_left_cancel(a + x, y, z)
    prw [add_left_comm(z, a, x), ha]
  · pintro h
    pexact add_le_add(z, z, x, y)[le_refl(z), h]

fol_theorem add_le_add_iff_right : PA ⊢ ∀ x y z, x + z ≤ y + z ↔ x ≤ y := by
  pintro x y z
  pconstructor
  · pintro ⟨a, ha⟩
    pexists a
    papply PA.add_right_cancel(a + x, y, z)
    prw [add_assoc, ha]
  · pintro h
    pexact add_le_add(x, y, z, z)[h, le_refl(z)]

fol_theorem le_add_of_le_left : PA ⊢ ∀ x y z, x ≤ y → x ≤ z + y := by
  pintro x y z ⟨a, ha⟩
  pexists z + a
  prw [add_assoc, ha]

fol_theorem le_add_of_le_right : PA ⊢ ∀ x y z, x ≤ y → x ≤ y + z := by
  pintro x y z ⟨a, ha⟩
  pexists a + z
  prw [add_right_comm(a, z, x), ha]

fol_theorem le_add_left : PA ⊢ ∀ x y, x ≤ y + x := by
  pintro x y
  pexact ⟨y, rfl⟩

fol_theorem le_add_right : PA ⊢ ∀ x y, x ≤ x + y := by
  pintro x y
  pexact ⟨y, add_comm(y, x)⟩

fol_theorem add_lt_add_of_le_of_lt : PA ⊢ ∀ x y z w, x ≤ y → z < w → x + z < y + w := by
  pintro x y z w ⟨a, ha⟩ ⟨b, hb⟩
  pexists a + b
  prw [Q.add_succ, ← add_assoc, add_right_comm(a, b, x), ← ha, ← hb]

fol_theorem add_lt_add_of_lt_of_le : PA ⊢ ∀ x y z w, x < y → z ≤ w → x + z < y + w := by
  pintro x y z w ⟨a, ha⟩ ⟨b, hb⟩
  pexists a + b
  prw [succ_add, Q.add_succ, ← add_assoc, add_right_comm(a, b, x), ← ha, ← hb]

fol_theorem lt_add_of_lt_left : PA ⊢ ∀ x y z, x < y → x < z + y := by
  pintro x y z
  pexact le_add_of_le_left(succ(x), y, z)

fol_theorem lt_add_of_lt_right : PA ⊢ ∀ x y z, x < y → x < y + z := by
  pintro x y z
  pexact le_add_of_le_right(succ(x), y, z)

fol_theorem mul_le_mul : PA ⊢ ∀ x y z w, x ≤ y → z ≤ w → x * z ≤ y * w := by
  pintro x y z w ⟨a, ha⟩ ⟨b, hb⟩
  pexists a * b + x * b + a * z
  prw [add_assoc, left_distrib(a + x, b, z), right_distrib, ← ha, ← hb]

fol_theorem mul_le_mul_left : PA ⊢ ∀ x y z, x ≤ y → z * x ≤ z * y := by
  pintro x y z h
  pexact mul_le_mul(z, z, x, y)[le_refl(z), h]

fol_theorem mul_le_mul_right : PA ⊢ ∀ x y z, x ≤ y → x * z ≤ y * z := by
  pintro x y z h
  pexact mul_le_mul(x, y, z, z)[h, le_refl(z)]

fol_theorem le_iff_lt_or_eq : PA ⊢ ∀ x y, x ≤ y ↔ x < y ∨ x = y := by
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
    · pexists 0
      prw [zero_add, he]

fol_theorem lt_succ_iff_lt_or_eq : PA ⊢ ∀ x y, x < succ(y) ↔ x < y ∨ x = y := by
  pintro x y
  prw [Q.lt_succ_iff_le(x, y)]
  pexact le_iff_lt_or_eq(x, y)

fol_theorem succ_not_le_self : PA ⊢ ∀ x, ¬ succ(x) ≤ x := by
  pintro x h
  pcases and_left[lt_iff_le_not_ge(x, x), h] with ⟨hy, hn⟩
  pcontradiction

fol_theorem succ_ne_self : PA ⊢ ∀ x, succ(x) ≠ x := by
  pintro x h
  papply succ_not_le_self(x)
  pexists 0
  prw [zero_add, h]

fol_theorem lt_of_lt_of_le : PA ⊢ ∀ x y z, x < y → y ≤ z → x < z := by
  pintro x y z
  pexact le_trans(succ(x), y, z)

fol_theorem lt_of_le_of_lt : PA ⊢ ∀ x y z, x ≤ y → y < z → x < z := by
  pintro x y z hxy hyz
  pexact le_trans(succ(x), succ(y), z)[and_right[Q.succ_le_succ_iff(x, y), hxy], hyz]

fol_theorem pos_of_lt : PA ⊢ ∀ x y, x < y → 0 < y := by
  pintro x y h
  pexact lt_of_le_of_lt(0, x, y)[Q.zero_le(x), h]

fol_theorem zero_or_pos : PA ⊢ ∀ x, x = 0 ∨ 0 < x := by
  pintro x
  pcases Q.zero_or_succ(x) with h | ⟨a, ha⟩
  · pexact or_left[h]
  · pright
    pexists a
    prw [Q.add_one, ha]

fol_theorem add_lt_add_iff_left : PA ⊢ ∀ x y z, z + x < z + y ↔ x < y := by
  pintro x y z
  pconstructor
  · pintro ⟨a, ha⟩
    pexists a
    papply PA.add_left_cancel(a + succ(x), y, z)
    prw [add_left_comm(z, a, succ(x)), Q.add_succ, ha]
  · pintro h
    pexact add_lt_add_of_le_of_lt(z, z, x, y)[le_refl(z), h]

fol_theorem add_lt_add_iff_right : PA ⊢ ∀ x y z, x + z < y + z ↔ x < y := by
  pintro x y z
  pconstructor
  · pintro ⟨a, ha⟩
    pexists a
    papply PA.add_right_cancel(a + succ(x), y, z)
    prw [add_assoc, succ_add, ha]
  · pintro h
    pexact add_lt_add_of_lt_of_le(x, y, z, z)[h, le_refl(z)]

fol_theorem lt_add_of_pos_left : PA ⊢ ∀ x z, 0 < z → x < z + x := by
  pintro x z ⟨a, ha⟩
  pexists a
  prw [Q.add_one, ← ha, Q.add_succ, succ_add]

fol_theorem lt_add_of_pos_right : PA ⊢ ∀ x z, 0 < z → x < x + z := by
  pintro x z ⟨a, ha⟩
  pexists a
  prw [add_comm(x, z), Q.add_one, ← ha, Q.add_succ, succ_add]

fol_theorem le_mul_of_le_left : PA ⊢ ∀ x y z, 0 < z → x ≤ y → x ≤ z * y := by
  pintro x y z hz hxy
  pcases mul_le_mul(1, z, x, y)[hz, hxy] with ⟨a, ha⟩
  pexists a
  prw [one_mul, ha]

fol_theorem le_mul_of_le_right : PA ⊢ ∀ x y z, 0 < z → x ≤ y → x ≤ y * z := by
  pintro x y z hz hxy
  pcases mul_le_mul(x, y, 1, z)[hxy, hz] with ⟨a, ha⟩
  pexists a
  prw [mul_one, ha]

fol_theorem le_mul_left : PA ⊢ ∀ x z, 0 < z → x ≤ z * x := by
  pintro x z hz
  pexact le_mul_of_le_left(x, x, z)[hz, le_refl(x)]

fol_theorem le_mul_right : PA ⊢ ∀ x z, 0 < z → x ≤ x * z := by
  pintro x z hz
  pexact le_mul_of_le_right(x, x, z)[hz, le_refl(x)]

fol_theorem mul_lt_mul_left : PA ⊢ ∀ x y z, 0 < z → x < y → z * x < z * y := by
  pintro x y z hz hxy
  papply lt_of_lt_of_le(z * x, z * succ(x), z * y)
  · pcases hz with ⟨a, ha⟩
    pexists a
    ptrans succ(a) + z * x
    · prw [Q.add_succ, succ_add]
    · prw [Q.add_one, ha, Q.mul_succ, add_comm(z, z * x)]
  · pexact mul_le_mul_left(succ(x), y, z)[hxy]

fol_theorem mul_lt_mul_right : PA ⊢ ∀ x y z, 0 < z → x < y → x * z < y * z := by
  pintro x y z hz hxy
  pcases mul_lt_mul_left(x, y, z)[hz, hxy] with ⟨a, ha⟩
  pexists a
  prw [mul_comm(x, z), mul_comm(y, z), ha]

fol_theorem lt_mul_left : PA ⊢ ∀ x z, 0 < x → 1 < z → x < z * x := by
  pintro x z hx hz
  pcases mul_lt_mul_right(1, z, x)[hx, hz] with ⟨a, ha⟩
  pexists a
  prw [one_mul, ha]

fol_theorem lt_mul_right : PA ⊢ ∀ x z, 0 < x → 1 < z → x < x * z := by
  pintro x z hx hz
  pcases mul_lt_mul_left(1, z, x)[hx, hz] with ⟨a, ha⟩
  pexists a
  prw [mul_one, ha]

fol_theorem mul_le_mul_iff_left : PA ⊢ ∀ x y z, 0 < z → (z * x ≤ z * y ↔ x ≤ y) := by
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

fol_theorem mul_le_mul_iff_right : PA ⊢ ∀ x y z, 0 < z → (x * z ≤ y * z ↔ x ≤ y) := by
  pintro x y z hz
  pconstructor
  · pintro ⟨a, ha⟩
    papply and_left[mul_le_mul_iff_left(x, y, z)[hz]]
    pexists a
    prw [mul_comm(z, x), mul_comm(z, y), ha]
  · pexact mul_le_mul_right(x, y, z)

fol_theorem mul_pos_iff : PA ⊢ ∀ x y, 0 < x * y ↔ 0 < x ∧ 0 < y := by
  pintro x y
  pconstructor
  · pintro ⟨a, ha⟩
    pcases zero_or_pos(x) with hx | hx
    · prw [hx, zero_mul] at ha
      pexact false_elim[Q.not_lt_zero(0)[⟨a, ha⟩]]
    · pcases zero_or_pos(y) with hy | hy
      · prw [hy, Q.mul_zero] at ha
        pexact false_elim[Q.not_lt_zero(0)[⟨a, ha⟩]]
      · pexact ⟨hx, hy⟩
  · pintro ⟨hx, hy⟩
    pcases mul_le_mul(1, x, 1, y)[hx, hy] with ⟨a, ha⟩
    pexists a
    prw [one_mul, ha]

fol_theorem mul_eq_zero_iff : PA ⊢ ∀ x y, x * y = 0 ↔ x = 0 ∨ y = 0 := by
  pintro x y
  pconstructor
  · pintro h
    pcases Q.zero_or_succ(x) with hx | ⟨a, ha⟩
    · pexact or_left[hx]
    · pcases Q.zero_or_succ(y) with hy | ⟨b, hb⟩
      · pexact or_right[hy]
      · prw [ha, hb, Q.mul_succ, Q.add_succ] at h
        pexact false_elim[Q.succ_ne_zero(succ(a) * b + a)[h]]
  · pintro (hx | hy)
    · prw [hx, zero_mul]
    · prw [hy, Q.mul_zero]

fol_theorem mul_eq_one_iff : PA ⊢ ∀ x y, x * y = 1 ↔ x = 1 ∧ y = 1 := by
  pintro x y
  pconstructor
  · pintro h
    phave positive : 0 < x ∧ 0 < y
    · papply mul_pos_iff(x, y)
      pexists 0
      prw [Q.add_succ, Q.add_zero, h]
    pcases positive with ⟨hx, hy⟩
    pconstructor
    · pcases le_mul_right(x, y)[hy] with ⟨a, ha⟩
      prw [h] at ha
      pexact le_antisymm(x, 1)[⟨a, ha⟩, and_right[Q.one_le_iff_zero_lt(x), hx]]
    · pcases le_mul_left(y, x)[hx] with ⟨a, ha⟩
      prw [h] at ha
      pexact le_antisymm(y, 1)[⟨a, ha⟩, and_right[Q.one_le_iff_zero_lt(y), hy]]
  · pintro ⟨hx, hy⟩
    prw [hx, hy, mul_one]

fol_theorem strong_ind_bounded (p : Nat) : PA ⊢
    ${FOL.Formula.all (FOL.Formula.imp (belowAll p) p)} →
    ${FOL.Formula.all (belowAll p)} := by
  pintro hs x
  pinduction x
  · pintro y hy
    pexact false_elim[Q.not_lt_zero(y)[hy]]
  · pintro k ih y hy
    papply hs(y)
    pintro z hz
    pexact ih(z)[lt_of_lt_of_le(z, y, k)[hz, and_left[Q.lt_succ_iff_le(y, k), hy]]]

/-- Strong induction in `PA` for any formula code `p`, with position `0` as the induction variable
and later positions as surrounding parameters. -/
fol_theorem strong_ind (p : Nat) : PA ⊢ strongInduction p := by
  pintro hs
  phave hb : ${FOL.Formula.all (belowAll p)} := (strong_ind_bounded p)[hs]
  pintro x
  pexact hb(succ(x), x)[lt_succ_self(x)]

/-- The least-number principle in `PA`: every inhabited formula `p` has a least witness. -/
fol_theorem exists_min (p : formula of 1) : PA ⊢ leastNumber p := by
  pintro hex
  pcontradiction
  pintro hnone
  phave noElements : ${FOL.Formula.all (FOL.Formula.neg p)}
  · papply strong_ind (FOL.Formula.neg p)
    pintro x ih hp
    papply hnone
    pexact ⟨x, hp, ih⟩
  pcases hex with ⟨x, hx⟩
  pexact noElements(x)[hx]

fol_theorem lt_irrefl : PA ⊢ ∀ x, ¬ x < x := by
  pintro x h
  pexact and_right[and_left[lt_iff_le_not_ge(x, x), h], le_refl(x)]

fol_theorem not_lt_of_ge : PA ⊢ ∀ x y, y ≤ x → ¬ x < y := by
  pintro x y hle hlt
  pexact and_right[and_left[lt_iff_le_not_ge(x, y), hlt], hle]

fol_theorem le_of_eq_left : PA ⊢ ∀ a b c, a = b → b ≤ c → a ≤ c := by
  pintro a b c he ⟨k, hk⟩
  pexists k
  prw [he, hk]

fol_theorem le_of_eq_right : PA ⊢ ∀ a b c, a ≤ b → b = c → a ≤ c := by
  pintro a b c ⟨k, hk⟩ he
  pexists k
  prw [hk, he]

fol_theorem lt_of_eq_left : PA ⊢ ∀ a b c, a = b → b < c → a < c := by
  pintro a b c he ⟨k, hk⟩
  pexists k
  prw [he, hk]

fol_theorem lt_of_eq_right : PA ⊢ ∀ a b c, a < b → b = c → a < c := by
  pintro a b c ⟨k, hk⟩ he
  pexists k
  prw [hk, he]

fol_theorem le_of_lt : PA ⊢ ∀ x y, x < y → x ≤ y := by
  pintro x y h
  pexact and_left[and_left[lt_iff_le_not_ge(x, y), h]]

fol_theorem lt_trans : PA ⊢ ∀ x y z, x < y → y < z → x < z := by
  pintro x y z hxy hyz
  pexact lt_of_lt_of_le(x, y, z)[hxy, le_of_lt(y, z)[hyz]]

fol_theorem lt_or_ge : PA ⊢ ∀ x y, x < y ∨ y ≤ x := by
  pintro x y
  pcases le_total(x, y) with h | h
  · pcases and_left[le_iff_lt_or_eq(x, y), h] with hlt | he
    · pexact or_left[hlt]
    · pright
      pexists 0
      prw [zero_add, he]
  · pexact or_right[h]

fol_theorem positive_predecessor : PA ⊢ ∀ m, 0 < m → ∃ k, m = succ(k) := by
  pintro m ⟨k, hk⟩
  pexists k
  prw [Q.add_succ, Q.add_zero, hk]

end PA

extract_witness FOL.PA.add_assoc FOL.PA.add_comm FOL.PA.add_left_cancel FOL.PA.add_left_comm
  FOL.PA.add_lt_add_iff_left FOL.PA.add_lt_add_of_le_of_lt FOL.PA.add_right_cancel
  FOL.PA.add_right_comm FOL.PA.exists_min FOL.PA.le_add_left FOL.PA.le_add_of_le_right
  FOL.PA.le_add_right FOL.PA.le_antisymm FOL.PA.le_iff_lt_or_eq FOL.PA.le_mul_left
  FOL.PA.le_mul_of_le_left FOL.PA.le_refl FOL.PA.le_succ_of_le FOL.PA.le_succ_self FOL.PA.le_total
  FOL.PA.le_trans FOL.PA.lt_iff_le_not_ge FOL.PA.lt_of_lt_of_le FOL.PA.lt_succ_iff_lt_or_eq
  FOL.PA.lt_succ_of_lt FOL.PA.lt_succ_self FOL.PA.mul_add FOL.PA.mul_assoc FOL.PA.mul_comm
  FOL.PA.mul_le_mul FOL.PA.mul_le_mul_iff_left FOL.PA.mul_le_mul_iff_right FOL.PA.mul_le_mul_left
  FOL.PA.mul_le_mul_right FOL.PA.mul_lt_mul_left FOL.PA.mul_one FOL.PA.mul_pos_iff FOL.PA.one_add
  FOL.PA.one_mul FOL.PA.right_distrib FOL.PA.strong_ind FOL.PA.strong_ind_bounded FOL.PA.succ_add
  FOL.PA.succ_mul FOL.PA.zero_add FOL.PA.zero_mul FOL.PA.zero_or_pos

extract_witness FOL.PA.le_of_eq_right FOL.PA.le_of_lt FOL.PA.lt_of_eq_left FOL.PA.lt_of_eq_right
  FOL.PA.lt_or_ge FOL.PA.not_lt_of_ge FOL.PA.positive_predecessor

end

end FOL
