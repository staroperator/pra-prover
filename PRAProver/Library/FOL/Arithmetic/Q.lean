module

public import PRAProver.Library.FOL.Arithmetic.Numeral

/-!
# Arithmetic in Q

This module develops basic arithmetic, numeral computation, and bounded quantifier expansions as
checked derivations in Robinson arithmetic (`Q`).

- `Arithmetic.eqNumDisj`, `Arithmetic.finiteConj`, and `Arithmetic.finiteDisj` build
  finite disjunctions and conjunctions over the numerals below a natural number `n`.
- `Arithmetic.boundedAll` and `Arithmetic.boundedAny` express universal and existential
  quantification bounded by `num n`.
- `Q.succ_inj_iff`, `Q.add_eq_zero_iff`, and `Q.succ_le_succ_iff` establish basic
  equality and order properties in `Q`.
- `Q.add_num` and `Q.mul_num` compute sums and products of numerals in `Q` by induction on
  their PRA parameters, and `Q.le_num`, `Q.lt_num`, `Q.not_le_num`, `Q.not_lt_num`,
  and `Q.num_ne` reflect numerical comparisons into `Q` proofs.
- `Q.lt_num_iff` and `Q.le_num_iff` characterize order below a numeral as a finite
  disjunction of equations, and `Q.lt_or_ge_num` and `Q.ne_num_iff` split comparisons with
  a numeral.
- `Q.boundedAll_iff_finiteConj` and `Q.boundedAny_iff_finiteDisj` prove in `Q` that
  numeral-bounded quantifiers are equivalent to finite conjunctions and disjunctions.
-/

namespace FOL

pra

namespace Arithmetic

/-- `eqNumDisj n t` is the finite disjunction `⊥ ∨ t = num 0 ∨ … ∨ t = num (n - 1)` for a
numerical bound `n` and an arithmetic term `t`. -/
fol_def eqNumDisj over Arithmetic (n : Nat) : term → formula := fun t =>
  ${primrec (fol_formula[Arithmetic | ⊥])
    (fun i A => fol_formula[Arithmetic | ${A} ∨ ${t} = ${num i}]) n}

theorem eqNumDisj_zero : ∀ t, eqNumDisj 0 t = FOL.Formula.falsum := fun t => rfl

theorem eqNumDisj_succ :
    ∀ n t, eqNumDisj (S n) t = FOL.Formula.disj (eqNumDisj n t)
    (FOL.Formula.equal language t (num n)) :=
  fun n t => rfl

theorem substWithDepth_eqNumDisj (f : Nat → Nat → Nat) (t d : Nat) :
    ∀ n, FOL.Formula.substWithDepth f language (eqNumDisj n t) d = eqNumDisj n
    (FOL.Term.subst (f d) language t) := by
  intro n
  induction n with k ih
  · rw [eqNumDisj_zero, FOL.Formula.substWithDepth_falsum f, eqNumDisj_zero]
  · rw [eqNumDisj_succ, FOL.Formula.substWithDepth_disj f, ih,
      FOL.Formula.substWithDepth_equal f, subst_num (f d)]
    rfl

/-- `finiteConj n p` is the finite conjunction `(¬ ⊥) ∧ p(num 0) ∧ … ∧ p(num (n - 1))` of the
instances of `p` at numerals below `n`. -/
fol_def finiteConj over Arithmetic (n : Nat) (p : formula of 1) : formula :=
  ${primrec (fol_formula[Arithmetic | ¬ ⊥])
    (fun i A => fol_formula[Arithmetic | ${A} ∧ ${p}(num i)]) n}

/-- `finiteDisj n p` is the finite disjunction `⊥ ∨ p(num 0) ∨ … ∨ p(num (n - 1))` of the
instances of `p` at numerals below `n`. -/
fol_def finiteDisj over Arithmetic (n : Nat) (p : formula of 1) : formula :=
  ${primrec (fol_formula[Arithmetic | ⊥])
    (fun i A => fol_formula[Arithmetic | ${A} ∨ ${p}(num i)]) n}

theorem finiteConj_zero : ∀ p, finiteConj 0 p = FOL.Formula.neg FOL.Formula.falsum :=
  fun p => rfl

theorem finiteConj_succ :
    ∀ n p, finiteConj (S n) p = FOL.Formula.conj (finiteConj n p)
    (FOL.Formula.instantiate language p (num n)) := by
  intro n p
  rw [FOL.Formula.instantiate_eq_subst]
  rfl

theorem finiteDisj_zero : ∀ p, finiteDisj 0 p = FOL.Formula.falsum := fun p => rfl

theorem finiteDisj_succ :
    ∀ n p, finiteDisj (S n) p = FOL.Formula.disj (finiteDisj n p)
    (FOL.Formula.instantiate language p (num n)) := by
  intro n p
  rw [FOL.Formula.instantiate_eq_subst]
  rfl

/-- `allEqNumDisj n p` is universal quantification guarded by the finite numeral disjunction,
defined as `∀ x, eqNumDisj n x → p(x)`. -/
fol_def allEqNumDisj over Arithmetic (n : Nat) (p : formula of 1) : formula :=
  ∀ x, eqNumDisj n x → p(x)

/-- `anyEqNumDisj n p` is existential quantification guarded by the finite numeral disjunction,
defined as `∃ x, eqNumDisj n x ∧ p(x)`. -/
fol_def anyEqNumDisj over Arithmetic (n : Nat) (p : formula of 1) : formula :=
  ∃ x, eqNumDisj n x ∧ p(x)

/-- `boundedAll n p` states that every number below `num n` satisfies `p`, defined as
`∀ x, x < num n → p(x)`. -/
fol_def boundedAll over Arithmetic (n : Nat) (p : formula of 1) : formula :=
  ∀ x, x < num n → p(x)

/-- `boundedAny n p` states that some number below `num n` satisfies `p`, defined as
`∃ x, x < num n ∧ p(x)`. -/
fol_def boundedAny over Arithmetic (n : Nat) (p : formula of 1) : formula :=
  ∃ x, x < num n ∧ p(x)

end Arithmetic

namespace Q

open Arithmetic

fol_theorem _root_.FOL.Q.succ_inj : Q ⊢ ∀ x y, succ(x) = succ(y) → x = y := by
  pexact ArithmeticBase.succ_injective

fol_theorem add_one : Q ⊢ ∀ x, x + 1 = succ(x) := by
  pintro x
  prw [ArithmeticBase.add_succ, ArithmeticBase.add_zero]

fol_theorem succ_inj_iff : Q ⊢ ∀ x y, succ(x) = succ(y) ↔ x = y := by
  pintro x y
  pconstructor
  · pexact Q.succ_inj(x, y)
  · pintro h
    prw [h]

fol_theorem add_eq_zero_iff : Q ⊢ ∀ x y, x + y = 0 ↔ x = 0 ∧ y = 0 := by
  pintro x y
  pconstructor
  · pintro hsum
    pcases zero_or_succ(y) with hy | ⟨z, hz⟩
    · prw [hy, ArithmeticBase.add_zero] at hsum
      pexact ⟨hsum, hy⟩
    · pexfalso
      papply ArithmeticBase.succ_ne_zero(x + z)
      prw [hz, ArithmeticBase.add_succ, hsum]
  · pintro ⟨hx, hy⟩
    prw [hx, hy, ArithmeticBase.add_zero]

fol_theorem le_of_add_eq : Q ⊢ ∀ x y z, x + y = z → y ≤ z := by
  pintro x y z h
  prw [ArithmeticBase.le_iff_exists_add]
  pexact ⟨x, h⟩

fol_theorem lt_of_add_eq : Q ⊢ ∀ z x y, z + succ(x) = y → x < y := by
  pintro z x y h
  pexact and_right[ArithmeticBase.lt_iff_exists_add(x, y), ⟨z, h⟩]

fol_theorem zero_le : Q ⊢ ∀ x, 0 ≤ x := by
  pintro x
  pexact Q.le_of_add_eq(x, _, _)[ArithmeticBase.add_zero(x)]

fol_theorem succ_not_le_zero : Q ⊢ ∀ x, ¬ succ(x) ≤ 0 := by
  pintro x hle
  pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨z, hz⟩
  papply ArithmeticBase.succ_ne_zero(z + x)
  prw [hz, ArithmeticBase.add_succ]

fol_theorem le_zero_iff_eq_zero : Q ⊢ ∀ x, x ≤ 0 ↔ x = 0 := by
  pintro x
  pconstructor
  · pintro hle
    pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨z, hz⟩
    pexact and_right[and_left[add_eq_zero_iff(z, x), hz]]
  · pintro h
    papply Q.le_of_add_eq(0, _, _)
    prw [h, ArithmeticBase.add_zero]

fol_theorem succ_le_iff_lt : Q ⊢ ∀ x y, succ(x) ≤ y ↔ x < y := by
  pintro x y
  prw [ArithmeticBase.le_iff_exists_add(succ(x), y), ArithmeticBase.lt_iff_exists_add(x, y)]
  pconstructor <;> passumption

fol_theorem one_le_iff_zero_lt : Q ⊢ ∀ x, 1 ≤ x ↔ 0 < x := by
  pintro x
  pexact succ_le_iff_lt(0, x)

fol_theorem succ_le_succ_iff : Q ⊢ ∀ x y, succ(x) ≤ succ(y) ↔ x ≤ y := by
  pintro x y
  pconstructor
  · pintro hle
    pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨z, hz⟩
    prw [ArithmeticBase.add_succ] at hz
    pexact Q.le_of_add_eq(z, _, _)[Q.succ_inj(z + x, y)[hz]]
  · pintro hle
    pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨z, hz⟩
    papply Q.le_of_add_eq(z, _, _)
    prw [ArithmeticBase.add_succ, hz]

fol_theorem not_lt_zero : Q ⊢ ∀ x, ¬ x < 0 := by
  pintro x
  pintro h
  pexact succ_not_le_zero(x)[and_right[succ_le_iff_lt(x, 0), h]]

fol_theorem lt_succ_iff_le : Q ⊢ ∀ x y, x < succ(y) ↔ x ≤ y := by
  pintro x y
  pconstructor <;> passumption

fol_theorem succ_lt_succ_iff : Q ⊢ ∀ x y, succ(x) < succ(y) ↔ x < y := by
  pintro x y
  pexact succ_le_iff_lt(x, y)

fol_theorem zero_lt_succ : Q ⊢ ∀ x, 0 < succ(x) := by
  pintro x
  pexact zero_le(x)

fol_theorem mul_one_eq_zero_add : Q ⊢ ∀ x, x * 1 = 0 + x := by
  pintro x
  prw [ArithmeticBase.mul_succ, ArithmeticBase.mul_zero]

end Q

end

open PRAProver.Library.FOL.DSL in
run_cmd do
  registerFormulaBuilder `FOL.Arithmetic.eqNumDisj `FOL.Arithmetic.substWithDepth_eqNumDisj
  registerCalculation `FOL.Arithmetic.eqNumDisj_zero
  registerCalculation `FOL.Arithmetic.eqNumDisj_succ
  registerCalculation `FOL.Arithmetic.finiteConj_zero
  registerCalculation `FOL.Arithmetic.finiteConj_succ
  registerCalculation `FOL.Arithmetic.finiteDisj_zero
  registerCalculation `FOL.Arithmetic.finiteDisj_succ

pra

namespace Q

open Arithmetic

/-- `Q` proves the equation `num a + num b = num (a + b)` for all natural numbers `a` and `b`. -/
fol_theorem add_num (a b : Nat) : Q ⊢ ${num a} + ${num b} = ${num (a + b)} := by
  sigma_induction b with k ih
  · rw [num_zero, _root_.add_zero]
    pexact ArithmeticBase.add_zero(${num a})
  · rw [num_succ, _root_.add_succ, num_succ]
    prw [ArithmeticBase.add_succ, ih]

/-- `Q` proves the equation `num a * num b = num (a * b)` for all natural numbers `a` and `b`. -/
fol_theorem mul_num (a b : Nat) : Q ⊢ ${num a} * ${num b} = ${num (a * b)} := by
  sigma_induction b with k ih
  · rw [num_zero, _root_.mul_zero, num_zero]
    pexact ArithmeticBase.mul_zero(${num a})
  · rw [num_succ, _root_.mul_succ]
    prw [ArithmeticBase.mul_succ, ih, (Q.add_num (a * k) a)]

fol_theorem add_assoc_num (n : Nat) : Q ⊢ ∀ x y, x + y + ${num n} = x + (y + num n) := by
  sigma_induction n with k ih
  · rw [num_zero]
    pintro x y
    prw [ArithmeticBase.add_zero]
  · rw [num_succ]
    pintro x y
    prw [ArithmeticBase.add_succ, ih]

fol_theorem add_num_cancel (n : Nat) : Q ⊢ ∀ x y, x + ${num n} = y + ${num n} → x = y := by
  sigma_induction n with k ih
  · rw [num_zero]
    pintro x y h
    prw [ArithmeticBase.add_zero, h]
  · rw [num_succ]
    pintro x y h
    prw [ArithmeticBase.add_succ, ArithmeticBase.add_succ] at h
    pexact ih(x, y)[Q.succ_inj(..)[h]]

fol_theorem succ_add_num (n : Nat) : Q ⊢ ∀ x, succ(x) + ${num n} = succ(x + num n) := by
  sigma_induction n with k ih
  · rw [num_zero]
    pintro x
    prw [ArithmeticBase.add_zero]
  · rw [num_succ]
    pintro x
    prw [ArithmeticBase.add_succ, ih]

fol_theorem zero_add_num (n : Nat) : Q ⊢ 0 + ${num n} = ${num n} := by
  have h := Q.add_num 0 n
  rw [num_zero, _root_.zero_add] at h
  pexact h

fol_theorem num_succ_ne_zero (n : Nat) : Q ⊢ ${num (S n)} ≠ 0 := by
  rw [num_succ]
  pexact ArithmeticBase.succ_ne_zero(${num n})

fol_theorem add_le_add_num_iff (n : Nat) : Q ⊢ ∀ x y, x + ${num n} ≤ y + ${num n} ↔ x ≤ y := by
  pintro x y
  pconstructor
  · pintro hle
    pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨a, ha⟩
    prw [← (Q.add_assoc_num n)(a, x)] at ha
    pexact Q.le_of_add_eq(a, _, _)[(Q.add_num_cancel n)(a + x, y)[ha]]
  · pintro hle
    pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨a, ha⟩
    papply Q.le_of_add_eq(a, _, _)
    prw [← (Q.add_assoc_num n)(a, x), ha]

fol_theorem add_lt_add_num_iff (n : Nat) : Q ⊢ ∀ x y, x + ${num n} < y + ${num n} ↔ x < y := by
  pintro x y
  pconstructor
  · pintro hle
    pcases ArithmeticBase.exists_add_of_lt(..)[hle] with ⟨a, ha⟩
    papply Q.lt_of_add_eq(a, _, _)
    papply (Q.add_num_cancel n)(a + succ(x), y)
    prw [Q.add_assoc_num n, Q.succ_add_num n, ha]
  · pintro hle
    pcases ArithmeticBase.exists_add_of_lt(..)[hle] with ⟨a, ha⟩
    papply Q.lt_of_add_eq(a, _, _)
    prw [← (Q.succ_add_num n)(x), ← (Q.add_assoc_num n)(a, succ(x)), ha]

fol_theorem not_le_num_succ_add (b d : Nat) : Q ⊢ ¬ ${num (S d + b)} ≤ ${num b} := by
  have hsum := Q.add_num (S d) b
  pintro hle
  pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨a, ha⟩
  phave hz : a + ${num (S d)} = 0
  · papply (Q.add_num_cancel b)(a + ${num (S d)}, 0)
    prw [Q.add_assoc_num b, hsum, Q.zero_add_num b, ha]
  pcases and_left[Q.add_eq_zero_iff(a, ${num (S d)}), hz] with ⟨ha0, hn0⟩
  pexact (Q.num_succ_ne_zero d)[hn0]

/-- A numerical inequality `a ≤ b` yields a `Q` proof of `num a ≤ num b`. -/
theorem le_num (a b : Nat) : a ≤ b → (Q ⊢ ${num a} ≤ ${num b}) := by
  intro h
  have hsum := Q.add_num (b - a) a
  rw [_root_.sub_add_cancel_of_le b a h] at hsum
  pexact Q.le_of_add_eq(${num (b - a)}, _, _)[hsum]

theorem lt_num (a b : Nat) : a < b → (Q ⊢ ${num a} < ${num b}) := by
  intro h
  have le := Q.le_num (S a) b h
  rw [num_succ] at le
  pexact and_left[Q.succ_le_iff_lt(${num a}, ${num b}), le]

theorem not_le_num (a b : Nat) : b < a → (Q ⊢ ¬ ${num a} ≤ ${num b}) := by
  intro h
  have he : S (a - S b) + b = a := by
    rw [_root_.succ_add, ← _root_.add_succ]
    exact _root_.sub_add_cancel_of_le a (S b) h
  rw [← he]
  pexact Q.not_le_num_succ_add b (a - S b)

theorem not_lt_num (a b : Nat) : b ≤ a → (Q ⊢ ¬ ${num a} < ${num b}) := by
  intro h
  have hn := Q.not_le_num (S a) b (and_right (_root_.lt_succ b a) h)
  rw [num_succ] at hn
  pintro hlt
  pexact hn[and_right[Q.succ_le_iff_lt(${num a}, ${num b}), hlt]]

theorem num_ne_of_lt (a b : Nat) : a < b → (Q ⊢ ${num a} ≠ ${num b}) := by
  intro hab
  pintro he
  papply (not_le_num b a hab)
  papply Q.le_of_add_eq(0, _, _)
  prw [zero_add_num b, he]

theorem num_ne_of_gt (a b : Nat) : b < a → (Q ⊢ ${num a} ≠ ${num b}) := by
  intro hab
  pintro he
  papply (not_le_num a b hab)
  papply Q.le_of_add_eq(0, _, _)
  prw [zero_add_num a, he]

extract_witness num_ne_of_lt num_ne_of_gt

/-- `numNeProof a b` constructs a Q proof that `num a ≠ num b` when `a` and `b` are distinct.
The order test `ltb a b` selects the proof branch directly from `a` and `b`. -/
def numNeProof (a b : Nat) : Nat :=
  ite (ltb a b) (num_ne_of_lt.witness a b) (num_ne_of_gt.witness a b)

theorem numNeProof_checked (a b : Nat) :
    ¬ a = b → IsProofOf language isAxiomOf (Formula.neg (Formula.equal language (num a) (num b)))
    (numNeProof a b) := by
  intro hne
  by_cases hab : a < b
  · rw [numNeProof, and_right (ltb_eq_one a b) hab]
    exact num_ne_of_lt.witness_correct a b hab
  · have hba : b < a := by
      rcases _root_.lt_or_eq_of_le b a (_root_.le_of_not_lt b a hab) with hlt | heq
      · exact hlt
      · exact false_elim (hne (eq_symm heq))
    rw [numNeProof, and_right (ltb_eq_zero a b) hab]
    exact num_ne_of_gt.witness_correct a b hba

theorem num_ne (a b : Nat) : ¬ a = b → (Q ⊢ ${num a} ≠ ${num b}) :=
  fun h => ⟨numNeProof a b, numNeProof_checked a b h⟩

fol_theorem eqNumDisj_succ_zero (n : Nat) : Q ⊢ eqNumDisj (S n) (num 0) := by
  sigma_induction n with k ih
  · pexact or_right[rfl]
  · pexact or_left[ih]

fol_theorem eqNumDisj_congr (n : Nat) : Q ⊢ free y x |
    x = y → eqNumDisj n x → eqNumDisj n y := by
  sigma_induction n with k ih
  · pintro he h
    passumption
  · pintro he (hx | hx)
    · pexact or_left[ih[he, hx]]
    · pright
      prw [he, hx]

fol_theorem eqNumDisj_succ_iff (n : Nat) : Q ⊢ free x |
    eqNumDisj (S n) succ(x) ↔
    eqNumDisj n x := by
  sigma_induction n with k ih
  · pconstructor
    · pintro (hf | he)
      · passumption
      · pexact ArithmeticBase.succ_ne_zero(x)[he]
    · pintro hf
      pexact false_elim[hf]
  · pconstructor
    · pintro (hx | he)
      · pexact or_left[and_left[ih, hx]]
      · pexact or_right[Q.succ_inj(x, ${num k})[he]]
    · pintro (hx | he)
      · pexact or_left[and_right[ih, hx]]
      · pright
        prw [he]

/-- In `Q`, `x < num n` is equivalent to the finite disjunction `eqNumDisj n x` of equations with
numerals below `n`. -/
fol_theorem lt_num_iff (n : Nat) : Q ⊢ free x | x < ${num n} ↔ eqNumDisj n x := by
  sigma_induction n with k ih
  · pconstructor
    · pexact Q.not_lt_zero(x)
    · pintro h
      pexact false_elim[h]
  · have previous := FOL.Provable.gen language Q.isAxiomOf _ ih
    have congruence := FOL.Provable.gen language Q.isAxiomOf _
      (FOL.Provable.gen language Q.isAxiomOf _ (Q.eqNumDisj_congr (S k)))
    have successors := FOL.Provable.gen language Q.isAxiomOf _
      (Q.eqNumDisj_succ_iff k)
    pconstructor
    · pintro hlt
      pcases Q.zero_or_succ(x) with hx | ⟨y, hy⟩
      · pexact congruence(0, x)[eq_symm[hx], (Q.eqNumDisj_succ_zero k)]
      · prw [hy] at hlt
        papply congruence(succ(y), x)[eq_symm[hy]]
        papply successors(y)
        papply previous(y)
        pexact and_left[Q.succ_lt_succ_iff(y, ${num k}), hlt]
    · pintro h
      pcases Q.zero_or_succ(x) with hx | ⟨y, hy⟩
      · prw [hx]
        pexact Q.zero_lt_succ(${num k})
      · phave hc := and_left[successors(y), congruence(x, succ(y))[hy, h]]
        prw [hy]
        pexact and_right[Q.succ_lt_succ_iff(y, ${num k}), and_right[previous(y), hc]]

fol_theorem le_num_iff (n : Nat) : Q ⊢ free x | x ≤ ${num n} ↔ eqNumDisj (S n) x := by
  pexact (Q.lt_num_iff (S n))

fol_theorem eq_or_ge_num (n : Nat) : Q ⊢ free x | eqNumDisj n x ∨ ${num n} ≤ x := by
  sigma_induction n with k ih
  · rw [eqNumDisj_zero, num_zero]
    pexact or_right[Q.zero_le(x)]
  · rw [eqNumDisj_succ, num_succ]
    pcases ih with h | hle
    · pexact or_left[or_left[h]]
    · pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨a, ha⟩
      pcases Q.zero_or_succ(a) with hz | ⟨b, hb⟩
      · pleft
        pright
        prw [hz, Q.zero_add_num k, ha]
      · pright
        papply Q.le_of_add_eq(b, _, _)
        prw [hb, ArithmeticBase.add_succ, Q.succ_add_num k, ha]

fol_theorem not_lt_num_of_ge (n : Nat) : Q ⊢ free x | ${num n} ≤ x → ¬ x < ${num n} := by
  pintro hle hlt
  pcases ArithmeticBase.exists_add_of_le(..)[hle] with ⟨b, hb⟩
  pcases ArithmeticBase.exists_add_of_lt(..)[hlt] with ⟨a, ha⟩
  phave hz : a + succ(b) = 0
  · papply (Q.add_num_cancel n)(a + succ(b), 0)
    prw [Q.add_assoc_num n, Q.succ_add_num n, hb, ha, Q.zero_add_num n]
  pcases and_left[Q.add_eq_zero_iff(a, succ(b)), hz] with ⟨ha0, hb0⟩
  pexact ArithmeticBase.succ_ne_zero(b)[hb0]

fol_theorem lt_or_ge_num (n : Nat) : Q ⊢ free x | x < ${num n} ∨ ${num n} ≤ x := by
  pcases (Q.eq_or_ge_num n) with h | h
  · pexact or_left[and_right[(Q.lt_num_iff n), h]]
  · pexact or_right[h]

fol_theorem le_or_gt_num (n : Nat) : Q ⊢ free x | x ≤ ${num n} ∨ ${num n} < x := by
  pcases (Q.lt_or_ge_num (S n)) with h | h
  · pexact or_left[h]
  · pexact or_right[and_left[Q.succ_le_iff_lt(${num n}, x), h]]

fol_theorem not_lt_num_iff (n : Nat) : Q ⊢ free x | ¬ x < ${num n} ↔ ${num n} ≤ x := by
  pconstructor
  · pintro hn
    pcases (Q.lt_or_ge_num n) with h | h
    · pexact false_elim[hn[h]]
    · passumption
  · pexact (Q.not_lt_num_of_ge n)

fol_theorem not_le_num_iff (n : Nat) : Q ⊢ free x | ¬ x ≤ ${num n} ↔ ${num n} < x := by
  pconstructor
  · pintro hn
    papply and_left[Q.succ_le_iff_lt(${num n}, x)]
    papply (Q.not_lt_num_iff (S n))
    pexact hn
  · pintro hlt hle
    phave hn : ¬ x < succ(${num n}) := and_right[(Q.not_lt_num_iff (S n)),
      and_right[Q.succ_le_iff_lt(${num n}, x), hlt]]
    pexact hn[hle]

fol_theorem not_ge_num_iff (n : Nat) : Q ⊢ free x | ¬ ${num n} ≤ x ↔ x < ${num n} := by
  pconstructor
  · pintro hn
    pcases (Q.lt_or_ge_num n) with h | h
    · passumption
    · pexact false_elim[hn[h]]
  · pintro hlt hge
    pexact (Q.not_lt_num_of_ge n)[hge, hlt]

fol_theorem not_gt_num_iff (n : Nat) : Q ⊢ free x | ¬ ${num n} < x ↔ x ≤ ${num n} := by
  prw [← Q.succ_le_iff_lt(${num n}, x)]
  pexact (Q.not_ge_num_iff (S n))

fol_theorem ne_num_iff (n : Nat) : Q ⊢ free x | x ≠ ${num n} ↔ x < ${num n} ∨ ${num n} < x := by
  have irreflexive := Q.not_lt_num n n (_root_.le_refl n)
  pconstructor
  · pintro hn
    pcases (Q.le_or_gt_num n) with hle | hgt
    · pcases and_left[(Q.le_num_iff n), hle] with hl | he
      · pexact or_left[and_right[(Q.lt_num_iff n), hl]]
      · pexact false_elim[hn[he]]
    · pexact or_right[hgt]
  · pintro (h | h) he
    all_goals
      papply irreflexive
      prw [he] at h
      pexact h

fol_theorem allEqNumDisj_iff (n : Nat) (p : formula of 1) : Q ⊢
    allEqNumDisj n p ↔ finiteConj n p := by
  sigma_induction n with k ih
  · pconstructor
    · pintro h hf
      passumption
    · pintro h x hf
      pexact false_elim[hf]
  · pcases ih with ⟨forward, backward⟩
    pconstructor
    · pintro h
      pconstructor
      · papply forward
        pintro x hx
        pexact h(x)[or_left[hx]]
      · pexact h(${num k})[or_right[rfl]]
    · pintro ⟨previous, last⟩ x (old | he)
      · pexact backward[previous](x)[old]
      · pexact and_right[(Equality.replace language Q.isAxiomOf x (num k) p)[he], last]

fol_theorem anyEqNumDisj_iff (n : Nat) (p : formula of 1) : Q ⊢
    anyEqNumDisj n p ↔ finiteDisj n p := by
  sigma_induction n with k ih
  · pconstructor
    · pintro ⟨x, hf, hp⟩
      passumption
    · pintro hf
      pexact false_elim[hf]
  · pcases ih with ⟨forward, backward⟩
    pconstructor
    · pintro ⟨x, (old | he), hp⟩
      · pexact or_left[forward[⟨x, old, hp⟩]]
      · pexact or_right[and_left[(Equality.replace language Q.isAxiomOf x (num k) p)[he], hp]]
    · pintro (previous | last)
      · pcases backward[previous] with ⟨x, hc, hp⟩
        pexact ⟨x, or_left[hc], hp⟩
      · pexact ⟨${num k}, or_right[rfl], last⟩

/-- A numeral-bounded universal quantifier is equivalent in `Q` to its finite conjunction. -/
fol_theorem boundedAll_iff_finiteConj (n : Nat) (p : formula of 1) : Q ⊢
    boundedAll n p ↔ finiteConj n p := by
  have cases := FOL.Provable.gen language Q.isAxiomOf _ (Q.lt_num_iff n)
  pcases allEqNumDisj_iff n p with ⟨forward, backward⟩
  pconstructor
  · pintro h
    papply forward
    pintro x hx
    pexact h(x)[and_right[cases(x), hx]]
  · pintro h x hx
    pexact backward[h](x)[and_left[cases(x), hx]]

/-- A numeral-bounded existential quantifier is equivalent in `Q` to its finite disjunction. -/
fol_theorem boundedAny_iff_finiteDisj (n : Nat) (p : formula of 1) : Q ⊢
    boundedAny n p ↔ finiteDisj n p := by
  have cases := FOL.Provable.gen language Q.isAxiomOf _ (Q.lt_num_iff n)
  pcases anyEqNumDisj_iff n p with ⟨forward, backward⟩
  pconstructor
  · pintro ⟨x, hl, hp⟩
    pexact forward[⟨x, and_left[cases(x), hl], hp⟩]
  · pintro h
    pcases backward[h] with ⟨x, hc, hp⟩
    pexact ⟨x, and_right[cases(x), hc], hp⟩

end Q

extract_witness FOL.Q.add_assoc_num FOL.Q.add_eq_zero_iff FOL.Q.add_num_cancel FOL.Q.add_one
  FOL.Q.allEqNumDisj_iff FOL.Q.anyEqNumDisj_iff
  FOL.Q.boundedAll_iff_finiteConj FOL.Q.boundedAny_iff_finiteDisj FOL.Q.eq_or_ge_num FOL.Q.le_num
  FOL.Q.le_or_gt_num FOL.Q.lt_num FOL.Q.lt_num_iff FOL.Q.lt_or_ge_num FOL.Q.lt_succ_iff_le
  FOL.Q.mul_num FOL.Q.not_le_num_succ_add FOL.Q.not_le_num
  FOL.Q.num_succ_ne_zero FOL.Q.succ_le_iff_lt FOL.Q.succ_le_succ_iff FOL.Q.succ_lt_succ_iff
  FOL.Q.zero_lt_succ FOL.Q.zero_or_succ

end

end FOL
