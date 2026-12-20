module

public import PRAProver.Library.FOL.Arithmetic.PRAToISigma1
public import PRAProver.Library.FOL.PRA.Provability.ArithmeticD2

/-!
# The Hilbert–Bernays–Löb provability conditions in arithmetic

The program with code `e` checks axiom witnesses for a theory `T` in the language with code `L`.
The formula `Arithmetic.pr L e a` says that `T` proves the formula with code `a`.

- `Q.pr_of_provable` shows that Robinson arithmetic (Q) can verify each proof in `T`.
- `Arithmetic.pr_of_provable` gives `T ⊢ pr_T(⌜A⌝)` whenever `T` extends Q and proves `A`.
- `ISigma₁.pr_pr_num_of_Q_subtheory` applies to any extension `U` of Q with a primitive-recursive
  axiom-witness checker. IΣ₁ proves that if `T` proves a formula, `U` proves that `T` proves it.
- `ISigma₁.pr_mp_num` proves in IΣ₁ that provability in `T` is closed under modus ponens.
-/

namespace FOL

pra

/-! ## The first provability condition -/

namespace Q

open Arithmetic

theorem proofOf_num (L : Nat) (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → ∀ A p, IsProofOf L T A p →
    (Q ⊢ proofOf L e ${num A} ${num p}) := by
  intro computes A p h
  have check := isProof.computedBy L e T tr computes p
  have result := Proof.conclusion.computedBy p
  rw [and_left h] at check
  rw [and_right h] at result
  exact proofOf_num_of_evaluates L e A p ⟨_, check⟩ ⟨_, result⟩

/-- **The first Hilbert–Bernays–Löb provability condition.** If `T ⊢ A`, then `Q ⊢ pr_T(⌜A⌝)`.
Here `T` is a first-order theory in language `L` whose binary axiom-witness checker `T A w` is
computed by program code `e` with computation trace witness `tr`. -/
theorem pr_of_provable (L : Nat) (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → ∀ A, Provable L T A → (Q ⊢ pr L e ${num A}) := by
  rintro computes A ⟨p, h⟩
  pexact ⟨${num p}, proofOf_num L T e tr computes A p h⟩

end Q

namespace Arithmetic

/-- **The first Hilbert–Bernays–Löb provability condition for extensions of Q.** If `T` extends
Q and `e` computes its axiom-witness checker, then `T ⊢ A` implies `T ⊢ pr_T(⌜A⌝)`. -/
theorem pr_of_provable (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language Q.isAxiomOf T →
    ∀ A, Provable language T A → Provable language T (pr language e (num A)) :=
  fun computes inclusion A h => inclusion _ (Q.pr_of_provable language T e tr computes A h)

end Arithmetic

namespace Q

open Arithmetic

/-! ## Checking a finite interval of proof codes

When `A` has no proof in `T`, every code `p` below `n` either fails the proof checker for `T` or
has a conclusion different from `A`. Extracted witnesses for `not_proofOf_of_rejected` and
`not_proofOf_of_conclusion_ne` supply a `Q` refutation for each code below `n`, which
`not_proofOf_of_unprovable` combines into a bounded universal theorem in `Q`. -/

theorem not_proofOf_of_rejected (L e A p v t : Nat) :
    Primrec.Computation.Evaluates (isProof.code L e) p v t → ¬ v = 1 →
    (Q ⊢ ¬ proofOf L e ${num A} ${num p}) := by
  intro h ne
  have check := rep_num_iff (isProof.code L e) p v ⟨t, h⟩
  have different := num_ne v 1 ne
  rw [num_succ 0, num_zero] at different
  pintro ⟨valid, _⟩
  pexact different[eq_symm[and_left[check(1), valid]]]

theorem not_proofOf_of_conclusion_ne (L e A p : Nat) : ¬ Proof.conclusion p = A →
    (Q ⊢ ¬ proofOf L e ${num A} ${num p}) := by
  intro ne
  have result := rep_num_iff Proof.conclusion.code p _ ⟨_, Proof.conclusion.computedBy p⟩
  pintro ⟨_, concludes⟩
  pexact (num_ne (Proof.conclusion p) A ne)[eq_symm[and_left[result(${num A}), concludes]]]

extract_witness not_proofOf_of_rejected not_proofOf_of_conclusion_ne

/-- If `A` has no proof in `T`, `Q` refutes every proposed proof code for `A` in `T` below a
given numeral `num n`. -/
theorem not_proofOf_of_unprovable (L : Nat) (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → ∀ A n, ¬ Provable L T A →
    (Q ⊢ ∀ p, p < ${num n} → ¬ proofOf L e ${num A} p) := by
  intro computes A n h
  let test := isProof L T
  let trace := isProof.trace L e T tr
  let proof := fun p => ite (eqb (test p) 1)
    (not_proofOf_of_conclusion_ne.witness L e A p)
    (not_proofOf_of_rejected.witness L e A p (test p) (trace p))
  let body := fol_formula[Arithmetic | ¬ proofOf L e ${num A} #0]
  have all := boundedAll_of_isProofOf body n proof (by
    intro p _
    rw [Formula.instantiate_neg, Formula.instantiate_eq_subst,
      proofOf.subst (consSubst (num p) (shiftSubst language 0)) L e _ _,
      subst_num (consSubst (num p) (shiftSubst language 0)),
      Term.subst_var (consSubst (num p) (shiftSubst language 0)),
      consSubst_zero (num p) (shiftSubst language 0)]
    by_cases accepted : test p = 1
    · rw [and_right (eqb_eq_one _ _) accepted, ite_succ]
      exact not_proofOf_of_conclusion_ne.witness_correct L e A p (fun eq => h ⟨p, accepted, eq⟩)
    · rw [and_right (eqb_eq_zero _ _) accepted, ite_zero]
      exact not_proofOf_of_rejected.witness_correct L e A p _ _
        (isProof.computedBy L e T tr computes p) accepted)
  pexact all

end Q

/-! ## Translating provability

The translation of a PRA proof check compares the output of each program with a numeral.
The graph of a numeral is equivalent to equality with the corresponding arithmetic numeral.
This gives the two instances of `Arithmetic.rep` in `Arithmetic.proofOf`.
-/

namespace PRA

open Arithmetic

/-- In IΣ₁ the translation of the PRA provability predicate at a numeral is equivalent to the
arithmetic provability predicate for the same language, axiom checker and formula code. -/
theorem toArithmetic_pr_num_iff (L e n : Nat) : ISigma₁ ⊢
    ${toArithmetic (pr L e (num n))} ↔ Arithmetic.pr L e ${Arithmetic.num n} := by
  rw [pr, proofOf, Term.shift_eq_subst_shiftSubst, subst_num _, toArithmetic_ex,
    toArithmetic_conj, toArithmetic_equal, toArithmetic_equal, termGraph_eval,
    termGraph_eval, termGraph_var]
  let x := Term.var Arithmetic.language 0
  have check := sameValue_evalValue_num_iff (isProof.code L e) 1 x
  have result := sameValue_evalValue_num_iff Proof.conclusion.code n x
  rw [num_succ, num_zero, Arithmetic.num_succ, Arithmetic.num_zero] at check
  phave hc := Provable.gen Arithmetic.language ISigma₁.isAxiomOf _ check
  phave hr := Provable.gen Arithmetic.language ISigma₁.isAxiomOf _ result
  pconstructor
  · pintro ⟨q, hq, h⟩
    pexact ⟨q, and_left[hc(q), hq], and_left[hr(q), h]⟩
  · pintro ⟨q, hq, h⟩
    pexact ⟨q, and_right[hc(q), hq], and_right[hr(q), h]⟩

end PRA

namespace ISigma₁

open Arithmetic

/-! ## The second and third provability conditions in IΣ₁ -/

/-- **The second Hilbert–Bernays–Löb provability condition.** If `U` extends Q and `u` computes
its axiom-witness checker, IΣ₁ proves that provability of `A` in the theory with language code
`L` and checker code `T` implies provability in `U` of that arithmetic provability statement. -/
theorem pr_pr_num_of_Q_subtheory (U : Nat → Nat → Nat) (u : Nat) (tr : Nat → Nat)
    (L T A : Nat) : Primrec.ComputedBy₂ U u tr →
    Subtheory language Q.isAxiomOf U →
    (ISigma₁ ⊢ pr L T ${num A} → pr language u ${num (pr L T (num A))}) := by
  intro computes inclusion
  have h := PRA.provable_toArithmetic _
    (PRA.pr_pr_num_of_Q_subtheory U u tr L T A computes inclusion)
  rw [PRA.toArithmetic_imp] at h
  prw [← (PRA.toArithmetic_pr_num_iff L T A),
    ← (PRA.toArithmetic_pr_num_iff language u (pr L T (num A)))]
  pexact h

theorem pr_pr_num (L T A : Nat) :
    (ISigma₁ ⊢ pr L T ${num A} → pr language isAxiomOf.code ${num (pr L T (num A))}) :=
  pr_pr_num_of_Q_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace L T A
    isAxiomOf.computedBy Q.subtheory_ISigma₁

/-- **The third Hilbert–Bernays–Löb provability condition.** IΣ₁ proves that provability in the
theory with language code `L` and checker code `T` is closed under modus ponens. -/
theorem pr_mp_num (L T : Nat) : ∀ a b,
    (ISigma₁ ⊢ pr L T ${num (Formula.imp a b)} → pr L T ${num a} → pr L T ${num b}) := by
  intro a b
  have h := PRA.provable_toArithmetic _ (PRA.pr_mp_num L T a b)
  rw [PRA.toArithmetic_imp, PRA.toArithmetic_imp] at h
  prw [← (PRA.toArithmetic_pr_num_iff L T (Formula.imp a b)),
    ← (PRA.toArithmetic_pr_num_iff L T a), ← (PRA.toArithmetic_pr_num_iff L T b)]
  pexact h

end ISigma₁

end

end FOL
