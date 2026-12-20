module

public import PRAProver.Library.FOL.Arithmetic.Computability
public import PRAProver.Library.FOL.Arithmetic.Representation.Theorems

/-!
# Verifying proofs in Robinson arithmetic

Robinson arithmetic (Q) can verify individual proofs in a first-order theory `T` with language
code `L`. The primitive-recursive program with code `e` computes `T A w` on the Cantor pair
`(A, w)`. A theory axiom in a proof carries both its formula code `A` and a witness `w` for
which `T A w = 1`.

- `Arithmetic.proofOf L e a p` says that `p` encodes a proof of the formula with code `a` in `T`.
- `Arithmetic.pr L e a` asserts that such a proof exists. `Arithmetic.con L e` asserts that
  `T` has no proof of falsity.
- `Q.pr_of_provable` proves the first Hilbert–Bernays–Löb provability condition.
-/

namespace FOL

pra

namespace Arithmetic

/-- `proofOf L e a p` states that `p` encodes a valid proof with conclusion `a` in language `L`
from the axioms accepted by the binary axiom-witness checker with program code `e`. -/
fol_def proofOf over Arithmetic (L e : Nat) : term → term → formula := fun a p =>
  (rep (FOL.isProof.code L e))(p, 1) ∧ (rep FOL.Proof.conclusion.code)(p, a)

/-- `pr L e a` states that the formula encoded by `a` has a proof in language `L` from the axioms
accepted by the binary axiom-witness checker with program code `e`. -/
fol_def pr over Arithmetic (L e : Nat) : term → formula := fun a => ∃ p, proofOf L e a p

/-- `con L e` states that no proof in language `L` from the axioms accepted by witness-checker
code `e` concludes `Formula.falsum`. -/
fol_def con over Arithmetic (L e : Nat) : formula := ¬ pr L e ${num Formula.falsum}

end Arithmetic

namespace Q

open Arithmetic

fol_theorem pr_of_proofOf (L e : Nat) : Q ⊢ ∀ a p, proofOf L e a p → pr L e a := by
  pintro a p h
  pexact ⟨p, h⟩

theorem proofOf_num_of_evaluates (L e : Nat) : ∀ A p,
    Primrec.Evaluates (isProof.code L e) p 1 → Primrec.Evaluates Proof.conclusion.code p A →
    (Q ⊢ proofOf L e ${num A} ${num p}) := by
  intro A p hp ha
  have check := rep_num_iff (isProof.code L e) p 1 hp
  have result := rep_num_iff Proof.conclusion.code p A ha
  rw [num_succ 0, num_zero] at check
  pexact ⟨and_right[check(1), rfl], and_right[result(${num A}), rfl]⟩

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

end

end FOL
