module

public import PRAProver.Library.FOL.Arithmetic.Computability
public import PRAProver.Library.FOL.Arithmetic.Representation.Theorems

/-!
# Arithmetic formulas for provability and consistency

Robinson arithmetic (Q) can verify individual proofs in a first-order theory `T` with language
code `L`. The primitive-recursive program with code `e` computes `T A w` on the Cantor pair
`(A, w)`. A theory axiom in a proof carries both its formula code `A` and a witness `w` for
which `T A w = 1`.

- `Arithmetic.proofOf L e a p` says that `p` encodes a proof of the formula with code `a` in `T`.
- `Arithmetic.pr L e a` asserts that such a proof exists. `Arithmetic.con L e` asserts that
  `T` has no proof of falsity.
- `Q.proofOf_num_of_evaluates` verifies a proof in Q given the computations of the proof checker
  and the conclusion of the proof.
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

end Q

end

end FOL
