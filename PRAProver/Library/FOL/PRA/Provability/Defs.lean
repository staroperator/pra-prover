module

public import PRAProver.Library.FOL.PRA.Numeral

/-!
# Provability in a primitive recursive theory

This module defines the provability and consistency formulas of a primitive recursive theory inside
the first-order theory of PRA, parameterized by a language code `L` and a program code `T` for the
theory's axiom-witness checker (which takes a paired formula code and witness code `(A, w)`). For
the first-order theory of PRA itself, these codes are `FOL.PRA.language` and
`FOL.PRA.isAxiomOf.code`.

- `FOL.PRA.proofOf L T a p` states in first-order PRA that `p` encodes a valid proof of the formula
  with code `a` in language `L` from the axioms accepted by program `T`.
- `FOL.PRA.pr L T a` states that the formula with code `a` has a proof in `T`, and
  `FOL.PRA.pr_of_proofOf` proves `proofOf L T a p → pr L T a` inside first-order PRA.
- `FOL.PRA.con L T` states that `T` does not prove `Formula.falsum`.
-/

pra

namespace FOL.PRA

/-- `proofOf L T a p` says that `p` encodes a proof with conclusion `a` in the language `L`
from the axioms recognized by program `T`. -/
fol_def proofOf over PRA (L T : Nat) : term → term → formula := fun a p =>
  (eval (FOL.isProof.code L T))(p) = 1 ∧ (eval FOL.Proof.conclusion.code)(p) = a

/-- Formula `pr_T(a)` asserts that there exists a proof of the formula encoded by `a` from theory
`T` (encoded as program code of its axioms) of language `L`.

Use `num A` for `a` to assert provability of the formula with code `A`. -/
fol_def pr over PRA (L T : Nat) : term → formula := fun a => ∃ p, proofOf L T a p

fol_theorem pr_of_proofOf (L T : Nat) : PRA ⊢ ∀ a p,
    proofOf L T a p → pr L T a := by
  pintro a p checked
  pexact ⟨p, checked⟩

/-- Sentence `con_T` asserts the consistency of the theory `T` in PRA. -/
fol_def con over PRA (L T : Nat) : formula :=
  ¬ pr L T ${num Formula.falsum}

end FOL.PRA

end
