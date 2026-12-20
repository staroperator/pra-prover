module

public import PRAProver.Library.FOL.Arithmetic.Incompleteness.Provability

/-!
# Gödel's incompleteness theorems in arithmetic

The theory `T` extends Robinson arithmetic (Q) in the language of arithmetic. A primitive-recursive
program with code `e` computes the binary axiom-witness checker `T A w`, and `tr` supplies its
computation trees.

- `Arithmetic.diagonal p` constructs a fixed point of the one-variable formula `p`.
  `Q.diagonal_lemma` proves in Q that the fixed point is equivalent to `p` applied to the
  numeral for its own code.
- `Q.incomplete_of_subtheory` proves that if `T` is consistent, `Arithmetic.rosser e` is an
  independent sentence in `T`. The instances are `Q.incomplete`, `ISigma₁.incomplete`, and
  `PA.incomplete`.
- `ISigma₁.goedel_iff_con` proves in IΣ₁ that `Arithmetic.goedel e` is equivalent to the
  consistency of `T`.
- `ISigma₁.con_unprovable_of_subtheory` shows that if `T` extends IΣ₁ and is consistent, it
  cannot prove its own consistency. `ISigma₁.con_unprovable` and `PA.con_unprovable` specialize
  the result to IΣ₁ and Peano arithmetic (PA).
-/

namespace FOL

pra

namespace Arithmetic

/-- Replace free variable `0` of `A` by the numeral for the code of `A`. -/
def diagonalStep : Nat → Nat := fun A => Formula.instantiate language A (num A)

derive_primrec diagonalStep

fol_def diagonalBody over Arithmetic (p : formula of 1) : formula of 1 := fun x =>
  ∃ y, (rep diagonalStep.code)(x, y) ∧ p(y)

/-- The fixed point of the one-variable formula `p` at variable `0`. -/
fol_def diagonal over Arithmetic : formula of 1 → formula := fun p =>
  ${diagonalStep (diagonalBody p)}

end Arithmetic

namespace Q

open Arithmetic

/-- `Q` proves that `Arithmetic.diagonal p` is equivalent to `p` applied to the numeral for the
code of `Arithmetic.diagonal p`. -/
fol_theorem diagonal_lemma (p : formula of 1) : Q ⊢
    Arithmetic.diagonal p ↔ p(${num (Arithmetic.diagonal p)}) := by
  let a := diagonalBody p
  have h := rep_num_iff diagonalStep.code a (Arithmetic.diagonal p) ⟨_, diagonalStep.computedBy a⟩
  let d := fol_formula[Arithmetic | ${a}(${num a})]
  rw [Arithmetic.diagonal, diagonalStep, Formula.instantiate_eq_subst] at h
  rw [Arithmetic.diagonal, diagonalStep, Formula.instantiate_eq_subst]
  pconstructor
  · pintro ⟨y, hy, hp⟩
    phave eq := and_left[h(y), hy]
    prw [eq] at hp
    pexact hp
  · pintro hp
    pexact ⟨${num d}, and_right[h(${num d}), rfl], hp⟩

end Q

namespace Arithmetic

/-- `diagonal p` is closed when replacing every free variable of `p` beyond position `0` by a
constant leaves `p` unchanged. -/
theorem diagonal_closed (p : Nat) :
    Formula.subst (liftSubst (closeAbove language 0) language 1) language p = p →
    Formula.Closed language (diagonal p) := by
  intro hp
  let a := diagonalBody p
  rw [diagonal, diagonalStep]
  refine Formula.closed_instantiate_of_closeAbove language a (num a) constants_pos ?_ (bound_num a)
  rw [diagonalBody.subst (closeAbove language 0) p, hp]

/-! ## First incompleteness

`rosserBody e` uses the graph formula `rep Formula.neg.code` to relate a formula code to the
code of its negation. The fixed point `rosser e` compares the proofs of these two formulas.

In `Q.rosser_independent`, consistency of `T` rules out proofs of both sides together.
If `p` proves the sentence in `T`, Q verifies this proof and rules out proofs of the negation
with codes at most `p`. If `q` proves the negation in `T`, Q rules out proofs of the sentence
with codes below `q` and uses `q` itself as the witness for every code at least `q`.
In each case, Q proves the opposite side and `Subtheory language Q.isAxiomOf T` transfers
that derivation to `T`. -/

fol_def rosserBody over Arithmetic (e : Nat) : formula of 1 := fun x =>
  ∀ p, proofOf language e x p → ∃ q, q ≤ p ∧
    ∃ y, (rep Formula.neg.code)(x, y) ∧ proofOf language e y q

/-- Rosser's sentence for the theory in `Arithmetic.language` with binary axiom-witness checker
code `e`, stating that every proof of the sentence is accompanied by a proof of its negation with
an equal or smaller code. -/
fol_def rosser over Arithmetic (e : Nat) : formula := diagonal (rosserBody e)

theorem rosser_closed (e : Nat) : Formula.Closed language (rosser e) :=
  diagonal_closed (rosserBody e) (rosserBody.subst (closeAbove language 0) e)

end Arithmetic

namespace Q

open Arithmetic

theorem rosser_iff (e : Nat) :
    (Q ⊢ rosser e ↔ ∀ p, proofOf language e ${num (rosser e)} p →
      ∃ q, q ≤ p ∧ proofOf language e ${num (Formula.neg (rosser e))} q) := by
  rw [rosser]
  let R := Arithmetic.diagonal (rosserBody e)
  have neg := rep_num_iff Formula.neg.code R _ ⟨_, Formula.neg.computedBy R⟩
  have fixed := diagonal_lemma (rosserBody e)
  pconstructor
  · pintro h
    phave forward := and_left[fixed, h]
    pintro p hp
    pcases forward(p)[hp] with ⟨q, le, y, hy, hq⟩
    phave eq := and_left[neg(y), hy]
    prw [eq] at hq
    pexact ⟨q, le, hq⟩
  · pintro h
    papply and_right[fixed]
    pintro p hp
    pcases h(p)[hp] with ⟨q, le, hq⟩
    pexact ⟨q, le, ${num (Formula.neg R)}, and_right[neg(${num (Formula.neg R)}), rfl], hq⟩

theorem rosser_independent (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → Independent language T (rosser e) := by
  intro computes inclusion consistent
  let R := rosser e
  let N := Formula.neg R
  have incompatible := Consistent.not_both language T consistent R
  have checked := proofOf_num language T e tr computes
  have none := not_proofOf_of_unprovable language T e tr computes
  constructor
  · rintro ⟨p, hp⟩
    have positive := checked R p hp
    have absent := none N (S p) (incompatible ⟨p, hp⟩)
    rw [num_succ] at absent
    refine incompatible ⟨p, hp⟩ (inclusion N ?_)
    pintro h
    pcases and_left[rosser_iff e, h](${num p})[positive] with ⟨q, le, negative⟩
    pexact absent(q)[le, negative]
  · rintro ⟨q, hq⟩
    have negative := checked N q hq
    have absent := none R q (fun h => incompatible h ⟨q, hq⟩)
    have cases := Provable.gen language isAxiomOf _ (lt_or_ge_num q)
    refine incompatible (inclusion R ?_) ⟨q, hq⟩
    papply and_right[rosser_iff e]
    pintro p hp
    pcases cases(p) with lt | le
    · pexact false_elim[absent(p)[lt, hp]]
    · pexact ⟨${num q}, le, negative⟩

/-- **First incompleteness by Rosser's argument.** Every consistent extension `T` of `Q` in the
language of arithmetic whose binary axiom-witness checker is primitive recursive has an
independent sentence. -/
theorem incomplete_of_subtheory (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → Incomplete language T := by
  intro computes inclusion consistent
  exact ⟨rosser e, rosser_closed e, rosser_independent T e tr computes inclusion consistent⟩

/-- **First incompleteness for Robinson arithmetic.** If `Q` is consistent, it has an independent
sentence. -/
theorem incomplete : Consistent language isAxiomOf → Incomplete language isAxiomOf :=
  incomplete_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace
    isAxiomOf.computedBy (Subtheory.refl language isAxiomOf)

end Q

namespace ISigma₁

open Arithmetic

/-- **First incompleteness for IΣ₁.** If IΣ₁ is consistent, it has an independent sentence. -/
theorem incomplete : Consistent language isAxiomOf → Incomplete language isAxiomOf :=
  Q.incomplete_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace
    isAxiomOf.computedBy Q.subtheory_ISigma₁

end ISigma₁

namespace PA

open Arithmetic

/-- **First incompleteness for PA.** If PA is consistent, it has an independent sentence. -/
theorem incomplete : Consistent language isAxiomOf → Incomplete language isAxiomOf :=
  Q.incomplete_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace
    isAxiomOf.computedBy Q.subtheory_PA

end PA

/-! ## Second incompleteness

Q proves that Gödel's sentence for `T` asserts its own unprovability. If `T` extends Q and has a
primitive-recursive axiom-witness checker, IΣ₁ proves that this sentence is equivalent to the
consistency of `T`. When `T` extends IΣ₁, a proof of consistency in `T` would therefore yield
a proof of Gödel's sentence in `T`.
-/

namespace Arithmetic

/-- Gödel's sentence for the theory with axiom-witness checker code `e` asserts its own
unprovability in that theory. -/
fol_def goedel over Arithmetic (e : Nat) : formula :=
  diagonal (fun x => ¬ (pr language e x))

end Arithmetic

namespace Q

open Arithmetic

theorem goedel_iff (e : Nat) :
    Q ⊢ goedel e ↔ ¬ pr language e ${num (goedel e)} := by
  pexact diagonal_lemma (fun x => ¬ (pr language e x))

theorem goedel_imp (e : Nat) :
    Q ⊢ goedel e → ¬ pr language e ${num (goedel e)} := by
  pexact and_left[goedel_iff e]

theorem goedel_unprovable (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → ¬ Provable language T (goedel e) := by
  intro computes inclusion consistent h
  exact Consistent.not_both language T consistent _
    (Arithmetic.pr_of_provable T e tr computes inclusion (goedel e) h)
    (Provable.mp language T _ _ (inclusion _ (goedel_imp e)) h)

end Q

namespace ISigma₁

open Arithmetic

/-- If `T` extends Q and `e` computes its axiom-witness checker, IΣ₁ proves that Gödel's
sentence for `T` is equivalent to the consistency of `T`. -/
theorem goedel_iff_con (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language Q.isAxiomOf T →
    (ISigma₁ ⊢ goedel e ↔ con language e) := by
  intro computes inclusion
  let G := goedel e
  let P := pr language e (num G)
  have necessitate := Q.pr_of_provable language T e tr computes
  have explosion := necessitate _ (Provable.falsum_imp language T G)
  have negative := necessitate _ (inclusion _ (Q.goedel_imp e))
  have twice := pr_pr_num_of_Q_subtheory T e tr language e G computes inclusion
  pconstructor
  · pintro g h
    pexact (Q.goedel_imp e)[g, (pr_mp_num language e Formula.falsum G)[explosion, h]]
  · pintro h
    papply and_right[Q.goedel_iff e]
    pintro p
    papply h
    pexact (pr_mp_num language e P Formula.falsum)[
      (pr_mp_num language e G (Formula.neg P))[negative, p], twice[p]]

/-- **Gödel's second incompleteness theorem.** If `T` is a consistent extension of IΣ₁ in the
language of arithmetic and `e` computes its axiom-witness checker, `T` cannot prove its own
consistency as expressed by `con language e`. -/
theorem con_unprovable_of_subtheory (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → ¬ Provable language T (con language e) := by
  intro computes inclusion consistent h
  have extendsQ := Subtheory.trans language Q.isAxiomOf isAxiomOf T Q.subtheory_ISigma₁ inclusion
  apply Q.goedel_unprovable T e tr computes extendsQ consistent
  refine Provable.mp language T (con language e) (goedel e) (inclusion _ ?_) h
  pexact and_right[goedel_iff_con T e tr computes extendsQ]

/-- **Gödel's second incompleteness theorem for IΣ₁.** If IΣ₁ is consistent, it cannot prove
its own consistency. -/
theorem con_unprovable :
    Consistent language isAxiomOf → ¬ (ISigma₁ ⊢ con language isAxiomOf.code) :=
  con_unprovable_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace
    isAxiomOf.computedBy (Subtheory.refl language isAxiomOf)

end ISigma₁

namespace PA

open Arithmetic

/-- **Gödel's second incompleteness theorem for PA.** If PA is consistent, it cannot prove
its own consistency. -/
theorem con_unprovable : Consistent language isAxiomOf → ¬ (PA ⊢ con language isAxiomOf.code) :=
  ISigma₁.con_unprovable_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace
    isAxiomOf.computedBy ISigma₁.subtheory_PA

end PA

end

end FOL
