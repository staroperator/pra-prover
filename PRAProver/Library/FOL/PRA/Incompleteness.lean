module

public import PRAProver.Library.FOL.Common.Bound
public import PRAProver.Library.FOL.PRA.Provability.D2

/-!
# Gödel's incompleteness theorems for PRA and its extensions

The proofs use the PRA language. The theory `T` extends the first-order theory of PRA in the
same language. Its axiom checker accepts a witness `w` for a formula `A` when `T A w = 1`.
The hypothesis `Primrec.ComputedBy₂ T e tr` supplies the checker code `e` and computation trees
for its inputs. The hypothesis `Subtheory language isAxiomOf T` lets us use every theorem of PRA
in `T`.

- `diagonal` constructs a fixed point of a formula with one free variable. The lemma
  `diagonal_lemma` proves in PRA that the fixed point is equivalent to the original formula
  applied to the numeral for the fixed point's code.
- `incomplete_of_subtheory` uses Rosser's sentence `rosser e` to show that `T` has an independent
  sentence if it is consistent.
- `goedel_iff_con` proves in PRA that Gödel's sentence `goedel e` is equivalent to
  `con language e`. If `T` is consistent, `con_unprovable_of_subtheory` shows that `T` cannot
  prove this consistency statement.
- `incomplete` and `con_unprovable` specialize the first and second incompleteness theorems to the
  first-order theory of PRA.
-/

pra

namespace FOL.PRA

/-! ## Bounded verification in PRA

If a formula has no proof in `T`, PRA can rule out every proof code from zero through any given
numeral `n`. It does so by evaluating a finite search over the first `S n` codes. Both directions
of Rosser's argument use this fact.
-/

derive_fol_pra (public := true) _root_.eq_zero_of_anyBelow as eq_zero_of_anyBelow

derive_fol_pra _root_.leb_total as leb_total

derive_fol_pra _root_.eqb_self as eqb_self

theorem eval_ne_num_of_forall_ne (f tr : Nat → Nat) (e : Nat) :
    Primrec.ComputedBy f e tr → ∀ a n, (∀ i, i ≤ n → ¬ f i = a) →
    (PRA ⊢ ∀ i, (eval leb.code)(pair(i, ${num n})) = 1 → (eval e)(i) ≠ ${num a}) := by
  intro computes a n h
  let test := fun i => eqb (f i) a
  let c := Primrec.Code.const a
  let k := Primrec.Code.comp eqb.code (Primrec.Code.pair e c)
  have checked := Primrec.Computation.computedBy_binary eqb f (fun _ => a) tr _ _ eqb.code e c
    eqb.computedBy computes (Primrec.Computation.evaluates_const a)
  have absent : anyBelow test (S n) = 0 :=
    and_right (anyBelow_eq_zero test (S n)) (fun i hi =>
      and_right (eqb_eq_zero _ _) (h i (and_left (lt_succ i n) hi)))
  have result := anyBelow.computedBy k test _ checked (S n)
  rw [absent] at result
  have value := eval_num_of_evaluates (anyBelow.code k) (S n) 0 _ result
  rw [num_succ, num_zero] at value
  pintro i le equal
  phave zero := (eq_zero_of_anyBelow k)(${num n})[value](i)[le]
  prw [PRA.eval_comp eqb.code (Primrec.Code.pair e c), PRA.eval_pair e c,
    EquationCompleteness.constant_value a, equal, eqb_self] at zero
  pexact PRA.succ_ne_zero(0)[zero]

theorem not_proofOf_of_unprovable (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → ∀ A n, ¬ Provable language T A →
    (PRA ⊢ ∀ p, (eval leb.code)(pair(p, ${num n})) = 1 →
      ¬ proofOf language e ${num A} p) := by
  intro computes A n h
  let f := isProof language T
  let c := isProof.code language e
  let g := fun i => pair (f i) (Proof.conclusion i)
  let k := Primrec.Code.pair c Proof.conclusion.code
  have checked := Primrec.Computation.evaluates_pairTrace f Proof.conclusion _ _ c
    Proof.conclusion.code (isProof.computedBy language e T tr computes)
    Proof.conclusion.computedBy
  have none := eval_ne_num_of_forall_ne g _ k checked (pair 1 A) n
    (fun i _ equal => h ⟨i, pair_injective _ _ _ _ equal⟩)
  pintro p le ⟨verified, concludes⟩
  papply none(p)[le]
  prw [PRA.eval_pair c Proof.conclusion.code, verified, concludes, ← pair_num 1 A, num_one]

/-! ## Diagonal lemma -/

fol_def diagonalStep over PRA (p : formula of 1) : Nat → formula :=
  fun e => p((eval e)(num e))

derive_primrec diagonalStep

/-- The fixed point of the one-variable formula `p`. -/
fol_def diagonal over PRA : formula of 1 → formula := fun p =>
  diagonalStep p (diagonalStep.code p)

/-- PRA proves that the fixed point is equivalent to `p` applied to its code. -/
fol_theorem diagonal_lemma (p : formula of 1) : PRA ⊢
    diagonal p ↔ p(${num (diagonal p)}) := by
  let e := diagonalStep.code p
  have h := eval_num_of_evaluates e e (diagonal p) (diagonalStep.trace p e)
    (diagonalStep.computedBy p e)
  prw [← h]
  pconstructor <;> passumption

theorem bound_num : ∀ n, Term.bound language (num n) = 0 := by
  intro n
  induction n with k ih
  · rw [num_zero]
    exact Term.bound_const language language.zero isConstant_zero
  · rw [num_succ, Term.bound_app_one language language.succ (num k) isFunction_succ succ_arity]
    exact ih

theorem bound_eval : ∀ e t,
    Term.bound language (Term.app language (language.eval e) t) = Term.bound language t :=
  fun e t => Term.bound_app_one language _ t (isFunction_eval e) (eval_arity e)

theorem diagonal_closed : ∀ p,
    Formula.bound language p ≤ 1 → Formula.Closed language (diagonal p) := by
  intro p hp
  let e := diagonalStep.code p
  let t := Term.app language (language.eval e) (num e)
  refine Formula.closed_subst (consSubst t (shiftSubst language 0)) language p 1 hp ?_
  intro i hi
  rw [le_zero i (and_left (lt_succ i 0) hi), consSubst_zero t (shiftSubst language 0),
    bound_eval, bound_num]

/-! ## First incompleteness -/

/-- Rosser's sentence for the theory with checker code `e` says that for every proof of the
sentence there is a proof of its negation with an equal or smaller code. -/
fol_def rosser over PRA (e : Nat) : formula :=
  diagonal (fun x => ∀ p, proofOf language e x p →
    ∃ q, (eval leb.code)(pair(q, p)) = 1 ∧ proofOf language e ((eval Formula.neg.code)(x)) q)

theorem rosser_iff (e : Nat) :
    (PRA ⊢ rosser e ↔ ∀ p, proofOf language e ${num (rosser e)} p →
      ∃ q, (eval leb.code)(pair(q, p)) = 1 ∧
        proofOf language e ${num (Formula.neg (rosser e))} q) := by
  let R := rosser e
  have neg := eval_num_of_evaluates Formula.neg.code R _ _ (Formula.neg.computedBy R)
  prw [← neg]
  pexact diagonal_lemma (fun x => ∀ p, proofOf language e x p →
    ∃ q, (eval leb.code)(pair(q, p)) = 1 ∧ proofOf language e ((eval Formula.neg.code)(x)) q)

theorem rosser_closed (e : Nat) : Formula.Closed language (rosser e) := by
  rw [rosser]
  apply diagonal_closed
  unfold proofOf
  rw [Formula.bound_all, Formula.bound_imp, Formula.bound_ex]
  repeat rw [Formula.bound_conj]
  repeat rw [Formula.bound_equal]
  repeat rw [bound_eval]
  rw [Term.bound_app_two language _ _ _ isFunction_pair pair_arity,
    Term.bound_app_one language _ _ isFunction_succ succ_arity,
    Term.bound_const language _ isConstant_zero, Term.bound_var, Term.bound_var, Term.bound_var]
  exact le_refl 1

theorem rosser_independent (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → Independent language T (rosser e) := by
  intro computes inclusion consistent
  let R := rosser e
  let N := Formula.neg R
  have incompatible := Consistent.not_both language T consistent R
  have checked := checkedProof_of_isProofOf T e tr computes
  have none := not_proofOf_of_unprovable T e tr computes
  constructor
  · rintro ⟨p, hp⟩
    have positive := proofOf_num e R p _ (checked R p hp)
    have absent := none N p (incompatible ⟨p, hp⟩)
    refine incompatible ⟨p, hp⟩ (inclusion N ?_)
    pintro h
    pcases and_left[rosser_iff e, h](${num p})[positive] with ⟨q, le, negative⟩
    pexact absent(q)[le, negative]
  · rintro ⟨q, hq⟩
    have negative := proofOf_num e N q _ (checked N q hq)
    have absent := none R q (fun h => incompatible h ⟨q, hq⟩)
    refine incompatible (inclusion R ?_) ⟨q, hq⟩
    papply and_right[rosser_iff e]
    pintro p hp
    pcases leb_total(${num q}, p) with le | le
    · pexact ⟨${num q}, le, negative⟩
    · pexact false_elim[absent(p)[le, hp]]

/-- **First incompleteness by Rosser's argument.** Every consistent extension of the first-order
theory of PRA in `language` with a primitive recursive axiom checker has a closed independent
formula. -/
theorem incomplete_of_subtheory (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → Incomplete language T := by
  intro computes inclusion consistent
  exact ⟨rosser e, rosser_closed e,
    rosser_independent T e tr computes inclusion consistent⟩

/-- **Gödel's first incompleteness theorem for PRA.** If the first-order theory of PRA is
consistent, it has a closed independent formula. -/
theorem incomplete : Consistent language isAxiomOf → Incomplete language isAxiomOf :=
  incomplete_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace
    isAxiomOf.computedBy (Subtheory.refl language isAxiomOf)

/-! ## Second incompleteness

PRA proves that the Gödel sentence for `T` is equivalent to the consistency of `T`.
The implication from consistency uses `pr_pr_num_of_subtheory` with `T` as both the inner and the
outer theory.
-/

/-- Gödel's sentence for a theory with axiom-checker code `e`, asserting its own unprovability. -/
fol_def goedel over PRA (e : Nat) : formula :=
  diagonal (fun x => ¬ (pr language e x))

theorem goedel_iff (e : Nat) :
    PRA ⊢ goedel e ↔ ¬ pr language e ${num (goedel e)} := by
  pexact diagonal_lemma (fun x => ¬ (pr language e x))

theorem goedel_imp (e : Nat) :
    PRA ⊢ goedel e → ¬ pr language e ${num (goedel e)} := by
  pexact and_left[goedel_iff e]

theorem goedel_unprovable (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → ¬ Provable language T (goedel e) := by
  intro computes inclusion consistent h
  have provability := pr_of_provable language T e tr computes (goedel e) h
  have negative := Provable.mp language T _ _ (inclusion _ (goedel_imp e)) h
  exact Consistent.not_both language T consistent _ (inclusion _ provability) negative

/-- If `T` extends PRA in `language` and `e` computes its axiom checker, PRA proves that
`goedel e` is equivalent to `con language e`. -/
theorem goedel_iff_con (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    (PRA ⊢ goedel e ↔ con language e) := by
  intro computes inclusion
  let G := goedel e
  let P := pr language e (num G)
  have necessitate := pr_of_provable language T e tr computes
  have explosion := necessitate _ (Provable.falsum_imp language T G)
  have negative := necessitate _ (inclusion _ (goedel_imp e))
  have twice := pr_pr_num_of_subtheory T e tr language e G computes inclusion
  pconstructor
  · pintro g h
    pexact (goedel_imp e)[g, (pr_mp_num language e Formula.falsum G)[explosion, h]]
  · pintro h
    papply and_right[goedel_iff e]
    pintro p
    papply h
    pexact (pr_mp_num language e P Formula.falsum)[
      (pr_mp_num language e G (Formula.neg P))[negative, p], twice[p]]

/-- **Gödel's second incompleteness theorem.** If `T` extends the first-order theory of PRA in
`language`, `e` computes its axiom checker, and `T` is consistent, then `T` does not prove
`con language e`. -/
theorem con_unprovable_of_subtheory (T : Nat → Nat → Nat) (e : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ T e tr → Subtheory language isAxiomOf T →
    Consistent language T → ¬ Provable language T (con language e) := by
  intro computes inclusion consistent h
  apply goedel_unprovable T e tr computes inclusion consistent
  refine Provable.mp language T (con language e) (goedel e) (inclusion _ ?_) h
  pexact and_right[goedel_iff_con T e tr computes inclusion]

/-- **Gödel's second incompleteness theorem for PRA.** If the first-order theory of PRA is
consistent, it does not prove `con language isAxiomOf.code`. -/
theorem con_unprovable : Consistent language isAxiomOf → ¬ (PRA ⊢ con language isAxiomOf.code) :=
  con_unprovable_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace
    isAxiomOf.computedBy (Subtheory.refl language isAxiomOf)

end FOL.PRA

end
