module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Axioms
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Reflection

/-!
# Uniform proof builder for relativized Replacement in L

This module transforms any uniform ZF proof builder for `L`-relativized Separation into a
uniform ZF proof builder for `L`-relativized Replacement. Given a Replacement predicate `P`,
it applies Separation in `L` to the range predicate bounded by a covering constructible level
obtained via Collection in `L`.

- `FOL.SetTheory.rangePredicate` and `relativize_rangeSeparation` encode the range subset of a
  Replacement relation and compute its syntactic `L`-relativization.
- `FOL.ZF.replacement.proofOfSeparation` and `proofOfSeparation_correct` convert a numerical
  proof builder for guarded Separation instances into a verified proof builder for guarded
  Replacement instances with arbitrary free parameters.
-/

pra

namespace FOL.SetTheory

open Formula ZF.separation

def rangeSubstAt (d : Nat) : Nat → Nat :=
  consSubst (Term.var language 1) (consSubst (Term.var language 0)
    (consSubst (Term.var language d) (shiftSubst language (S d))))

def rangeSubst : Nat → Nat := rangeSubstAt 3

def rangePredicate (P : Nat) : Nat :=
  ex (conj (member 0 3) (subst rangeSubst language P))

def rangeOutputSubst : Nat → Nat := rangeSubstAt 4

theorem rangeSubstAt_zero : ∀ d, rangeSubstAt d 0 = Term.var language 1 := fun d =>
  consSubst_zero (Term.var language 1) (consSubst (Term.var language 0)
    (consSubst (Term.var language d) (shiftSubst language (S d))))

theorem rangeSubstAt_one : ∀ d, rangeSubstAt d 1 = Term.var language 0 := by
  intro d
  let f := consSubst (Term.var language d) (shiftSubst language (S d))
  let g := consSubst (Term.var language 0) f
  exact eq_trans (consSubst_succ (Term.var language 1) g 0) (consSubst_zero (Term.var language 0) f)

theorem rangeSubstAt_succ_succ : ∀ d i,
    rangeSubstAt d (S (S i)) = consSubst (Term.var language d) (shiftSubst language (S d)) i := by
  intro d i
  let f := consSubst (Term.var language d) (shiftSubst language (S d))
  let g := consSubst (Term.var language 0) f
  exact eq_trans (consSubst_succ (Term.var language 1) g (S i))
    (consSubst_succ (Term.var language 0) f i)

theorem rangeSubstAt_two : ∀ d, rangeSubstAt d 2 = Term.var language d := fun d =>
  eq_trans (rangeSubstAt_succ_succ d 0)
    (consSubst_zero (Term.var language d) (shiftSubst language (S d)))

theorem rangeSubstAt_succ_succ_succ : ∀ d i,
    rangeSubstAt d (S (S (S i))) = Term.var language (i + S d) := fun d i =>
  eq_trans (rangeSubstAt_succ_succ d (S i))
    (consSubst_succ (Term.var language d) (shiftSubst language (S d)) i)

theorem subst_liftOutputSubst_rangeSubst : ∀ i,
    Term.subst (liftSubst outputSubst language 1) language (rangeSubst i) =
      rangeOutputSubst i := by
  let f := liftSubst outputSubst language 1
  let E := fun i => Term.subst f language (rangeSubst i) = rangeOutputSubst i
  apply nat_cases E
  · change Term.subst f language (rangeSubstAt 3 0) = rangeSubstAt 4 0
    rw [rangeSubstAt_zero 3, rangeSubstAt_zero 4, Term.subst_var f]
    exact eq_trans (liftSubst_add outputSubst language 1 0) (Term.shift_var language 1 0)
  · apply nat_cases (fun i => E (S i))
    · change Term.subst f language (rangeSubstAt 3 1) = rangeSubstAt 4 1
      rw [rangeSubstAt_one 3, rangeSubstAt_one 4, Term.subst_var f]
      exact liftSubst_of_lt outputSubst language 1 0 (lt_succ_self 0)
    · apply nat_cases (fun i => E (S (S i)))
      · change Term.subst f language (rangeSubstAt 3 2) = rangeSubstAt 4 2
        rw [rangeSubstAt_two 3, rangeSubstAt_two 4, Term.subst_var f]
        exact eq_trans (liftSubst_add outputSubst language 1 2) (Term.shift_var language 1 3)
      · intro i
        change Term.subst f language (rangeSubstAt 3 (S (S (S i)))) =
          rangeSubstAt 4 (S (S (S i)))
        rw [rangeSubstAt_succ_succ_succ 3 i, rangeSubstAt_succ_succ_succ 4 i, Term.subst_var f]
        exact eq_trans (liftSubst_add outputSubst language 1 (i + 3))
          (Term.shift_var language 1 (i + 4))

theorem subst_member (f : Nat → Nat) : ∀ i j,
    subst f language (member i j) = rel language language.mem (pair (f i) (f j)) := by
  intro i j
  change substWithDepth (liftSubst f language) language
    (rel language language.mem (pair (Term.var language i) (Term.var language j))) 0 = _
  rw [substWithDepth_rel (liftSubst f language) language language.mem _ 0 isRelation_mem, mem_arity,
    Tuple.map_two (Term.subst (liftSubst f language 0) language),
    Term.subst_var (liftSubst f language 0), Term.subst_var (liftSubst f language 0),
    liftSubst_zero f language i, liftSubst_zero f language j]

theorem subst_outputSubst_rangePredicate : ∀ P,
    subst outputSubst language (rangePredicate P) =
      ex (conj (member 0 4) (subst rangeOutputSubst language P)) := by
  intro P
  let f := liftSubst outputSubst language 1
  let B := subst rangeSubst language P
  let M := member 0 3
  change subst outputSubst language (imp (all (imp (imp (imp M (imp B falsum)) falsum)
    falsum)) falsum) = _
  rw [subst_imp outputSubst, subst_all outputSubst, subst_falsum outputSubst]
  change imp (all (subst f language (imp (imp (imp M (imp B falsum)) falsum) falsum)))
    falsum = _
  rw [subst_imp f, subst_imp f, subst_imp f, subst_imp f, subst_falsum f]
  have atoms : subst f language M = member 0 4 := by
    rw [subst_member f 0 3]
    have first : f 0 = Term.var language 0 :=
      liftSubst_of_lt outputSubst language 1 0 (lt_succ_self 0)
    have second : f 3 = Term.var language 4 := by
      change liftSubst outputSubst language 1 (2 + 1) = _
      rw [liftSubst_add outputSubst language 1 2]
      change Term.shift language 1 (Term.var language 3) = _
      rw [Term.shift_var]
      rfl
    rw [first, second]
    rfl
  have composed : subst f language B = subst rangeOutputSubst language P :=
    eq_trans (subst_comp f rangeSubst language P)
      (subst_congr _ rangeOutputSubst language subst_liftOutputSubst_rangeSubst P)
  rw [atoms, composed]
  rfl

theorem relativize_rangePredicate : ∀ C, bound language C ≤ 1 → ∀ P,
    relativize C (rangePredicate P) =
      existsInClass C (conj (member 0 3) (subst rangeSubst language (relativize C P))) := by
  intro C hC P
  change relativize C (ex (conj (member 0 3) (subst rangeSubst language P))) = _
  rw [relativize_ex C, relativize_conj C, relativize_member C 0 3,
    relativize_subst_of_bound_le_one rangeSubst C hC P]

theorem relativize_subst_outputSubst_rangePredicate : ∀ C, bound language C ≤ 1 → ∀ P,
    relativize C (subst outputSubst language (rangePredicate P)) =
      existsInClass C (conj (member 0 4) (subst rangeOutputSubst language (relativize C P))) := by
  intro C hC P
  rw [subst_outputSubst_rangePredicate P, relativize_ex C, relativize_conj C,
    relativize_member C 0 4, relativize_subst_of_bound_le_one rangeOutputSubst C hC P]

theorem relativize_rangeSeparation : ∀ P,
    relativize (L (Term.var language 0)) (all (ZF.separation.formula (rangePredicate P))) =
      rangeSeparationInL (relativize (L (Term.var language 0)) P) := by
  intro P
  let C := L (Term.var language 0)
  rw [relativize_all C, ZF.separation.relativize_formula C bound_L]
  change all (imp C (all (imp C (imp (all (imp C
    (imp (relativize C (rangePredicate P)) (member 0 1))))
    (existsInClass C (all (imp C (iffCode (member 0 1)
      (subst outputSubst language (relativize C (rangePredicate P))))))))))) = _
  rw [← relativize_subst_of_bound_le_one outputSubst C bound_L (rangePredicate P),
    relativize_rangePredicate C bound_L P,
    relativize_subst_outputSubst_rangePredicate C bound_L P]
  rfl

end FOL.SetTheory

namespace FOL.ZF.replacement

open SetTheory Formula SetTheory.Separation ZF.separation

/-- Instantiating the three displayed arguments of a schema in their original slots. -/
def identitySubst : Nat → Nat :=
  consSubst (Term.var language 0)
    (consSubst (Term.var language 1)
      (consSubst (Term.var language 2) (shiftSubst language 3)))

theorem subst_identitySubst : ∀ q, subst identitySubst language q = q := by
  intro q
  have pointwise : ∀ i, identitySubst i = Term.var language i := by
    apply nat_cases (fun i => identitySubst i = Term.var language i)
    · rfl
    · apply nat_cases (fun i => identitySubst (S i) = Term.var language (S i))
      · rfl
      · intro i
        change consSubst (Term.var language 2) (shiftSubst language 3) i =
          Term.var language (S (S i))
        rw [consSubst_shiftSubst language 2 i]
        change Term.var language (i + 2) = Term.var language (S (S i))
        rw [add_succ i 1, add_succ i 0, add_zero i]
  exact eq_trans (subst_congr identitySubst (Term.var language) language pointwise q)
    (subst_id language q)

/-- Relativizing the axiom guards its quantifiers and interprets its relation inside L. -/
theorem relativize_formula_inL : ∀ p,
    relativize (L (Term.var language 0)) (replacement.formula p) =
      replacementInL (relativize (L (Term.var language 0)) p) := by
  intro p
  let C := L (Term.var language 0)
  let uniquenessSubst := consSubst (Term.var language 0)
    (consSubst (Term.var language 2) (consSubst (Term.var language 3) (shiftSubst language 4)))
  let rangeSubst := consSubst (Term.var language 1)
    (consSubst (Term.var language 0) (consSubst (Term.var language 3) (shiftSubst language 4)))
  let unique := fun q => imp (subst uniquenessSubst language q)
    (equal language (Term.var language 0) (Term.var language 1))
  let relates := fun q => conj q (all (unique q))
  let total := fun q => imp (member 0 1) (ex (relates q))
  let image := fun q => conj (member 0 3) (subst rangeSubst language q)
  let range := fun q => iffCode (member 0 1) (ex (image q))
  let q := relativize C p
  have uniqueInL : relativize C (unique p) = unique q := by
    change relativize C (imp (subst uniquenessSubst language p)
      (equal language (Term.var language 0) (Term.var language 1))) = _
    rw [relativize_imp C (subst uniquenessSubst language p)
        (equal language (Term.var language 0) (Term.var language 1)),
      relativize_equal C (Term.var language 0) (Term.var language 1),
      relativize_subst_of_bound_le_one uniquenessSubst C bound_L p]
  have relatesInL : relativize C (relates p) = conj q (all (imp C (unique q))) := by
    change relativize C (conj p (all (unique p))) = _
    rw [relativize_conj C p (all (unique p)), relativize_all C (unique p), uniqueInL]
  have totalInL : relativize C (total p) =
      imp (member 0 1) (existsInClass C (conj q (all (imp C (unique q))))) := by
    change relativize C (imp (member 0 1) (ex (relates p))) = _
    rw [relativize_imp C (member 0 1) (ex (relates p)), relativize_member C 0 1,
      relativize_ex C (relates p), relatesInL]
  have imageInL : relativize C (image p) = image q := by
    change relativize C (conj (member 0 3) (subst rangeSubst language p)) = _
    rw [relativize_conj C (member 0 3) (subst rangeSubst language p),
      relativize_member C 0 3,
      relativize_subst_of_bound_le_one rangeSubst C bound_L p]
  have rangeInL : relativize C (range p) =
      iffCode (member 0 1) (existsInClass C (image q)) := by
    change relativize C (iffCode (member 0 1) (ex (image p))) = _
    rw [relativize_iffCode C (member 0 1) (ex (image p)), relativize_member C 0 1,
      relativize_ex C (image p), imageInL]
  change relativize C (all (imp (all (total p)) (ex (all (range p))))) = replacementInL q
  rw [relativize_all C (imp (all (total p)) (ex (all (range p)))),
    relativize_imp C (all (total p)) (ex (all (range p))),
    relativize_all C (total p), totalInL, relativize_ex C (all (range p)),
    relativize_all C (range p), rangeInL]
  change all (imp C (imp
    (all (imp C (imp (member 0 1) (existsInClass C (conj q (all (imp C (unique q))))))))
    (existsInClass C (all (imp C (iffCode (member 0 1) (existsInClass C (image q)))))))) =
    all (imp C (imp
      (all (imp C (imp (member 0 1) (existsInClass C
        (conj (subst identitySubst language q) (all (imp C (unique q))))))))
      (existsInClass C (all (imp C (iffCode (member 0 1) (existsInClass C (image q))))))))
  rw [subst_identitySubst q]

/-- Apply the fixed ZF proof of transitivity and stage bounds to the range argument for p. -/
def rangeImplication (bounds p : Nat) : Nat :=
  let q := relativize (L (Term.var language 0)) p;
  Proof.mp (imp (rangeSeparationInL q) (replacementInL q))
    (ZF.replacement_in_L_of_range_bound_and_separation.witness q) bounds

theorem rangeImplication_correct : ∀ bounds p,
    IsProofOf language ZF.isAxiom ZF.constructibleRangeBounds bounds →
    IsProofOf language ZF.isAxiom
      (imp (relativize (L (Term.var language 0)) (all (ZF.separation.formula (rangePredicate p))))
        (relativize (L (Term.var language 0)) (replacement.formula p)))
      (rangeImplication bounds p) := by
  intro bounds p hb
  let q := relativize (L (Term.var language 0)) p
  rw [relativize_rangeSeparation p, relativize_formula_inL p]
  let w := ZF.replacement_in_L_of_range_bound_and_separation.witness q
  let result := fun r => imp ZF.constructibleRangeBounds
    (imp (rangeSeparationInL r) (replacementInL r))
  have checked : IsProofOf language ZF.isAxiom (result q) w :=
    eq_subst (fun r => IsProofOf language ZF.isAxiom (result r) w) (subst_identitySubst q)
      (ZF.replacement_in_L_of_range_bound_and_separation.witness_correct q)
  exact IsProofOf.mp language ZF.isAxiom ZF.constructibleRangeBounds
    (imp (rangeSeparationInL q) (replacementInL q))
    w bounds checked hb

/-- A proof of bounded Separation for the range predicate gives the Replacement instance
for p. Generalization binds the extra parameter naming the domain before the two proofs combine. -/
def proofOfSeparation (sep : Nat → Nat) : Nat → Nat → Nat → Nat := fun inhabited bounds p =>
  let C := L (Term.var language 0);
  let q := rangePredicate p;
  let A := ZF.separation.formula q;
  let B := ZF.replacement.formula p;
  guardedConsequence ZF.isAxiom C inhabited (all A) B
    (rangeImplication bounds p)
    (guardedGen ZF.isAxiom C A (sep q))

theorem proofOfSeparation_correct (sep : Nat → Nat) : ∀ inhabited bounds,
    IsProofOf language ZF.isAxiom (ex (L (Term.var language 0))) inhabited →
    IsProofOf language ZF.isAxiom ZF.constructibleRangeBounds bounds →
    (∀ q, IsProofOf language ZF.isAxiom
      (guardedFormula (L (Term.var language 0)) (ZF.separation.formula q)) (sep q)) →
    ∀ p, IsProofOf language ZF.isAxiom
      (guardedFormula (L (Term.var language 0)) (ZF.replacement.formula p))
      (proofOfSeparation sep inhabited bounds p) := by
  intro inhabited bounds hi hb separation p
  let C := L (Term.var language 0)
  let q := rangePredicate p
  let A := ZF.separation.formula q
  let B := ZF.replacement.formula p
  let implication := rangeImplication bounds p
  let premise := guardedGen ZF.isAxiom C A (sep q)
  have bridge : IsProofOf language ZF.isAxiom
      (imp (relativize C (all A)) (relativize C B)) implication :=
    rangeImplication_correct bounds p hb
  have generalized : IsProofOf language ZF.isAxiom (guardedFormula C (all A)) premise :=
    guardedGen_correct ZF.isAxiom C (classAt_zero C bound_L)
      (fun i => eq_symm (shift_classAt C i bound_L)) A (sep q) (separation q)
  exact guardedConsequence_correct ZF.isAxiom C inhabited (all A) B implication premise
    bound_L hi bridge generalized

end FOL.ZF.replacement

end
