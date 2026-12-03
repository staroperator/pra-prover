module

public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Constructible.ClassAdequacy
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Uniform proof builder for relativized Separation in L

This module combines Levy reflection, row-truth compilation, class adequacy, and parameter
packing into a single primitive recursive function that maps any Separation predicate `p` to a
ZF proof of its `L`-relativized Separation instance, allowing arbitrarily many free
parameters.

- `ZF.separation.proofOfSection` reduces the guarded `L`-relativization of Separation for `p`
  to proving `guardedSection p`.
- `rowSection_provable` and `sectionTestProof_provable` supply the ZF proofs for coded row
  sections over a reflecting level and equivalence between the reflected test and `p^L`.
- `sectionPacking_provable` constructs the ZF proof packing `p`'s free parameters into a
  constructible tuple.
- `ZF.separation.guardedSectionProof_correct` assembles these uniform proof builders to prove
  every relativized Separation instance in ZF.
-/

pra

/-! ## Reducing relativized Separation to coded sections -/

namespace FOL.ZF.separation

open SetTheory Formula

/-- The guarded schema in L agrees with the conclusion of the coded-section theorem. -/
theorem formulaInClass_eq_separationInL : ∀ q,
    formulaInClass (L (Term.var language 0)) q = separationInL q := by
  intro q
  let C := L (Term.var language 0)
  let result := fun p => all (imp C (imp (all (imp C (imp p (member 0 1))))
    (existsInClass C (all (imp C (iffCode (member 0 1) (subst outputSubst language q)))))))
  change result q = result (subst identitySubst language q)
  exact eq_symm (eq_congr result (subst_identitySubst q))

/-- A ZF derivation of the coded-section implication, with the predicate in its original slots. -/
theorem sectionImplication_provable : ∀ q, Provable language ZF.isAxiom
    (imp (separationSection q) (separationInL q)) := by
  intro q
  let result := fun p => imp (separationSection p) (separationInL p)
  have proof : Provable language ZF.isAxiom (result (subst identitySubst language q)) :=
    ZF.separation_in_L_of_section q
  exact eq_subst (fun p => Provable language ZF.isAxiom (result p)) (subst_identitySubst q) proof

extract_scoped_witness sectionImplication_provable

/-- The finite-section assertion for a predicate with the same free-variable guards
as its Separation instance. The predicate's quantifiers range over L. -/
def guardedSection (p : Nat) : Nat :=
  let C := L (Term.var language 0);
  guardOpen C (bound language (ZF.separation.formula p)) (separationSection (relativize C p))

/-- Turn a checked section assertion into the actual instance expected by the translator. -/
def proofOfSection (rule sectionProof : Nat → Nat) : Nat → Nat := fun p =>
  let C := L (Term.var language 0);
  let q := relativize C p;
  guardOpenConsequence ZF.isAxiom C (bound language (ZF.separation.formula p))
    (separationSection q) (separationInL q) (rule q) (sectionProof p)

theorem proofOfSection_correct (rule sectionProof : Nat → Nat) :
    (∀ q, IsProofOf language ZF.isAxiom (imp (separationSection q) (separationInL q)) (rule q)) →
    (∀ p, IsProofOf language ZF.isAxiom (guardedSection p) (sectionProof p)) →
    ∀ p, IsProofOf language ZF.isAxiom
      (guardedFormula (L (Term.var language 0)) (ZF.separation.formula p))
      (proofOfSection rule sectionProof p) := by
  intro rules sections p
  let C := L (Term.var language 0)
  let q := relativize C p
  let n := bound language (ZF.separation.formula p)
  have same := eq_trans (relativize_formula C bound_L p) (formulaInClass_eq_separationInL q)
  have checked := guardOpenConsequence_correct ZF.isAxiom C n (separationSection q)
    (separationInL q) (rule q) (sectionProof p) (rules q) (sections p)
  exact eq_subst (fun B => IsProofOf language ZF.isAxiom (guardOpen C n B)
    (proofOfSection rule sectionProof p)) (eq_symm same) checked

end FOL.ZF.separation

/-! ## Free-variable bounds for Separation predicates -/

namespace FOL.ZF.separation

open SetTheory Formula

theorem le_succ_pred : ∀ n, n ≤ S (pred n) := by
  intro n
  rcases zero_or_succ_pred n with zero | positive
  · exact eq_subst (fun k => k ≤ S (pred n)) (eq_symm zero) (zero_le (S (pred n)))
  · exact eq_subst (fun k => k ≤ S (pred n)) (eq_symm positive) (le_refl (S (pred n)))

theorem bound_neg : ∀ p, bound language (neg p) = bound language p := by
  intro p
  rw [neg, bound_imp language, bound_falsum language, max_of_ge _ _ (zero_le _)]

/-- The domain guard and predicate use at most the free positions of the Separation instance
together with its two bound premise positions. -/
theorem bound_conj_member_le : ∀ p, bound language (conj (member 0 1) p) ≤
    S (S (bound language (separation.formula p))) := by
  intro p
  let M := member 0 1
  let B := bound language (ex (all (iffCode M (subst outputSubst language p))))
  let m := bound language M
  let n := bound language p
  have premise : bound language (all (imp p M)) = pred (max n m) := by
    rw [bound_all language, bound_imp language]
  have schema : bound language (separation.formula p) = pred (max (pred (max n m)) B) := by
    rw [formula_eq p]
    change bound language (all (imp (all (imp p M))
      (ex (all (iffCode M (subst outputSubst language p)))))) = _
    rw [bound_all language, bound_imp language, premise]
  have conjunction : bound language (conj M p) ≤ max n m := by
    rw [conj, bound_neg, bound_imp language, bound_neg]
    exact max_le m n (max n m) (le_max_right n m) (le_max_left n m)
  let k := max n m
  let b := max (pred k) B
  have before : k ≤ S b :=
    le_trans k (S (pred k)) (S b) (le_succ_pred k)
      (and_right (succ_le_succ (pred k) b) (le_max_left (pred k) B))
  have after : S b ≤ S (S (pred b)) :=
    and_right (succ_le_succ b (S (pred b))) (le_succ_pred b)
  rw [schema]
  exact le_trans _ k _ conjunction (le_trans k (S b) _ before after)

end FOL.ZF.separation

/-! ## Row-section proofs over a reflecting level -/

namespace FOL.ZF.separation

open SetTheory Formula SetTheory.Reflection

/-- The inner section assertion for the reflection of a Separation predicate. -/
def rowSectionFormula (p : Nat) : Nat :=
  let a := conj (member 0 1) p;
  let n := bound language (ZF.separation.formula p);
  let c := L (Term.var language 0);
  sectionRowsTarget (atLevel (formulaDescription a)) (relativize c p) (ex (packedCoordinate n))

/-- The formula has a ZF derivation at the enlarged row length for each predicate code. -/
theorem rowSection_provable : ∀ p, Provable language ZF.isAxiom (rowSectionFormula p) := by
  intro p
  let a := conj (member 0 1) p
  let n := bound language (ZF.separation.formula p)
  let c := L (Term.var language 0)
  exact ZF.sectionRows_of_reflection_succ a n (relativize c p) (bound_conj_member_le p)

extract_scoped_witness rowSection_provable

end FOL.ZF.separation

/-! ## Evaluating the reflected Separation test on a packed tuple -/

namespace FOL.ZF

open SetTheory

fol_theorem coordinateExists_rule (P : formula of 2) : ZF ⊢ free t x |
    (∀ y, P(t, y) ↔ y = x) → ∃ y, P(t, y) := by
  pintro lookup
  pexists x
  papply lookup[x]
  prefl

end FOL.ZF

namespace FOL.SetTheory.Reflection

open Formula

namespace SectionTest

def testSubst : Nat → Nat :=
  consSubst (Term.var language 1) (consSubst (Term.var language 3) (shiftSubst language 4))

theorem subst_insert_shift : ∀ A, subst insertAtTwo language (shift language A) =
    subst testSubst language A := by
  intro A
  let v := Term.var language
  let f := insertAtTwo
  let g := shiftSubst language 1
  have same : ∀ i, Term.subst f language (g i) = testSubst i := by
    apply nat_cases (fun i => Term.subst f language (g i) = testSubst i)
    · have h : g 0 = v 1 := rfl
      rw [h, Term.subst_var f language 1]
      rfl
    · intro i
      apply nat_cases (fun i => Term.subst f language (g (S i)) = testSubst (S i))
      · have h : g 1 = v 2 := rfl
        rw [h, Term.subst_var f language 2]
        rfl
      · intro j
        have h : g (S (S j)) = v (S (S (S j))) := by
          rw [shiftSubst, add_succ (S (S j)) 0, add_zero]
        rw [h, Term.subst_var f language (S (S (S j)))]
        change shiftSubst language 3 (S j) = shiftSubst language 4 j
        rw [shiftSubst, shiftSubst, succ_add j 3, add_succ j 3]
  rw [shift_eq_subst language A, subst_comp f g language A]
  exact subst_congr (fun i => Term.subst f language (g i)) testSubst language same A

theorem subst_member (f : Nat → Nat) : ∀ i j,
    subst f language (ZF.separation.member i j) =
      rel language language.mem (pair (f i) (f j)) := by
  intro i j
  change substWithDepth (liftSubst f language) language
    (rel language language.mem (pair (Term.var language i) (Term.var language j))) 0 = _
  rw [substWithDepth_rel (liftSubst f language) language language.mem _ 0 isRelation_mem, mem_arity,
    Tuple.map_two (Term.subst (liftSubst f language 0) language),
    Term.subst_var (liftSubst f language 0), Term.subst_var (liftSubst f language 0),
    liftSubst_zero f language i, liftSubst_zero f language j]

theorem subst_reflected_member_conj : ∀ p,
    subst insertAtTwo language (shift language (relativize (L (Term.var language 0))
      (conj (ZF.separation.member 0 1) p))) =
        conj (ZF.separation.member 1 3)
          (subst testSubst language (relativize (L (Term.var language 0)) p)) := by
  intro p
  let C := L (Term.var language 0)
  rw [subst_insert_shift, relativize_conj C, ZF.separation.relativize_member C 0 1,
    PackedCoordinates.subst_conj testSubst, subst_member testSubst 0 1]
  rfl

theorem coordinateExists_one : ∀ i, Provable language ZF.isAxiom
    (imp (coordinateValue i (Term.var language 0) (Term.var language 1))
      (ex (packedCoordinate i))) := by
  intro i
  let v := Term.var language
  let P := packedCoordinate i
  let f := consSubst (v 0) (consSubst (Term.shift language 1 (v 0)) (shiftSubst language 1))
  let A := subst f language P
  let B := equal language (v 0) (Term.shift language 1 (v 1))
  let E := equal language (v 0) (v 2)
  have proof : Provable language ZF.isAxiom
      (imp (all (ZF.separation.iffCode A B)) (ex A)) := ZF.coordinateExists_rule P
  have hp := bound_packedCoordinate i
  have first : 0 + 1 = 1 := rfl
  have second : 1 + 1 = 2 := rfl
  have same : coordinateValue i (v 0) (v 1) = all (ZF.separation.iffCode P E) := by
    rw [coordinateValue, Term.shift_var language 1 0, Term.shift_var language 1 1,
      first, second, subst_consSubst_var_zero_one (shiftSubst language 0) P hp]
    rfl
  rw [Term.shift_var language 1 0, Term.shift_var language 1 1, first, second,
    subst_consSubst_var_zero_one (shiftSubst language 1) P hp] at proof
  rw [same]
  exact proof

theorem coordinateExists : ∀ i,
    Provable language ZF.isAxiom (imp (coordinateAt 0 i) (ex (packedCoordinate i))) := by
  intro i
  let v := Term.var language
  let P := packedCoordinate i
  let D := ex P
  let g := consSubst (v (S i)) (shiftSubst language 2)
  let f := consSubst (v 0) g
  have tuple : f 0 = v 0 := consSubst_zero (v 0) g
  have entry : f 1 = v (S i) := eq_trans (consSubst_succ (v 0) g 0)
    (consSubst_zero (v (S i)) (shiftSubst language 2))
  have hD : bound language D ≤ 1 := PackedCoordinates.bound_ex_le P 1 (bound_packedCoordinate i)
  have fixed : subst f language D = D :=
    OrdinalNumerals.subst_consSubst_var_zero (consSubst (v (S i)) (shiftSubst language 2)) D hD
  have proof := provable_subst ZF.isAxiom f _ (coordinateExists_one i)
  rw [subst_imp f, subst_coordinateValue_var f i 0 1, tuple, entry, fixed] at proof
  exact proof

theorem sectionTest_eq : ∀ n A P,
    sectionTest (coordinateGuard 0 (S n)) (inL (formulaDescription A))
      (ex (packedCoordinate n)) P =
        all (all (imp (coordinateGuard 0 (S n))
          (conj (ex (packedCoordinate n))
            (all (all (imp prependPair (ZF.separation.iffCode (inL (formulaDescription A))
              (conj (ZF.separation.member 1 3) (subst testSubst language P))))))))) := by
  intro n A P
  let G := coordinateGuard 0 (S n)
  let D := ex (packedCoordinate n)
  let H := inL (formulaDescription A)
  have hD : bound language D ≤ 1 :=
    PackedCoordinates.bound_ex_le (packedCoordinate n) 1 (bound_packedCoordinate n)
  have hH := bound_inL_formulaDescription A
  let v := Term.var language
  have sameG : subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 2))) language G = G :=
    ZF.separation.subst_identitySubst G
  rw [sectionTest, sameG,
    OrdinalNumerals.subst_consSubst_var_zero (shiftSubst language 2) D hD,
    OrdinalNumerals.subst_consSubst_var_zero (shiftSubst language 4) H hH]
  rfl

end SectionTest

open SectionTest

/-- The class test for a Separation predicate on the tail of a packed tuple. -/
def sectionTestFormula (p : Nat) : Nat :=
  let a := conj (ZF.separation.member 0 1) p;
  let n := bound language (ZF.separation.formula p);
  let c := L (Term.var language 0);
  sectionTest (coordinateGuard 0 (S n)) (inL (formulaDescription a)) (ex (packedCoordinate n))
    (relativize c p)

/-- Prepend agreement at the needed length and class adequacy give the packed test. -/
theorem sectionTest_of_prepend_at : ∀ p,
    Provable language ZF.isAxiom
      (imp (prependGuard (S (bound language (ZF.separation.formula p))))
        (prependConclusion (S (bound language (ZF.separation.formula p))))) →
    Provable language ZF.isAxiom (classAdequacy (conj (ZF.separation.member 0 1) p)) →
    Provable language ZF.isAxiom (sectionTestFormula p) := by
  intro p prepend adequate
  let v := Term.var language
  let T := ZF.isAxiom
  let C := L (v 0)
  let A := conj (ZF.separation.member 0 1) p
  let P := relativize C p
  let n := bound language (ZF.separation.formula p)
  let G := coordinateGuard 0 (S n)
  let D := ex (packedCoordinate n)
  let H := inL (formulaDescription A)
  let body := ZF.separation.iffCode H (conj (ZF.separation.member 1 3) (subst testSubst language P))
  let evaluation := imp prependPair body
  have deepest : Provable language T (imp G D) :=
    Provable.imp_trans_of_provable language T (coordinateAt_of_lt 0 n (S n) (lt_succ_self n))
      (coordinateExists n)
  have enough : Provable language T
      (imp (coordinateGuard 0 (S (S n)))
        (ZF.separation.iffCode H (shift language (relativize C A)))) :=
    Provable.imp_trans_of_provable language T
      (coordinateGuard_of_le 0 (bound language A) (S (S n))
        (ZF.separation.bound_conj_member_le p)) adequate
  have transported := provable_subst T insertAtTwo _ enough
  have fixed : subst insertAtTwo language H = H :=
    OrdinalNumerals.subst_consSubst_var_zero (consSubst (v 1) (shiftSubst language 3))
      H (bound_inL_formulaDescription A)
  rw [subst_imp insertAtTwo, subst_insertAtTwo_coordinateGuard (S n), subst_iffCode insertAtTwo H,
    fixed, subst_reflected_member_conj p] at transported
  have prepended : Provable language T (imp (prependGuard (S n)) body) :=
    Provable.imp_trans_of_provable language T prepend
      transported
  have both : Provable language T (imp (conj prependPair (shift language (shift language G))) body)
      := by
    rw [shift_twice_coordinateGuard (S n)]
    exact prepended
  have curried : Provable language T (imp prependPair (imp (shift language (shift language G))
      body)) :=
    Provable.mp language T _ _ (Provable.imp_curry language T prependPair
      (shift language (shift language G)) body) both
  have lifted : Provable language T (imp G (all (all evaluation))) :=
    provable_all_under G (all evaluation)
      (provable_all_under (shift language G) evaluation (Provable.imp_swap language T curried))
  have joined := Provable.conj_intro_under language T deepest lifted
  rw [sectionTestFormula, sectionTest_eq n A P]
  exact Provable.gen language T _ (Provable.gen language T _ joined)

/-- The prepend and class adequacy proof codes give a proof of the packed section test. -/
theorem sectionTestProof_provable : ∀ p prepend adequacy,
    IsProofOf language ZF.isAxiom
      (imp (prependGuard (S (bound language (ZF.separation.formula p))))
        (prependConclusion (S (bound language (ZF.separation.formula p))))) prepend →
    IsProofOf language ZF.isAxiom (classAdequacy (conj (ZF.separation.member 0 1) p)) adequacy →
    Provable language ZF.isAxiom (sectionTestFormula p) := by
  intro p prepend adequacy prepended checked
  exact sectionTest_of_prepend_at p ⟨prepend, prepended⟩ ⟨adequacy, checked⟩

extract_scoped_witness sectionTestProof_provable

end FOL.SetTheory.Reflection

/-! ## Proof codes for packing Separation parameters -/

namespace FOL.SetTheory.Reflection

open Formula

def swapPackingSlots : Nat → Nat :=
  let v := Term.var language;
  consSubst (v 0) (consSubst (v 2) (consSubst (v 1) (shiftSubst language 3)))

theorem swapPackingSlots_zero : swapPackingSlots 0 = Term.var language 0 := rfl

theorem swapPackingSlots_one : swapPackingSlots 1 = Term.var language 2 := rfl

theorem swapPackingSlots_two : swapPackingSlots 2 = Term.var language 1 := rfl

theorem swapPackingSlots_rest : ∀ i,
    swapPackingSlots (S (S (S i))) = Term.var language (S (S (S i))) := by
  intro i
  let v := Term.var language
  let f := consSubst (v 1) (shiftSubst language 3)
  let g := consSubst (v 2) f
  have first := consSubst_succ (v 0) g (S (S i))
  have second := consSubst_succ (v 2) f (S i)
  have third := consSubst_succ (v 1) (shiftSubst language 3) i
  have index : shiftSubst language 3 i = v (S (S (S i))) := by
    rw [shiftSubst, add_succ i 2, add_succ i 1, add_succ i 0, add_zero i]
  exact eq_trans first (eq_trans second (eq_trans third index))

theorem subst_swapPackingSlots_old : ∀ A,
    subst swapPackingSlots language (shift language (shift language A)) =
      subst (consSubst (Term.var language 1) (shiftSubst language 2)) language (underOne 1 A) := by
  intro A
  let v := Term.var language
  let f := swapPackingSlots
  let g := shiftSubst language 2
  let h := consSubst (v 1) g
  let k := consSubst (v 0) g
  have same : ∀ i, Term.subst f language (g i) = Term.subst h language (k i) := by
    apply nat_cases (fun i => Term.subst f language (g i) = Term.subst h language (k i))
    · exact eq_trans (Term.subst_var f language 2)
        (eq_trans swapPackingSlots_two
          (eq_symm (eq_trans (Term.subst_var h language 0) (consSubst_zero (v 1) g))))
    · intro i
      have first : Term.subst f language (g (S i)) = v (S (S (S i))) := by
        rw [Term.subst_shiftSubst f language 2 (S i), add_succ (S i) 1,
          add_succ (S i) 0, add_zero (S i), swapPackingSlots_rest i]
      have second : Term.subst h language (k (S i)) = v (S (S (S i))) := by
        rw [consSubst_succ (v 0) g i, Term.subst_shiftSubst h language 2 i,
          add_succ i 1, consSubst_succ (v 1) g, shiftSubst, add_succ (i + 1) 1,
          add_succ (i + 1) 0, add_zero (i + 1), add_succ i 0, add_zero i]
      exact eq_trans first (eq_symm second)
  rw [shift_twice A, underOne, subst_comp f g language A, subst_comp h k language A]
  exact subst_congr (fun i => Term.subst f language (g i))
    (fun i => Term.subst h language (k i)) language same A

theorem subst_swapPackingSlots_new : ∀ A,
    subst swapPackingSlots language (subst insertAtTwo language A) = underOne 1 A := by
  intro A
  let v := Term.var language
  let f := swapPackingSlots
  let g := insertAtTwo
  let h := consSubst (v 0) (shiftSubst language 2)
  have same : ∀ i, Term.subst f language (g i) = h i := by
    apply nat_cases (fun i => Term.subst f language (g i) = h i)
    · exact eq_trans (Term.subst_var f language 0) swapPackingSlots_zero
    · apply nat_cases (fun i => Term.subst f language (g (S i)) = h (S i))
      · exact eq_trans (Term.subst_var f language 1) swapPackingSlots_one
      · intro i
        change Term.subst f language (shiftSubst language 3 i) = shiftSubst language 2 (S i)
        rw [Term.subst_shiftSubst f language 3 i, add_succ i 2, add_succ i 1,
          add_succ i 0, add_zero i, swapPackingSlots_rest i, shiftSubst,
          add_succ (S i) 1, add_succ (S i) 0, add_zero (S i)]
  exact eq_trans (subst_comp f g language A)
    (subst_congr (fun i => Term.subst f language (g i)) h language same A)

def packTupleRule (P Q : Nat) : Nat :=
  let v := Term.var language;
  let C := L (v 0);
  let pair := orderedPair (Term.shift language 2 (v 0)) (v 1) (v 0);
  let left := subst (consSubst (v 1) (shiftSubst language 2)) language P;
  let right := underOne 1 Q;
  imp (all (all (imp pair (imp left right))))
    (imp (ex (conj C (underOne 0 P))) (imp C (ex (conj C (underOne 0 Q)))))

theorem packTupleRule_provable : ∀ P Q, Provable language ZF.isAxiom (packTupleRule P Q) :=
  fun P Q => ZF.packTuple_of_prepend P Q

extract_scoped_witness packTupleRule_provable ZF.packTuple_empty ZF.coordinateValue_zero_under_pair

def tuplePackingStepProof (tailProof : Nat → Nat) (ruleProof : Nat → Nat → Nat)
    (headProof k : Nat) : Nat :=
  let v := Term.var language;
  let C := L (v 0);
  let P := underOne 1 (coordinateGuard 0 k);
  let Q := coordinateGuard 0 (S k);
  let pair := orderedPair (v 2) (v 1) (v 0);
  let left := subst (consSubst (v 1) (shiftSubst language 2)) language P;
  let right := underOne 1 Q;
  let source := imp (prependGuard k) (prependConclusion k);
  let inner := substProof swapPackingSlots (bound language source) source
    (prependGuardProof tailProof headProof k);
  let curried := imp pair (imp left right);
  let curry := Provable.imp_curry.witness language ZF.isAxiom pair left right;
  let premise := Proof.gen (all curried) (Proof.gen curried (Proof.mp curried curry inner));
  let target := imp (ex (conj C P)) (imp C (tupleExists (S k)));
  Proof.mp target (ruleProof P Q) premise

theorem tuplePackingStepProof_correct (tailProof : Nat → Nat) (ruleProof : Nat → Nat → Nat)
    (headProof : Nat) :
    IsProofOf language ZF.isAxiom
      (imp prependPair (coordinateValue 0 (Term.var language 0) (Term.var language 1))) headProof →
    (∀ i, IsProofOf language ZF.isAxiom (prependCoordinateRule i) (tailProof i)) →
    (∀ P Q, IsProofOf language ZF.isAxiom (packTupleRule P Q) (ruleProof P Q)) →
    ∀ k, IsProofOf language ZF.isAxiom (tuplePackingStep k)
      (tuplePackingStepProof tailProof ruleProof headProof k) := by
  intro headCorrect tailCorrect ruleCorrect k
  let v := Term.var language
  let T := ZF.isAxiom
  let C := L (v 0)
  let A := coordinateGuard 0 k
  let B := coordinateGuard 0 (S k)
  let P := underOne 1 A
  let Q := B
  let pair := orderedPair (v 2) (v 1) (v 0)
  let left := subst (consSubst (v 1) (shiftSubst language 2)) language P
  let right := underOne 1 Q
  let source := imp (prependGuard k) (prependConclusion k)
  let body := prependGuardProof tailProof headProof k
  let f := swapPackingSlots
  let inner := substProof f (bound language source) source body
  have hp : subst f language prependPair = pair := by
    change subst f language (orderedPair (v 1) (v 2) (v 0)) = pair
    rw [orderedPair.subst f (v 1) (v 2) (v 0), Term.subst_var f language 1,
      Term.subst_var f language 2, Term.subst_var f language 0, swapPackingSlots_one,
      swapPackingSlots_two, swapPackingSlots_zero]
  let before := imp (conj pair left) right
  have shape : source = imp (conj prependPair (shift language (shift language A)))
      (subst insertAtTwo language B) :=
    eq_congr₂ imp (eq_congr (conj prependPair) (eq_symm (shift_twice_coordinateGuard k)))
      (eq_symm (subst_insertAtTwo_coordinateGuard k))
  have shiftedCode : subst f language source = before := by
    rw [shape, subst_imp f,
      PackedCoordinates.subst_conj f prependPair (shift language (shift language A)),
      hp, subst_swapPackingSlots_old A, subst_swapPackingSlots_new B]
  have shifted : IsProofOf language T before inner := by
    have checked := substProof_correct T f (bound language source) source body (le_refl _)
      (prependGuardProof_correct tailProof headProof headCorrect tailCorrect k)
    exact eq_subst (fun F => IsProofOf language T F inner) shiftedCode checked
  let curried := imp pair (imp left right)
  let curry := Provable.imp_curry.witness language T pair left right
  let reduced := Proof.mp curried curry inner
  have hReduced : IsProofOf language T curried reduced :=
    IsProofOf.mp language T before curried curry inner
      (Provable.imp_curry.witness_correct language T pair left right) shifted
  let premise := all (all curried)
  let proof := Proof.gen (all curried) (Proof.gen curried reduced)
  have available : IsProofOf language T premise proof :=
    IsProofOf.gen language T (all curried) (Proof.gen curried reduced)
      (IsProofOf.gen language T curried reduced hReduced)
  let goal := imp (ex (conj C (underOne 0 P))) (imp C (ex (conj C (underOne 0 Q))))
  let shiftedPair := orderedPair (Term.shift language 2 (v 0)) (v 1) (v 0)
  let antecedent := fun pair => all (all (imp pair (imp left right)))
  have pairEq : shiftedPair = pair :=
    eq_congr (fun x => orderedPair x (v 1) (v 0)) (Term.shift_var language 2 0)
  let target := imp (ex (conj C P)) (imp C (tupleExists (S k)))
  have goalEq : goal = target :=
    eq_congr₂ (fun A B => imp (ex (conj C A)) (imp C (ex (conj C B))))
      (underOne_zero P) (underOne_zero Q)
  have same : packTupleRule P Q = imp premise target :=
    eq_congr₂ imp (eq_congr antecedent pairEq) goalEq
  have normalized : IsProofOf language T (imp premise target) (ruleProof P Q) :=
    eq_subst (fun A => IsProofOf language T A (ruleProof P Q)) same (ruleCorrect P Q)
  have uses : IsProofOf language T target (tuplePackingStepProof tailProof ruleProof headProof k)
    := IsProofOf.mp language T premise target (ruleProof P Q) proof normalized available
  have old : shift language (tupleExists k) = ex (conj C P) := by
    let s := shiftSubst language 1
    let F := liftSubst s language 1
    let H := consSubst (v 0) (shiftSubst language 2)
    have classFixed : subst F language C = C :=
      eq_trans (subst_agree_below F v 1 (liftSubst_of_lt s language 1) C bound_L)
        (subst_id language C)
    change shift language (ex (conj C A)) = _
    rw [shift_eq_subst, PackedCoordinates.subst_ex s, PackedCoordinates.subst_conj F C A,
      classFixed, subst_congr F H language lift_shift_one A]
    rfl
  rw [tuplePackingStep, old]
  exact uses

/-- Build the guarded packing proof from proofs for the empty tuple and the ordered-pair step. -/
def sectionPackingProof (tailProof : Nat → Nat) (ruleProof : Nat → Nat → Nat)
    (headProof baseProof n : Nat) : Nat :=
  let T := ZF.isAxiom;
  let C := L (Term.var language 0);
  let A := tupleExists (S n);
  let source := tuplePacking (S n);
  let target := guardOpen C n (all (imp C A));
  let step := fun k => tuplePackingStepProof tailProof ruleProof headProof k;
  let packed := tuplePackingProof step baseProof (S n);
  Proof.mp target (guardOpenAllProof T C n A) (Proof.gen source packed)

theorem sectionPackingProof_correct (tailProof : Nat → Nat) (ruleProof : Nat → Nat → Nat)
    (headProof baseProof : Nat) :
    IsProofOf language ZF.isAxiom
      (imp prependPair (coordinateValue 0 (Term.var language 0) (Term.var language 1))) headProof →
    IsProofOf language ZF.isAxiom (tupleExists 0) baseProof →
    (∀ i, IsProofOf language ZF.isAxiom (prependCoordinateRule i) (tailProof i)) →
    (∀ P Q, IsProofOf language ZF.isAxiom (packTupleRule P Q) (ruleProof P Q)) →
    ∀ n, IsProofOf language ZF.isAxiom
      (guardOpen (L (Term.var language 0)) n (sectionPacking (coordinateGuard 0 (S n))))
      (sectionPackingProof tailProof ruleProof headProof baseProof n) := by
  intro headCorrect baseCorrect tailCorrect ruleCorrect n
  let T := ZF.isAxiom
  let C := L (Term.var language 0)
  let G := coordinateGuard 0 (S n)
  let A := tupleExists (S n)
  let source := tuplePacking (S n)
  let target := guardOpen C n (all (imp C A))
  let step := fun k => tuplePackingStepProof tailProof ruleProof headProof k
  let packed := tuplePackingProof step baseProof (S n)
  have stepCorrect : ∀ k, IsProofOf language T (tuplePackingStep k) (step k) :=
    tuplePackingStepProof_correct tailProof ruleProof headProof headCorrect tailCorrect ruleCorrect
  have accepted : IsProofOf language T source packed :=
    tuplePackingProof_correct step baseProof baseCorrect stepCorrect (S n)
  have moved := guardOpenAllProof_correct T C A (classAt_zero C bound_L)
    (fun i => eq_symm (shift_classAt C i bound_L)) n
  have output : IsProofOf language T target
      (sectionPackingProof tailProof ruleProof headProof baseProof n) :=
    IsProofOf.mp language T (all source) target (guardOpenAllProof T C n A)
      (Proof.gen source packed) moved (IsProofOf.gen language T source packed accepted)
  let close := fun P => all (imp C (ex (conj C P)))
  have same : sectionPacking G = close G :=
    eq_congr close (underTwo_zero G)
  exact eq_subst (fun B => IsProofOf language T (guardOpen C n B)
    (sectionPackingProof tailProof ruleProof headProof baseProof n)) (eq_symm same) output

/-- The domain and any constructible parameters have a constructible tuple with those
coordinates. -/
theorem sectionPacking_provable : ∀ n, Provable language ZF.isAxiom
    (guardOpen (L (Term.var language 0)) n (sectionPacking (coordinateGuard 0 (S n)))) := by
  obtain_witness
    baseProof, baseCorrect from ZF.packTuple_empty
    headProof, headCorrect from ZF.coordinateValue_zero_under_pair
    tailProof, tailCorrect from prependCoordinate_provable
    ruleProof, ruleCorrect from packTupleRule_provable
  intro n
  exact ⟨sectionPackingProof tailProof ruleProof headProof baseProof n,
    sectionPackingProof_correct tailProof ruleProof headProof baseProof
      headCorrect baseCorrect tailCorrect ruleCorrect n⟩

end FOL.SetTheory.Reflection

/-! ## Combining reflection, row sections, and packed parameters -/

namespace FOL.ZF

open SetTheory

fol_theorem separationSection_of_reflecting_rows (H D : formula of 1) (Q P : formula of 2) :
    ZF ⊢ (reflectingLevels H Q) → (sectionRowsTarget Q P D) →
      (sectionParameterWitness H D P) → (separationSection P) := by
  pintro reflect rows parameters d ld
  phave tuple : ∃ t, L(t) ∧ D(t) ∧
      ∀ x f, orderedPair(x, t, f) → (H(f) ↔ x ∈ d ∧ P(d, x))
  · papply parameters[d]
    pexact ld
  pcases tuple with ⟨t, lt, deep, test⟩
  pcases ZF.pairing[d, t] with ⟨pair, members⟩
  phave found : ∃ i a, limitOrdinal(i) ∧ constructibleLevel(i, a) ∧
      (∀ x, x ∈ pair → x ∈ a) ∧ ∀ f, f ∈ a → (H(f) ↔ Q(a, f))
  · phave cover : ∀ s, (∀ x, x ∈ s → L(x)) →
        ∃ i a, limitOrdinal(i) ∧ constructibleLevel(i, a) ∧ (∀ x, x ∈ s → x ∈ a) ∧
          ∀ f, f ∈ a → (H(f) ↔ Q(a, f))
    · papply (exists_reflecting_level_covering H Q)
      pexact reflect
    papply cover[pair]
    pintro x hx
    phave choices : x = d ∨ x = t
    · papply members[x]
      pexact hx
    pcases choices with first | second
    · prw [first]
      pexact ld
    · prw [second]
      pexact lt
  pcases found with ⟨i, a, limit, level, includes, agreement⟩
  phave hd : d ∈ a
  · papply includes[d]
    papply members[d]
    pleft
    prefl
  phave ht : t ∈ a
  · papply includes[t]
    papply members[t]
    pright
    prefl
  phave data : (codedSectionData P)(a, d)
  · papply rows[i, a, d, t]
    · pexact level
    · pexact ht
    · pexact deep
    · pintro x f hx pairXF
      phave hf : f ∈ a
      · papply orderedPair_mem_limit_level[i, a, x, t, f]
        · pexact limit
        · pexact level
        · pexact hx
        · pexact ht
        · pexact pairXF
      phave reflects : H(f) ↔ Q(a, f)
      · papply agreement[f]
        pexact hf
      phave reads : H(f) ↔ x ∈ d ∧ P(d, x)
      · papply test[x, f]
        pexact pairXF
      pcases reflects with ⟨toLevel, fromLevel⟩
      pcases reads with ⟨toTest, fromTest⟩
      pconstructor
      · pintro yes
        papply toTest
        papply fromLevel
        pexact yes
      · pintro yes
        papply toLevel
        papply fromTest
        pexact yes
  pcases data with ⟨n, tail, m, e, r, finite, params, next, formula, history, values⟩
  pexists i
  pexists a
  pexists n
  pexists tail
  pexists m
  pexists e
  pexists r
  pconstructor
  · pexact level
  pconstructor
  · pexact hd
  pconstructor
  · pexact finite
  pconstructor
  · pexact params
  pconstructor
  · pexact next
  pconstructor
  · pexact formula
  pconstructor
  · pexact history
  · pexact values

open Formula SetTheory.Reflection

theorem sectionPacking_rule : ∀ G H D P, Provable language ZF.isAxiom
    (imp (sectionTest G H D P) (imp (sectionPacking G) (sectionParameterWitness H D P))) := by
  intro G H D P
  let result := fun g h d p => imp (sectionTest g h d p)
    (imp (sectionPacking g) (sectionParameterWitness h d p))
  have rule : Provable language ZF.isAxiom
      (result (underTwo 0 G) (underOne 0 H) (underOne 0 D) (underTwo 0 P)) :=
    sectionParameterWitness_of_packing G H D P
  rw [underTwo_zero G, underOne_zero H, underOne_zero D, underTwo_zero P] at rule
  exact rule

theorem reflectingSection_rule : ∀ H D Q P, Provable language ZF.isAxiom
    (imp (reflectingLevels H Q) (imp (sectionRowsTarget Q P D)
      (imp (sectionParameterWitness H D P) (separationSection P)))) := by
  intro H D Q P
  let result := fun h d q p => imp (reflectingLevels h q) (imp (sectionRowsTarget q p d)
    (imp (sectionParameterWitness h d p) (separationSection p)))
  have rule : Provable language ZF.isAxiom
      (result (underOne 0 H) (underOne 0 D) (underTwo 0 Q) (underTwo 0 P)) :=
    separationSection_of_reflecting_rows H D Q P
  rw [underOne_zero H, underOne_zero D, underTwo_zero Q, underTwo_zero P] at rule
  exact rule

end FOL.ZF

/-! ## Proof builder for a reflected Separation section -/

namespace FOL.ZF

open SetTheory Formula

extract_scoped_witness sectionPacking_rule reflectingSection_rule

def reflectedSectionProof (packingRule reflectingRule : Nat → Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun n G H D Q P reflect rows test packed =>
    let C := L (Term.var language 0);
    let W := sectionParameterWitness H D P;
    let A := sectionPacking G;
    let B := separationSection P;
    let R := sectionRowsTarget Q P D;
    let packing := Proof.mp (imp A W) (packingRule G H D P) test;
    let witness := guardOpenConsequence ZF.isAxiom C n A W packing packed;
    let first := Proof.mp (imp R (imp W B)) (reflectingRule H D Q P) reflect;
    let last := Proof.mp (imp W B) first rows;
    guardOpenConsequence ZF.isAxiom C n W B last witness

theorem reflectedSectionProof_correct (packingRule reflectingRule : Nat → Nat → Nat → Nat → Nat) :
    (∀ G H D P, IsProofOf language ZF.isAxiom (imp (sectionTest G H D P)
      (imp (sectionPacking G) (sectionParameterWitness H D P))) (packingRule G H D P)) →
    (∀ H D Q P, IsProofOf language ZF.isAxiom (imp (reflectingLevels H Q)
      (imp (sectionRowsTarget Q P D) (imp (sectionParameterWitness H D P) (separationSection P))))
      (reflectingRule H D Q P)) →
    ∀ n G H D Q P reflect rows test packed,
      IsProofOf language ZF.isAxiom (reflectingLevels H Q) reflect →
      IsProofOf language ZF.isAxiom (sectionRowsTarget Q P D) rows →
      IsProofOf language ZF.isAxiom (sectionTest G H D P) test →
      IsProofOf language ZF.isAxiom (guardOpen (L (Term.var language 0)) n (sectionPacking G))
        packed →
      IsProofOf language ZF.isAxiom (guardOpen (L (Term.var language 0)) n (separationSection P))
        (reflectedSectionProof packingRule reflectingRule n G H D Q P reflect rows test packed)
    := by
  intro packingRules reflectingRules n G H D Q P reflect rows test packed hReflect hRows hTest hp
  let T := ZF.isAxiom
  let C := L (Term.var language 0)
  let W := sectionParameterWitness H D P
  let A := sectionPacking G
  let B := separationSection P
  let R := sectionRowsTarget Q P D
  let pack := Proof.mp (imp A W) (packingRule G H D P) test
  have packValid := IsProofOf.mp language T (sectionTest G H D P) (imp A W)
    (packingRule G H D P) test (packingRules G H D P) hTest
  let witness := guardOpenConsequence T C n A W pack packed
  have witnessValid := guardOpenConsequence_correct T C n A W pack packed packValid hp
  let first := Proof.mp (imp R (imp W B)) (reflectingRule H D Q P) reflect
  have firstValid := IsProofOf.mp language T (reflectingLevels H Q) (imp R (imp W B))
    (reflectingRule H D Q P) reflect (reflectingRules H D Q P) hReflect
  let last := Proof.mp (imp W B) first rows
  have lastValid := IsProofOf.mp language T R (imp W B) first rows firstValid hRows
  exact guardOpenConsequence_correct T C n W B last witness lastValid witnessValid

end FOL.ZF

/-! ## Uniform proof of guarded Separation sections -/

namespace FOL.ZF.separation

open SetTheory Formula SetTheory.Reflection

def guardedSectionProof (packingRule reflectingRule : Nat → Nat → Nat → Nat → Nat)
    (reflect rows test packed : Nat → Nat) : Nat → Nat := fun p =>
  let C := L (Term.var language 0);
  let n := bound language (separation.formula p);
  let A := conj (member 0 1) p;
  let d := formulaDescription A;
  ZF.reflectedSectionProof packingRule reflectingRule n (coordinateGuard 0 (S n)) (inL d)
    (ex (packedCoordinate n)) (atLevel d) (relativize C p) (reflect A) (rows p) (test p) (packed n)

theorem guardedSectionProof_correct (packingRule reflectingRule : Nat → Nat → Nat → Nat → Nat)
    (reflect rows test packed : Nat → Nat) :
    (∀ G H D P, IsProofOf language ZF.isAxiom (imp (sectionTest G H D P)
      (imp (sectionPacking G) (sectionParameterWitness H D P))) (packingRule G H D P)) →
    (∀ H D Q P, IsProofOf language ZF.isAxiom (imp (reflectingLevels H Q)
      (imp (sectionRowsTarget Q P D) (imp (sectionParameterWitness H D P) (separationSection P))))
      (reflectingRule H D Q P)) →
    (∀ A, IsProofOf language ZF.isAxiom
      (reflectingLevels (inL (formulaDescription A)) (atLevel (formulaDescription A)))
        (reflect A)) →
    (∀ p, let n := bound language (separation.formula p);
      let d := formulaDescription (conj (member 0 1) p);
      let P := relativize (L (Term.var language 0)) p;
      IsProofOf language ZF.isAxiom (sectionRowsTarget (atLevel d) P (ex (packedCoordinate n)))
        (rows p)) →
    (∀ p, IsProofOf language ZF.isAxiom (sectionTestFormula p) (test p)) →
    (∀ n, IsProofOf language ZF.isAxiom (guardOpen (L (Term.var language 0)) n
      (sectionPacking (coordinateGuard 0 (S n)))) (packed n)) →
    ∀ p, IsProofOf language ZF.isAxiom (guardedSection p)
      (guardedSectionProof packingRule reflectingRule reflect rows test packed p) := by
  intro packingRules reflectingRules reflected rowProofs tests tuples p
  let C := L (Term.var language 0)
  let n := bound language (separation.formula p)
  let A := conj (member 0 1) p
  let d := formulaDescription A
  let G := coordinateGuard 0 (S n)
  let H := inL d
  let D := ex (packedCoordinate n)
  let Q := atLevel d
  let P := relativize C p
  exact ZF.reflectedSectionProof_correct packingRule reflectingRule packingRules reflectingRules
    n G H D Q P (reflect A) (rows p) (test p) (packed n)
    (reflected A) (rowProofs p) (tests p) (tuples n)

end FOL.ZF.separation

end
