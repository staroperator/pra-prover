module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF
public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Relativization.Proof

/-!
# Axiom recognition and class relativization of ZF derivations

This module recognizes arbitrary axioms of `ZF`, including universally closed instances of the
Separation and Replacement schemas with free parameters, and translates any `ZF` proof tree
into a class-relativized proof tree when given proof builders for the seven single-sentence
axioms and the two axiom schemas.

The main result is `ZF.relativizeProof_correct`: for any class `C` proved to have a member,
`ZF.relativizeProof` turns a `ZF` proof of `A` into a proof of `A^C` guarded by class-membership
premises for the free variables of `A`, using `ZF.relativizeAxiom` on the axiom leaves.
-/

@[expose] public section

pra

/-! ## Recognizing separation and replacement instances

`SetTheory.Separation.recover` reads the predicate of a Separation instance back from the
formula.
-/

namespace FOL

namespace SetTheory

namespace Separation

def insertOutput (L : Nat) : Nat → Nat :=
  consSubst (Term.var L 0) (shiftSubst L 2)

def removeOutput (L : Nat) : Nat → Nat :=
  consSubst (Term.var L 0) (shiftSubst L 0)

def matrix : Nat → Nat → Nat → Nat := fun inOutput inDomain p =>
  Formula.conj (Formula.imp inOutput (Formula.conj inDomain p))
    (Formula.imp (Formula.conj inDomain p) inOutput)

def quantify : Nat → Nat := fun A => Formula.all (Formula.ex (Formula.all A))

def template : Nat → Nat → Nat → Nat := fun inOutput inDomain p =>
  quantify (matrix inOutput inDomain p)

/-- `Separation.formula p` encodes `∀ a, ∃ b, ∀ x, x ∈ b ↔ (x ∈ a ∧ p)`.
In `p`, slot 0 is `x`, slot 1 is `a`, and later slots are parameters. In the instance,
the slot for `b` is inserted between `x` and `a`, keeping `b` fresh for `p`. -/
fol_def formula over SetTheory (p : Nat) : formula :=
  ${template (Formula.rel language language.mem (pair (Term.var language 0) (Term.var language 1)))
    (Formula.rel language language.mem (pair (Term.var language 0) (Term.var language 2)))
    (Formula.subst (insertOutput language) language p)}

def impLeft : Nat → Nat → Nat := fun L A => unpairLeft (Formula.arg L A)

def impRight : Nat → Nat → Nat := fun L A => unpairRight (Formula.arg L A)

def exBody : Nat → Nat → Nat := fun L A =>
  impLeft L (Formula.arg L (impLeft L A))

def firstConjunct : Nat → Nat → Nat := fun L A =>
  impLeft L (impLeft L A)

def secondConjunct : Nat → Nat → Nat := fun L A =>
  impLeft L (impRight L (impLeft L A))

def openQuantifiers : Nat → Nat → Nat := fun L A =>
  Formula.arg L (exBody L (Formula.arg L A))

def recoverMatrixPredicate : Nat → Nat → Nat := fun L A =>
  secondConjunct L (impRight L (firstConjunct L A))

def recoverPredicate : Nat → Nat → Nat := fun L A =>
  recoverMatrixPredicate L (openQuantifiers L A)

/-- Recover the predicate of a separation instance in its original variable slots. -/
def recover : Nat → Nat := fun A =>
  Formula.subst (removeOutput language) language (recoverPredicate language A)

/-- `isInstance A` checks the exact separation template with the parameters left free.
It removes the output slot from the recovered predicate and compares the reconstructed formula
with `A`. -/
def isInstance : Nat → Nat := fun A => eqb A (Separation.formula (recover A))

theorem removeOutput_insertOutput :
    ∀ L p, Formula.subst (removeOutput L) L (Formula.subst (insertOutput L) L p) = p := by
  intro L p
  have cancel : ∀ i, Term.subst (removeOutput L) L (insertOutput L i) = Term.var L i := by
    apply nat_cases
      (fun i => Term.subst (removeOutput L) L (insertOutput L i) = Term.var L i)
    · exact Term.subst_var (removeOutput L) L 0
    · intro i
      exact Term.subst_var (removeOutput L) L (S (S i))
  exact eq_trans (Formula.subst_comp (removeOutput L) (insertOutput L) L p)
    (eq_trans (Formula.subst_congr _ (Term.var L) L cancel p) (Formula.subst_id L p))

theorem impLeft_imp : ∀ L a b, impLeft L (Formula.imp a b) = a := fun L a b =>
  eq_trans (eq_congr unpairLeft (Formula.arg_imp L a b)) (unpairLeft_pair a b)

theorem impRight_imp : ∀ L a b, impRight L (Formula.imp a b) = b := fun L a b =>
  eq_trans (eq_congr unpairRight (Formula.arg_imp L a b)) (unpairRight_pair a b)

theorem exBody_ex : ∀ L A, exBody L (Formula.ex A) = A := fun L A =>
  eq_trans (eq_congr (fun B => impLeft L (Formula.arg L B))
    (impLeft_imp L (Formula.all (Formula.neg A)) Formula.falsum))
    (eq_trans (eq_congr (impLeft L) (Formula.arg_all L (Formula.neg A)))
      (impLeft_imp L A Formula.falsum))

theorem firstConjunct_conj : ∀ L a b, firstConjunct L (Formula.conj a b) = a := fun L a b =>
  eq_trans (eq_congr (impLeft L) (impLeft_imp L (Formula.imp a (Formula.neg b)) Formula.falsum))
    (impLeft_imp L a (Formula.neg b))

theorem secondConjunct_conj : ∀ L a b, secondConjunct L (Formula.conj a b) = b := fun L a b =>
  eq_trans (eq_congr (fun A => impLeft L (impRight L A))
    (impLeft_imp L (Formula.imp a (Formula.neg b)) Formula.falsum))
    (eq_trans (eq_congr (impLeft L) (impRight_imp L a (Formula.neg b)))
      (impLeft_imp L b Formula.falsum))

theorem arg_exBody_arg_all_ex_all : ∀ L A,
    Formula.arg L (exBody L (Formula.arg L (Formula.all (Formula.ex (Formula.all A))))) = A :=
  fun L A => eq_trans (eq_congr (fun B => Formula.arg L (exBody L B))
    (Formula.arg_all L (Formula.ex (Formula.all A))))
    (eq_trans (eq_congr (Formula.arg L) (exBody_ex L (Formula.all A)))
      (Formula.arg_all L A))

theorem quantify_eq : ∀ A, quantify A = Formula.all (Formula.ex (Formula.all A)) :=
  fun A => rfl

theorem openQuantifiers_eq : ∀ L A,
    openQuantifiers L A = Formula.arg L (exBody L (Formula.arg L A)) := fun L A => rfl

theorem openQuantifiers_quantify : ∀ L A, openQuantifiers L (quantify A) = A := by
  intro L A
  rw [quantify_eq A, openQuantifiers_eq L]
  exact arg_exBody_arg_all_ex_all L A

theorem recoverMatrixPredicate_matrix : ∀ L b a p, recoverMatrixPredicate L (matrix b a p) = p :=
  fun L b a p => eq_trans (eq_congr (fun A => secondConjunct L (impRight L A))
    (firstConjunct_conj L (Formula.imp b (Formula.conj a p)) (Formula.imp (Formula.conj a p) b)))
    (eq_trans (eq_congr (secondConjunct L) (impRight_imp L b (Formula.conj a p)))
      (secondConjunct_conj L a p))

theorem template_eq : ∀ b a p, template b a p = quantify (matrix b a p) :=
  fun b a p => rfl

theorem recoverPredicate_eq : ∀ L A,
    recoverPredicate L A = recoverMatrixPredicate L (openQuantifiers L A) := fun L A => rfl

theorem recoverPredicate_template : ∀ L b a p, recoverPredicate L (template b a p) = p := by
  intro L b a p
  rw [template_eq b a p, recoverPredicate_eq L, openQuantifiers_quantify L]
  exact recoverMatrixPredicate_matrix L b a p

theorem formula_eq : ∀ p, Separation.formula p =
    template (Formula.rel language language.mem (pair (Term.var language 0) (Term.var language 1)))
      (Formula.rel language language.mem (pair (Term.var language 0) (Term.var language 2)))
      (Formula.subst (insertOutput language) language p) := fun p => rfl

theorem recover_eq : ∀ A, recover A =
    Formula.subst (removeOutput language) language (recoverPredicate language A) := fun A => rfl

theorem recover_formula : ∀ p, recover (Separation.formula p) = p := by
  intro p
  rw [formula_eq p, recover_eq, recoverPredicate_template language]
  exact removeOutput_insertOutput language p

theorem isInstance_eq : ∀ A, isInstance A = eqb A (Separation.formula (recover A)) :=
  fun A => rfl

theorem isInstance_of_instance : ∀ p, isInstance (Separation.formula p) = 1 := by
  intro p
  rw [isInstance_eq, recover_formula p]
  exact eqb_self (Separation.formula p)

/-- The check accepts exactly separation instances constructed with the fresh output slot. -/
theorem isInstance_iff : ∀ A, isInstance A = 1 ↔ ∃ p, A = Separation.formula p := by
  intro A
  constructor
  · intro h
    exact ⟨recover A, and_left (eqb_eq_one A (Separation.formula (recover A))) h⟩
  · rintro ⟨p, hp⟩
    rw [hp]
    exact isInstance_of_instance p

end Separation

end SetTheory

/-! ## Replacement

`ZF.replacement.recover` reads the predicate of a Replacement instance from its existence and
uniqueness premise.

The predicate uses slot 0 for the image, slot 1 for the input, and slot 2 for the domain.
In the conclusion, substitution leaves a fresh slot for the output set.
-/

namespace ZF.replacement

open SetTheory

open SetTheory.Separation

/-- Read the predicate from the existence and uniqueness premise. The recovered code uses
slots 0, 1, and 2 for the image, the input, and the domain, followed by the parameters. -/
def recover : Nat → Nat := fun A =>
  let premise := Formula.arg language (impLeft language (Formula.arg language A));
  firstConjunct language (exBody language (impRight language premise))

theorem isInstance_eq : ∀ A, isInstance A = eqb A (replacement.formula (recover A)) :=
  fun A => rfl

/-- The check accepts exactly replacement instances with their parameters left free. -/
theorem isInstance_iff : ∀ A, isInstance A = 1 ↔ ∃ p, A = replacement.formula p := by
  intro A
  constructor
  · intro h
    rw [isInstance_eq A] at h
    exact ⟨recover A, and_left (eqb_eq_one A (replacement.formula (recover A))) h⟩
  · rintro ⟨p, hp⟩
    rw [hp]
    exact isInstance_of_instance p

end ZF.replacement

end FOL

/-! ## Universal closures of axiom schema instances

`ZF.separation.closeProof` and `ZF.replacement.closeProof` extend proof builders for schema
instances to their universal closures: they recognize an instance beneath any number of outer
universal quantifiers and close its guarded proof by guarded generalization.
-/

namespace FOL

open SetTheory Formula

namespace SetTheory

/-- The test for a universal quantifier in the schema recognizers. -/
def schemaAll : Nat → Nat := fun A => band (isPos A) (eqb (head language A) 2)

theorem schemaAll_bool : ∀ A, IsBool (schemaAll A) := fun A => band_bool _ _

theorem schemaAll_eq_all : ∀ A, schemaAll A = 1 → all (arg language A) = A := by
  intro A h
  have parts := and_left (band_eq_one _ _) h
  exact all_arg_of_head_eq_two language A
    (and_left (isPos_eq_one A)
      (and_right (bool_eq_one (isPos A) (isPos_bool A)) (and_left parts)))
    (and_left (decidedBy_eqb _ _) (and_right parts))

/-- Accept an exact axiom instance or a universal closure of one. -/
def schemaClosure (test : Nat → Nat) : Nat → Nat :=
  covrec (fun A history => bor (test A) (ite (schemaAll A)
    (Sequence.rget history (arg language A)) 0))

theorem schemaClosure_bool (test : Nat → Nat) : ∀ A, IsBool (schemaClosure test A) :=
  fun A => bor_bool _ _

theorem schemaClosure_of_all (test : Nat → Nat) : ∀ A, schemaAll A = 1 →
    schemaClosure test A = bor (test A) (schemaClosure test (arg language A)) := by
  intro A h
  have reconstruct := schemaAll_eq_all A h
  have smaller : arg language A < A :=
    eq_subst (fun B => arg language A < B) reconstruct (body_lt_all (arg language A))
  let step := fun B history => bor (test B) (ite (schemaAll B)
    (Sequence.rget history (arg language B)) 0)
  change step A (Sequence.generate step A) = _
  rw [h, ite_succ, Sequence.rget_generate step (arg language A) A smaller]
  rfl

/-- Use `build` at exact instances and guarded generalization at each outer quantifier. -/
def closeSchemaProof (T test build : Nat → Nat) : Nat → Nat → Nat := fun C =>
  covrec (fun A history => ite (test A) (build A)
    (ite (schemaAll A) (guardedGen T C (arg language A) (Sequence.rget history (arg language A)))
      0))

theorem closeSchemaProof_correct (T test build : Nat → Nat) : ∀ C, bound language C ≤ 1 →
    (∀ A, IsBool (test A)) →
    (∀ A, test A = 1 → IsProofOf language T (guarded C (bound language A) A) (build A)) →
    ∀ A, schemaClosure test A = 1 →
      IsProofOf language T (guarded C (bound language A) A)
        (closeSchemaProof T test build C A) := by
  intro C hC testBool buildExact
  let step := fun A history => ite (test A) (build A)
    (ite (schemaAll A) (guardedGen T C (arg language A) (Sequence.rget history (arg language A)))
      0)
  let proofCode := closeSchemaProof T test build C
  let goal := fun A => guarded C (bound language A) A
  let expected := fun A => pair 1 (goal A)
  let actual := fun A => ite (schemaClosure test A)
    (pair (isProof language T (proofCode A)) (Proof.conclusion (proofCode A))) (expected A)
  have invariant : ∀ A, actual A = expected A := by
    apply strong_induction_eq actual expected
    intro A earlier
    rcases schemaClosure_bool test A with no | yes
    · rw [no, ite_zero]
    have checked : IsProofOf language T (goal A) (proofCode A) := by
      rcases testBool A with notExact | exactInstance
      · have allTest : schemaAll A = 1 := by
          rcases schemaAll_bool A with notAll | allForm
          · have invalid : schemaClosure test A = 0 := by
              rw [schemaClosure, covrec, notExact, notAll, ite_zero]
              rfl
            rw [invalid] at yes
            exact false_elim (zero_ne_succ 0 yes)
          · exact allForm
        let B := arg language A
        have reconstruct : all B = A := schemaAll_eq_all A allTest
        have smaller : B < A := eq_subst (fun A' => B < A') reconstruct (body_lt_all B)
        have accepts := schemaClosure_of_all test A allTest
        rw [notExact] at accepts
        have eqPositive : 1 = bor 0 (schemaClosure test B) := eq_trans (eq_symm yes) accepts
        have acceptsB : schemaClosure test B = 1 :=
          and_right (bool_eq_one _ (schemaClosure_bool test B))
            (and_left (isPos_eq_one _) (eq_symm eqPositive))
        have child := earlier B smaller
        rw [acceptsB, ite_succ] at child
        have checkedB : IsProofOf language T (goal B) (proofCode B) :=
          pair_injective _ _ _ _ child
        have generalized : IsProofOf language T (goal (all B)) (guardedGen T C B (proofCode B)) :=
          guardedGen_correct T C (classAt_zero C hC)
            (fun i => eq_symm (shift_classAt C i hC)) B (proofCode B) checkedB
        rw [reconstruct] at generalized
        change IsProofOf language T (goal A) (step A (Sequence.generate step A))
        rw [notExact, ite_zero, allTest, ite_succ, Sequence.rget_generate step B A smaller]
        exact generalized
      · change IsProofOf language T (goal A) (step A (Sequence.generate step A))
        rw [exactInstance, ite_succ]
        exact buildExact A exactInstance
    rw [yes, ite_succ, and_left checked, and_right checked]
  intro A hA
  have check := invariant A
  rw [hA, ite_succ] at check
  exact pair_injective _ _ _ _ check

end SetTheory

namespace ZF.separation

theorem isAxiom_eq_schemaClosure : ∀ A,
    ZF.separation.isAxiom A = schemaClosure ZF.separation.isInstance A := by
  intro A
  let step := fun B history => bor (ZF.separation.isInstance B)
    (ite (band (isPos B) (eqb (head language B) 2)) (Sequence.rget history (arg language B)) 0)
  have recognized : ZF.separation.isAxiom A = covrec step A := rfl
  have closure : schemaClosure ZF.separation.isInstance A = covrec step A := rfl
  exact eq_trans recognized (eq_symm closure)

/-- Read the predicate from the bounding premise of the separation schema. -/
def predicateCode : Nat → Nat := fun A =>
  let bounding := unpairLeft (arg language (arg language A));
  unpairLeft (arg language (arg language bounding))

theorem isInstance_eq_predicateCode : ∀ A,
    isInstance A = eqb A (separation.formula (predicateCode A)) := fun A => rfl

/-- Extend a builder on separation predicates to the exact instances and their closures. -/
def closeProof (T build : Nat → Nat) : Nat → Nat → Nat :=
  closeSchemaProof T isInstance (fun A => build (predicateCode A))

theorem closeProof_correct (T build : Nat → Nat) : ∀ C, bound language C ≤ 1 →
    (∀ p, IsProofOf language T
      (guarded C (bound language (separation.formula p)) (separation.formula p)) (build p)) →
    ∀ A, ZF.separation.isAxiom A = 1 →
      IsProofOf language T (guarded C (bound language A) A) (closeProof T build C A) := by
  intro C hC buildPredicate A hA
  apply closeSchemaProof_correct T isInstance (fun B => build (predicateCode B)) C hC
  · intro B
    rw [isInstance_eq_predicateCode B]
    exact eqb_bool B _
  · intro B hB
    rw [isInstance_eq_predicateCode B] at hB
    have same : B = separation.formula (predicateCode B) := and_left (eqb_eq_one _ _) hB
    exact eq_subst (fun D => IsProofOf language T (guarded C (bound language D) D)
      (build (predicateCode B))) (eq_symm same) (buildPredicate (predicateCode B))
  · exact hA

end ZF.separation

namespace ZF.replacement

theorem isAxiom_eq_schemaClosure : ∀ A,
    ZF.replacement.isAxiom A = schemaClosure ZF.replacement.isInstance A := by
  intro A
  let step := fun B history => bor (ZF.replacement.isInstance B)
    (ite (band (isPos B) (eqb (head language B) 2)) (Sequence.rget history (arg language B)) 0)
  have recognized : ZF.replacement.isAxiom A = covrec step A := rfl
  have closure : schemaClosure ZF.replacement.isInstance A = covrec step A := rfl
  exact eq_trans recognized (eq_symm closure)

/-- Extend a builder on replacement predicates to the exact instances and their closures. -/
def closeProof (T build : Nat → Nat) : Nat → Nat → Nat := fun C A =>
  closeSchemaProof T ZF.replacement.isInstance (fun B => build (ZF.replacement.recover B)) C A

theorem closeProof_eq (T build : Nat → Nat) : ∀ C A,
    ZF.replacement.closeProof T build C A =
      closeSchemaProof T ZF.replacement.isInstance
        (fun B => build (ZF.replacement.recover B)) C A :=
  fun C A => rfl

theorem closeProof_correct (T build : Nat → Nat) : ∀ C, bound language C ≤ 1 →
    (∀ p, IsProofOf language T
      (guarded C (bound language (replacement.formula p)) (replacement.formula p)) (build p)) →
    ∀ A, ZF.replacement.isAxiom A = 1 →
      IsProofOf language T (guarded C (bound language A) A)
        (ZF.replacement.closeProof T build C A) := by
  intro C hC buildPredicate A hA
  let test := ZF.replacement.isInstance
  let fromInstance := fun B => build (ZF.replacement.recover B)
  have testBool : ∀ B, IsBool (test B) := by
    intro B
    rw [isInstance_eq B]
    exact eqb_bool B _
  have checked : ∀ B, test B = 1 →
      IsProofOf language T (guarded C (bound language B) B) (fromInstance B) := by
    intro B hB
    rw [isInstance_eq B] at hB
    have same : B = replacement.formula (recover B) := and_left (eqb_eq_one _ _) hB
    exact eq_subst (fun D => IsProofOf language T (guarded C (bound language D) D)
      (build (recover B))) (eq_symm same) (buildPredicate (recover B))
  rw [isAxiom_eq_schemaClosure A] at hA
  rw [closeProof_eq T build C A]
  exact closeSchemaProof_correct T test fromInstance C hC testBool checked A hA

end ZF.replacement

end FOL

/-! ## Relativizing the ZF Separation schema

`ZF.separation.isProofOf_guarded_of_formulaInClass` connects the syntactic relativization of a
Separation instance to its explicit class-relativized schema formula.
-/

namespace FOL.ZF.separation

open SetTheory Formula

/-- Insert the fresh output slot between the element and the domain. -/
def outputSubst : Nat → Nat :=
  consSubst (Term.var language 0) (consSubst (Term.var language 2) (shiftSubst language 3))

/-- Supply the two arguments of a separation predicate in their original slots. -/
def identitySubst : Nat → Nat :=
  consSubst (Term.var language 0) (consSubst (Term.var language 1) (shiftSubst language 2))

theorem subst_identitySubst : ∀ q, subst identitySubst language q = q := by
  intro q
  let tail := consSubst (Term.var language 1) (shiftSubst language 2)
  have same : ∀ i, identitySubst i = Term.var language i := by
    apply nat_cases (fun i => identitySubst i = Term.var language i)
    · exact consSubst_zero (Term.var language 0) tail
    · intro i
      exact eq_trans (consSubst_succ (Term.var language 0) tail i)
        (eq_trans (consSubst_shiftSubst language 1 i)
          (eq_congr (Term.var language) (eq_trans (add_succ i 0) (eq_congr S (add_zero i)))))
  exact eq_trans (subst_congr identitySubst (Term.var language) language same q)
    (subst_id language q)

def member (i j : Nat) : Nat :=
  rel language language.mem (pair (Term.var language i) (Term.var language j))

def iffCode (A B : Nat) : Nat := conj (imp A B) (imp B A)

theorem formula_eq : ∀ p,
    separation.formula p =
      all (imp (all (imp p (member 0 1)))
        (ex (all (iffCode (member 0 1) (subst (outputSubst) language p))))) :=
  fun p => rfl

theorem relativize_member : ∀ C i j, relativize C (member i j) = member i j :=
  fun C i j => relativize_rel_of_isRelation C 0 _ isRelation_mem

theorem relativize_iffCode : ∀ C A B,
    relativize C (iffCode A B) = iffCode (relativize C A) (relativize C B) := by
  intro C A B
  change relativize C (conj (imp A B) (imp B A)) = _
  rw [relativize_conj C, relativize_imp C A B, relativize_imp C B A]
  rfl

/-- The bounded comprehension formula with each quantifier restricted to `C`.
The predicate `p` is supplied in its interpreted form. -/
fol_def formulaInClass over SetTheory (C : Nat) (p : formula of 2) : formula :=
  ${all (imp C (imp (all (imp C (imp p (member 0 1))))
    (existsInClass C (all (imp C (iffCode (member 0 1) (subst outputSubst language p)))))))}

/-- The bounded premise and the subset conclusion both use the predicate interpreted in the
class. The conclusion first reserves a fresh slot for the output set. -/
theorem relativize_formula : ∀ C, bound language C ≤ 1 → ∀ p,
    relativize C (separation.formula p) =
      formulaInClass C (relativize C p) := by
  intro C hC p
  let P := subst (outputSubst) language p
  let M := member 0 1
  let B := all (imp p M)
  let D := all (iffCode M P)
  rw [formula_eq p]
  change relativize C (all (imp B (ex D))) = _
  rw [relativize_all C, relativize_imp C B (ex D), relativize_all C (imp p M),
    relativize_imp C p M, relativize_member C 0 1, relativize_ex C D,
    relativize_all C (iffCode M P), relativize_iffCode C M P, relativize_member C 0 1]
  rw [relativize_subst_of_bound_le_one outputSubst C hC p]
  rfl

/-- A derivation of the interpreted instance gives a derivation with one class premise for
each free parameter slot of the source instance. -/
theorem isProofOf_guarded_of_formulaInClass (T : Nat → Nat) : ∀ C, bound language C ≤ 1 →
    ∀ p q, IsProofOf language T (formulaInClass C (relativize C p)) q →
      IsProofOf language T (guarded C (bound language (separation.formula p))
        (separation.formula p))
        (guardOpenLift C (bound language (separation.formula p))
          (formulaInClass C (relativize C p)) q) := by
  intro C hC p q hq
  let n := bound language (separation.formula p)
  let A := formulaInClass C (relativize C p)
  have lifted := guardOpenLift_correct T C n A q hq
  change IsProofOf language T (guardOpen C n (relativize C (separation.formula p)))
    (guardOpenLift C n A q)
  rw [relativize_formula C hC p]
  exact lifted

end FOL.ZF.separation

namespace FOL

open SetTheory

namespace ZF

namespace separation

theorem isAxiom_bool : ∀ A, IsBool (isAxiom A) := by
  intro A
  rw [isAxiom_eq_schemaClosure A]
  exact schemaClosure_bool isInstance A

end separation

namespace replacement

theorem isAxiom_bool : ∀ A, IsBool (isAxiom A) := by
  intro A
  rw [isAxiom_eq_schemaClosure A]
  exact schemaClosure_bool isInstance A

end replacement

/-! ## Recognizing the ZF axioms -/

/-- Test whether `A` is one of the seven single-sentence axioms of `ZF`. -/
def isSingleAxiom : Nat → Nat := fun A =>
  bor (extensionality.isAxiom A) (bor (emptySet.isAxiom A) (bor (pairing.isAxiom A)
    (bor (unionSet.isAxiom A) (bor (powerSet.isAxiom A) (bor (infinity.isAxiom A)
      (bor (foundation.isAxiom A) 0))))))

theorem isSingleAxiom_eq : ∀ A, isSingleAxiom A = bor (extensionality.isAxiom A)
    (bor (emptySet.isAxiom A) (bor (pairing.isAxiom A) (bor (unionSet.isAxiom A)
      (bor (powerSet.isAxiom A) (bor (infinity.isAxiom A) (bor (foundation.isAxiom A) 0)))))) :=
  fun A => rfl

theorem isSingleAxiom_bool : ∀ A, IsBool (isSingleAxiom A) := by
  intro A
  rw [isSingleAxiom_eq A]
  exact bor_bool _ _

theorem isAxiom_eq : ∀ A, isAxiom A = bor (extensionality.isAxiom A)
    (bor (emptySet.isAxiom A) (bor (pairing.isAxiom A) (bor (unionSet.isAxiom A)
      (bor (powerSet.isAxiom A) (bor (infinity.isAxiom A) (bor (foundation.isAxiom A)
        (bor (separation.isAxiom A) (bor (replacement.isAxiom A) 0)))))))) := fun A => rfl

theorem isAxiom_eq_single : ∀ A, isAxiom A = bor (isSingleAxiom A)
    (bor (separation.isAxiom A) (bor (replacement.isAxiom A) 0)) := by
  intro A
  have assoc : ∀ a b c, bor (bor a b) c = bor a (bor b c) := by
    intro a b c
    by_cases ha : a = 0
    · rw [ha, bor_zero (bor b c), bor_zero b]
      by_cases hb : b = 0
      · rw [hb, isPos_zero, bor_zero c, isPos_of_bool (isPos c) (isPos_bool c)]
      · rw [and_right (isPos_eq_one b) hb, bor_of_ne_zero 1 c (succ_ne_zero 0),
          bor_of_ne_zero b c hb, isPos_succ]
    · rw [bor_of_ne_zero a b ha, bor_of_ne_zero 1 c (succ_ne_zero 0),
        bor_of_ne_zero a (bor b c) ha]
  let schemas := bor (separation.isAxiom A) (bor (replacement.isAxiom A) 0)
  let e1 := extensionality.isAxiom A
  let e2 := emptySet.isAxiom A
  let e3 := pairing.isAxiom A
  let e4 := unionSet.isAxiom A
  let e5 := powerSet.isAxiom A
  let e6 := infinity.isAxiom A
  let e7 := foundation.isAxiom A
  rw [isAxiom_eq A, isSingleAxiom_eq A]
  rw [assoc e1, assoc e2, assoc e3, assoc e4, assoc e5, assoc e6, assoc e7]
  rw [bor_zero, isPos_of_bool schemas (bor_bool _ _)]

theorem isAxiom_bool : ∀ A, IsBool (isAxiom A) := by
  intro A
  rw [isAxiom_eq A]
  exact bor_bool _ _

theorem axiom_cases : ∀ A, isAxiom A = 1 →
    isSingleAxiom A = 1 ∨ separation.isAxiom A = 1 ∨ replacement.isAxiom A = 1 := by
  intro A h
  have split : ∀ a b, IsBool a → IsBool b → bor a b = 1 → a = 1 ∨ b = 1 :=
    fun a b ha hb => and_left (bor_eq_one_of_bool a b ha hb)
  rw [isAxiom_eq_single A] at h
  rcases split (isSingleAxiom A) (bor (separation.isAxiom A) (bor (replacement.isAxiom A) 0))
    (isSingleAxiom_bool A) (bor_bool _ _) h with single | schemas
  · left
    exact single
  · right
    rcases split (separation.isAxiom A) (bor (replacement.isAxiom A) 0)
      (separation.isAxiom_bool A) (bor_bool _ _) schemas with sep | rest
    · left
      exact sep
    · right
      rcases split (replacement.isAxiom A) 0 (replacement.isAxiom_bool A)
        (or_left rfl) rest with rep | impossible
      · exact rep
      · exact false_elim (zero_ne_succ 0 impossible)

/-! ## Translating theory-axiom leaves -/

/-- Choose the proof for a single-sentence ZF axiom or an instance of one of the two schemas. -/
def translateTheoryAxiom (single sep rep : Nat → Nat) : Nat → Nat := fun A =>
  ite (isSingleAxiom A) (single A) (ite (separation.isAxiom A) (sep A) (rep A))

theorem translateTheoryAxiom_correct_in (T view single sep rep : Nat → Nat) :
    (∀ A, isSingleAxiom A = 1 → IsProofOf language T (view A) (single A)) →
    (∀ A, separation.isAxiom A = 1 → IsProofOf language T (view A) (sep A)) →
    (∀ A, replacement.isAxiom A = 1 → IsProofOf language T (view A) (rep A)) →
    ∀ A, isAxiom A = 1 → IsProofOf language T (view A)
      (translateTheoryAxiom single sep rep A) := by
  intro hf hs hr A zf
  rw [translateTheoryAxiom]
  by_cases singleZero : isSingleAxiom A = 0
  · rw [singleZero, ite_zero]
    by_cases sepZero : separation.isAxiom A = 0
    · rw [sepZero, ite_zero]
      rcases axiom_cases A zf with f | s | r
      · exact false_elim (zero_ne_succ 0 (eq_trans (eq_symm singleZero) f))
      · exact false_elim (zero_ne_succ 0 (eq_trans (eq_symm sepZero) s))
      · exact hr A r
    · rw [ite_of_ne_zero _ _ _ sepZero]
      exact hs A (and_right (bool_eq_one _ (separation.isAxiom_bool A)) sepZero)
  · rw [ite_of_ne_zero _ _ _ singleZero]
    exact hf A (and_right (bool_eq_one (isSingleAxiom A) (isSingleAxiom_bool A)) singleZero)

theorem translateTheoryAxiom_correct (view single sep rep : Nat → Nat) :
    (∀ A, isSingleAxiom A = 1 → IsProofOf language isAxiom (view A) (single A)) →
    (∀ A, separation.isAxiom A = 1 → IsProofOf language isAxiom (view A) (sep A)) →
    (∀ A, replacement.isAxiom A = 1 → IsProofOf language isAxiom (view A) (rep A)) →
    ∀ A, isAxiom A = 1 → IsProofOf language isAxiom (view A)
      (translateTheoryAxiom single sep rep A) :=
  translateTheoryAxiom_correct_in isAxiom view single sep rep

/-! ## Proof selection for the single-sentence axioms of ZF -/

/-- Choose from the supplied proofs of extensionality, empty set, pairing, union, power set,
infinity, and foundation, in that order. -/
def translateSingleAxiom : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun ext emp pair union power inf found A =>
    ite (eqb A extensionality.formula) ext
      (ite (eqb A emptySet.formula) emp
        (ite (eqb A pairing.formula) pair
          (ite (eqb A unionSet.formula) union
            (ite (eqb A powerSet.formula) power
              (ite (eqb A infinity.formula) inf found)))))

theorem translateSingleAxiom_eq : ∀ ext emp pair union power inf found A,
    translateSingleAxiom ext emp pair union power inf found A =
      ite (eqb A extensionality.formula) ext
        (ite (eqb A emptySet.formula) emp
          (ite (eqb A pairing.formula) pair
            (ite (eqb A unionSet.formula) union
              (ite (eqb A powerSet.formula) power
                (ite (eqb A infinity.formula) inf found))))) :=
  fun ext emp pair union power inf found A => rfl

theorem translateSingleAxiom_correct_in (T view : Nat → Nat) :
    ∀ ext emp pair union power inf found,
    IsProofOf language T (view extensionality.formula) ext →
    IsProofOf language T (view emptySet.formula) emp →
    IsProofOf language T (view pairing.formula) pair →
    IsProofOf language T (view unionSet.formula) union →
    IsProofOf language T (view powerSet.formula) power →
    IsProofOf language T (view infinity.formula) inf →
    IsProofOf language T (view foundation.formula) found →
    ∀ A, isSingleAxiom A = 1 → IsProofOf language T (view A)
      (translateSingleAxiom ext emp pair union power inf found A) := by
  intro ext emp pair union power inf found hExt hEmp hPair hUnion hPower hInf hFound A hA
  rw [translateSingleAxiom_eq ext emp pair union power inf found A]
  have testExt : extensionality.isAxiom A = eqb A extensionality.formula := rfl
  have testEmp : emptySet.isAxiom A = eqb A emptySet.formula := rfl
  have testPair : pairing.isAxiom A = eqb A pairing.formula := rfl
  have testUnion : unionSet.isAxiom A = eqb A unionSet.formula := rfl
  have testPower : powerSet.isAxiom A = eqb A powerSet.formula := rfl
  have testInf : infinity.isAxiom A = eqb A infinity.formula := rfl
  have testFound : foundation.isAxiom A = eqb A foundation.formula := rfl
  have recognition : isSingleAxiom A = bor (eqb A extensionality.formula)
      (bor (eqb A emptySet.formula) (bor (eqb A pairing.formula) (bor (eqb A unionSet.formula)
        (bor (eqb A powerSet.formula) (bor (eqb A infinity.formula)
          (bor (eqb A foundation.formula) 0)))))) := by
    rw [isSingleAxiom_eq A, testExt, testEmp, testPair, testUnion, testPower, testInf, testFound]
  rw [recognition] at hA
  have lookup : ∀ B p, ¬ eqb A B = 0 → IsProofOf language T (view B) p →
      IsProofOf language T (view A) p := by
    intro B p nonzero proof
    have equal := and_left (decidedBy_eqb A B) nonzero
    rw [equal]
    exact proof
  by_cases h₁ : eqb A extensionality.formula = 0
  · rw [h₁, ite_zero]
    by_cases h₂ : eqb A emptySet.formula = 0
    · rw [h₂, ite_zero]
      by_cases h₃ : eqb A pairing.formula = 0
      · rw [h₃, ite_zero]
        by_cases h₄ : eqb A unionSet.formula = 0
        · rw [h₄, ite_zero]
          by_cases h₅ : eqb A powerSet.formula = 0
          · rw [h₅, ite_zero]
            by_cases h₆ : eqb A infinity.formula = 0
            · rw [h₆, ite_zero]
              have last : ¬ eqb A foundation.formula = 0 := by
                intro h₇
                rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇] at hA
                exact zero_ne_succ 0 hA
              exact lookup foundation.formula found last hFound
            · rw [ite_of_ne_zero _ _ _ h₆]
              exact lookup infinity.formula inf h₆ hInf
          · rw [ite_of_ne_zero _ _ _ h₅]
            exact lookup powerSet.formula power h₅ hPower
        · rw [ite_of_ne_zero _ _ _ h₄]
          exact lookup unionSet.formula union h₄ hUnion
      · rw [ite_of_ne_zero _ _ _ h₃]
        exact lookup pairing.formula pair h₃ hPair
    · rw [ite_of_ne_zero _ _ _ h₂]
      exact lookup emptySet.formula emp h₂ hEmp
  · rw [ite_of_ne_zero _ _ _ h₁]
    exact lookup extensionality.formula ext h₁ hExt

theorem translateSingleAxiom_correct (view : Nat → Nat) : ∀ ext emp pair union power inf found,
    IsProofOf language isAxiom (view extensionality.formula) ext →
    IsProofOf language isAxiom (view emptySet.formula) emp →
    IsProofOf language isAxiom (view pairing.formula) pair →
    IsProofOf language isAxiom (view unionSet.formula) union →
    IsProofOf language isAxiom (view powerSet.formula) power →
    IsProofOf language isAxiom (view infinity.formula) inf →
    IsProofOf language isAxiom (view foundation.formula) found →
    ∀ A, isSingleAxiom A = 1 → IsProofOf language isAxiom (view A)
      (translateSingleAxiom ext emp pair union power inf found A) :=
  translateSingleAxiom_correct_in isAxiom view

/-- Seven individual ZF derivations suffice to choose proof codes for every single-sentence
axiom. -/
theorem exists_translateSingleAxiom (view : Nat → Nat) :
    Provable language isAxiom (view extensionality.formula) →
    Provable language isAxiom (view emptySet.formula) →
    Provable language isAxiom (view pairing.formula) →
    Provable language isAxiom (view unionSet.formula) →
    Provable language isAxiom (view powerSet.formula) →
    Provable language isAxiom (view infinity.formula) →
    Provable language isAxiom (view foundation.formula) →
    ∃ ext emp pair union power inf found,
      ∀ A, isSingleAxiom A = 1 → IsProofOf language isAxiom (view A)
        (translateSingleAxiom ext emp pair union power inf found A) := by
  rintro ⟨ext, he⟩ ⟨emp, hm⟩ ⟨pair, hp⟩ ⟨union, hu⟩ ⟨power, hw⟩ ⟨inf, hi⟩ ⟨found, hf⟩
  exact ⟨ext, emp, pair, union, power, inf, found,
    translateSingleAxiom_correct view ext emp pair union power inf found he hm hp hu hw hi hf⟩

/-! ## Relativizing ZF derivations -/

/-- Translate a ZF axiom using proofs for the single-sentence axioms and for each schema predicate.
The schema proofs also cover the universal closures recognized by ZF. -/
def relativizeAxiom (T single sep rep : Nat → Nat) : Nat → Nat → Nat := fun C =>
  translateTheoryAxiom single (separation.closeProof T sep C) (replacement.closeProof T rep C)

theorem relativizeAxiom_correct (T single sep rep : Nat → Nat) : ∀ C,
    Formula.bound language C ≤ 1 →
    (∀ A, isSingleAxiom A = 1 → IsProofOf language T (guardedFormula C A) (single A)) →
    (∀ q, IsProofOf language T (guardedFormula C (separation.formula q)) (sep q)) →
    (∀ q, IsProofOf language T (guardedFormula C (replacement.formula q)) (rep q)) →
    ∀ A, isAxiom A = 1 → IsProofOf language T (guardedFormula C A)
      (relativizeAxiom T single sep rep C A) := by
  intro C bound hf hs hr
  exact translateTheoryAxiom_correct_in T (guardedFormula C) single
    (separation.closeProof T sep C) (replacement.closeProof T rep C) hf
    (separation.closeProof_correct T sep C bound hs)
    (replacement.closeProof_correct T rep C bound hr)

/-- Relativize a ZF proof to the class C in the target theory T. The number inhabited
codes a T-proof of ∃ x, C(x). Open conclusions get one class premise per free variable slot. -/
def relativizeProof (T single sep rep : Nat → Nat) : Nat → Nat → Nat → Nat := fun C =>
  translateProof T (relativizeAxiom T single sep rep C) C

theorem relativizeProof_correct (T single sep rep : Nat → Nat) : ∀ C inhabited,
    Formula.bound language C ≤ 1 → IsProofOf language T (Formula.ex C) inhabited →
    (∀ A, isSingleAxiom A = 1 → IsProofOf language T (guardedFormula C A) (single A)) →
    (∀ q, IsProofOf language T (guardedFormula C (separation.formula q)) (sep q)) →
    (∀ q, IsProofOf language T (guardedFormula C (replacement.formula q)) (rep q)) →
    ∀ A p, IsProofOf language isAxiom A p → IsProofOf language T (guardedFormula C A)
      (relativizeProof T single sep rep C inhabited p) := by
  intro C inhabited bound hi hf hs hr
  exact translateProof_correct isAxiom T (relativizeAxiom T single sep rep C) C inhabited bound hi
    (relativizeAxiom_correct T single sep rep C bound hf hs hr)

end ZF

end FOL

end
