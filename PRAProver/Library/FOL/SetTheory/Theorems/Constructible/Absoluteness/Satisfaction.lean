module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Arithmetic

/-!
# Absoluteness of internal syntax and truth-set equations in L

This module defines the `L`-relativized formulas for internal syntax constructors, truth-set
clauses, evaluation histories, and definable subsets, verifies that they match syntactic
relativization, and proves in ZF that each constructor relation and single-step truth-set
equation is absolute for constructible sets.
-/

pra

/-!
## Formula codes and truth-set entries inside L

These equations compute the relativizations of the numerical formula constructors and of the
lookup of a truth set by formula code and assignment length.
-/

namespace FOL.SetTheory

open Formula RelativizedFormulas

fol_def mulAddCodeInL over SetTheory (k j : Nat) : term → term → formula := fun p e =>
  ∃ᴸ stride tag n, natNumInL k stride ∧ natNumInL j tag ∧ natMulInL stride p n ∧ natAddInL n tag e

theorem mulAddCode_terms : ∀ k j p e,
    relativize guard (mulAddCode k j p e) = mulAddCodeInL k j p e := by
  intro k j p e
  relativize_definition

fol_def formulaNodeCodeInL over SetTheory (j : Nat) : term → term → formula := fun p e =>
  ∃ᴸ n, mulAddCodeInL 6 j p n ∧ successorInL n e

theorem formulaNodeCode_terms : ∀ j p e,
    relativize guard (formulaNodeCode j p e) = formulaNodeCodeInL j p e := by
  intro j p e
  relativize_definition

fol_def verumCodeInL over SetTheory : term → formula := fun e => natNumInL 1 e

theorem verumCode_terms : ∀ e,
    relativize guard (verumCode e) = verumCodeInL e := by
  intro e
  relativize_definition

fol_def atomCodeInL over SetTheory (j : Nat) : term → term → term → formula := fun i l e =>
  ∃ᴸ p q, natPairInL i l p ∧ mulAddCodeInL 2 j p q ∧ formulaNodeCodeInL 1 q e

theorem atomCode_terms : ∀ j i l e,
    relativize guard (atomCode j i l e) = atomCodeInL j i l e := by
  intro j i l e
  relativize_definition

fol_def equalCodeInL over SetTheory : term → term → term → formula :=
  fun i j e => atomCodeInL 0 i j e

theorem equalCode_terms : ∀ i j e,
    relativize guard (equalCode i j e) = equalCodeInL i j e := by
  intro i j e
  relativize_definition

fol_def memCodeInL over SetTheory : term → term → term → formula := fun i j e => atomCodeInL 1 i j e

theorem memCode_terms : ∀ i j e,
    relativize guard (memCode i j e) = memCodeInL i j e := by
  intro i j e
  relativize_definition

fol_def binaryCodeInL over SetTheory (j : Nat) : term → term → term → formula := fun p q e =>
  ∃ᴸ r, natPairInL p q r ∧ formulaNodeCodeInL j r e

theorem binaryCode_terms : ∀ j p q e,
    relativize guard (binaryCode j p q e) = binaryCodeInL j p q e := by
  intro j p q e
  relativize_definition

fol_def impCodeInL over SetTheory : term → term → term → formula :=
  fun p q e => binaryCodeInL 2 p q e

theorem impCode_terms : ∀ p q e,
    relativize guard (impCode p q e) = impCodeInL p q e := by
  intro p q e
  relativize_definition

fol_def conjCodeInL over SetTheory : term → term → term → formula :=
  fun p q e => binaryCodeInL 3 p q e

theorem conjCode_terms : ∀ p q e,
    relativize guard (conjCode p q e) = conjCodeInL p q e := by
  intro p q e
  relativize_definition

fol_def disjCodeInL over SetTheory : term → term → term → formula :=
  fun p q e => binaryCodeInL 4 p q e

theorem disjCode_terms : ∀ p q e,
    relativize guard (disjCode p q e) = disjCodeInL p q e := by
  intro p q e
  relativize_definition

fol_def allCodeInL over SetTheory : term → term → formula := fun p e => formulaNodeCodeInL 5 p e

theorem allCode_terms : ∀ p e,
    relativize guard (allCode p e) = allCodeInL p e := by
  intro p e
  relativize_definition

fol_def exCodeInL over SetTheory : term → term → formula := fun p e => formulaNodeCodeInL 6 p e

theorem exCode_terms : ∀ p e,
    relativize guard (exCode p e) = exCodeInL p e := by
  intro p e
  relativize_definition

fol_def extensionEntryInL over SetTheory : term → term → term → term → formula := fun h n e r =>
  ∃ᴸ p, orderedPairInL n e p ∧ valueAtInL h p r

theorem extensionEntry_terms : ∀ h n e r,
    relativize guard (extensionEntry h n e r) = extensionEntryInL h n e r := by
  intro h n e r
  relativize_definition

fol_def equalEntriesInL over SetTheory : term → term → term → formula := fun s i j =>
  ∃ᴸ x, valueAtInL s i x ∧ valueAtInL s j x

theorem equalEntries_terms : ∀ s i j,
    relativize guard (equalEntries s i j) = equalEntriesInL s i j := by
  intro s i j
  relativize_definition

fol_def memberEntriesInL over SetTheory : term → term → term → formula := fun s i j =>
  ∃ᴸ x y, valueAtInL s i x ∧ valueAtInL s j y ∧ x ∈ y

theorem memberEntries_terms : ∀ s i j,
    relativize guard (memberEntries s i j) = memberEntriesInL s i j := by
  intro s i j
  relativize_definition

/-!
## Set-sized satisfaction interpreted in L

The formulas restrict the quantifiers in the truth-set rules, evaluation histories and
definable subsets to constructible sets.
-/

fol_def extensionRuleInL over SetTheory : term → term → term → term → term → formula :=
  fun a h n e r =>
  natZeroInL e ∧ emptyInL r ∨
  (verumCodeInL e ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s) ∨
  (∃ᴸ i j, equalCodeInL i j e ∧ i ∈ n ∧ j ∈ n ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ equalEntriesInL s i j) ∨
  (∃ᴸ i j, memCodeInL i j e ∧ i ∈ n ∧ j ∈ n ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ memberEntriesInL s i j) ∨
  (∃ᴸ p q u v, impCodeInL p q e ∧ extensionEntryInL h n p u ∧
    extensionEntryInL h n q v ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u → s ∈ v)) ∨
  (∃ᴸ p q u v, conjCodeInL p q e ∧ extensionEntryInL h n p u ∧ extensionEntryInL h n q v ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u ∧ s ∈ v)) ∨
  (∃ᴸ p q u v, disjCodeInL p q e ∧ extensionEntryInL h n p u ∧ extensionEntryInL h n q v ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u ∨ s ∈ v)) ∨
  (∃ᴸ p m u, allCodeInL p e ∧ successorInL n m ∧ extensionEntryInL h m p u ∧
    ∀ᴸ s, s ∈ r ↔
      assignmentInL a n s ∧ ∀ᴸ x t, x ∈ a → prependAssignmentInL s x t →
        assignmentInL a m t → t ∈ u) ∨
  ∃ᴸ p m u, exCodeInL p e ∧ successorInL n m ∧ extensionEntryInL h m p u ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧
      ∃ᴸ x t, x ∈ a ∧ prependAssignmentInL s x t ∧ assignmentInL a m t ∧ t ∈ u

fol_def formulaExtensionInL over SetTheory : term → term → term → term → formula := fun a n e r =>
  ∃ᴸ h, extensionEntryInL h n e r ∧ ∀ᴸ m p u, extensionEntryInL h m p u →
    finiteOrdinalInL m ∧ extensionRuleInL a h m p u

fol_def definableSubsetInL over SetTheory : term → term → formula := fun a b =>
  ∃ᴸ m p n e r, finiteOrdinalInL m ∧ assignmentInL a m p ∧ successorInL m n ∧
    finiteOrdinalInL e ∧ formulaExtensionInL a n e r ∧ ∀ᴸ x, x ∈ b ↔ x ∈ a ∧ ∃ᴸ s,
    prependAssignmentInL p x s ∧ s ∈ r

fol_def definablePowersetInL over SetTheory : term → term → formula := fun a d =>
  ∀ᴸ b, b ∈ d ↔ definableSubsetInL a b

/-!
## Evaluation and definability inside L

The relativized operations produce truth sets in L. Their sections describe the subsets
defined by fixing a parameter assignment.
-/

fol_def emptyEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  emptyInL e → formulaExtensionInL a n e e

fol_def verumEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  verumCodeInL e → ∃ᴸ r, formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s

fol_def equalEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ i j, equalCodeInL i j e → i ∈ n → j ∈ n →
    ∃ᴸ r, formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔
      assignmentInL a n s ∧ equalEntriesInL s i j

fol_def memberEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ i j, memCodeInL i j e → i ∈ n → j ∈ n →
    ∃ᴸ r, formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧
      memberEntriesInL s i j

fol_def impEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ p q u v, impCodeInL p q e → formulaExtensionInL a n p u →
    formulaExtensionInL a n q v → ∃ᴸ r, formulaExtensionInL a n e r ∧
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u → s ∈ v)

fol_def conjEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ p q u v, conjCodeInL p q e → formulaExtensionInL a n p u → formulaExtensionInL a n q v → ∃ᴸ r,
    formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u ∧ s ∈ v)

fol_def disjEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ p q u v, disjCodeInL p q e → formulaExtensionInL a n p u → formulaExtensionInL a n q v → ∃ᴸ r,
    formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u ∨ s ∈ v)

fol_def allEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ p m u, allCodeInL p e → successorInL n m → formulaExtensionInL a m p u →
    ∃ᴸ r, formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧
      ∀ᴸ x t, x ∈ a → prependAssignmentInL s x t → assignmentInL a m t → t ∈ u

fol_def exEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ p m u, exCodeInL p e → successorInL n m → formulaExtensionInL a m p u → ∃ᴸ r,
    formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ ∃ᴸ x t, x ∈ a ∧
    prependAssignmentInL s x t ∧ assignmentInL a m t ∧ t ∈ u

fol_def evaluationOperationsAtInL over SetTheory : term → formula := fun a =>
  ∀ᴸ n e, finiteOrdinalInL n → emptyEvaluationInL a n e ∧ verumEvaluationInL a n e ∧
    equalEvaluationInL a n e ∧ memberEvaluationInL a n e ∧ impEvaluationInL a n e ∧
    conjEvaluationInL a n e ∧ disjEvaluationInL a n e ∧
    allEvaluationInL a n e ∧ exEvaluationInL a n e

fol_def evaluationOperationsInL over SetTheory : formula :=
  ∀ᴸ a, evaluationOperationsAtInL a

fol_def sectionExistsAtInL over SetTheory : term → formula := fun a =>
  ∀ᴸ p r, ∃ᴸ b, ∀ᴸ x, x ∈ b ↔ x ∈ a ∧ ∃ᴸ s, prependAssignmentInL p x s ∧ s ∈ r

fol_def sectionExistenceInL over SetTheory : formula :=
  ∀ᴸ a, sectionExistsAtInL a

/-- Truth sets for constructible domains belong to L and have evaluation histories there. -/
fol_def evaluationCorrectInL over SetTheory : formula :=
  ∀ a n e r, L(a) → formulaExtension a n e r → L(r) ∧ formulaExtensionInL a n e r

/-- Each definable powerset computed inside L has exactly the ambient definable subsets. -/
fol_def definablePowersetCorrectInL over SetTheory : formula :=
  ∀ a b, L(a) → L(b) → definablePowersetInL a b → definablePowerset a b

end FOL.SetTheory

/-!
## Relativizing evaluation histories and closed sentences

- `evaluationOperations_terms` and `sectionExistence_terms` identify `evaluationOperationsInL`
  and `sectionExistenceInL` with `relativize guard (...)` applied to the ambient sentences.
- `closed_evaluationOperations` and `closed_sectionExistence` verify that total evaluation and
  section existence are closed sentences.
-/

namespace FOL.SetTheory

open RelativizedFormulas

theorem extensionRule_terms : ∀ a h n e r,
    relativize guard (extensionRule a h n e r) = extensionRuleInL a h n e r := by
  intro a h n e r
  relativize_definition

theorem formulaExtension_terms : ∀ a n e r,
    relativize guard (formulaExtension a n e r) = formulaExtensionInL a n e r := by
  intro a n e r
  relativize_definition

theorem definableSubset_terms : ∀ a b,
    relativize guard (definableSubset a b) = definableSubsetInL a b := by
  intro a b
  relativize_definition

theorem definablePowerset_terms : ∀ a d,
    relativize guard (definablePowerset a d) = definablePowersetInL a d := by
  intro a d
  relativize_definition

theorem emptyEvaluation_terms : ∀ a n e,
    relativize guard (emptyEvaluation a n e) = emptyEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem verumEvaluation_terms : ∀ a n e,
    relativize guard (verumEvaluation a n e) = verumEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem equalEvaluation_terms : ∀ a n e,
    relativize guard (equalEvaluation a n e) = equalEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem memberEvaluation_terms : ∀ a n e,
    relativize guard (memberEvaluation a n e) = memberEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem impEvaluation_terms : ∀ a n e,
    relativize guard (impEvaluation a n e) = impEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem conjEvaluation_terms : ∀ a n e,
    relativize guard (conjEvaluation a n e) = conjEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem disjEvaluation_terms : ∀ a n e,
    relativize guard (disjEvaluation a n e) = disjEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem allEvaluation_terms : ∀ a n e,
    relativize guard (allEvaluation a n e) = allEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem exEvaluation_terms : ∀ a n e,
    relativize guard (exEvaluation a n e) = exEvaluationInL a n e := by
  intro a n e
  relativize_definition

theorem evaluationOperationsAt_terms : ∀ a,
    relativize guard (evaluationOperationsAt a) = evaluationOperationsAtInL a := by
  intro a
  relativize_definition

theorem evaluationOperations_terms :
    relativize guard evaluationOperations = evaluationOperationsInL := by
  relativize_definition

theorem sectionExistsAt_terms : ∀ a,
    relativize guard (sectionExistsAt a) = sectionExistsAtInL a := by
  intro a
  relativize_definition

theorem sectionExistence_terms : relativize guard sectionExistence = sectionExistenceInL := by
  relativize_definition

theorem closed_all_of_subst_zero : ∀ A,
    Formula.subst (fun i => Term.var language 0) language A = A →
    Formula.Closed language (Formula.all A) := by
  intro A fixed
  have bounded := bound_subst_var_zero_le A
  rw [fixed] at bounded
  change Formula.bound language (Formula.all A) = 0
  rw [Formula.bound_all language]
  have eq : Formula.bound language A - 1 = 0 := bounded
  rw [sub_succ, sub_zero] at eq
  exact eq

theorem closed_evaluationOperations : Formula.Closed language evaluationOperations := by
  let v := Term.var language 0
  let f := fun i => v
  change Formula.Closed language (Formula.all (evaluationOperationsAt v))
  apply closed_all_of_subst_zero
  rw [evaluationOperationsAt.subst f v, Term.subst_var f language 0]

theorem closed_sectionExistence : Formula.Closed language sectionExistence := by
  let v := Term.var language 0
  let f := fun i => v
  change Formula.Closed language (Formula.all (sectionExistsAt v))
  apply closed_all_of_subst_zero
  rw [sectionExistsAt.subst f v, Term.subst_var f language 0]

end FOL.SetTheory

/-!
## Absoluteness of truth-set equations

`ZF.equalTruthSet_iff_in_L`, `ZF.memTruthSet_iff_in_L`, `ZF.impTruthSet_iff_in_L`, and
`ZF.allTruthSet_iff_in_L` prove absoluteness of the truth-set equations on a constructible
domain `a` because assignments over `a` already belong to `L`.
-/

namespace FOL.ZF

open SetTheory

fol_theorem assignment_iff_in_L_forall : ZF ⊢ ∀ a n s, L(a) → L(n) → L(s) →
    (assignment a n s ↔ assignmentInL a n s) := by
  phave reversed : ∀ s n a, L(a) → L(n) → L(s) →
      (assignment a n s ↔ assignmentInL a n s)
  · pintro s n a
    pexact assignment_iff_in_L
  pintro a n s
  pexact reversed(s, n, a)

/-- A truth-set equation agrees in L when its row test agrees on constructible rows. -/
fol_theorem truthSet_iff_in_L (P Q : formula of 1) : ZF ⊢ ∀ a n r,
    L(a) → finiteOrdinal n → L(r) → (∀ s, L(s) → (P(s) ↔ Q(s))) →
    (∀ s, s ∈ r ↔ assignment a n s ∧ P(s) ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ Q(s)) := by
  pintro a n r la finite lr agree
  phave ln : L(n) := ordinal_constructible(n)[and_left[finite]]
  phave rows : ∀ s, L(s) → (assignment a n s ∧ P(s) ↔ assignmentInL a n s ∧ Q(s))
  · pintro s ls
    phave assignIff := assignment_iff_in_L_forall(a, n, s)[la, ln, ls]
    phave tests := agree(s)[ls]
    pconstructor
    · pintro ⟨row, test⟩
      pexact ⟨and_left[assignIff, row], and_left[tests, test]⟩
    · pintro ⟨row, test⟩
      pexact ⟨and_right[assignIff, row], and_right[tests, test]⟩
  pconstructor
  · pintro external s ls
    pconstructor
    · pintro member
      pexact and_left[rows(s)[ls], and_left[external(s), member]]
    · pintro data
      pexact and_right[external(s), and_right[rows(s)[ls], data]]
  · pintro internal s
    pconstructor
    · pintro member
      phave ls := transitive_L(r, s)[lr, member]
      pexact and_right[rows(s)[ls], and_left[internal(s)[ls], member]]
    · pintro both
      phave ls := assignment_constructible(a, n, s)[la, finite, and_left[both]]
      pexact and_right[internal(s)[ls], and_left[rows(s)[ls], both]]

/-- Equality of two entries of a constructible assignment agrees with its guarded lookup test. -/
fol_theorem equalEntries_iff_in_L : ZF ⊢ ∀ s i j, L(s) → L(i) → L(j) →
    (equalEntries s i j ↔ equalEntriesInL s i j) := by
  pintro s i j ls li lj
  pconstructor
  · pintro ⟨x, first, second⟩ denied
    phave lx := valueAt_output_in_L(s, i, x)[ls, first]
    papply denied(x)[lx]
    pexact ⟨and_left[valueAt_iff_in_L_forall(s, i, x)[ls, li, lx], first],
        and_left[valueAt_iff_in_L_forall(s, j, x)[ls, lj, lx], second]⟩
  · pintro entries denied
    papply entries
    pintro x lx ⟨first, second⟩
    papply denied(x)
    pexact ⟨and_right[valueAt_iff_in_L_forall(s, i, x)[ls, li, lx], first],
        and_right[valueAt_iff_in_L_forall(s, j, x)[ls, lj, lx], second]⟩

/-- Membership of two entries of a constructible assignment agrees with its guarded lookup test. -/
fol_theorem memberEntries_iff_in_L : ZF ⊢ ∀ s i j, L(s) → L(i) → L(j) →
    (memberEntries s i j ↔ memberEntriesInL s i j) := by
  pintro s i j ls li lj
  pconstructor
  · pintro ⟨x, y, first, second, member⟩ deniedX
    phave lx := valueAt_output_in_L(s, i, x)[ls, first]
    phave ly := valueAt_output_in_L(s, j, y)[ls, second]
    papply deniedX(x)[lx]
    pintro deniedY
    papply deniedY(y)[ly]
    pexact ⟨and_left[valueAt_iff_in_L_forall(s, i, x)[ls, li, lx], first],
        and_left[valueAt_iff_in_L_forall(s, j, y)[ls, lj, ly], second], member⟩
  · pintro entries denied
    papply entries
    pintro x lx foundY
    papply foundY
    pintro y ly ⟨first, second, member⟩
    papply denied(x)
    pexact ⟨y, and_right[valueAt_iff_in_L_forall(s, i, x)[ls, li, lx], first],
        and_right[valueAt_iff_in_L_forall(s, j, y)[ls, lj, ly], second], member⟩

fol_theorem prependAssignment_iff_in_L_forall : ZF ⊢
    ∀ s x t, L(s) → L(x) → L(t) →
      (prependAssignment s x t ↔ prependAssignmentInL s x t) := by
  phave reversed : ∀ t x s, L(s) → L(x) → L(t) →
      (prependAssignment s x t ↔ prependAssignmentInL s x t)
  · pintro t x s
    pexact prependAssignment_iff_in_L
  pintro s x t
  pexact reversed(t, x, s)

/-- The universal formula tests the same extended rows inside and outside L. -/
fol_theorem allRowTest_iff_in_L : ZF ⊢ ∀ a m s u, L(a) → finiteOrdinal m → L(s) →
    ((∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u) ↔
      ∀ᴸ x t, x ∈ a → prependAssignmentInL s x t →
        assignmentInL a m t → t ∈ u) := by
  pintro a m s u la finite ls
  phave lm : L(m) := ordinal_constructible(m)[and_left[finite]]
  pconstructor
  · pintro test x lx t lt hx prepend assign
    pexact test(x, t)[hx, and_right[prependAssignment_iff_in_L_forall(s, x, t)[ls, lx, lt],
        prepend],
        and_right[assignment_iff_in_L_forall(a, m, t)[la, lm, lt], assign]]
  · pintro test x t hx prepend assign
    phave lx := transitive_L(a, x)[la, hx]
    phave lt := assignment_constructible(a, m, t)[la, finite, assign]
    phave internalPrepend := and_left[prependAssignment_iff_in_L_forall(s, x, t)[ls, lx, lt],
        prepend]
    phave internalAssign := and_left[assignment_iff_in_L_forall(a, m, t)[la, lm, lt], assign]
    pexact test(x)[lx](t)[lt][hx, internalPrepend, internalAssign]

fol_theorem equalTruthSet_iff_in_L : ZF ⊢ ∀ a n r i j,
    L(a) → finiteOrdinal n → L(r) → L(i) → L(j) →
    (∀ s, s ∈ r ↔ assignment a n s ∧ equalEntries s i j ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ equalEntriesInL s i j) := by
  pintro a n r i j la finite lr li lj
  papply (truthSet_iff_in_L (fun s => (equalEntries s i j))
    (fun s => (equalEntriesInL s i j)))(a, n, r)[la, finite, lr]
  pintro s ls
  pexact equalEntries_iff_in_L(s, i, j)[ls, li, lj]

fol_theorem memTruthSet_iff_in_L : ZF ⊢ ∀ a n r i j,
    L(a) → finiteOrdinal n → L(r) → L(i) → L(j) →
    (∀ s, s ∈ r ↔ assignment a n s ∧ memberEntries s i j ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ memberEntriesInL s i j) := by
  pintro a n r i j la finite lr li lj
  papply (truthSet_iff_in_L (fun s => (memberEntries s i j))
    (fun s => (memberEntriesInL s i j)))(a, n, r)[la, finite, lr]
  pintro s ls
  pexact memberEntries_iff_in_L(s, i, j)[ls, li, lj]

fol_theorem impTruthSet_iff_in_L : ZF ⊢ ∀ a n r u v, L(a) → finiteOrdinal n → L(r) →
    (∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u → s ∈ v) ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u → s ∈ v)) := by
  pintro a n r u v la finite lr
  papply (truthSet_iff_in_L (fun s => s ∈ u → s ∈ v)
    (fun s => s ∈ u → s ∈ v))(a, n, r)[la, finite, lr]
  pintro s ls
  pconstructor
  all_goals
    pintro implication
    pexact implication

fol_theorem allTruthSet_iff_in_L : ZF ⊢ ∀ a n r m u,
    L(a) → finiteOrdinal n → L(r) → finiteOrdinal m →
    (∀ s, s ∈ r ↔ assignment a n s ∧
        (∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u) ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧
        ∀ᴸ x t, x ∈ a → prependAssignmentInL s x t →
          assignmentInL a m t → t ∈ u) := by
  pintro a n r m u la finite lr nextFinite
  papply (truthSet_iff_in_L
    (fun s => ∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u)
    (fun s => ∀ᴸ x t, x ∈ a → prependAssignmentInL s x t →
      assignmentInL a m t → t ∈ u))(a, n, r)[la, finite, lr]
  pintro s ls
  pexact allRowTest_iff_in_L(a, m, s, u)[la, nextFinite, ls]

fol_theorem conjTruthSet_iff_in_L : ZF ⊢ ∀ a n r u v, L(a) → finiteOrdinal n → L(r) →
    (∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∧ s ∈ v) ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u ∧ s ∈ v)) := by
  pintro a n r u v la finite lr
  papply (truthSet_iff_in_L (fun s => s ∈ u ∧ s ∈ v)
    (fun s => s ∈ u ∧ s ∈ v))(a, n, r)[la, finite, lr]
  pintro s ls
  pconstructor
  all_goals
    pintro implication
    pexact implication

fol_theorem disjTruthSet_iff_in_L : ZF ⊢ ∀ a n r u v, L(a) → finiteOrdinal n → L(r) →
    (∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∨ s ∈ v) ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u ∨ s ∈ v)) := by
  pintro a n r u v la finite lr
  papply (truthSet_iff_in_L (fun s => s ∈ u ∨ s ∈ v)
    (fun s => s ∈ u ∨ s ∈ v))(a, n, r)[la, finite, lr]
  pintro s ls
  pconstructor
  all_goals
    pintro implication
    pexact implication

fol_theorem exRowTest_iff_in_L : ZF ⊢ ∀ a m s u, L(a) → finiteOrdinal m → L(s) →
    ((∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u) ↔
      ∃ᴸ x t, x ∈ a ∧ prependAssignmentInL s x t ∧ assignmentInL a m t ∧ t ∈ u) := by
  pintro a m s u la finite ls
  phave lm := ordinal_constructible(m)[and_left[finite]]
  pconstructor
  · pintro ⟨x, t, hx, prep, row, ht⟩ denied
    phave lx := transitive_L(a, x)[la, hx]
    phave lt := assignment_constructible(a, m, t)[la, finite, row]
    papply denied(x)[lx]
    pintro deniedT
    papply deniedT(t)[lt]
    pexact ⟨hx, and_left[prependAssignment_iff_in_L_forall(s, x, t)[ls, lx, lt], prep],
        and_left[assignment_iff_in_L_forall(a, m, t)[la, lm, lt], row], ht⟩
  · pintro found denied
    papply found
    pintro x lx foundT
    papply foundT
    pintro t lt ⟨hx, prep, row, ht⟩
    papply denied(x)
    pexact ⟨t, hx, and_right[prependAssignment_iff_in_L_forall(s, x, t)[ls, lx, lt], prep],
        and_right[assignment_iff_in_L_forall(a, m, t)[la, lm, lt], row], ht⟩

fol_theorem exTruthSet_iff_in_L : ZF ⊢ ∀ a n r m u,
    L(a) → finiteOrdinal n → L(r) → finiteOrdinal m →
    (∀ s, s ∈ r ↔ assignment a n s ∧
        (∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u) ↔
      ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧
        ∃ᴸ x t, x ∈ a ∧ prependAssignmentInL s x t ∧
          assignmentInL a m t ∧ t ∈ u) := by
  pintro a n r m u la finite lr nextFinite
  papply (truthSet_iff_in_L
    (fun s => ∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u)
    (fun s => ∃ᴸ x t, x ∈ a ∧ prependAssignmentInL s x t ∧
      assignmentInL a m t ∧ t ∈ u))(a, n, r)[la, finite, lr]
  pintro s ls
  pexact exRowTest_iff_in_L(a, m, s, u)[la, nextFinite, ls]

fol_theorem verumTruthSet_iff_in_L : ZF ⊢ ∀ a n r, L(a) → finiteOrdinal n → L(r) →
    ((∀ s, s ∈ r ↔ assignment a n s) ↔ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s) := by
  pintro a n r la finite lr
  phave ln := ordinal_constructible(n)[and_left[finite]]
  pconstructor
  · pintro truth s ls
    pconstructor
    · pintro hs
      pexact and_left[assignment_iff_in_L_forall(a, n, s)[la, ln, ls], and_left[truth(s), hs]]
    · pintro row
      pexact and_right[truth(s), and_right[assignment_iff_in_L_forall(a, n, s)[la, ln, ls], row]]
  · pintro truth s
    pconstructor
    · pintro hs
      phave ls := transitive_L(r, s)[lr, hs]
      pexact and_right[assignment_iff_in_L_forall(a, n, s)[la, ln, ls], and_left[truth(s)[ls], hs]]
    · pintro row
      phave ls := assignment_constructible(a, n, s)[la, finite, row]
      pexact and_right[truth(s)[ls], and_left[assignment_iff_in_L_forall(a, n, s)[la, ln, ls], row]]

end FOL.ZF

/-!
## Absoluteness of formula constructors and history entries

`ZF.equalCode_iff_in_L`, `ZF.memCode_iff_in_L`, `ZF.impCode_iff_in_L`, `ZF.allCode_iff_in_L`,
and `ZF.extensionEntry_iff_in_L` prove absoluteness of the syntax constructors and history
lookups.
-/

namespace FOL.ZF

open SetTheory

fol_theorem natMul_arguments_constructible : ZF ⊢ ∀ a b c, natMul a b c →
    L(a) ∧ L(b) ∧ L(c) := by
  pintro a b c product
  phave finiteC := finiteOrdinal_of_natMul_result(a, b, c)[product]
  pcases product with ⟨finiteA, z, _, finiteB, _⟩
  pexact ⟨ordinal_constructible(a)[and_left[finiteA]], ordinal_constructible(b)[and_left[finiteB]],
      ordinal_constructible(c)[and_left[finiteC]]⟩

fol_theorem natAdd_arguments_constructible : ZF ⊢ ∀ a b c, natAdd a b c →
    L(a) ∧ L(b) ∧ L(c) := by
  pintro a b c sum
  phave finiteA := finiteOrdinal_of_natAdd_left(a, b, c)[sum]
  phave finiteC := finiteOrdinal_of_natAdd_result(a, b, c)[sum]
  pcases sum with ⟨finiteB, _⟩
  pexact ⟨ordinal_constructible(a)[and_left[finiteA]], ordinal_constructible(b)[and_left[finiteB]],
      ordinal_constructible(c)[and_left[finiteC]]⟩

fol_theorem mulAddCode_arguments_constructible (k j : Nat) : ZF ⊢
    ∀ p e, mulAddCode k j p e → L(p) ∧ L(e) := by
  pintro p e ⟨a, t, n, _, _, mul, add⟩
  pcases natMul_arguments_constructible(a, p, n)[mul] with ⟨_, lp, _⟩
  pcases natAdd_arguments_constructible(n, t, e)[add] with ⟨_, _, le⟩
  pexact ⟨lp, le⟩

fol_theorem formulaNodeCode_arguments_constructible (j : Nat) : ZF ⊢
    ∀ p e, formulaNodeCode j p e → L(p) ∧ L(e) := by
  pintro p e code
  phave le := ordinal_constructible(e)[and_left[(finiteOrdinal_of_formulaNodeCode j)(p, e)[code]]]
  pexact ⟨transitive_L(e, p)[le, (formulaNodeCode_child_mem j)(p, e)[code]], le⟩

fol_theorem mulAddCode_iff_in_L (k j : Nat) : ZF ⊢ ∀ p e, L(p) → L(e) →
    (mulAddCode k j p e ↔ mulAddCodeInL k j p e) := by
  pintro p e lp le
  pconstructor
  · pintro ⟨a, t, n, stride, tag, product, sum⟩ denied
    pcases natMul_arguments_constructible(a, p, n)[product] with ⟨la, _, ln⟩
    pcases natAdd_arguments_constructible(n, t, e)[sum] with ⟨_, lt, _⟩
    papply denied(a)[la]
    pintro deniedT
    papply deniedT(t)[lt]
    pintro deniedN
    papply deniedN(n)[ln]
    pexact ⟨and_left[(natNum_iff_in_L k)(a)[la], stride],
        and_left[(natNum_iff_in_L j)(t)[lt], tag],
        and_left[natMul_iff_in_L(a, p, n)[la, lp, ln], product],
        and_left[natAdd_iff_in_L(n, t, e)[ln, lt, le], sum]⟩
  · pintro code denied
    papply code
    pintro a la next
    papply next
    pintro t lt next
    papply next
    pintro n ln ⟨stride, tag, product, sum⟩
    papply denied(a)
    pexact ⟨t, n, and_right[(natNum_iff_in_L k)(a)[la], stride],
        and_right[(natNum_iff_in_L j)(t)[lt], tag],
        and_right[natMul_iff_in_L(a, p, n)[la, lp, ln], product],
        and_right[natAdd_iff_in_L(n, t, e)[ln, lt, le], sum]⟩

fol_theorem formulaNodeCode_iff_in_L (j : Nat) : ZF ⊢ ∀ p e, L(p) → L(e) →
    (formulaNodeCode j p e ↔ formulaNodeCodeInL j p e) := by
  pintro p e lp le
  pconstructor
  · pintro ⟨n, value, next⟩ denied
    phave ln := and_right[(mulAddCode_arguments_constructible 6 j)(p, n)[value]]
    papply denied(n)[ln]
    pexact ⟨and_left[(mulAddCode_iff_in_L 6 j)(p, n)[lp, ln], value],
        and_left[successor_iff_in_L(n, e)[ln, le], next]⟩
  · pintro code denied
    papply code
    pintro n ln ⟨value, next⟩
    papply denied(n)
    pexact ⟨and_right[(mulAddCode_iff_in_L 6 j)(p, n)[lp, ln], value],
        and_right[successor_iff_in_L(n, e)[ln, le], next]⟩

fol_theorem binaryCode_iff_in_L (j : Nat) : ZF ⊢ ∀ p q e, L(p) → L(q) → L(e) →
    (binaryCode j p q e ↔ binaryCodeInL j p q e) := by
  pintro p q e lp lq le
  pconstructor
  · pintro ⟨r, pair, node⟩ denied
    phave lr := and_left[(formulaNodeCode_arguments_constructible j)(r, e)[node]]
    papply denied(r)[lr]
    pexact ⟨and_left[natPair_iff_in_L(p, q, r)[lp, lq, lr], pair],
        and_left[(formulaNodeCode_iff_in_L j)(r, e)[lr, le], node]⟩
  · pintro code denied
    papply code
    pintro r lr ⟨pair, node⟩
    papply denied(r)
    pexact ⟨and_right[natPair_iff_in_L(p, q, r)[lp, lq, lr], pair],
        and_right[(formulaNodeCode_iff_in_L j)(r, e)[lr, le], node]⟩

fol_theorem atomCode_iff_in_L (j : Nat) : ZF ⊢ ∀ i l e, L(i) → L(l) → L(e) →
    (atomCode j i l e ↔ atomCodeInL j i l e) := by
  pintro i l e li ll le
  pconstructor
  · pintro ⟨p, q, pair, tag, node⟩ denied
    pcases (mulAddCode_arguments_constructible 2 j)(p, q)[tag] with ⟨lp, lq⟩
    papply denied(p)[lp]
    pintro deniedQ
    papply deniedQ(q)[lq]
    pexact ⟨and_left[natPair_iff_in_L(i, l, p)[li, ll, lp], pair],
        and_left[(mulAddCode_iff_in_L 2 j)(p, q)[lp, lq], tag],
        and_left[(formulaNodeCode_iff_in_L 1)(q, e)[lq, le], node]⟩
  · pintro code denied
    papply code
    pintro p lp next
    papply next
    pintro q lq ⟨pair, tag, node⟩
    papply denied(p)
    pexact ⟨q, and_right[natPair_iff_in_L(i, l, p)[li, ll, lp], pair],
        and_right[(mulAddCode_iff_in_L 2 j)(p, q)[lp, lq], tag],
        and_right[(formulaNodeCode_iff_in_L 1)(q, e)[lq, le], node]⟩

fol_theorem verumCode_iff_in_L : ZF ⊢ ∀ e, L(e) →
    (verumCode e ↔ verumCodeInL e) := by
  pexact (natNum_iff_in_L 1)

fol_theorem equalCode_iff_in_L : ZF ⊢ ∀ i j e, L(i) → L(j) → L(e) →
    (equalCode i j e ↔ equalCodeInL i j e) := by
  pexact (atomCode_iff_in_L 0)

fol_theorem memCode_iff_in_L : ZF ⊢ ∀ i j e, L(i) → L(j) → L(e) →
    (memCode i j e ↔ memCodeInL i j e) := by
  pexact (atomCode_iff_in_L 1)

fol_theorem impCode_iff_in_L : ZF ⊢ ∀ p q e, L(p) → L(q) → L(e) →
    (impCode p q e ↔ impCodeInL p q e) := by
  pexact (binaryCode_iff_in_L 2)

fol_theorem conjCode_iff_in_L : ZF ⊢ ∀ p q e, L(p) → L(q) → L(e) →
    (conjCode p q e ↔ conjCodeInL p q e) := by
  pexact (binaryCode_iff_in_L 3)

fol_theorem disjCode_iff_in_L : ZF ⊢ ∀ p q e, L(p) → L(q) → L(e) →
    (disjCode p q e ↔ disjCodeInL p q e) := by
  pexact (binaryCode_iff_in_L 4)

fol_theorem allCode_iff_in_L : ZF ⊢ ∀ p e, L(p) → L(e) →
    (allCode p e ↔ allCodeInL p e) := by
  pexact (formulaNodeCode_iff_in_L 5)

fol_theorem exCode_iff_in_L : ZF ⊢ ∀ p e, L(p) → L(e) →
    (exCode p e ↔ exCodeInL p e) := by
  pexact (formulaNodeCode_iff_in_L 6)

fol_theorem extensionEntry_coordinates_in_L : ZF ⊢ ∀ h n e r,
    L(h) → extensionEntry h n e r → L(n) ∧ L(e) ∧ L(r) := by
  pintro h n e r lh ⟨p, pair, lookup⟩
  pcases valueAt_coordinates_in_L(h, p, r)[lh, lookup] with ⟨lp, lr⟩
  pcases orderedPair_coordinates_in_L(n, e, p)[lp, pair] with ⟨ln, le⟩
  pexact ⟨ln, le, lr⟩

/-- The entries of a constructible history are the same inside and outside L. -/
fol_theorem extensionEntry_iff_in_L : ZF ⊢ ∀ h n e r, L(h) → L(n) → L(e) → L(r) →
    (extensionEntry h n e r ↔ extensionEntryInL h n e r) := by
  pintro h n e r lh ln le lr
  pconstructor
  · pintro ⟨p, pair, lookup⟩ denied
    phave lp := and_left[valueAt_coordinates_in_L(h, p, r)[lh, lookup]]
    papply denied(p)[lp]
    pexact ⟨and_left[orderedPair_iff_in_L(n, e, p)[ln, le, lp], pair],
        and_left[valueAt_iff_in_L_forall(h, p, r)[lh, lp, lr], lookup]⟩
  · pintro found denied
    papply found
    pintro p lp ⟨pair, lookup⟩
    papply denied(p)
    pexact ⟨and_right[orderedPair_iff_in_L(n, e, p)[ln, le, lp], pair],
        and_right[valueAt_iff_in_L_forall(h, p, r)[lh, lp, lr], lookup]⟩

end FOL.ZF

end
