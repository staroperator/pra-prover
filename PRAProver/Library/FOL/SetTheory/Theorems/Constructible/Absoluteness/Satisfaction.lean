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

These equations compute the relativizations of the four nonzero formula constructors
(`equalCode_terms`, `memCode_terms`, `impCode_terms`, and `allCode_terms`) and the lookup of
the truth set for a given code and assignment length.
-/

namespace FOL.SetTheory

open Formula RelativizedFormulas

fol_def equalCodeInL over SetTheory : term → term → term → formula := fun i j e =>
  ∃ᴸ p six n, natPairInL i j p ∧ natNumInL 6 six ∧ natMulInL six p n ∧ successorInL n e

theorem equalCode_terms : ∀ i j e,
    relativize guard (equalCode i j e) = equalCodeInL i j e := by
  intro i j e
  relativize_definition

fol_def memCodeInL over SetTheory : term → term → term → formula := fun i j e =>
  ∃ᴸ p six n three k, natPairInL i j p ∧ natNumInL 6 six ∧ natMulInL six p n ∧
    natNumInL 3 three ∧ natAddInL n three k ∧ successorInL k e

theorem memCode_terms : ∀ i j e,
    relativize guard (memCode i j e) = memCodeInL i j e := by
  intro i j e
  relativize_definition

fol_def impCodeInL over SetTheory : term → term → term → formula := fun p q e =>
  ∃ᴸ r three n k, natPairInL p q r ∧ natNumInL 3 three ∧ natMulInL three r n ∧
    successorInL n k ∧ successorInL k e

theorem impCode_terms : ∀ p q e,
    relativize guard (impCode p q e) = impCodeInL p q e := by
  intro p q e
  relativize_definition

fol_def allCodeInL over SetTheory : term → term → formula := fun p e =>
  ∃ᴸ three n, natNumInL 3 three ∧ natMulInL three p n ∧ natAddInL n three e

theorem allCode_terms : ∀ p e,
    relativize guard (allCode p e) = allCodeInL p e := by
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
  (∃ᴸ i j, equalCodeInL i j e ∧ i ∈ n ∧ j ∈ n ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ equalEntriesInL s i j) ∨
  (∃ᴸ i j, memCodeInL i j e ∧ i ∈ n ∧ j ∈ n ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ memberEntriesInL s i j) ∨
  (∃ᴸ p q u v, impCodeInL p q e ∧ extensionEntryInL h n p u ∧
    extensionEntryInL h n q v ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧ (s ∈ u → s ∈ v)) ∨
  ∃ᴸ p m u, allCodeInL p e ∧ successorInL n m ∧ extensionEntryInL h m p u ∧
    ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧
      ∀ᴸ x t, x ∈ a → prependAssignmentInL s x t → assignmentInL a m t → t ∈ u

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

fol_def allEvaluationInL over SetTheory : term → term → term → formula := fun a n e =>
  ∀ᴸ p m u, allCodeInL p e → successorInL n m → formulaExtensionInL a m p u →
    ∃ᴸ r, formulaExtensionInL a n e r ∧ ∀ᴸ s, s ∈ r ↔ assignmentInL a n s ∧
      ∀ᴸ x t, x ∈ a → prependAssignmentInL s x t → assignmentInL a m t → t ∈ u

fol_def evaluationOperationsAtInL over SetTheory : term → formula := fun a =>
  ∀ᴸ n e, finiteOrdinalInL n → emptyEvaluationInL a n e ∧ equalEvaluationInL a n e ∧
    memberEvaluationInL a n e ∧ impEvaluationInL a n e ∧ allEvaluationInL a n e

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

theorem allEvaluation_terms : ∀ a n e,
    relativize guard (allEvaluation a n e) = allEvaluationInL a n e := by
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

/-- The numerical equal constructor agrees on constructible arguments. -/
fol_theorem equalCode_iff_in_L : ZF ⊢ ∀ i j e, L(i) → L(j) → L(e) →
    (equalCode i j e ↔ equalCodeInL i j e) := by
  pintro i j e li lj le
  phave witnesses : ∀ p six n,
      L(p) → L(six) → L(n) →
      (natPair i j p ∧ natNum 6 six ∧ natMul six p n ∧ successor n e ↔
        natPairInL i j p ∧ natNumInL 6 six ∧ natMulInL six p n ∧ successorInL n e)
  · pintro p six n lp lsix ln
    phave pairIff := natPair_iff_in_L(i, j, p)[li, lj, lp]
    phave numberCodeIff := natNum_six_iff_in_L(six)[lsix]
    phave productIff := natMul_iff_in_L(six, p, n)[lsix, lp, ln]
    phave nextIff := successor_iff_in_L(n, e)[ln, le]
    pconstructor
    · pintro ⟨pair, numberCode, product, next⟩
      pexact ⟨and_left[pairIff, pair], and_left[numberCodeIff, numberCode], and_left[productIff,
          product],
          and_left[nextIff, next]⟩
    · pintro ⟨pair, numberCode, product, next⟩
      pexact ⟨and_right[pairIff, pair], and_right[numberCodeIff, numberCode], and_right[productIff,
          product],
          and_right[nextIff, next]⟩
  pconstructor
  · pintro ⟨p, six, n, pair, numberCode, product, next⟩ deniedP
    pcases natMul_arguments_constructible(six, p, n)[product] with ⟨lsix, lp, ln⟩
    papply deniedP(p)[lp]
    pintro deniedSix
    papply deniedSix(six)[lsix]
    pintro deniedN
    papply deniedN(n)[ln]
    pexact and_left[witnesses(p, six, n)[lp, lsix, ln], ⟨pair, numberCode, product, next⟩]
  · pintro code denied
    papply code
    pintro p lp foundSix
    papply foundSix
    pintro six lsix foundN
    papply foundN
    pintro n ln data
    papply denied(p)
    pexact ⟨six, n, and_right[witnesses(p, six, n)[lp, lsix, ln], data]⟩

/-- The numerical mem constructor agrees on constructible arguments. -/
fol_theorem memCode_iff_in_L : ZF ⊢ ∀ i j e, L(i) → L(j) → L(e) →
    (memCode i j e ↔ memCodeInL i j e) := by
  pintro i j e li lj le
  phave witnesses : ∀ p six n three k,
      L(p) → L(six) → L(n) → L(three) → L(k) →
      (natPair i j p ∧ natNum 6 six ∧ natMul six p n ∧ natNum 3 three ∧ natAdd n three k ∧
          successor k e ↔
        natPairInL i j p ∧ natNumInL 6 six ∧ natMulInL six p n ∧ natNumInL 3 three ∧
        natAddInL n three k ∧ successorInL k e)
  · pintro p six n three k lp lsix ln lthree lk
    phave pairIff := natPair_iff_in_L(i, j, p)[li, lj, lp]
    phave sixCodeIff := natNum_six_iff_in_L(six)[lsix]
    phave productIff := natMul_iff_in_L(six, p, n)[lsix, lp, ln]
    phave threeCodeIff := natNum_three_iff_in_L(three)[lthree]
    phave sumIff := natAdd_iff_in_L(n, three, k)[ln, lthree, lk]
    phave nextIff := successor_iff_in_L(k, e)[lk, le]
    pconstructor
    · pintro ⟨pair, sixCode, product, threeCode, sum, next⟩
      pexact ⟨and_left[pairIff, pair], and_left[sixCodeIff, sixCode], and_left[productIff, product],
          and_left[threeCodeIff, threeCode], and_left[sumIff, sum], and_left[nextIff, next]⟩
    · pintro ⟨pair, sixCode, product, threeCode, sum, next⟩
      pexact ⟨and_right[pairIff, pair], and_right[sixCodeIff, sixCode], and_right[productIff,
          product],
          and_right[threeCodeIff, threeCode], and_right[sumIff, sum], and_right[nextIff, next]⟩
  pconstructor
  · pintro ⟨p, six, n, three, k, pair, sixCode, product, threeCode, sum, next⟩ deniedP
    pcases natMul_arguments_constructible(six, p, n)[product] with ⟨lsix, lp, ln⟩
    pcases natAdd_arguments_constructible(n, three, k)[sum] with ⟨_, lthree, lk⟩
    papply deniedP(p)[lp]
    pintro deniedSix
    papply deniedSix(six)[lsix]
    pintro deniedN
    papply deniedN(n)[ln]
    pintro deniedThree
    papply deniedThree(three)[lthree]
    pintro deniedK
    papply deniedK(k)[lk]
    pexact and_left[witnesses(p, six, n, three, k)[lp, lsix, ln, lthree, lk], ⟨pair, sixCode,
        product,
        threeCode, sum, next⟩]
  · pintro code denied
    papply code
    pintro p lp foundSix
    papply foundSix
    pintro six lsix foundN
    papply foundN
    pintro n ln foundThree
    papply foundThree
    pintro three lthree foundK
    papply foundK
    pintro k lk data
    papply denied(p)
    pexact ⟨six, n, three, k, and_right[witnesses(p, six, n, three, k)[lp, lsix, ln, lthree, lk],
        data]⟩

/-- The numerical imp constructor agrees on constructible arguments. -/
fol_theorem impCode_iff_in_L : ZF ⊢ ∀ p q e, L(p) → L(q) → L(e) →
    (impCode p q e ↔ impCodeInL p q e) := by
  pintro p q e lp lq le
  phave witnesses : ∀ r three n k,
      L(r) → L(three) → L(n) → L(k) →
      (natPair p q r ∧ natNum 3 three ∧ natMul three r n ∧ successor n k ∧
      successor k e ↔
        natPairInL p q r ∧ natNumInL 3 three ∧ natMulInL three r n ∧ (successorInL n
            k) ∧ successorInL k e)
  · pintro r three n k lr lthree ln lk
    phave pairIff := natPair_iff_in_L(p, q, r)[lp, lq, lr]
    phave numberCodeIff := natNum_three_iff_in_L(three)[lthree]
    phave productIff := natMul_iff_in_L(three, r, n)[lthree, lr, ln]
    phave firstIff := successor_iff_in_L(n, k)[ln, lk]
    phave secondIff := successor_iff_in_L(k, e)[lk, le]
    pconstructor
    · pintro ⟨pair, numberCode, product, first, second⟩
      pexact ⟨and_left[pairIff, pair], and_left[numberCodeIff, numberCode], and_left[productIff,
          product],
          and_left[firstIff, first], and_left[secondIff, second]⟩
    · pintro ⟨pair, numberCode, product, first, second⟩
      pexact ⟨and_right[pairIff, pair], and_right[numberCodeIff, numberCode], and_right[productIff,
          product],
          and_right[firstIff, first], and_right[secondIff, second]⟩
  pconstructor
  · pintro ⟨r, three, n, k, pair, numberCode, product, first, second⟩ deniedR
    pcases natMul_arguments_constructible(three, r, n)[product] with ⟨lthree, lr, ln⟩
    phave lk := successor_constructible(n, k)[ln, first]
    papply deniedR(r)[lr]
    pintro deniedThree
    papply deniedThree(three)[lthree]
    pintro deniedN
    papply deniedN(n)[ln]
    pintro deniedK
    papply deniedK(k)[lk]
    pexact and_left[witnesses(r, three, n, k)[lr, lthree, ln, lk], ⟨pair, numberCode, product,
        first,
        second⟩]
  · pintro code denied
    papply code
    pintro r lr foundThree
    papply foundThree
    pintro three lthree foundN
    papply foundN
    pintro n ln foundK
    papply foundK
    pintro k lk data
    papply denied(r)
    pexact ⟨three, n, k, and_right[witnesses(r, three, n, k)[lr, lthree, ln, lk], data]⟩

/-- The numerical all constructor agrees on constructible arguments. -/
fol_theorem allCode_iff_in_L : ZF ⊢ ∀ p e, L(p) → L(e) →
    (allCode p e ↔ allCodeInL p e) := by
  pintro p e lp le
  phave witnesses : ∀ three n,
      L(three) → L(n) →
      (natNum 3 three ∧ natMul three p n ∧ natAdd n three e ↔
        natNumInL 3 three ∧ natMulInL three p n ∧ natAddInL n three e)
  · pintro three n lthree ln
    phave numberCodeIff := natNum_three_iff_in_L(three)[lthree]
    phave productIff := natMul_iff_in_L(three, p, n)[lthree, lp, ln]
    phave sumIff := natAdd_iff_in_L(n, three, e)[ln, lthree, le]
    pconstructor
    · pintro ⟨numberCode, product, sum⟩
      pexact ⟨and_left[numberCodeIff, numberCode], and_left[productIff, product], and_left[sumIff,
          sum]⟩
    · pintro ⟨numberCode, product, sum⟩
      pexact ⟨and_right[numberCodeIff, numberCode], and_right[productIff, product],
          and_right[sumIff, sum]⟩
  pconstructor
  · pintro ⟨three, n, numberCode, product, sum⟩ deniedThree
    pcases natMul_arguments_constructible(three, p, n)[product] with ⟨lthree, _, ln⟩
    papply deniedThree(three)[lthree]
    pintro deniedN
    papply deniedN(n)[ln]
    pexact and_left[witnesses(three, n)[lthree, ln], ⟨numberCode, product, sum⟩]
  · pintro code denied
    papply code
    pintro three lthree foundN
    papply foundN
    pintro n ln data
    papply denied(three)
    pexact ⟨n, and_right[witnesses(three, n)[lthree, ln], data]⟩

/-- A constructible history has constructible indices, codes, and truth sets. -/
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
