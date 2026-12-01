module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Arithmetic

/-!
# Absoluteness of internal syntax and truth-set equations in L

This module defines the `L`-relativized formulas for internal syntax constructors, truth-set
clauses, evaluation histories, and definable subsets, verifies that they match syntactic
relativization, and proves in ZF that each constructor relation and single-step truth-set
equation is absolute for constructible sets.

- `equalCode_terms`, `memCode_terms`, `impCode_terms`, `allCode_terms`,
  `evaluationOperations_terms`, and `sectionExistence_terms` identify the explicit `*InL`
  definitions with `relativize guard (...)`.
- `closed_evaluationOperations` and `closed_sectionExistence` verify that total evaluation and
  section existence are closed sentences.
- `ZF.equalTruthSet_iff_in_L`, `ZF.memTruthSet_iff_in_L`, `ZF.impTruthSet_iff_in_L`, and
  `ZF.allTruthSet_iff_in_L` prove absoluteness of the truth-set equations on a constructible
  domain `a` because assignments over `a` already belong to `L`.
- `ZF.equalCode_iff_in_L`, `ZF.memCode_iff_in_L`, `ZF.impCode_iff_in_L`,
  `ZF.allCode_iff_in_L`, and `ZF.extensionEntry_iff_in_L` prove absoluteness of the syntax
  constructors and history lookups.
-/

pra

/-!
## Formula codes and truth-set entries inside L

These equations compute the relativizations of the four nonzero formula constructors and the
lookup of the truth set for a given code and assignment length.
-/

namespace FOL.SetTheory

open Formula RelativizedFormulas

fol_def equalCodeInL over SetTheory : formula of 3 := fun i j e =>
  ∃ᴸ p six n, natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧ successorInL(n, e)

theorem equalCode_terms : ∀ i j e,
    relativize guard (equalCode i j e) = equalCodeInL i j e := by
  intro i j e
  relativize_definition

fol_def memCodeInL over SetTheory : formula of 3 := fun i j e =>
  ∃ᴸ p six n three k, natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧
    (natNumInL 3)(three) ∧ natAddInL(n, three, k) ∧ successorInL(k, e)

theorem memCode_terms : ∀ i j e,
    relativize guard (memCode i j e) = memCodeInL i j e := by
  intro i j e
  relativize_definition

fol_def impCodeInL over SetTheory : formula of 3 := fun p q e =>
  ∃ᴸ r three n k, natPairInL(p, q, r) ∧ (natNumInL 3)(three) ∧ natMulInL(three, r, n) ∧
    successorInL(n, k) ∧ successorInL(k, e)

theorem impCode_terms : ∀ p q e,
    relativize guard (impCode p q e) = impCodeInL p q e := by
  intro p q e
  relativize_definition

fol_def allCodeInL over SetTheory : formula of 2 := fun p e =>
  ∃ᴸ three n, (natNumInL 3)(three) ∧ natMulInL(three, p, n) ∧ natAddInL(n, three, e)

theorem allCode_terms : ∀ p e,
    relativize guard (allCode p e) = allCodeInL p e := by
  intro p e
  relativize_definition

fol_def extensionEntryInL over SetTheory : formula of 4 := fun h n e r =>
  ∃ᴸ p, orderedPairInL(n, e, p) ∧ valueAtInL(h, p, r)

theorem extensionEntry_terms : ∀ h n e r,
    relativize guard (extensionEntry h n e r) = extensionEntryInL h n e r := by
  intro h n e r
  relativize_definition

fol_def equalEntriesInL over SetTheory : formula of 3 := fun s i j =>
  ∃ᴸ x, valueAtInL(s, i, x) ∧ valueAtInL(s, j, x)

theorem equalEntries_terms : ∀ s i j,
    relativize guard (equalEntries s i j) = equalEntriesInL s i j := by
  intro s i j
  relativize_definition

fol_def memberEntriesInL over SetTheory : formula of 3 := fun s i j =>
  ∃ᴸ x y, valueAtInL(s, i, x) ∧ valueAtInL(s, j, y) ∧ x ∈ y

theorem memberEntries_terms : ∀ s i j,
    relativize guard (memberEntries s i j) = memberEntriesInL s i j := by
  intro s i j
  relativize_definition

/-!
## Set-sized satisfaction interpreted in L

The formulas restrict the quantifiers in the truth-set rules, evaluation histories and
definable subsets to constructible sets.
-/

fol_def extensionRuleInL over SetTheory : formula of 5 := fun a h n e r =>
  (natZeroInL(e) ∧ isEmptyInL(r)) ∨
  (∃ᴸ i j, equalCodeInL(i, j, e) ∧ i ∈ n ∧ j ∈ n ∧
    (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧ equalEntriesInL(s, i, j))) ∨
  (∃ᴸ i j, memCodeInL(i, j, e) ∧ i ∈ n ∧ j ∈ n ∧
    (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧ memberEntriesInL(s, i, j))) ∨
  (∃ᴸ p q u v, impCodeInL(p, q, e) ∧ extensionEntryInL(h, n, p, u) ∧
    extensionEntryInL(h, n, q, v) ∧
    (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧ (s ∈ u → s ∈ v))) ∨
  (∃ᴸ p m u, allCodeInL(p, e) ∧ successorInL(n, m) ∧ extensionEntryInL(h, m, p, u) ∧
    (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧
      (∀ᴸ x t, x ∈ a → prependAssignmentInL(s, x, t) → assignmentInL(a, m, t) → t ∈ u)))

fol_def formulaExtensionInL over SetTheory : formula of 4 := fun a n e r =>
  ∃ᴸ h, extensionEntryInL(h, n, e, r) ∧ (∀ᴸ m p u, extensionEntryInL(h, m, p, u) →
    finiteOrdinalInL(m) ∧ extensionRuleInL(a, h, m, p, u))

fol_def definableSubsetInL over SetTheory : formula of 2 := fun a b =>
  ∃ᴸ m p n e r, finiteOrdinalInL(m) ∧ assignmentInL(a, m, p) ∧ successorInL(m, n) ∧
    finiteOrdinalInL(e) ∧ formulaExtensionInL(a, n, e, r) ∧ (∀ᴸ x, x ∈ b ↔ x ∈ a ∧ (∃ᴸ s,
    prependAssignmentInL(p, x, s) ∧ s ∈ r))

fol_def definablePowersetInL over SetTheory : formula of 2 := fun a d =>
  ∀ᴸ b, b ∈ d ↔ definableSubsetInL(a, b)

/-!
## Evaluation and definability inside L

The relativized operations produce truth sets in L. Their sections describe the subsets
defined by fixing a parameter assignment.
-/

fol_def emptyEvaluationInL over SetTheory : formula of 3 := fun a n e =>
  isEmptyInL(e) → formulaExtensionInL(a, n, e, e)

fol_def equalEvaluationInL over SetTheory : formula of 3 := fun a n e =>
  ∀ᴸ i j, equalCodeInL(i, j, e) → i ∈ n → j ∈ n →
    ∃ᴸ r, formulaExtensionInL(a, n, e, r) ∧ (∀ᴸ s, s ∈ r ↔
      assignmentInL(a, n, s) ∧ equalEntriesInL(s, i, j))

fol_def memberEvaluationInL over SetTheory : formula of 3 := fun a n e =>
  ∀ᴸ i j, memCodeInL(i, j, e) → i ∈ n → j ∈ n →
    ∃ᴸ r, formulaExtensionInL(a, n, e, r) ∧ (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧
      memberEntriesInL(s, i, j))

fol_def impEvaluationInL over SetTheory : formula of 3 := fun a n e =>
  ∀ᴸ p q u v, impCodeInL(p, q, e) → formulaExtensionInL(a, n, p, u) →
    formulaExtensionInL(a, n, q, v) → ∃ᴸ r, formulaExtensionInL(a, n, e, r) ∧
      (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧ (s ∈ u → s ∈ v))

fol_def allEvaluationInL over SetTheory : formula of 3 := fun a n e =>
  ∀ᴸ p m u, allCodeInL(p, e) → successorInL(n, m) → formulaExtensionInL(a, m, p, u) →
    ∃ᴸ r, formulaExtensionInL(a, n, e, r) ∧ (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧
      (∀ᴸ x t, x ∈ a → prependAssignmentInL(s, x, t) → assignmentInL(a, m, t) → t ∈ u))

fol_def evaluationOperationsAtInL over SetTheory : formula of 1 := fun a =>
  ∀ᴸ n e, finiteOrdinalInL(n) → emptyEvaluationInL(a, n, e) ∧ equalEvaluationInL(a, n, e) ∧
    memberEvaluationInL(a, n, e) ∧ impEvaluationInL(a, n, e) ∧ allEvaluationInL(a, n, e)

fol_def evaluationOperationsInL over SetTheory : formula :=
  ∀ᴸ a, evaluationOperationsAtInL(a)

fol_def sectionExistsAtInL over SetTheory : formula of 1 := fun a =>
  ∀ᴸ p r, ∃ᴸ b, ∀ᴸ x, x ∈ b ↔ x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r)

fol_def sectionExistenceInL over SetTheory : formula :=
  ∀ᴸ a, sectionExistsAtInL(a)

/-- Truth sets for constructible domains belong to L and have evaluation histories there. -/
fol_def evaluationCorrectInL over SetTheory : formula :=
  ∀ a n e r, L(a) → formulaExtension(a, n, e, r) → L(r) ∧ formulaExtensionInL(a, n, e, r)

/-- Each definable powerset computed inside L has exactly the ambient definable subsets. -/
fol_def definablePowersetCorrectInL over SetTheory : formula :=
  ∀ a b, L(a) → L(b) → definablePowersetInL(a, b) → definablePowerset(a, b)

end FOL.SetTheory

/-! ## Relativizing evaluation histories and closed sentences -/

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

/-! ## Absoluteness of truth-set equations -/

namespace FOL.ZF

open SetTheory

fol_theorem assignment_iff_in_L_forall : ZF ⊢ ∀ a n s, L(a) → L(n) → L(s) →
    (assignment(a, n, s) ↔ assignmentInL(a, n, s)) := by
  phave reversed : ∀ s n a, L(a) → L(n) → L(s) →
      (assignment(a, n, s) ↔ assignmentInL(a, n, s))
  · pintro s n a
    pexact assignment_iff_in_L
  pintro a n s
  pexact reversed[s, n, a]

/-- A truth-set equation agrees in L when its row test agrees on constructible rows. -/
fol_theorem truthSet_iff_in_L (P Q : formula of 1) : ZF ⊢ ∀ a n r,
    L(a) → finiteOrdinal(n) → L(r) → (∀ s, L(s) → (P(s) ↔ Q(s))) →
    ((∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ P(s))) ↔
      (∀ᴸ s, s ∈ r ↔ (assignmentInL(a, n, s) ∧ Q(s)))) := by
  pintro a n r la finite lr agree
  phave ln : L(n)
  · papply ordinal_constructible[n]
    pcases finite with ⟨ord, _⟩
    pexact ord
  phave rows : ∀ s, L(s) → (assignment(a, n, s) ∧ P(s) ↔ assignmentInL(a, n, s) ∧ Q(s))
  · pintro s ls
    phave assignIff : assignment(a, n, s) ↔ assignmentInL(a, n, s)
    · papply assignment_iff_in_L_forall[a, n, s]
      · pexact la
      · pexact ln
      · pexact ls
    phave tests : P(s) ↔ Q(s)
    · papply agree[s]
      pexact ls
    pcases assignIff with ⟨assignToL, assignFromL⟩
    pcases tests with ⟨testToL, testFromL⟩
    pconstructor
    · pintro both
      pcases both with ⟨row, test⟩
      pconstructor
      · papply assignToL
        pexact row
      · papply testToL
        pexact test
    · pintro both
      pcases both with ⟨row, test⟩
      pconstructor
      · papply assignFromL
        pexact row
      · papply testFromL
        pexact test
  pconstructor
  · pintro external s ls
    phave rowIff : assignment(a, n, s) ∧ P(s) ↔ assignmentInL(a, n, s) ∧ Q(s)
    · papply rows[s]
      pexact ls
    pcases rowIff with ⟨toL, fromL⟩
    pconstructor
    · pintro member
      papply toL
      papply external[s]
      pexact member
    · pintro data
      papply external[s]
      papply fromL
      pexact data
  · pintro internal s
    pconstructor
    · pintro member
      phave ls : L(s)
      · papply transitive_L[r, s]
        · pexact lr
        · pexact member
      phave rowIff : assignment(a, n, s) ∧ P(s) ↔ assignmentInL(a, n, s) ∧ Q(s)
      · papply rows[s]
        pexact ls
      pcases rowIff with ⟨_, fromL⟩
      phave truth : s ∈ r ↔ assignmentInL(a, n, s) ∧ Q(s)
      · papply internal[s]
        pexact ls
      papply fromL
      papply truth
      pexact member
    · pintro both
      pcases both with ⟨row, test⟩
      phave ls : L(s)
      · papply assignment_constructible[a, n, s]
        · pexact la
        · pexact finite
        · pexact row
      phave rowIff : assignment(a, n, s) ∧ P(s) ↔ assignmentInL(a, n, s) ∧ Q(s)
      · papply rows[s]
        pexact ls
      pcases rowIff with ⟨toL, _⟩
      phave truth : s ∈ r ↔ assignmentInL(a, n, s) ∧ Q(s)
      · papply internal[s]
        pexact ls
      papply truth
      papply toL
      pconstructor
      · pexact row
      · pexact test

/-- Equality of two entries of a constructible assignment agrees with its guarded lookup test. -/
fol_theorem equalEntries_iff_in_L : ZF ⊢ ∀ s i j, L(s) → L(i) → L(j) →
    (equalEntries(s, i, j) ↔ equalEntriesInL(s, i, j)) := by
  pintro s i j ls li lj
  pconstructor
  · pintro entries denied
    pcases entries with ⟨x, first, second⟩
    phave lx : L(x)
    · papply valueAt_output_in_L[s, i, x]
      · pexact ls
      · pexact first
    papply denied[x]
    · pexact lx
    · pconstructor
      · papply valueAt_iff_in_L_forall[s, i, x]
        · pexact ls
        · pexact li
        · pexact lx
        · pexact first
      · papply valueAt_iff_in_L_forall[s, j, x]
        · pexact ls
        · pexact lj
        · pexact lx
        · pexact second
  · pintro entries denied
    papply entries
    pintro x lx values
    pcases values with ⟨first, second⟩
    papply denied[x]
    pconstructor
    · papply valueAt_iff_in_L_forall[s, i, x]
      · pexact ls
      · pexact li
      · pexact lx
      · pexact first
    · papply valueAt_iff_in_L_forall[s, j, x]
      · pexact ls
      · pexact lj
      · pexact lx
      · pexact second

/-- Membership of two entries of a constructible assignment agrees with its guarded lookup test. -/
fol_theorem memberEntries_iff_in_L : ZF ⊢ ∀ s i j, L(s) → L(i) → L(j) →
    (memberEntries(s, i, j) ↔ memberEntriesInL(s, i, j)) := by
  pintro s i j ls li lj
  pconstructor
  · pintro entries deniedX
    pcases entries with ⟨x, y, first, second, member⟩
    phave lx : L(x)
    · papply valueAt_output_in_L[s, i, x]
      · pexact ls
      · pexact first
    phave ly : L(y)
    · papply valueAt_output_in_L[s, j, y]
      · pexact ls
      · pexact second
    papply deniedX[x]
    · pexact lx
    · pintro deniedY
      papply deniedY[y]
      · pexact ly
      · pconstructor
        · papply valueAt_iff_in_L_forall[s, i, x]
          · pexact ls
          · pexact li
          · pexact lx
          · pexact first
        pconstructor
        · papply valueAt_iff_in_L_forall[s, j, y]
          · pexact ls
          · pexact lj
          · pexact ly
          · pexact second
        · pexact member
  · pintro entries denied
    papply entries
    pintro x lx foundY
    papply foundY
    pintro y ly values
    pcases values with ⟨first, second, member⟩
    papply denied[x]
    pexists y
    pconstructor
    · papply valueAt_iff_in_L_forall[s, i, x]
      · pexact ls
      · pexact li
      · pexact lx
      · pexact first
    pconstructor
    · papply valueAt_iff_in_L_forall[s, j, y]
      · pexact ls
      · pexact lj
      · pexact ly
      · pexact second
    · pexact member

fol_theorem prependAssignment_iff_in_L_forall : ZF ⊢
    ∀ s x t, L(s) → L(x) → L(t) →
      (prependAssignment(s, x, t) ↔ prependAssignmentInL(s, x, t)) := by
  phave reversed : ∀ t x s, L(s) → L(x) → L(t) →
      (prependAssignment(s, x, t) ↔ prependAssignmentInL(s, x, t))
  · pintro t x s
    pexact prependAssignment_iff_in_L
  pintro s x t
  pexact reversed[t, x, s]

/-- The universal formula tests the same extended rows inside and outside L. -/
fol_theorem allRowTest_iff_in_L : ZF ⊢ ∀ a m s u, L(a) → finiteOrdinal(m) → L(s) →
    ((∀ x t, x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u) ↔
      (∀ᴸ x t, x ∈ a → prependAssignmentInL(s, x, t) →
        assignmentInL(a, m, t) → t ∈ u)) := by
  pintro a m s u la finite ls
  phave lm : L(m)
  · papply ordinal_constructible[m]
    pcases finite with ⟨ord, _⟩
    pexact ord
  pconstructor
  · pintro test x lx t lt hx prepend assign
    papply test[x, t]
    · pexact hx
    · papply prependAssignment_iff_in_L_forall[s, x, t]
      · pexact ls
      · pexact lx
      · pexact lt
      · pexact prepend
    · papply assignment_iff_in_L_forall[a, m, t]
      · pexact la
      · pexact lm
      · pexact lt
      · pexact assign
  · pintro test x t hx prepend assign
    phave lx : L(x)
    · papply transitive_L[a, x]
      · pexact la
      · pexact hx
    phave lt : L(t)
    · papply assignment_constructible[a, m, t]
      · pexact la
      · pexact finite
      · pexact assign
    phave atX : ∀ᴸ t, x ∈ a → prependAssignmentInL(s, x, t) →
        assignmentInL(a, m, t) → t ∈ u
    · papply test[x]
      pexact lx
    papply atX[t]
    · pexact lt
    · pexact hx
    · papply prependAssignment_iff_in_L_forall[s, x, t]
      · pexact ls
      · pexact lx
      · pexact lt
      · pexact prepend
    · papply assignment_iff_in_L_forall[a, m, t]
      · pexact la
      · pexact lm
      · pexact lt
      · pexact assign

fol_theorem equalTruthSet_iff_in_L : ZF ⊢ ∀ a n r i j,
    L(a) → finiteOrdinal(n) → L(r) → L(i) → L(j) →
    ((∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ equalEntries(s, i, j))) ↔
      (∀ᴸ s, s ∈ r ↔ (assignmentInL(a, n, s) ∧ equalEntriesInL(s, i, j)))) := by
  pintro a n r i j la finite lr li lj
  papply (truthSet_iff_in_L (fun s => equalEntries(s, i, j))
    (fun s => equalEntriesInL(s, i, j)))[a, n, r]
  · pexact la
  · pexact finite
  · pexact lr
  · pintro s ls
    papply equalEntries_iff_in_L[s, i, j]
    · pexact ls
    · pexact li
    · pexact lj

fol_theorem memTruthSet_iff_in_L : ZF ⊢ ∀ a n r i j,
    L(a) → finiteOrdinal(n) → L(r) → L(i) → L(j) →
    ((∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ memberEntries(s, i, j))) ↔
      (∀ᴸ s, s ∈ r ↔ (assignmentInL(a, n, s) ∧ memberEntriesInL(s, i, j)))) := by
  pintro a n r i j la finite lr li lj
  papply (truthSet_iff_in_L (fun s => memberEntries(s, i, j))
    (fun s => memberEntriesInL(s, i, j)))[a, n, r]
  · pexact la
  · pexact finite
  · pexact lr
  · pintro s ls
    papply memberEntries_iff_in_L[s, i, j]
    · pexact ls
    · pexact li
    · pexact lj

fol_theorem impTruthSet_iff_in_L : ZF ⊢ ∀ a n r u v, L(a) → finiteOrdinal(n) → L(r) →
    ((∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (s ∈ u → s ∈ v))) ↔
      (∀ᴸ s, s ∈ r ↔ (assignmentInL(a, n, s) ∧ (s ∈ u → s ∈ v)))) := by
  pintro a n r u v la finite lr
  papply (truthSet_iff_in_L (fun s => s ∈ u → s ∈ v)
    (fun s => s ∈ u → s ∈ v))[a, n, r]
  · pexact la
  · pexact finite
  · pexact lr
  · pintro s ls
    pconstructor
    · pintro implication
      pexact implication
    · pintro implication
      pexact implication

fol_theorem allTruthSet_iff_in_L : ZF ⊢ ∀ a n r m u,
    L(a) → finiteOrdinal(n) → L(r) → finiteOrdinal(m) →
    ((∀ s, s ∈ r ↔ (assignment(a, n, s) ∧
        (∀ x t, x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u))) ↔
      (∀ᴸ s, s ∈ r ↔ (assignmentInL(a, n, s) ∧
        (∀ᴸ x t, x ∈ a → prependAssignmentInL(s, x, t) →
          assignmentInL(a, m, t) → t ∈ u)))) := by
  pintro a n r m u la finite lr nextFinite
  papply (truthSet_iff_in_L
    (fun s => ∀ x t, x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u)
    (fun s => ∀ᴸ x t, x ∈ a → prependAssignmentInL(s, x, t) →
      assignmentInL(a, m, t) → t ∈ u))[a, n, r]
  · pexact la
  · pexact finite
  · pexact lr
  · pintro s ls
    papply allRowTest_iff_in_L[a, m, s, u]
    · pexact la
    · pexact nextFinite
    · pexact ls

end FOL.ZF

/-! ## Absoluteness of formula constructors and history entries -/

namespace FOL.ZF

open SetTheory

fol_theorem natMul_arguments_constructible : ZF ⊢ ∀ a b c, natMul(a, b, c) →
    L(a) ∧ L(b) ∧ L(c) := by
  pintro a b c product
  phave finiteC : finiteOrdinal(c)
  · papply finiteOrdinal_of_natMul_result[a, b, c]
    pexact product
  pcases product with ⟨finiteA, z, _, finiteB, _⟩
  pconstructor
  · papply ordinal_constructible[a]
    pcases finiteA with ⟨ord, _⟩
    pexact ord
  pconstructor
  · papply ordinal_constructible[b]
    pcases finiteB with ⟨ord, _⟩
    pexact ord
  · papply ordinal_constructible[c]
    pcases finiteC with ⟨ord, _⟩
    pexact ord

fol_theorem natAdd_arguments_constructible : ZF ⊢ ∀ a b c, natAdd(a, b, c) →
    L(a) ∧ L(b) ∧ L(c) := by
  pintro a b c sum
  phave finiteA : finiteOrdinal(a)
  · papply finiteOrdinal_of_natAdd_left[a, b, c]
    pexact sum
  phave finiteC : finiteOrdinal(c)
  · papply finiteOrdinal_of_natAdd_result[a, b, c]
    pexact sum
  pcases sum with ⟨finiteB, _⟩
  pconstructor
  · papply ordinal_constructible[a]
    pcases finiteA with ⟨ord, _⟩
    pexact ord
  pconstructor
  · papply ordinal_constructible[b]
    pcases finiteB with ⟨ord, _⟩
    pexact ord
  · papply ordinal_constructible[c]
    pcases finiteC with ⟨ord, _⟩
    pexact ord

/-- The numerical equal constructor agrees on constructible arguments. -/
fol_theorem equalCode_iff_in_L : ZF ⊢ ∀ i j e, L(i) → L(j) → L(e) →
    (equalCode(i, j, e) ↔ equalCodeInL(i, j, e)) := by
  pintro i j e li lj le
  phave witnesses : ∀ p six n,
      L(p) → L(six) → L(n) →
      (natPair(i, j, p) ∧ (natNum 6)(six) ∧ natMul(six, p, n) ∧ successor(n, e) ↔
        natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧ successorInL(n, e))
  · pintro p six n lp lsix ln
    phave pairIff : natPair(i, j, p) ↔ natPairInL(i, j, p)
    · papply natPair_iff_in_L[i, j, p]
      · pexact li
      · pexact lj
      · pexact lp
    pcases pairIff with ⟨pairToL, pairFromL⟩
    phave numberCodeIff : (natNum 6)(six) ↔ (natNumInL 6)(six)
    · papply natNum_six_iff_in_L[six]
      pexact lsix
    pcases numberCodeIff with ⟨numberCodeToL, numberCodeFromL⟩
    phave productIff : natMul(six, p, n) ↔ natMulInL(six, p, n)
    · papply natMul_iff_in_L[six, p, n]
      · pexact lsix
      · pexact lp
      · pexact ln
    pcases productIff with ⟨productToL, productFromL⟩
    phave nextIff : successor(n, e) ↔ successorInL(n, e)
    · papply successor_iff_in_L[n, e]
      · pexact ln
      · pexact le
    pcases nextIff with ⟨nextToL, nextFromL⟩
    pconstructor
    · pintro data
      pcases data with ⟨pair, numberCode, product, next⟩
      pconstructor
      · papply pairToL
        pexact pair
      pconstructor
      · papply numberCodeToL
        pexact numberCode
      pconstructor
      · papply productToL
        pexact product
      · papply nextToL
        pexact next
    · pintro data
      pcases data with ⟨pair, numberCode, product, next⟩
      pconstructor
      · papply pairFromL
        pexact pair
      pconstructor
      · papply numberCodeFromL
        pexact numberCode
      pconstructor
      · papply productFromL
        pexact product
      · papply nextFromL
        pexact next
  pconstructor
  · pintro code deniedP
    pcases code with ⟨p, six, n, pair, numberCode, product, next⟩
    phave loc : L(six) ∧ L(p) ∧ L(n)
    · papply natMul_arguments_constructible[six, p, n]
      pexact product
    pcases loc with ⟨lsix, lp, ln⟩
    phave comparison :
        natPair(i, j, p) ∧ (natNum 6)(six) ∧ natMul(six, p, n) ∧ successor(n, e) ↔
        natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧ successorInL(n, e)
    · papply witnesses[p, six, n]
      · pexact lp
      · pexact lsix
      · pexact ln
    pcases comparison with ⟨toL, _⟩
    papply deniedP[p]
    · pexact lp
    · pintro deniedSix
      papply deniedSix[six]
      · pexact lsix
      · pintro deniedN
        papply deniedN[n]
        · pexact ln
        · papply toL
          pconstructor
          · pexact pair
          pconstructor
          · pexact numberCode
          pconstructor
          · pexact product
          · pexact next
  · pintro code denied
    papply code
    pintro p lp foundSix
    papply foundSix
    pintro six lsix foundN
    papply foundN
    pintro n ln data
    phave comparison :
        natPair(i, j, p) ∧ (natNum 6)(six) ∧ natMul(six, p, n) ∧ successor(n, e) ↔
        natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧ successorInL(n, e)
    · papply witnesses[p, six, n]
      · pexact lp
      · pexact lsix
      · pexact ln
    pcases comparison with ⟨_, fromL⟩
    papply denied[p]
    pexists six
    pexists n
    papply fromL
    pexact data

/-- The numerical mem constructor agrees on constructible arguments. -/
fol_theorem memCode_iff_in_L : ZF ⊢ ∀ i j e, L(i) → L(j) → L(e) →
    (memCode(i, j, e) ↔ memCodeInL(i, j, e)) := by
  pintro i j e li lj le
  phave witnesses : ∀ p six n three k,
      L(p) → L(six) → L(n) → L(three) → L(k) →
      (natPair(i, j, p) ∧ (natNum 6)(six) ∧ natMul(six, p, n) ∧ (natNum 3)(three) ∧ natAdd(n,
      three, k) ∧ successor(k, e) ↔
        natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧ (natNumInL 3)(three) ∧
        natAddInL(n, three, k) ∧ successorInL(k, e))
  · pintro p six n three k lp lsix ln lthree lk
    phave pairIff : natPair(i, j, p) ↔ natPairInL(i, j, p)
    · papply natPair_iff_in_L[i, j, p]
      · pexact li
      · pexact lj
      · pexact lp
    pcases pairIff with ⟨pairToL, pairFromL⟩
    phave sixCodeIff : (natNum 6)(six) ↔ (natNumInL 6)(six)
    · papply natNum_six_iff_in_L[six]
      pexact lsix
    pcases sixCodeIff with ⟨sixCodeToL, sixCodeFromL⟩
    phave productIff : natMul(six, p, n) ↔ natMulInL(six, p, n)
    · papply natMul_iff_in_L[six, p, n]
      · pexact lsix
      · pexact lp
      · pexact ln
    pcases productIff with ⟨productToL, productFromL⟩
    phave threeCodeIff : (natNum 3)(three) ↔ (natNumInL 3)(three)
    · papply natNum_three_iff_in_L[three]
      pexact lthree
    pcases threeCodeIff with ⟨threeCodeToL, threeCodeFromL⟩
    phave sumIff : natAdd(n, three, k) ↔ natAddInL(n, three, k)
    · papply natAdd_iff_in_L[n, three, k]
      · pexact ln
      · pexact lthree
      · pexact lk
    pcases sumIff with ⟨sumToL, sumFromL⟩
    phave nextIff : successor(k, e) ↔ successorInL(k, e)
    · papply successor_iff_in_L[k, e]
      · pexact lk
      · pexact le
    pcases nextIff with ⟨nextToL, nextFromL⟩
    pconstructor
    · pintro data
      pcases data with ⟨pair, sixCode, product, threeCode, sum, next⟩
      pconstructor
      · papply pairToL
        pexact pair
      pconstructor
      · papply sixCodeToL
        pexact sixCode
      pconstructor
      · papply productToL
        pexact product
      pconstructor
      · papply threeCodeToL
        pexact threeCode
      pconstructor
      · papply sumToL
        pexact sum
      · papply nextToL
        pexact next
    · pintro data
      pcases data with ⟨pair, sixCode, product, threeCode, sum, next⟩
      pconstructor
      · papply pairFromL
        pexact pair
      pconstructor
      · papply sixCodeFromL
        pexact sixCode
      pconstructor
      · papply productFromL
        pexact product
      pconstructor
      · papply threeCodeFromL
        pexact threeCode
      pconstructor
      · papply sumFromL
        pexact sum
      · papply nextFromL
        pexact next
  pconstructor
  · pintro code deniedP
    pcases code with ⟨p, six, n, three, k, pair, sixCode, product, threeCode, sum, next⟩
    phave productLoc : L(six) ∧ L(p) ∧ L(n)
    · papply natMul_arguments_constructible[six, p, n]
      pexact product
    phave sumLoc : L(n) ∧ L(three) ∧ L(k)
    · papply natAdd_arguments_constructible[n, three, k]
      pexact sum
    pcases productLoc with ⟨lsix, lp, ln⟩
    pcases sumLoc with ⟨_, lthree, lk⟩
    phave comparison :
        natPair(i, j, p) ∧ (natNum 6)(six) ∧ natMul(six, p, n) ∧ (natNum 3)(three) ∧ natAdd(n,
        three, k) ∧ successor(k, e) ↔
        natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧ (natNumInL 3)(three) ∧
        natAddInL(n, three, k) ∧ successorInL(k, e)
    · papply witnesses[p, six, n, three, k]
      · pexact lp
      · pexact lsix
      · pexact ln
      · pexact lthree
      · pexact lk
    pcases comparison with ⟨toL, _⟩
    papply deniedP[p]
    · pexact lp
    · pintro deniedSix
      papply deniedSix[six]
      · pexact lsix
      · pintro deniedN
        papply deniedN[n]
        · pexact ln
        · pintro deniedThree
          papply deniedThree[three]
          · pexact lthree
          · pintro deniedK
            papply deniedK[k]
            · pexact lk
            · papply toL
              pconstructor
              · pexact pair
              pconstructor
              · pexact sixCode
              pconstructor
              · pexact product
              pconstructor
              · pexact threeCode
              pconstructor
              · pexact sum
              · pexact next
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
    phave comparison :
        natPair(i, j, p) ∧ (natNum 6)(six) ∧ natMul(six, p, n) ∧ (natNum 3)(three) ∧ natAdd(n,
        three, k) ∧ successor(k, e) ↔
        natPairInL(i, j, p) ∧ (natNumInL 6)(six) ∧ natMulInL(six, p, n) ∧ (natNumInL 3)(three) ∧
        natAddInL(n, three, k) ∧ successorInL(k, e)
    · papply witnesses[p, six, n, three, k]
      · pexact lp
      · pexact lsix
      · pexact ln
      · pexact lthree
      · pexact lk
    pcases comparison with ⟨_, fromL⟩
    papply denied[p]
    pexists six
    pexists n
    pexists three
    pexists k
    papply fromL
    pexact data

/-- The numerical imp constructor agrees on constructible arguments. -/
fol_theorem impCode_iff_in_L : ZF ⊢ ∀ p q e, L(p) → L(q) → L(e) →
    (impCode(p, q, e) ↔ impCodeInL(p, q, e)) := by
  pintro p q e lp lq le
  phave witnesses : ∀ r three n k,
      L(r) → L(three) → L(n) → L(k) →
      (natPair(p, q, r) ∧ (natNum 3)(three) ∧ natMul(three, r, n) ∧ successor(n, k) ∧
      successor(k, e) ↔
        natPairInL(p, q, r) ∧ (natNumInL 3)(three) ∧ natMulInL(three, r, n) ∧ successorInL(n,
        k) ∧ successorInL(k, e))
  · pintro r three n k lr lthree ln lk
    phave pairIff : natPair(p, q, r) ↔ natPairInL(p, q, r)
    · papply natPair_iff_in_L[p, q, r]
      · pexact lp
      · pexact lq
      · pexact lr
    pcases pairIff with ⟨pairToL, pairFromL⟩
    phave numberCodeIff : (natNum 3)(three) ↔ (natNumInL 3)(three)
    · papply natNum_three_iff_in_L[three]
      pexact lthree
    pcases numberCodeIff with ⟨numberCodeToL, numberCodeFromL⟩
    phave productIff : natMul(three, r, n) ↔ natMulInL(three, r, n)
    · papply natMul_iff_in_L[three, r, n]
      · pexact lthree
      · pexact lr
      · pexact ln
    pcases productIff with ⟨productToL, productFromL⟩
    phave firstIff : successor(n, k) ↔ successorInL(n, k)
    · papply successor_iff_in_L[n, k]
      · pexact ln
      · pexact lk
    pcases firstIff with ⟨firstToL, firstFromL⟩
    phave secondIff : successor(k, e) ↔ successorInL(k, e)
    · papply successor_iff_in_L[k, e]
      · pexact lk
      · pexact le
    pcases secondIff with ⟨secondToL, secondFromL⟩
    pconstructor
    · pintro data
      pcases data with ⟨pair, numberCode, product, first, second⟩
      pconstructor
      · papply pairToL
        pexact pair
      pconstructor
      · papply numberCodeToL
        pexact numberCode
      pconstructor
      · papply productToL
        pexact product
      pconstructor
      · papply firstToL
        pexact first
      · papply secondToL
        pexact second
    · pintro data
      pcases data with ⟨pair, numberCode, product, first, second⟩
      pconstructor
      · papply pairFromL
        pexact pair
      pconstructor
      · papply numberCodeFromL
        pexact numberCode
      pconstructor
      · papply productFromL
        pexact product
      pconstructor
      · papply firstFromL
        pexact first
      · papply secondFromL
        pexact second
  pconstructor
  · pintro code deniedR
    pcases code with ⟨r, three, n, k, pair, numberCode, product, first, second⟩
    phave loc : L(three) ∧ L(r) ∧ L(n)
    · papply natMul_arguments_constructible[three, r, n]
      pexact product
    pcases loc with ⟨lthree, lr, ln⟩
    phave lk : L(k)
    · papply successor_constructible[n, k]
      · pexact ln
      · pexact first
    phave comparison :
        natPair(p, q, r) ∧ (natNum 3)(three) ∧ natMul(three, r, n) ∧ successor(n, k) ∧
        successor(k, e) ↔
        natPairInL(p, q, r) ∧ (natNumInL 3)(three) ∧ natMulInL(three, r, n) ∧ successorInL(n,
        k) ∧ successorInL(k, e)
    · papply witnesses[r, three, n, k]
      · pexact lr
      · pexact lthree
      · pexact ln
      · pexact lk
    pcases comparison with ⟨toL, _⟩
    papply deniedR[r]
    · pexact lr
    · pintro deniedThree
      papply deniedThree[three]
      · pexact lthree
      · pintro deniedN
        papply deniedN[n]
        · pexact ln
        · pintro deniedK
          papply deniedK[k]
          · pexact lk
          · papply toL
            pconstructor
            · pexact pair
            pconstructor
            · pexact numberCode
            pconstructor
            · pexact product
            pconstructor
            · pexact first
            · pexact second
  · pintro code denied
    papply code
    pintro r lr foundThree
    papply foundThree
    pintro three lthree foundN
    papply foundN
    pintro n ln foundK
    papply foundK
    pintro k lk data
    phave comparison :
        natPair(p, q, r) ∧ (natNum 3)(three) ∧ natMul(three, r, n) ∧ successor(n, k) ∧
        successor(k, e) ↔
        natPairInL(p, q, r) ∧ (natNumInL 3)(three) ∧ natMulInL(three, r, n) ∧ successorInL(n,
        k) ∧ successorInL(k, e)
    · papply witnesses[r, three, n, k]
      · pexact lr
      · pexact lthree
      · pexact ln
      · pexact lk
    pcases comparison with ⟨_, fromL⟩
    papply denied[r]
    pexists three
    pexists n
    pexists k
    papply fromL
    pexact data

/-- The numerical all constructor agrees on constructible arguments. -/
fol_theorem allCode_iff_in_L : ZF ⊢ ∀ p e, L(p) → L(e) →
    (allCode(p, e) ↔ allCodeInL(p, e)) := by
  pintro p e lp le
  phave witnesses : ∀ three n,
      L(three) → L(n) →
      ((natNum 3)(three) ∧ natMul(three, p, n) ∧ natAdd(n, three, e) ↔
        (natNumInL 3)(three) ∧ natMulInL(three, p, n) ∧ natAddInL(n, three, e))
  · pintro three n lthree ln
    phave numberCodeIff : (natNum 3)(three) ↔ (natNumInL 3)(three)
    · papply natNum_three_iff_in_L[three]
      pexact lthree
    pcases numberCodeIff with ⟨numberCodeToL, numberCodeFromL⟩
    phave productIff : natMul(three, p, n) ↔ natMulInL(three, p, n)
    · papply natMul_iff_in_L[three, p, n]
      · pexact lthree
      · pexact lp
      · pexact ln
    pcases productIff with ⟨productToL, productFromL⟩
    phave sumIff : natAdd(n, three, e) ↔ natAddInL(n, three, e)
    · papply natAdd_iff_in_L[n, three, e]
      · pexact ln
      · pexact lthree
      · pexact le
    pcases sumIff with ⟨sumToL, sumFromL⟩
    pconstructor
    · pintro data
      pcases data with ⟨numberCode, product, sum⟩
      pconstructor
      · papply numberCodeToL
        pexact numberCode
      pconstructor
      · papply productToL
        pexact product
      · papply sumToL
        pexact sum
    · pintro data
      pcases data with ⟨numberCode, product, sum⟩
      pconstructor
      · papply numberCodeFromL
        pexact numberCode
      pconstructor
      · papply productFromL
        pexact product
      · papply sumFromL
        pexact sum
  pconstructor
  · pintro code deniedThree
    pcases code with ⟨three, n, numberCode, product, sum⟩
    phave loc : L(three) ∧ L(p) ∧ L(n)
    · papply natMul_arguments_constructible[three, p, n]
      pexact product
    pcases loc with ⟨lthree, _, ln⟩
    phave comparison :
        (natNum 3)(three) ∧ natMul(three, p, n) ∧ natAdd(n, three, e) ↔
        (natNumInL 3)(three) ∧ natMulInL(three, p, n) ∧ natAddInL(n, three, e)
    · papply witnesses[three, n]
      · pexact lthree
      · pexact ln
    pcases comparison with ⟨toL, _⟩
    papply deniedThree[three]
    · pexact lthree
    · pintro deniedN
      papply deniedN[n]
      · pexact ln
      · papply toL
        pconstructor
        · pexact numberCode
        pconstructor
        · pexact product
        · pexact sum
  · pintro code denied
    papply code
    pintro three lthree foundN
    papply foundN
    pintro n ln data
    phave comparison :
        (natNum 3)(three) ∧ natMul(three, p, n) ∧ natAdd(n, three, e) ↔
        (natNumInL 3)(three) ∧ natMulInL(three, p, n) ∧ natAddInL(n, three, e)
    · papply witnesses[three, n]
      · pexact lthree
      · pexact ln
    pcases comparison with ⟨_, fromL⟩
    papply denied[three]
    pexists n
    papply fromL
    pexact data

/-- A constructible history has constructible indices, codes, and truth sets. -/
fol_theorem extensionEntry_coordinates_in_L : ZF ⊢ ∀ h n e r,
    L(h) → extensionEntry(h, n, e, r) → L(n) ∧ L(e) ∧ L(r) := by
  pintro h n e r lh found
  pcases found with ⟨p, pair, lookup⟩
  phave coordinates : L(p) ∧ L(r)
  · papply valueAt_coordinates_in_L[h, p, r]
    · pexact lh
    · pexact lookup
  pcases coordinates with ⟨lp, lr⟩
  phave index : L(n) ∧ L(e)
  · papply orderedPair_coordinates_in_L[n, e, p]
    · pexact lp
    · pexact pair
  pcases index with ⟨ln, le⟩
  pconstructor
  · pexact ln
  pconstructor
  · pexact le
  · pexact lr

/-- The entries of a constructible history are the same inside and outside L. -/
fol_theorem extensionEntry_iff_in_L : ZF ⊢ ∀ h n e r, L(h) → L(n) → L(e) → L(r) →
    (extensionEntry(h, n, e, r) ↔ extensionEntryInL(h, n, e, r)) := by
  pintro h n e r lh ln le lr
  pconstructor
  · pintro found denied
    pcases found with ⟨p, pair, lookup⟩
    phave coordinates : L(p) ∧ L(r)
    · papply valueAt_coordinates_in_L[h, p, r]
      · pexact lh
      · pexact lookup
    pcases coordinates with ⟨lp, _⟩
    papply denied[p]
    · pexact lp
    · pconstructor
      · papply orderedPair_iff_in_L[n, e, p]
        · pexact ln
        · pexact le
        · pexact lp
        · pexact pair
      · papply valueAt_iff_in_L_forall[h, p, r]
        · pexact lh
        · pexact lp
        · pexact lr
        · pexact lookup
  · pintro found denied
    papply found
    pintro p lp data
    pcases data with ⟨pair, lookup⟩
    papply denied[p]
    pconstructor
    · papply orderedPair_iff_in_L[n, e, p]
      · pexact ln
      · pexact le
      · pexact lp
      · pexact pair
    · papply valueAt_iff_in_L_forall[h, p, r]
      · pexact lh
      · pexact lp
      · pexact lr
      · pexact lookup

end FOL.ZF

end
