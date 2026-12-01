module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Satisfaction

/-!
# Absoluteness of evaluation histories and the definable powerset in L

This module compares internal evaluation histories and definable subsets computed inside `L`
with their ambient counterparts in ZF. Once `L` satisfies the relativized evaluation and
section-existence sentences, internal and ambient truth sets coincide by induction on formula
codes, so `(definablePowerset)^L` computes the true definable powerset of every constructible
set.

- `ZF.evaluationCorrect_of_operations` derives internal evaluation histories for all formula
  codes over constructible domains from `evaluationOperationsInL`.
- `ZF.formulaExtension_of_in_L` proves that any internal evaluation history in `L` is also a
  valid ambient evaluation history.
- `ZF.definableSubset_of_in_L` and `ZF.definableSubset_in_L_of_sections_and_evaluation` show
  that internal and ambient `definableSubset` agree on constructible sets.
- `ZF.definablePowerset_correct_in_L_of_sections_and_evaluation` concludes that
  `definablePowersetInL(a, d)` coincides with `definablePowerset(a, d)` for every `a, d ∈ L`.
-/

pra

/-! ## Internal evaluation histories from evaluation operations -/

namespace FOL.ZF

open SetTheory

fol_theorem extensionRule_code_constructible : ZF ⊢ ∀ a h n e r,
    extensionRule(a, h, n, e, r) → L(e) := by
  pintro a h n e r rule
  papply ordinal_constructible[e]
  phave finite : finiteOrdinal(e)
  · pcases rule with zero | eq | mem | imp | all
    · pcases zero with ⟨empty, _⟩
      papply finiteOrdinal_empty[e]
      pexact empty
    · pcases eq with ⟨i, j, code, _⟩
      papply finiteOrdinal_of_equalCode[i, j, e]
      pexact code
    · pcases mem with ⟨i, j, code, _⟩
      papply finiteOrdinal_of_memCode[i, j, e]
      pexact code
    · pcases imp with ⟨p, q, u, v, code, _⟩
      papply finiteOrdinal_of_impCode[p, q, e]
      pexact code
    · pcases all with ⟨p, m, u, code, _⟩
      papply finiteOrdinal_of_allCode[p, e]
      pexact code
  pcases finite with ⟨ord, _⟩
  pexact ord

fol_theorem evaluationOperations_at : ZF ⊢ evaluationOperationsInL → ∀ a n e, L(a) → L(n) → L(e) →
    finiteOrdinal(n) → emptyEvaluationInL(a, n, e) ∧ equalEvaluationInL(a, n, e) ∧
    memberEvaluationInL(a, n, e) ∧ impEvaluationInL(a, n, e) ∧ allEvaluationInL(a, n, e) := by
  pintro operations a n e la ln le finite
  phave atA : evaluationOperationsAtInL(a)
  · papply operations[a]
    pexact la
  phave atN : ∀ᴸ e, finiteOrdinalInL(n) → emptyEvaluationInL(a, n, e) ∧ equalEvaluationInL(a, n, e)
      ∧ memberEvaluationInL(a, n, e) ∧ impEvaluationInL(a, n, e) ∧ allEvaluationInL(a, n, e)
  · papply atA[n]
    pexact ln
  papply atN[e]
  · pexact le
  · papply finiteOrdinal_iff_in_L_forall[n]
    · pexact ln
    · pexact finite

fol_theorem equalEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r i j, equalEvaluationInL(a, n, e) →
    L(a) → finiteOrdinal(n) → L(e) → L(i) → L(j) → equalCode(i, j, e) → i ∈ n → j ∈ n → (∀ s, s ∈ r
    ↔ assignment(a, n, s) ∧ equalEntries(s, i, j)) → L(r) ∧ formulaExtensionInL(a, n, e, r) := by
  pintro a n e r i j operation la finite le li lj code hi hj truth
  phave internalCode : equalCodeInL(i, j, e)
  · papply equalCode_iff_in_L[i, j, e]
    · pexact li
    · pexact lj
    · pexact le
    · pexact code
  phave atI : ∀ᴸ j, equalCodeInL(i, j, e) → i ∈ n → j ∈ n → ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧
      (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧ equalEntriesInL(s, i, j))
  · papply operation[i]
    pexact li
  phave existsSet : ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧
      equalEntriesInL(s, i, j))
  · papply atI[j]
    · pexact lj
    · pexact internalCode
    · pexact hi
    · pexact hj
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw both
  pcases both with ⟨history, internal⟩
  phave ambient : (∀ s, s ∈ w ↔ assignment(a, n, s) ∧ equalEntries(s, i, j))
  · papply equalTruthSet_iff_in_L[a, n, w, i, j]
    · pexact la
    · pexact finite
    · pexact lw
    · pexact li
    · pexact lj
    · pexact internal
  phave same : w = r
  · papply (truthSet_unique (fun s => assignment(a, n, s) ∧ equalEntries(s, i, j)))[w, r]
    · pexact ambient
    · pexact truth
  papply missing
  prw [← same]
  pconstructor
  · pexact lw
  · pexact history

fol_theorem memberEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r i j, memberEvaluationInL(a, n, e)
    → L(a) → finiteOrdinal(n) → L(e) → L(i) → L(j) → memCode(i, j, e) → i ∈ n → j ∈ n → (∀ s, s ∈ r
    ↔ assignment(a, n, s) ∧ memberEntries(s, i, j)) → L(r) ∧ formulaExtensionInL(a, n, e, r) := by
  pintro a n e r i j operation la finite le li lj code hi hj truth
  phave internalCode : memCodeInL(i, j, e)
  · papply memCode_iff_in_L[i, j, e]
    · pexact li
    · pexact lj
    · pexact le
    · pexact code
  phave atI : ∀ᴸ j, memCodeInL(i, j, e) → i ∈ n → j ∈ n → ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧
      (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧ memberEntriesInL(s, i, j))
  · papply operation[i]
    pexact li
  phave existsSet : ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧
      memberEntriesInL(s, i, j))
  · papply atI[j]
    · pexact lj
    · pexact internalCode
    · pexact hi
    · pexact hj
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw both
  pcases both with ⟨history, internal⟩
  phave ambient : (∀ s, s ∈ w ↔ assignment(a, n, s) ∧ memberEntries(s, i, j))
  · papply memTruthSet_iff_in_L[a, n, w, i, j]
    · pexact la
    · pexact finite
    · pexact lw
    · pexact li
    · pexact lj
    · pexact internal
  phave same : w = r
  · papply (truthSet_unique (fun s => assignment(a, n, s) ∧ memberEntries(s, i, j)))[w, r]
    · pexact ambient
    · pexact truth
  papply missing
  prw [← same]
  pconstructor
  · pexact lw
  · pexact history

fol_theorem impEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r p q u v, impEvaluationInL(a, n, e) →
    L(a) → finiteOrdinal(n) → L(e) → L(p) → L(q) → L(u) → L(v) → impCode(p, q, e) →
    formulaExtensionInL(a, n, p, u) → formulaExtensionInL(a, n, q, v) → (∀ s, s ∈ r ↔ assignment(a,
    n, s) ∧ (s ∈ u → s ∈ v)) → L(r) ∧ formulaExtensionInL(a, n, e, r) := by
  pintro a n e r p q u v operation la finite le lp lq lu lv code left right truth
  phave internalCode : impCodeInL(p, q, e)
  · papply impCode_iff_in_L[p, q, e]
    · pexact lp
    · pexact lq
    · pexact le
    · pexact code
  phave atP : ∀ᴸ q u, ∀ᴸ v, impCodeInL(p, q, e) → formulaExtensionInL(a, n, p, u) →
      formulaExtensionInL(a, n, q, v) → ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔
      assignmentInL(a, n, s) ∧ (s ∈ u → s ∈ v))
  · papply operation[p]
    pexact lp
  phave atQ : ∀ᴸ u, ∀ᴸ v, impCodeInL(p, q, e) → formulaExtensionInL(a, n, p, u) →
      formulaExtensionInL(a, n, q, v) → ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔
      assignmentInL(a, n, s) ∧ (s ∈ u → s ∈ v))
  · papply atP[q]
    pexact lq
  phave atU : ∀ᴸ v, impCodeInL(p, q, e) → formulaExtensionInL(a, n, p, u) → formulaExtensionInL(a,
      n, q, v) → ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧ (s
      ∈ u → s ∈ v))
  · papply atQ[u]
    pexact lu
  phave existsSet : ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧
      (s ∈ u → s ∈ v))
  · papply atU[v]
    · pexact lv
    · pexact internalCode
    · pexact left
    · pexact right
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw both
  pcases both with ⟨history, internal⟩
  phave ambient : (∀ s, s ∈ w ↔ assignment(a, n, s) ∧ (s ∈ u → s ∈ v))
  · papply impTruthSet_iff_in_L[a, n, w, u, v]
    · pexact la
    · pexact finite
    · pexact lw
    · pexact internal
  phave same : w = r
  · papply (truthSet_unique (fun s => assignment(a, n, s) ∧ (s ∈ u → s ∈ v)))[w, r]
    · pexact ambient
    · pexact truth
  papply missing
  prw [← same]
  pconstructor
  · pexact lw
  · pexact history

fol_theorem allEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r p m u, allEvaluationInL(a, n, e) →
    L(a) → finiteOrdinal(n) → L(e) → L(p) → L(m) → L(u) → finiteOrdinal(m) → allCode(p, e) →
    successor(n, m) → formulaExtensionInL(a, m, p, u) → (∀ s, s ∈ r ↔ assignment(a, n, s) ∧ (∀ x t,
    x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u)) → L(r) ∧
    formulaExtensionInL(a, n, e, r) := by
  pintro a n e r p m u operation la finite le lp lm lu fm code next child truth
  phave internalCode : allCodeInL(p, e)
  · papply allCode_iff_in_L[p, e]
    · pexact lp
    · pexact le
    · pexact code
  phave ln : L(n)
  · papply ordinal_constructible[n]
    pcases finite with ⟨ord, _⟩
    pexact ord
  phave internalNext : successorInL(n, m)
  · papply successor_iff_in_L[n, m]
    · pexact ln
    · pexact lm
    · pexact next
  phave atP : ∀ᴸ m, ∀ᴸ u, allCodeInL(p, e) → successorInL(n, m) → formulaExtensionInL(a, m, p, u) →
      ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧ (∀ᴸ x t, x ∈ a
      → prependAssignmentInL(s, x, t) → assignmentInL(a, m, t) → t ∈ u))
  · papply operation[p]
    pexact lp
  phave atM : ∀ᴸ u, allCodeInL(p, e) → successorInL(n, m) → formulaExtensionInL(a, m, p, u) → ∃ᴸ w,
      formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧ (∀ᴸ x t, x ∈ a →
      prependAssignmentInL(s, x, t) → assignmentInL(a, m, t) → t ∈ u))
  · papply atP[m]
    pexact lm
  phave existsSet : ∃ᴸ w, formulaExtensionInL(a, n, e, w) ∧ (∀ᴸ s, s ∈ w ↔ assignmentInL(a, n, s) ∧
      (∀ᴸ x t, x ∈ a → prependAssignmentInL(s, x, t) → assignmentInL(a, m, t) → t ∈ u))
  · papply atM[u]
    · pexact lu
    · pexact internalCode
    · pexact internalNext
    · pexact child
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw both
  pcases both with ⟨history, internal⟩
  phave ambient : (∀ s, s ∈ w ↔ assignment(a, n, s) ∧ (∀ x t, x ∈ a → prependAssignment(s, x, t) →
      assignment(a, m, t) → t ∈ u))
  · papply allTruthSet_iff_in_L[a, n, w, m, u]
    · pexact la
    · pexact finite
    · pexact lw
    · pexact fm
    · pexact internal
  phave same : w = r
  · papply (truthSet_unique (fun s => assignment(a, n, s) ∧ (∀ x t, x ∈ a → prependAssignment(s, x,
      t) → assignment(a, m, t) → t ∈ u)))[w, r]
    · pexact ambient
    · pexact truth
  papply missing
  prw [← same]
  pconstructor
  · pexact lw
  · pexact history

/-- A justified evaluation on a constructible domain has its truth set and a history in L. -/
fol_theorem evaluationCorrect_of_operations : ZF ⊢ evaluationOperationsInL →
    evaluationCorrectInL := by
  pintro operations
  phave byCode : ∀ a n e r, formulaExtension(a, n, e, r) → L(a) →
      L(r) ∧ formulaExtensionInL(a, n, e, r)
  · papply (formulaExtension_induction
      (fun a n e r => L(a) → L(r) ∧ formulaExtensionInL(a, n, e, r)))
    pintro a n e r h finite rule earlier la
    phave le : L(e)
    · papply extensionRule_code_constructible[a, h, n, e, r]
      pexact rule
    phave ln : L(n)
    · papply ordinal_constructible[n]
      pcases finite with ⟨ord, _⟩
      pexact ord
    phave rules : emptyEvaluationInL(a, n, e) ∧ equalEvaluationInL(a, n, e) ∧ memberEvaluationInL(a,
        n, e) ∧ impEvaluationInL(a, n, e) ∧ allEvaluationInL(a, n, e)
    · phave atDomain : ∀ a n e, L(a) → L(n) → L(e) → finiteOrdinal(n) →
          emptyEvaluationInL(a, n, e) ∧ equalEvaluationInL(a, n, e) ∧ memberEvaluationInL(a, n, e) ∧
              impEvaluationInL(a, n, e) ∧ allEvaluationInL(a, n, e)
      · papply evaluationOperations_at
        pexact operations
      papply atDomain[a, n, e]
      · pexact la
      · pexact ln
      · pexact le
      · pexact finite
    pcases rules with ⟨emptyOp, equalOp, memOp, impOp, allOp⟩
    pcases rule with zero | equality | member | implies | universal
    · pcases zero with ⟨empty, emptySet⟩
      phave same : r = e
      · papply eq_of_isEmpty[r, e]
        · pexact emptySet
        · pexact empty
      prw [same]
      pconstructor
      · pexact le
      · papply emptyOp
        papply isEmpty_iff_in_L[e]
        · pexact le
        · pexact empty
    · pcases equality with ⟨i, j, code, hi, hj, truth⟩
      papply equalEvaluation_identifies_truth_set[a, n, e, r, i, j]
      · pexact equalOp
      · pexact la
      · pexact finite
      · pexact le
      · papply transitive_L[n, i]
        · pexact ln
        · pexact hi
      · papply transitive_L[n, j]
        · pexact ln
        · pexact hj
      · pexact code
      · pexact hi
      · pexact hj
      · pexact truth
    · pcases member with ⟨i, j, code, hi, hj, truth⟩
      papply memberEvaluation_identifies_truth_set[a, n, e, r, i, j]
      · pexact memOp
      · pexact la
      · pexact finite
      · pexact le
      · papply transitive_L[n, i]
        · pexact ln
        · pexact hi
      · papply transitive_L[n, j]
        · pexact ln
        · pexact hj
      · pexact code
      · pexact hi
      · pexact hj
      · pexact truth
    · pcases implies with ⟨p, q, u, v, code, left, right, truth⟩
      phave small : p ∈ e ∧ q ∈ e
      · papply impCode_children_mem[p, q, e]
        pexact code
      pcases small with ⟨hp, hq⟩
      phave childP : L(u) ∧ formulaExtensionInL(a, n, p, u)
      · papply earlier[n, p, u]
        · pexact left
        · pexact hp
        · pexact la
      pcases childP with ⟨lu, historyP⟩
      phave childQ : L(v) ∧ formulaExtensionInL(a, n, q, v)
      · papply earlier[n, q, v]
        · pexact right
        · pexact hq
        · pexact la
      pcases childQ with ⟨lv, historyQ⟩
      papply impEvaluation_identifies_truth_set[a, n, e, r, p, q, u, v]
      · pexact impOp
      · pexact la
      · pexact finite
      · pexact le
      · papply transitive_L[e, p]
        · pexact le
        · pexact hp
      · papply transitive_L[e, q]
        · pexact le
        · pexact hq
      · pexact lu
      · pexact lv
      · pexact code
      · pexact historyP
      · pexact historyQ
      · pexact truth
    · pcases universal with ⟨p, m, u, code, next, child, truth⟩
      phave small : p ∈ e
      · papply allCode_child_mem[p, e]
        pexact code
      phave fm : finiteOrdinal(m)
      · papply finiteOrdinal_successor[n, m]
        · pexact finite
        · pexact next
      phave prior : L(u) ∧ formulaExtensionInL(a, m, p, u)
      · papply earlier[m, p, u]
        · pexact child
        · pexact small
        · pexact la
      pcases prior with ⟨lu, history⟩
      papply allEvaluation_identifies_truth_set[a, n, e, r, p, m, u]
      · pexact allOp
      · pexact la
      · pexact finite
      · pexact le
      · papply transitive_L[e, p]
        · pexact le
        · pexact small
      · papply ordinal_constructible[m]
        pcases fm with ⟨ord, _⟩
        pexact ord
      · pexact lu
      · pexact fm
      · pexact code
      · pexact next
      · pexact history
      · pexact truth
  pintro a n e r la extension
  papply byCode[a, n, e, r]
  · pexact extension
  · pexact la

end FOL.ZF

/-! ## Soundness of internal evaluation histories -/

namespace FOL.ZF

open SetTheory

/-- Each rule for a constructible history and truth set holds in the ambient universe. -/
fol_theorem extensionRule_of_in_L : ZF ⊢ ∀ a h n e r,
    L(a) → L(h) → L(e) → L(r) → finiteOrdinal(n) → extensionRuleInL(a, h, n, e, r) →
      extensionRule(a, h, n, e, r) := by
  pintro a h n e r la lh le lr finite rule
  phave ln : L(n)
  · papply ordinal_constructible[n]
    pcases finite with ⟨ord, _⟩
    pexact ord
  pcases rule with bot | eq | mem | imp | all
  · pleft
    pcases bot with ⟨code, truth⟩
    pconstructor
    · phave equivalent : isEmpty(e) ↔ isEmptyInL(e)
      · papply isEmpty_iff_in_L[e]
        pexact le
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact code
    · phave equivalent : isEmpty(r) ↔ isEmptyInL(r)
      · papply isEmpty_iff_in_L[r]
        pexact lr
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact truth
  · pright
    pleft
    pintro denied
    papply eq
    pintro i li found
    papply found
    pintro j lj fields
    pcases fields with ⟨code, hi, hj, truth⟩
    papply denied[i]
    pexists j
    pconstructor
    · phave equivalent : equalCode(i, j, e) ↔ equalCodeInL(i, j, e)
      · papply equalCode_iff_in_L[i, j, e]
        · pexact li
        · pexact lj
        · pexact le
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact code
    pconstructor
    · pexact hi
    pconstructor
    · pexact hj
    · phave equivalent :
        (∀ s, s ∈ r ↔ assignment(a, n, s) ∧ equalEntries(s, i, j)) ↔
        (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧ equalEntriesInL(s, i, j))
      · papply equalTruthSet_iff_in_L[a, n, r, i, j]
        · pexact la
        · pexact finite
        · pexact lr
        · pexact li
        · pexact lj
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact truth
  · pright
    pright
    pleft
    pintro denied
    papply mem
    pintro i li found
    papply found
    pintro j lj fields
    pcases fields with ⟨code, hi, hj, truth⟩
    papply denied[i]
    pexists j
    pconstructor
    · phave equivalent : memCode(i, j, e) ↔ memCodeInL(i, j, e)
      · papply memCode_iff_in_L[i, j, e]
        · pexact li
        · pexact lj
        · pexact le
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact code
    pconstructor
    · pexact hi
    pconstructor
    · pexact hj
    · phave equivalent :
        (∀ s, s ∈ r ↔ assignment(a, n, s) ∧ memberEntries(s, i, j)) ↔
        (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧ memberEntriesInL(s, i, j))
      · papply memTruthSet_iff_in_L[a, n, r, i, j]
        · pexact la
        · pexact finite
        · pexact lr
        · pexact li
        · pexact lj
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact truth
  · pright
    pright
    pright
    pleft
    pintro denied
    papply imp
    pintro p lp foundQ
    papply foundQ
    pintro q lq foundU
    papply foundU
    pintro u lu foundV
    papply foundV
    pintro v lv fields
    pcases fields with ⟨code, first, last, truth⟩
    papply denied[p]
    pexists q
    pexists u
    pexists v
    pconstructor
    · phave equivalent : impCode(p, q, e) ↔ impCodeInL(p, q, e)
      · papply impCode_iff_in_L[p, q, e]
        · pexact lp
        · pexact lq
        · pexact le
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact code
    pconstructor
    · phave equivalent : extensionEntry(h, n, p, u) ↔ extensionEntryInL(h, n, p, u)
      · papply extensionEntry_iff_in_L[h, n, p, u]
        · pexact lh
        · pexact ln
        · pexact lp
        · pexact lu
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact first
    pconstructor
    · phave equivalent : extensionEntry(h, n, q, v) ↔ extensionEntryInL(h, n, q, v)
      · papply extensionEntry_iff_in_L[h, n, q, v]
        · pexact lh
        · pexact ln
        · pexact lq
        · pexact lv
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact last
    · phave equivalent :
        (∀ s, s ∈ r ↔ assignment(a, n, s) ∧
          (s ∈ u → s ∈ v)) ↔
        (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧
          (s ∈ u → s ∈ v))
      · papply impTruthSet_iff_in_L[a, n, r, u, v]
        · pexact la
        · pexact finite
        · pexact lr
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact truth
  · pright
    pright
    pright
    pright
    pintro denied
    papply all
    pintro p lp foundM
    papply foundM
    pintro m lm foundU
    papply foundU
    pintro u lu fields
    pcases fields with ⟨code, next, child, truth⟩
    phave successorM : successor(n, m)
    · phave equivalent : successor(n, m) ↔ successorInL(n, m)
      · papply successor_iff_in_L[n, m]
        · pexact ln
        · pexact lm
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact next
    phave finiteM : finiteOrdinal(m)
    · papply finiteOrdinal_successor[n, m]
      · pexact finite
      · pexact successorM
    papply denied[p]
    pexists m
    pexists u
    pconstructor
    · phave equivalent : allCode(p, e) ↔ allCodeInL(p, e)
      · papply allCode_iff_in_L[p, e]
        · pexact lp
        · pexact le
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact code
    pconstructor
    · pexact successorM
    pconstructor
    · phave equivalent : extensionEntry(h, m, p, u) ↔ extensionEntryInL(h, m, p, u)
      · papply extensionEntry_iff_in_L[h, m, p, u]
        · pexact lh
        · pexact lm
        · pexact lp
        · pexact lu
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact child
    · phave equivalent :
        (∀ s, s ∈ r ↔ assignment(a, n, s) ∧
          (∀ x t, x ∈ a → prependAssignment(s, x, t) →
          assignment(a, m, t) → t ∈ u)) ↔
        (∀ᴸ s, s ∈ r ↔ assignmentInL(a, n, s) ∧
          (∀ᴸ x t, x ∈ a → prependAssignmentInL(s, x, t) →
          assignmentInL(a, m, t) → t ∈ u))
      · papply allTruthSet_iff_in_L[a, n, r, m, u]
        · pexact la
        · pexact finite
        · pexact lr
        · pexact finiteM
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact truth

/-- An evaluation carried out in L is an ambient evaluation of the same formula and truth set. -/
fol_theorem formulaExtension_of_in_L : ZF ⊢ ∀ a n e r, L(a) → L(n) → L(e) → L(r) →
    formulaExtensionInL(a, n, e, r) → formulaExtension(a, n, e, r) := by
  pintro a n e r la ln le lr evaluation denied
  papply evaluation
  pintro h lh evidence
  pcases evidence with ⟨entry, rules⟩
  papply denied[h]
  pconstructor
  · phave equivalent : extensionEntry(h, n, e, r) ↔ extensionEntryInL(h, n, e, r)
    · papply extensionEntry_iff_in_L[h, n, e, r]
      · pexact lh
      · pexact ln
      · pexact le
      · pexact lr
    pcases equivalent with ⟨_, fromL⟩
    papply fromL
    pexact entry
  · pintro m p u child
    phave coordinates : L(m) ∧ L(p) ∧ L(u)
    · papply extensionEntry_coordinates_in_L[h, m, p, u]
      · pexact lh
      · pexact child
    pcases coordinates with ⟨lm, lp, lu⟩
    phave atM : ∀ᴸ p u, extensionEntryInL(h, m, p, u) →
        finiteOrdinalInL(m) ∧ extensionRuleInL(a, h, m, p, u)
    · papply rules[m]
      pexact lm
    phave atP : ∀ᴸ u, extensionEntryInL(h, m, p, u) →
        finiteOrdinalInL(m) ∧ extensionRuleInL(a, h, m, p, u)
    · papply atM[p]
      pexact lp
    phave valid : finiteOrdinalInL(m) ∧ extensionRuleInL(a, h, m, p, u)
    · papply atP[u]
      · pexact lu
      · phave equivalent : extensionEntry(h, m, p, u) ↔ extensionEntryInL(h, m, p, u)
        · papply extensionEntry_iff_in_L[h, m, p, u]
          · pexact lh
          · pexact lm
          · pexact lp
          · pexact lu
        pcases equivalent with ⟨toL, _⟩
        papply toL
        pexact child
    pcases valid with ⟨guardedFinite, rule⟩
    phave finite : finiteOrdinal(m)
    · phave equivalent : finiteOrdinal(m) ↔ finiteOrdinalInL(m)
      · papply finiteOrdinal_iff_in_L_forall[m]
        pexact lm
      pcases equivalent with ⟨_, fromL⟩
      papply fromL
      pexact guardedFinite
    pconstructor
    · pexact finite
    · papply extensionRule_of_in_L[a, h, m, p, u]
      · pexact la
      · pexact lh
      · pexact lp
      · pexact lu
      · pexact finite
      · pexact rule

end FOL.ZF

/-! ## Absoluteness of definable subsets and the definable powerset -/

namespace FOL.SetTheory

fol_def truthSetSection over SetTheory : formula of 4 := fun a p r b =>
  ∀ x, x ∈ b ↔ (x ∈ a ∧ ∃ s, prependAssignment(p, x, s) ∧ s ∈ r)

fol_def truthSetSectionInL over SetTheory : formula of 4 := fun a p r b =>
  ∀ᴸ x, x ∈ b ↔ (x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r))

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- A section of a constructible truth set has the same membership test inside and outside L. -/
fol_theorem truthSetSection_iff_in_L : ZF ⊢ ∀ a p r b,
    L(a) → L(p) → L(r) → L(b) →
    (truthSetSection(a, p, r, b) ↔ truthSetSectionInL(a, p, r, b)) := by
  pintro a p r b la lp lr lb
  phave rowIff : ∀ x, L(x) →
      ((∃ s, prependAssignment(p, x, s) ∧ s ∈ r) ↔
        (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r))
  · pintro x lx
    pconstructor
    · pintro found denied
      pcases found with ⟨s, prepend, member⟩
      phave ls : L(s)
      · papply transitive_L[r, s]
        · pexact lr
        · pexact member
      papply denied[s]
      · pexact ls
      · pconstructor
        · phave equivalent : prependAssignment(p, x, s) ↔ prependAssignmentInL(p, x, s)
          · papply prependAssignment_iff_in_L_forall[p, x, s]
            · pexact lp
            · pexact lx
            · pexact ls
          pcases equivalent with ⟨toL, _⟩
          papply toL
          pexact prepend
        · pexact member
    · pintro found denied
      papply found
      pintro s ls data
      pcases data with ⟨prepend, member⟩
      papply denied[s]
      pconstructor
      · phave equivalent : prependAssignment(p, x, s) ↔ prependAssignmentInL(p, x, s)
        · papply prependAssignment_iff_in_L_forall[p, x, s]
          · pexact lp
          · pexact lx
          · pexact ls
        pcases equivalent with ⟨_, fromL⟩
        papply fromL
        pexact prepend
      · pexact member
  phave atX : ∀ x, L(x) →
      (x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r) ↔
        x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r))
  · pintro x lx
    phave comparison : (∃ s, prependAssignment(p, x, s) ∧ s ∈ r) ↔
        (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r)
    · papply rowIff[x]
      pexact lx
    pcases comparison with ⟨toL, fromL⟩
    pconstructor
    · pintro data
      pcases data with ⟨member, row⟩
      pconstructor
      · pexact member
      · papply toL
        pexact row
    · pintro data
      pcases data with ⟨member, row⟩
      pconstructor
      · pexact member
      · papply fromL
        pexact row
  pconstructor
  · pintro external x lx
    phave comparison : x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r) ↔
        x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r)
    · papply atX[x]
      pexact lx
    pcases comparison with ⟨toL, fromL⟩
    pconstructor
    · pintro member
      papply toL
      papply external[x]
      pexact member
    · pintro found
      papply external[x]
      papply fromL
      pexact found
  · pintro internal x
    pconstructor
    · pintro member
      phave lx : L(x)
      · papply transitive_L[b, x]
        · pexact lb
        · pexact member
      phave truth : x ∈ b ↔ x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r)
      · papply internal[x]
        pexact lx
      phave comparison : x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r) ↔
          x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r)
      · papply atX[x]
        pexact lx
      pcases comparison with ⟨_, fromL⟩
      papply fromL
      papply truth
      pexact member
    · pintro found
      pcases found with ⟨member, row⟩
      phave lx : L(x)
      · papply transitive_L[a, x]
        · pexact la
        · pexact member
      phave truth : x ∈ b ↔ x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r)
      · papply internal[x]
        pexact lx
      phave comparison : x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r) ↔
          x ∈ a ∧ (∃ᴸ s, prependAssignmentInL(p, x, s) ∧ s ∈ r)
      · papply atX[x]
        pexact lx
      pcases comparison with ⟨toL, _⟩
      papply truth
      papply toL
      pconstructor
      · pexact member
      · pexact row

/-- A definition with constructible witnesses defines the same section outside L. -/
fol_theorem definableSubset_of_in_L : ZF ⊢ ∀ a b, L(a) → L(b) →
    definableSubsetInL(a, b) → definableSubset(a, b) := by
  pintro a b la lb defined denied
  papply defined
  pintro m lm foundP
  papply foundP
  pintro p lp foundN
  papply foundN
  pintro n ln foundE
  papply foundE
  pintro e le foundR
  papply foundR
  pintro r lr facts
  pcases facts with ⟨finiteM, params, next, finiteE, extension, equation⟩
  papply denied[m]
  pexists p
  pexists n
  pexists e
  pexists r
  pconstructor
  · phave equivalent : finiteOrdinal(m) ↔ finiteOrdinalInL(m)
    · papply finiteOrdinal_iff_in_L_forall[m]
      pexact lm
    pcases equivalent with ⟨_, fromL⟩
    papply fromL
    pexact finiteM
  pconstructor
  · phave equivalent : assignment(a, m, p) ↔ assignmentInL(a, m, p)
    · papply assignment_iff_in_L_forall[a, m, p]
      · pexact la
      · pexact lm
      · pexact lp
    pcases equivalent with ⟨_, fromL⟩
    papply fromL
    pexact params
  pconstructor
  · phave equivalent : successor(m, n) ↔ successorInL(m, n)
    · papply successor_iff_in_L[m, n]
      · pexact lm
      · pexact ln
    pcases equivalent with ⟨_, fromL⟩
    papply fromL
    pexact next
  pconstructor
  · phave equivalent : finiteOrdinal(e) ↔ finiteOrdinalInL(e)
    · papply finiteOrdinal_iff_in_L_forall[e]
      pexact le
    pcases equivalent with ⟨_, fromL⟩
    papply fromL
    pexact finiteE
  pconstructor
  · papply formulaExtension_of_in_L[a, n, e, r]
    · pexact la
    · pexact ln
    · pexact le
    · pexact lr
    · pexact extension
  · phave equivalent : truthSetSection(a, p, r, b) ↔ truthSetSectionInL(a, p, r, b)
    · papply truthSetSection_iff_in_L[a, p, r, b]
      · pexact la
      · pexact lp
      · pexact lr
      · pexact lb
    pcases equivalent with ⟨_, fromL⟩
    papply fromL
    pexact equation

/-- If L contains a section, its ambient membership equation determines that section uniquely. -/
fol_theorem section_constructible_of_exists_in_L : ZF ⊢ sectionExistenceInL →
    ∀ a p r b, L(a) → L(p) → L(r) → truthSetSection(a, p, r, b) →
      L(b) ∧ truthSetSectionInL(a, p, r, b) := by
  pintro sections a p r b la lp lr members
  phave atA : sectionExistsAtInL(a)
  · papply sections[a]
    pexact la
  phave atP : ∀ᴸ r, ∃ᴸ c, truthSetSectionInL(a, p, r, c)
  · papply atA[p]
    pexact lp
  phave internalExists : ∃ᴸ c, truthSetSectionInL(a, p, r, c)
  · papply atP[r]
    pexact lr
  phave externalExists : ∃ c, L(c) ∧ truthSetSectionInL(a, p, r, c)
  · pintro denied
    papply internalExists
    pintro c lc equation
    papply denied[c]
    pconstructor
    · pexact lc
    · pexact equation
  pcases externalExists with ⟨c, lc, equation⟩
  phave other : truthSetSection(a, p, r, c)
  · phave equivalent : truthSetSection(a, p, r, c) ↔ truthSetSectionInL(a, p, r, c)
    · papply truthSetSection_iff_in_L[a, p, r, c]
      · pexact la
      · pexact lp
      · pexact lr
      · pexact lc
    pcases equivalent with ⟨_, fromL⟩
    papply fromL
    pexact equation
  phave same : b = c
  · papply ZF.extensionality[b, c]
    pintro x
    pconstructor
    · pintro member
      papply other[x]
      papply members[x]
      pexact member
    · pintro member
      papply members[x]
      papply other[x]
      pexact member
  psubst same
  pconstructor
  · pexact lc
  · pexact equation

/-- An ambient definable subset of a constructible domain lies in L and has an internal
definition if evaluation and section formation hold there. -/
fol_theorem definableSubset_in_L_of_sections_and_evaluation : ZF ⊢
    sectionExistenceInL → evaluationCorrectInL →
    ∀ a b, L(a) → definableSubset(a, b) → L(b) ∧ definableSubsetInL(a, b) := by
  pintro sections evaluate a b la defined
  pcases defined with ⟨m, p, n, e, r, finiteM, params, next, finiteE, extension, members⟩
  phave lm : L(m)
  · papply ordinal_constructible[m]
    pcases finiteM with ⟨ord, _⟩
    pexact ord
  phave lp : L(p)
  · papply assignment_constructible[a, m, p]
    · pexact la
    · pexact finiteM
    · pexact params
  phave ln : L(n)
  · papply successor_constructible[m, n]
    · pexact lm
    · pexact next
  phave le : L(e)
  · papply ordinal_constructible[e]
    pcases finiteE with ⟨ord, _⟩
    pexact ord
  phave truth : L(r) ∧ formulaExtensionInL(a, n, e, r)
  · papply evaluate[a, n, e, r]
    · pexact la
    · pexact extension
  pcases truth with ⟨lr, internalExtension⟩
  phave result : L(b) ∧ truthSetSectionInL(a, p, r, b)
  · phave compare : ∀ a p r b, L(a) → L(p) → L(r) → truthSetSection(a, p, r, b) →
        L(b) ∧ truthSetSectionInL(a, p, r, b)
    · papply section_constructible_of_exists_in_L
      pexact sections
    papply compare[a, p, r, b]
    · pexact la
    · pexact lp
    · pexact lr
    · pexact members
  pcases result with ⟨lb, internalMembers⟩
  pconstructor
  · pexact lb
  · pintro deniedM
    papply deniedM[m]
    · pexact lm
    · pintro deniedP
      papply deniedP[p]
      · pexact lp
      · pintro deniedN
        papply deniedN[n]
        · pexact ln
        · pintro deniedE
          papply deniedE[e]
          · pexact le
          · pintro deniedR
            papply deniedR[r]
            · pexact lr
            · pconstructor
              · phave equivalent : finiteOrdinal(m) ↔ finiteOrdinalInL(m)
                · papply finiteOrdinal_iff_in_L_forall[m]
                  pexact lm
                pcases equivalent with ⟨toL, _⟩
                papply toL
                pexact finiteM
              pconstructor
              · phave equivalent : assignment(a, m, p) ↔ assignmentInL(a, m, p)
                · papply assignment_iff_in_L_forall[a, m, p]
                  · pexact la
                  · pexact lm
                  · pexact lp
                pcases equivalent with ⟨toL, _⟩
                papply toL
                pexact params
              pconstructor
              · phave equivalent : successor(m, n) ↔ successorInL(m, n)
                · papply successor_iff_in_L[m, n]
                  · pexact lm
                  · pexact ln
                pcases equivalent with ⟨toL, _⟩
                papply toL
                pexact next
              pconstructor
              · phave equivalent : finiteOrdinal(e) ↔ finiteOrdinalInL(e)
                · papply finiteOrdinal_iff_in_L_forall[e]
                  pexact le
                pcases equivalent with ⟨toL, _⟩
                papply toL
                pexact finiteE
              pconstructor
              · pexact internalExtension
              · pexact internalMembers

/-- With internal evaluation and section formation, an internal definable powerset has all
and only the ambient definable subsets of its domain. -/
fol_theorem definablePowerset_correct_in_L_of_sections_and_evaluation : ZF ⊢
    sectionExistenceInL → evaluationCorrectInL → definablePowersetCorrectInL := by
  pintro sections evaluate a d la ld powers
  phave downward : ∀ a b, L(a) → definableSubset(a, b) → L(b) ∧ definableSubsetInL(a, b)
  · papply definableSubset_in_L_of_sections_and_evaluation
    · pexact sections
    · pexact evaluate
  pintro b
  pconstructor
  · pintro member
    phave lb : L(b)
    · papply transitive_L[d, b]
      · pexact ld
      · pexact member
    phave definition : b ∈ d ↔ definableSubsetInL(a, b)
    · papply powers[b]
      pexact lb
    papply definableSubset_of_in_L[a, b]
    · pexact la
    · pexact lb
    · papply definition
      pexact member
  · pintro defined
    phave result : L(b) ∧ definableSubsetInL(a, b)
    · papply downward[a, b]
      · pexact la
      · pexact defined
    pcases result with ⟨lb, internal⟩
    phave definition : b ∈ d ↔ definableSubsetInL(a, b)
    · papply powers[b]
      pexact lb
    papply definition
    pexact internal

end FOL.ZF

end
