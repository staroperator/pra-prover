module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Satisfaction

/-!
# Absoluteness of evaluation histories and the definable powerset in L

This module compares internal evaluation histories and definable subsets computed inside `L`
with their ambient counterparts in ZF. Once `L` satisfies the relativized evaluation and
section-existence sentences, internal and ambient truth sets agree by induction on formula
codes, so `(definablePowerset)^L` computes the ambient definable powerset of every constructible
set. The main theorem, `ZF.definablePowerset_correct_in_L_of_sections_and_evaluation`, shows
that `definablePowersetInL a d` agrees with `definablePowerset a d` for every `a, d ∈ L`.
-/

pra

/-!
## Internal evaluation histories from evaluation operations
`ZF.evaluationCorrect_of_operations` derives internal evaluation histories for all formula
codes over constructible domains from `evaluationOperationsInL`.
-/

namespace FOL.ZF

open SetTheory

fol_theorem extensionRule_code_constructible : ZF ⊢ ∀ a h n e r,
    extensionRule a h n e r → L(e) := by
  pintro a h n e r rule
  papply ordinal_constructible(e)
  phave finite : finiteOrdinal e
  · pcases rule with zero | top | eq | mem | imp | conj | disj | all | ex
    · pexact finiteOrdinal_empty(e)[and_left[zero]]
    · pcases and_left[top] with ⟨z, empty, next⟩
      pexact finiteOrdinal_successor(z, e)[finiteOrdinal_empty(z)[empty], next]
    · pcases eq with ⟨i, j, code, _⟩
      pexact finiteOrdinal_of_equalCode(i, j, e)[code]
    · pcases mem with ⟨i, j, code, _⟩
      pexact finiteOrdinal_of_memCode(i, j, e)[code]
    · pcases imp with ⟨p, q, u, v, code, _⟩
      pexact finiteOrdinal_of_impCode(p, q, e)[code]
    · pcases conj with ⟨p, q, _, _, code, _⟩
      pexact finiteOrdinal_of_conjCode(p, q, e)[code]
    · pcases disj with ⟨p, q, _, _, code, _⟩
      pexact finiteOrdinal_of_disjCode(p, q, e)[code]
    · pcases all with ⟨p, m, u, code, _⟩
      pexact finiteOrdinal_of_allCode(p, e)[code]
    · pcases ex with ⟨p, _, _, code, _⟩
      pexact finiteOrdinal_of_exCode(p, e)[code]
  pexact and_left[finite]

fol_theorem evaluationOperations_at : ZF ⊢ evaluationOperationsInL → ∀ a n e, L(a) → L(n) → L(e) →
    finiteOrdinal n → emptyEvaluationInL a n e ∧ verumEvaluationInL a n e ∧
    equalEvaluationInL a n e ∧ memberEvaluationInL a n e ∧ impEvaluationInL a n e ∧
    conjEvaluationInL a n e ∧ disjEvaluationInL a n e ∧
    allEvaluationInL a n e ∧ exEvaluationInL a n e := by
  pintro operations a n e la ln le finite
  phave finiteInL := and_left[finiteOrdinal_iff_in_L_forall(n)[ln], finite]
  pexact operations(a)[la](n)[ln](e)[le][finiteInL]

fol_theorem verumEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r, verumEvaluationInL a n e →
    L(a) → finiteOrdinal n → L(e) → verumCode e → (∀ s, s ∈ r ↔ assignment a n s) →
    L(r) ∧ formulaExtensionInL a n e r := by
  pintro a n e r operation la finite le code truth
  phave existsSet := operation[and_left[verumCode_iff_in_L(e)[le], code]]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[verumTruthSet_iff_in_L(a, n, w)[la, finite, lw], internal]
  phave same := (truthSet_unique (fun s => assignment a n s))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

fol_theorem equalEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r i j, equalEvaluationInL a n e →
    L(a) → finiteOrdinal n → L(e) → L(i) → L(j) → equalCode i j e → i ∈ n → j ∈ n → (∀ s, s
        ∈ r
    ↔ assignment a n s ∧ equalEntries s i j) → L(r) ∧ formulaExtensionInL a n e r := by
  pintro a n e r i j operation la finite le li lj code hi hj truth
  phave internalCode := and_left[equalCode_iff_in_L(i, j, e)[li, lj, le], code]
  phave existsSet := operation(i)[li](j)[lj][internalCode, hi, hj]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[equalTruthSet_iff_in_L(a, n, w, i, j)[la, finite, lw, li, lj],
      internal]
  phave same : w = r :=
    (truthSet_unique (fun s => (assignment a n s) ∧ (equalEntries s i j)))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

fol_theorem memberEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r i j, memberEvaluationInL a n e
    → L(a) → finiteOrdinal n → L(e) → L(i) → L(j) → memCode i j e → i ∈ n → j ∈ n → (∀ s, s
        ∈ r
    ↔ assignment a n s ∧ memberEntries s i j) → L(r) ∧ formulaExtensionInL a n e r := by
  pintro a n e r i j operation la finite le li lj code hi hj truth
  phave internalCode := and_left[memCode_iff_in_L(i, j, e)[li, lj, le], code]
  phave existsSet := operation(i)[li](j)[lj][internalCode, hi, hj]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[memTruthSet_iff_in_L(a, n, w, i, j)[la, finite, lw, li, lj], internal]
  phave same : w = r :=
    (truthSet_unique (fun s => (assignment a n s) ∧ (memberEntries s i j)))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

fol_theorem impEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r p q u v, impEvaluationInL a n e →
    L(a) → finiteOrdinal n → L(e) → L(p) → L(q) → L(u) → L(v) → impCode p q e →
    formulaExtensionInL a n p u → formulaExtensionInL a n q v → (∀ s, s ∈ r ↔ assignment a n s
        ∧ (s ∈ u → s ∈ v)) → L(r) ∧ formulaExtensionInL a n e r := by
  pintro a n e r p q u v operation la finite le lp lq lu lv code left right truth
  phave internalCode := and_left[impCode_iff_in_L(p, q, e)[lp, lq, le], code]
  phave existsSet := operation(p)[lp](q)[lq](u)[lu](v)[lv][internalCode, left, right]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[impTruthSet_iff_in_L(a, n, w, u, v)[la, finite, lw], internal]
  phave same : w = r :=
    (truthSet_unique (fun s => assignment a n s ∧ (s ∈ u → s ∈ v)))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

fol_theorem conjEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r p q u v, conjEvaluationInL a n e →
    L(a) → finiteOrdinal n → L(e) → L(p) → L(q) → L(u) → L(v) → conjCode p q e →
    formulaExtensionInL a n p u → formulaExtensionInL a n q v → (∀ s, s ∈ r ↔ assignment a n s
        ∧ (s ∈ u ∧ s ∈ v)) → L(r) ∧ formulaExtensionInL a n e r := by
  pintro a n e r p q u v operation la finite le lp lq lu lv code left right truth
  phave internalCode := and_left[conjCode_iff_in_L(p, q, e)[lp, lq, le], code]
  phave existsSet := operation(p)[lp](q)[lq](u)[lu](v)[lv][internalCode, left, right]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[conjTruthSet_iff_in_L(a, n, w, u, v)[la, finite, lw], internal]
  phave same : w = r :=
    (truthSet_unique (fun s => assignment a n s ∧ (s ∈ u ∧ s ∈ v)))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

fol_theorem disjEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r p q u v, disjEvaluationInL a n e →
    L(a) → finiteOrdinal n → L(e) → L(p) → L(q) → L(u) → L(v) → disjCode p q e →
    formulaExtensionInL a n p u → formulaExtensionInL a n q v → (∀ s, s ∈ r ↔ assignment a n s
        ∧ (s ∈ u ∨ s ∈ v)) → L(r) ∧ formulaExtensionInL a n e r := by
  pintro a n e r p q u v operation la finite le lp lq lu lv code left right truth
  phave internalCode := and_left[disjCode_iff_in_L(p, q, e)[lp, lq, le], code]
  phave existsSet := operation(p)[lp](q)[lq](u)[lu](v)[lv][internalCode, left, right]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[disjTruthSet_iff_in_L(a, n, w, u, v)[la, finite, lw], internal]
  phave same : w = r :=
    (truthSet_unique (fun s => assignment a n s ∧ (s ∈ u ∨ s ∈ v)))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

fol_theorem allEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r p m u, allEvaluationInL a n e →
    L(a) → finiteOrdinal n → L(e) → L(p) → L(m) → L(u) → finiteOrdinal m → allCode p e →
    successor n m → formulaExtensionInL a m p u → (∀ s, s ∈ r ↔ assignment a n s ∧ ∀ x t,
    x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u) → L(r) ∧
    formulaExtensionInL a n e r := by
  pintro a n e r p m u operation la finite le lp lm lu fm code next child truth
  phave internalCode := and_left[allCode_iff_in_L(p, e)[lp, le], code]
  phave ln : L(n) := ordinal_constructible(n)[and_left[finite]]
  phave internalNext := and_left[successor_iff_in_L(n, m)[ln, lm], next]
  phave existsSet := operation(p)[lp](m)[lm](u)[lu][internalCode, internalNext, child]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[allTruthSet_iff_in_L(a, n, w, m, u)[la, finite, lw, fm], internal]
  phave same : w = r := (truthSet_unique (fun s => assignment a n s ∧
      ∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

fol_theorem exEvaluation_identifies_truth_set : ZF ⊢ ∀ a n e r p m u, exEvaluationInL a n e →
    L(a) → finiteOrdinal n → L(e) → L(p) → L(m) → L(u) → finiteOrdinal m → exCode p e →
    successor n m → formulaExtensionInL a m p u →
      (∀ s, s ∈ r ↔ assignment a n s ∧
        ∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u) → L(r) ∧
    formulaExtensionInL a n e r := by
  pintro a n e r p m u operation la finite le lp lm lu fm code next child truth
  phave internalCode := and_left[exCode_iff_in_L(p, e)[lp, le], code]
  phave ln : L(n) := ordinal_constructible(n)[and_left[finite]]
  phave internalNext := and_left[successor_iff_in_L(n, m)[ln, lm], next]
  phave existsSet := operation(p)[lp](m)[lm](u)[lu][internalCode, internalNext, child]
  pcontradiction
  pintro missing
  papply existsSet
  pintro w lw ⟨history, internal⟩
  phave ambient := and_right[exTruthSet_iff_in_L(a, n, w, m, u)[la, finite, lw, fm], internal]
  phave same : w = r := (truthSet_unique (fun s => assignment a n s ∧
      ∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u))(w, r)[ambient, truth]
  papply missing
  prw [← same]
  pexact ⟨lw, history⟩

/-- A justified evaluation on a constructible domain has its truth set and a history in L. -/
fol_theorem evaluationCorrect_of_operations : ZF ⊢ evaluationOperationsInL →
    evaluationCorrectInL := by
  pintro operations
  phave byCode : ∀ a n e r, formulaExtension a n e r → L(a) →
      L(r) ∧ formulaExtensionInL a n e r
  · pintro a n e r evaluation
    pinduction a n e r using formulaExtension_induction
    · pintro a n e r h finite rule earlier la
      phave le := extensionRule_code_constructible(a, h, n, e, r)[rule]
      phave ln : L(n) := ordinal_constructible(n)[and_left[finite]]
      pcases evaluationOperations_at[operations](a, n, e)[la, ln, le, finite]
          with ⟨emptyOp, topOp, equalOp, memOp, impOp, conjOp, disjOp, allOp, exOp⟩
      pcases rule with zero | top | equality | member | implies | conj | disj | universal | ex
      · pcases zero with ⟨empty, emptySet⟩
        prw [eq_of_empty(r, e)[emptySet, empty]]
        pexact ⟨le, emptyOp[and_left[empty_iff_in_L(e)[le], empty]]⟩
      · pcases top with ⟨code, truth⟩
        pexact verumEvaluation_identifies_truth_set(a, n, e, r)[topOp, la, finite, le, code, truth]
      · pcases equality with ⟨i, j, code, hi, hj, truth⟩
        pexact equalEvaluation_identifies_truth_set(a, n, e, r, i, j)[equalOp, la, finite, le,
            transitive_L(n, i)[ln, hi], transitive_L(n, j)[ln, hj], code, hi, hj, truth]
      · pcases member with ⟨i, j, code, hi, hj, truth⟩
        pexact memberEvaluation_identifies_truth_set(a, n, e, r, i, j)[memOp, la, finite, le,
            transitive_L(n, i)[ln, hi], transitive_L(n, j)[ln, hj], code, hi, hj, truth]
      · pcases implies with ⟨p, q, u, v, code, left, right, truth⟩
        pcases impCode_children_mem(p, q, e)[code] with ⟨hp, hq⟩
        pcases earlier(n, p, u)[left, hp, la] with ⟨lu, historyP⟩
        pcases earlier(n, q, v)[right, hq, la] with ⟨lv, historyQ⟩
        pexact impEvaluation_identifies_truth_set(a, n, e, r, p, q, u, v)[impOp, la, finite, le,
            transitive_L(e, p)[le, hp], transitive_L(e, q)[le, hq], lu, lv, code, historyP,
            historyQ, truth]
      · pcases conj with ⟨p, q, u, v, code, left, right, truth⟩
        pcases conjCode_children_mem(p, q, e)[code] with ⟨hp, hq⟩
        pcases earlier(n, p, u)[left, hp, la] with ⟨lu, historyP⟩
        pcases earlier(n, q, v)[right, hq, la] with ⟨lv, historyQ⟩
        pexact conjEvaluation_identifies_truth_set(a, n, e, r, p, q, u, v)[conjOp, la, finite, le,
            transitive_L(e, p)[le, hp], transitive_L(e, q)[le, hq], lu, lv, code, historyP,
            historyQ, truth]
      · pcases disj with ⟨p, q, u, v, code, left, right, truth⟩
        pcases disjCode_children_mem(p, q, e)[code] with ⟨hp, hq⟩
        pcases earlier(n, p, u)[left, hp, la] with ⟨lu, historyP⟩
        pcases earlier(n, q, v)[right, hq, la] with ⟨lv, historyQ⟩
        pexact disjEvaluation_identifies_truth_set(a, n, e, r, p, q, u, v)[disjOp, la, finite, le,
            transitive_L(e, p)[le, hp], transitive_L(e, q)[le, hq], lu, lv, code, historyP,
            historyQ, truth]
      · pcases universal with ⟨p, m, u, code, next, child, truth⟩
        phave small := allCode_child_mem(p, e)[code]
        phave fm : finiteOrdinal m := finiteOrdinal_successor(n, m)[finite, next]
        pcases earlier(m, p, u)[child, small, la] with ⟨lu, history⟩
        pexact allEvaluation_identifies_truth_set(a, n, e, r, p, m, u)[allOp, la, finite, le,
            transitive_L(e, p)[le,
            small], ordinal_constructible(m)[and_left[fm]], lu, fm, code, next,
            history, truth]
      · pcases ex with ⟨p, m, u, code, next, child, truth⟩
        phave small := exCode_child_mem(p, e)[code]
        phave fm : finiteOrdinal m := finiteOrdinal_successor(n, m)[finite, next]
        pcases earlier(m, p, u)[child, small, la] with ⟨lu, history⟩
        pexact exEvaluation_identifies_truth_set(a, n, e, r, p, m, u)[exOp, la, finite, le,
            transitive_L(e, p)[le,
            small], ordinal_constructible(m)[and_left[fm]], lu, fm, code, next,
            history, truth]
    · pexact evaluation
  pintro a n e r la extension
  pexact byCode(a, n, e, r)[extension, la]

end FOL.ZF

/-!
## Soundness of internal evaluation histories
`ZF.formulaExtension_of_in_L` proves that any internal evaluation history in `L` is also a
valid ambient evaluation history.
-/

namespace FOL.ZF

open SetTheory

/-- Each rule for a constructible history and truth set holds in the ambient universe. -/
fol_theorem extensionRule_of_in_L : ZF ⊢ ∀ a h n e r,
    L(a) → L(h) → L(e) → L(r) → finiteOrdinal n → extensionRuleInL a h n e r →
      extensionRule a h n e r := by
  pintro a h n e r la lh le lr finite rule
  phave ln : L(n) := ordinal_constructible(n)[and_left[finite]]
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · pleft
    pcases bot with ⟨code, truth⟩
    pexact ⟨and_right[empty_iff_in_L(e)[le], code], and_right[empty_iff_in_L(r)[lr], truth]⟩
  · pright
    pleft
    pcases top with ⟨code, truth⟩
    pexact ⟨and_right[verumCode_iff_in_L(e)[le], code],
        and_right[verumTruthSet_iff_in_L(a, n, r)[la, finite, lr], truth]⟩
  · pright
    pright
    pleft
    pintro denied
    papply eq
    pintro i li found
    papply found
    pintro j lj ⟨code, hi, hj, truth⟩
    papply denied(i)
    pexact ⟨j, and_right[equalCode_iff_in_L(i, j, e)[li, lj, le], code], hi, hj,
        and_right[equalTruthSet_iff_in_L(a, n, r, i, j)[la, finite, lr, li, lj], truth]⟩
  · pright
    pright
    pright
    pleft
    pintro denied
    papply mem
    pintro i li found
    papply found
    pintro j lj ⟨code, hi, hj, truth⟩
    papply denied(i)
    pexact ⟨j, and_right[memCode_iff_in_L(i, j, e)[li, lj, le], code], hi, hj,
        and_right[memTruthSet_iff_in_L(a, n, r, i, j)[la, finite, lr, li, lj], truth]⟩
  · pright
    pright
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
    pintro v lv ⟨code, first, last, truth⟩
    papply denied(p)
    pexists q, u, v
    pexact ⟨and_right[impCode_iff_in_L(p, q, e)[lp, lq, le], code],
        and_right[extensionEntry_iff_in_L(h, n, p, u)[lh, ln, lp, lu], first],
        and_right[extensionEntry_iff_in_L(h, n, q, v)[lh, ln, lq, lv], last],
        and_right[impTruthSet_iff_in_L(a, n, r, u, v)[la, finite, lr], truth]⟩
  · pright
    pright
    pright
    pright
    pright
    pleft
    pintro denied
    papply conj
    pintro p lp foundQ
    papply foundQ
    pintro q lq foundU
    papply foundU
    pintro u lu foundV
    papply foundV
    pintro v lv ⟨code, first, last, truth⟩
    papply denied(p)
    pexists q, u, v
    pexact ⟨and_right[conjCode_iff_in_L(p, q, e)[lp, lq, le], code],
        and_right[extensionEntry_iff_in_L(h, n, p, u)[lh, ln, lp, lu], first],
        and_right[extensionEntry_iff_in_L(h, n, q, v)[lh, ln, lq, lv], last],
        and_right[conjTruthSet_iff_in_L(a, n, r, u, v)[la, finite, lr], truth]⟩
  · pright
    pright
    pright
    pright
    pright
    pright
    pleft
    pintro denied
    papply disj
    pintro p lp foundQ
    papply foundQ
    pintro q lq foundU
    papply foundU
    pintro u lu foundV
    papply foundV
    pintro v lv ⟨code, first, last, truth⟩
    papply denied(p)
    pexists q, u, v
    pexact ⟨and_right[disjCode_iff_in_L(p, q, e)[lp, lq, le], code],
        and_right[extensionEntry_iff_in_L(h, n, p, u)[lh, ln, lp, lu], first],
        and_right[extensionEntry_iff_in_L(h, n, q, v)[lh, ln, lq, lv], last],
        and_right[disjTruthSet_iff_in_L(a, n, r, u, v)[la, finite, lr], truth]⟩
  · pright
    pright
    pright
    pright
    pright
    pright
    pright
    pleft
    pintro denied
    papply all
    pintro p lp foundM
    papply foundM
    pintro m lm foundU
    papply foundU
    pintro u lu ⟨code, next, child, truth⟩
    phave successorM : successor n m := and_right[successor_iff_in_L(n, m)[ln, lm], next]
    phave finiteM := finiteOrdinal_successor(n, m)[finite, successorM]
    papply denied(p)
    pexists m, u
    pexact ⟨and_right[allCode_iff_in_L(p, e)[lp, le], code], successorM,
        and_right[extensionEntry_iff_in_L(h, m, p, u)[lh, lm, lp, lu], child],
        and_right[allTruthSet_iff_in_L(a, n, r, m, u)[la, finite, lr, finiteM], truth]⟩
  · pright
    pright
    pright
    pright
    pright
    pright
    pright
    pright
    pintro denied
    papply ex
    pintro p lp foundM
    papply foundM
    pintro m lm foundU
    papply foundU
    pintro u lu ⟨code, next, child, truth⟩
    phave successorM : successor n m := and_right[successor_iff_in_L(n, m)[ln, lm], next]
    phave finiteM := finiteOrdinal_successor(n, m)[finite, successorM]
    papply denied(p)
    pexists m, u
    pexact ⟨and_right[exCode_iff_in_L(p, e)[lp, le], code], successorM,
        and_right[extensionEntry_iff_in_L(h, m, p, u)[lh, lm, lp, lu], child],
        and_right[exTruthSet_iff_in_L(a, n, r, m, u)[la, finite, lr, finiteM], truth]⟩

/-- An evaluation carried out in L is an ambient evaluation of the same formula and truth set. -/
fol_theorem formulaExtension_of_in_L : ZF ⊢ ∀ a n e r, L(a) → L(n) → L(e) → L(r) →
    formulaExtensionInL a n e r → formulaExtension a n e r := by
  pintro a n e r la ln le lr evaluation denied
  papply evaluation
  pintro h lh ⟨entry, rules⟩
  papply denied(h)
  pconstructor
  · pexact and_right[extensionEntry_iff_in_L(h, n, e, r)[lh, ln, le, lr], entry]
  · pintro m p u child
    pcases extensionEntry_coordinates_in_L(h, m, p, u)[lh, child] with ⟨lm, lp, lu⟩
    phave internalChild := and_left[extensionEntry_iff_in_L(h, m, p, u)[lh, lm, lp, lu], child]
    pcases rules(m)[lm](p)[lp](u)[lu][internalChild] with ⟨guardedFinite, rule⟩
    phave finite := and_right[finiteOrdinal_iff_in_L_forall(m)[lm], guardedFinite]
    pexact ⟨finite, extensionRule_of_in_L(a, h, m, p, u)[la, lh, lp, lu, finite, rule]⟩

end FOL.ZF

/-!
## Absoluteness of definable subsets and the definable powerset
- `ZF.definableSubset_of_in_L` and `ZF.definableSubset_in_L_of_sections_and_evaluation` show
  that internal and ambient `definableSubset` agree on constructible sets.
- `ZF.definablePowerset_correct_in_L_of_sections_and_evaluation` concludes that
  `definablePowersetInL a d` coincides with `definablePowerset a d` for every `a, d ∈ L`.
-/

namespace FOL.SetTheory

fol_def truthSetSection over SetTheory : formula of 4 := fun a p r b =>
  ∀ x, x ∈ b ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r

fol_def truthSetSectionInL over SetTheory : formula of 4 := fun a p r b =>
  ∀ᴸ x, x ∈ b ↔ x ∈ a ∧ ∃ᴸ s, prependAssignmentInL p x s ∧ s ∈ r

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- A section of a constructible truth set has the same membership test inside and outside L. -/
fol_theorem truthSetSection_iff_in_L : ZF ⊢ ∀ a p r b,
    L(a) → L(p) → L(r) → L(b) →
    (truthSetSection(a, p, r, b) ↔ truthSetSectionInL(a, p, r, b)) := by
  pintro a p r b la lp lr lb
  phave rowIff : ∀ x, L(x) →
      ((∃ s, prependAssignment p x s ∧ s ∈ r) ↔
        ∃ᴸ s, prependAssignmentInL p x s ∧ s ∈ r)
  · pintro x lx
    pconstructor
    · pintro ⟨s, prepend, member⟩ denied
      phave ls := transitive_L(r, s)[lr, member]
      papply denied(s)[ls]
      pexact ⟨and_left[prependAssignment_iff_in_L_forall(p, x, s)[lp, lx, ls], prepend], member⟩
    · pintro found denied
      papply found
      pintro s ls ⟨prepend, member⟩
      papply denied(s)
      pexact ⟨and_right[prependAssignment_iff_in_L_forall(p, x, s)[lp, lx, ls], prepend], member⟩
  phave atX : ∀ x, L(x) →
      (x ∈ a ∧ (∃ s, prependAssignment p x s ∧ s ∈ r) ↔
        x ∈ a ∧ ∃ᴸ s, prependAssignmentInL p x s ∧ s ∈ r)
  · pintro x lx
    phave comparison := rowIff(x)[lx]
    pconstructor
    · pintro ⟨member, row⟩
      pexact ⟨member, and_left[comparison, row]⟩
    · pintro ⟨member, row⟩
      pexact ⟨member, and_right[comparison, row]⟩
  pconstructor
  · pintro external x lx
    phave comparison := atX(x)[lx]
    pconstructor
    · pintro member
      pexact and_left[comparison, and_left[external(x), member]]
    · pintro found
      pexact and_right[external(x), and_right[comparison, found]]
  · pintro internal x
    pconstructor
    · pintro member
      phave lx := transitive_L(b, x)[lb, member]
      pexact and_right[atX(x)[lx], and_left[internal(x)[lx], member]]
    · pintro found
      phave lx := transitive_L(a, x)[la, and_left[found]]
      pexact and_right[internal(x)[lx], and_left[atX(x)[lx], found]]

/-- A definition with constructible witnesses defines the same section outside L. -/
fol_theorem definableSubset_of_in_L : ZF ⊢ ∀ a b, L(a) → L(b) →
    definableSubsetInL a b → definableSubset a b := by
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
  pintro r lr ⟨finiteM, params, next, finiteE, extension, equation⟩
  papply denied(m)
  pexists p, n, e, r
  pexact ⟨and_right[finiteOrdinal_iff_in_L_forall(m)[lm], finiteM],
      and_right[assignment_iff_in_L_forall(a, m, p)[la, lm, lp], params],
      and_right[successor_iff_in_L(m, n)[lm, ln], next],
      and_right[finiteOrdinal_iff_in_L_forall(e)[le], finiteE],
      formulaExtension_of_in_L(a, n, e, r)[la, ln, le, lr, extension],
      and_right[truthSetSection_iff_in_L(a, p, r, b)[la, lp, lr, lb], equation]⟩

/-- If L contains a section, its ambient membership equation determines that section uniquely. -/
fol_theorem section_constructible_of_exists_in_L : ZF ⊢ sectionExistenceInL →
    ∀ a p r b, L(a) → L(p) → L(r) → truthSetSection(a, p, r, b) →
      L(b) ∧ truthSetSectionInL(a, p, r, b) := by
  pintro sections a p r b la lp lr members
  phave internalExists := sections(a)[la](p)[lp](r)[lr]
  phave externalExists : ∃ c, L(c) ∧ truthSetSectionInL(a, p, r, c)
  · pintro denied
    papply internalExists
    pintro c lc equation
    pexact denied(c)[⟨lc, equation⟩]
  pcases externalExists with ⟨c, lc, equation⟩
  phave other := and_right[truthSetSection_iff_in_L(a, p, r, c)[la, lp, lr, lc], equation]
  phave same : b = c
  · papply ZF.extensionality(b, c)
    pintro x
    pconstructor
    · pintro member
      pexact and_right[other(x), and_left[members(x), member]]
    · pintro member
      pexact and_right[members(x), and_left[other(x), member]]
  psubst same
  pexact ⟨lc, equation⟩

/-- An ambient definable subset of a constructible domain lies in L and has an internal
definition if evaluation and section formation hold there. -/
fol_theorem definableSubset_in_L_of_sections_and_evaluation : ZF ⊢
    sectionExistenceInL → evaluationCorrectInL →
    ∀ a b, L(a) → definableSubset a b → L(b) ∧ definableSubsetInL a b := by
  pintro sections evaluate a b la defined
  pcases defined with ⟨m, p, n, e, r, finiteM, params, next, finiteE, extension, members⟩
  phave lm : L(m) := ordinal_constructible(m)[and_left[finiteM]]
  phave lp : L(p) := assignment_constructible(a, m, p)[la, finiteM, params]
  phave ln : L(n) := successor_constructible(m, n)[lm, next]
  phave le : L(e) := ordinal_constructible(e)[and_left[finiteE]]
  pcases evaluate(a, n, e, r)[la, extension] with ⟨lr, internalExtension⟩
  pcases section_constructible_of_exists_in_L[sections](a, p, r, b)[la, lp, lr, members]
      with ⟨lb, internalMembers⟩
  pconstructor
  · pexact lb
  · pintro deniedM
    papply deniedM(m)[lm]
    pintro deniedP
    papply deniedP(p)[lp]
    pintro deniedN
    papply deniedN(n)[ln]
    pintro deniedE
    papply deniedE(e)[le]
    pintro deniedR
    papply deniedR(r)[lr]
    pexact ⟨and_left[finiteOrdinal_iff_in_L_forall(m)[lm], finiteM],
        and_left[assignment_iff_in_L_forall(a, m, p)[la, lm, lp], params],
        and_left[successor_iff_in_L(m, n)[lm, ln], next],
        and_left[finiteOrdinal_iff_in_L_forall(e)[le], finiteE], internalExtension, internalMembers⟩

/-- With internal evaluation and section formation, an internal definable powerset has all
and only the ambient definable subsets of its domain. -/
fol_theorem definablePowerset_correct_in_L_of_sections_and_evaluation : ZF ⊢
    sectionExistenceInL → evaluationCorrectInL → definablePowersetCorrectInL := by
  pintro sections evaluate a d la ld powers
  phave downward := definableSubset_in_L_of_sections_and_evaluation[sections, evaluate]
  pintro b
  pconstructor
  · pintro member
    phave lb := transitive_L(d, b)[ld, member]
    pexact definableSubset_of_in_L(a, b)[la, lb, and_left[powers(b)[lb], member]]
  · pintro defined
    pcases downward(a, b)[la, defined] with ⟨lb, internal⟩
    pexact and_right[powers(b)[lb], internal]

end FOL.ZF

end
