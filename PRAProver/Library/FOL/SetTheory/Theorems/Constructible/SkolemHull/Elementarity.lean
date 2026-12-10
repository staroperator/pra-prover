module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Definability

/-!
# The Tarski–Vaught criterion for membership structures

This module proves the coded Tarski–Vaught criterion in ZF: a subset `b ⊆ a` is an elementary
substructure for coded first-order formulas whenever every universal formula with parameters in `b`
that fails in `a` already has a counterexample in `b`. Consequently, truth sets and definable
sections over `b` coincide with the traces on `b` of those over `a`.
-/

pra

namespace FOL

/-!
## Counterexample closure and induction on coded truth sets
- `SetTheory.witnessClosedSubset` and `SetTheory.counterexampleClosedSubset` express the universal
  and counterexample forms of the Tarski–Vaught condition for coded truth sets.
- `ZF.formulaExtension_induction_with_children` proves structural induction on evaluated formula
  codes with access to the truth sets of immediate subformulas.
- `ZF.formulaExtension_exists_of_formulaExtension` transfers truth-set existence from `a` to any
  domain `b` at the same arity and formula code.
-/

namespace SetTheory

/-- A universal test over b suffices to test all of a when the parameters lie in b.
The body is evaluated in a and r is its truth set at the extended assignment length. -/
fol_def witnessClosedSubset over SetTheory : formula of 2 := fun b a =>
  ∀ n m p e r, assignment b n p → successor n m → formulaExtension a m e r →
    (∀ x t, x ∈ b → prependAssignment p x t → assignment a m t → t ∈ r) →
      ∀ x t, x ∈ a → prependAssignment p x t → assignment a m t → t ∈ r

/-- The universal test on b has a counterexample among assignments in a. -/
fol_def hasUniversalCounterexample over SetTheory : formula of 5 := fun b a m p r =>
  ∃ x t, x ∈ b ∧ prependAssignment p x t ∧ assignment a m t ∧ t ∉ r

/-- A counterexample in the larger domain has a corresponding witness in b
when all the parameters lie in b. -/
fol_def counterexampleClosedSubset over SetTheory : formula of 2 := fun b a =>
  ∀ n m p e r, assignment b n p → successor n m → formulaExtension a m e r →
    hasUniversalCounterexample(a, a, m, p, r) → hasUniversalCounterexample(b, a, m, p, r)

end SetTheory

namespace ZF

open SetTheory

/-- Closure under counterexamples gives closure under the universal test. -/
fol_theorem witnessClosedSubset_of_counterexampleClosedSubset : ZF ⊢ ∀ b a,
    counterexampleClosedSubset(b, a) → witnessClosedSubset(b, a) := by
  pintro b a closed n m p e r params next truth allRows x t xa cons row
  pcontradiction
  pintro missing
  phave small : hasUniversalCounterexample(b, a, m, p, r) :=
      closed(n, m, p, e, r)[params, next, truth, ⟨x, t, xa, cons, row, missing⟩]
  pcases small with ⟨y, u, yb, ycons, yrow, fail⟩
  pexact fail[allRows(y, u)[yb, ycons, yrow]]

fol_theorem assignment_of_subset : ZF ⊢ ∀ b a n s, subset b a →
    assignment b n s → assignment a n s := by
  pintro b a n s ba ⟨graph, range⟩
  pconstructor
  · pexact graph
  · pintro i x value
    pexact ba(x)[range(i, x)[value]]

fol_theorem assignment_of_prependAssignment : ZF ⊢ ∀ b n m p x s,
    assignment b n p → x ∈ b → functionOn s m → prependAssignment p x s →
    assignment b m s := by
  pintro b n m p x s ⟨_, range⟩ xb graph cons
  pconstructor
  · pexact graph
  · pintro i y value
    pcases and_left[cons(i, y), value] with ⟨_, eq⟩ | ⟨j, _, old⟩
    · psubst eq
      pexact xb
    · pexact range(j, y)[old]

/-- Induction on a coded formula can use the justified truth sets of its children. -/
fol_theorem formulaExtension_induction_with_children (P : formula of 4) : ZF ⊢
    (∀ a n e r h, finiteOrdinal n → extensionRule a h n e r →
      (∀ m p u, extensionEntry h m p u → formulaExtension a m p u) →
      (∀ m p u, extensionEntry h m p u → p ∈ e → P(a, m, p, u)) →
      P(a, n, e, r)) →
    ∀ a n e r, formulaExtension a n e r → P(a, n, e, r) := by
  pintro step a n e r evaluation
  pcases finiteOrdinal_of_formulaExtension_code(a, n, e, r)[evaluation] with ⟨ord, _⟩
  pcases successor_exists(e) with ⟨d, next⟩
  phave od : ordinal d := ordinal_successor(e, d)[ord, next]
  phave member : e ∈ d := successor_mem_self(e, d)[next]
  phave conclusion : ∀ q, q ∈ d → ∀ m u, formulaExtension a m q u → P(a, m, q, u)
  · pintro q hq
    pinduction q using ordinal_induction(d)
    · pexact od
    · pintro q hq earlier m u extension
      pcases formulaExtension_cases(a, m, q, u)[extension] with ⟨fm, h, rule, childExtension⟩
      papply step(a, m, q, u, h)[fm, rule, childExtension]
      pintro j p v child small
      pexact earlier(p)[small](j, v)[childExtension(j, p, v)[child]]
    · pexact hq
  pexact conclusion(e)[member](n, r)[evaluation]

/-- Any formula code with a justified truth set at length n has a truth set at length n over
every domain. -/
fol_theorem formulaExtension_exists_of_formulaExtension : ZF ⊢ ∀ a n e r,
    formulaExtension a n e r → ∀ b, ∃ v, formulaExtension b n e v := by
  pintro a n e r evaluation
  pinduction a n e r using formulaExtension_induction
  · pintro a n e r h finite rule ih b
    pcases evaluationOperations_provable(b, n, e)[finite]
        with ⟨emptyOp, topOp, equalOp, memOp, impOp, conjOp, disjOp, allOp, exOp⟩
    pcases rule with bot | top | equal | member | impl | conj | disj | all | ex
    · pcases bot with ⟨zero, _⟩
      pexact ⟨e, emptyOp[zero]⟩
    · pcases topOp[and_left[top]] with ⟨z, hz, _⟩
      pexact ⟨z, hz⟩
    · pcases equal with ⟨i, j, code, hi, hj, _⟩
      pcases equalOp(i, j)[code, hi, hj] with ⟨v, hv, _⟩
      pexact ⟨v, hv⟩
    · pcases member with ⟨i, j, code, hi, hj, _⟩
      pcases memOp(i, j)[code, hi, hj] with ⟨v, hv, _⟩
      pexact ⟨v, hv⟩
    · pcases impl with ⟨p, q, u, v, code, left, right, _⟩
      pcases impCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b) with ⟨j, hj⟩
      pcases ih(n, q, v)[right, qe](b) with ⟨k, hk⟩
      pcases impOp(p, q, j, k)[code, hj, hk] with ⟨z, hz, _⟩
      pexact ⟨z, hz⟩
    · pcases conj with ⟨p, q, u, v, code, left, right, _⟩
      pcases conjCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b) with ⟨j, hj⟩
      pcases ih(n, q, v)[right, qe](b) with ⟨k, hk⟩
      pcases conjOp(p, q, j, k)[code, hj, hk] with ⟨z, hz, _⟩
      pexact ⟨z, hz⟩
    · pcases disj with ⟨p, q, u, v, code, left, right, _⟩
      pcases disjCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b) with ⟨j, hj⟩
      pcases ih(n, q, v)[right, qe](b) with ⟨k, hk⟩
      pcases disjOp(p, q, j, k)[code, hj, hk] with ⟨z, hz, _⟩
      pexact ⟨z, hz⟩
    · pcases all with ⟨p, m, u, code, next, child, _⟩
      pcases ih(m, p, u)[child, allCode_child_mem(p, e)[code]](b) with ⟨v, hv⟩
      pcases allOp(p, m, v)[code, next, hv] with ⟨z, hz, _⟩
      pexact ⟨z, hz⟩
    · pcases ex with ⟨p, m, u, code, next, child, _⟩
      pcases ih(m, p, u)[child, exCode_child_mem(p, e)[code]](b) with ⟨v, hv⟩
      pcases exOp(p, m, v)[code, next, hv] with ⟨z, hz, _⟩
      pexact ⟨z, hz⟩
  · pexact evaluation

/-!
## Coded elementarity and traces of definable subsets
- `ZF.elementary_of_witnessClosedSubset` proves that truth sets on `b` restrict truth sets on `a`
  whenever `b ⊆ a` is witness-closed.
- `ZF.section_trace_of_witnessClosedSubset` and `ZF.definableSubset_iff_trace` relate definable
  subsets of `b` to intersections with `b` of subsets definable over `a` with parameters in `b`.
-/

/-- Implication to falsity codes the complement within the set of assignments. -/
fol_theorem formulaExtension_neg : ZF ⊢ ∀ a m p u, finiteOrdinal m → formulaExtension a m p u →
    ∃ q v, formulaExtension a m q v ∧ ∀ t, t ∈ v ↔ assignment a m t ∧ t ∉ u := by
  pintro a m p u fm child
  pcases ZF.emptySet with ⟨z, empty⟩
  phave fp := finiteOrdinal_of_formulaExtension_code(a, m, p, u)[child]
  pcases exists_impCode(p, z)[fp, finiteOrdinal_empty(z)[empty]] with ⟨q, _, code⟩
  pcases (assignment_separation (fun t => t ∈ u → t ∈ z))(a, m) with ⟨v, truth⟩
  pexists q, v
  pconstructor
  · pexact formulaExtension_imp(a, m, q, v, p, z, u, z)[fm, code, child,
        formulaExtension_falsum(a, m, z, z)[fm, empty, empty], truth]
  · pintro t
    pconstructor
    · pintro ht
      pcases and_left[truth(t), ht] with ⟨row, test⟩
      pconstructor
      · pexact row
      · pintro pos
        pexact empty(t)[test[pos]]
    · pintro ⟨row, neg⟩
      papply and_right[truth(t)]
      pconstructor
      · pexact row
      · pintro pos
        pexact false_elim[neg[pos]]

/-- Truth sets over a witness-closed subset are the restrictions of the original truth sets. -/
fol_theorem elementary_of_witnessClosedSubset : ZF ⊢ ∀ a n e r,
    formulaExtension a n e r → ∀ b, subset b a → witnessClosedSubset(b, a) →
      ∃ v, formulaExtension b n e v ∧
        ∀ s, assignment b n s → (s ∈ r ↔ s ∈ v) := by
  pintro a n e r evaluation
  pinduction a n e r using formulaExtension_induction_with_children
  · pintro a n e r h finite rule childExtension ih b ba closed
    phave assignmentSubset : ∀ m s, assignment b m s → assignment a m s
    · pintro m s sb
      pexact assignment_of_subset(b, a, m, s)[ba, sb]
    pcases rule with ⟨zero, empty⟩ | ⟨code, truth⟩ | ⟨i, j, code, hi, hj, truth⟩ |
      ⟨i, j, code, hi, hj, truth⟩ | ⟨p, q, u, v, code, left, right, truth⟩ |
      ⟨p, q, u, v, code, left, right, truth⟩ | ⟨p, q, u, v, code, left, right, truth⟩ |
      ⟨p, m, u, code, next, child, truth⟩ | ⟨p, m, u, code, next, child, truth⟩
    · pexists r
      pconstructor
      · pexact formulaExtension_falsum(b, n, e, r)[finite, zero, empty]
      · pintro s sb
        pconstructor
        all_goals
          pintro same
          pexact same
    · pcases assignmentSet_exists(b, n) with ⟨z, other⟩
      pexists z
      pconstructor
      · pexact formulaExtension_verum(b, n, e, z)[finite, code, other]
      · pintro s sb
        pconstructor
        · pintro sr
          pexact and_right[other(s), sb]
        · pintro sz
          pexact and_right[truth(s), assignmentSubset(n, s)[sb]]
    · pcases (assignment_separation (fun s => (equalEntries s i j)))(b, n) with ⟨v, other⟩
      pexists v
      pconstructor
      · pexact formulaExtension_equal(b, n, e, v, i, j)[finite, code, hi, hj, other]
      · pintro s sb
        pconstructor
        · pintro sr
          pexact and_right[other(s), ⟨sb, and_right[and_left[truth(s), sr]]⟩]
        · pintro sv
          pexact and_right[truth(s), ⟨assignmentSubset(n, s)[sb], and_right[and_left[other(s),
              sv]]⟩]
    · pcases (assignment_separation (fun s => (memberEntries s i j)))(b, n) with ⟨v, other⟩
      pexists v
      pconstructor
      · pexact formulaExtension_mem(b, n, e, v, i, j)[finite, code, hi, hj, other]
      · pintro s sb
        pconstructor
        · pintro sr
          pexact and_right[other(s), ⟨sb, and_right[and_left[truth(s), sr]]⟩]
        · pintro sv
          pexact and_right[truth(s), ⟨assignmentSubset(n, s)[sb], and_right[and_left[other(s),
              sv]]⟩]
    · pcases impCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b)[ba, closed] with ⟨j, hj, ju⟩
      pcases ih(n, q, v)[right, qe](b)[ba, closed] with ⟨k, hk, kv⟩
      pcases (assignment_separation (fun s => s ∈ j → s ∈ k))(b, n) with ⟨z, hz⟩
      pexists z
      pconstructor
      · pexact formulaExtension_imp(b, n, e, z, p, q, j, k)[finite, code, hj, hk, hz]
      · pintro s sb
        phave lj : s ∈ u ↔ s ∈ j := ju(s)[sb]
        phave rk : s ∈ v ↔ s ∈ k := kv(s)[sb]
        pconstructor
        · pintro sr
          phave implies := and_right[and_left[truth(s), sr]]
          papply and_right[hz(s)]
          pconstructor
          · pexact sb
          · pintro sj
            pexact and_left[rk, implies[and_right[lj, sj]]]
        · pintro sz
          phave implies := and_right[and_left[hz(s), sz]]
          papply and_right[truth(s)]
          pconstructor
          · pexact assignmentSubset(n, s)[sb]
          · pintro su
            pexact and_right[rk, implies[and_left[lj, su]]]
    · pcases conjCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b)[ba, closed] with ⟨j, hj, ju⟩
      pcases ih(n, q, v)[right, qe](b)[ba, closed] with ⟨k, hk, kv⟩
      pcases (assignment_separation (fun s => s ∈ j ∧ s ∈ k))(b, n) with ⟨z, hz⟩
      pexists z
      pconstructor
      · pexact formulaExtension_conj(b, n, e, z, p, q, j, k)[finite, code, hj, hk, hz]
      · pintro s sb
        phave lj : s ∈ u ↔ s ∈ j := ju(s)[sb]
        phave rk : s ∈ v ↔ s ∈ k := kv(s)[sb]
        pconstructor
        · pintro h
          phave parts := and_right[and_left[truth(s), h]]
          papply and_right[hz(s)]
          pconstructor
          · pexact sb
          · pcases parts with ⟨lhs, rhs⟩
            pexact ⟨and_left[lj, lhs], and_left[rk, rhs]⟩
        · pintro h
          phave parts := and_right[and_left[hz(s), h]]
          papply and_right[truth(s)]
          pconstructor
          · pexact assignmentSubset(n, s)[sb]
          · pcases parts with ⟨lhs, rhs⟩
            pexact ⟨and_right[lj, lhs], and_right[rk, rhs]⟩
    · pcases disjCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b)[ba, closed] with ⟨j, hj, ju⟩
      pcases ih(n, q, v)[right, qe](b)[ba, closed] with ⟨k, hk, kv⟩
      pcases (assignment_separation (fun s => s ∈ j ∨ s ∈ k))(b, n) with ⟨z, hz⟩
      pexists z
      pconstructor
      · pexact formulaExtension_disj(b, n, e, z, p, q, j, k)[finite, code, hj, hk, hz]
      · pintro s sb
        phave lj : s ∈ u ↔ s ∈ j := ju(s)[sb]
        phave rk : s ∈ v ↔ s ∈ k := kv(s)[sb]
        pconstructor
        · pintro h
          phave parts := and_right[and_left[truth(s), h]]
          papply and_right[hz(s)]
          pconstructor
          · pexact sb
          · pcases parts with lhs | rhs
            · pexact or_left[and_left[lj, lhs]]
            · pexact or_right[and_left[rk, rhs]]
        · pintro h
          phave parts := and_right[and_left[hz(s), h]]
          papply and_right[truth(s)]
          pconstructor
          · pexact assignmentSubset(n, s)[sb]
          · pcases parts with lhs | rhs
            · pexact or_left[and_right[lj, lhs]]
            · pexact or_right[and_right[rk, rhs]]
    · phave pe : p ∈ e := allCode_child_mem(p, e)[code]
      pcases ih(m, p, u)[child, pe](b)[ba, closed] with ⟨v, hv, compare⟩
      pcases (assignment_separation (fun s =>
          ∀ x t, x ∈ b → prependAssignment s x t → assignment b m t → t ∈ v))(b, n)
          with ⟨z, hz⟩
      pexists z
      pconstructor
      · pexact formulaExtension_all(b, n, e, z, p, m, v)[finite, code, next, hv, hz]
      · pintro s sb
        pconstructor
        · pintro sr
          phave allRows := and_right[and_left[truth(s), sr]]
          papply and_right[hz(s)]
          pconstructor
          · pexact sb
          · pintro x t xb cons tb
            pexact and_left[compare(t)[tb], allRows(x, t)[ba(x)[xb], cons, assignmentSubset(m,
                t)[tb]]]
        · pintro sz
          phave allRows := and_right[and_left[hz(s), sz]]
          papply and_right[truth(s)]
          pconstructor
          · pexact assignmentSubset(n, s)[sb]
          · papply closed(n, m, s, p, u)[sb, next, childExtension(m, p, u)[child]]
            pintro x t xb cons ta
            phave tb : assignment b m t :=
                assignment_of_prependAssignment(b, n, m, s, x, t)[sb, xb, and_left[ta], cons]
            pexact and_right[compare(t)[tb], allRows(x, t)[xb, cons, tb]]
    · phave pe := exCode_child_mem(p, e)[code]
      pcases ih(m, p, u)[child, pe](b)[ba, closed] with ⟨v, hv, compare⟩
      pcases (assignment_separation (fun s => ∃ x t, x ∈ b ∧ prependAssignment s x t ∧
          assignment b m t ∧ t ∈ v))(b, n) with ⟨z, hz⟩
      pexists z
      pconstructor
      · pexact formulaExtension_ex(b, n, e, z, p, m, v)[finite, code, next, hv, hz]
      · pintro s sb
        pconstructor
        · pintro sr
          pcases and_left[truth(s), sr] with ⟨_, x, t, xa, prep, ta, pos⟩
          papply and_right[hz(s)]
          pconstructor
          · pexact sb
          · pcontradiction
            pintro denied
            phave fm := finiteOrdinal_successor(n, m)[finite, next]
            pcases formulaExtension_neg(a, m, p, u)[fm, childExtension(m, p, u)[child]]
                with ⟨q, w, neg, complement⟩
            phave allSmall : ∀ y l, y ∈ b → prependAssignment s y l → assignment a m l → l ∈ w
            · pintro y l yb cons row
              papply and_right[complement(l)]
              pconstructor
              · pexact row
              · pintro hit
                phave small := assignment_of_prependAssignment(b, n, m, s, y, l)[sb, yb,
                    and_left[row], cons]
                pexact denied[⟨y, l, yb, cons, small, and_left[compare(l)[small], hit]⟩]
            phave miss := closed(n, m, s, q, w)[sb, next, neg, allSmall](x, t)[xa, prep, ta]
            pexact and_right[and_left[complement(t), miss], pos]
        · pintro sz
          pcases and_left[hz(s), sz] with ⟨_, x, t, xb, prep, tb, pos⟩
          pexact and_right[truth(s), ⟨assignmentSubset(n, s)[sb], x, t, ba(x)[xb], prep,
              assignmentSubset(m, t)[tb], and_right[compare(t)[tb], pos]⟩]
  · pexact evaluation

/-- Matching sections with parameters in b differ only by restriction to b. -/
fol_theorem section_trace_of_witnessClosedSubset : ZF ⊢ ∀ a b m n p e u v d c,
    subset b a → witnessClosedSubset(b, a) → assignment b m p →
    formulaExtension a n e u → formulaExtension b n e v →
    (∀ x, x ∈ d ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ u) →
    (∀ x, x ∈ c ↔ x ∈ b ∧ ∃ s, prependAssignment p x s ∧ s ∈ v) →
    ∀ x, x ∈ c ↔ x ∈ b ∧ x ∈ d := by
  pintro a b m n p e u v d c ba closed params hu hv dmem cmem
  pcases elementary_of_witnessClosedSubset(a, n, e, u)[hu](b)[ba, closed]
      with ⟨w, hw, compare⟩
  phave eq : w = v := formulaExtension_unique(b, n, e, w, v)[hw, hv]
  prw [eq] at compare
  pintro x
  pconstructor
  · pintro xc
    pcases and_left[cmem(x), xc] with ⟨xb, s, cons, sv⟩
    phave sb : assignment b n s := assignment_of_mem_formulaExtension(b, n, e, v)[hv](s)[sv]
    pexact ⟨xb, and_right[dmem(x), ⟨ba(x)[xb], s, cons, and_right[compare(s)[sb], sv]⟩]⟩
  · pintro ⟨xb, xd⟩
    pcases and_left[dmem(x), xd] with ⟨_, s, cons, su⟩
    phave sa : assignment a n s := assignment_of_mem_formulaExtension(a, n, e, u)[hu](s)[su]
    phave sb : assignment b n s :=
        assignment_of_prependAssignment(b, m, n, p, x, s)[params, xb, and_left[sa], cons]
    pexact and_right[cmem(x), ⟨xb, s, cons, and_left[compare(s)[sb], su]⟩]

/-- The definable subsets of a witness-closed domain are exactly traces of subsets of the
larger domain definable by formulas with parameters from the smaller domain. -/
fol_theorem definableSubset_iff_trace : ZF ⊢ ∀ a b c,
    subset b a → witnessClosedSubset(b, a) →
    (definableSubset b c ↔ ∃ m p n e u d,
      finiteOrdinal m ∧ assignment b m p ∧ successor m n ∧ finiteOrdinal e ∧
      formulaExtension a n e u ∧
      (∀ x, x ∈ d ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ u) ∧
      ∀ x, x ∈ c ↔ x ∈ b ∧ x ∈ d) := by
  pintro a b c ba closed
  pconstructor
  · pintro ⟨m, p, n, e, v, fm, params, next, fe, hv, cmem⟩
    pcases formulaExtension_exists_of_formulaExtension(b, n, e, v)[hv](a) with ⟨u, hu⟩
    pcases sectionExistence_provable(a, p, u) with ⟨d, dmem⟩
    pexact ⟨m, p, n, e, u, d, fm, params, next, fe, hu, dmem,
        section_trace_of_witnessClosedSubset(..)[ba, closed, params, hu, hv, dmem, cmem]⟩
  · pintro ⟨m, p, n, e, u, d, fm, params, next, fe, hu, dmem, cmem⟩
    pcases formulaExtension_exists_of_formulaExtension(a, n, e, u)[hu](b) with ⟨v, hv⟩
    pcases sectionExistence_provable(b, p, v) with ⟨c', other⟩
    phave equally : ∀ x, x ∈ c' ↔ x ∈ b ∧ x ∈ d :=
        section_trace_of_witnessClosedSubset(..)[ba, closed, params, hu, hv, dmem, other]
    phave eq : c = c'
    · papply extensionality(c, c')
      pintro x
      pconstructor
      · pintro xc
        pexact and_right[equally(x), and_left[cmem(x), xc]]
      · pintro xc
        pexact and_right[cmem(x), and_left[equally(x), xc]]
    psubst eq
    pexact ⟨m, p, n, e, v, fm, params, next, fe, hv, other⟩

end ZF

end FOL

end
