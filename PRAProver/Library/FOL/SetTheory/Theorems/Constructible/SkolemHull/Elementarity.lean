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
  phave small : hasUniversalCounterexample(b, a, m, p, r)
  · papply closed[n, m, p, e, r]
    · pexact params
    · pexact next
    · pexact truth
    · pexists x
      pexists t
      pconstructor
      · pexact xa
      · pconstructor
        · pexact cons
        · pconstructor
          · pexact row
          · pexact missing
  pcases small with ⟨y, u, yb, ycons, yrow, fail⟩
  papply fail
  papply allRows[y, u]
  · pexact yb
  · pexact ycons
  · pexact yrow

fol_theorem assignment_of_subset : ZF ⊢ ∀ b a n s, subset b a →
    assignment b n s → assignment a n s := by
  pintro b a n s ba assign
  pcases assign with ⟨graph, range⟩
  pconstructor
  · pexact graph
  · pintro i x value
    papply ba[x]
    papply range[i, x]
    pexact value

fol_theorem assignment_of_prependAssignment : ZF ⊢ ∀ b n m p x s,
    assignment b n p → x ∈ b → functionOn s m → prependAssignment p x s →
    assignment b m s := by
  pintro b n m p x s assign xb graph cons
  pcases assign with ⟨_, range⟩
  pconstructor
  · pexact graph
  · pintro i y value
    phave entry : prependedValue p x i y
    · papply cons[i, y]
      pexact value
    pcases entry with ⟨_, eq⟩ | ⟨j, _, old⟩
    · psubst eq
      pexact xb
    · papply range[j, y]
      pexact old

/-- Induction on a coded formula can use the justified truth sets of its children. -/
fol_theorem formulaExtension_induction_with_children (P : formula of 4) : ZF ⊢
    (∀ a n e r h, finiteOrdinal n → extensionRule a h n e r →
      (∀ m p u, extensionEntry h m p u → formulaExtension a m p u) →
      (∀ m p u, extensionEntry h m p u → p ∈ e → P(a, m, p, u)) →
      P(a, n, e, r)) →
    ∀ a n e r, formulaExtension a n e r → P(a, n, e, r) := by
  pintro step a n e r evaluation
  phave finite : finiteOrdinal e
  · papply finiteOrdinal_of_formulaExtension_code[a, n, e, r]
    pexact evaluation
  pcases finite with ⟨ord, _⟩
  pcases successor_exists[e] with ⟨d, next⟩
  phave od : ordinal d
  · papply ordinal_successor[e, d]
    · pexact ord
    · pexact next
  phave member : e ∈ d
  · papply successor_mem_self[e, d]
    pexact next
  phave conclusion : ∀ q, q ∈ d → ∀ m u, formulaExtension a m q u → P(a, m, q, u)
  · pintro q hq
    pinduction q using ordinal_induction[d]
    · pexact od
    · pintro q hq earlier m u extension
      phave case : finiteOrdinal m ∧ ∃ h, extensionRule a h m q u ∧
          ∀ j p v, extensionEntry h j p v → formulaExtension a j p v
      · papply formulaExtension_cases[a, m, q, u]
        pexact extension
      pcases case with ⟨fm, h, rule, childExtension⟩
      papply step[a, m, q, u, h]
      · pexact fm
      · pexact rule
      · pexact childExtension
      · pintro j p v child small
        phave atP : ∀ j v, formulaExtension a j p v → P(a, j, p, v)
        · papply earlier[p]
          pexact small
        papply atP[j, v]
        papply childExtension[j, p, v]
        pexact child
    · pexact hq
  phave atE : ∀ m u, formulaExtension a m e u → P(a, m, e, u)
  · papply conclusion[e]
    pexact member
  papply atE[n, r]
  pexact evaluation

/-- Any formula code with a justified truth set at length n has a truth set at length n over
every domain. -/
fol_theorem formulaExtension_exists_of_formulaExtension : ZF ⊢ ∀ a n e r,
    formulaExtension a n e r → ∀ b, ∃ v, formulaExtension b n e v := by
  pintro a n e r evaluation
  pinduction a n e r using formulaExtension_induction
  · pintro a n e r h finite rule ih b
    phave ops : emptyEvaluation b n e ∧ equalEvaluation b n e ∧
        memberEvaluation b n e ∧ impEvaluation b n e ∧ allEvaluation b n e
    · papply evaluationOperations_provable[b, n, e]
      pexact finite
    pcases ops with ⟨emptyOp, equalOp, memOp, impOp, allOp⟩
    pcases rule with bot | equal | member | impl | all
    · pcases bot with ⟨zero, _⟩
      pexists e
      papply emptyOp
      pexact zero
    · pcases equal with ⟨i, j, code, hi, hj, _⟩
      phave rows : ∃ v, formulaExtension b n e v ∧
          ∀ s, s ∈ v ↔ assignment b n s ∧ equalEntries s i j
      · papply equalOp[i, j]
        · pexact code
        · pexact hi
        · pexact hj
      pcases rows with ⟨v, hv, _⟩
      pexists v
      pexact hv
    · pcases member with ⟨i, j, code, hi, hj, _⟩
      phave rows : ∃ v, formulaExtension b n e v ∧
          ∀ s, s ∈ v ↔ assignment b n s ∧ memberEntries s i j
      · papply memOp[i, j]
        · pexact code
        · pexact hi
        · pexact hj
      pcases rows with ⟨v, hv, _⟩
      pexists v
      pexact hv
    · pcases impl with ⟨p, q, u, v, code, left, right, _⟩
      phave smaller : p ∈ e ∧ q ∈ e
      · papply impCode_children_mem[p, q, e]
        pexact code
      pcases smaller with ⟨pe, qe⟩
      phave previousLeft : ∀ c, ∃ j, formulaExtension c n p j
      · papply ih[n, p, u]
        · pexact left
        · pexact pe
      pcases previousLeft[b] with ⟨j, hj⟩
      phave previousRight : ∀ c, ∃ k, formulaExtension c n q k
      · papply ih[n, q, v]
        · pexact right
        · pexact qe
      pcases previousRight[b] with ⟨k, hk⟩
      phave rows : ∃ z, formulaExtension b n e z ∧
          ∀ s, s ∈ z ↔ assignment b n s ∧ (s ∈ j → s ∈ k)
      · papply impOp[p, q, j, k]
        · pexact code
        · pexact hj
        · pexact hk
      pcases rows with ⟨z, hz, _⟩
      pexists z
      pexact hz
    · pcases all with ⟨p, m, u, code, next, child, _⟩
      phave previous : ∀ c, ∃ v, formulaExtension c m p v
      · papply ih[m, p, u]
        · pexact child
        · papply allCode_child_mem[p, e]
          pexact code
      pcases previous[b] with ⟨v, hv⟩
      phave rows : ∃ z, formulaExtension b n e z ∧ ∀ s, s ∈ z ↔
          assignment b n s ∧ ∀ x t, x ∈ b → prependAssignment s x t →
            assignment b m t → t ∈ v
      · papply allOp[p, m, v]
        · pexact code
        · pexact next
        · pexact hv
      pcases rows with ⟨z, hz, _⟩
      pexists z
      pexact hz
  · pexact evaluation

/-- Every row of a formula extension is an assignment in its domain. -/
fol_theorem assignment_of_mem_formulaExtension : ZF ⊢ ∀ a n e r,
    formulaExtension a n e r → ∀ s, s ∈ r → assignment a n s := by
  pintro a n e r ext s sr
  phave found : finiteOrdinal n ∧ ∃ h, extensionRule a h n e r ∧
      ∀ m p u, extensionEntry h m p u → formulaExtension a m p u
  · papply formulaExtension_cases[a, n, e, r]
    pexact ext
  pcases found with ⟨_, h, rules, _⟩
  pcases rules with bot | equal | member | impl | all
  · pcases bot with ⟨_, empty⟩
    pexfalso
    papply empty[s]
    pexact sr
  · pcases equal with ⟨i, j, _, _, _, truth⟩
    phave row : assignment a n s ∧ equalEntries s i j
    · papply truth[s]
      pexact sr
    pcases row with ⟨assign, _⟩
    pexact assign
  · pcases member with ⟨i, j, _, _, _, truth⟩
    phave row : assignment a n s ∧ memberEntries s i j
    · papply truth[s]
      pexact sr
    pcases row with ⟨assign, _⟩
    pexact assign
  · pcases impl with ⟨p, q, u, v, _, _, _, truth⟩
    phave row : assignment a n s ∧ (s ∈ u → s ∈ v)
    · papply truth[s]
      pexact sr
    pcases row with ⟨assign, _⟩
    pexact assign
  · pcases all with ⟨p, m, u, _, _, _, truth⟩
    phave row : assignment a n s ∧ ∀ x t, x ∈ a → prependAssignment s x t →
        assignment a m t → t ∈ u
    · papply truth[s]
      pexact sr
    pcases row with ⟨assign, _⟩
    pexact assign

/-!
## Coded elementarity and traces of definable subsets
- `ZF.elementary_of_witnessClosedSubset` proves that truth sets on `b` restrict truth sets on `a`
  whenever `b ⊆ a` is witness-closed.
- `ZF.section_trace_of_witnessClosedSubset` and `ZF.definableSubset_iff_trace` relate definable
  subsets of `b` to intersections with `b` of subsets definable over `a` with parameters in `b`.
-/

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
      papply assignment_of_subset[b, a, m, s]
      · pexact ba
      · pexact sb
    pcases rule with ⟨zero, empty⟩ | ⟨i, j, code, hi, hj, truth⟩ |
      ⟨i, j, code, hi, hj, truth⟩ | ⟨p, q, u, v, code, left, right, truth⟩ |
      ⟨p, m, u, code, next, child, truth⟩
    · pexists r
      pconstructor
      · papply formulaExtension_falsum[b, n, e, r]
        · pexact finite
        · pexact zero
        · pexact empty
      · pintro s sb
        pconstructor
        · pintro same
          pexact same
        · pintro same
          pexact same
    · phave existsTruth : ∃ v, ∀ s, s ∈ v ↔ assignment b n s ∧ equalEntries s i j
      · papply (assignment_separation (fun s => (equalEntries s i j)))[b, n]
      pcases existsTruth with ⟨v, other⟩
      pexists v
      pconstructor
      · papply formulaExtension_equal[b, n, e, v, i, j]
        · pexact finite
        · pexact code
        · pexact hi
        · pexact hj
        · pexact other
      · pintro s sb
        pconstructor
        · pintro sr
          phave facts : assignment a n s ∧ equalEntries s i j
          · papply truth[s]
            pexact sr
          pcases facts with ⟨_, test⟩
          papply other[s]
          pconstructor
          · pexact sb
          · pexact test
        · pintro sv
          phave facts : assignment b n s ∧ equalEntries s i j
          · papply other[s]
            pexact sv
          pcases facts with ⟨_, test⟩
          papply truth[s]
          pconstructor
          · papply assignmentSubset[n, s]
            pexact sb
          · pexact test
    · phave existsTruth : ∃ v, ∀ s, s ∈ v ↔ assignment b n s ∧ memberEntries s i j
      · papply (assignment_separation (fun s => (memberEntries s i j)))[b, n]
      pcases existsTruth with ⟨v, other⟩
      pexists v
      pconstructor
      · papply formulaExtension_mem[b, n, e, v, i, j]
        · pexact finite
        · pexact code
        · pexact hi
        · pexact hj
        · pexact other
      · pintro s sb
        pconstructor
        · pintro sr
          phave facts : assignment a n s ∧ memberEntries s i j
          · papply truth[s]
            pexact sr
          pcases facts with ⟨_, test⟩
          papply other[s]
          pconstructor
          · pexact sb
          · pexact test
        · pintro sv
          phave facts : assignment b n s ∧ memberEntries s i j
          · papply other[s]
            pexact sv
          pcases facts with ⟨_, test⟩
          papply truth[s]
          pconstructor
          · papply assignmentSubset[n, s]
            pexact sb
          · pexact test
    · phave children : p ∈ e ∧ q ∈ e
      · papply impCode_children_mem[p, q, e]
        pexact code
      pcases children with ⟨pe, qe⟩
      phave smallLeft : ∃ j, formulaExtension b n p j ∧
          ∀ s, assignment b n s → (s ∈ u ↔ s ∈ j)
      · phave previous : ∀ c, subset c a → witnessClosedSubset(c, a) →
            ∃ j, formulaExtension c n p j ∧
              ∀ s, assignment c n s → (s ∈ u ↔ s ∈ j)
        · papply ih[n, p, u]
          · pexact left
          · pexact pe
        papply previous[b]
        · pexact ba
        · pexact closed
      phave smallRight : ∃ k, formulaExtension b n q k ∧
          ∀ s, assignment b n s → (s ∈ v ↔ s ∈ k)
      · phave previous : ∀ c, subset c a → witnessClosedSubset(c, a) →
            ∃ k, formulaExtension c n q k ∧
              ∀ s, assignment c n s → (s ∈ v ↔ s ∈ k)
        · papply ih[n, q, v]
          · pexact right
          · pexact qe
        papply previous[b]
        · pexact ba
        · pexact closed
      pcases smallLeft with ⟨j, hj, ju⟩
      pcases smallRight with ⟨k, hk, kv⟩
      phave existsTruth : ∃ z, ∀ s, s ∈ z ↔ assignment b n s ∧ (s ∈ j → s ∈ k)
      · papply (assignment_separation (fun s => s ∈ j → s ∈ k))[b, n]
      pcases existsTruth with ⟨z, hz⟩
      pexists z
      pconstructor
      · papply formulaExtension_imp[b, n, e, z, p, q, j, k]
        · pexact finite
        · pexact code
        · pexact hj
        · pexact hk
        · pexact hz
      · pintro s sb
        phave lj : s ∈ u ↔ s ∈ j
        · papply ju[s]
          pexact sb
        phave rk : s ∈ v ↔ s ∈ k
        · papply kv[s]
          pexact sb
        pconstructor
        · pintro sr
          phave facts : assignment a n s ∧ (s ∈ u → s ∈ v)
          · papply truth[s]
            pexact sr
          pcases facts with ⟨_, implies⟩
          papply hz[s]
          pconstructor
          · pexact sb
          · pintro sj
            papply rk
            papply implies
            papply lj
            pexact sj
        · pintro sz
          phave facts : assignment b n s ∧ (s ∈ j → s ∈ k)
          · papply hz[s]
            pexact sz
          pcases facts with ⟨_, implies⟩
          papply truth[s]
          pconstructor
          · papply assignmentSubset[n, s]
            pexact sb
          · pintro su
            papply rk
            papply implies
            papply lj
            pexact su
    · phave pe : p ∈ e
      · papply allCode_child_mem[p, e]
        pexact code
      phave previous : ∀ c, subset c a → witnessClosedSubset(c, a) →
          ∃ v, formulaExtension c m p v ∧
            ∀ t, assignment c m t → (t ∈ u ↔ t ∈ v)
      · papply ih[m, p, u]
        · pexact child
        · pexact pe
      phave small : ∃ v, formulaExtension b m p v ∧
          ∀ t, assignment b m t → (t ∈ u ↔ t ∈ v)
      · papply previous[b]
        · pexact ba
        · pexact closed
      pcases small with ⟨v, hv, compare⟩
      phave existsTruth : ∃ z, ∀ s, s ∈ z ↔ assignment b n s ∧
          ∀ x t, x ∈ b → prependAssignment s x t → assignment b m t → t ∈ v
      · papply (assignment_separation (fun s =>
          ∀ x t, x ∈ b → prependAssignment s x t → assignment b m t → t ∈ v))[b, n]
      pcases existsTruth with ⟨z, hz⟩
      pexists z
      pconstructor
      · papply formulaExtension_all[b, n, e, z, p, m, v]
        · pexact finite
        · pexact code
        · pexact next
        · pexact hv
        · pexact hz
      · pintro s sb
        pconstructor
        · pintro sr
          phave facts : assignment a n s ∧
              ∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u
          · papply truth[s]
            pexact sr
          pcases facts with ⟨_, allRows⟩
          papply hz[s]
          pconstructor
          · pexact sb
          · pintro x t xb cons tb
            phave equiv : t ∈ u ↔ t ∈ v
            · papply compare[t]
              pexact tb
            papply equiv
            papply allRows[x, t]
            · papply ba[x]
              pexact xb
            · pexact cons
            · papply assignmentSubset[m, t]
              pexact tb
        · pintro sz
          phave facts : assignment b n s ∧
              ∀ x t, x ∈ b → prependAssignment s x t → assignment b m t → t ∈ v
          · papply hz[s]
            pexact sz
          pcases facts with ⟨_, allRows⟩
          papply truth[s]
          pconstructor
          · papply assignmentSubset[n, s]
            pexact sb
          · papply closed[n, m, s, p, u]
            · pexact sb
            · pexact next
            · papply childExtension[m, p, u]
              · pexact child
            · pintro x t xb cons ta
              phave tb : assignment b m t
              · papply assignment_of_prependAssignment[b, n, m, s, x, t]
                · pexact sb
                · pexact xb
                · pcases ta with ⟨graph, _⟩
                  pexact graph
                · pexact cons
              phave equiv : t ∈ u ↔ t ∈ v
              · papply compare[t]
                pexact tb
              papply equiv
              papply allRows[x, t]
              · pexact xb
              · pexact cons
              · pexact tb
  · pexact evaluation

/-- Matching sections with parameters in b differ only by restriction to b. -/
fol_theorem section_trace_of_witnessClosedSubset : ZF ⊢ ∀ a b m n p e u v d c,
    subset b a → witnessClosedSubset(b, a) → assignment b m p →
    formulaExtension a n e u → formulaExtension b n e v →
    (∀ x, x ∈ d ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ u) →
    (∀ x, x ∈ c ↔ x ∈ b ∧ ∃ s, prependAssignment p x s ∧ s ∈ v) →
    ∀ x, x ∈ c ↔ x ∈ b ∧ x ∈ d := by
  pintro a b m n p e u v d c ba closed params hu hv dmem cmem
  phave agrees : ∃ w, formulaExtension b n e w ∧
      ∀ s, assignment b n s → (s ∈ u ↔ s ∈ w)
  · phave atB : ∀ z, subset z a → witnessClosedSubset(z, a) →
        ∃ w, formulaExtension z n e w ∧
          ∀ s, assignment z n s → (s ∈ u ↔ s ∈ w)
    · papply elementary_of_witnessClosedSubset[a, n, e, u]
      pexact hu
    papply atB[b]
    · pexact ba
    · pexact closed
  pcases agrees with ⟨w, hw, compare⟩
  phave eq : w = v
  · papply formulaExtension_unique[b, n, e, w, v]
    · pexact hw
    · pexact hv
  prw [eq] at compare
  pintro x
  pconstructor
  · pintro xc
    phave facts : x ∈ b ∧ ∃ s, prependAssignment p x s ∧ s ∈ v
    · papply cmem[x]
      pexact xc
    pcases facts with ⟨xb, s, cons, sv⟩
    phave sb : assignment b n s
    · phave every : ∀ t, t ∈ v → assignment b n t
      · papply assignment_of_mem_formulaExtension[b, n, e, v]
        pexact hv
      papply every[s]
      pexact sv
    phave equiv : s ∈ u ↔ s ∈ v
    · papply compare[s]
      pexact sb
    pconstructor
    · pexact xb
    · papply dmem[x]
      pconstructor
      · papply ba[x]
        pexact xb
      · pexists s
        pconstructor
        · pexact cons
        · papply equiv
          pexact sv
  · pintro facts
    pcases facts with ⟨xb, xd⟩
    phave orig : x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ u
    · papply dmem[x]
      pexact xd
    pcases orig with ⟨_, s, cons, su⟩
    phave sa : assignment a n s
    · phave every : ∀ t, t ∈ u → assignment a n t
      · papply assignment_of_mem_formulaExtension[a, n, e, u]
        pexact hu
      papply every[s]
      pexact su
    phave sb : assignment b n s
    · papply assignment_of_prependAssignment[b, m, n, p, x, s]
      · pexact params
      · pexact xb
      · pcases sa with ⟨graph, _⟩
        pexact graph
      · pexact cons
    phave equiv : s ∈ u ↔ s ∈ v
    · papply compare[s]
      pexact sb
    papply cmem[x]
    pconstructor
    · pexact xb
    · pexists s
      pconstructor
      · pexact cons
      · papply equiv
        pexact su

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
  · pintro definable
    pcases definable with ⟨m, p, n, e, v, fm, params, next, fe, hv, cmem⟩
    phave every : ∀ z, ∃ u, formulaExtension z n e u
    · papply formulaExtension_exists_of_formulaExtension[b, n, e, v]
      pexact hv
    pcases every[a] with ⟨u, hu⟩
    pcases sectionExistence_provable[a, p, u] with ⟨d, dmem⟩
    pexists m
    pexists p
    pexists n
    pexists e
    pexists u
    pexists d
    pconstructor
    · pexact fm
    · pconstructor
      · pexact params
      · pconstructor
        · pexact next
        · pconstructor
          · pexact fe
          · pconstructor
            · pexact hu
            · pconstructor
              · pexact dmem
              · papply section_trace_of_witnessClosedSubset[a, b, m, n, p, e, u, v, d, c]
                · pexact ba
                · pexact closed
                · pexact params
                · pexact hu
                · pexact hv
                · pexact dmem
                · pexact cmem
  · pintro trace
    pcases trace with ⟨m, p, n, e, u, d, fm, params, next, fe, hu, dmem, cmem⟩
    phave every : ∀ z, ∃ v, formulaExtension z n e v
    · papply formulaExtension_exists_of_formulaExtension[a, n, e, u]
      pexact hu
    pcases every[b] with ⟨v, hv⟩
    pcases sectionExistence_provable[b, p, v] with ⟨c', other⟩
    phave equally : ∀ x, x ∈ c' ↔ x ∈ b ∧ x ∈ d
    · papply section_trace_of_witnessClosedSubset[a, b, m, n, p, e, u, v, d, c']
      · pexact ba
      · pexact closed
      · pexact params
      · pexact hu
      · pexact hv
      · pexact dmem
      · pexact other
    phave eq : c = c'
    · papply extensionality[c, c']
      pintro x
      pconstructor
      · pintro xc
        papply equally[x]
        papply cmem[x]
        pexact xc
      · pintro xc
        papply cmem[x]
        papply equally[x]
        pexact xc
    psubst eq
    pexists m
    pexists p
    pexists n
    pexists e
    pexists v
    pconstructor
    · pexact fm
    · pconstructor
      · pexact params
      · pconstructor
        · pexact next
        · pconstructor
          · pexact fe
          · pconstructor
            · pexact hv
            · pexact other

end ZF

end FOL

end
