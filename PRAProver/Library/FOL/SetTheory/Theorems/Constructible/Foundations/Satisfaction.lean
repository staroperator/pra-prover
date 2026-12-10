module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Satisfaction
public import
  PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.ConstructorInjectivity

/-!
# Set-sized satisfaction and evaluation histories

This module constructs and characterizes the truth sets of coded formulas over any set domain
in ZF. Evaluation histories record the truth sets at earlier subformulas and assignment
lengths; constructor disjointness and induction on formula codes ensure that every coded
formula has at most one truth set at a given domain and arity (`ZF.formulaExtension_unique`).
From this, `ZF.definableSection_unique` shows that a formula code and a fixed parameter
assignment determine a unique subset of the domain.
-/

pra

/-!
## Atomic truth sets for coded formulas
`ZF.formulaExtension_falsum`, `ZF.formulaExtension_equal`, and `ZF.formulaExtension_mem`
construct evaluation histories for atomic formulas.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem extensionEntry_singleton_exists : ZF ⊢ ∀ n e r, ∃ g,
    extensionEntry g n e r ∧
    ∀ m p u, extensionEntry g m p u → m = n ∧ p = e ∧ u = r := by
  pintro n e r
  pcases orderedPair_exists(n, e) with ⟨c, hc⟩
  pcases orderedPair_exists(c, r) with ⟨w, hw⟩
  pcases ZF.pairing(w, w) with ⟨g, hg⟩
  pexists g
  pconstructor
  · pexact ⟨c, hc, w, and_right[hg(w), or_left[rfl]], hw⟩
  · pintro m p u ⟨d, hd, v, hv, pair⟩
    phave eq : v = w := unorderedPair_self_mem(w, g, v)[hg, hv]
    prw [eq] at pair
    pcases orderedPair_inj(d, u, c, r, w)[pair, hw] with ⟨baseEntry, last⟩
    prw [baseEntry] at hd
    pcases orderedPair_inj(m, p, n, e, c)[hd, hc] with ⟨length, code⟩
    pexact ⟨length, code, last⟩

fol_theorem formulaExtension_singleton : ZF ⊢ ∀ a n e r,
    finiteOrdinal n → (∀ h, extensionRule a h n e r) →
    formulaExtension a n e r := by
  pintro a n e r finite rule
  pcases extensionEntry_singleton_exists(n, e, r) with ⟨h, baseEntry, only⟩
  pexists h
  pconstructor
  · pexact baseEntry
  · pintro m p u entry
    pcases only(m, p, u)[entry] with ⟨length, code, truth⟩
    psubst length
    psubst code
    psubst truth
    pexact ⟨finite, rule(h)⟩

fol_theorem formulaExtension_falsum : ZF ⊢ ∀ a n e r, finiteOrdinal n →
    empty e → empty r → formulaExtension a n e r := by
  pintro a n e r finite code empty
  papply formulaExtension_singleton(a, n, e, r)[finite]
  pintro h
  pexact or_left[⟨code, empty⟩]

fol_theorem formulaExtension_verum : ZF ⊢ ∀ a n e r, finiteOrdinal n →
    verumCode e → (∀ s, s ∈ r ↔ assignment a n s) → formulaExtension a n e r := by
  pintro a n e r finite code truth
  papply formulaExtension_singleton(a, n, e, r)[finite]
  pintro h
  pright
  pleft
  pexact ⟨code, truth⟩

fol_theorem formulaExtension_equal : ZF ⊢ ∀ a n e r i j, finiteOrdinal n →
    equalCode i j e → i ∈ n → j ∈ n →
    (∀ s, s ∈ r ↔
      assignment a n s ∧ ∃ x, valueAt s i x ∧ valueAt s j x) →
    formulaExtension a n e r := by
  pintro a n e r i j finite code hi hj truth
  papply formulaExtension_singleton(a, n, e, r)[finite]
  pintro h
  pexact or_right[or_right[or_left[⟨i, j, code, hi, hj, truth⟩]]]

fol_theorem formulaExtension_mem : ZF ⊢ ∀ a n e r i j, finiteOrdinal n →
    memCode i j e → i ∈ n → j ∈ n →
    (∀ s, s ∈ r ↔
      assignment a n s ∧ ∃ x y, valueAt s i x ∧ valueAt s j y ∧ x ∈ y) →
    formulaExtension a n e r := by
  pintro a n e r i j finite code hi hj truth
  papply formulaExtension_singleton(a, n, e, r)[finite]
  pintro h
  pexact or_right[or_right[or_right[or_left[⟨i, j, code, hi, hj, truth⟩]]]]

end ZF

end FOL

/-!
## Truth sets for compound formulas
`ZF.formulaExtension_imp` and `ZF.formulaExtension_all` propagate evaluation histories across
implication and universal quantification.
-/

namespace FOL

namespace ZF

open SetTheory

/-- Recover the rule for a formula extension along with the set that justifies its entries. -/
fol_theorem formulaExtension_cases : ZF ⊢ ∀ a n e r, formulaExtension a n e r →
    finiteOrdinal n ∧ ∃ h, extensionRule a h n e r ∧
      ∀ m p u, extensionEntry h m p u → formulaExtension a m p u := by
  pintro a n e r ⟨h, entry, rules⟩
  pcases rules(n, e, r)[entry] with ⟨finite, rule⟩
  pconstructor
  · pexact finite
  pexists h
  pconstructor
  · pexact rule
  · pintro m p u child
    pexact ⟨h, child, rules⟩

/-- Every row of a formula extension is an assignment in its domain. -/
fol_theorem assignment_of_mem_formulaExtension : ZF ⊢ ∀ a n e r,
    formulaExtension a n e r → ∀ s, s ∈ r → assignment a n s := by
  pintro a n e r ext s sr
  pcases formulaExtension_cases(a, n, e, r)[ext] with ⟨_, h, rules, _⟩
  pcases rules with ⟨_, empty⟩ | ⟨_, truth⟩ | ⟨i, j, _, _, _, truth⟩ | ⟨i, j, _, _, _, truth⟩ |
    ⟨p, q, u, v, _, _, _, truth⟩ | ⟨_, _, _, _, _, _, _, truth⟩ | ⟨_, _, _, _, _, _, _, truth⟩ |
    ⟨p, m, u, _, _, _, truth⟩ | ⟨_, _, _, _, _, _, truth⟩
  · pexact false_elim[empty(s)[sr]]
  all_goals first | pexact and_left[truth(s), sr] | pexact and_left[and_left[truth(s), sr]]

fol_theorem extensionRule_mono : ZF ⊢ ∀ a h k n e r,
    (∀ m p u, extensionEntry h m p u → extensionEntry k m p u) →
    extensionRule a h n e r → extensionRule a k n e r := by
  pintro a h k n e r preserve rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · pleft
    pexact bot
  · pright
    pleft
    pexact top
  · pright
    pright
    pleft
    pexact eq
  · pright
    pright
    pright
    pleft
    pexact mem
  · pcases imp with ⟨p, q, u, v, code, hp, hq, truth⟩
    pright
    pright
    pright
    pright
    pleft
    pexact ⟨p, q, u, v, code, preserve(n, p, u)[hp], preserve(n, q, v)[hq], truth⟩
  · pcases conj with ⟨p, q, u, v, code, hp, hq, truth⟩
    pright
    pright
    pright
    pright
    pright
    pleft
    pexact ⟨p, q, u, v, code, preserve(n, p, u)[hp], preserve(n, q, v)[hq], truth⟩
  · pcases disj with ⟨p, q, u, v, code, hp, hq, truth⟩
    pright
    pright
    pright
    pright
    pright
    pright
    pleft
    pexact ⟨p, q, u, v, code, preserve(n, p, u)[hp], preserve(n, q, v)[hq], truth⟩
  · pcases all with ⟨p, m, u, code, next, hp, truth⟩
    pright
    pright
    pright
    pright
    pright
    pright
    pright
    pleft
    pexact ⟨p, m, u, code, next, preserve(m, p, u)[hp], truth⟩
  · pcases ex with ⟨p, m, u, code, next, hp, truth⟩
    pright
    pright
    pright
    pright
    pright
    pright
    pright
    pright
    pexact ⟨p, m, u, code, next, preserve(m, p, u)[hp], truth⟩

fol_theorem extensionEntry_union : ZF ⊢ ∀ h g k,
    (∀ w, w ∈ k ↔ w ∈ h ∨ w ∈ g) →
    ∀ n e r, extensionEntry k n e r ↔
      extensionEntry h n e r ∨ extensionEntry g n e r := by
  pintro h g k members n e r
  pconstructor
  · pintro ⟨p, pair, w, hw, last⟩
    pcases and_left[members(w), hw] with old | old
    · pexact or_left[⟨p, pair, w, old, last⟩]
    · pexact or_right[⟨p, pair, w, old, last⟩]
  · pintro (⟨p, pair, w, hw, last⟩ | ⟨p, pair, w, hw, last⟩)
    · pexact ⟨p, pair, w, and_right[members(w), or_left[hw]], last⟩
    · pexact ⟨p, pair, w, and_right[members(w), or_right[hw]], last⟩

fol_theorem extensionEntry_union_exists : ZF ⊢ ∀ h g, ∃ k,
    ∀ n e r, extensionEntry k n e r ↔
      extensionEntry h n e r ∨ extensionEntry g n e r := by
  pintro h g
  pcases ZF.pairing(h, g) with ⟨d, hd⟩
  pcases ZF.unionSet(d) with ⟨k, hk⟩
  pexists k
  papply extensionEntry_union(h, g, k)
  pintro w
  pconstructor
  · pintro hw
    pcases and_left[hk(w), hw] with ⟨t, ht, wt⟩
    pcases and_left[hd(t), ht] with eh | eg
    · prw [eh] at wt
      pexact or_left[wt]
    · prw [eg] at wt
      pexact or_right[wt]
  · pintro (hh | hg)
    · pexact and_right[hk(w), ⟨h, and_right[hd(h), or_left[rfl]], hh⟩]
    · pexact and_right[hk(w), ⟨g, and_right[hd(g), or_right[rfl]], hg⟩]

fol_theorem formulaExtension_of_rule : ZF ⊢ ∀ a h n e r,
    (∀ m p u, extensionEntry h m p u → finiteOrdinal m ∧
      extensionRule a h m p u) →
    finiteOrdinal n →
    extensionRule a h n e r →
    formulaExtension a n e r := by
  pintro a h n e r rules finite rule
  pcases extensionEntry_singleton_exists(n, e, r) with ⟨g, entry, only⟩
  pcases extensionEntry_union_exists(h, g) with ⟨k, entries⟩
  phave preserve : ∀ m p u, extensionEntry h m p u → extensionEntry k m p u
  · pintro m p u old
    pexact and_right[entries(m, p, u), or_left[old]]
  pexists k
  pconstructor
  · pexact and_right[entries(n, e, r), or_right[entry]]
  · pintro m p u present
    phave valid : finiteOrdinal m ∧ extensionRule a h m p u
    · pcases and_left[entries(m, p, u), present] with old | new
      · pexact rules(m, p, u)[old]
      · pcases only(m, p, u)[new] with ⟨length, code, truth⟩
        psubst length
        psubst code
        psubst truth
        pexact ⟨finite, rule⟩
    pcases valid with ⟨fin, oldRule⟩
    pexact ⟨fin, extensionRule_mono(a, h, k, m, p, u)[preserve, oldRule]⟩

fol_theorem formulaExtension_imp : ZF ⊢ ∀ a n e r p q u v, finiteOrdinal n →
    impCode p q e → formulaExtension a n p u → formulaExtension a n q v →
    (∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u → s ∈ v)) →
    formulaExtension a n e r := by
  pintro a n e r p q u v finite code ⟨h, hp, hr⟩ ⟨g, gq, gr⟩ truth
  pcases extensionEntry_union_exists(h, g) with ⟨k, entries⟩
  phave leftEntry : ∀ i c w, extensionEntry h i c w → extensionEntry k i c w
  · pintro i c w old
    pexact and_right[entries(i, c, w), or_left[old]]
  phave rightEntry : ∀ i c w, extensionEntry g i c w → extensionEntry k i c w
  · pintro i c w old
    pexact and_right[entries(i, c, w), or_right[old]]
  papply formulaExtension_of_rule(a, k, n, e, r)
  · pintro i c w present
    pcases and_left[entries(i, c, w), present] with inH | inG
    · pcases hr(i, c, w)[inH] with ⟨fin, rule⟩
      pexact ⟨fin, extensionRule_mono(a, h, k, i, c, w)[leftEntry, rule]⟩
    · pcases gr(i, c, w)[inG] with ⟨fin, rule⟩
      pexact ⟨fin, extensionRule_mono(a, g, k, i, c, w)[rightEntry, rule]⟩
  · pexact finite
  · pright
    pright
    pright
    pright
    pleft
    pexact ⟨p, q, u, v, code, leftEntry(n, p, u)[hp], rightEntry(n, q, v)[gq], truth⟩

fol_theorem formulaExtension_conj : ZF ⊢ ∀ a n e r p q u v, finiteOrdinal n →
    conjCode p q e → formulaExtension a n p u → formulaExtension a n q v →
    (∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∧ s ∈ v)) →
    formulaExtension a n e r := by
  pintro a n e r p q u v finite code ⟨h, hp, hr⟩ ⟨g, gq, gr⟩ truth
  pcases extensionEntry_union_exists(h, g) with ⟨k, entries⟩
  phave leftEntry : ∀ i c w, extensionEntry h i c w → extensionEntry k i c w
  · pintro i c w old
    pexact and_right[entries(i, c, w), or_left[old]]
  phave rightEntry : ∀ i c w, extensionEntry g i c w → extensionEntry k i c w
  · pintro i c w old
    pexact and_right[entries(i, c, w), or_right[old]]
  papply formulaExtension_of_rule(a, k, n, e, r)
  · pintro i c w present
    pcases and_left[entries(i, c, w), present] with inH | inG
    · pcases hr(i, c, w)[inH] with ⟨fin, rule⟩
      pexact ⟨fin, extensionRule_mono(a, h, k, i, c, w)[leftEntry, rule]⟩
    · pcases gr(i, c, w)[inG] with ⟨fin, rule⟩
      pexact ⟨fin, extensionRule_mono(a, g, k, i, c, w)[rightEntry, rule]⟩
  · pexact finite
  · pright
    pright
    pright
    pright
    pright
    pleft
    pexact ⟨p, q, u, v, code, leftEntry(n, p, u)[hp], rightEntry(n, q, v)[gq], truth⟩

fol_theorem formulaExtension_disj : ZF ⊢ ∀ a n e r p q u v, finiteOrdinal n →
    disjCode p q e → formulaExtension a n p u → formulaExtension a n q v →
    (∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∨ s ∈ v)) →
    formulaExtension a n e r := by
  pintro a n e r p q u v finite code ⟨h, hp, hr⟩ ⟨g, gq, gr⟩ truth
  pcases extensionEntry_union_exists(h, g) with ⟨k, entries⟩
  phave leftEntry : ∀ i c w, extensionEntry h i c w → extensionEntry k i c w
  · pintro i c w old
    pexact and_right[entries(i, c, w), or_left[old]]
  phave rightEntry : ∀ i c w, extensionEntry g i c w → extensionEntry k i c w
  · pintro i c w old
    pexact and_right[entries(i, c, w), or_right[old]]
  papply formulaExtension_of_rule(a, k, n, e, r)
  · pintro i c w present
    pcases and_left[entries(i, c, w), present] with inH | inG
    · pcases hr(i, c, w)[inH] with ⟨fin, rule⟩
      pexact ⟨fin, extensionRule_mono(a, h, k, i, c, w)[leftEntry, rule]⟩
    · pcases gr(i, c, w)[inG] with ⟨fin, rule⟩
      pexact ⟨fin, extensionRule_mono(a, g, k, i, c, w)[rightEntry, rule]⟩
  · pexact finite
  · pright
    pright
    pright
    pright
    pright
    pright
    pleft
    pexact ⟨p, q, u, v, code, leftEntry(n, p, u)[hp], rightEntry(n, q, v)[gq], truth⟩

fol_theorem formulaExtension_all : ZF ⊢ ∀ a n e r p m u, finiteOrdinal n →
    allCode p e → successor n m → formulaExtension a m p u →
    (∀ s, s ∈ r ↔ assignment a n s ∧
      ∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u) →
    formulaExtension a n e r := by
  pintro a n e r p m u finite code next ⟨h, hp, rules⟩ truth
  papply formulaExtension_of_rule(a, h, n, e, r)[rules, finite]
  pright
  pright
  pright
  pright
  pright
  pright
  pright
  pleft
  pexact ⟨p, m, u, code, next, hp, truth⟩

fol_theorem formulaExtension_ex : ZF ⊢ ∀ a n e r p m u, finiteOrdinal n →
    exCode p e → successor n m → formulaExtension a m p u →
    (∀ s, s ∈ r ↔ assignment a n s ∧
      ∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u) →
    formulaExtension a n e r := by
  pintro a n e r p m u finite code next ⟨h, hp, rules⟩ truth
  papply formulaExtension_of_rule(a, h, n, e, r)[rules, finite]
  pright
  pright
  pright
  pright
  pright
  pright
  pright
  pright
  pexact ⟨p, m, u, code, next, hp, truth⟩

end ZF

end FOL

/-!
## Structural induction on evaluated formulas
`ZF.formulaExtension_induction` provides structural induction over evaluated formula codes.
-/

namespace FOL.ZF

open SetTheory

fol_theorem finiteOrdinal_of_formulaExtension_code : ZF ⊢ ∀ a n e r,
    formulaExtension a n e r → finiteOrdinal e := by
  pintro a n e r evaluation
  pcases formulaExtension_cases(a, n, e, r)[evaluation] with ⟨_, h, rule, _⟩
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · pexact finiteOrdinal_empty(e)[and_left[bot]]
  · pcases and_left[top] with ⟨z, empty, next⟩
    pexact finiteOrdinal_successor(z, e)[finiteOrdinal_empty(z)[empty], next]
  · pcases eq with ⟨i, j, code, _⟩
    pexact finiteOrdinal_of_equalCode(i, j, e)[code]
  · pcases mem with ⟨i, j, code, _⟩
    pexact finiteOrdinal_of_memCode(i, j, e)[code]
  · pcases imp with ⟨p, q, u, v, code, _⟩
    pexact finiteOrdinal_of_impCode(p, q, e)[code]
  · pcases conj with ⟨p, q, u, v, code, _⟩
    pexact finiteOrdinal_of_conjCode(p, q, e)[code]
  · pcases disj with ⟨p, q, u, v, code, _⟩
    pexact finiteOrdinal_of_disjCode(p, q, e)[code]
  · pcases all with ⟨p, m, u, code, _⟩
    pexact finiteOrdinal_of_allCode(p, e)[code]
  · pcases ex with ⟨p, m, u, code, _⟩
    pexact finiteOrdinal_of_exCode(p, e)[code]


fol_theorem truthSet_unique (P : formula of 1) : ZF ⊢ ∀ r s,
    (∀ t, t ∈ r ↔ P(t)) → (∀ t, t ∈ s ↔ P(t)) → r = s := by
  pintro r s left right
  papply ZF.extensionality(r, s)
  pintro t
  pconstructor
  · pintro member
    pexact and_right[right(t), and_left[left(t), member]]
  · pintro member
    pexact and_right[left(t), and_left[right(t), member]]

/-- Induct on the code of a formula that has a justified truth set. The step may use
the property for extensions in its history whose codes are smaller, at any assignment length. -/
fol_theorem formulaExtension_induction (P : formula of 4) : ZF ⊢
    (∀ a n e r h, finiteOrdinal n → extensionRule a h n e r →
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
      papply step(a, m, q, u, h)[fm, rule]
      pintro j p v child small
      pexact earlier(p)[small](j, v)[childExtension(j, p, v)[child]]
    · pexact hq
  pexact conclusion(e)[member](n, r)[evaluation]

end FOL.ZF

/-!
## Uniqueness of truth sets and definable sections
`ZF.formulaExtension_unique` and `ZF.definableSection_unique` prove uniqueness of truth sets
and parameter sections over any domain set.
-/

namespace FOL.ZF

open SetTheory

fol_theorem extensionRule_falsum_cases : ZF ⊢ ∀ a h n e r,
    empty e → extensionRule a h n e r →
    empty e ∧ empty r := by
  pintro a h n e r code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · pexact bot
  · phave other := and_left[top]
    pexact false_elim[empty_not_verumCode(e)[code, other]]
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[empty_not_equalCode(e, i', j')[code, other]]
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[empty_not_memCode(e, i', j')[code, other]]
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[empty_not_impCode(e, p', q')[code, other]]
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[empty_not_conjCode(e, p', q')[code, other]]
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[empty_not_disjCode(e, p', q')[code, other]]
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[empty_not_allCode(e, p')[code, other]]
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[empty_not_exCode(e, p')[code, other]]

fol_theorem extensionRule_verum_cases : ZF ⊢ ∀ a h n e r,
    verumCode e → extensionRule a h n e r →
    verumCode e ∧ ∀ s, s ∈ r ↔ assignment a n s := by
  pintro a h n e r code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_verumCode(e)[other, code]]
  · pexact top
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[verumCode_not_equalCode(e, i', j')[code, other]]
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[verumCode_not_memCode(e, i', j')[code, other]]
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[verumCode_not_impCode(e, p', q')[code, other]]
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[verumCode_not_conjCode(e, p', q')[code, other]]
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[verumCode_not_disjCode(e, p', q')[code, other]]
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[verumCode_not_allCode(e, p')[code, other]]
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[verumCode_not_exCode(e, p')[code, other]]

fol_theorem extensionRule_equal_cases : ZF ⊢ ∀ a h n e r i j,
    equalCode i j e → extensionRule a h n e r →
    ∃ i j, equalCode i j e ∧ i ∈ n ∧ j ∈ n ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ equalEntries s i j := by
  pintro a h n e r i j code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_equalCode(e, i, j)[other, code]]
  · phave other := and_left[top]
    pexact false_elim[verumCode_not_equalCode(e, i, j)[other, code]]
  · pexact eq
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[equalCode_not_memCode(e, i, j, i', j')[code, other]]
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[equalCode_not_impCode(e, i, j, p', q')[code, other]]
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[equalCode_not_conjCode(e, i, j, p', q')[code, other]]
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[equalCode_not_disjCode(e, i, j, p', q')[code, other]]
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[equalCode_not_allCode(e, i, j, p')[code, other]]
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[equalCode_not_exCode(e, i, j, p')[code, other]]

fol_theorem extensionRule_mem_cases : ZF ⊢ ∀ a h n e r i j,
    memCode i j e → extensionRule a h n e r →
    ∃ i j, memCode i j e ∧ i ∈ n ∧ j ∈ n ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ memberEntries s i j := by
  pintro a h n e r i j code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_memCode(e, i, j)[other, code]]
  · phave other := and_left[top]
    pexact false_elim[verumCode_not_memCode(e, i, j)[other, code]]
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[equalCode_not_memCode(e, i', j', i, j)[other, code]]
  · pexact mem
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[memCode_not_impCode(e, i, j, p', q')[code, other]]
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[memCode_not_conjCode(e, i, j, p', q')[code, other]]
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[memCode_not_disjCode(e, i, j, p', q')[code, other]]
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[memCode_not_allCode(e, i, j, p')[code, other]]
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[memCode_not_exCode(e, i, j, p')[code, other]]

fol_theorem extensionRule_imp_cases : ZF ⊢ ∀ a h n e r p q,
    impCode p q e → extensionRule a h n e r →
    ∃ p q u v, impCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u → s ∈ v) := by
  pintro a h n e r p q code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_impCode(e, p, q)[other, code]]
  · phave other := and_left[top]
    pexact false_elim[verumCode_not_impCode(e, p, q)[other, code]]
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[equalCode_not_impCode(e, i', j', p, q)[other, code]]
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[memCode_not_impCode(e, i', j', p, q)[other, code]]
  · pexact imp
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[impCode_not_conjCode(e, p, q, p', q')[code, other]]
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[impCode_not_disjCode(e, p, q, p', q')[code, other]]
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[impCode_not_allCode(e, p, q, p')[code, other]]
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[impCode_not_exCode(e, p, q, p')[code, other]]

fol_theorem extensionRule_conj_cases : ZF ⊢ ∀ a h n e r p q,
    conjCode p q e → extensionRule a h n e r →
    ∃ p q u v, conjCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∧ s ∈ v) := by
  pintro a h n e r p q code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_conjCode(e, p, q)[other, code]]
  · phave other := and_left[top]
    pexact false_elim[verumCode_not_conjCode(e, p, q)[other, code]]
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[equalCode_not_conjCode(e, i', j', p, q)[other, code]]
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[memCode_not_conjCode(e, i', j', p, q)[other, code]]
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[impCode_not_conjCode(e, p', q', p, q)[other, code]]
  · pexact conj
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[conjCode_not_disjCode(e, p, q, p', q')[code, other]]
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[allCode_not_conjCode(e, p', p, q)[other, code]]
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[conjCode_not_exCode(e, p, q, p')[code, other]]

fol_theorem extensionRule_disj_cases : ZF ⊢ ∀ a h n e r p q,
    disjCode p q e → extensionRule a h n e r →
    ∃ p q u v, disjCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∨ s ∈ v) := by
  pintro a h n e r p q code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_disjCode(e, p, q)[other, code]]
  · phave other := and_left[top]
    pexact false_elim[verumCode_not_disjCode(e, p, q)[other, code]]
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[equalCode_not_disjCode(e, i', j', p, q)[other, code]]
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[memCode_not_disjCode(e, i', j', p, q)[other, code]]
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[impCode_not_disjCode(e, p', q', p, q)[other, code]]
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[conjCode_not_disjCode(e, p', q', p, q)[other, code]]
  · pexact disj
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[allCode_not_disjCode(e, p', p, q)[other, code]]
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[disjCode_not_exCode(e, p, q, p')[code, other]]

fol_theorem extensionRule_all_cases : ZF ⊢ ∀ a h n e r p,
    allCode p e → extensionRule a h n e r →
    ∃ p m u, allCode p e ∧ successor n m ∧ extensionEntry h m p u ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧
        ∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → t ∈ u := by
  pintro a h n e r p code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_allCode(e, p)[other, code]]
  · phave other := and_left[top]
    pexact false_elim[verumCode_not_allCode(e, p)[other, code]]
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[equalCode_not_allCode(e, i', j', p)[other, code]]
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[memCode_not_allCode(e, i', j', p)[other, code]]
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[impCode_not_allCode(e, p', q', p)[other, code]]
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[allCode_not_conjCode(e, p, p', q')[code, other]]
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[allCode_not_disjCode(e, p, p', q')[code, other]]
  · pexact all
  · pcases ex with ⟨p', _, _, other, _⟩
    pexact false_elim[allCode_not_exCode(e, p, p')[code, other]]

fol_theorem extensionRule_ex_cases : ZF ⊢ ∀ a h n e r p,
    exCode p e → extensionRule a h n e r →
    ∃ p m u, exCode p e ∧ successor n m ∧ extensionEntry h m p u ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧
        ∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u := by
  pintro a h n e r p code rule
  pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
  · phave other := and_left[bot]
    pexact false_elim[empty_not_exCode(e, p)[other, code]]
  · phave other := and_left[top]
    pexact false_elim[verumCode_not_exCode(e, p)[other, code]]
  · pcases eq with ⟨i', j', other, _⟩
    pexact false_elim[equalCode_not_exCode(e, i', j', p)[other, code]]
  · pcases mem with ⟨i', j', other, _⟩
    pexact false_elim[memCode_not_exCode(e, i', j', p)[other, code]]
  · pcases imp with ⟨p', q', _, _, other, _⟩
    pexact false_elim[impCode_not_exCode(e, p', q', p)[other, code]]
  · pcases conj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[conjCode_not_exCode(e, p', q', p)[other, code]]
  · pcases disj with ⟨p', q', _, _, other, _⟩
    pexact false_elim[disjCode_not_exCode(e, p', q', p)[other, code]]
  · pcases all with ⟨p', _, _, other, _⟩
    pexact false_elim[allCode_not_exCode(e, p', p)[other, code]]
  · pexact ex

fol_theorem extensionRule_falsum_unique : ZF ⊢
    ∀ a n e r s k,
    (∀ x, x ∉ e) ∧ (∀ x, x ∉ r) →
    extensionRule a k n e s →
    r = s := by
  pintro a n e r s k ⟨emptyCode, emptyTruth⟩ secondRule
  phave other := extensionRule_falsum_cases(a, k, n, e, s)[emptyCode, secondRule]
  pexact natZero_unique(r, s)[emptyTruth, and_right[other]]

fol_theorem extensionRule_verum_unique : ZF ⊢ ∀ a n e r s k,
    (verumCode e ∧ ∀ t, t ∈ r ↔ assignment a n t) → extensionRule a k n e s → r = s := by
  pintro a n e r s k ⟨code, truth⟩ rule
  phave other := extensionRule_verum_cases(a, k, n, e, s)[code, rule]
  pexact (truthSet_unique (fun t => assignment a n t))(r, s)[truth, and_right[other]]

fol_theorem extensionRule_equal_unique : ZF ⊢
    ∀ a n e r s k,
    (∃ i j, equalCode i j e ∧ i ∈ n ∧ j ∈ n ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ ∃ x, valueAt s i x ∧ valueAt s j x) →
    extensionRule a k n e s →
    r = s := by
  pintro a n e r s k ⟨i, j, equalCodeHyp, _, _, equalTruth⟩ secondRule
  phave other := extensionRule_equal_cases(a, k, n, e, s, i, j)[equalCodeHyp, secondRule]
  pcases other with ⟨i', j', equalCodeHyp', _, _, equalTruth'⟩
  pcases equalCode_injective(e, i, j, i', j')[equalCodeHyp, equalCodeHyp']
      with ⟨first, second⟩
  papply (truthSet_unique (fun t => (assignment a n t) ∧
    (∃ x, (valueAt t i x) ∧ (valueAt t j x))))(r, s)[equalTruth]
  psubst first
  psubst second
  pexact equalTruth'

fol_theorem extensionRule_mem_unique : ZF ⊢
    ∀ a n e r s k,
    (∃ i j, memCode i j e ∧ i ∈ n ∧ j ∈ n ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧
        ∃ x y, valueAt s i x ∧ valueAt s j y ∧ x ∈ y) →
    extensionRule a k n e s →
    r = s := by
  pintro a n e r s k ⟨i, j, memberCode, _, _, memberTruth⟩ secondRule
  phave other := extensionRule_mem_cases(a, k, n, e, s, i, j)[memberCode, secondRule]
  pcases other with ⟨i', j', memberCode', _, _, memberTruth'⟩
  pcases memCode_injective(e, i, j, i', j')[memberCode, memberCode'] with ⟨first, second⟩
  papply (truthSet_unique (fun t => assignment a n t ∧
      ∃ x y, valueAt t i x ∧ valueAt t j y ∧ x ∈ y))(r, s)[memberTruth]
  psubst first
  psubst second
  pexact memberTruth'

fol_theorem extensionRule_imp_unique : ZF ⊢
    ∀ a n e r s h k,
    (∃ p q u v, impCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u → s ∈ v)) →
    extensionRule a k n e s →
    (∀ m p u, extensionEntry h m p u → p ∈ e →
        ∀ v, formulaExtension a m p v → u = v) →
    (∀ j f t, extensionEntry k j f t → formulaExtension a j f t) →
    r = s := by
  pintro a n e r s h k ⟨p, q, u, v, impCodeHyp, pEntry, qEntry, impTruth⟩
  pintro secondRule earlier childExtension
  phave other := extensionRule_imp_cases(a, k, n, e, s, p, q)[impCodeHyp, secondRule]
  pcases other with ⟨p', q', u', v', impCodeHyp', pEntry', qEntry', impTruth'⟩
  pcases impCode_injective(e, p, q, p', q')[impCodeHyp, impCodeHyp'] with ⟨first, second⟩
  pcases impCode_children_mem(p, q, e)[impCodeHyp] with ⟨pSmall, qSmall⟩
  phave atP : ∀ w, formulaExtension a n p w → u = w := earlier(n, p, u)[pEntry, pSmall]
  phave atQ : ∀ w, formulaExtension a n q w → v = w := earlier(n, q, v)[qEntry, qSmall]
  prw [← first] at pEntry'
  prw [← second] at qEntry'
  phave left : u = u' := atP(u')[childExtension(n, p, u')[pEntry']]
  phave right : v = v' := atQ(v')[childExtension(n, q, v')[qEntry']]
  papply (truthSet_unique (fun t => assignment a n t ∧ (t ∈ u → t ∈ v)))(r, s)[impTruth]
  psubst left
  psubst right
  pexact impTruth'

fol_theorem extensionRule_conj_unique : ZF ⊢
    ∀ a n e r s h k,
    (∃ p q u v, conjCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∧ s ∈ v)) →
    extensionRule a k n e s →
    (∀ m p u, extensionEntry h m p u → p ∈ e →
        ∀ v, formulaExtension a m p v → u = v) →
    (∀ j f t, extensionEntry k j f t → formulaExtension a j f t) →
    r = s := by
  pintro a n e r s h k ⟨p, q, u, v, conjCodeHyp, pEntry, qEntry, impTruth⟩
  pintro secondRule earlier childExtension
  phave other := extensionRule_conj_cases(a, k, n, e, s, p, q)[conjCodeHyp, secondRule]
  pcases other with ⟨p', q', u', v', conjCodeHyp', pEntry', qEntry', impTruth'⟩
  pcases conjCode_injective(e, p, q, p', q')[conjCodeHyp, conjCodeHyp'] with ⟨first, second⟩
  pcases conjCode_children_mem(p, q, e)[conjCodeHyp] with ⟨pSmall, qSmall⟩
  phave atP : ∀ w, formulaExtension a n p w → u = w := earlier(n, p, u)[pEntry, pSmall]
  phave atQ : ∀ w, formulaExtension a n q w → v = w := earlier(n, q, v)[qEntry, qSmall]
  prw [← first] at pEntry'
  prw [← second] at qEntry'
  phave left : u = u' := atP(u')[childExtension(n, p, u')[pEntry']]
  phave right : v = v' := atQ(v')[childExtension(n, q, v')[qEntry']]
  papply (truthSet_unique (fun t => assignment a n t ∧ (t ∈ u ∧ t ∈ v)))(r, s)[impTruth]
  psubst left
  psubst right
  pexact impTruth'

fol_theorem extensionRule_disj_unique : ZF ⊢
    ∀ a n e r s h k,
    (∃ p q u v, disjCode p q e ∧ extensionEntry h n p u ∧ extensionEntry h n q v ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∨ s ∈ v)) →
    extensionRule a k n e s →
    (∀ m p u, extensionEntry h m p u → p ∈ e →
        ∀ v, formulaExtension a m p v → u = v) →
    (∀ j f t, extensionEntry k j f t → formulaExtension a j f t) →
    r = s := by
  pintro a n e r s h k ⟨p, q, u, v, disjCodeHyp, pEntry, qEntry, impTruth⟩
  pintro secondRule earlier childExtension
  phave other := extensionRule_disj_cases(a, k, n, e, s, p, q)[disjCodeHyp, secondRule]
  pcases other with ⟨p', q', u', v', disjCodeHyp', pEntry', qEntry', impTruth'⟩
  pcases disjCode_injective(e, p, q, p', q')[disjCodeHyp, disjCodeHyp'] with ⟨first, second⟩
  pcases disjCode_children_mem(p, q, e)[disjCodeHyp] with ⟨pSmall, qSmall⟩
  phave atP : ∀ w, formulaExtension a n p w → u = w := earlier(n, p, u)[pEntry, pSmall]
  phave atQ : ∀ w, formulaExtension a n q w → v = w := earlier(n, q, v)[qEntry, qSmall]
  prw [← first] at pEntry'
  prw [← second] at qEntry'
  phave left : u = u' := atP(u')[childExtension(n, p, u')[pEntry']]
  phave right : v = v' := atQ(v')[childExtension(n, q, v')[qEntry']]
  papply (truthSet_unique (fun t => assignment a n t ∧ (t ∈ u ∨ t ∈ v)))(r, s)[impTruth]
  psubst left
  psubst right
  pexact impTruth'

fol_theorem extensionRule_all_unique : ZF ⊢
    ∀ a n e r s h k,
    (∃ p m u, allCode p e ∧ successor n m ∧ extensionEntry h m p u ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧ ∀ x t, x ∈ a → prependAssignment s x t →
        assignment a m t → t ∈ u) →
    extensionRule a k n e s →
    (∀ m p u, extensionEntry h m p u → p ∈ e →
        ∀ v, formulaExtension a m p v → u = v) →
    (∀ j f t, extensionEntry k j f t → formulaExtension a j f t) →
    r = s := by
  pintro a n e r s h k ⟨p, m, u, allCodeHyp, next, pEntry, allTruth⟩
  pintro secondRule earlier childExtension
  phave other := extensionRule_all_cases(a, k, n, e, s, p)[allCodeHyp, secondRule]
  pcases other with ⟨p', m', u', allCodeHyp', next', pEntry', allTruth'⟩
  phave same : p = p' := allCode_injective(e, p, p')[allCodeHyp, allCodeHyp']
  phave sameLength : m = m' := successor_unique(n, m, m')[next, next']
  phave atP : ∀ w, formulaExtension a m p w → u = w :=
      earlier(m, p, u)[pEntry, allCode_child_mem(p, e)[allCodeHyp]]
  prw [← same, ← sameLength] at pEntry'
  phave sameChild : u = u' := atP(u')[childExtension(m, p, u')[pEntry']]
  papply (truthSet_unique (fun t => assignment a n t ∧
    ∀ x w, x ∈ a → prependAssignment t x w → assignment a m w → w ∈ u))(r, s)[allTruth]
  psubst sameLength
  psubst sameChild
  pexact allTruth'

fol_theorem extensionRule_ex_unique : ZF ⊢
    ∀ a n e r s h k,
    (∃ p m u, exCode p e ∧ successor n m ∧ extensionEntry h m p u ∧
      ∀ s, s ∈ r ↔ assignment a n s ∧
        ∃ x t, x ∈ a ∧ prependAssignment s x t ∧ assignment a m t ∧ t ∈ u) →
    extensionRule a k n e s →
    (∀ m p u, extensionEntry h m p u → p ∈ e →
        ∀ v, formulaExtension a m p v → u = v) →
    (∀ j f t, extensionEntry k j f t → formulaExtension a j f t) →
    r = s := by
  pintro a n e r s h k ⟨p, m, u, exCodeHyp, next, pEntry, allTruth⟩
  pintro secondRule earlier childExtension
  phave other := extensionRule_ex_cases(a, k, n, e, s, p)[exCodeHyp, secondRule]
  pcases other with ⟨p', m', u', exCodeHyp', next', pEntry', allTruth'⟩
  phave same : p = p' := exCode_injective(e, p, p')[exCodeHyp, exCodeHyp']
  phave sameLength : m = m' := successor_unique(n, m, m')[next, next']
  phave atP : ∀ w, formulaExtension a m p w → u = w :=
      earlier(m, p, u)[pEntry, exCode_child_mem(p, e)[exCodeHyp]]
  prw [← same, ← sameLength] at pEntry'
  phave sameChild : u = u' := atP(u')[childExtension(m, p, u')[pEntry']]
  papply (truthSet_unique (fun t => assignment a n t ∧
    ∃ x w, x ∈ a ∧ prependAssignment t x w ∧ assignment a m w ∧ w ∈ u))(r, s)[allTruth]
  psubst sameLength
  psubst sameChild
  pexact allTruth'

/-- Compare two evaluations by using their common outer constructor and applying
the induction hypothesis to its immediate subformulas. -/
fol_theorem formulaExtension_unique : ZF ⊢
    ∀ a n e r s, formulaExtension a n e r → formulaExtension a n e s → r = s := by
  phave unique : ∀ a n e r, formulaExtension a n e r →
      ∀ s, formulaExtension a n e s → r = s
  · pintro a n e r evaluation
    pinduction a n e r using formulaExtension_induction
    · pintro a n e r h finite rule earlier s other
      pcases formulaExtension_cases(a, n, e, s)[other] with ⟨_, k, secondRule, childExtension⟩
      pcases rule with bot | top | eq | mem | imp | conj | disj | all | ex
      · pexact extensionRule_falsum_unique(a, n, e, r, s, k)[bot, secondRule]
      · pexact extensionRule_verum_unique(a, n, e, r, s, k)[top, secondRule]
      · pexact extensionRule_equal_unique(a, n, e, r, s, k)[eq, secondRule]
      · pexact extensionRule_mem_unique(a, n, e, r, s, k)[mem, secondRule]
      · pexact extensionRule_imp_unique(a, n, e, r, s, h, k)[imp, secondRule, earlier,
            childExtension]
      · pexact extensionRule_conj_unique(a, n, e, r, s, h, k)[conj, secondRule, earlier,
            childExtension]
      · pexact extensionRule_disj_unique(a, n, e, r, s, h, k)[disj, secondRule, earlier,
            childExtension]
      · pexact extensionRule_all_unique(a, n, e, r, s, h, k)[all, secondRule, earlier,
            childExtension]
      · pexact extensionRule_ex_unique(a, n, e, r, s, h, k)[ex, secondRule, earlier,
            childExtension]
    · pexact evaluation
  pintro a n e r s first second
  pexact unique(a, n, e, r)[first](s)[second]

/-- A formula code and a fixed parameter assignment determine the subset they define. -/
fol_theorem definableSection_unique : ZF ⊢
    ∀ a m p e b c, (∃ n r, successor m n ∧ formulaExtension a n e r ∧
      ∀ x, x ∈ b ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r) →
    (∃ n r, successor m n ∧ formulaExtension a n e r ∧
      ∀ x, x ∈ c ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r) → b = c := by
  pintro a m p e b c ⟨n, r, next, hr, hb⟩ ⟨k, s, next', hs, hc⟩
  phave sameLength : n = k := successor_unique(m, n, k)[next, next']
  prw [← sameLength] at hs
  phave sameTruth : r = s := formulaExtension_unique(a, n, e, r, s)[hr, hs]
  papply (truthSet_unique (fun x => x ∈ a ∧
    ∃ t, prependAssignment p x t ∧ t ∈ r))(b, c)[hb]
  psubst sameTruth
  pexact hc

end FOL.ZF

end
