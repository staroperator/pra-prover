module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Satisfaction
public import
  PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.ConstructorInjectivity

/-!
# Set-sized satisfaction and evaluation histories

This module constructs and characterizes the truth sets of coded formulas over any set domain
in ZF. Evaluation histories record the truth sets at earlier subformulas and assignment
lengths; constructor disjointness and induction on formula codes ensure that every coded
formula has at most one truth set at a given domain and arity.

- `ZF.formulaExtension_falsum`, `ZF.formulaExtension_equal`, `ZF.formulaExtension_mem`,
  `ZF.formulaExtension_imp`, and `ZF.formulaExtension_all` construct evaluation histories for
  atomic formulas and propagate them across implication and universal quantification.
- `ZF.formulaExtension_induction` provides structural induction over evaluated formula codes.
- `ZF.formulaExtension_unique` and `ZF.definableSection_unique` prove uniqueness of truth sets
  and parameter sections over any domain set.
-/

pra

/-! ## Atomic truth sets for coded formulas -/

namespace FOL

namespace ZF

open SetTheory

fol_theorem extensionEntry_singleton_exists : ZF ⊢ ∀ n e r, ∃ g,
    extensionEntry(g, n, e, r) ∧
    ∀ m p u, extensionEntry(g, m, p, u) → m = n ∧ p = e ∧ u = r := by
  pintro n e r
  pcases orderedPair_exists[n, e] with ⟨c, hc⟩
  pcases orderedPair_exists[c, r] with ⟨w, hw⟩
  pcases ZF.pairing[w, w] with ⟨g, hg⟩
  pexists g
  pconstructor
  · pexists c
    pconstructor
    · pexact hc
    pexists w
    pconstructor
    · papply hg[w]
      pleft
      prefl
    · pexact hw
  · pintro m p u entry
    pcases entry with ⟨d, hd, v, hv, pair⟩
    phave eq : v = w
    · papply unorderedPair_self_mem[w, g, v]
      · pexact hg
      · pexact hv
    phave ends : d = c ∧ u = r
    · papply orderedPair_inj[d, u, c, r, w]
      · phave reverse : w = v
        · psymm
          pexact eq
        psubst reverse
        pexact pair
      · pexact hw
    pcases ends with ⟨baseEntry, last⟩
    phave indices : m = n ∧ p = e
    · papply orderedPair_inj[m, p, n, e, c]
      · phave reverse : c = d
        · psymm
          pexact baseEntry
        psubst reverse
        pexact hd
      · pexact hc
    pcases indices with ⟨length, code⟩
    pconstructor
    · pexact length
    pconstructor
    · pexact code
    · pexact last

fol_theorem formulaExtension_singleton : ZF ⊢ ∀ a n e r,
    finiteOrdinal(n) → (∀ h, extensionRule(a, h, n, e, r)) →
    formulaExtension(a, n, e, r) := by
  pintro a n e r finite rule
  pcases extensionEntry_singleton_exists[n, e, r] with ⟨h, baseEntry, only⟩
  pexists h
  pconstructor
  · pexact baseEntry
  · pintro m p u entry
    phave same : m = n ∧ p = e ∧ u = r
    · papply only[m, p, u]
      pexact entry
    pcases same with ⟨length, code, truth⟩
    psubst length
    psubst code
    psubst truth
    pconstructor
    · pexact finite
    · pexact rule[h]

fol_theorem formulaExtension_falsum : ZF ⊢ ∀ a n e r, finiteOrdinal(n) →
    isEmpty(e) → isEmpty(r) → formulaExtension(a, n, e, r) := by
  pintro a n e r finite code empty
  papply formulaExtension_singleton[a, n, e, r]
  · pexact finite
  · pintro h
    pleft
    pconstructor
    · pexact code
    · pexact empty

fol_theorem formulaExtension_equal : ZF ⊢ ∀ a n e r i j, finiteOrdinal(n) →
    equalCode(i, j, e) → i ∈ n → j ∈ n →
    (∀ s, s ∈ r ↔
      (assignment(a, n, s) ∧ (∃ x, valueAt(s, i, x) ∧ valueAt(s, j, x)))) →
    formulaExtension(a, n, e, r) := by
  pintro a n e r i j finite code hi hj truth
  papply formulaExtension_singleton[a, n, e, r]
  · pexact finite
  · pintro h
    pright
    pleft
    pexists i
    pexists j
    pconstructor
    · pexact code
    pconstructor
    · pexact hi
    pconstructor
    · pexact hj
    · pexact truth

fol_theorem formulaExtension_mem : ZF ⊢ ∀ a n e r i j, finiteOrdinal(n) →
    memCode(i, j, e) → i ∈ n → j ∈ n →
    (∀ s, s ∈ r ↔
      (assignment(a, n, s) ∧ (∃ x y, valueAt(s, i, x) ∧ valueAt(s, j, y) ∧ x ∈ y))) →
    formulaExtension(a, n, e, r) := by
  pintro a n e r i j finite code hi hj truth
  papply formulaExtension_singleton[a, n, e, r]
  · pexact finite
  · pintro h
    pright
    pright
    pleft
    pexists i
    pexists j
    pconstructor
    · pexact code
    pconstructor
    · pexact hi
    pconstructor
    · pexact hj
    · pexact truth

end ZF

end FOL

/-! ## Truth sets for compound formulas -/

namespace FOL

namespace ZF

open SetTheory

/-- Recover the rule for a formula extension along with the set that justifies its entries. -/
fol_theorem formulaExtension_cases : ZF ⊢ ∀ a n e r, formulaExtension(a, n, e, r) →
    finiteOrdinal(n) ∧ ∃ h, extensionRule(a, h, n, e, r) ∧
      ∀ m p u, extensionEntry(h, m, p, u) → formulaExtension(a, m, p, u) := by
  pintro a n e r witness
  pcases witness with ⟨h, entry, rules⟩
  phave valid : finiteOrdinal(n) ∧ extensionRule(a, h, n, e, r)
  · papply rules[n, e, r]
    pexact entry
  pcases valid with ⟨finite, rule⟩
  pconstructor
  · pexact finite
  pexists h
  pconstructor
  · pexact rule
  · pintro m p u child
    pexists h
    pconstructor
    · pexact child
    · pexact rules

fol_theorem extensionRule_mono : ZF ⊢ ∀ a h k n e r,
    (∀ m p u, extensionEntry(h, m, p, u) → extensionEntry(k, m, p, u)) →
    extensionRule(a, h, n, e, r) → extensionRule(a, k, n, e, r) := by
  pintro a h k n e r preserve rule
  pcases rule with bot | eq | mem | imp | all
  · pleft
    pexact bot
  · pright
    pleft
    pexact eq
  · pright
    pright
    pleft
    pexact mem
  · pcases imp with ⟨p, q, u, v, code, hp, hq, truth⟩
    pright
    pright
    pright
    pleft
    pexists p
    pexists q
    pexists u
    pexists v
    pconstructor
    · pexact code
    pconstructor
    · papply preserve[n, p, u]
      pexact hp
    pconstructor
    · papply preserve[n, q, v]
      pexact hq
    · pexact truth
  · pcases all with ⟨p, m, u, code, next, hp, truth⟩
    pright
    pright
    pright
    pright
    pexists p
    pexists m
    pexists u
    pconstructor
    · pexact code
    pconstructor
    · pexact next
    pconstructor
    · papply preserve[m, p, u]
      pexact hp
    · pexact truth

fol_theorem extensionEntry_union : ZF ⊢ ∀ h g k,
    (∀ w, w ∈ k ↔ (w ∈ h ∨ w ∈ g)) →
    ∀ n e r, extensionEntry(k, n, e, r) ↔
      (extensionEntry(h, n, e, r) ∨ extensionEntry(g, n, e, r)) := by
  pintro h g k members n e r
  pconstructor
  · pintro entry
    pcases entry with ⟨p, pair, w, hw, last⟩
    phave cases : w ∈ h ∨ w ∈ g
    · papply members[w]
      pexact hw
    pcases cases with old | old
    · pleft
      pexists p
      pconstructor
      · pexact pair
      pexists w
      pconstructor
      · pexact old
      · pexact last
    · pright
      pexists p
      pconstructor
      · pexact pair
      pexists w
      pconstructor
      · pexact old
      · pexact last
  · pintro entry
    pcases entry with ⟨p, pair, w, hw, last⟩ | ⟨p, pair, w, hw, last⟩
    · pexists p
      pconstructor
      · pexact pair
      pexists w
      pconstructor
      · papply members[w]
        pleft
        pexact hw
      · pexact last
    · pexists p
      pconstructor
      · pexact pair
      pexists w
      pconstructor
      · papply members[w]
        pright
        pexact hw
      · pexact last

fol_theorem extensionEntry_union_exists : ZF ⊢ ∀ h g, ∃ k,
    ∀ n e r, extensionEntry(k, n, e, r) ↔
      (extensionEntry(h, n, e, r) ∨ extensionEntry(g, n, e, r)) := by
  pintro h g
  pcases ZF.pairing[h, g] with ⟨d, hd⟩
  pcases ZF.unionSet[d] with ⟨k, hk⟩
  pexists k
  papply extensionEntry_union[h, g, k]
  pintro w
  pconstructor
  · pintro hw
    phave hit : ∃ t, t ∈ d ∧ w ∈ t
    · papply hk[w]
      pexact hw
    pcases hit with ⟨t, ht, wt⟩
    phave cases : t = h ∨ t = g
    · papply hd[t]
      pexact ht
    pcases cases with eh | eg
    · pleft
      phave reverse : h = t
      · psymm
        pexact eh
      psubst reverse
      pexact wt
    · pright
      phave reverse : g = t
      · psymm
        pexact eg
      psubst reverse
      pexact wt
  · pintro hw
    papply hk[w]
    pcases hw with hh | hg
    · pexists h
      pconstructor
      · papply hd[h]
        pleft
        prefl
      · pexact hh
    · pexists g
      pconstructor
      · papply hd[g]
        pright
        prefl
      · pexact hg

fol_theorem formulaExtension_of_rule : ZF ⊢ ∀ a h n e r,
    (∀ m p u, extensionEntry(h, m, p, u) → finiteOrdinal(m) ∧
      extensionRule(a, h, m, p, u)) →
    finiteOrdinal(n) →
    extensionRule(a, h, n, e, r) →
    formulaExtension(a, n, e, r) := by
  pintro a h n e r rules finite rule
  pcases extensionEntry_singleton_exists[n, e, r] with ⟨g, entry, only⟩
  pcases extensionEntry_union_exists[h, g] with ⟨k, entries⟩
  phave preserve : ∀ m p u, extensionEntry(h, m, p, u) → extensionEntry(k, m, p, u)
  · pintro m p u old
    papply entries[m, p, u]
    pleft
    pexact old
  pexists k
  pconstructor
  · papply entries[n, e, r]
    pright
    pexact entry
  · pintro m p u present
    phave previous : extensionEntry(h, m, p, u) ∨ extensionEntry(g, m, p, u)
    · papply entries[m, p, u]
      pexact present
    phave valid : finiteOrdinal(m) ∧
        extensionRule(a, h, m, p, u)
    · pcases previous with old | new
      · papply rules[m, p, u]
        pexact old
      · phave same : m = n ∧ p = e ∧ u = r
        · papply only[m, p, u]
          pexact new
        pcases same with ⟨length, code, truth⟩
        psubst length
        psubst code
        psubst truth
        pconstructor
        · pexact finite
        · pexact rule
    pcases valid with ⟨fin, oldRule⟩
    pconstructor
    · pexact fin
    papply extensionRule_mono[a, h, k, m, p, u]
    · pexact preserve
    · pexact oldRule

fol_theorem formulaExtension_imp : ZF ⊢ ∀ a n e r p q u v, finiteOrdinal(n) →
    impCode(p, q, e) → formulaExtension(a, n, p, u) → formulaExtension(a, n, q, v) →
    (∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (s ∈ u → s ∈ v))) →
    formulaExtension(a, n, e, r) := by
  pintro a n e r p q u v finite code antecedent consequent truth
  pcases antecedent with ⟨h, hp, hr⟩
  pcases consequent with ⟨g, gq, gr⟩
  pcases extensionEntry_union_exists[h, g] with ⟨k, entries⟩
  phave leftEntry : ∀ i c w, extensionEntry(h, i, c, w) → extensionEntry(k, i, c, w)
  · pintro i c w old
    papply entries[i, c, w]
    pleft
    pexact old
  phave rightEntry : ∀ i c w, extensionEntry(g, i, c, w) → extensionEntry(k, i, c, w)
  · pintro i c w old
    papply entries[i, c, w]
    pright
    pexact old
  papply formulaExtension_of_rule[a, k, n, e, r]
  · pintro i c w present
    phave old : extensionEntry(h, i, c, w) ∨ extensionEntry(g, i, c, w)
    · papply entries[i, c, w]
      pexact present
    pcases old with inH | inG
    · phave valid : finiteOrdinal(i) ∧
          extensionRule(a, h, i, c, w)
      · papply hr[i, c, w]
        pexact inH
      pcases valid with ⟨fin, rule⟩
      pconstructor
      · pexact fin
      papply extensionRule_mono[a, h, k, i, c, w]
      · pexact leftEntry
      · pexact rule
    · phave valid : finiteOrdinal(i) ∧
          extensionRule(a, g, i, c, w)
      · papply gr[i, c, w]
        pexact inG
      pcases valid with ⟨fin, rule⟩
      pconstructor
      · pexact fin
      papply extensionRule_mono[a, g, k, i, c, w]
      · pexact rightEntry
      · pexact rule
  · pexact finite
  · pright
    pright
    pright
    pleft
    pexists p
    pexists q
    pexists u
    pexists v
    pconstructor
    · pexact code
    pconstructor
    · papply leftEntry[n, p, u]
      pexact hp
    pconstructor
    · papply rightEntry[n, q, v]
      pexact gq
    · pexact truth

fol_theorem formulaExtension_all : ZF ⊢ ∀ a n e r p m u, finiteOrdinal(n) →
    allCode(p, e) → successor(n, m) → formulaExtension(a, m, p, u) →
    (∀ s, s ∈ r ↔ (assignment(a, n, s) ∧
      (∀ x t, x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u))) →
    formulaExtension(a, n, e, r) := by
  pintro a n e r p m u finite code next child truth
  pcases child with ⟨h, hp, rules⟩
  papply formulaExtension_of_rule[a, h, n, e, r]
  · pexact rules
  · pexact finite
  · pright
    pright
    pright
    pright
    pexists p
    pexists m
    pexists u
    pconstructor
    · pexact code
    pconstructor
    · pexact next
    pconstructor
    · pexact hp
    · pexact truth

end ZF

end FOL

/-! ## Structural induction on evaluated formulas -/

namespace FOL.ZF

open SetTheory

fol_theorem finiteOrdinal_of_formulaExtension_code : ZF ⊢ ∀ a n e r,
    formulaExtension(a, n, e, r) → finiteOrdinal(e) := by
  pintro a n e r evaluation
  phave valid : finiteOrdinal(n) ∧ ∃ h, extensionRule(a, h, n, e, r) ∧
      ∀ m p u, extensionEntry(h, m, p, u) → formulaExtension(a, m, p, u)
  · papply formulaExtension_cases[a, n, e, r]
    pexact evaluation
  pcases valid with ⟨_, h, rule, _⟩
  pcases rule with bot | eq | mem | imp | all
  · pcases bot with ⟨empty, _⟩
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

fol_theorem truthSet_unique (P : formula of 1) : ZF ⊢ ∀ r s,
    (∀ t, t ∈ r ↔ P(t)) → (∀ t, t ∈ s ↔ P(t)) → r = s := by
  pintro r s left right
  papply ZF.extensionality[r, s]
  pintro t
  pconstructor
  · pintro member
    papply right[t]
    papply left[t]
    pexact member
  · pintro member
    papply left[t]
    papply right[t]
    pexact member

/-- Induct on the code of a formula that has a justified truth set. The step may use
the property for extensions in its history whose codes are smaller, at any assignment length. -/
fol_theorem formulaExtension_induction (P : formula of 4) : ZF ⊢
    (∀ a n e r h, finiteOrdinal(n) → extensionRule(a, h, n, e, r) →
      (∀ m p u, extensionEntry(h, m, p, u) → p ∈ e → P(a, m, p, u)) →
      P(a, n, e, r)) →
    ∀ a n e r, formulaExtension(a, n, e, r) → P(a, n, e, r) := by
  pintro step a n e r evaluation
  phave finite : finiteOrdinal(e)
  · papply finiteOrdinal_of_formulaExtension_code[a, n, e, r]
    pexact evaluation
  pcases finite with ⟨ord, _⟩
  pcases successor_exists[e] with ⟨d, next⟩
  phave od : ordinal(d)
  · papply ordinal_successor[e, d]
    · pexact ord
    · pexact next
  phave member : e ∈ d
  · papply successor_mem_self[e, d]
    pexact next
  phave conclusion : ∀ q, q ∈ d → ∀ m u, formulaExtension(a, m, q, u) → P(a, m, q, u)
  · papply (ordinal_induction
      (fun q => ∀ m u, formulaExtension(a, m, q, u) → P(a, m, q, u)))[d]
    · pexact od
    · pintro q hq earlier m u extension
      phave case : finiteOrdinal(m) ∧ ∃ h, extensionRule(a, h, m, q, u) ∧
          ∀ j p v, extensionEntry(h, j, p, v) → formulaExtension(a, j, p, v)
      · papply formulaExtension_cases[a, m, q, u]
        pexact extension
      pcases case with ⟨fm, h, rule, childExtension⟩
      papply step[a, m, q, u, h]
      · pexact fm
      · pexact rule
      · pintro j p v child small
        phave atP : ∀ j v, formulaExtension(a, j, p, v) → P(a, j, p, v)
        · papply earlier[p]
          pexact small
        papply atP[j, v]
        papply childExtension[j, p, v]
        pexact child
  phave atE : ∀ m u, formulaExtension(a, m, e, u) → P(a, m, e, u)
  · papply conclusion[e]
    pexact member
  papply atE[n, r]
  pexact evaluation

end FOL.ZF

/-! ## Uniqueness of truth sets and definable sections -/

namespace FOL.ZF

open SetTheory

fol_theorem extensionRule_falsum_unique : ZF ⊢
    ∀ a n e r s k,
    ((∀ x, x ∉ e) ∧ (∀ x, x ∉ r)) →
    extensionRule(a, k, n, e, s) →
    r = s := by
  pintro a n e r s k
  pintro bot secondRule
  pcases bot with ⟨emptyCode, emptyTruth⟩
  pcases secondRule with bot | eq | mem | imp | all
  · pcases bot with ⟨_, emptyTruth'⟩
    papply natZero_unique[r, s]
    · pexact emptyTruth
    · pexact emptyTruth'
  · pcases eq with ⟨i', j', equalCodeHyp', _⟩
    pexfalso
    papply empty_not_equalCode[e, i', j']
    · pexact emptyCode
    · pexact equalCodeHyp'
  · pcases mem with ⟨i', j', memberCode', _⟩
    pexfalso
    papply empty_not_memCode[e, i', j']
    · pexact emptyCode
    · pexact memberCode'
  · pcases imp with ⟨p', q', _, _, impCodeHyp', _⟩
    pexfalso
    papply empty_not_impCode[e, p', q']
    · pexact emptyCode
    · pexact impCodeHyp'
  · pcases all with ⟨p', _, _, allCodeHyp', _⟩
    pexfalso
    papply empty_not_allCode[e, p']
    · pexact emptyCode
    · pexact allCodeHyp'

fol_theorem extensionRule_equal_unique : ZF ⊢
    ∀ a n e r s k,
    (∃ i j, equalCode(i, j, e) ∧ i ∈ n ∧ j ∈ n ∧
      ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (∃ x, valueAt(s, i, x) ∧ valueAt(s, j, x)))) →
    extensionRule(a, k, n, e, s) →
    r = s := by
  pintro a n e r s k
  pintro eq secondRule
  pcases eq with ⟨i, j, equalCodeHyp, _, _, equalTruth⟩
  pcases secondRule with bot | eq | mem | imp | all
  · pcases bot with ⟨emptyCode', _⟩
    pexfalso
    papply empty_not_equalCode[e, i, j]
    · pexact emptyCode'
    · pexact equalCodeHyp
  · pcases eq with ⟨i', j', equalCodeHyp', _, _, equalTruth'⟩
    phave same : i = i' ∧ j = j'
    · papply equalCode_injective[e, i, j, i', j']
      · pexact equalCodeHyp
      · pexact equalCodeHyp'
    pcases same with ⟨first, second⟩
    papply (truthSet_unique (fun t => assignment(a, n, t) ∧
      (∃ x, valueAt(t, i, x) ∧ valueAt(t, j, x))))[r, s]
    · pexact equalTruth
    · psubst first
      psubst second
      pexact equalTruth'
  · pcases mem with ⟨i', j', memberCode', _⟩
    pexfalso
    papply equalCode_not_memCode[e, i, j, i', j']
    · pexact equalCodeHyp
    · pexact memberCode'
  · pcases imp with ⟨p', q', _, _, impCodeHyp', _⟩
    pexfalso
    papply equalCode_not_impCode[e, i, j, p', q']
    · pexact equalCodeHyp
    · pexact impCodeHyp'
  · pcases all with ⟨p', _, _, allCodeHyp', _⟩
    pexfalso
    papply equalCode_not_allCode[e, i, j, p']
    · pexact equalCodeHyp
    · pexact allCodeHyp'

fol_theorem extensionRule_mem_unique : ZF ⊢
    ∀ a n e r s k,
    (∃ i j, memCode(i, j, e) ∧ i ∈ n ∧ j ∈ n ∧
      ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧
        (∃ x y, valueAt(s, i, x) ∧ valueAt(s, j, y) ∧ x ∈ y))) →
    extensionRule(a, k, n, e, s) →
    r = s := by
  pintro a n e r s k
  pintro mem secondRule
  pcases mem with ⟨i, j, memberCode, _, _, memberTruth⟩
  pcases secondRule with bot | eq | mem | imp | all
  · pcases bot with ⟨emptyCode', _⟩
    pexfalso
    papply empty_not_memCode[e, i, j]
    · pexact emptyCode'
    · pexact memberCode
  · pcases eq with ⟨i', j', equalCodeHyp', _⟩
    pexfalso
    papply equalCode_not_memCode[e, i', j', i, j]
    · pexact equalCodeHyp'
    · pexact memberCode
  · pcases mem with ⟨i', j', memberCode', _, _, memberTruth'⟩
    phave same : i = i' ∧ j = j'
    · papply memCode_injective[e, i, j, i', j']
      · pexact memberCode
      · pexact memberCode'
    pcases same with ⟨first, second⟩
    papply (truthSet_unique (fun t => assignment(a, n, t) ∧
        (∃ x y, valueAt(t, i, x) ∧ valueAt(t, j, y) ∧ x ∈ y)))[r, s]
    · pexact memberTruth
    · psubst first
      psubst second
      pexact memberTruth'
  · pcases imp with ⟨p', q', _, _, impCodeHyp', _⟩
    pexfalso
    papply memCode_not_impCode[e, i, j, p', q']
    · pexact memberCode
    · pexact impCodeHyp'
  · pcases all with ⟨p', _, _, allCodeHyp', _⟩
    pexfalso
    papply memCode_not_allCode[e, i, j, p']
    · pexact memberCode
    · pexact allCodeHyp'

fol_theorem extensionRule_imp_unique : ZF ⊢
    ∀ a n e r s h k,
    (∃ p q u v, impCode(p, q, e) ∧ extensionEntry(h, n, p, u) ∧ extensionEntry(h, n, q, v) ∧
      ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (s ∈ u → s ∈ v))) →
    extensionRule(a, k, n, e, s) →
    (∀ m p u, extensionEntry(h, m, p, u) → p ∈ e →
        ∀ v, formulaExtension(a, m, p, v) → u = v) →
    (∀ j f t, extensionEntry(k, j, f, t) → formulaExtension(a, j, f, t)) →
    r = s := by
  pintro a n e r s h k
  pintro imp secondRule earlier childExtension
  pcases imp with ⟨p, q, u, v, impCodeHyp, pEntry, qEntry, impTruth⟩
  pcases secondRule with bot | eq | mem | imp | all
  · pcases bot with ⟨emptyCode', _⟩
    pexfalso
    papply empty_not_impCode[e, p, q]
    · pexact emptyCode'
    · pexact impCodeHyp
  · pcases eq with ⟨i', j', equalCodeHyp', _⟩
    pexfalso
    papply equalCode_not_impCode[e, i', j', p, q]
    · pexact equalCodeHyp'
    · pexact impCodeHyp
  · pcases mem with ⟨i', j', memberCode', _⟩
    pexfalso
    papply memCode_not_impCode[e, i', j', p, q]
    · pexact memberCode'
    · pexact impCodeHyp
  · pcases imp with ⟨p', q', u', v', impCodeHyp', pEntry', qEntry', impTruth'⟩
    phave same : p = p' ∧ q = q'
    · papply impCode_injective[e, p, q, p', q']
      · pexact impCodeHyp
      · pexact impCodeHyp'
    pcases same with ⟨first, second⟩
    phave bounds : p ∈ e ∧ q ∈ e
    · papply impCode_children_mem[p, q, e]
      pexact impCodeHyp
    pcases bounds with ⟨pSmall, qSmall⟩
    phave atP : ∀ w, formulaExtension(a, n, p, w) → u = w
    · papply earlier[n, p, u]
      · pexact pEntry
      · pexact pSmall
    phave atQ : ∀ w, formulaExtension(a, n, q, w) → v = w
    · papply earlier[n, q, v]
      · pexact qEntry
      · pexact qSmall
    phave left : u = u'
    · papply atP[u']
      papply childExtension[n, p, u']
      psubst first
      pexact pEntry'
    phave right : v = v'
    · papply atQ[v']
      papply childExtension[n, q, v']
      psubst second
      pexact qEntry'
    papply (truthSet_unique (fun t => assignment(a, n, t) ∧ (t ∈ u → t ∈ v)))[r, s]
    · pexact impTruth
    · psubst left
      psubst right
      pexact impTruth'
  · pcases all with ⟨p', _, _, allCodeHyp', _⟩
    pexfalso
    papply impCode_not_allCode[e, p, q, p']
    · pexact impCodeHyp
    · pexact allCodeHyp'

fol_theorem extensionRule_all_unique : ZF ⊢
    ∀ a n e r s h k,
    (∃ p m u, allCode(p, e) ∧ successor(n, m) ∧ extensionEntry(h, m, p, u) ∧
      ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (∀ x t, x ∈ a → prependAssignment(s, x, t) →
        assignment(a, m, t) → t ∈ u))) →
    extensionRule(a, k, n, e, s) →
    (∀ m p u, extensionEntry(h, m, p, u) → p ∈ e →
        ∀ v, formulaExtension(a, m, p, v) → u = v) →
    (∀ j f t, extensionEntry(k, j, f, t) → formulaExtension(a, j, f, t)) →
    r = s := by
  pintro a n e r s h k
  pintro all secondRule earlier childExtension
  pcases all with ⟨p, m, u, allCodeHyp, next, pEntry, allTruth⟩
  pcases secondRule with bot | eq | mem | imp | all
  · pcases bot with ⟨emptyCode', _⟩
    pexfalso
    papply empty_not_allCode[e, p]
    · pexact emptyCode'
    · pexact allCodeHyp
  · pcases eq with ⟨i', j', equalCodeHyp', _⟩
    pexfalso
    papply equalCode_not_allCode[e, i', j', p]
    · pexact equalCodeHyp'
    · pexact allCodeHyp
  · pcases mem with ⟨i', j', memberCode', _⟩
    pexfalso
    papply memCode_not_allCode[e, i', j', p]
    · pexact memberCode'
    · pexact allCodeHyp
  · pcases imp with ⟨p', q', _, _, impCodeHyp', _⟩
    pexfalso
    papply impCode_not_allCode[e, p', q', p]
    · pexact impCodeHyp'
    · pexact allCodeHyp
  · pcases all with ⟨p', m', u', allCodeHyp', next', pEntry', allTruth'⟩
    phave same : p = p'
    · papply allCode_injective[e, p, p']
      · pexact allCodeHyp
      · pexact allCodeHyp'
    phave sameLength : m = m'
    · papply successor_unique[n, m, m']
      · pexact next
      · pexact next'
    phave atP : ∀ w, formulaExtension(a, m, p, w) → u = w
    · papply earlier[m, p, u]
      · pexact pEntry
      · papply allCode_child_mem[p, e]
        pexact allCodeHyp
    phave sameChild : u = u'
    · papply atP[u']
      papply childExtension[m, p, u']
      psubst same
      psubst sameLength
      pexact pEntry'
    papply (truthSet_unique (fun t => assignment(a, n, t) ∧
      (∀ x w, x ∈ a → prependAssignment(t, x, w) → assignment(a, m, w) → w ∈ u)))[r, s]
    · pexact allTruth
    · psubst sameLength
      psubst sameChild
      pexact allTruth'

/-- Compare two evaluations by using their common outer constructor and applying
the induction hypothesis to its immediate subformulas. -/
fol_theorem formulaExtension_unique : ZF ⊢
    ∀ a n e r s, formulaExtension(a, n, e, r) → formulaExtension(a, n, e, s) → r = s := by
  phave unique : ∀ a n e r, formulaExtension(a, n, e, r) →
      ∀ s, formulaExtension(a, n, e, s) → r = s
  · papply (formulaExtension_induction
      (fun a n e r => ∀ s, formulaExtension(a, n, e, s) → r = s))
    pintro a n e r h finite rule earlier s other
    phave view : finiteOrdinal(n) ∧ ∃ k, extensionRule(a, k, n, e, s) ∧
        ∀ j f t, extensionEntry(k, j, f, t) → formulaExtension(a, j, f, t)
    · papply formulaExtension_cases[a, n, e, s]
      pexact other
    pcases view with ⟨_, k, secondRule, childExtension⟩
    pcases rule with bot | eq | mem | imp | all
    · papply extensionRule_falsum_unique[a, n, e, r, s, k]
      · pexact bot
      · pexact secondRule
    · papply extensionRule_equal_unique[a, n, e, r, s, k]
      · pexact eq
      · pexact secondRule
    · papply extensionRule_mem_unique[a, n, e, r, s, k]
      · pexact mem
      · pexact secondRule
    · papply extensionRule_imp_unique[a, n, e, r, s, h, k]
      · pexact imp
      · pexact secondRule
      · pexact earlier
      · pexact childExtension
    · papply extensionRule_all_unique[a, n, e, r, s, h, k]
      · pexact all
      · pexact secondRule
      · pexact earlier
      · pexact childExtension
  pintro a n e r s first second
  phave atR : ∀ s, formulaExtension(a, n, e, s) → r = s
  · papply unique[a, n, e, r]
    pexact first
  papply atR[s]
  pexact second

/-- A formula code and a fixed parameter assignment determine the subset they define. -/
fol_theorem definableSection_unique : ZF ⊢
    ∀ a m p e b c, (∃ n r, successor(m, n) ∧ formulaExtension(a, n, e, r) ∧
      (∀ x, x ∈ b ↔ x ∈ a ∧ ∃ s, prependAssignment(p, x, s) ∧ s ∈ r)) →
    (∃ n r, successor(m, n) ∧ formulaExtension(a, n, e, r) ∧
      (∀ x, x ∈ c ↔ x ∈ a ∧ ∃ s, prependAssignment(p, x, s) ∧ s ∈ r)) → b = c := by
  pintro a m p e b c left right
  pcases left with ⟨n, r, next, hr, hb⟩
  pcases right with ⟨k, s, next', hs, hc⟩
  phave sameLength : n = k
  · papply successor_unique[m, n, k]
    · pexact next
    · pexact next'
  phave sameTruth : r = s
  · papply formulaExtension_unique[a, n, e, r, s]
    · pexact hr
    · psubst sameLength
      pexact hs
  papply (truthSet_unique (fun x => x ∈ a ∧
    ∃ t, prependAssignment(p, x, t) ∧ t ∈ r))[b, c]
  · pexact hb
  · psubst sameTruth
    pexact hc

end FOL.ZF

end
