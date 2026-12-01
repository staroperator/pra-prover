module

public import PRAProver.Library.FOL.SetTheory.Defs.Constructible
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.DefinableSubset

/-!
# The constructible hierarchy in ZF

This module constructs the transfinite hierarchy of constructible levels `L_α` in ZF and
establishes its structural properties: existence and uniqueness at every ordinal, transitivity
and cumulative growth, constructible ranks and covering levels, closure of limit levels under
pairing, and the existence of an inductive constructible set.

- `ZF.initial_constructible_levels` and `ZF.constructible_inhabited` compute `L_0` and `L_1`
  and show that the empty set makes `L` inhabited.
- `ZF.levelSequence_unique` and `ZF.constructibleLevel_unique` prove that level sequences
  agree on common stages and determine a unique level at each ordinal.
- `ZF.exists_unique_level` and `ZF.constructibleLevel_constructible` prove that every ordinal
  has a constructible level `L_α` which itself belongs to `L`.
- `ZF.transitive_L` and `ZF.level_transitive_and_contains_earlier` show that `L` and each
  level `L_α` are transitive and cumulative.
- `ZF.exists_unique_constructibleRank` and `ZF.exists_level_covering` assign each
  constructible set its least witnessing ordinal and cover any set of constructible elements
  by a single level.
- `ZF.orderedPair_mem_limit_level` and `ZF.exists_constructible_inductiveSet` prove pairing
  closure at limit levels and build an inductive set inside `L`.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## Values of the first two constructible levels -/

fol_theorem isEmpty_of_levelSequence_value : ZF ⊢ ∀ h length e b,
    levelSequence(h, length) → e ∈ length → isEmpty(e) →
    valueAt(h, e, b) → isEmpty(b) := by
  pintro h length e b hseq he heEmpty hvalue
  pcases hseq with ⟨_, hlevels⟩
  phave hrules : (isEmpty(e) → isEmpty(b)) ∧
      (∀ i a, successor(i, e) → valueAt(h, i, a) → definablePowerset(a, b)) ∧
      (limitOrdinal(e) → unionOfLevels(h, e, b))
  · papply hlevels[e, b]
    · pexact he
    · pexact hvalue
  · pcases hrules with ⟨hzero, _, _⟩
    papply hzero
    pexact heEmpty

fol_theorem eq_of_isEmpty : ZF ⊢ ∀ a b, isEmpty(a) → isEmpty(b) → a = b := by
  pintro a b ha hb
  papply ZF.extensionality[a, b]
  pintro x
  pconstructor
  · pintro hx
    pexfalso
    papply ha[x]
    pexact hx
  · pintro hx
    pexfalso
    papply hb[x]
    pexact hx

fol_theorem constructibleLevel_zero_value : ZF ⊢ ∀ e b,
    isEmpty(e) → constructibleLevel(e, b) → b = e := by
  pintro e b he hlevel
  pcases hlevel with ⟨_, length, h, hsucc, hseq, hvalue⟩
  phave hb : isEmpty(b)
  · papply isEmpty_of_levelSequence_value[h, length, e, b]
    · pexact hseq
    · papply hsucc[e]
      pright
      prefl
    · pexact he
    · pexact hvalue
  · papply eq_of_isEmpty[b, e]
    · pexact hb
    · pexact he

fol_theorem constructibleLevel_one_value : ZF ⊢ ∀ e one b,
    isEmpty(e) → successor(e, one) → definablePowerset(e, one) →
    constructibleLevel(one, b) → b = one := by
  pintro e one b he hsucc hdef hlevel
  pcases hlevel with ⟨_, length, h, hnext, hseq, hvalue⟩
  phave heLength : e ∈ length
  · papply hnext[e]
    pleft
    papply hsucc[e]
    pright
    prefl
  · phave hread : ∃ a, valueAt(h, e, a) ∧ ∀ z, valueAt(h, e, z) → z = a
    · pcases hseq with ⟨hfun, _⟩
      pcases hfun with ⟨_, htotal⟩
      papply htotal[e]
      pexact heLength
    · pcases hread with ⟨a, ha, _⟩
      phave haEmpty : isEmpty(a)
      · papply isEmpty_of_levelSequence_value[h, length, e, a]
        · pexact hseq
        · pexact heLength
        · pexact he
        · pexact ha
      · phave heEq : e = a
        · papply eq_of_isEmpty[e, a]
          · pexact he
          · pexact haEmpty
        · papply definablePowerset_unique[e, b, one]
          · phave hrules : (isEmpty(one) → isEmpty(b)) ∧
                (∀ i v, successor(i, one) → valueAt(h, i, v) → definablePowerset(v, b)) ∧
                (limitOrdinal(one) → unionOfLevels(h, one, b))
            · pcases hseq with ⟨_, hlevels⟩
              papply hlevels[one, b]
              · papply hnext[one]
                pright
                prefl
              · pexact hvalue
            · pcases hrules with ⟨_, hstep, _⟩
              phave hDefA : definablePowerset(a, b)
              · papply hstep[e, a]
                · pexact hsucc
                · pexact ha
              · psubst heEq
                pexact hDefA
          · pexact hdef

/-! ## Sequences witnessing the first two levels -/

fol_theorem levelSequence_at_empty : ZF ⊢ ∀ h e, isEmpty(e) →
    (((∀ i, i ∉ e) → ∀ x, x ∉ e) ∧
     (∀ i a, successor(i, e) → valueAt(h, i, a) → definablePowerset(a, e)) ∧
     (limitOrdinal(e) → unionOfLevels(h, e, e))) := by
  pintro h e he
  pconstructor
  · pintro hnone
    pexact he
  · pconstructor
    · pintro i a hs ha
      pexfalso
      papply empty_not_successor[e, i]
      · pexact he
      · pexact hs
    · pintro hl
      pexfalso
      papply empty_not_limitOrdinal[e]
      · pexact he
      · pexact hl

fol_theorem levelSequence_at_empty_successor : ZF ⊢
    ∀ h e one two, isEmpty(e) → successor(e, one) → successor(one, two) →
      definablePowerset(e, one) → functionOn(h, two) → valueAt(h, e, e) →
      (((∀ i, i ∉ one) → ∀ x, x ∉ one) ∧
       (∀ i a, successor(i, one) → valueAt(h, i, a) → definablePowerset(a, one)) ∧
       (limitOrdinal(one) → unionOfLevels(h, one, one))) := by
  pintro h e one two he hone htwo hdef hfun hzero
  pconstructor
  · pintro hnone
    pexact hnone
  · pconstructor
    · pintro i a hs ha
      phave hi : i = e
      · papply empty_successor_mem[e, one, i]
        · pexact he
        · pexact hone
        · papply successor_mem_self[i, one]
          pexact hs
      · phave hval : a = e
        · papply valueAt_unique[h, two, e, a, e]
          · pexact hfun
          · papply empty_successor_successor_mem[e, one, two, e]
            · pexact he
            · pexact hone
            · pexact htwo
            · pleft
              prefl
          · phave eq : e = i
            · psymm
              pexact hi
            · psubst eq
              pexact ha
          · pexact hzero
        · psubst hval
          pexact hdef
    · pintro hl
      pexfalso
      papply successor_not_limitOrdinal[e, one]
      · pexact hone
      · pexact hl

fol_theorem constructibleLevel_empty : ZF ⊢ ∀ e, isEmpty(e) → constructibleLevel(e, e) := by
  pintro e he
  prw [constructibleLevel]
  pconstructor
  · papply ordinal_empty[e]
    pexact he
  · pcases successor_exists[e] with ⟨one, hone⟩
    phave graph : ∃ h, functionOn(h, one) ∧ valueAt(h, e, e)
    · papply functionOn_successor_empty[e, one, e]
      · pexact he
      · pexact hone
    · pcases graph with ⟨h, hfun, hzero⟩
      pexists one
      pexists h
      pconstructor
      · pexact hone
      · pconstructor
        · prw [levelSequence]
          pconstructor
          · pexact hfun
          · pintro beta b hbeta hb
            phave hindex : beta = e
            · papply empty_successor_mem[e, one, beta]
              · pexact he
              · pexact hone
              · pexact hbeta
            · phave hval : b = e
              · papply valueAt_unique[h, one, beta, b, e]
                · pexact hfun
                · pexact hbeta
                · pexact hb
                · psubst hindex
                  pexact hzero
              · psubst hindex
                psubst hval
                papply levelSequence_at_empty[h, e]
                pexact he
        · pexact hzero

fol_theorem constructibleLevel_empty_successor : ZF ⊢ ∀ e one, isEmpty(e) →
    successor(e, one) → definablePowerset(e, one) → constructibleLevel(one, one) := by
  pintro e one he hone hdef
  prw [constructibleLevel]
  pconstructor
  · papply ordinal_successor[e, one]
    · papply ordinal_empty[e]
      pexact he
    · pexact hone
  · pcases successor_exists[one] with ⟨two, htwo⟩
    phave graph : ∃ h, functionOn(h, two) ∧ valueAt(h, e, e) ∧ valueAt(h, one, one)
    · papply functionOn_successor_successor_empty[e, one, two, e, one]
      · pexact he
      · pexact hone
      · pexact htwo
    · pcases graph with ⟨h, hfun, hzero, hfirst⟩
      pexists two
      pexists h
      pconstructor
      · pexact htwo
      · pconstructor
        · prw [levelSequence]
          pconstructor
          · pexact hfun
          · pintro beta b hbeta hb
            phave cases : beta = e ∨ beta = one
            · papply empty_successor_successor_mem[e, one, two, beta]
              · pexact he
              · pexact hone
              · pexact htwo
              · pexact hbeta
            · pcases cases with hindex | hindex
              · phave hval : b = e
                · papply valueAt_unique[h, two, beta, b, e]
                  · pexact hfun
                  · pexact hbeta
                  · pexact hb
                  · psubst hindex
                    pexact hzero
                · psubst hindex
                  psubst hval
                  papply levelSequence_at_empty[h, e]
                  pexact he
              · phave hval : b = one
                · papply valueAt_unique[h, two, beta, b, one]
                  · pexact hfun
                  · pexact hbeta
                  · pexact hb
                  · psubst hindex
                    pexact hfirst
                · psubst hindex
                  psubst hval
                  papply levelSequence_at_empty_successor[h, e, one, two]
                  · pexact he
                  · pexact hone
                  · pexact htwo
                  · pexact hdef
                  · pexact hfun
                  · pexact hzero
        · pexact hfirst

/-! ## The empty set in L -/

fol_theorem definablePowerset_empty : ZF ⊢ ∀ e one,
    isEmpty(e) → successor(e, one) → definablePowerset(e, one) := by
  pintro e one empty succ
  papply definablePowerset_empty_of_definable[e, one]
  · pexact empty
  · pexact succ
  · papply definableSubset_empty[e]
    pexact empty

/-- With e = ∅ and one = {∅}, a is L₀ exactly when a = e,
and a is L₁ exactly when a = one. -/
fol_theorem initial_constructible_levels : ZF ⊢ ∀ e one, isEmpty(e) → successor(e, one) →
    (∀ a, constructibleLevel(e, a) ↔ a = e) ∧
    (∀ a, constructibleLevel(one, a) ↔ a = one) := by
  pintro e one empty succ
  phave defEmpty : definablePowerset(e, one)
  · papply definablePowerset_empty[e, one]
    · pexact empty
    · pexact succ
  · pconstructor
    · pintro a
      pconstructor
      · pintro level
        papply constructibleLevel_zero_value[e, a]
        · pexact empty
        · pexact level
      · pintro eq
        psubst eq
        papply constructibleLevel_empty[e]
        pexact empty
    · pintro a
      pconstructor
      · pintro level
        papply constructibleLevel_one_value[e, one, a]
        · pexact empty
        · pexact succ
        · pexact defEmpty
        · pexact level
      · pintro eq
        psubst eq
        papply constructibleLevel_empty_successor[e, one]
        · pexact empty
        · pexact succ
        · pexact defEmpty

fol_theorem empty_constructible : ZF ⊢ ∀ e, isEmpty(e) → L(e) := by
  pintro e empty
  pcases successor_exists[e] with ⟨one, succ⟩
  pexists one
  pexists one
  pconstructor
  · papply constructibleLevel_empty_successor[e, one]
    · pexact empty
    · pexact succ
    · papply definablePowerset_empty[e, one]
      · pexact empty
      · pexact succ
  · papply successor_mem_self[e, one]
    pexact succ

fol_theorem exists_constructible_empty : ZF ⊢ ∃ e, isEmpty(e) ∧ L(e) := by
  pcases ZF.emptySet with ⟨e, empty⟩
  pexists e
  pconstructor
  · pexact empty
  · papply empty_constructible[e]
    pexact empty

fol_theorem constructible_inhabited : ZF ⊢ ∃ x, L(x) := by
  pcases exists_constructible_empty with ⟨e, empty, he⟩
  pexists e
  pexact he

end ZF

end FOL

/-!
## Agreement at limit stages
`ZF.unionOfLevels_subset_of_agree_below` transfers a member of one union to the other
using the second graph's value at its witnessing index.
`ZF.unionOfLevels_eq_of_agree_below` applies this in both directions.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem unionOfLevels_subset_of_agree_below : ZF ⊢ ∀ h k f i a b x,
    functionOn(k, f) → (∀ j, j ∈ i → j ∈ f) →
    (∀ j u v, j ∈ i → valueAt(h, j, u) → valueAt(k, j, v) → u = v) →
    unionOfLevels(h, i, a) → unionOfLevels(k, i, b) → x ∈ a → x ∈ b := by
  pintro h k f i a b x hfun indices agree ha hb hx
  pcases ha[x] with ⟨read, _⟩
  pcases hb[x] with ⟨_, insert⟩
  phave witness : ∃ j u, j ∈ i ∧ valueAt(h, j, u) ∧ x ∈ u
  · papply read
    pexact hx
  · pcases witness with ⟨j, u, hj, valueH, hxu⟩
    pcases hfun with ⟨_, total⟩
    phave entry : ∃ v, valueAt(k, j, v) ∧ ∀ z, valueAt(k, j, z) → z = v
    · papply total[j]
      papply indices[j]
      pexact hj
    · pcases entry with ⟨v, valueK, _⟩
      phave eq : v = u
      · psymm
        papply agree[j, u, v]
        · pexact hj
        · pexact valueH
        · pexact valueK
      · papply insert
        pexists j
        pexists v
        pconstructor
        · pexact hj
        · pconstructor
          · pexact valueK
          · psubst eq
            pexact hxu

/-- Two unions of levels are equal if their graphs give the same value at every earlier index. -/
fol_theorem unionOfLevels_eq_of_agree_below : ZF ⊢ ∀ h k d f i a b,
    functionOn(h, d) → functionOn(k, f) → (∀ j, j ∈ i → j ∈ d ∧ j ∈ f) →
    (∀ j u v, j ∈ i → valueAt(h, j, u) → valueAt(k, j, v) → u = v) →
    unionOfLevels(h, i, a) → unionOfLevels(k, i, b) → a = b := by
  pintro h k d f i a b hfun kfun indices agree ha hb
  papply ZF.extensionality[a, b]
  pintro x
  pconstructor
  · pintro hx
    papply unionOfLevels_subset_of_agree_below[h, k, f, i, a, b, x]
    · pexact kfun
    · pintro j hj
      phave domains : j ∈ d ∧ j ∈ f
      · papply indices[j]
        pexact hj
      · pcases domains with ⟨_, hf⟩
        pexact hf
    · pexact agree
    · pexact ha
    · pexact hb
    · pexact hx
  · pintro hx
    papply unionOfLevels_subset_of_agree_below[k, h, d, i, b, a, x]
    · pexact hfun
    · pintro j hj
      phave domains : j ∈ d ∧ j ∈ f
      · papply indices[j]
        pexact hj
      · pcases domains with ⟨hd, _⟩
        pexact hd
    · pintro j v u hj valueK valueH
      psymm
      papply agree[j, u, v]
      · pexact hj
      · pexact valueH
      · pexact valueK
    · pexact hb
    · pexact ha
    · pexact hx

end ZF

end FOL

/-!
## Agreement of constructible level sequences
`ZF.levelSequence_value_eq_of_agree_below` compares two values at a common stage using
the empty, successor, and limit rules for the constructible hierarchy.
- `ZF.levelSequence_agree` identifies the values of two sequences at any index in both domains.
- `ZF.levelSequence_subset` shows that the graph on a smaller ordinal is part of the larger graph.
- `ZF.levelSequence_unique` identifies the whole graphs when the domains are equal.
- `ZF.constructibleLevel_unique` identifies any two sets witnessing the level at a given ordinal.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Agreement at one constructible stage -/

/-- Two level sequences with equal values at every earlier stage have equal values at this stage
if both domains contain it and all its predecessors. -/
fol_theorem levelSequence_value_eq_of_agree_below : ZF ⊢ ∀ h k d f i a b,
    levelSequence(h, d) → levelSequence(k, f) → i ∈ d → i ∈ f → ordinal(i) →
    (∀ j, j ∈ i → j ∈ d ∧ j ∈ f) →
    (∀ j u v, j ∈ i → valueAt(h, j, u) → valueAt(k, j, v) → u = v) →
    valueAt(h, i, a) → valueAt(k, i, b) → a = b := by
  pintro h k d f i a b hseq kseq hid hif hi hbelow hagree ha hb
  pcases hseq with ⟨hfun, hlevels⟩
  pcases kseq with ⟨kfun, klevels⟩
  phave hrules : (isEmpty(i) → isEmpty(a)) ∧
      (∀ j u, successor(j, i) → valueAt(h, j, u) → definablePowerset(u, a)) ∧
      (limitOrdinal(i) → unionOfLevels(h, i, a))
  · papply hlevels[i, a]
    · pexact hid
    · pexact ha
  pcases hrules with ⟨hzero, hstep, hlimit⟩
  phave krules : (isEmpty(i) → isEmpty(b)) ∧
      (∀ j v, successor(j, i) → valueAt(k, j, v) → definablePowerset(v, b)) ∧
      (limitOrdinal(i) → unionOfLevels(k, i, b))
  · papply klevels[i, b]
    · pexact hif
    · pexact hb
  pcases krules with ⟨kzero, kstep, klimit⟩
  pcontradiction
  pintro hne
  phave hinhabited : ∃ x, x ∈ i
  · pcontradiction
    pintro hnotInhabited
    phave hempty : isEmpty(i)
    · pintro x hx
      papply hnotInhabited
      pexists x
      pexact hx
    papply hne
    papply eq_of_isEmpty[a, b]
    · papply hzero
      pexact hempty
    · papply kzero
      pexact hempty
  phave hnotSucc : ¬ (∃ j, successor(j, i))
  · pintro hsucc
    pcases hsucc with ⟨j, hji⟩
    phave hj : j ∈ i
    · papply successor_mem_self[j, i]
      pexact hji
    phave hjDomains : j ∈ d ∧ j ∈ f
    · papply hbelow[j]
      pexact hj
    pcases hjDomains with ⟨hjd, hjf⟩
    pcases hfun with ⟨_, htotal⟩
    pcases kfun with ⟨_, ktotal⟩
    phave hread : ∃ u, valueAt(h, j, u) ∧ ∀ z, valueAt(h, j, z) → z = u
    · papply htotal[j]
      pexact hjd
    pcases hread with ⟨u, hu, _⟩
    phave kread : ∃ v, valueAt(k, j, v) ∧ ∀ z, valueAt(k, j, z) → z = v
    · papply ktotal[j]
      pexact hjf
    pcases kread with ⟨v, hv, _⟩
    phave huv : u = v
    · papply hagree[j, u, v]
      · pexact hj
      · pexact hu
      · pexact hv
    phave hdef : definablePowerset(u, a)
    · papply hstep[j, u]
      · pexact hji
      · pexact hu
    phave kdef : definablePowerset(v, b)
    · papply kstep[j, v]
      · pexact hji
      · pexact hv
    papply hne
    papply definablePowerset_unique[u, a, b]
    · pexact hdef
    · psubst huv
      pexact kdef
  phave hiLimit : limitOrdinal(i)
  · pconstructor
    · pexact hi
    · pconstructor
      · pexact hinhabited
      · pexact hnotSucc
  papply hne
  papply unionOfLevels_eq_of_agree_below[h, k, d, f, i, a, b]
  · pexact hfun
  · pexact kfun
  · pexact hbelow
  · pexact hagree
  · papply hlimit
    pexact hiLimit
  · papply klimit
    pexact hiLimit

/-! ## Agreement of constructible level sequences -/

/-- Two level sequences give equal values throughout the intersection of their ordinal domains. -/
fol_theorem levelSequence_agree : ZF ⊢ ∀ h k d f, ordinal(d) → ordinal(f) →
    levelSequence(h, d) → levelSequence(k, f) →
    ∀ i, i ∈ d → i ∈ f → ∀ a b, valueAt(h, i, a) → valueAt(k, i, b) → a = b := by
  pintro h k d f hd hf seqH seqK
  papply (ordinal_induction (fun i =>
    i ∈ f → ∀ a b, valueAt(h, i, a) → valueAt(k, i, b) → a = b))[d]
  · pexact hd
  · pintro i idom previous ifdom a b ha hb
    phave below : ∀ j, j ∈ i → j ∈ d ∧ j ∈ f
    · pintro j hj
      pconstructor
      · papply mem_of_mem_of_ordinal[d, i, j]
        · pexact hd
        · pexact idom
        · pexact hj
      · papply mem_of_mem_of_ordinal[f, i, j]
        · pexact hf
        · pexact ifdom
        · pexact hj
    papply levelSequence_value_eq_of_agree_below[h, k, d, f, i, a, b]
    · pexact seqH
    · pexact seqK
    · pexact idom
    · pexact ifdom
    · papply ordinal_of_mem[d, i]
      · pexact hd
      · pexact idom
    · pexact below
    · pintro j u v hj hu hv
      phave earlier : j ∈ d ∧ j ∈ f
      · papply below[j]
        pexact hj
      pcases earlier with ⟨_, hjf⟩
      phave same : ∀ a b, valueAt(h, j, a) → valueAt(k, j, b) → a = b
      · papply previous[j]
        · pexact hj
        · pexact hjf
      papply same[u, v]
      · pexact hu
      · pexact hv
    · pexact ha
    · pexact hb

fol_theorem levelSequence_subset : ZF ⊢ ∀ h k d f, ordinal(d) → ordinal(f) →
    levelSequence(h, d) → levelSequence(k, f) → (∀ i, i ∈ d → i ∈ f) →
    ∀ p, p ∈ h → p ∈ k := by
  pintro h k d f hd hf seqH seqK incl
  papply graph_subset_of_values[h, k, d]
  · pcases seqH with ⟨graph, _⟩
    pexact graph
  · pintro i a hi ha
    phave hj : i ∈ f
    · papply incl[i]
      pexact hi
    phave existsValue : ∃ b, valueAt(k, i, b) ∧ ∀ c, valueAt(k, i, c) → c = b
    · pcases seqK with ⟨⟨_, total⟩, _⟩
      papply total[i]
      pexact hj
    pcases existsValue with ⟨b, hb, _⟩
    phave atIndex : ∀ j, j ∈ d → j ∈ f → ∀ u v, valueAt(h, j, u) → valueAt(k, j, v) → u = v
    · papply levelSequence_agree[h, k, d, f]
      · pexact hd
      · pexact hf
      · pexact seqH
      · pexact seqK
    phave both : ∀ u v, valueAt(h, i, u) → valueAt(k, i, v) → u = v
    · papply atIndex[i]
      · pexact hi
      · pexact hj
    phave eq : a = b
    · papply both[a, b]
      · pexact ha
      · pexact hb
    psubst eq
    pexact hb

fol_theorem levelSequence_unique : ZF ⊢ ∀ h k d, ordinal(d) →
    levelSequence(h, d) → levelSequence(k, d) → h = k := by
  pintro h k d hd seqH seqK
  papply ZF.extensionality[h, k]
  pintro p
  pconstructor
  · phave sub : ∀ q, q ∈ h → q ∈ k
    · papply levelSequence_subset[h, k, d, d]
      · pexact hd
      · pexact hd
      · pexact seqH
      · pexact seqK
      · pintro i hi
        pexact hi
    · pexact sub[p]
  · phave sub : ∀ q, q ∈ k → q ∈ h
    · papply levelSequence_subset[k, h, d, d]
      · pexact hd
      · pexact hd
      · pexact seqK
      · pexact seqH
      · pintro i hi
        pexact hi
    · pexact sub[p]

/-- At every ordinal there is at most one set satisfying the definition of its level. -/
fol_theorem constructibleLevel_unique : ZF ⊢ ∀ i a b, constructibleLevel(i, a) →
    constructibleLevel(i, b) → a = b := by
  pintro i a b levelA levelB
  pcases levelA with ⟨oi, d, h, sd, seqH, ha⟩
  pcases levelB with ⟨_, f, k, sf, seqK, hb⟩
  phave agree : ∀ j, j ∈ d → j ∈ f → ∀ u v, valueAt(h, j, u) → valueAt(k, j, v) → u = v
  · papply levelSequence_agree[h, k, d, f]
    · papply ordinal_successor[i, d]
      · pexact oi
      · pexact sd
    · papply ordinal_successor[i, f]
      · pexact oi
      · pexact sf
    · pexact seqH
    · pexact seqK
  · phave atIndex : ∀ u v, valueAt(h, i, u) → valueAt(k, i, v) → u = v
    · papply agree[i]
      · papply successor_mem_self[i, d]
        pexact sd
      · papply successor_mem_self[i, f]
        pexact sf
    · papply atIndex[a, b]
      · pexact ha
      · pexact hb

end ZF

end FOL

/-!
## Restricting constructible level sequences
`ZF.levelSequence_restrict` cuts a level sequence down to a transitive subset of its
domain. Transitivity keeps the earlier indices needed by each successor and limit rule.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem unionOfLevels_of_valueAt_iff_below : ZF ⊢ ∀ h k i b,
    (∀ j a, j ∈ i → (valueAt(h, j, a) ↔ valueAt(k, j, a))) →
    unionOfLevels(h, i, b) → unionOfLevels(k, i, b) := by
  pintro h k i b values hu x
  pconstructor
  · pintro hx
    phave witness : ∃ j a, j ∈ i ∧ valueAt(h, j, a) ∧ x ∈ a
    · papply hu[x]
      pexact hx
    · pcases witness with ⟨j, a, hj, ha, hxa⟩
      pexists j
      pexists a
      pconstructor
      · pexact hj
      · pconstructor
        · papply values[j, a]
          · pexact hj
          · pexact ha
        · pexact hxa
  · pintro witness
    pcases witness with ⟨j, a, hj, ha, hxa⟩
    papply hu[x]
    pexists j
    pexists a
    pconstructor
    · pexact hj
    · pconstructor
      · papply values[j, a]
        · pexact hj
        · pexact ha
      · pexact hxa

/-- Restrict a level sequence to a transitive subdomain, preserving its values there. -/
fol_theorem levelSequence_restrict : ZF ⊢ ∀ h d f,
    levelSequence(h, d) → transitive(f) → (∀ x, x ∈ f → x ∈ d) →
    ∃ k, levelSequence(k, f) ∧ ∀ x a, valueAt(k, x, a) ↔ (x ∈ f ∧ valueAt(h, x, a)) := by
  pintro h d f hseq trans subset
  pcases hseq with ⟨hfun, stages⟩
  phave restriction : ∃ k,
      functionOn(k, f) ∧ ∀ x a, valueAt(k, x, a) ↔ (x ∈ f ∧ valueAt(h, x, a))
  · papply functionOn_restrict[h, d, f]
    · pexact hfun
    · pexact subset
  · pcases restriction with ⟨k, kfun, values⟩
    pexists k
    pconstructor
    · pconstructor
      · pexact kfun
      · pintro i b hi hkb
        phave original : i ∈ f ∧ valueAt(h, i, b)
        · papply values[i, b]
          pexact hkb
        · pcases original with ⟨_, hhb⟩
          phave rules : (isEmpty(i) → isEmpty(b)) ∧
              (∀ j a, successor(j, i) → valueAt(h, j, a) → definablePowerset(a, b)) ∧
              (limitOrdinal(i) → unionOfLevels(h, i, b))
          · papply stages[i, b]
            · papply subset[i]
              pexact hi
            · pexact hhb
          · pcases rules with ⟨zero, next, limit⟩
            pconstructor
            · pexact zero
            · pconstructor
              · pintro j a succ hka
                papply next[j, a]
                · pexact succ
                · phave original : j ∈ f ∧ valueAt(h, j, a)
                  · papply values[j, a]
                    pexact hka
                  · pcases original with ⟨_, hha⟩
                    pexact hha
              · pintro hlimit
                papply unionOfLevels_of_valueAt_iff_below[h, k, i, b]
                · pintro j a hj
                  pcases values[j, a] with ⟨read, write⟩
                  pconstructor
                  · pintro hha
                    papply write
                    pconstructor
                    · papply trans[i, j]
                      · pexact hi
                      · pexact hj
                    · pexact hha
                  · pintro hka
                    phave original : j ∈ f ∧ valueAt(h, j, a)
                    · papply read
                      pexact hka
                    · pcases original with ⟨_, hha⟩
                      pexact hha
                · papply limit
                  pexact hlimit
    · pexact values

end ZF

end FOL

/-!
## Extending constructible level sequences
- `ZF.levelSequence_append` extends a sequence on an ordinal to its successor when
  the new value satisfies the recursion clauses.
- `ZF.unionOfLevels_exists` uses replacement and union to collect the elements of all
  values of a graph into a set.
- `ZF.constructibleLevel_limit_of_sequence` appends that union at a limit ordinal.
- `ZF.constructibleLevel_successor` appends the definable powerset at a successor ordinal.
- `ZF.exists_level_successor` combines the existence of the definable powerset with the
  successor construction.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Extending a level sequence by one value -/

fol_theorem level_rules_of_agree_below : ZF ⊢ ∀ h k i b,
    (∀ j a, j ∈ i → (valueAt(h, j, a) ↔ valueAt(k, j, a))) →
    ((isEmpty(i) → isEmpty(b)) ∧
      (∀ j a, successor(j, i) → valueAt(h, j, a) → definablePowerset(a, b)) ∧
      (limitOrdinal(i) → unionOfLevels(h, i, b))) →
    ((isEmpty(i) → isEmpty(b)) ∧
      (∀ j a, successor(j, i) → valueAt(k, j, a) → definablePowerset(a, b)) ∧
      (limitOrdinal(i) → unionOfLevels(k, i, b))) := by
  pintro h k i b agree rules
  pcases rules with ⟨zero, next, limit⟩
  pconstructor
  · pexact zero
  · pconstructor
    · pintro j a succ ha
      papply next[j, a]
      · pexact succ
      · papply agree[j, a]
        · papply successor_mem_self[j, i]
          pexact succ
        · pexact ha
    · pintro hl
      papply unionOfLevels_of_valueAt_iff_below[h, k, i, b]
      · pexact agree
      · papply limit
        pexact hl

fol_theorem levelSequence_append : ZF ⊢ ∀ h d f b, ordinal(d) → levelSequence(h, d) →
    successor(d, f) →
    ((isEmpty(d) → isEmpty(b)) ∧
      (∀ j a, successor(j, d) → valueAt(h, j, a) → definablePowerset(a, b)) ∧
      (limitOrdinal(d) → unionOfLevels(h, d, b))) →
    ∃ k, levelSequence(k, f) ∧ valueAt(k, d, b) := by
  pintro h d f b hd seq succ newRules
  pcases seq with ⟨graph, stages⟩
  phave extended : ∃ k, functionOn(k, f) ∧
      (∀ i a, i ∈ d → (valueAt(k, i, a) ↔ valueAt(h, i, a))) ∧ valueAt(k, d, b)
  · papply functionOn_append[h, d, f, b]
    · pexact graph
    · pexact not_mem_self[d]
    · pexact succ
  pcases extended with ⟨k, kgraph, values, last⟩
  phave agrees : ∀ j a, j ∈ d → (valueAt(h, j, a) ↔ valueAt(k, j, a))
  · pintro j a hj
    phave vals : valueAt(k, j, a) ↔ valueAt(h, j, a)
    · papply values[j, a]
      pexact hj
    pcases vals with ⟨read, write⟩
    pconstructor
    · pexact write
    · pexact read
  pexists k
  pconstructor
  · pconstructor
    · pexact kgraph
    · pintro i a hi ha
      phave cases : i ∈ d ∨ i = d
      · papply succ[i]
        pexact hi
      pcases cases with hid | eq
      · papply level_rules_of_agree_below[h, k, i, a]
        · pintro j v hj
          papply agrees[j, v]
          pcases hd with ⟨trans, _⟩
          papply trans[i, j]
          · pexact hid
          · pexact hj
        · papply stages[i, a]
          · pexact hid
          · papply values[i, a]
            · pexact hid
            · pexact ha
      · phave eqval : a = b
        · papply valueAt_unique[k, f, i, a, b]
          · pexact kgraph
          · pexact hi
          · pexact ha
          · psubst eq
            pexact last
        psubst eq
        psubst eqval
        papply level_rules_of_agree_below[h, k, d, b]
        · pexact agrees
        · pexact newRules
  · pexact last

/-! ## Constructible levels at limit ordinals -/

/-- The union of the values of a graph on a set exists. -/
fol_theorem unionOfLevels_exists : ZF ⊢ ∀ h d, functionOn(h, d) →
    ∃ b, unionOfLevels(h, d, b) := by
  pintro h d graph
  pcases graph with ⟨_, total⟩
  phave range : ∃ r, ∀ a, a ∈ r ↔ ∃ i, i ∈ d ∧ valueAt(h, i, a)
  · phave collect : (∀ i, i ∈ d →
          ∃ a, valueAt(h, i, a) ∧ ∀ z, valueAt(h, i, z) → z = a) →
        ∃ r, ∀ a, a ∈ r ↔ ∃ i, i ∈ d ∧ valueAt(h, i, a)
    · pexact (ZF.replacement (fun domain input output => valueAt(h, input, output)))[d]
    · papply collect
      pexact total
  pcases range with ⟨r, hr⟩
  pcases ZF.unionSet[r] with ⟨b, hb⟩
  pexists b
  pintro x
  pconstructor
  · pintro hx
    phave containing : ∃ a, a ∈ r ∧ x ∈ a
    · papply hb[x]
      pexact hx
    pcases containing with ⟨a, ha, hxa⟩
    phave index : ∃ i, i ∈ d ∧ valueAt(h, i, a)
    · papply hr[a]
      pexact ha
    pcases index with ⟨i, hi, value⟩
    pexists i
    pexists a
    pconstructor
    · pexact hi
    · pconstructor
      · pexact value
      · pexact hxa
  · pintro containing
    pcases containing with ⟨i, a, hi, value, hxa⟩
    papply hb[x]
    pexists a
    pconstructor
    · papply hr[a]
      pexists i
      pconstructor
      · pexact hi
      · pexact value
    · pexact hxa

/-- A sequence of levels indexed below a limit ordinal supplies a level at that ordinal. -/
fol_theorem constructibleLevel_limit_of_sequence : ZF ⊢ ∀ d h,
    limitOrdinal(d) → levelSequence(h, d) → ∃ b, constructibleLevel(d, b) := by
  pintro d h limit seq
  pcases limit with ⟨ord, inhabited, noPredecessor⟩
  phave existsUnion : ∃ b, unionOfLevels(h, d, b)
  · papply unionOfLevels_exists[h, d]
    pcases seq with ⟨graph, _⟩
    pexact graph
  pcases existsUnion with ⟨b, union⟩
  pcases successor_exists[d] with ⟨f, succ⟩
  phave extended : ∃ k, levelSequence(k, f) ∧ valueAt(k, d, b)
  · papply levelSequence_append[h, d, f, b]
    · pexact ord
    · pexact seq
    · pexact succ
    · pconstructor
      · pintro empty
        pexfalso
        papply inhabited
        pexact empty
      · pconstructor
        · pintro j a predecessor val
          pexfalso
          papply noPredecessor
          pexists j
          pexact predecessor
        · pintro hl
          pexact union
  pcases extended with ⟨k, kseq, value⟩
  pexists b
  pconstructor
  · pexact ord
  · pexists f
    pexists k
    pconstructor
    · pexact succ
    · pconstructor
      · pexact kseq
      · pexact value

/-! ## Successor levels of the constructible hierarchy -/

fol_theorem constructibleLevel_successor : ZF ⊢ ∀ alpha d a b, successor(alpha, d) →
    constructibleLevel(alpha, a) → definablePowerset(a, b) → constructibleLevel(d, b) := by
  pintro alpha d a b succ level defAB
  pcases level with ⟨ord, t, h, st, seq, ha⟩
  phave eqdom : d = t
  · papply successor_unique[alpha, d, t]
    · pexact succ
    · pexact st
  phave od : ordinal(d)
  · papply ordinal_successor[alpha, d]
    · pexact ord
    · pexact succ
  pconstructor
  · pexact od
  · pcases successor_exists[d] with ⟨f, sf⟩
    pexists f
    phave extended : ∃ k, levelSequence(k, f) ∧ valueAt(k, d, b)
    · papply levelSequence_append[h, d, f, b]
      · pexact od
      · psubst eqdom
        pexact seq
      · pexact sf
      · pconstructor
        · pintro empty
          pexfalso
          papply empty[alpha]
          papply successor_mem_self[alpha, d]
          pexact succ
        · pconstructor
          · pintro j v sj hv
            phave eqIndex : alpha = j
            · papply successor_inj[alpha, j, d]
              · pexact succ
              · pexact sj
            phave eqValue : v = a
            · papply valueAt_unique[h, t, alpha, v, a]
              · pcases seq with ⟨graph, _⟩
                pexact graph
              · papply successor_mem_self[alpha, t]
                pexact st
              · psubst eqIndex
                pexact hv
              · pexact ha
            psubst eqValue
            pexact defAB
          · pintro hl
            pexfalso
            papply successor_not_limitOrdinal[alpha, d]
            · pexact succ
            · pexact hl
    pcases extended with ⟨k, seqK, hb⟩
    pexists k
    pconstructor
    · pexact sf
    · pconstructor
      · pexact seqK
      · pexact hb

fol_theorem exists_level_successor : ZF ⊢ ∀ alpha d a, successor(alpha, d) →
    constructibleLevel(alpha, a) → ∃ b, constructibleLevel(d, b) ∧ definablePowerset(a, b) := by
  pintro alpha d a succ level
  pcases exists_definablePowerset[a] with ⟨b, defAB⟩
  pexists b
  pconstructor
  · papply constructibleLevel_successor[alpha, d, a, b]
    · pexact succ
    · pexact level
    · pexact defAB
  · pexact defAB

end ZF

end FOL

/-!
## Restriction and collection of constructible levels
- `ZF.constructibleLevel_of_valueAt` reads the level at an index from a sequence that
  contains that index.
- `ZF.exists_unique_level_below` gives a unique constructible level at every ordinal below
  a given level.
- `ZF.collect_constructible_levels` uses replacement to collect the levels on a set of
  indices into a function graph.
- `ZF.levelSequence_of_constructible_values` shows that a graph of constructible levels
  satisfies the recursion clauses.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Witnesses for earlier constructible levels -/

fol_theorem constructibleLevel_of_valueAt : ZF ⊢ ∀ h d i a, ordinal(d) →
    levelSequence(h, d) → i ∈ d → valueAt(h, i, a) → constructibleLevel(i, a) := by
  pintro h d i a hd seq hi ha
  phave oi : ordinal(i)
  · papply ordinal_of_mem[d, i]
    · pexact hd
    · pexact hi
  pconstructor
  · pexact oi
  · pcases successor_exists[i] with ⟨f, succ⟩
    pexists f
    phave restricted : ∃ k, levelSequence(k, f) ∧
        ∀ x v, valueAt(k, x, v) ↔ (x ∈ f ∧ valueAt(h, x, v))
    · papply levelSequence_restrict[h, d, f]
      · pexact seq
      · phave ofdom : ordinal(f)
        · papply ordinal_successor[i, f]
          · pexact oi
          · pexact succ
        pcases ofdom with ⟨trans, _⟩
        pexact trans
      · pintro x hx
        phave cases : x ∈ i ∨ x = i
        · papply succ[x]
          pexact hx
        pcases cases with hxi | eq
        · papply mem_of_mem_of_ordinal[d, i, x]
          · pexact hd
          · pexact hi
          · pexact hxi
        · psubst eq
          pexact hi
    pcases restricted with ⟨k, seqK, values⟩
    pexists k
    pconstructor
    · pexact succ
    · pconstructor
      · pexact seqK
      · papply values[i, a]
        pconstructor
        · papply successor_mem_self[i, f]
          pexact succ
        · pexact ha

/-- If a level at alpha has a witness, every smaller ordinal has a unique level. -/
fol_theorem exists_unique_level_below : ZF ⊢ ∀ alpha a i, constructibleLevel(alpha, a) →
    i ∈ alpha → ∃ b, constructibleLevel(i, b) ∧ ∀ c, constructibleLevel(i, c) → c = b := by
  pintro alpha a i level hi
  pcases level with ⟨oa, d, h, sd, seq, _⟩
  phave idom : i ∈ d
  · papply sd[i]
    pleft
    pexact hi
  phave entry : ∃ b, valueAt(h, i, b) ∧ ∀ c, valueAt(h, i, c) → c = b
  · pcases seq with ⟨⟨_, total⟩, _⟩
    papply total[i]
    pexact idom
  pcases entry with ⟨b, hb, _⟩
  phave earlier : constructibleLevel(i, b)
  · papply constructibleLevel_of_valueAt[h, d, i, b]
    · papply ordinal_successor[alpha, d]
      · pexact oa
      · pexact sd
    · pexact seq
    · pexact idom
    · pexact hb
  pexists b
  pconstructor
  · pexact earlier
  · pintro c hc
    papply constructibleLevel_unique[i, c, b]
    · pexact hc
    · pexact earlier

/-! ## Collecting constructible levels -/

/-- If each index in d has a constructible level, replacement collects their ordered pairs. -/
fol_theorem collect_constructible_levels : ZF ⊢ ∀ d,
    (∀ i, i ∈ d → ∃ a, constructibleLevel(i, a)) →
    ∃ h, functionOn(h, d) ∧
      ∀ i a, i ∈ d → (valueAt(h, i, a) ↔ constructibleLevel(i, a)) := by
  pintro d levels
  phave collection : ∃ h, functionOn(h, d) ∧
      ∀ i a, valueAt(h, i, a) ↔ (constructibleLevel(i, a) ∧ i ∈ d)
  · papply (functionGraph_exists (fun i a => constructibleLevel(i, a)))[d]
    pintro i hi
    phave witness : ∃ a, constructibleLevel(i, a)
    · papply levels[i]
      pexact hi
    pcases witness with ⟨a, ha⟩
    pexists a
    pconstructor
    · pexact ha
    · pintro b hb
      papply constructibleLevel_unique[i, b, a]
      · pexact hb
      · pexact ha
  pcases collection with ⟨h, graph, values⟩
  pexists h
  pconstructor
  · pexact graph
  · pintro i a hi
    pcases values[i, a] with ⟨read, write⟩
    pconstructor
    · pintro value
      phave level : constructibleLevel(i, a) ∧ i ∈ d
      · papply read
        pexact value
      pcases level with ⟨ha, _⟩
      pexact ha
    · pintro ha
      papply write
      pconstructor
      · pexact ha
      · pexact hi

/-! ## Recognizing a constructible level sequence -/

/-- A graph giving exactly the constructible levels on an ordinal satisfies the level recursion. -/
fol_theorem levelSequence_of_constructible_values : ZF ⊢ ∀ h d, ordinal(d) →
    functionOn(h, d) →
    (∀ i a, i ∈ d → (valueAt(h, i, a) ↔ constructibleLevel(i, a))) →
    levelSequence(h, d) := by
  pintro h d hd graph levels
  pconstructor
  · pexact graph
  · pintro i b hi hb
    phave level : constructibleLevel(i, b)
    · papply levels[i, b]
      · pexact hi
      · pexact hb
    pcases level with ⟨oi, f, g, succ, seq, entry⟩
    phave ofdom : ordinal(f)
    · papply ordinal_successor[i, f]
      · pexact oi
      · pexact succ
    phave agrees : ∀ j a, j ∈ i → (valueAt(g, j, a) ↔ valueAt(h, j, a))
    · pintro j a hj
      phave hjd : j ∈ d
      · papply mem_of_mem_of_ordinal[d, i, j]
        · pexact hd
        · pexact hi
        · pexact hj
      phave hjf : j ∈ f
      · papply succ[j]
        pleft
        pexact hj
      phave witnessValue : ∀ c, valueAt(g, j, c) → constructibleLevel(j, c)
      · pintro c hc
        papply constructibleLevel_of_valueAt[g, f, j, c]
        · pexact ofdom
        · pexact seq
        · pexact hjf
        · pexact hc
      pconstructor
      · pintro ha
        papply levels[j, a]
        · pexact hjd
        · papply witnessValue[a]
          pexact ha
      · pintro ha
        phave levelA : constructibleLevel(j, a)
        · papply levels[j, a]
          · pexact hjd
          · pexact ha
        phave someValue : ∃ c, valueAt(g, j, c) ∧ ∀ v, valueAt(g, j, v) → v = c
        · pcases seq with ⟨⟨_, total⟩, _⟩
          papply total[j]
          pexact hjf
        pcases someValue with ⟨c, hc, _⟩
        phave eq : a = c
        · papply constructibleLevel_unique[j, a, c]
          · pexact levelA
          · papply witnessValue[c]
            pexact hc
        psubst eq
        pexact hc
    papply level_rules_of_agree_below[g, h, i, b]
    · pexact agrees
    · pcases seq with ⟨_, stages⟩
      papply stages[i, b]
      · papply successor_mem_self[i, f]
        pexact succ
      · pexact entry

end ZF

end FOL

/-!
## Existence of constructible levels
- `ZF.exists_level_limit` collects the unique earlier values at a limit ordinal and appends
  their union to the resulting sequence.
- `ZF.exists_level` constructs a level at every ordinal by transfinite induction.
- `ZF.exists_unique_level` combines that construction with uniqueness of the level witnesses.
- `ZF.constructible_of_definableSubset` puts each subset definable over a level into L.
- `ZF.constructibleLevel_constructible` applies this to the whole level.
- `ZF.exists_constructible_level` supplies a constructible level at every ordinal.
`ZF.definablePowerset_of_successor_levels` identifies the successor level with Def of
the preceding level. `ZF.mem_limit_level_iff` describes membership at a limit using the
earlier levels, independently of the graph used to represent them.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Existence of the constructible hierarchy -/

fol_theorem exists_level_limit : ZF ⊢ ∀ d, limitOrdinal(d) →
    (∀ i, i ∈ d → ∃ a, constructibleLevel(i, a)) → ∃ b, constructibleLevel(d, b) := by
  pintro d limit earlier
  phave collected : ∃ h, functionOn(h, d) ∧
      ∀ i a, i ∈ d → (valueAt(h, i, a) ↔ constructibleLevel(i, a))
  · papply collect_constructible_levels[d]
    pexact earlier
  pcases collected with ⟨h, graph, values⟩
  papply constructibleLevel_limit_of_sequence[d, h]
  · pexact limit
  · papply levelSequence_of_constructible_values[h, d]
    · pcases limit with ⟨ord, _⟩
      pexact ord
    · pexact graph
    · pexact values

fol_theorem exists_level : ZF ⊢ ∀ i, ordinal(i) → ∃ a, constructibleLevel(i, a) := by
  papply (ordinal_induction_cases (fun i => ∃ a, constructibleLevel(i, a)))
  · pintro e empty
    pexists e
    papply constructibleLevel_empty[e]
    pexact empty
  · pintro j i ord succ earlier
    pcases earlier with ⟨a, ha⟩
    phave next : ∃ b, constructibleLevel(i, b) ∧ definablePowerset(a, b)
    · papply exists_level_successor[j, i, a]
      · pexact succ
      · pexact ha
    pcases next with ⟨b, hb, _⟩
    pexists b
    pexact hb
  · pexact exists_level_limit

/-- ZF proves that for each ordinal exactly one set satisfies the constructible level formula. -/
fol_theorem exists_unique_level : ZF ⊢ ∀ alpha, ordinal(alpha) →
    ∃ a, constructibleLevel(alpha, a) ∧ ∀ b, constructibleLevel(alpha, b) → b = a := by
  pintro alpha ord
  phave existsLevel : ∃ a, constructibleLevel(alpha, a)
  · papply exists_level[alpha]
    pexact ord
  pcases existsLevel with ⟨a, ha⟩
  pexists a
  pconstructor
  · pexact ha
  · pintro b hb
    papply constructibleLevel_unique[alpha, b, a]
    · pexact hb
    · pexact ha

/-! ## Constructibility of the levels -/

fol_theorem constructible_of_definableSubset : ZF ⊢ ∀ i a b, constructibleLevel(i, a) →
    definableSubset(a, b) → L(b) := by
  pintro i a b level subset
  pcases successor_exists[i] with ⟨j, succ⟩
  phave next : ∃ d, constructibleLevel(j, d) ∧ definablePowerset(a, d)
  · papply exists_level_successor[i, j, a]
    · pexact succ
    · pexact level
  pcases next with ⟨d, hd, defAD⟩
  pexists j
  pexists d
  pconstructor
  · pexact hd
  · papply defAD[b]
    pexact subset

fol_theorem constructibleLevel_constructible : ZF ⊢ ∀ i a, constructibleLevel(i, a) → L(a) := by
  pintro i a level
  papply constructible_of_definableSubset[i, a, a]
  · pexact level
  · pexact definableSubset_self[a]

fol_theorem exists_constructible_level : ZF ⊢ ∀ i, ordinal(i) →
    ∃ a, constructibleLevel(i, a) ∧ L(a) := by
  pintro i ord
  phave witness : ∃ a, constructibleLevel(i, a)
  · papply exists_level[i]
    pexact ord
  pcases witness with ⟨a, ha⟩
  pexists a
  pconstructor
  · pexact ha
  · papply constructibleLevel_constructible[i, a]
    pexact ha

/-! ## Equations for successor and limit levels -/

fol_theorem definablePowerset_of_successor_levels : ZF ⊢ ∀ i j a b, successor(i, j) →
    constructibleLevel(i, a) → constructibleLevel(j, b) → definablePowerset(a, b) := by
  pintro i j a b succ ha hb
  phave existsNext : ∃ c, constructibleLevel(j, c) ∧ definablePowerset(a, c)
  · papply exists_level_successor[i, j, a]
    · pexact succ
    · pexact ha
  pcases existsNext with ⟨c, hc, defAC⟩
  phave eq : b = c
  · papply constructibleLevel_unique[j, b, c]
    · pexact hb
    · pexact hc
  psubst eq
  pexact defAC

fol_theorem mem_limit_level_iff : ZF ⊢ ∀ i a, limitOrdinal(i) → constructibleLevel(i, a) →
    ∀ x, x ∈ a ↔ ∃ j b, j ∈ i ∧ constructibleLevel(j, b) ∧ x ∈ b := by
  pintro i a lim ha
  pcases successor_exists[i] with ⟨d, succ⟩
  phave od : ordinal(d)
  · papply ordinal_successor[i, d]
    · pcases lim with ⟨oi, _⟩
      pexact oi
    · pexact succ
  phave collected : ∃ h, functionOn(h, d) ∧
      ∀ j b, j ∈ d → (valueAt(h, j, b) ↔ constructibleLevel(j, b))
  · papply collect_constructible_levels[d]
    pintro j hj
    papply exists_level[j]
    papply ordinal_of_mem[d, j]
    · pexact od
    · pexact hj
  pcases collected with ⟨h, graph, values⟩
  phave seq : levelSequence(h, d)
  · papply levelSequence_of_constructible_values[h, d]
    · pexact od
    · pexact graph
    · pexact values
  pcases seq with ⟨_, stages⟩
  phave hi : i ∈ d
  · papply successor_mem_self[i, d]
    pexact succ
  phave rules : (isEmpty(i) → isEmpty(a)) ∧
      (∀ j b, successor(j, i) → valueAt(h, j, b) → definablePowerset(b, a)) ∧
      (limitOrdinal(i) → unionOfLevels(h, i, a))
  · papply stages[i, a]
    · pexact hi
    · papply values[i, a]
      · pexact hi
      · pexact ha
  pcases rules with ⟨_, _, limitRule⟩
  phave union : unionOfLevels(h, i, a)
  · papply limitRule
    pexact lim
  pintro x
  pconstructor
  · pintro hx
    phave located : ∃ j b, j ∈ i ∧ valueAt(h, j, b) ∧ x ∈ b
    · papply union[x]
      pexact hx
    pcases located with ⟨j, b, hj, hb, hxb⟩
    pexists j
    pexists b
    pconstructor
    · pexact hj
    · pconstructor
      · papply values[j, b]
        · papply succ[j]
          pleft
          pexact hj
        · pexact hb
      · pexact hxb
  · pintro located
    pcases located with ⟨j, b, hj, hb, hxb⟩
    papply union[x]
    pexists j
    pexists b
    pconstructor
    · pexact hj
    · pconstructor
      · papply values[j, b]
        · papply succ[j]
          pleft
          pexact hj
        · pexact hb
      · pexact hxb

end ZF

end FOL

namespace FOL

namespace ZF

open SetTheory

/-! ## Transitivity of the constructible universe -/

/-- Every member of a constructible set belongs to some constructible level. -/
fol_theorem transitive_L : ZF ⊢ ∀ a x, L(a) → x ∈ a → L(x) := by
  pintro a x ha hx
  pcases ha with ⟨alpha, b, level, hab⟩
  pcases level with ⟨oa, d, h, succ, seq, value⟩
  phave od : ordinal(d)
  · papply ordinal_successor[alpha, d]
    · pexact oa
    · pexact succ
  phave closed : ∀ i, i ∈ d → ∀ b a x, valueAt(h, i, b) → a ∈ b → x ∈ a → L(x)
  · papply (ordinal_induction (fun i =>
      ∀ b a x, valueAt(h, i, b) → a ∈ b → x ∈ a → L(x)))[d]
    · pexact od
    · pintro i hi previous c u v hc huc hvu
      phave rules : (isEmpty(i) → isEmpty(c)) ∧
          (∀ j s, successor(j, i) → valueAt(h, j, s) → definablePowerset(s, c)) ∧
          (limitOrdinal(i) → unionOfLevels(h, i, c))
      · pcases seq with ⟨_, levels⟩
        papply levels[i, c]
        · pexact hi
        · pexact hc
      pcases rules with ⟨zero, step, limit⟩
      pcontradiction
      pintro notConstructible
      phave inhabited : ∃ j, j ∈ i
      · pcontradiction
        pintro notInhabited
        phave empty : isEmpty(i)
        · pintro j hj
          papply notInhabited
          pexists j
          pexact hj
        phave emptyLevel : isEmpty(c)
        · papply zero
          pexact empty
        papply emptyLevel[u]
        pexact huc
      phave notSucc : ¬ (∃ j, successor(j, i))
      · pintro someSucc
        pcases someSucc with ⟨j, ji⟩
        phave jd : j ∈ d
        · papply mem_of_mem_of_ordinal[d, i, j]
          · pexact od
          · pexact hi
          · papply successor_mem_self[j, i]
            pexact ji
        phave entry : ∃ s, valueAt(h, j, s) ∧ ∀ w, valueAt(h, j, w) → w = s
        · pcases seq with ⟨⟨_, total⟩, _⟩
          papply total[j]
          pexact jd
        pcases entry with ⟨s, hs, _⟩
        phave powers : definablePowerset(s, c)
        · papply step[j, s]
          · pexact ji
          · pexact hs
        pcases powers[u] with ⟨read, _⟩
        papply notConstructible
        pexists j
        pexists s
        pconstructor
        · papply constructibleLevel_of_valueAt[h, d, j, s]
          · pexact od
          · pexact seq
          · pexact jd
          · pexact hs
        · papply definableSubset_sub[s, u, v]
          · papply read
            pexact huc
          · pexact hvu
      phave union : unionOfLevels(h, i, c)
      · papply limit
        pconstructor
        · papply ordinal_of_mem[d, i]
          · pexact od
          · pexact hi
        · pconstructor
          · pexact inhabited
          · pexact notSucc
      pcases union[u] with ⟨read, _⟩
      phave earlier : ∃ j s, j ∈ i ∧ valueAt(h, j, s) ∧ u ∈ s
      · papply read
        pexact huc
      pcases earlier with ⟨j, s, hj, hs, hus⟩
      phave closedEarlier : ∀ b a x, valueAt(h, j, b) → a ∈ b → x ∈ a → L(x)
      · papply previous[j]
        pexact hj
      papply notConstructible
      papply closedEarlier[s, u, v]
      · pexact hs
      · pexact hus
      · pexact hvu
  · phave closedAtAlpha : ∀ b a x, valueAt(h, alpha, b) → a ∈ b → x ∈ a → L(x)
    · papply closed[alpha]
      papply successor_mem_self[alpha, d]
      pexact succ
    papply closedAtAlpha[b, a, x]
    · pexact value
    · pexact hab
    · pexact hx

/-! ## The constructible levels are transitive and increasing -/

fol_theorem mem_definablePowerset_of_mem : ZF ⊢ ∀ a b x, transitive(a) →
    definablePowerset(a, b) → x ∈ a → x ∈ b := by
  pintro a b x trans defAB hx
  papply defAB[x]
  papply definableSubset_of_mem_transitive[a, x]
  · pexact trans
  · pexact hx

fol_theorem transitive_definablePowerset : ZF ⊢ ∀ a b, transitive(a) →
    definablePowerset(a, b) → transitive(b) := by
  pintro a b trans defAB x y hx hy
  papply mem_definablePowerset_of_mem[a, b, y]
  · pexact trans
  · pexact defAB
  · papply definableSubset_sub[a, x, y]
    · papply defAB[x]
      pexact hx
    · pexact hy

fol_theorem constructibleLevel_transitive_mono : ZF ⊢ ∀ i, ordinal(i) →
    ∀ b, constructibleLevel(i, b) → transitive(b) ∧
      ∀ j a, j ∈ i → constructibleLevel(j, a) → ∀ x, x ∈ a → x ∈ b := by
  papply (ordinal_induction_cases (fun i => ∀ b, constructibleLevel(i, b) →
    transitive(b) ∧ ∀ j a, j ∈ i → constructibleLevel(j, a) → ∀ x, x ∈ a → x ∈ b))
  · pintro e empty b level
    phave eq : b = e
    · papply constructibleLevel_zero_value[e, b]
      · pexact empty
      · pexact level
    pconstructor
    · psubst eq
      pintro x y hx hy
      pexfalso
      papply empty[x]
      pexact hx
    · pintro j a hj ha x hx
      pexfalso
      papply empty[j]
      pexact hj
  · pintro k i ok succ earlier b hb
    phave pred : ∃ c, constructibleLevel(k, c)
    · papply exists_level[k]
      pexact ok
    pcases pred with ⟨c, hc⟩
    phave atPred : transitive(c) ∧
        ∀ j a, j ∈ k → constructibleLevel(j, a) → ∀ x, x ∈ a → x ∈ c
    · papply earlier[c]
      pexact hc
    pcases atPred with ⟨trans, mono⟩
    phave defCB : definablePowerset(c, b)
    · papply definablePowerset_of_successor_levels[k, i, c, b]
      · pexact succ
      · pexact hc
      · pexact hb
    pconstructor
    · papply transitive_definablePowerset[c, b]
      · pexact trans
      · pexact defCB
    · pintro j a hj ha x hx
      papply mem_definablePowerset_of_mem[c, b, x]
      · pexact trans
      · pexact defCB
      · phave cases : j ∈ k ∨ j = k
        · papply succ[j]
          pexact hj
        pcases cases with hjk | eq
        · phave subset : ∀ z, z ∈ a → z ∈ c
          · papply mono[j, a]
            · pexact hjk
            · pexact ha
          papply subset[x]
          pexact hx
        · phave ac : c = a
          · papply constructibleLevel_unique[j, c, a]
            · psubst eq
              pexact hc
            · pexact ha
          psubst ac
          pexact hx
  · pintro i lim earlier b hb
    phave members : ∀ x, x ∈ b ↔ ∃ j a, j ∈ i ∧ constructibleLevel(j, a) ∧ x ∈ a
    · papply mem_limit_level_iff[i, b]
      · pexact lim
      · pexact hb
    pconstructor
    · pintro x y hx hy
      phave located : ∃ j a, j ∈ i ∧ constructibleLevel(j, a) ∧ x ∈ a
      · papply members[x]
        pexact hx
      pcases located with ⟨j, a, hj, ha, hxa⟩
      phave properties : ∀ c, constructibleLevel(j, c) → transitive(c) ∧
          ∀ k v, k ∈ j → constructibleLevel(k, v) → ∀ z, z ∈ v → z ∈ c
      · papply earlier[j]
        pexact hj
      phave trans : transitive(a)
      · papply properties[a]
        pexact ha
      papply members[y]
      pexists j
      pexists a
      pconstructor
      · pexact hj
      · pconstructor
        · pexact ha
        · papply trans[x, y]
          · pexact hxa
          · pexact hy
    · pintro j a hj ha x hx
      papply members[x]
      pexists j
      pexists a
      pconstructor
      · pexact hj
      · pconstructor
        · pexact ha
        · pexact hx

fol_theorem level_transitive_and_contains_earlier : ZF ⊢ ∀ i b, constructibleLevel(i, b) →
    transitive(b) ∧ ∀ j a, j ∈ i → constructibleLevel(j, a) → ∀ x, x ∈ a → x ∈ b := by
  pintro i b hb
  phave atIndex : ∀ c, constructibleLevel(i, c) → transitive(c) ∧
      ∀ j a, j ∈ i → constructibleLevel(j, a) → ∀ x, x ∈ a → x ∈ c
  · papply constructibleLevel_transitive_mono[i]
    pcases hb with ⟨ord, _⟩
    pexact ord
  papply atIndex[b]
  pexact hb

/-! ## A common level for two constructible parameters -/

fol_theorem common_constructible_level : ZF ⊢ ∀ x y, L(x) → L(y) →
    ∃ i b, constructibleLevel(i, b) ∧ x ∈ b ∧ y ∈ b := by
  pintro x y hx hy
  pcases hx with ⟨j, a, ha, hxa⟩
  pcases hy with ⟨k, c, hc, hyc⟩
  phave bound : ∃ i, ordinal(i) ∧ j ∈ i ∧ k ∈ i
  · papply ordinals_common_bound[j, k]
    · pcases ha with ⟨oj, _⟩
      pexact oj
    · pcases hc with ⟨ok, _⟩
      pexact ok
  pcases bound with ⟨i, oi, hj, hk⟩
  phave level : ∃ b, constructibleLevel(i, b)
  · papply exists_level[i]
    pexact oi
  pcases level with ⟨b, hb⟩
  phave properties : transitive(b) ∧
      ∀ j a, j ∈ i → constructibleLevel(j, a) → ∀ x, x ∈ a → x ∈ b
  · papply level_transitive_and_contains_earlier[i, b]
    pexact hb
  pcases properties with ⟨_, contains⟩
  pexists i
  pexists b
  pconstructor
  · pexact hb
  pconstructor
  · phave sub : ∀ z, z ∈ a → z ∈ b
    · papply contains[j, a]
      · pexact hj
      · pexact ha
    papply sub[x]
    pexact hxa
  · phave sub : ∀ z, z ∈ c → z ∈ b
    · papply contains[k, c]
      · pexact hk
      · pexact hc
    papply sub[y]
    pexact hyc

end ZF

end FOL

/-! ## Constructible ranks and covering levels -/

namespace FOL

namespace ZF

open SetTheory

/-- Each constructible set has a unique constructible rank. -/
fol_theorem exists_unique_constructibleRank : ZF ⊢ ∀ x, L(x) →
    ∃ i, constructibleRank(x, i) ∧ ∀ j, constructibleRank(x, j) → j = i := by
  pintro x hx
  pcases hx with ⟨alpha, a, ha, hxa⟩
  phave minimal : ∃ i, ordinal(i) ∧ (∃ b, constructibleLevel(i, b) ∧ x ∈ b) ∧
      ∀ j, j ∈ i → ¬ (∃ c, constructibleLevel(j, c) ∧ x ∈ c)
  · papply (exists_least_ordinal (fun i => ∃ b, constructibleLevel(i, b) ∧ x ∈ b))
    pexists alpha
    pconstructor
    · pcases ha with ⟨ord, _⟩
      pexact ord
    · pexists a
      pconstructor
      · pexact ha
      · pexact hxa
  pcases minimal with ⟨i, oi, atI, least⟩
  pexists i
  pconstructor
  · pconstructor
    · pexact atI
    · pexact least
  · pintro j hj
    pcases hj with ⟨atJ, beforeJ⟩
    phave compare : j ∈ i ∨ j = i ∨ i ∈ j
    · papply ordinal_trichotomy[j, i]
      · pcases atJ with ⟨c, hc, _⟩
        pcases hc with ⟨oj, _⟩
        pexact oj
      · pexact oi
    pcases compare with hji | eq | hij
    · pexfalso
      papply least[j]
      · pexact hji
      · pexact atJ
    · pexact eq
    · pexfalso
      papply beforeJ[i]
      · pexact hij
      · pexact atI

/-- A set of constructible elements is contained in a single constructible level. -/
fol_theorem exists_level_covering : ZF ⊢ ∀ s, (∀ x, x ∈ s → L(x)) →
    ∃ i b, constructibleLevel(i, b) ∧ ∀ x, x ∈ s → x ∈ b := by
  pintro s hs
  phave stages : ∃ r, ∀ j, j ∈ r ↔ ∃ x, x ∈ s ∧ constructibleRank(x, j)
  · phave collect : (∀ x, x ∈ s →
          ∃ j, constructibleRank(x, j) ∧ ∀ k, constructibleRank(x, k) → k = j) →
        ∃ r, ∀ j, j ∈ r ↔ ∃ x, x ∈ s ∧ constructibleRank(x, j)
    · pexact (ZF.replacement (fun domain x j => constructibleRank(x, j)))[s]
    · papply collect
      pintro x hx
      papply exists_unique_constructibleRank[x]
      papply hs[x]
      pexact hx
  pcases stages with ⟨r, hr⟩
  phave ordinals : ∀ j, j ∈ r → ordinal(j)
  · pintro j hj
    phave fromSet : ∃ x, x ∈ s ∧ constructibleRank(x, j)
    · papply hr[j]
      pexact hj
    pcases fromSet with ⟨x, _, rank⟩
    pcases rank with ⟨⟨a, ha, _⟩, _⟩
    pcases ha with ⟨oj, _⟩
    pexact oj
  pcases ZF.unionSet[r] with ⟨d, union⟩
  phave od : ordinal(d)
  · papply ordinal_union[r, d]
    · pexact ordinals
    · pexact union
  pcases successor_exists[d] with ⟨i, succ⟩
  phave oi : ordinal(i)
  · papply ordinal_successor[d, i]
    · pexact od
    · pexact succ
  phave bound : ∀ j, j ∈ r → j ∈ i
  · pintro j hj
    phave oj : ordinal(j)
    · papply ordinals[j]
      pexact hj
    phave compare : j = d ∨ j ∈ d
    · papply ordinal_eq_or_mem_of_subset[j, d]
      · pexact oj
      · pexact od
      · pintro k hk
        papply union[k]
        pexists j
        pconstructor
        · pexact hj
        · pexact hk
    papply succ[j]
    pcases compare with eq | h
    · pright
      pexact eq
    · pleft
      pexact h
  phave level : ∃ b, constructibleLevel(i, b)
  · papply exists_level[i]
    pexact oi
  pcases level with ⟨b, hb⟩
  phave properties : transitive(b) ∧
      ∀ j a, j ∈ i → constructibleLevel(j, a) → ∀ x, x ∈ a → x ∈ b
  · papply level_transitive_and_contains_earlier[i, b]
    pexact hb
  pcases properties with ⟨_, contains⟩
  pexists i
  pexists b
  pconstructor
  · pexact hb
  · pintro x hx
    phave existsRank : ∃ j, constructibleRank(x, j) ∧ ∀ k, constructibleRank(x, k) → k = j
    · papply exists_unique_constructibleRank[x]
      papply hs[x]
      pexact hx
    pcases existsRank with ⟨j, rank, _⟩
    phave hj : j ∈ i
    · papply bound[j]
      papply hr[j]
      pexists x
      pconstructor
      · pexact hx
      · pexact rank
    pcases rank with ⟨⟨a, ha, hxa⟩, _⟩
    phave subset : ∀ z, z ∈ a → z ∈ b
    · papply contains[j, a]
      · pexact hj
      · pexact ha
    papply subset[x]
    pexact hxa

end ZF

end FOL

/-! ## Pairing in limit levels -/

namespace FOL.ZF

open SetTheory

/-- A limit level contains the unordered pair of any two of its elements. -/
fol_theorem unorderedPair_mem_limit_level : ZF ⊢ ∀ d a x y p, limitOrdinal(d) →
    constructibleLevel(d, a) → x ∈ a → y ∈ a → unorderedPair(x, y, p) → p ∈ a := by
  pintro d a x y p limit level hx hy pair
  phave levels : ∀ u, u ∈ a ↔ ∃ i b, i ∈ d ∧ constructibleLevel(i, b) ∧ u ∈ b
  · papply mem_limit_level_iff[d, a]
    · pexact limit
    · pexact level
  phave xStage : ∃ i b, i ∈ d ∧ constructibleLevel(i, b) ∧ x ∈ b
  · papply levels[x]
    pexact hx
  phave yStage : ∃ j c, j ∈ d ∧ constructibleLevel(j, c) ∧ y ∈ c
  · papply levels[y]
    pexact hy
  pcases xStage with ⟨i, b, hi, hb, hxb⟩
  pcases yStage with ⟨j, c, hj, hc, hyc⟩
  phave od : ordinal(d)
  · pcases limit with ⟨ord, _⟩
    pexact ord
  phave compare : i ∈ j ∨ i = j ∨ j ∈ i
  · papply ordinal_trichotomy[i, j]
    · papply ordinal_of_mem[d, i]
      · pexact od
      · pexact hi
    · papply ordinal_of_mem[d, j]
      · pexact od
      · pexact hj
  phave upward : ∀ j c i b u, constructibleLevel(j, c) → i ∈ j →
      constructibleLevel(i, b) → u ∈ b → u ∈ c
  · pintro j c i b u hc hi hb hu
    phave properties : transitive(c) ∧
        ∀ i b, i ∈ j → constructibleLevel(i, b) → ∀ v, v ∈ b → v ∈ c
    · papply level_transitive_and_contains_earlier[j, c]
      pexact hc
    pcases properties with ⟨_, contains⟩
    phave subset : ∀ v, v ∈ b → v ∈ c
    · papply contains[i, b]
      · pexact hi
      · pexact hb
    papply subset[u]
    pexact hu
  phave common : ∃ k t, k ∈ d ∧ constructibleLevel(k, t) ∧ x ∈ t ∧ y ∈ t
  · pcases compare with hij | eq | hji
    · pexists j
      pexists c
      pconstructor
      · pexact hj
      pconstructor
      · pexact hc
      pconstructor
      · papply upward[j, c, i, b, x]
        · pexact hc
        · pexact hij
        · pexact hb
        · pexact hxb
      · pexact hyc
    · phave sameIndex : constructibleLevel(i, c)
      · psubst eq
        pexact hc
      phave sameLevel : c = b
      · papply constructibleLevel_unique[i, c, b]
        · pexact sameIndex
        · pexact hb
      pexists i
      pexists b
      pconstructor
      · pexact hi
      pconstructor
      · pexact hb
      pconstructor
      · pexact hxb
      · phave reverse : b = c
        · psymm
          pexact sameLevel
        psubst reverse
        pexact hyc
    · pexists i
      pexists b
      pconstructor
      · pexact hi
      pconstructor
      · pexact hb
      pconstructor
      · pexact hxb
      · papply upward[i, b, j, c, y]
        · pexact hb
        · pexact hji
        · pexact hc
        · pexact hyc
  pcases common with ⟨k, t, hk, ht, hxt, hyt⟩
  pcases successor_exists[k] with ⟨s, succ⟩
  phave later : ∃ u, constructibleLevel(s, u) ∧ definablePowerset(t, u)
  · papply exists_level_successor[k, s, t]
    · pexact succ
    · pexact ht
  pcases later with ⟨u, hu, powers⟩
  papply levels[p]
  pexists s
  pexists u
  pconstructor
  · papply successor_mem_of_mem_limitOrdinal[d, k, s]
    · pexact limit
    · pexact hk
    · pexact succ
  pconstructor
  · pexact hu
  · papply powers[p]
    papply definableSubset_pair[t, x, y, p]
    · pexact hxt
    · pexact hyt
    · pexact pair

/-- A limit level contains the Kuratowski ordered pair of any two of its elements. -/
fol_theorem orderedPair_mem_limit_level : ZF ⊢ ∀ d a x y p, limitOrdinal(d) →
    constructibleLevel(d, a) → x ∈ a → y ∈ a → orderedPair(x, y, p) → p ∈ a := by
  pintro d a x y p limit level hx hy pair
  pcases pair with ⟨s, t, singleton, pairXY, pairST⟩
  papply unorderedPair_mem_limit_level[d, a, s, t, p]
  · pexact limit
  · pexact level
  · papply unorderedPair_mem_limit_level[d, a, x, x, s]
    · pexact limit
    · pexact level
    · pexact hx
    · pexact hx
    · pexact singleton
  · papply unorderedPair_mem_limit_level[d, a, x, y, t]
    · pexact limit
    · pexact level
    · pexact hx
    · pexact hy
    · pexact pairXY
  · pexact pairST

end FOL.ZF

/-! ## An inductive set in the constructible hierarchy -/

namespace FOL.ZF

open SetTheory

fol_theorem inductiveSet_of_limit_level : ZF ⊢ ∀ w a, limitOrdinal(w) → inductiveSet(w) →
    constructibleLevel(w, a) → inductiveSet(a) := by
  pintro w a limit hw level
  pcases hw with ⟨zero, next⟩
  pcases zero with ⟨e, hew, empty⟩
  phave levels : ∀ x, x ∈ a ↔ ∃ i b, i ∈ w ∧ constructibleLevel(i, b) ∧ x ∈ b
  · papply mem_limit_level_iff[w, a]
    · pexact limit
    · pexact level
  pconstructor
  · phave existsOne : ∃ one, one ∈ w ∧ successor(e, one)
    · papply next[e]
      pexact hew
    pcases existsOne with ⟨one, below, succ⟩
    pexists e
    pconstructor
    · papply levels[e]
      pexists one
      pexists one
      pconstructor
      · pexact below
      pconstructor
      · papply constructibleLevel_empty_successor[e, one]
        · pexact empty
        · pexact succ
        · papply definablePowerset_empty[e, one]
          · pexact empty
          · pexact succ
      · papply successor_mem_self[e, one]
        pexact succ
    · pexact empty
  · pintro x hx
    phave earlier : ∃ i b, i ∈ w ∧ constructibleLevel(i, b) ∧ x ∈ b
    · papply levels[x]
      pexact hx
    pcases earlier with ⟨i, b, below, stage, hxb⟩
    phave later : ∃ j, j ∈ w ∧ successor(i, j)
    · papply next[i]
      pexact below
    pcases later with ⟨j, hj, succ⟩
    phave powers : ∃ d, constructibleLevel(j, d) ∧ definablePowerset(b, d)
    · papply exists_level_successor[i, j, b]
      · pexact succ
      · pexact stage
    pcases powers with ⟨d, hd, defBD⟩
    pcases successor_exists[x] with ⟨y, hxy⟩
    pexists y
    pconstructor
    · papply levels[y]
      pexists j
      pexists d
      pconstructor
      · pexact hj
      pconstructor
      · pexact hd
      · papply defBD[y]
        papply definableSubset_successor[b, x, y]
        · papply level_transitive_and_contains_earlier[i, b]
          pexact stage
        · pexact hxb
        · pexact hxy
    · pexact hxy

fol_theorem exists_constructible_inductiveSet : ZF ⊢ ∃ a, L(a) ∧ inductiveSet(a) := by
  pcases exists_omega_limit with ⟨w, limit, finite⟩
  phave ord : ordinal(w)
  · pcases limit with ⟨ow, _⟩
    pexact ow
  phave witness : ∃ a, constructibleLevel(w, a) ∧ L(a)
  · papply exists_constructible_level[w]
    pexact ord
  pcases witness with ⟨a, level, ha⟩
  pexists a
  pconstructor
  · pexact ha
  · papply inductiveSet_of_limit_level[w, a]
    · pexact limit
    · papply inductiveSet_of_mem_iff_finiteOrdinal[w]
      pexact finite
    · pexact level

end FOL.ZF

end
