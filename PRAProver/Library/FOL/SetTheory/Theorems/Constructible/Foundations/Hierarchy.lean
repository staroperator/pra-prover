module

public import PRAProver.Library.FOL.SetTheory.Defs.Constructible
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.DefinableSubset

/-!
# The constructible hierarchy in ZF

This module constructs the transfinite hierarchy of constructible levels `L_α` in ZF and
establishes its structural properties: existence and uniqueness at every ordinal, transitivity
and cumulative growth, constructible ranks and covering levels, closure of limit levels under
pairing, and the existence of an inductive constructible set.

A level `L_α` is the value at `α` of a level sequence: a function on the ordinal `α + 1` that
follows the empty, successor, and limit equations of the hierarchy. After computing `L_0` and
`L_1`, the module shows that any two level sequences agree on their common domain, restricts and
extends sequences, and builds a sequence at every ordinal by transfinite induction. Together
these give `ZF.exists_unique_level`: every ordinal `α` has a unique constructible level `L_α`.
The later sections prove transitivity, cumulative growth, ranks, limit-level pairing, and the
existence of an inductive constructible set.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## Values of the first two constructible levels -/

fol_theorem empty_of_levelSequence_value : ZF ⊢ ∀ h length e b,
    levelSequence h length → e ∈ length → empty e →
    valueAt h e b → empty b := by
  pintro h length e b ⟨_, hlevels⟩ he heEmpty hvalue
  pexact and_left[hlevels(e, b)[he, hvalue], heEmpty]

fol_theorem constructibleLevel_zero_value : ZF ⊢ ∀ e b,
    empty e → constructibleLevel e b → b = e := by
  pintro e b he ⟨_, length, h, hsucc, hseq, hvalue⟩
  phave hb : empty b :=
      empty_of_levelSequence_value(h, length, e, b)[hseq, and_right[hsucc(e), or_right[rfl]], he,
      hvalue]
  pexact eq_of_empty(b, e)[hb, he]

fol_theorem constructibleLevel_one_value : ZF ⊢ ∀ e one b,
    empty e → successor e one → definablePowerset e one →
    constructibleLevel one b → b = one := by
  pintro e one b he hsucc hdef ⟨_, length, h, hnext, hseq, hvalue⟩
  phave heLength : e ∈ length := and_right[hnext(e), or_left[and_right[hsucc(e), or_right[rfl]]]]
  pcases and_right[and_left[hseq]](e)[heLength] with ⟨a, ha, _⟩
  phave haEmpty : empty a := empty_of_levelSequence_value(h, length, e, a)[hseq, heLength, he, ha]
  phave heEq : e = a := eq_of_empty(e, a)[he, haEmpty]
  papply definablePowerset_unique(e, b, one)
  · phave hrules := and_right[hseq](one, b)[and_right[hnext(one), or_right[rfl]], hvalue]
    phave hDefA : definablePowerset a b := and_left[and_right[hrules]](e, a)[hsucc, ha]
    psubst heEq
    pexact hDefA
  · pexact hdef

/-! ## Sequences witnessing the first two levels -/

fol_theorem levelSequence_at_empty : ZF ⊢ ∀ h e, empty e →
    ((∀ i, i ∉ e) → ∀ x, x ∉ e) ∧
     (∀ i a, successor i e → valueAt h i a → definablePowerset a e) ∧
     (limitOrdinal e → iUnion h e e) := by
  pintro h e he
  pconstructor
  · pintro hnone
    pexact he
  pconstructor
  · pintro i a hs ha
    pexact false_elim[empty_not_successor(e, i)[he, hs]]
  · pintro hl
    pexact false_elim[empty_not_limitOrdinal(e)[he, hl]]

fol_theorem levelSequence_at_empty_successor : ZF ⊢
    ∀ h e one two, empty e → successor e one → successor one two →
      definablePowerset e one → functionOn h two → valueAt h e e →
      ((∀ i, i ∉ one) → ∀ x, x ∉ one) ∧
       (∀ i a, successor i one → valueAt h i a → definablePowerset a one) ∧
       (limitOrdinal one → iUnion h one one) := by
  pintro h e one two he hone htwo hdef hfun hzero
  pconstructor
  · pintro hnone
    pexact hnone
  pconstructor
  · pintro i a hs ha
    phave hi : i = e :=
        and_left[empty_successor_mem(e, one, i)[he, hone], successor_mem_self(i, one)[hs]]
    prw [hi] at ha
    phave hval : a = e := valueAt_unique(h, two, e, a, e)[hfun,
        and_right[empty_successor_successor_mem(e, one, two, e)[he, hone, htwo], or_left[rfl]],
        ha, hzero]
    psubst hval
    pexact hdef
  · pintro hl
    pexact false_elim[successor_not_limitOrdinal(e, one)[hone, hl]]

fol_theorem constructibleLevel_empty : ZF ⊢ ∀ e, empty e → constructibleLevel e e := by
  pintro e he
  prw [constructibleLevel]
  pconstructor
  · pexact ordinal_empty(e)[he]
  pcases successor_exists(e) with ⟨one, hone⟩
  pcases functionOn_successor_empty(e, one, e)[he, hone] with ⟨h, hfun, hzero⟩
  pexists one, h
  pconstructor
  · pexact hone
  pconstructor
  · prw [levelSequence]
    pconstructor
    · pexact hfun
    pintro beta b hbeta hb
    phave hindex : beta = e := and_left[empty_successor_mem(e, one, beta)[he, hone], hbeta]
    phave hval : b = e
    · papply valueAt_unique(h, one, beta, b, e)[hfun, hbeta, hb]
      psubst hindex
      pexact hzero
    psubst hindex
    psubst hval
    pexact levelSequence_at_empty(h, e)[he]
  · pexact hzero

fol_theorem constructibleLevel_empty_successor : ZF ⊢ ∀ e one, empty e →
    successor e one → definablePowerset e one → constructibleLevel one one := by
  pintro e one he hone hdef
  prw [constructibleLevel]
  pconstructor
  · pexact ordinal_successor(e, one)[ordinal_empty(e)[he], hone]
  pcases successor_exists(one) with ⟨two, htwo⟩
  pcases functionOn_successor_successor_empty(e, one, two, e, one)[he, hone, htwo]
    with ⟨h, hfun, hzero, hfirst⟩
  pexists two, h
  pconstructor
  · pexact htwo
  pconstructor
  · prw [levelSequence]
    pconstructor
    · pexact hfun
    pintro beta b hbeta hb
    pcases and_left[empty_successor_successor_mem(e, one, two, beta)[he, hone, htwo], hbeta]
      with hindex | hindex
    · phave hval : b = e
      · papply valueAt_unique(h, two, beta, b, e)[hfun, hbeta, hb]
        psubst hindex
        pexact hzero
      psubst hindex
      psubst hval
      pexact levelSequence_at_empty(h, e)[he]
    · phave hval : b = one
      · papply valueAt_unique(h, two, beta, b, one)[hfun, hbeta, hb]
        psubst hindex
        pexact hfirst
      psubst hindex
      psubst hval
      pexact levelSequence_at_empty_successor(h, e, one, two)[he, hone, htwo, hdef, hfun, hzero]
  · pexact hfirst

/-!
## The empty set in L
`ZF.initial_constructible_levels` computes `L_0` and `L_1`, and `ZF.constructible_inhabited`
shows that the empty set makes `L` inhabited.
-/

fol_theorem definablePowerset_empty : ZF ⊢ ∀ e one,
    empty e → successor e one → definablePowerset e one := by
  pintro e one empty succ
  pexact definablePowerset_empty_of_definable(e, one)[empty, succ, definableSubset_empty(e)[empty]]

/-- With e = ∅ and one = {∅}, a is L₀ exactly when a = e,
and a is L₁ exactly when a = one. -/
fol_theorem initial_constructible_levels : ZF ⊢ ∀ e one, empty e → successor e one →
    (∀ a, constructibleLevel e a ↔ a = e) ∧
    ∀ a, constructibleLevel one a ↔ a = one := by
  pintro e one empty succ
  phave defEmpty : definablePowerset e one := definablePowerset_empty(e, one)[empty, succ]
  pconstructor
  · pintro a
    pconstructor
    · pintro level
      pexact constructibleLevel_zero_value(e, a)[empty, level]
    · pintro eq
      psubst eq
      pexact constructibleLevel_empty(e)[empty]
  · pintro a
    pconstructor
    · pintro level
      pexact constructibleLevel_one_value(e, one, a)[empty, succ, defEmpty, level]
    · pintro eq
      psubst eq
      pexact constructibleLevel_empty_successor(e, one)[empty, succ, defEmpty]

fol_theorem empty_constructible : ZF ⊢ ∀ e, empty e → L(e) := by
  pintro e empty
  pcases successor_exists(e) with ⟨one, succ⟩
  pexact ⟨one, one, constructibleLevel_empty_successor(e, one)[empty, succ,
      definablePowerset_empty(e, one)[empty, succ]], successor_mem_self(e, one)[succ]⟩

fol_theorem exists_constructible_empty : ZF ⊢ ∃ e, empty e ∧ L(e) := by
  pcases ZF.emptySet with ⟨e, empty⟩
  pexact ⟨e, empty, empty_constructible(e)[empty]⟩

fol_theorem constructible_inhabited : ZF ⊢ ∃ x, L(x) := by
  pcases exists_constructible_empty with ⟨e, empty, he⟩
  pexact ⟨e, he⟩

end ZF

end FOL

/-!
## Agreement at limit stages
`ZF.iUnion_subset_of_agree_below` transfers a member of one union to the other
using the second graph's value at its witnessing index.
`ZF.iUnion_eq_of_agree_below` applies this in both directions.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem iUnion_subset_of_agree_below : ZF ⊢ ∀ h k f i a b x,
    functionOn k f → (∀ j, j ∈ i → j ∈ f) →
    (∀ j u v, j ∈ i → valueAt h j u → valueAt k j v → u = v) →
    iUnion h i a → iUnion k i b → x ∈ a → x ∈ b := by
  pintro h k f i a b x ⟨_, total⟩ indices agree ha hb hx
  pcases and_left[ha(x), hx] with ⟨j, u, hj, valueH, hxu⟩
  pcases total(j)[indices(j)[hj]] with ⟨v, valueK, _⟩
  phave eq : u = v := agree(j, u, v)[hj, valueH, valueK]
  prw [eq] at hxu
  pexact and_right[hb(x), ⟨j, v, hj, valueK, hxu⟩]

/-- Two unions of levels are equal if their graphs give the same value at every earlier index. -/
fol_theorem iUnion_eq_of_agree_below : ZF ⊢ ∀ h k d f i a b,
    functionOn h d → functionOn k f → (∀ j, j ∈ i → j ∈ d ∧ j ∈ f) →
    (∀ j u v, j ∈ i → valueAt h j u → valueAt k j v → u = v) →
    iUnion h i a → iUnion k i b → a = b := by
  pintro h k d f i a b hfun kfun indices agree ha hb
  papply ZF.extensionality(a, b)
  pintro x
  pconstructor
  · pintro hx
    phave inF : ∀ j, j ∈ i → j ∈ f
    · pintro j hj
      pexact and_right[indices(j)[hj]]
    pexact iUnion_subset_of_agree_below(h, k, f, i, a, b, x)[kfun, inF, agree, ha, hb, hx]
  · pintro hx
    phave inD : ∀ j, j ∈ i → j ∈ d
    · pintro j hj
      pexact and_left[indices(j)[hj]]
    phave agreeK : ∀ j v u, j ∈ i → valueAt k j v → valueAt h j u → v = u
    · pintro j v u hj valueK valueH
      pexact eq_symm[agree(j, u, v)[hj, valueH, valueK]]
    pexact iUnion_subset_of_agree_below(k, h, d, i, b, a, x)[hfun, inD, agreeK, hb, ha, hx]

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
    levelSequence h d → levelSequence k f → i ∈ d → i ∈ f → ordinal i →
    (∀ j, j ∈ i → j ∈ d ∧ j ∈ f) →
    (∀ j u v, j ∈ i → valueAt h j u → valueAt k j v → u = v) →
    valueAt h i a → valueAt k i b → a = b := by
  pintro h k d f i a b ⟨hfun, hlevels⟩ ⟨kfun, klevels⟩ hid hif hi hbelow hagree ha hb
  pcases hlevels(i, a)[hid, ha] with ⟨hzero, hstep, hlimit⟩
  pcases klevels(i, b)[hif, hb] with ⟨kzero, kstep, klimit⟩
  pcontradiction
  pintro hne
  phave hinhabited : ∃ x, x ∈ i
  · pcontradiction
    pintro hnotInhabited
    phave hempty : empty i
    · pintro x hx
      pexact hnotInhabited[⟨x, hx⟩]
    pexact hne[eq_of_empty(a, b)[hzero[hempty], kzero[hempty]]]
  phave hnotSucc : ¬ ∃ j, successor j i
  · pintro ⟨j, hji⟩
    phave hj : j ∈ i := successor_mem_self(j, i)[hji]
    pcases hbelow(j)[hj] with ⟨hjd, hjf⟩
    pcases and_right[hfun](j)[hjd] with ⟨u, hu, _⟩
    pcases and_right[kfun](j)[hjf] with ⟨v, hv, _⟩
    phave huv : u = v := hagree(j, u, v)[hj, hu, hv]
    phave hdef : definablePowerset u a := hstep(j, u)[hji, hu]
    phave kdef : definablePowerset v b := kstep(j, v)[hji, hv]
    prw [← huv] at kdef
    pexact hne[definablePowerset_unique(u, a, b)[hdef, kdef]]
  phave hiLimit : limitOrdinal i := ⟨hi, hinhabited, hnotSucc⟩
  pexact hne[iUnion_eq_of_agree_below(h, k, d, f, i, a, b)[hfun, kfun, hbelow, hagree,
      hlimit[hiLimit], klimit[hiLimit]]]

/-! ## Agreement of constructible level sequences -/

/-- Two level sequences give equal values throughout the intersection of their ordinal domains. -/
fol_theorem levelSequence_agree : ZF ⊢ ∀ h k d f, ordinal d → ordinal f →
    levelSequence h d → levelSequence k f →
    ∀ i, i ∈ d → i ∈ f → ∀ a b, valueAt h i a → valueAt k i b → a = b := by
  pintro h k d f hd hf seqH seqK i hi
  pinduction i using ordinal_induction(d)
  · pexact hd
  · pintro i idom previous ifdom a b ha hb
    phave below : ∀ j, j ∈ i → j ∈ d ∧ j ∈ f
    · pintro j hj
      pexact ⟨mem_of_mem_of_ordinal(d, i, j)[hd, idom, hj],
          mem_of_mem_of_ordinal(f, i, j)[hf, ifdom, hj]⟩
    phave agree : ∀ j u v, j ∈ i → valueAt h j u → valueAt k j v → u = v
    · pintro j u v hj hu hv
      pexact previous(j)[hj, and_right[below(j)[hj]]](u, v)[hu, hv]
    pexact levelSequence_value_eq_of_agree_below(h, k, d, f, i, a, b)[seqH, seqK, idom, ifdom,
        ordinal_of_mem(d, i)[hd, idom], below, agree, ha, hb]
  · pexact hi

fol_theorem levelSequence_subset : ZF ⊢ ∀ h k d f, ordinal d → ordinal f →
    levelSequence h d → levelSequence k f → (∀ i, i ∈ d → i ∈ f) →
    ∀ p, p ∈ h → p ∈ k := by
  pintro h k d f hd hf seqH seqK incl
  papply graph_subset_of_values(h, k, d)
  · pexact and_left[seqH]
  · pintro i a hi ha
    phave hj : i ∈ f := incl(i)[hi]
    pcases and_right[and_left[seqK]](i)[hj] with ⟨b, hb, _⟩
    phave eq : a = b :=
        levelSequence_agree(h, k, d, f)[hd, hf, seqH, seqK](i)[hi, hj](a, b)[ha, hb]
    psubst eq
    pexact hb

fol_theorem levelSequence_unique : ZF ⊢ ∀ h k d, ordinal d →
    levelSequence h d → levelSequence k d → h = k := by
  pintro h k d hd seqH seqK
  papply ZF.extensionality(h, k)
  pintro p
  pconstructor
  · phave sub : ∀ q, q ∈ h → q ∈ k
    · papply levelSequence_subset(h, k, d, d)[hd, hd, seqH, seqK]
      pintro i hi
      pexact hi
    pexact sub(p)
  · phave sub : ∀ q, q ∈ k → q ∈ h
    · papply levelSequence_subset(k, h, d, d)[hd, hd, seqK, seqH]
      pintro i hi
      pexact hi
    pexact sub(p)

/-- At every ordinal there is at most one set satisfying the definition of its level. -/
fol_theorem constructibleLevel_unique : ZF ⊢ ∀ i a b, constructibleLevel i a →
    constructibleLevel i b → a = b := by
  pintro i a b ⟨oi, d, h, sd, seqH, ha⟩ ⟨_, f, k, sf, seqK, hb⟩
  phave agree : ∀ j, j ∈ d → j ∈ f → ∀ u v, valueAt h j u → valueAt k j v → u = v :=
      levelSequence_agree(h, k, d, f)[ordinal_successor(i, d)[oi, sd],
        ordinal_successor(i, f)[oi, sf], seqH, seqK]
  pexact agree(i)[successor_mem_self(i, d)[sd], successor_mem_self(i, f)[sf]](a, b)[ha, hb]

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

fol_theorem iUnion_of_valueAt_iff_below : ZF ⊢ ∀ h k i b,
    (∀ j a, j ∈ i → (valueAt h j a ↔ valueAt k j a)) →
    iUnion h i b → iUnion k i b := by
  pintro h k i b values hu x
  pconstructor
  · pintro hx
    pcases and_left[hu(x), hx] with ⟨j, a, hj, ha, hxa⟩
    pexact ⟨j, a, hj, and_left[values(j, a)[hj], ha], hxa⟩
  · pintro ⟨j, a, hj, ha, hxa⟩
    pexact and_right[hu(x), ⟨j, a, hj, and_right[values(j, a)[hj], ha], hxa⟩]

/-- Restrict a level sequence to a transitive subdomain, preserving its values there. -/
fol_theorem levelSequence_restrict : ZF ⊢ ∀ h d f,
    levelSequence h d → transitive f → (∀ x, x ∈ f → x ∈ d) →
    ∃ k, levelSequence k f ∧ ∀ x a, valueAt k x a ↔ x ∈ f ∧ valueAt h x a := by
  pintro h d f ⟨hfun, stages⟩ trans subset
  pcases functionOn_restrict(h, d, f)[hfun, subset] with ⟨k, kfun, values⟩
  pexists k
  pconstructor
  · pconstructor
    · pexact kfun
    pintro i b hi hkb
    phave hhb : valueAt h i b := and_right[and_left[values(i, b), hkb]]
    pcases stages(i, b)[subset(i)[hi], hhb] with ⟨zero, next, limit⟩
    pconstructor
    · pexact zero
    pconstructor
    · pintro j a succ hka
      pexact next(j, a)[succ, and_right[and_left[values(j, a), hka]]]
    · pintro hlimit
      papply iUnion_of_valueAt_iff_below(h, k, i, b)
      · pintro j a hj
        pconstructor
        · pintro hha
          pexact and_right[values(j, a), ⟨trans(i, j)[hi, hj], hha⟩]
        · pintro hka
          pexact and_right[and_left[values(j, a), hka]]
      · pexact limit[hlimit]
  · pexact values

end ZF

end FOL

/-!
## Extending constructible level sequences
- `ZF.levelSequence_append` extends a sequence on an ordinal to its successor when
  the new value satisfies the recursion clauses.
- `ZF.iUnion_exists` uses replacement and union to collect the elements of all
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
    (∀ j a, j ∈ i → (valueAt h j a ↔ valueAt k j a)) →
    (empty i → empty b) ∧
      (∀ j a, successor j i → valueAt h j a → definablePowerset a b) ∧
      (limitOrdinal i → iUnion h i b) →
    (empty i → empty b) ∧
      (∀ j a, successor j i → valueAt k j a → definablePowerset a b) ∧
      (limitOrdinal i → iUnion k i b) := by
  pintro h k i b agree ⟨zero, next, limit⟩
  pconstructor
  · pexact zero
  pconstructor
  · pintro j a succ ha
    pexact next(j, a)[succ, and_right[agree(j, a)[successor_mem_self(j, i)[succ]], ha]]
  · pintro hl
    pexact iUnion_of_valueAt_iff_below(h, k, i, b)[agree, limit[hl]]

fol_theorem levelSequence_append : ZF ⊢ ∀ h d f b, ordinal d → levelSequence h d →
    successor d f →
    (empty d → empty b) ∧
      (∀ j a, successor j d → valueAt h j a → definablePowerset a b) ∧
      (limitOrdinal d → iUnion h d b) →
    ∃ k, levelSequence k f ∧ valueAt k d b := by
  pintro h d f b hd ⟨graph, stages⟩ succ newRules
  pcases functionOn_append(h, d, f, b)[graph, not_mem_self(d), succ]
    with ⟨k, kgraph, values, last⟩
  phave agrees : ∀ j a, j ∈ d → (valueAt h j a ↔ valueAt k j a)
  · pintro j a hj
    phave swapped := values(j, a)[hj]
    pexact ⟨and_right[swapped], and_left[swapped]⟩
  pexists k
  pconstructor
  · pconstructor
    · pexact kgraph
    pintro i a hi ha
    pcases and_left[succ(i), hi] with hid | eq
    · papply level_rules_of_agree_below(h, k, i, a)
      · pintro j v hj
        pexact agrees(j, v)[and_left[hd](i, j)[hid, hj]]
      · pexact stages(i, a)[hid, and_left[values(i, a)[hid], ha]]
    · phave eqval : a = b
      · papply valueAt_unique(k, f, i, a, b)[kgraph, hi, ha]
        psubst eq
        pexact last
      psubst eq
      psubst eqval
      pexact level_rules_of_agree_below(h, k, d, b)[agrees, newRules]
  · pexact last

/-! ## Constructible levels at limit ordinals -/

/-- A sequence of levels indexed below a limit ordinal supplies a level at that ordinal. -/
fol_theorem constructibleLevel_limit_of_sequence : ZF ⊢ ∀ d h,
    limitOrdinal d → levelSequence h d → ∃ b, constructibleLevel d b := by
  pintro d h ⟨ord, inhabited, noPredecessor⟩ seq
  pcases iUnion_exists(h, d)[and_left[seq]] with ⟨b, union⟩
  pcases successor_exists(d) with ⟨f, succ⟩
  phave extended : ∃ k, levelSequence k f ∧ valueAt k d b
  · papply levelSequence_append(h, d, f, b)[ord, seq, succ]
    pconstructor
    · pintro empty
      pcases inhabited with ⟨x, hx⟩
      pexact false_elim[empty(x)[hx]]
    pconstructor
    · pintro j a predecessor val
      pexact false_elim[noPredecessor[⟨j, predecessor⟩]]
    · pintro hl
      pexact union
  pcases extended with ⟨k, kseq, value⟩
  pexact ⟨b, ord, f, k, succ, kseq, value⟩

/-! ## Successor levels of the constructible hierarchy -/

fol_theorem constructibleLevel_successor : ZF ⊢ ∀ alpha d a b, successor alpha d →
    constructibleLevel alpha a → definablePowerset a b → constructibleLevel d b := by
  pintro alpha d a b succ ⟨ord, t, h, st, seq, ha⟩ defAB
  phave eqdom : d = t := successor_unique(alpha, d, t)[succ, st]
  phave od : ordinal d := ordinal_successor(alpha, d)[ord, succ]
  pcases successor_exists(d) with ⟨f, sf⟩
  phave extended : ∃ k, levelSequence k f ∧ valueAt k d b
  · papply levelSequence_append(h, d, f, b)[od]
    · psubst eqdom
      pexact seq
    · pexact sf
    pconstructor
    · pintro empty
      pexact false_elim[empty(alpha)[successor_mem_self(alpha, d)[succ]]]
    pconstructor
    · pintro j v sj hv
      phave eqIndex : alpha = j := successor_inj(alpha, j, d)[succ, sj]
      prw [← eqIndex] at hv
      phave eqValue : v = a :=
          valueAt_unique(h, t, alpha, v, a)[and_left[seq], successor_mem_self(alpha, t)[st], hv, ha]
      psubst eqValue
      pexact defAB
    · pintro hl
      pexact false_elim[successor_not_limitOrdinal(alpha, d)[succ, hl]]
  pcases extended with ⟨k, seqK, hb⟩
  pexact ⟨od, f, k, sf, seqK, hb⟩

fol_theorem exists_level_successor : ZF ⊢ ∀ alpha d a, successor alpha d →
    constructibleLevel alpha a → ∃ b, constructibleLevel d b ∧ definablePowerset a b := by
  pintro alpha d a succ level
  pcases exists_definablePowerset(a) with ⟨b, defAB⟩
  pexact ⟨b, constructibleLevel_successor(alpha, d, a, b)[succ, level, defAB], defAB⟩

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

fol_theorem constructibleLevel_of_valueAt : ZF ⊢ ∀ h d i a, ordinal d →
    levelSequence h d → i ∈ d → valueAt h i a → constructibleLevel i a := by
  pintro h d i a hd seq hi ha
  phave oi : ordinal i := ordinal_of_mem(d, i)[hd, hi]
  pcases successor_exists(i) with ⟨f, succ⟩
  phave restricted : ∃ k, levelSequence k f ∧
      ∀ x v, valueAt k x v ↔ x ∈ f ∧ valueAt h x v
  · papply levelSequence_restrict(h, d, f)[seq, and_left[ordinal_successor(i, f)[oi, succ]]]
    pintro x hx
    pcases and_left[succ(x), hx] with hxi | eq
    · pexact mem_of_mem_of_ordinal(d, i, x)[hd, hi, hxi]
    · psubst eq
      pexact hi
  pcases restricted with ⟨k, seqK, values⟩
  pexact ⟨oi, f, k, succ, seqK, and_right[values(i, a), ⟨successor_mem_self(i, f)[succ], ha⟩]⟩

/-- If a level at alpha has a witness, every smaller ordinal has a unique level. -/
fol_theorem exists_unique_level_below : ZF ⊢ ∀ alpha a i, constructibleLevel alpha a →
    i ∈ alpha → ∃ b, constructibleLevel i b ∧ ∀ c, constructibleLevel i c → c = b := by
  pintro alpha a i ⟨oa, d, h, sd, seq, _⟩ hi
  phave idom : i ∈ d := and_right[sd(i), or_left[hi]]
  pcases and_right[and_left[seq]](i)[idom] with ⟨b, hb, _⟩
  phave earlier : constructibleLevel i b := constructibleLevel_of_valueAt(h, d, i, b)[
      ordinal_successor(alpha, d)[oa, sd], seq, idom, hb]
  pexists b
  pconstructor
  · pexact earlier
  · pintro c hc
    pexact constructibleLevel_unique(i, c, b)[hc, earlier]

/-! ## Collecting constructible levels -/

/-- If each index in d has a constructible level, replacement collects their ordered pairs. -/
fol_theorem collect_constructible_levels : ZF ⊢ ∀ d,
    (∀ i, i ∈ d → ∃ a, constructibleLevel i a) →
    ∃ h, functionOn h d ∧
      ∀ i a, i ∈ d → (valueAt h i a ↔ constructibleLevel i a) := by
  pintro d levels
  phave collection : ∃ h, functionOn h d ∧
      ∀ i a, valueAt h i a ↔ constructibleLevel i a ∧ i ∈ d
  · papply (functionGraph_exists (fun i a => (constructibleLevel i a)))(d)
    pintro i hi
    pcases levels(i)[hi] with ⟨a, ha⟩
    pexists a
    pconstructor
    · pexact ha
    · pintro b hb
      pexact constructibleLevel_unique(i, b, a)[hb, ha]
  pcases collection with ⟨h, graph, values⟩
  pexists h
  pconstructor
  · pexact graph
  · pintro i a hi
    pconstructor
    · pintro value
      pexact and_left[and_left[values(i, a), value]]
    · pintro ha
      pexact and_right[values(i, a), ⟨ha, hi⟩]

/-! ## Recognizing a constructible level sequence -/

/-- A graph giving exactly the constructible levels on an ordinal satisfies the level recursion. -/
fol_theorem levelSequence_of_constructible_values : ZF ⊢ ∀ h d, ordinal d →
    functionOn h d →
    (∀ i a, i ∈ d → (valueAt h i a ↔ constructibleLevel i a)) →
    levelSequence h d := by
  pintro h d hd graph levels
  pconstructor
  · pexact graph
  pintro i b hi hb
  pcases and_left[levels(i, b)[hi], hb] with ⟨oi, f, g, succ, seq, entry⟩
  phave ofdom : ordinal f := ordinal_successor(i, f)[oi, succ]
  phave agrees : ∀ j a, j ∈ i → (valueAt g j a ↔ valueAt h j a)
  · pintro j a hj
    phave hjd : j ∈ d := mem_of_mem_of_ordinal(d, i, j)[hd, hi, hj]
    phave hjf : j ∈ f := and_right[succ(j), or_left[hj]]
    phave witnessValue : ∀ c, valueAt g j c → constructibleLevel j c
    · pintro c hc
      pexact constructibleLevel_of_valueAt(g, f, j, c)[ofdom, seq, hjf, hc]
    pconstructor
    · pintro ha
      pexact and_right[levels(j, a)[hjd], witnessValue(a)[ha]]
    · pintro ha
      phave levelA : constructibleLevel j a := and_left[levels(j, a)[hjd], ha]
      pcases and_right[and_left[seq]](j)[hjf] with ⟨c, hc, _⟩
      phave eq : a = c := constructibleLevel_unique(j, a, c)[levelA, witnessValue(c)[hc]]
      psubst eq
      pexact hc
  pexact level_rules_of_agree_below(g, h, i, b)[agrees,
      and_right[seq](i, b)[successor_mem_self(i, f)[succ], entry]]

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

fol_theorem exists_level_limit : ZF ⊢ ∀ d, limitOrdinal d →
    (∀ i, i ∈ d → ∃ a, constructibleLevel i a) → ∃ b, constructibleLevel d b := by
  pintro d limit earlier
  pcases collect_constructible_levels(d)[earlier] with ⟨h, graph, values⟩
  pexact constructibleLevel_limit_of_sequence(d, h)[limit,
      levelSequence_of_constructible_values(h, d)[and_left[limit], graph, values]]

fol_theorem exists_level : ZF ⊢ ∀ i, ordinal i → ∃ a, constructibleLevel i a := by
  pintro i oi
  pinduction i using ordinal_induction_cases
  · pintro e empty
    pexact ⟨e, constructibleLevel_empty(e)[empty]⟩
  · pintro j i ord succ ⟨a, ha⟩
    pcases exists_level_successor(j, i, a)[succ, ha] with ⟨b, hb, _⟩
    pexact ⟨b, hb⟩
  · pexact exists_level_limit
  · pexact oi

/-- ZF proves that for each ordinal exactly one set satisfies the constructible level formula. -/
fol_theorem exists_unique_level : ZF ⊢ ∀ alpha, ordinal alpha →
    ∃ a, constructibleLevel alpha a ∧ ∀ b, constructibleLevel alpha b → b = a := by
  pintro alpha ord
  pcases exists_level(alpha)[ord] with ⟨a, ha⟩
  pexists a
  pconstructor
  · pexact ha
  · pintro b hb
    pexact constructibleLevel_unique(alpha, b, a)[hb, ha]

/-! ## Constructibility of the levels -/

fol_theorem constructible_of_definableSubset : ZF ⊢ ∀ i a b, constructibleLevel i a →
    definableSubset a b → L(b) := by
  pintro i a b level subset
  pcases successor_exists(i) with ⟨j, succ⟩
  pcases exists_level_successor(i, j, a)[succ, level] with ⟨d, hd, defAD⟩
  pexact ⟨j, d, hd, and_right[defAD(b), subset]⟩

fol_theorem constructibleLevel_constructible : ZF ⊢ ∀ i a, constructibleLevel i a → L(a) := by
  pintro i a level
  pexact constructible_of_definableSubset(i, a, a)[level, definableSubset_self(a)]

fol_theorem exists_constructible_level : ZF ⊢ ∀ i, ordinal i →
    ∃ a, constructibleLevel i a ∧ L(a) := by
  pintro i ord
  pcases exists_level(i)[ord] with ⟨a, ha⟩
  pexact ⟨a, ha, constructibleLevel_constructible(i, a)[ha]⟩

/-! ## Equations for successor and limit levels -/

fol_theorem definablePowerset_of_successor_levels : ZF ⊢ ∀ i j a b, successor i j →
    constructibleLevel i a → constructibleLevel j b → definablePowerset a b := by
  pintro i j a b succ ha hb
  pcases exists_level_successor(i, j, a)[succ, ha] with ⟨c, hc, defAC⟩
  psubst constructibleLevel_unique(j, b, c)[hb, hc]
  pexact defAC

fol_theorem mem_limit_level_iff : ZF ⊢ ∀ i a, limitOrdinal i → constructibleLevel i a →
    ∀ x, x ∈ a ↔ ∃ j b, j ∈ i ∧ constructibleLevel j b ∧ x ∈ b := by
  pintro i a lim ha
  pcases successor_exists(i) with ⟨d, succ⟩
  phave od : ordinal d := ordinal_successor(i, d)[and_left[lim], succ]
  phave collected : ∃ h, functionOn h d ∧
      ∀ j b, j ∈ d → (valueAt h j b ↔ constructibleLevel j b)
  · papply collect_constructible_levels(d)
    pintro j hj
    pexact exists_level(j)[ordinal_of_mem(d, j)[od, hj]]
  pcases collected with ⟨h, graph, values⟩
  phave seq : levelSequence h d := levelSequence_of_constructible_values(h, d)[od, graph, values]
  phave hi : i ∈ d := successor_mem_self(i, d)[succ]
  phave rules := and_right[seq](i, a)[hi, and_right[values(i, a)[hi], ha]]
  phave union : iUnion h i a := and_right[and_right[rules], lim]
  pintro x
  pconstructor
  · pintro hx
    pcases and_left[union(x), hx] with ⟨j, b, hj, hb, hxb⟩
    phave hjd : j ∈ d := and_right[succ(j), or_left[hj]]
    pexact ⟨j, b, hj, and_left[values(j, b)[hjd], hb], hxb⟩
  · pintro ⟨j, b, hj, hb, hxb⟩
    phave hjd : j ∈ d := and_right[succ(j), or_left[hj]]
    pexact and_right[union(x), ⟨j, b, hj, and_right[values(j, b)[hjd], hb], hxb⟩]

end ZF

end FOL

namespace FOL

namespace ZF

open SetTheory

/-!
## Transitivity of the constructible universe
`ZF.transitive_L` shows that `L` is transitive.
-/

/-- Every member of a constructible set belongs to some constructible level. -/
fol_theorem transitive_L : ZF ⊢ ∀ a x, L(a) → x ∈ a → L(x) := by
  pintro a x ⟨alpha, b, level, hab⟩ hx
  pcases level with ⟨oa, d, h, succ, seq, value⟩
  phave od : ordinal d := ordinal_successor(alpha, d)[oa, succ]
  phave closed : ∀ i, i ∈ d → ∀ b a x, valueAt h i b → a ∈ b → x ∈ a → L(x)
  · pintro i hi
    pinduction i using ordinal_induction(d)
    · pexact od
    · pintro i hi previous c u v hc huc hvu
      pcases and_right[seq](i, c)[hi, hc] with ⟨zero, step, limit⟩
      pcontradiction
      pintro notConstructible
      phave inhabited : ∃ j, j ∈ i
      · pcontradiction
        pintro notInhabited
        phave empty : empty i
        · pintro j hj
          pexact notInhabited[⟨j, hj⟩]
        phave emptyLevel : empty c := zero[empty]
        pexact emptyLevel(u)[huc]
      phave notSucc : ¬ ∃ j, successor j i
      · pintro ⟨j, ji⟩
        phave jd : j ∈ d := mem_of_mem_of_ordinal(d, i, j)[od, hi, successor_mem_self(j, i)[ji]]
        pcases and_right[and_left[seq]](j)[jd] with ⟨s, hs, _⟩
        phave powers : definablePowerset s c := step(j, s)[ji, hs]
        pexact notConstructible[⟨j, s,
            constructibleLevel_of_valueAt(h, d, j, s)[od, seq, jd, hs],
            definableSubset_sub(s, u, v)[and_left[powers(u), huc], hvu]⟩]
      phave union : iUnion h i c := limit[⟨ordinal_of_mem(d, i)[od, hi], inhabited, notSucc⟩]
      pcases and_left[union(u), huc] with ⟨j, s, hj, hs, hus⟩
      pexact notConstructible[previous(j)[hj](s, u, v)[hs, hus, hvu]]
    · pexact hi
  pexact closed(alpha)[successor_mem_self(alpha, d)[succ]](b, a, x)[value, hab, hx]

/-!
## The constructible levels are transitive and increasing
`ZF.level_transitive_and_contains_earlier` shows that each level `L_α` is transitive and
contains every earlier level.
-/

fol_theorem mem_definablePowerset_of_mem : ZF ⊢ ∀ a b x, transitive a →
    definablePowerset a b → x ∈ a → x ∈ b := by
  pintro a b x trans defAB hx
  pexact and_right[defAB(x), definableSubset_of_mem_transitive(a, x)[trans, hx]]

fol_theorem transitive_definablePowerset : ZF ⊢ ∀ a b, transitive a →
    definablePowerset a b → transitive b := by
  pintro a b trans defAB x y hx hy
  pexact mem_definablePowerset_of_mem(a, b, y)[trans, defAB,
      definableSubset_sub(a, x, y)[and_left[defAB(x), hx], hy]]

fol_theorem constructibleLevel_transitive_mono : ZF ⊢ ∀ i, ordinal i →
    ∀ b, constructibleLevel i b → transitive b ∧
      ∀ j a, j ∈ i → constructibleLevel j a → ∀ x, x ∈ a → x ∈ b := by
  pintro i oi
  pinduction i using ordinal_induction_cases
  · pintro e empty b level
    phave eq : b = e := constructibleLevel_zero_value(e, b)[empty, level]
    pconstructor
    · psubst eq
      pintro x y hx hy
      pexact false_elim[empty(x)[hx]]
    · pintro j a hj ha x hx
      pexact false_elim[empty(j)[hj]]
  · pintro k i ok succ earlier b hb
    pcases exists_level(k)[ok] with ⟨c, hc⟩
    pcases earlier(c)[hc] with ⟨trans, mono⟩
    phave defCB : definablePowerset c b :=
        definablePowerset_of_successor_levels(k, i, c, b)[succ, hc, hb]
    pconstructor
    · pexact transitive_definablePowerset(c, b)[trans, defCB]
    · pintro j a hj ha x hx
      papply mem_definablePowerset_of_mem(c, b, x)[trans, defCB]
      pcases and_left[succ(j), hj] with hjk | eq
      · pexact mono(j, a)[hjk, ha](x)[hx]
      · prw [eq] at ha
        phave ac : c = a := constructibleLevel_unique(k, c, a)[hc, ha]
        psubst ac
        pexact hx
  · pintro i lim earlier b hb
    phave members : ∀ x, x ∈ b ↔ ∃ j a, j ∈ i ∧ constructibleLevel j a ∧ x ∈ a :=
        mem_limit_level_iff(i, b)[lim, hb]
    pconstructor
    · pintro x y hx hy
      pcases and_left[members(x), hx] with ⟨j, a, hj, ha, hxa⟩
      phave trans : transitive a := and_left[earlier(j)[hj](a)[ha]]
      pexact and_right[members(y), ⟨j, a, hj, ha, trans(x, y)[hxa, hy]⟩]
    · pintro j a hj ha x hx
      pexact and_right[members(x), ⟨j, a, hj, ha, hx⟩]
  · pexact oi

fol_theorem level_transitive_and_contains_earlier : ZF ⊢ ∀ i b, constructibleLevel i b →
    transitive b ∧ ∀ j a, j ∈ i → constructibleLevel j a → ∀ x, x ∈ a → x ∈ b := by
  pintro i b hb
  pexact constructibleLevel_transitive_mono(i)[and_left[hb]](b)[hb]

/-! ## A common level for two constructible parameters -/

fol_theorem common_constructible_level : ZF ⊢ ∀ x y, L(x) → L(y) →
    ∃ i b, constructibleLevel i b ∧ x ∈ b ∧ y ∈ b := by
  pintro x y ⟨j, a, ha, hxa⟩ ⟨k, c, hc, hyc⟩
  pcases ordinals_common_bound(j, k)[and_left[ha], and_left[hc]] with ⟨i, oi, hj, hk⟩
  pcases exists_level(i)[oi] with ⟨b, hb⟩
  pcases level_transitive_and_contains_earlier(i, b)[hb] with ⟨_, contains⟩
  pexact ⟨i, b, hb, contains(j, a)[hj, ha](x)[hxa], contains(k, c)[hk, hc](y)[hyc]⟩

end ZF

end FOL

/-!
## Constructible ranks and covering levels
- `SetTheory.constructibleRank` and `ZF.exists_unique_constructibleRank` assign each
  constructible set the least ordinal whose level contains it.
- `ZF.exists_level_covering` covers any set of constructible elements by a single level.
-/

namespace FOL

namespace SetTheory

/-- `constructibleRank(x, i)` says that `i` is the least ordinal stage whose constructible level
`L_i` contains `x`. -/
fol_def constructibleRank over SetTheory : formula of 2 := fun x i =>
  (∃ b, constructibleLevel i b ∧ x ∈ b) ∧
    ∀ j, j ∈ i → ¬ ∃ c, constructibleLevel j c ∧ x ∈ c

end SetTheory

namespace ZF

open SetTheory

/-- Each constructible set has a unique constructible rank. -/
fol_theorem exists_unique_constructibleRank : ZF ⊢ ∀ x, L(x) →
    ∃ i, constructibleRank(x, i) ∧ ∀ j, constructibleRank(x, j) → j = i := by
  pintro x ⟨alpha, a, ha, hxa⟩
  phave minimal : ∃ i, ordinal i ∧ (∃ b, constructibleLevel i b ∧ x ∈ b) ∧
      ∀ j, j ∈ i → ¬ ∃ c, constructibleLevel j c ∧ x ∈ c
  · papply (exists_least_ordinal (fun i => ∃ b, constructibleLevel i b ∧ x ∈ b))
    pexact ⟨alpha, and_left[ha], a, ha, hxa⟩
  pcases minimal with ⟨i, oi, atI, least⟩
  pexists i
  pconstructor
  · pexact ⟨atI, least⟩
  · pintro j ⟨atJ, beforeJ⟩
    phave oj : ordinal j
    · pcases atJ with ⟨c, hc, _⟩
      pexact and_left[hc]
    pcases ordinal_trichotomy(j, i)[oj, oi] with hji | eq | hij
    · pexact false_elim[least(j)[hji, atJ]]
    · pexact eq
    · pexact false_elim[beforeJ(i)[hij, atI]]

/-- A set of constructible elements is contained in a single constructible level. -/
fol_theorem exists_level_covering : ZF ⊢ ∀ s, (∀ x, x ∈ s → L(x)) →
    ∃ i b, constructibleLevel i b ∧ ∀ x, x ∈ s → x ∈ b := by
  pintro s hs
  phave stages : ∃ r, ∀ j, j ∈ r ↔ ∃ x, x ∈ s ∧ constructibleRank(x, j)
  · papply (ZF.replacement (fun domain x j => constructibleRank(x, j)))(s)
    pintro x hx
    pexact exists_unique_constructibleRank(x)[hs(x)[hx]]
  pcases stages with ⟨r, hr⟩
  phave ordinals : ∀ j, j ∈ r → ordinal j
  · pintro j hj
    pcases and_left[hr(j), hj] with ⟨x, _, ⟨a, ha, _⟩, _⟩
    pexact and_left[ha]
  pcases ZF.unionSet(r) with ⟨d, union⟩
  phave od : ordinal d := ordinal_sUnion(r, d)[ordinals, union]
  pcases successor_exists(d) with ⟨i, succ⟩
  phave oi : ordinal i := ordinal_successor(d, i)[od, succ]
  phave bound : ∀ j, j ∈ r → j ∈ i
  · pintro j hj
    phave compare : j = d ∨ j ∈ d
    · papply ordinal_eq_or_mem_of_subset(j, d)[ordinals(j)[hj], od]
      pintro k hk
      pexact and_right[union(k), ⟨j, hj, hk⟩]
    pcases compare with eq | h
    · pexact and_right[succ(j), or_right[eq]]
    · pexact and_right[succ(j), or_left[h]]
  pcases exists_level(i)[oi] with ⟨b, hb⟩
  pcases level_transitive_and_contains_earlier(i, b)[hb] with ⟨_, contains⟩
  pexists i, b
  pconstructor
  · pexact hb
  · pintro x hx
    pcases exists_unique_constructibleRank(x)[hs(x)[hx]] with ⟨j, rank, _⟩
    phave hj : j ∈ i := bound(j)[and_right[hr(j), ⟨x, hx, rank⟩]]
    pcases rank with ⟨⟨a, ha, hxa⟩, _⟩
    pexact contains(j, a)[hj, ha](x)[hxa]

end ZF

end FOL

/-!
## Pairing in limit levels
`ZF.orderedPair_mem_limit_level` shows that a limit level contains the ordered pair of any two
of its elements.
-/

namespace FOL.ZF

open SetTheory

/-- A limit level contains the unordered pair of any two of its elements. -/
fol_theorem unorderedPair_mem_limit_level : ZF ⊢ ∀ d a x y p, limitOrdinal d →
    constructibleLevel d a → x ∈ a → y ∈ a → unorderedPair x y p → p ∈ a := by
  pintro d a x y p limit level hx hy pair
  phave levels : ∀ u, u ∈ a ↔ ∃ i b, i ∈ d ∧ constructibleLevel i b ∧ u ∈ b :=
      mem_limit_level_iff(d, a)[limit, level]
  pcases and_left[levels(x), hx] with ⟨i, b, hi, hb, hxb⟩
  pcases and_left[levels(y), hy] with ⟨j, c, hj, hc, hyc⟩
  phave od : ordinal d := and_left[limit]
  phave compare : i ∈ j ∨ i = j ∨ j ∈ i :=
      ordinal_trichotomy(i, j)[ordinal_of_mem(d, i)[od, hi], ordinal_of_mem(d, j)[od, hj]]
  phave upward : ∀ j c i b u, constructibleLevel j c → i ∈ j →
      constructibleLevel i b → u ∈ b → u ∈ c
  · pintro j c i b u hc hi hb hu
    pexact and_right[level_transitive_and_contains_earlier(j, c)[hc]](i, b)[hi, hb](u)[hu]
  phave common : ∃ k t, k ∈ d ∧ constructibleLevel k t ∧ x ∈ t ∧ y ∈ t
  · pcases compare with hij | eq | hji
    · pexact ⟨j, c, hj, hc, upward(j, c, i, b, x)[hc, hij, hb, hxb], hyc⟩
    · prw [← eq] at hc
      phave sameLevel : c = b := constructibleLevel_unique(i, c, b)[hc, hb]
      prw [sameLevel] at hyc
      pexact ⟨i, b, hi, hb, hxb, hyc⟩
    · pexact ⟨i, b, hi, hb, hxb, upward(i, b, j, c, y)[hb, hji, hc, hyc]⟩
  pcases common with ⟨k, t, hk, ht, hxt, hyt⟩
  pcases successor_exists(k) with ⟨s, succ⟩
  pcases exists_level_successor(k, s, t)[succ, ht] with ⟨u, hu, powers⟩
  phave hs : s ∈ d := successor_mem_of_mem_limitOrdinal(d, k, s)[limit, hk, succ]
  pexact and_right[levels(p), ⟨s, u, hs, hu,
      and_right[powers(p), definableSubset_pair(t, x, y, p)[hxt, hyt, pair]]⟩]

/-- A limit level contains the Kuratowski ordered pair of any two of its elements. -/
fol_theorem orderedPair_mem_limit_level : ZF ⊢ ∀ d a x y p, limitOrdinal d →
    constructibleLevel d a → x ∈ a → y ∈ a → orderedPair x y p → p ∈ a := by
  pintro d a x y p limit level hx hy ⟨s, t, singleton, pairXY, pairST⟩
  phave hs : s ∈ a :=
      unorderedPair_mem_limit_level(d, a, x, x, s)[limit, level, hx, hx, singleton]
  phave ht : t ∈ a := unorderedPair_mem_limit_level(d, a, x, y, t)[limit, level, hx, hy, pairXY]
  pexact unorderedPair_mem_limit_level(d, a, s, t, p)[limit, level, hs, ht, pairST]

end FOL.ZF

/-!
## An inductive set in the constructible hierarchy
`ZF.exists_constructible_inductiveSet` builds an inductive set inside `L`.
-/

namespace FOL.ZF

open SetTheory

fol_theorem inductiveSet_of_limit_level : ZF ⊢ ∀ w a, limitOrdinal w → inductiveSet w →
    constructibleLevel w a → inductiveSet a := by
  pintro w a limit ⟨⟨e, hew, empty⟩, next⟩ level
  phave levels : ∀ x, x ∈ a ↔ ∃ i b, i ∈ w ∧ constructibleLevel i b ∧ x ∈ b :=
      mem_limit_level_iff(w, a)[limit, level]
  pconstructor
  · pcases next(e)[hew] with ⟨one, below, succ⟩
    phave levelOne : constructibleLevel one one := constructibleLevel_empty_successor(e, one)[
        empty, succ, definablePowerset_empty(e, one)[empty, succ]]
    pexists e
    pexact ⟨and_right[levels(e), ⟨one, one, below, levelOne, successor_mem_self(e, one)[succ]⟩],
        empty⟩
  · pintro x hx
    pcases and_left[levels(x), hx] with ⟨i, b, below, stage, hxb⟩
    pcases next(i)[below] with ⟨j, hj, succ⟩
    pcases exists_level_successor(i, j, b)[succ, stage] with ⟨d, hd, defBD⟩
    pcases successor_exists(x) with ⟨y, hxy⟩
    phave trans : transitive b := and_left[level_transitive_and_contains_earlier(i, b)[stage]]
    phave hyd : y ∈ d := and_right[defBD(y), definableSubset_successor(b, x, y)[trans, hxb, hxy]]
    pexact ⟨y, and_right[levels(y), ⟨j, d, hj, hd, hyd⟩], hxy⟩

fol_theorem exists_constructible_inductiveSet : ZF ⊢ ∃ a, L(a) ∧ inductiveSet a := by
  pcases exists_omega_limit with ⟨w, limit, finite⟩
  pcases exists_constructible_level(w)[and_left[limit]] with ⟨a, level, ha⟩
  pexact ⟨a, ha, inductiveSet_of_limit_level(w, a)[limit,
      inductiveSet_of_mem_iff_finiteOrdinal(w)[finite], level]⟩

end FOL.ZF

end
