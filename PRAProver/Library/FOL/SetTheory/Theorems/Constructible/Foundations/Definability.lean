module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Definability
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Satisfaction

/-!
# Variable assignments, definable relations, and the definable powerset

This module constructs sets of finite variable assignments over a domain set, proves that
definable relations are closed under logical connectives and quantifiers, establishes total
evaluation of all internal formula codes, and builds the definable powerset used at successor
stages of the constructible hierarchy.

- `ZF.assignmentSet_exists` and `ZF.prependAssignment_exists` build the set of `n`-tuples over
  any domain and extend assignments when crossing a quantifier.
- `ZF.exists_unique_definablePowerset` constructs the set of subsets of a domain definable
  with parameters from that domain.
- `ZF.definesRelation_equal`, `ZF.definesRelation_mem`, `ZF.definesRelation_imp`,
  `ZF.definesRelation_all`, and `ZF.definesRelation_boundedAll` close definable relations
  under atomic tests, Boolean connectives, and quantifiers.
- `ZF.evaluationOperations_provable` and `ZF.sectionExistence_provable` record total truth-set
  evaluation and section formation as closed sentences provable in ZF.
- `ZF.definableSubset_of_relation` and `ZF.definableSubset_of_mem_transitive` specialize
  definable relations with parameters to definable subsets.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## The empty assignment -/

fol_theorem assignment_empty : ZF ⊢ ∀ a zero, isEmpty(zero) → assignment(a, zero, zero) := by
  pintro a zero empty
  pconstructor
  · pconstructor
    · pintro p hp
      pexfalso
      papply empty[p]
      pexact hp
    · pintro i hi
      pexfalso
      papply empty[i]
      pexact hi
  · pintro i x value
    pcases value with ⟨p, hp, _⟩
    pexfalso
    papply empty[p]
    pexact hp

/-! ## One-variable assignments -/

fol_theorem unaryAssignment_value_eq : ZF ⊢ ∀ n e s x i y, isEmpty(e) →
    successor(e, n) → functionOn(s, n) → valueAt(s, e, x) → valueAt(s, i, y) → y = x := by
  pintro n e s x i y he succ graph hx hy
  phave index : i ∈ n
  · pcases hy with ⟨p, hp, pair⟩
    pcases graph with ⟨entries, _⟩
    phave coords : ∃ j z, j ∈ n ∧ orderedPair(j, z, p)
    · papply entries[p]
      pexact hp
    pcases coords with ⟨j, z, hj, other⟩
    phave eq : i = j ∧ y = z
    · papply orderedPair_inj[i, y, j, z, p]
      · pexact pair
      · pexact other
    pcases eq with ⟨ei, _⟩
    psubst ei
    pexact hj
  phave ei : i = e
  · papply empty_successor_mem[e, n, i]
    · pexact he
    · pexact succ
    · pexact index
  papply valueAt_unique[s, n, i, y, x]
  · pexact graph
  · pexact index
  · pexact hy
  · psubst ei
    pexact hx

fol_theorem unaryAssignment_unique : ZF ⊢ ∀ e n x s t, isEmpty(e) → successor(e, n) →
    functionOn(s, n) → valueAt(s, e, x) → functionOn(t, n) → valueAt(t, e, x) → s = t := by
  pintro e n x s t he succ hs hx ht hy
  papply ZF.extensionality[s, t]
  pintro p
  pconstructor
  · phave incl : ∀ q, q ∈ s → q ∈ t
    · papply graph_subset_of_values[s, t, n]
      · pexact hs
      · pintro i a hi ha
        phave ei : i = e
        · papply empty_successor_mem[e, n, i]
          · pexact he
          · pexact succ
          · pexact hi
        phave ea : a = x
        · papply unaryAssignment_value_eq[n, e, s, x, i, a]
          · pexact he
          · pexact succ
          · pexact hs
          · pexact hx
          · pexact ha
        psubst ei
        psubst ea
        pexact hy
    pexact incl[p]
  · phave incl : ∀ q, q ∈ t → q ∈ s
    · papply graph_subset_of_values[t, s, n]
      · pexact ht
      · pintro i a hi ha
        phave ei : i = e
        · papply empty_successor_mem[e, n, i]
          · pexact he
          · pexact succ
          · pexact hi
        phave ea : a = x
        · papply unaryAssignment_value_eq[n, e, t, x, i, a]
          · pexact he
          · pexact succ
          · pexact ht
          · pexact hy
          · pexact ha
        psubst ei
        psubst ea
        pexact hx
    pexact incl[p]

/-- The assignments with one variable form a set, including when the value set is empty. -/
fol_theorem unary_assignmentSet_exists : ZF ⊢ ∀ a e n, isEmpty(e) → successor(e, n) →
    ∃ rows, assignmentSet(a, n, rows) := by
  pintro a e n he succ
  phave collected : ∃ rows, ∀ s,
      s ∈ rows ↔ ∃ x, x ∈ a ∧ (functionOn(s, n) ∧ valueAt(s, e, x))
  · phave collect :
        (∀ x, x ∈ a → ∃ s, (functionOn(s, n) ∧ valueAt(s, e, x)) ∧
          ∀ t, (functionOn(t, n) ∧ valueAt(t, e, x)) → t = s) →
        ∃ rows, ∀ s, s ∈ rows ↔ ∃ x, x ∈ a ∧ (functionOn(s, n) ∧ valueAt(s, e, x))
    · pexact (ZF.replacement
        (fun domain x s => functionOn(s, n) ∧ valueAt(s, e, x)))[a]
    papply collect
    pintro x hx
    phave existsGraph : ∃ s, functionOn(s, n) ∧ valueAt(s, e, x)
    · papply functionOn_successor_empty[e, n, x]
      · pexact he
      · pexact succ
    pcases existsGraph with ⟨s, hs, hv⟩
    pexists s
    pconstructor
    · pconstructor
      · pexact hs
      · pexact hv
    · pintro t ht
      pcases ht with ⟨hfun, hvalue⟩
      papply unaryAssignment_unique[e, n, x, t, s]
      · pexact he
      · pexact succ
      · pexact hfun
      · pexact hvalue
      · pexact hs
      · pexact hv
  pcases collected with ⟨rows, hr⟩
  pexists rows
  pintro s
  pconstructor
  · pintro hs
    phave member : ∃ x, x ∈ a ∧ (functionOn(s, n) ∧ valueAt(s, e, x))
    · papply hr[s]
      pexact hs
    pcases member with ⟨x, hx, graph, value⟩
    pconstructor
    · pexact graph
    · pintro i y hy
      phave eq : y = x
      · papply unaryAssignment_value_eq[n, e, s, x, i, y]
        · pexact he
        · pexact succ
        · pexact graph
        · pexact value
        · pexact hy
      psubst eq
      pexact hx
  · pintro hs
    pcases hs with ⟨graph, range⟩
    phave someValue : ∃ x, valueAt(s, e, x) ∧ ∀ z, valueAt(s, e, z) → z = x
    · pcases graph with ⟨_, total⟩
      papply total[e]
      papply successor_mem_self[e, n]
      pexact succ
    pcases someValue with ⟨x, value, _⟩
    papply hr[s]
    pexists x
    pconstructor
    · papply range[e, x]
      pexact value
    · pconstructor
      · pexact graph
      · pexact value

/-! ## Extending an assignment at a binder -/

fol_theorem prependAssignment_head : ZF ⊢ ∀ p x s z, prependAssignment(p, x, s) →
    isEmpty(z) → valueAt(s, z, x) := by
  pintro p x s z cons empty
  papply cons[z, x]
  pleft
  pconstructor
  · pexact empty
  · prefl

fol_theorem prependAssignment_tail : ZF ⊢ ∀ p x s j k y, prependAssignment(p, x, s) →
    successor(j, k) → valueAt(p, j, y) → valueAt(s, k, y) := by
  pintro p x s j k y cons succ value
  papply cons[k, y]
  pright
  pexists j
  pconstructor
  · pexact succ
  · pexact value

fol_theorem mem_of_valueAt : ZF ⊢ ∀ p m j y, functionOn(p, m) → valueAt(p, j, y) → j ∈ m := by
  pintro p m j y graph value
  pcases graph with ⟨entries, _⟩
  pcases value with ⟨q, hq, pair⟩
  phave coords : ∃ k v, k ∈ m ∧ orderedPair(k, v, q)
  · papply entries[q]
    pexact hq
  pcases coords with ⟨k, v, hk, other⟩
  phave eq : j = k ∧ y = v
  · papply orderedPair_inj[j, y, k, v, q]
    · pexact pair
    · pexact other
  pcases eq with ⟨same, _⟩
  psubst same
  pexact hk

fol_theorem prependAssignment_exists : ZF ⊢ ∀ a m n p x,
    finiteOrdinal(m) → successor(m, n) → assignment(a, m, p) → x ∈ a →
    ∃ s, assignment(a, n, s) ∧ prependAssignment(p, x, s) := by
  pintro a m n p x finite succ row hx
  pcases row with ⟨graph, range⟩
  phave entries : ∀ i, i ∈ n → ∃ y, prependedValue(p, x, i, y) ∧
      ∀ v, prependedValue(p, x, i, v) → v = y
  · pintro i hi
    phave fn : finiteOrdinal(n)
    · papply finiteOrdinal_successor[m, n]
      · pexact finite
      · pexact succ
    pcases fn with ⟨ord, cases⟩
    phave split : isEmpty(i) ∨ ∃ j, successor(j, i)
    · papply cases[i]
      pleft
      pexact hi
    pcases split with zero | pred
    · pexists x
      pconstructor
      · pleft
        pconstructor
        · pexact zero
        · prefl
      · pintro v hv
        pcases hv with ⟨_, eq⟩ | ⟨j, step, _⟩
        · pexact eq
        · pexfalso
          papply empty_not_successor[i, j]
          · pexact zero
          · pexact step
    · pcases pred with ⟨j, step⟩
      phave ji : j ∈ i
      · papply successor_mem_self[j, i]
        pexact step
      phave jm : j ∈ m
      · phave old : i ∈ m ∨ i = m
        · papply succ[i]
          pexact hi
        pcases old with im | eq
        · pcases finite with ⟨om, _⟩
          papply mem_of_mem_of_ordinal[m, i, j]
          · pexact om
          · pexact im
          · pexact ji
        · phave back : m = i
          · psymm
            pexact eq
          psubst back
          pexact ji
      pcases graph with ⟨_, total⟩
      phave val : ∃ y, valueAt(p, j, y) ∧ ∀ v, valueAt(p, j, v) → v = y
      · papply total[j]
        pexact jm
      pcases val with ⟨y, hy, unique⟩
      pexists y
      pconstructor
      · pright
        pexists j
        pconstructor
        · pexact step
        · pexact hy
      · pintro v hv
        pcases hv with ⟨zero, _⟩ | ⟨l, ls, value⟩
        · pexfalso
          papply zero[j]
          pexact ji
        · phave eq : l = j
          · papply successor_inj[l, j, i]
            · pexact ls
            · pexact step
          papply unique[v]
          phave back : j = l
          · psymm
            pexact eq
          psubst back
          pexact value
  phave graphExists : ∃ s, functionOn(s, n) ∧
      ∀ i y, valueAt(s, i, y) ↔ (prependedValue(p, x, i, y) ∧ i ∈ n)
  · papply (functionGraph_exists (fun i y => prependedValue(p, x, i, y)))[n]
    pexact entries
  pcases graphExists with ⟨s, func, values⟩
  pexists s
  pconstructor
  · pconstructor
    · pexact func
    · pintro i y value
      phave entry : prependedValue(p, x, i, y) ∧ i ∈ n
      · papply values[i, y]
        pexact value
      pcases entry with ⟨either, _⟩
      pcases either with ⟨_, eq⟩ | ⟨j, _, v⟩
      · psubst eq
        pexact hx
      · papply range[j, y]
        pexact v
  · pintro i y
    pconstructor
    · pintro v
      phave entry : prependedValue(p, x, i, y) ∧ i ∈ n
      · papply values[i, y]
        pexact v
      pcases entry with ⟨hv, _⟩
      pexact hv
    · pintro entry
      papply values[i, y]
      pconstructor
      · pexact entry
      · pcases entry with ⟨zero, _⟩ | ⟨j, next, v⟩
        · papply zero_mem_finite_successor[m, n, i]
          · pexact finite
          · pexact succ
          · pexact zero
        · papply successor_mem_finite_successor[m, n, j, i]
          · pexact finite
          · pexact succ
          · papply mem_of_valueAt[p, m, j, y]
            · pexact graph
            · pexact v
          · pexact next

end ZF

end FOL

/-! ## The definable powerset of a set -/

namespace FOL

namespace ZF

open SetTheory

fol_theorem definableSubset_sub : ZF ⊢ ∀ a b x, definableSubset(a, b) → x ∈ b → x ∈ a := by
  pintro a b x definable hx
  pcases definable with ⟨m, p, n, e, r, _, _, _, _, _, defines⟩
  phave member : x ∈ a ∧ ∃ s, prependAssignment(p, x, s) ∧ s ∈ r
  · papply defines[x]
    pexact hx
  pcases member with ⟨ha, _⟩
  pexact ha

fol_theorem exists_definablePowerset : ZF ⊢ ∀ base, ∃ d, definablePowerset(base, d) := by
  pintro base
  pcases ZF.powerSet[base] with ⟨p, powers⟩
  papply (separate_bounded_predicate (fun x => definableSubset(base, x)))[p]
  pintro b definable
  pcases powers[b] with ⟨read, make⟩
  papply make
  pintro x hx
  papply definableSubset_sub[base, b, x]
  · pexact definable
  · pexact hx

fol_theorem definablePowerset_unique : ZF ⊢ ∀ a d f,
    definablePowerset(a, d) → definablePowerset(a, f) → d = f := by
  pintro a d f hd hf
  papply ZF.extensionality[d, f]
  pintro b
  pcases hd[b] with ⟨fromD, toD⟩
  pcases hf[b] with ⟨fromF, toF⟩
  pconstructor
  · pintro h
    papply toF
    papply fromD
    pexact h
  · pintro h
    papply toD
    papply fromF
    pexact h

fol_theorem exists_unique_definablePowerset : ZF ⊢ ∀ a,
    ∃ d, definablePowerset(a, d) ∧ ∀ f, definablePowerset(a, f) → f = d := by
  pintro a
  pcases exists_definablePowerset[a] with ⟨d, hd⟩
  pexists d
  pconstructor
  · pexact hd
  · pintro f hf
    papply definablePowerset_unique[a, f, d]
    · pexact hf
    · pexact hd

fol_theorem definablePowerset_empty_of_definable : ZF ⊢ ∀ e one,
    isEmpty(e) → successor(e, one) → definableSubset(e, e) → definablePowerset(e, one) := by
  pintro e one empty succ self b
  pcases succ[b] with ⟨member, insert⟩
  pconstructor
  · pintro hb
    phave split : b ∈ e ∨ b = e
    · papply member
      pexact hb
    · pcases split with impossible | eq
      · pexfalso
        papply empty[b]
        pexact impossible
      · psubst eq
        pexact self
  · pintro definable
    papply insert
    pright
    papply ZF.extensionality[b, e]
    pintro x
    pconstructor
    · pintro hx
      papply definableSubset_sub[e, b, x]
      · pexact definable
      · pexact hx
    · pintro hx
      pexfalso
      papply empty[x]
      pexact hx

end ZF

end FOL

/-! ## Sets of finite assignments -/

namespace FOL

namespace ZF

open SetTheory

/-- All the graphs from `n` to `a` form a set. -/
fol_theorem assignmentSet_exists : ZF ⊢ ∀ a n, ∃ rows, assignmentSet(a, n, rows) := by
  pintro a n
  phave unorderedPair_subset : ∀ d x y p,
    x ∈ d → y ∈ d → unorderedPair(x, y, p) → ∀ u, u ∈ p → u ∈ d
  · pintro d x y p hx hy hp u hu
    phave cases : u = x ∨ u = y
    · papply unorderedPair_mem_cases[x, y, p, u]
      · pexact hp
      · pexact hu
    pcases cases with eq | eq
    · psubst eq
      pexact hx
    · psubst eq
      pexact hy
  pcases unorderedPair_exists[a, n] with ⟨u, hu⟩
  pcases ZF.unionSet[u] with ⟨d, hd⟩
  phave ha : ∀ x, x ∈ a → x ∈ d
  · pintro x hx
    papply hd[x]
    pexists a
    pconstructor
    · papply unorderedPair_mem_left[a, n, u]
      pexact hu
    · pexact hx
  phave hn : ∀ i, i ∈ n → i ∈ d
  · pintro i hi
    papply hd[i]
    pexists n
    pconstructor
    · papply unorderedPair_mem_right[a, n, u]
      pexact hu
    · pexact hi
  pcases ZF.powerSet[d] with ⟨p, hp⟩
  pcases ZF.powerSet[p] with ⟨q, hq⟩
  pcases ZF.powerSet[q] with ⟨r, hr⟩
  papply (separate_bounded_predicate
    (fun s => functionOn(s, n) ∧ ∀ i x, valueAt(s, i, x) → x ∈ a))[r]
  pintro s row
  pcases row with ⟨⟨entries, _⟩, range⟩
  papply hr[s]
  pintro k hk
  phave coords : ∃ i x, i ∈ n ∧ orderedPair(i, x, k)
  · papply entries[k]
    pexact hk
  pcases coords with ⟨i, x, hi, pair⟩
  phave hid : i ∈ d
  · papply hn[i]
    pexact hi
  phave hxd : x ∈ d
  · papply ha[x]
    papply range[i, x]
    papply valueAt_of_orderedPair[s, i, x, k]
    · pexact hk
    · pexact pair
  pcases pair with ⟨l, m, hl, hm, hpair⟩
  papply hq[k]
  papply unorderedPair_subset[p, l, m, k]
  · papply hp[l]
    papply unorderedPair_subset[d, i, i, l]
    · pexact hid
    · pexact hid
    · pexact hl
  · papply hp[m]
    papply unorderedPair_subset[d, i, x, m]
    · pexact hid
    · pexact hxd
    · pexact hm
  · pexact hpair

fol_theorem empty_successor_successor_successor_mem : ZF ⊢ ∀ e one two three i,
    isEmpty(e) → successor(e, one) → successor(one, two) → successor(two, three) →
    (i ∈ three ↔ (i = e ∨ i = one ∨ i = two)) := by
  pintro e one two three i he hone htwo hthree
  phave old : i ∈ two ↔ (i = e ∨ i = one)
  · papply empty_successor_successor_mem[e, one, two, i]
    · pexact he
    · pexact hone
    · pexact htwo
  pconstructor
  · pintro hi
    phave cases : i ∈ two ∨ i = two
    · papply hthree[i]
      pexact hi
    pcases cases with hi | eq
    · phave cases : i = e ∨ i = one
      · papply old
        pexact hi
      pcases cases with eq | eq
      · pleft
        pexact eq
      · pright
        pleft
        pexact eq
    · pright
      pright
      pexact eq
  · pintro cases
    papply hthree[i]
    pcases cases with ei | cases
    · pleft
      papply old
      pleft
      pexact ei
    · pcases cases with ei | ei
      · pleft
        papply old
        pright
        pexact ei
      · pright
        pexact ei

/-- Any three values in `a` are the coordinates of an assignment in `rows`. -/
fol_theorem assignmentSet_realize_three : ZF ⊢ ∀ a e one two three rows x y z,
    isEmpty(e) → successor(e, one) → successor(one, two) → successor(two, three) →
    assignmentSet(a, three, rows) → x ∈ a → y ∈ a → z ∈ a →
    ∃ s, s ∈ rows ∧ valueAt(s, e, x) ∧ valueAt(s, one, y) ∧ valueAt(s, two, z) := by
  pintro a e one two three rows x y z he hone htwo hthree hrows hx hy hz
  phave valueAt_index : ∀ s n i x,
    functionOn(s, n) → valueAt(s, i, x) → i ∈ n
  · pintro s n i x graph value
    pcases graph with ⟨entries, _⟩
    pcases value with ⟨p, hp, pair⟩
    phave coords : ∃ j y, j ∈ n ∧ orderedPair(j, y, p)
    · papply entries[p]
      pexact hp
    pcases coords with ⟨j, y, hj, other⟩
    phave eq : i = j ∧ x = y
    · papply orderedPair_inj[i, x, j, y, p]
      · pexact pair
      · pexact other
    pcases eq with ⟨ei, _⟩
    psubst ei
    pexact hj
  phave twoGraph : ∃ h, functionOn(h, two) ∧ valueAt(h, e, x) ∧ valueAt(h, one, y)
  · papply functionOn_successor_successor_empty[e, one, two, x, y]
    · pexact he
    · pexact hone
    · pexact htwo
  pcases twoGraph with ⟨h, hfun, hvalx, hvaly⟩
  phave threeGraph : ∃ s, functionOn(s, three) ∧
      (∀ i v, i ∈ two → (valueAt(s, i, v) ↔ valueAt(h, i, v))) ∧ valueAt(s, two, z)
  · papply functionOn_append[h, two, three, z]
    · pexact hfun
    · pexact not_mem_self[two]
    · pexact hthree
  pcases threeGraph with ⟨s, graph, old, valz⟩
  phave valx : valueAt(s, e, x)
  · papply old[e, x]
    · papply valueAt_index[h, two, e, x]
      · pexact hfun
      · pexact hvalx
    · pexact hvalx
  phave valy : valueAt(s, one, y)
  · papply old[one, y]
    · papply successor_mem_self[one, two]
      pexact htwo
    · pexact hvaly
  pexists s
  pconstructor
  · papply hrows[s]
    pconstructor
    · pexact graph
    pintro i v value
    phave hi : i ∈ three
    · papply valueAt_index[s, three, i, v]
      · pexact graph
      · pexact value
    phave indices : i ∈ three ↔ (i = e ∨ i = one ∨ i = two)
    · papply empty_successor_successor_successor_mem[e, one, two, three, i]
      · pexact he
      · pexact hone
      · pexact htwo
      · pexact hthree
    phave cases : i = e ∨ i = one ∨ i = two
    · papply indices
      pexact hi
    pcases cases with eq | rest
    · phave ev : v = x
      · papply valueAt_unique[s, three, i, v, x]
        · pexact graph
        · pexact hi
        · pexact value
        · psubst eq
          pexact valx
      psubst ev
      pexact hx
    · pcases rest with eq | eq
      · phave ev : v = y
        · papply valueAt_unique[s, three, i, v, y]
          · pexact graph
          · pexact hi
          · pexact value
          · psubst eq
            pexact valy
        psubst ev
        pexact hy
      · phave ev : v = z
        · papply valueAt_unique[s, three, i, v, z]
          · pexact graph
          · pexact hi
          · pexact value
          · psubst eq
            pexact valz
        psubst ev
        pexact hz
  · pconstructor
    · pexact valx
    pconstructor
    · pexact valy
    · pexact valz

end ZF

end FOL

namespace FOL

namespace ZF

open SetTheory

/-! ## Atomic definable relations -/

fol_theorem assignment_separation (P : formula of 1) : ZF ⊢ ∀ a n,
    ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ P(s)) := by
  pintro a n
  pcases assignmentSet_exists[a, n] with ⟨rows, spec⟩
  papply (separate_bounded_predicate (fun s => assignment(a, n, s) ∧ P(s)))[rows]
  pintro s both
  pcases both with ⟨row, _⟩
  papply spec[s]
  pexact row

fol_theorem definesRelation_congr (P Q : formula of 1) : ZF ⊢ ∀ a n,
    (definesRelation P)(a, n) → (∀ s, assignment(a, n, s) → (P(s) ↔ Q(s))) →
    (definesRelation Q)(a, n) := by
  pintro a n hyp equiv
  pcases hyp with ⟨e, r, finite, ext, spec⟩
  pexists e
  pexists r
  pconstructor
  · pexact finite
  pconstructor
  · pexact ext
  pintro s
  pconstructor
  · pintro hs
    phave both : assignment(a, n, s) ∧ P(s)
    · papply spec[s]
      pexact hs
    pcases both with ⟨row, hp⟩
    pconstructor
    · pexact row
    · papply equiv[s]
      · pexact row
      · pexact hp
  · pintro both
    pcases both with ⟨row, hq⟩
    papply spec[s]
    pconstructor
    · pexact row
    · papply equiv[s]
      · pexact row
      · pexact hq

fol_theorem definesRelation_equal : ZF ⊢ ∀ a n i j, finiteOrdinal(n) → i ∈ n → j ∈ n →
    (definesRelation (fun s => equalEntries(s, i, j)))(a, n) := by
  pintro a n i j finite hi hj
  phave code : ∃ e, finiteOrdinal(e) ∧ equalCode(i, j, e)
  · papply exists_equalCode[i, j]
    · papply finiteOrdinal_of_mem[n, i]
      · pexact finite
      · pexact hi
    · papply finiteOrdinal_of_mem[n, j]
      · pexact finite
      · pexact hj
  pcases code with ⟨e, fe, he⟩
  phave setExists : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ equalEntries(s, i, j))
  · papply (assignment_separation (fun s => equalEntries(s, i, j)))[a, n]
  pcases setExists with ⟨r, truth⟩
  pexists e
  pexists r
  pconstructor
  · pexact fe
  pconstructor
  · papply formulaExtension_equal[a, n, e, r, i, j]
    · pexact finite
    · pexact he
    · pexact hi
    · pexact hj
    · pexact truth
  · pexact truth

fol_theorem definesRelation_mem : ZF ⊢ ∀ a n i j, finiteOrdinal(n) → i ∈ n → j ∈ n →
    (definesRelation (fun s => memberEntries(s, i, j)))(a, n) := by
  pintro a n i j finite hi hj
  phave code : ∃ e, finiteOrdinal(e) ∧ memCode(i, j, e)
  · papply exists_memCode[i, j]
    · papply finiteOrdinal_of_mem[n, i]
      · pexact finite
      · pexact hi
    · papply finiteOrdinal_of_mem[n, j]
      · pexact finite
      · pexact hj
  pcases code with ⟨e, fe, he⟩
  phave setExists : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ memberEntries(s, i, j))
  · papply (assignment_separation (fun s => memberEntries(s, i, j)))[a, n]
  pcases setExists with ⟨r, truth⟩
  pexists e
  pexists r
  pconstructor
  · pexact fe
  pconstructor
  · papply formulaExtension_mem[a, n, e, r, i, j]
    · pexact finite
    · pexact he
    · pexact hi
    · pexact hj
    · pexact truth
  · pexact truth

fol_theorem definesRelation_false : ZF ⊢ ∀ a n, finiteOrdinal(n) →
    (definesRelation (fun s => ⊥))(a, n) := by
  pintro a n finite
  pcases ZF.emptySet with ⟨z, empty⟩
  pexists z
  pexists z
  pconstructor
  · papply finiteOrdinal_empty[z]
    pexact empty
  pconstructor
  · papply formulaExtension_falsum[a, n, z, z]
    · pexact finite
    · pexact empty
    · pexact empty
  pintro s
  pconstructor
  · pintro hs
    pexfalso
    papply empty[s]
    pexact hs
  · pintro both
    pcases both with ⟨_, absurd⟩
    pexfalso
    pexact absurd

/-! ## Logical operations on definable relations -/

fol_theorem definesRelation_imp (P Q : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal(n) →
    (definesRelation P)(a, n) → (definesRelation Q)(a, n) →
    (definesRelation (fun s => P(s) → Q(s)))(a, n) := by
  pintro a n finite antecedent consequent
  pcases antecedent with ⟨p, u, fp, leftExt, hu⟩
  pcases consequent with ⟨q, v, fq, rightExt, hv⟩
  phave code : ∃ e, finiteOrdinal(e) ∧ impCode(p, q, e)
  · papply exists_impCode[p, q]
    · pexact fp
    · pexact fq
  pcases code with ⟨e, fe, he⟩
  phave sep : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (s ∈ u → s ∈ v))
  · papply (assignment_separation (fun s => s ∈ u → s ∈ v))[a, n]
  pcases sep with ⟨r, truth⟩
  pexists e
  pexists r
  pconstructor
  · pexact fe
  pconstructor
  · papply formulaExtension_imp[a, n, e, r, p, q, u, v]
    · pexact finite
    · pexact he
    · pexact leftExt
    · pexact rightExt
    · pexact truth
  pintro s
  pconstructor
  · pintro hs
    phave both : assignment(a, n, s) ∧ (s ∈ u → s ∈ v)
    · papply truth[s]
      pexact hs
    pcases both with ⟨row, fn⟩
    pconstructor
    · pexact row
    · pintro hp
      phave rhs : assignment(a, n, s) ∧ Q(s)
      · papply hv[s]
        papply fn
        papply hu[s]
        pconstructor
        · pexact row
        · pexact hp
      pcases rhs with ⟨_, hq⟩
      pexact hq
  · pintro both
    pcases both with ⟨row, fn⟩
    papply truth[s]
    pconstructor
    · pexact row
    · pintro hs
      phave lhs : assignment(a, n, s) ∧ P(s)
      · papply hu[s]
        pexact hs
      pcases lhs with ⟨_, hp⟩
      papply hv[s]
      pconstructor
      · pexact row
      · papply fn
        pexact hp

fol_theorem definesRelation_not (P : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal(n) →
    (definesRelation P)(a, n) → (definesRelation (fun s => ¬ P(s)))(a, n) := by
  pintro a n finite hyp
  papply (definesRelation_imp P (fun s => ⊥))[a, n]
  · pexact finite
  · pexact hyp
  · papply definesRelation_false[a, n]
    pexact finite

fol_theorem definesRelation_or (P Q : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal(n) →
    (definesRelation P)(a, n) → (definesRelation Q)(a, n) →
    (definesRelation (fun s => P(s) ∨ Q(s)))(a, n) := by
  pintro a n finite lhs rhs
  papply (definesRelation_imp (fun s => ¬ P(s)) Q)[a, n]
  · pexact finite
  · papply (definesRelation_not P)[a, n]
    · pexact finite
    · pexact lhs
  · pexact rhs

fol_theorem definesRelation_and (P Q : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal(n) →
    (definesRelation P)(a, n) → (definesRelation Q)(a, n) →
    (definesRelation (fun s => P(s) ∧ Q(s)))(a, n) := by
  pintro a n finite lhs rhs
  papply (definesRelation_not (fun s => P(s) → ¬ Q(s)))[a, n]
  · pexact finite
  · papply (definesRelation_imp P (fun s => ¬ Q(s)))[a, n]
    · pexact finite
    · pexact lhs
    · papply (definesRelation_not Q)[a, n]
      · pexact finite
      · pexact rhs

fol_theorem definesRelation_all (P : formula of 1) : ZF ⊢ ∀ a n m, finiteOrdinal(n) →
    successor(n, m) → (definesRelation P)(a, m) →
    (definesRelation (fun s => ∀ x t, x ∈ a → prependAssignment(s, x, t) →
      assignment(a, m, t) → P(t)))(a, n) := by
  pintro a n m finite succ body
  pcases body with ⟨p, u, fp, ext, hu⟩
  phave code : ∃ e, finiteOrdinal(e) ∧ allCode(p, e)
  · papply exists_allCode[p]
    pexact fp
  pcases code with ⟨e, fe, he⟩
  phave sep : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧
      ∀ x t, x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u)
  · papply (assignment_separation (fun s => ∀ x t, x ∈ a → prependAssignment(s, x, t) →
      assignment(a, m, t) → t ∈ u))[a, n]
  pcases sep with ⟨r, truth⟩
  pexists e
  pexists r
  pconstructor
  · pexact fe
  pconstructor
  · papply formulaExtension_all[a, n, e, r, p, m, u]
    · pexact finite
    · pexact he
    · pexact succ
    · pexact ext
    · pexact truth
  pintro s
  pconstructor
  · pintro hs
    phave both : assignment(a, n, s) ∧
        ∀ x t, x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u
    · papply truth[s]
      pexact hs
    pcases both with ⟨row, allRows⟩
    pconstructor
    · pexact row
    · pintro x t hx cons ht
      phave sat : assignment(a, m, t) ∧ P(t)
      · papply hu[t]
        papply allRows[x, t]
        · pexact hx
        · pexact cons
        · pexact ht
      pcases sat with ⟨_, hp⟩
      pexact hp
  · pintro both
    pcases both with ⟨row, allRows⟩
    papply truth[s]
    pconstructor
    · pexact row
    · pintro x t hx cons ht
      papply hu[t]
      pconstructor
      · pexact ht
      · papply allRows[x, t]
        · pexact hx
        · pexact cons
        · pexact ht

fol_theorem definesRelation_exists (P : formula of 1) : ZF ⊢ ∀ a n m, finiteOrdinal(n) →
    successor(n, m) → (definesRelation P)(a, m) →
    (definesRelation (fun s => ∃ x t, x ∈ a ∧ prependAssignment(s, x, t) ∧
      assignment(a, m, t) ∧ P(t)))(a, n) := by
  pintro a n m finite succ body
  papply (definesRelation_congr (fun s => ¬ (∀ x t, x ∈ a → prependAssignment(s, x, t) →
    assignment(a, m, t) → ¬ P(t))) (fun s => ∃ x t, x ∈ a ∧ prependAssignment(s, x, t) ∧
    assignment(a, m, t) ∧ P(t)))[a, n]
  · papply (definesRelation_not (fun s => ∀ x t, x ∈ a → prependAssignment(s, x, t) →
      assignment(a, m, t) → ¬ P(t)))[a, n]
    · pexact finite
    · papply (definesRelation_all (fun t => ¬ P(t)))[a, n, m]
      · pexact finite
      · pexact succ
      · papply (definesRelation_not P)[a, m]
        · papply finiteOrdinal_successor[n, m]
          · pexact finite
          · pexact succ
        · pexact body
  · pintro s row
    pconstructor
    · pintro existsRow
      pcontradiction
      pintro noRow
      papply existsRow
      pintro x t hx cons ht hp
      papply noRow
      pexists x
      pexists t
      pconstructor
      · pexact hx
      pconstructor
      · pexact cons
      pconstructor
      · pexact ht
      · pexact hp
    · pintro witness denied
      pcases witness with ⟨x, t, hx, cons, ht, hp⟩
      papply denied[x, t]
      · pexact hx
      · pexact cons
      · pexact ht
      · pexact hp

end ZF

end FOL

/-! ## Total evaluation operations and section existence -/

namespace FOL.SetTheory

fol_def emptyEvaluation over SetTheory : formula of 3 := fun a n e =>
  isEmpty(e) → formulaExtension(a, n, e, e)

fol_def equalEvaluation over SetTheory : formula of 3 := fun a n e =>
  ∀ i j, equalCode(i, j, e) → i ∈ n → j ∈ n → ∃ r, formulaExtension(a, n, e, r) ∧ (∀ s, s ∈ r ↔
    assignment(a, n, s) ∧ equalEntries(s, i, j))

fol_def memberEvaluation over SetTheory : formula of 3 := fun a n e =>
  ∀ i j, memCode(i, j, e) → i ∈ n → j ∈ n → ∃ r, formulaExtension(a, n, e, r) ∧ (∀ s, s ∈ r ↔
    assignment(a, n, s) ∧ memberEntries(s, i, j))

fol_def impEvaluation over SetTheory : formula of 3 := fun a n e =>
  ∀ p q u v, impCode(p, q, e) → formulaExtension(a, n, p, u) → formulaExtension(a, n, q, v) → ∃ r,
    formulaExtension(a, n, e, r) ∧ (∀ s, s ∈ r ↔ assignment(a, n, s) ∧ (s ∈ u → s ∈ v))

fol_def allEvaluation over SetTheory : formula of 3 := fun a n e =>
  ∀ p m u, allCode(p, e) → successor(n, m) → formulaExtension(a, m, p, u) → ∃ r,
    formulaExtension(a, n, e, r) ∧ (∀ s, s ∈ r ↔ assignment(a, n, s) ∧ (∀ x t, x ∈ a →
    prependAssignment(s, x, t) → assignment(a, m, t) → t ∈ u))

fol_def evaluationOperationsAt over SetTheory : formula of 1 := fun a =>
  ∀ n e, finiteOrdinal(n) → emptyEvaluation(a, n, e) ∧ equalEvaluation(a, n, e) ∧
    memberEvaluation(a, n, e) ∧ impEvaluation(a, n, e) ∧ allEvaluation(a, n, e)

fol_def evaluationOperations over SetTheory : formula :=
  ∀ a, evaluationOperationsAt(a)

fol_def sectionExistsAt over SetTheory : formula of 1 := fun a =>
  ∀ p r, ∃ b, ∀ x, x ∈ b ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)

fol_def sectionExistence over SetTheory : formula :=
  ∀ a, sectionExistsAt(a)

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem evaluationOperations_provable : ZF ⊢ evaluationOperations := by
  pintro a n e finite
  pconstructor
  · pintro empty
    papply formulaExtension_falsum[a, n, e, e]
    · pexact finite
    · pexact empty
    · pexact empty
  pconstructor
  · pintro i j code hi hj
    phave rows : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (equalEntries(s, i, j)))
    · papply (assignment_separation (fun s => equalEntries(s, i, j)))[a, n]
    pcases rows with ⟨r, truth⟩
    pexists r
    pconstructor
    · papply formulaExtension_equal[a, n, e, r, i, j]
      · pexact finite
      · pexact code
      · pexact hi
      · pexact hj
      · pexact truth
    · pexact truth
  pconstructor
  · pintro i j code hi hj
    phave rows : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (memberEntries(s, i, j)))
    · papply (assignment_separation (fun s => memberEntries(s, i, j)))[a, n]
    pcases rows with ⟨r, truth⟩
    pexists r
    pconstructor
    · papply formulaExtension_mem[a, n, e, r, i, j]
      · pexact finite
      · pexact code
      · pexact hi
      · pexact hj
      · pexact truth
    · pexact truth
  pconstructor
  · pintro p q u v code left right
    phave rows : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (s ∈ u → s ∈ v))
    · papply (assignment_separation (fun s => s ∈ u → s ∈ v))[a, n]
    pcases rows with ⟨r, truth⟩
    pexists r
    pconstructor
    · papply formulaExtension_imp[a, n, e, r, p, q, u, v]
      · pexact finite
      · pexact code
      · pexact left
      · pexact right
      · pexact truth
    · pexact truth
  pintro p m u code next child
  phave rows : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ (∀ x t, x ∈ a → prependAssignment(s, x, t) →
       assignment(a, m, t) → t ∈ u))
  · papply (assignment_separation (fun s => ∀ x t, x ∈ a → prependAssignment(s, x, t) →
      assignment(a, m, t) → t ∈ u))[a, n]
  pcases rows with ⟨r, truth⟩
  pexists r
  pconstructor
  · papply formulaExtension_all[a, n, e, r, p, m, u]
    · pexact finite
    · pexact code
    · pexact next
    · pexact child
    · pexact truth
  · pexact truth

fol_theorem sectionExistence_provable : ZF ⊢ sectionExistence := by
  pintro a p r
  papply (separate (fun domain x => ∃ s, prependAssignment(p, x, s) ∧ s ∈ r))[a]

end FOL.ZF

/-! ## Bounded quantification over definable relations -/

namespace FOL.ZF

open SetTheory

/-- Every index in the domain of an assignment has a value. -/
fol_theorem assignment_valueAt_exists : ZF ⊢ ∀ a n s i, assignment(a, n, s) →
    i ∈ n → ∃ x, valueAt(s, i, x) := by
  pintro a n s i row hi
  pcases row with ⟨graph, _⟩
  pcases graph with ⟨_, total⟩
  phave witness : ∃ x, valueAt(s, i, x) ∧ ∀ y, valueAt(s, i, y) → y = x
  · papply total[i]
    pexact hi
  pcases witness with ⟨x, hx, _⟩
  pexists x
  pexact hx

/-- A formula for Q on extended assignments defines a bounded universal quantifier over P
when Q agrees with P at each extension by a member of the domain. -/
fol_theorem definesRelation_boundedAll (P : formula of 2) (Q : formula of 1) : ZF ⊢
    ∀ a n m, finiteOrdinal(n) → successor(n, m) → (definesRelation Q)(a, m) →
      (∀ s x t, assignment(a, n, s) → x ∈ a → prependAssignment(s, x, t) →
        assignment(a, m, t) → (Q(t) ↔ P(s, x))) →
      (definesRelation (fun s => ∀ x, x ∈ a → P(s, x)))(a, n) := by
  pintro a n m finite succ body agrees
  papply (definesRelation_congr
    (fun s => ∀ x t, x ∈ a → prependAssignment(s, x, t) → assignment(a, m, t) → Q(t))
    (fun s => ∀ x, x ∈ a → P(s, x)))[a, n]
  · papply (definesRelation_all Q)[a, n, m]
    · pexact finite
    · pexact succ
    · pexact body
  · pintro s row
    pconstructor
    · pintro allRows x hx
      phave extension : ∃ t, assignment(a, m, t) ∧ prependAssignment(s, x, t)
      · papply prependAssignment_exists[a, n, m, s, x]
        · pexact finite
        · pexact succ
        · pexact row
        · pexact hx
      pcases extension with ⟨t, ht, cons⟩
      papply agrees[s, x, t]
      · pexact row
      · pexact hx
      · pexact cons
      · pexact ht
      · papply allRows[x, t]
        · pexact hx
        · pexact cons
        · pexact ht
    · pintro allValues x t hx cons ht
      papply agrees[s, x, t]
      · pexact row
      · pexact hx
      · pexact cons
      · pexact ht
      · papply allValues[x]
        pexact hx

end FOL.ZF

/-!
## Definable subsets from relations with parameters
- `ZF.definableSubset_of_relation` fixes the tail of an assignment and lets its first coordinate
  vary over the domain.
- `ZF.definableSubset_self` uses the equality `x = x`, whose truth set consists of all
  one-variable assignments.
- `ZF.definableSubset_empty` specializes definability of the whole domain to the empty set.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Fixing the parameters of a definable relation -/

fol_theorem definableSubset_of_relation (P : formula of 1) : ZF ⊢ ∀ a b m p n,
    finiteOrdinal(m) → assignment(a, m, p) → successor(m, n) → (definesRelation P)(a, n) →
    (∀ x, x ∈ b → x ∈ a) →
    (∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, n, s) → (P(s) ↔ x ∈ b)) →
    definableSubset(a, b) := by
  pintro a b m p n finite params succ defined sub agree
  pcases defined with ⟨e, r, fe, ext, truth⟩
  pexists m
  pexists p
  pexists n
  pexists e
  pexists r
  pconstructor
  · pexact finite
  pconstructor
  · pexact params
  pconstructor
  · pexact succ
  pconstructor
  · pexact fe
  pconstructor
  · pexact ext
  pintro x
  pconstructor
  · pintro hb
    phave hx : x ∈ a
    · papply sub[x]
      pexact hb
    pconstructor
    · pexact hx
    phave row : ∃ s, assignment(a, n, s) ∧ prependAssignment(p, x, s)
    · papply prependAssignment_exists[a, m, n, p, x]
      · pexact finite
      · pexact succ
      · pexact params
      · pexact hx
    pcases row with ⟨s, hs, cons⟩
    pexists s
    pconstructor
    · pexact cons
    papply truth[s]
    pconstructor
    · pexact hs
    · papply agree[x, s]
      · pexact hx
      · pexact cons
      · pexact hs
      · pexact hb
  · pintro cell
    pcases cell with ⟨hx, s, cons, hr⟩
    phave both : assignment(a, n, s) ∧ P(s)
    · papply truth[s]
      pexact hr
    pcases both with ⟨hs, hp⟩
    papply agree[x, s]
    · pexact hx
    · pexact cons
    · pexact hs
    · pexact hp

/-! ## Defining the whole domain -/

/-- Every set is definable over itself using one variable and no parameters. -/
fol_theorem definableSubset_self : ZF ⊢ ∀ a, definableSubset(a, a) := by
  pintro a
  pcases ZF.emptySet with ⟨zero, empty⟩
  phave oneExists : ∃ one, successor(zero, one) ∧ zero ∈ one ∧ finiteOrdinal(one)
  · papply finiteOrdinal_empty_successor_exists[zero]
    pexact empty
  pcases oneExists with ⟨one, succ, index, finiteOne⟩
  papply (definableSubset_of_relation
    (fun s => equalEntries(s, zero, zero)))[a, a, zero, zero, one]
  · papply finiteOrdinal_empty[zero]
    pexact empty
  · papply assignment_empty[a, zero]
    pexact empty
  · pexact succ
  · papply definesRelation_equal[a, one, zero, zero]
    · pexact finiteOne
    · pexact index
    · pexact index
  · pintro x hx
    pexact hx
  · pintro x s hx prepend row
    pconstructor
    · pintro same
      pexact hx
    · pintro ha
      phave value : valueAt(s, zero, x)
      · papply prependAssignment_head[zero, x, s, zero]
        · pexact prepend
        · pexact empty
      pexists x
      pconstructor
      · pexact value
      · pexact value

/-! ## Defining the empty set over itself -/

/-- The empty set is definable over itself by a single atomic equality. -/
fol_theorem definableSubset_empty : ZF ⊢ ∀ e, isEmpty(e) → definableSubset(e, e) := by
  pintro e empty
  pexact ZF.definableSubset_self[e]

end ZF

end FOL

/-!
## Defining an element of a transitive set
`ZF.definableSubset_of_mem_transitive` tests membership in an element of the domain.
The coded formula tests membership of the first variable in the second variable.
The parameter assignment supplies the second variable.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem finiteOrdinal_three_exists : ZF ⊢ ∃ zero one two three, isEmpty(zero) ∧
    successor(zero, one) ∧ successor(one, two) ∧ successor(two, three) ∧
    finiteOrdinal(three) ∧ zero ∈ three ∧ one ∈ three ∧ two ∈ three := by
  pcases ZF.emptySet with ⟨zero, empty⟩
  phave oneExists : ∃ one, successor(zero, one) ∧ zero ∈ one ∧ finiteOrdinal(one)
  · papply finiteOrdinal_empty_successor_exists[zero]
    pexact empty
  pcases oneExists with ⟨one, zeroOne, hz, finiteOne⟩
  pcases successor_exists[one] with ⟨two, oneTwo⟩
  pcases successor_exists[two] with ⟨three, twoThree⟩
  pexists zero
  pexists one
  pexists two
  pexists three
  pconstructor
  · pexact empty
  pconstructor
  · pexact zeroOne
  pconstructor
  · pexact oneTwo
  pconstructor
  · pexact twoThree
  pconstructor
  · papply finiteOrdinal_successor[two, three]
    · papply finiteOrdinal_successor[one, two]
      · pexact finiteOne
      · pexact oneTwo
    · pexact twoThree
  pconstructor
  · papply twoThree[zero]
    pleft
    papply oneTwo[zero]
    pleft
    pexact hz
  pconstructor
  · papply twoThree[one]
    pleft
    papply successor_mem_self[one, two]
    pexact oneTwo
  · papply successor_mem_self[two, three]
    pexact twoThree

fol_theorem assignment_successor_empty : ZF ⊢ ∀ a zero one x, isEmpty(zero) →
    successor(zero, one) → x ∈ a → ∃ p, assignment(a, one, p) ∧ valueAt(p, zero, x) := by
  pintro a zero one x empty succ hx
  phave extended : ∃ p, assignment(a, one, p) ∧ prependAssignment(zero, x, p)
  · papply prependAssignment_exists[a, zero, one, zero, x]
    · papply finiteOrdinal_empty[zero]
      pexact empty
    · pexact succ
    · papply assignment_empty[a, zero]
      pexact empty
    · pexact hx
  pcases extended with ⟨p, row, prepend⟩
  pexists p
  pconstructor
  · pexact row
  · papply prependAssignment_head[zero, x, p, zero]
    · pexact prepend
    · pexact empty

fol_theorem memberEntries_iff_of_valueAt : ZF ⊢ ∀ t n i j u v, functionOn(t, n) →
    i ∈ n → j ∈ n → valueAt(t, i, u) → valueAt(t, j, v) →
    (memberEntries(t, i, j) ↔ u ∈ v) := by
  pintro t n i j u v graph hi hj hu hv
  pconstructor
  · pintro witness
    pcases witness with ⟨a, b, ha, hb, hab⟩
    phave ea : u = a
    · papply valueAt_unique[t, n, i, u, a]
      · pexact graph
      · pexact hi
      · pexact hu
      · pexact ha
    phave eb : v = b
    · papply valueAt_unique[t, n, j, v, b]
      · pexact graph
      · pexact hj
      · pexact hv
      · pexact hb
    psubst ea
    psubst eb
    pexact hab
  · pintro huv
    pexists u
    pexists v
    pconstructor
    · pexact hu
    pconstructor
    · pexact hv
    · pexact huv

/-- An element of a transitive set is definable over it using that element as a parameter. -/
fol_theorem definableSubset_of_mem_transitive : ZF ⊢ ∀ a x, transitive(a) →
    x ∈ a → definableSubset(a, x) := by
  pintro a x trans hx
  pcases ZF.emptySet with ⟨zero, empty⟩
  pcases successor_exists[zero] with ⟨one, zeroOne⟩
  pcases successor_exists[one] with ⟨two, oneTwo⟩
  phave finiteZero : finiteOrdinal(zero)
  · papply finiteOrdinal_empty[zero]
    pexact empty
  phave finiteOne : finiteOrdinal(one)
  · papply finiteOrdinal_successor[zero, one]
    · pexact finiteZero
    · pexact zeroOne
  phave finiteTwo : finiteOrdinal(two)
  · papply finiteOrdinal_successor[one, two]
    · pexact finiteOne
    · pexact oneTwo
  phave zeroIndex : zero ∈ two
  · papply oneTwo[zero]
    pleft
    papply successor_mem_self[zero, one]
    pexact zeroOne
  phave oneIndex : one ∈ two
  · papply successor_mem_self[one, two]
    pexact oneTwo
  phave parameter : ∃ p, assignment(a, one, p) ∧ valueAt(p, zero, x)
  · papply assignment_successor_empty[a, zero, one, x]
    · pexact empty
    · pexact zeroOne
    · pexact hx
  pcases parameter with ⟨p, assignmentP, parameterValue⟩
  phave defined : (definesRelation (fun s => memberEntries(s, zero, one)))(a, two)
  · papply definesRelation_mem[a, two, zero, one]
    · pexact finiteTwo
    · pexact zeroIndex
    · pexact oneIndex
  papply (definableSubset_of_relation (fun s => memberEntries(s, zero, one)))[a, x, one, p, two]
  · pexact finiteOne
  · pexact assignmentP
  · pexact oneTwo
  · pexact defined
  · pintro z hz
    papply trans[x, z]
    · pexact hx
    · pexact hz
  · pintro z s hza prepend row
    phave headValue : valueAt(s, zero, z)
    · papply prependAssignment_head[p, z, s, zero]
      · pexact prepend
      · pexact empty
    phave tailValue : valueAt(s, one, x)
    · papply prependAssignment_tail[p, z, s, zero, one, x]
      · pexact prepend
      · pexact zeroOne
      · pexact parameterValue
    pcases row with ⟨graph, _⟩
    papply memberEntries_iff_of_valueAt[s, two, zero, one, z, x]
    · pexact graph
    · pexact zeroIndex
    · pexact oneIndex
    · pexact headValue
    · pexact tailValue

end ZF

end FOL

end
