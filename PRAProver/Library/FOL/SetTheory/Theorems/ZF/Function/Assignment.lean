module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Assignment
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Sets of finite assignments

- `SetTheory.assignmentSet(a, n, rows)` collects the assignments of length `n` in `a`.
- `ZF.assignmentSet_exists` constructs `assignmentSet` for any domain and length.
- `SetTheory.finiteAssignmentSet(a, t)` and `ZF.exists_finiteAssignmentSet` collect assignments
  of every finite length.
- `ZF.assignment_eq_of_same_split` recovers an assignment from its prefix and last entry.
-/

pra

namespace FOL

namespace SetTheory

/-- `assignmentSet(a, n, rows)` collects the assignments from `n` into `a`. -/
fol_def assignmentSet over SetTheory : formula of 3 := fun a n rows =>
  ∀ s, s ∈ rows ↔ assignment(a, n, s)

/-- The set of assignment graphs of all finite lengths with values in a. -/
fol_def finiteAssignmentSet over SetTheory : formula of 2 := fun a t =>
  ∀ p, p ∈ t ↔ ∃ m, finiteOrdinal(m) ∧ assignment(a, m, p)

/-- The pair v gives the restriction of s to n, followed by the entry of s at n. -/
fol_def assignmentSplit over SetTheory : formula of 3 := fun n s v =>
  ∃ t y, graphRestriction(s, n, t) ∧ valueAt(s, n, y) ∧ orderedPair(t, y, v)

end SetTheory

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

/-- The union of the assignment sets indexed by ω contains exactly the finite assignments. -/
fol_theorem exists_finiteAssignmentSet : ZF ⊢ ∀ a, ∃ t, finiteAssignmentSet(a, t) := by
  pintro a
  pcases exists_omega with ⟨w, hw⟩
  phave collection : ∃ g, functionOn(g, w) ∧
      ∀ m rows, valueAt(g, m, rows) ↔ (assignmentSet(a, m, rows) ∧ m ∈ w)
  · papply (functionGraph_exists (fun m rows => assignmentSet(a, m, rows)))[w]
    pintro m member
    pcases assignmentSet_exists[a, m] with ⟨rows, hrows⟩
    pexists rows
    pconstructor
    · pexact hrows
    · pintro other hother
      papply ZF.extensionality[other, rows]
      pintro p
      pcases hrows[p] with ⟨decodeRows, encodeRows⟩
      pcases hother[p] with ⟨decodeOther, encodeOther⟩
      pconstructor
      · pintro hp
        papply encodeRows
        papply decodeOther
        pexact hp
      · pintro hp
        papply encodeOther
        papply decodeRows
        pexact hp
  pcases collection with ⟨g, hg, graph⟩
  phave union : ∃ t, iUnion(g, w, t)
  · papply iUnion_exists[g, w]
    pexact hg
  pcases union with ⟨t, ht⟩
  pexists t
  pintro p
  pcases ht[p] with ⟨fromUnion, intoUnion⟩
  pconstructor
  · pintro hp
    phave witnessed : ∃ m rows, m ∈ w ∧ valueAt(g, m, rows) ∧ p ∈ rows
    · papply fromUnion
      pexact hp
    pcases witnessed with ⟨m, rows, hm, value, inRows⟩
    phave stage : assignmentSet(a, m, rows) ∧ m ∈ w
    · papply graph[m, rows]
      pexact value
    pcases stage with ⟨hrows, _⟩
    pexists m
    pconstructor
    · papply hw[m]
      pexact hm
    · papply hrows[p]
      pexact inRows
  · pintro hp
    pcases hp with ⟨m, finite, assigned⟩
    pcases assignmentSet_exists[a, m] with ⟨rows, hrows⟩
    phave hm : m ∈ w
    · papply hw[m]
      pexact finite
    papply intoUnion
    pexists m
    pexists rows
    pconstructor
    · pexact hm
    · pconstructor
      · papply graph[m, rows]
        pconstructor
        · pexact hrows
        · pexact hm
      · papply hrows[p]
        pexact assigned

/-- The same function graph has the same domain in both assignments. -/
fol_theorem assignment_length_unique : ZF ⊢ ∀ a p m k,
    assignment(a, m, p) → assignment(a, k, p) → m = k := by
  pintro a p m k first second
  pcases first with ⟨graphM, _⟩
  pcases second with ⟨graphK, _⟩
  pcases graphM with ⟨readM, totalM⟩
  pcases graphK with ⟨readK, totalK⟩
  papply ZF.extensionality[m, k]
  pintro i
  pconstructor
  · pintro hi
    phave hasValue : ∃ x, valueAt(p, i, x) ∧ ∀ z, valueAt(p, i, z) → z = x
    · papply totalM[i]
      pexact hi
    pcases hasValue with ⟨x, lookup, _⟩
    pcases lookup with ⟨pair, inGraph, encoded⟩
    phave found : ∃ j y, j ∈ k ∧ orderedPair(j, y, pair)
    · papply readK[pair]
      pexact inGraph
    pcases found with ⟨j, y, hj, decoded⟩
    phave eq : i = j ∧ x = y
    · papply orderedPair_inj[i, x, j, y, pair]
      · pexact encoded
      · pexact decoded
    pcases eq with ⟨same, _⟩
    psubst same
    pexact hj
  · pintro hi
    phave hasValue : ∃ x, valueAt(p, i, x) ∧ ∀ z, valueAt(p, i, z) → z = x
    · papply totalK[i]
      pexact hi
    pcases hasValue with ⟨x, lookup, _⟩
    pcases lookup with ⟨pair, inGraph, encoded⟩
    phave found : ∃ j y, j ∈ m ∧ orderedPair(j, y, pair)
    · papply readM[pair]
      pexact inGraph
    pcases found with ⟨j, y, hj, decoded⟩
    phave eq : i = j ∧ x = y
    · papply orderedPair_inj[i, x, j, y, pair]
      · pexact encoded
      · pexact decoded
    pcases eq with ⟨same, _⟩
    psubst same
    pexact hj

/-- A restriction and the final entry determine an assignment on a successor domain. -/
fol_theorem assignment_eq_of_same_split : ZF ⊢ ∀ a n m s r v,
    successor(n, m) → assignment(a, m, s) → assignment(a, m, r) →
    assignmentSplit(n, s, v) → assignmentSplit(n, r, v) → s = r := by
  pintro a n m s r v succ hs hr splitS splitR
  pcases splitS with ⟨t, y, ht, atS, pairS⟩
  pcases splitR with ⟨u, z, hu, atR, pairR⟩
  pcases ht with ⟨_, valuesS⟩
  pcases hu with ⟨_, valuesR⟩
  pcases hs with ⟨graphS, _⟩
  pcases hr with ⟨graphR, _⟩
  phave coords : t = u ∧ y = z
  · papply orderedPair_inj[t, y, u, z, v]
    · pexact pairS
    · pexact pairR
  pcases coords with ⟨sameRestriction, sameLast⟩
  phave last : valueAt(r, n, y)
  · psubst sameLast
    pexact atR
  phave index : n ∈ m
  · papply successor_mem_self[n, m]
    pexact succ
  phave agrees : ∀ j x, j ∈ m → (valueAt(s, j, x) ↔ valueAt(r, j, x))
  · pintro j x hj
    phave position : j ∈ n ∨ j = n
    · papply succ[j]
      pexact hj
    pcases position with earlier | final
    · phave matchS : valueAt(t, j, x) ↔ valueAt(s, j, x)
      · papply valuesS[j, x]
        pexact earlier
      phave matchR : valueAt(u, j, x) ↔ valueAt(r, j, x)
      · papply valuesR[j, x]
        pexact earlier
      pconstructor
      · pintro hx
        papply matchR
        prw [← sameRestriction]
        papply matchS
        pexact hx
      · pintro hx
        papply matchS
        psubst sameRestriction
        papply matchR
        pexact hx
    · psubst final
      pconstructor
      · pintro hx
        phave same : x = y
        · papply valueAt_unique[s, m, n, x, y]
          · pexact graphS
          · pexact index
          · pexact hx
          · pexact atS
        psubst same
        pexact last
      · pintro hx
        phave same : x = y
        · papply valueAt_unique[r, m, n, x, y]
          · pexact graphR
          · pexact index
          · pexact hx
          · pexact last
        psubst same
        pexact atS
  phave subsetS : ∀ p, p ∈ s → p ∈ r
  · papply graph_subset_of_values[s, r, m]
    · pexact graphS
    · pintro j x hj hx
      phave agreement : valueAt(s, j, x) ↔ valueAt(r, j, x)
      · papply agrees[j, x]
        pexact hj
      papply agreement
      pexact hx
  phave subsetR : ∀ p, p ∈ r → p ∈ s
  · papply graph_subset_of_values[r, s, m]
    · pexact graphR
    · pintro j x hj hx
      phave agreement : valueAt(s, j, x) ↔ valueAt(r, j, x)
      · papply agrees[j, x]
        pexact hj
      papply agreement
      pexact hx
  papply ZF.extensionality[s, r]
  pintro p
  pconstructor
  · pexact subsetS[p]
  · pexact subsetR[p]

end ZF

end FOL

end
