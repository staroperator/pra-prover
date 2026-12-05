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
  ∀ s, s ∈ rows ↔ assignment a n s

/-- The set of assignment graphs of all finite lengths with values in a. -/
fol_def finiteAssignmentSet over SetTheory : formula of 2 := fun a t =>
  ∀ p, p ∈ t ↔ ∃ m, finiteOrdinal m ∧ assignment a m p

/-- The pair v gives the restriction of s to n, followed by the entry of s at n. -/
fol_def assignmentSplit over SetTheory : formula of 3 := fun n s v =>
  ∃ t y, graphRestriction(s, n, t) ∧ valueAt s n y ∧ orderedPair t y v

end SetTheory

namespace ZF

open SetTheory

/-- All the graphs from `n` to `a` form a set. -/
fol_theorem assignmentSet_exists : ZF ⊢ ∀ a n, ∃ rows, assignmentSet(a, n, rows) := by
  pintro a n
  phave unorderedPair_subset : ∀ d x y p,
    x ∈ d → y ∈ d → unorderedPair x y p → ∀ u, u ∈ p → u ∈ d
  · pintro d x y p hx hy hp u hu
    pcases unorderedPair_mem_cases(x, y, p, u)[hp, hu] with eq | eq
    · psubst eq
      pexact hx
    · psubst eq
      pexact hy
  pcases unorderedPair_exists(a, n) with ⟨u, hu⟩
  pcases ZF.unionSet(u) with ⟨d, hd⟩
  phave ha : ∀ x, x ∈ a → x ∈ d
  · pintro x hx
    pexact and_right[hd(x), ⟨a, unorderedPair_mem_left(a, n, u)[hu], hx⟩]
  phave hn : ∀ i, i ∈ n → i ∈ d
  · pintro i hi
    pexact and_right[hd(i), ⟨n, unorderedPair_mem_right(a, n, u)[hu], hi⟩]
  pcases ZF.powerSet(d) with ⟨p, hp⟩
  pcases ZF.powerSet(p) with ⟨q, hq⟩
  pcases ZF.powerSet(q) with ⟨r, hr⟩
  papply (separate_bounded_predicate
    (fun s => functionOn s n ∧ ∀ i x, valueAt s i x → x ∈ a))(r)
  pintro s ⟨⟨entries, _⟩, range⟩
  papply hr(s)
  pintro k hk
  pcases entries(k)[hk] with ⟨i, x, hi, pair⟩
  phave hid := hn(i)[hi]
  phave hxd := ha(x)[range(i, x)[valueAt_of_orderedPair(s, i, x, k)[hk, pair]]]
  pcases pair with ⟨l, m, hl, hm, hpair⟩
  phave hlp := and_right[hp(l), unorderedPair_subset(d, i, i, l)[hid, hid, hl]]
  phave hmp := and_right[hp(m), unorderedPair_subset(d, i, x, m)[hid, hxd, hm]]
  pexact and_right[hq(k), unorderedPair_subset(p, l, m, k)[hlp, hmp, hpair]]

/-- The union of the assignment sets indexed by ω contains exactly the finite assignments. -/
fol_theorem exists_finiteAssignmentSet : ZF ⊢ ∀ a, ∃ t, finiteAssignmentSet(a, t) := by
  pintro a
  pcases exists_omega with ⟨w, hw⟩
  phave collection : ∃ g, functionOn g w ∧
      ∀ m rows, valueAt g m rows ↔ assignmentSet(a, m, rows) ∧ m ∈ w
  · papply (functionGraph_exists (fun m rows => assignmentSet(a, m, rows)))(w)
    pintro m member
    pcases assignmentSet_exists(a, m) with ⟨rows, hrows⟩
    pexists rows
    pconstructor
    · pexact hrows
    · pintro other hother
      papply ZF.extensionality(other, rows)
      pintro p
      pconstructor
      · pintro hp
        pexact and_right[hrows(p), and_left[hother(p), hp]]
      · pintro hp
        pexact and_right[hother(p), and_left[hrows(p), hp]]
  pcases collection with ⟨g, hg, graph⟩
  pcases iUnion_exists(g, w)[hg] with ⟨t, ht⟩
  pexists t
  pintro p
  pconstructor
  · pintro hp
    pcases and_left[ht(p), hp] with ⟨m, rows, hm, value, inRows⟩
    pcases and_left[graph(m, rows), value] with ⟨hrows, _⟩
    pexact ⟨m, and_left[hw(m), hm], and_left[hrows(p), inRows]⟩
  · pintro ⟨m, finite, assigned⟩
    pcases assignmentSet_exists(a, m) with ⟨rows, hrows⟩
    phave hm := and_right[hw(m), finite]
    pexact and_right[ht(p), ⟨m, rows, hm, and_right[graph(m, rows), ⟨hrows, hm⟩],
        and_right[hrows(p), assigned]⟩]

/-- The same function graph has the same domain in both assignments. -/
fol_theorem assignment_length_unique : ZF ⊢ ∀ a p m k,
    assignment a m p → assignment a k p → m = k := by
  pintro a p m k ⟨⟨readM, totalM⟩, _⟩ ⟨⟨readK, totalK⟩, _⟩
  papply ZF.extensionality(m, k)
  pintro i
  pconstructor
  · pintro hi
    pcases totalM(i)[hi] with ⟨x, ⟨pair, inGraph, encoded⟩, _⟩
    pcases readK(pair)[inGraph] with ⟨j, y, hj, decoded⟩
    pcases orderedPair_inj(i, x, j, y, pair)[encoded, decoded] with ⟨same, _⟩
    psubst same
    pexact hj
  · pintro hi
    pcases totalK(i)[hi] with ⟨x, ⟨pair, inGraph, encoded⟩, _⟩
    pcases readM(pair)[inGraph] with ⟨j, y, hj, decoded⟩
    pcases orderedPair_inj(i, x, j, y, pair)[encoded, decoded] with ⟨same, _⟩
    psubst same
    pexact hj

/-- A restriction and the final entry determine an assignment on a successor domain. -/
fol_theorem assignment_eq_of_same_split : ZF ⊢ ∀ a n m s r v,
    successor n m → assignment a m s → assignment a m r →
    assignmentSplit(n, s, v) → assignmentSplit(n, r, v) → s = r := by
  pintro a n m s r v succ ⟨graphS, _⟩ ⟨graphR, _⟩ ⟨t, y, ⟨_, valuesS⟩, atS, pairS⟩
    ⟨u, z, ⟨_, valuesR⟩, atR, pairR⟩
  pcases orderedPair_inj(t, y, u, z, v)[pairS, pairR] with ⟨sameRestriction, sameLast⟩
  phave last : valueAt r n y
  · psubst sameLast
    pexact atR
  phave index := successor_mem_self(n, m)[succ]
  phave agrees : ∀ j x, j ∈ m → (valueAt s j x ↔ valueAt r j x)
  · pintro j x hj
    pcases and_left[succ(j), hj] with earlier | final
    · phave matchS := valuesS(j, x)[earlier]
      phave matchR := valuesR(j, x)[earlier]
      prw [sameRestriction] at matchS
      pconstructor
      · pintro hx
        pexact and_left[matchR, and_right[matchS, hx]]
      · pintro hx
        pexact and_left[matchS, and_right[matchR, hx]]
    · psubst final
      pconstructor
      · pintro hx
        psubst valueAt_unique(s, m, n, x, y)[graphS, index, hx, atS]
        pexact last
      · pintro hx
        psubst valueAt_unique(r, m, n, x, y)[graphR, index, hx, last]
        pexact atS
  phave subsetS : ∀ p, p ∈ s → p ∈ r
  · papply graph_subset_of_values(s, r, m)[graphS]
    pintro j x hj hx
    pexact and_left[agrees(j, x)[hj], hx]
  phave subsetR : ∀ p, p ∈ r → p ∈ s
  · papply graph_subset_of_values(r, s, m)[graphR]
    pintro j x hj hx
    pexact and_right[agrees(j, x)[hj], hx]
  papply ZF.extensionality(s, r)
  pintro p
  pconstructor
  · pexact subsetS(p)
  · pexact subsetR(p)

end ZF

end FOL

end
