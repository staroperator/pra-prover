module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function.Assignment
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Choice

/-!
# Infinite cardinal products, indexed unions, and finite assignments in ZFC

This module establishes the cardinal arithmetic of infinite initial ordinals in ZFC needed for
bounding constructible levels and Skolem hulls: every infinite cardinal `k` satisfies `k × k ≈ k`,
unions indexed by `k` of sets of size at most `k` have size at most `k`, and the set of all
finite assignments over a set of size at most `k` also injects into `k`.
-/

pra

namespace FOL

/-!
## Products and indexed unions
- `ZFC.indexed_union_injectsInto_product` embeds an indexed union into the product of its index
  set with a uniform size bound on the fibers.
- `ZFC.cartesianProduct_injectsInto` combines injections on both factors of a Cartesian product.
- `ZFC.union_injectsInto_of_square` bounds a binary union by `k` whenever `k × k` injects into `k`.
-/

namespace ZFC

open SetTheory

/-- An indexed union embeds into the product of its index set and a uniform size bound. -/
fol_theorem indexed_union_injectsInto_product (P : formula of 2) : ZFC ⊢ ∀ i b k c,
    (∀ j, j ∈ i → ∃ a, P(j, a) ∧ ∀ r, P(j, r) → r = a) →
    (∀ x, x ∈ b ↔ ∃ j a, j ∈ i ∧ P(j, a) ∧ x ∈ a) → cartesianProduct(i, k, c) →
    (∀ j a, j ∈ i → P(j, a) → injectsInto(a, k)) → injectsInto(b, c) := by
  pintro i b k c stages membership product smaller
  phave sameStage : ∀ j a r, j ∈ i → P(j, a) → P(j, r) → a = r
  · pintro j a r hj ha hr
    pcases stages(j)[hj] with ⟨s, _, unique⟩
    psubst unique(a)[ha]
    pexact eq_symm[unique(r)[hr]]
  pcases ZF.exists_cartesianProduct(b, k) with ⟨pairs, allPairs⟩
  pcases ZF.powerSet(pairs) with ⟨graphs, graphsPower⟩
  phave chosen : ∃ g, functionOn g i ∧ ∀ j f,
      j ∈ i → valueAt g j f → f ∈ graphs ∧
        ∃ a, P(j, a) ∧ injectiveGraph(f, a, k)
  · papply (ZFC.exists_choice_graph
        (fun j f => ∃ a, P(j, a) ∧ injectiveGraph(f, a, k)))(i, graphs)
    pintro j hj
    pcases stages(j)[hj] with ⟨a, ha, _⟩
    pcases smaller(j, a)[hj, ha] with ⟨f, hf, into, distinct⟩
    pexists f
    pconstructor
    · papply graphsPower(f)
      pintro v hv
      pcases and_left[hf](v)[hv] with ⟨x, y, hx, pair⟩
      phave xb : x ∈ b := and_right[membership(x), ⟨j, a, hj, ha, hx⟩]
      phave yk : y ∈ k := into(x, y)[hx, ZF.valueAt_of_orderedPair(f, x, y, v)[hv, pair]]
      pexact and_right[allPairs(v), ⟨x, y, xb, yk, pair⟩]
    · pexact ⟨a, ha, hf, into, distinct⟩
  pcases chosen with ⟨g, hg, values⟩
  phave graph : ∃ h, functionOn h b ∧ ∀ x v, x ∈ b → valueAt h x v →
      v ∈ c ∧ ∃ j f y a, j ∈ i ∧ valueAt g j f ∧
        P(j, a) ∧ x ∈ a ∧ valueAt f x y ∧ orderedPair j y v
  · papply (ZFC.exists_choice_graph (fun x v => ∃ j f y a, j ∈ i ∧ valueAt g j f ∧
        P(j, a) ∧ x ∈ a ∧ valueAt f x y ∧ orderedPair j y v))(b, c)
    pintro x hx
    pcases and_left[membership(x), hx] with ⟨j, a, hj, ha, inA⟩
    pcases and_right[hg](j)[hj] with ⟨f, read, _⟩
    pcases values(j, f)[hj, read] with ⟨_, r, hr, injective⟩
    phave inR : x ∈ r
    · prw [← sameStage(j, a, r)[hj, ha, hr]]
      pexact inA
    pcases injective with ⟨⟨_, total⟩, into, _⟩
    pcases total(x)[inR] with ⟨y, val, _⟩
    pcases ZF.orderedPair_exists(j, y) with ⟨v, pair⟩
    pexists v
    pconstructor
    · pexact and_right[product(v), ⟨j, y, hj, into(x, y)[inR, val], pair⟩]
    · pexact ⟨j, f, y, a, hj, read, ha, inA, val, pair⟩
  pcases graph with ⟨h, hh, read⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x v hx hxv
      pexact and_left[read(x, v)[hx, hxv]]
    · pintro x z v hx hz hxv hzv
      pcases read(x, v)[hx, hxv] with ⟨_, j, f, y, a, hj, fx, levelX, inX, yx, pairX⟩
      pcases read(z, v)[hz, hzv] with ⟨_, l, q, w, d, _, fz, levelZ, inZ, yz, pairZ⟩
      pcases ZF.orderedPair_inj(j, y, l, w, v)[pairX, pairZ] with ⟨sameIndex, sameValue⟩
      prw [← sameIndex] at fz
      prw [← sameIndex] at levelZ
      phave sameGraph : f = q := ZF.valueAt_unique(g, i, j, f, q)[hg, hj, fx, fz]
      phave sameLevel : a = d := sameStage(j, a, d)[hj, levelX, levelZ]
      pcases values(j, f)[hj, fx] with ⟨_, r, hr, _, _, distinct⟩
      phave same : r = a := sameStage(j, r, a)[hj, hr, levelX]
      prw [← same] at inX
      prw [← sameLevel, ← same] at inZ
      prw [← sameGraph, ← sameValue] at yz
      pexact distinct(x, z, y)[inX, inZ, yx, yz]

/-- Two injections give an injection between the corresponding Cartesian products. -/
fol_theorem cartesianProduct_injectsInto : ZFC ⊢ ∀ a b c d p q,
    cartesianProduct(a, b, p) → cartesianProduct(c, d, q) →
    injectsInto(a, c) → injectsInto(b, d) → injectsInto(p, q) := by
  pexact ZF.cartesianProduct_injectsInto

/-- A pairing injection bounds the union of two sets that each inject into its target. -/
fol_theorem union_injectsInto_of_square : ZFC ⊢ ∀ a b u w k q,
    union a b u → omega(w) → injectsInto(w, k) →
    injectsInto(a, k) → injectsInto(b, k) → cartesianProduct(k, k, q) →
    injectsInto(q, k) → injectsInto(u, k) := by
  pintro a b u w k q hu numbers wInto aInto bInto square qInto
  pcases ZF.unorderedPair_exists(a, b) with ⟨d, pair⟩
  pcases ZF.exists_cartesianProduct(d, k) with ⟨p, product⟩
  papply ZF.injectsInto_trans(u, p, k)
  · papply (indexed_union_injectsInto_product (fun i s => s = i))(d, u, k, p)
    · pintro i hi
      pexists i
      pconstructor
      · prefl
      · pintro r ri
        pexact ri
    · pintro x
      pconstructor
      · pintro hx
        pcases and_left[hu(x), hx] with ha | hb
        · pexact ⟨a, a, ZF.unorderedPair_mem_left(a, b, d)[pair], rfl, ha⟩
        · pexact ⟨b, b, ZF.unorderedPair_mem_right(a, b, d)[pair], rfl, hb⟩
      · pintro ⟨i, s, hi, same, hx⟩
        papply hu(x)
        pcases ZF.unorderedPair_mem_cases(a, b, d, i)[pair, hi] with eq | eq
        · prw [same, eq] at hx
          pexact or_left[hx]
        · prw [same, eq] at hx
          pexact or_right[hx]
    · pexact product
    · pintro i s hi same
      psubst same
      pcases ZF.unorderedPair_mem_cases(a, b, d, i)[pair, hi] with eq | eq
      · psubst eq
        pexact aInto
      · psubst eq
        pexact bInto
  · papply ZF.injectsInto_trans(p, q, k)
    · papply cartesianProduct_injectsInto(d, k, k, k, p, q)[product, square]
      · pexact ZF.injectsInto_trans(d, w, k)[
          ZF.unorderedPair_injectsInto_omega(a, b, d, w)[pair, numbers], wInto]
      · papply ZF.injectsInto_of_subset(k, k)
        pintro x hx
        pexact hx
    · pexact qInto

/-!
## The square of an infinite cardinal
- `ZFC.infinite_cardinal_square_injectsInto` states that `k × k` injects into `k` for every
  infinite cardinal `k`.
-/

/-- The square of an infinite initial ordinal injects into the ordinal itself. -/
fol_theorem infinite_cardinal_square_injectsInto : ZFC ⊢ ∀ k q,
    cardinal(k) → infinite(k) → cartesianProduct(k, k, q) → injectsInto(q, k) := by
  pintro k q cardinalK infiniteK productK
  pexact ZF.infinite_cardinal_square_injectsInto(k, q)[ZFC.AC, cardinalK, infiniteK, productK]

/-!
## Cardinality of finite assignment sets
- `ZFC.successor_assignmentSet_injectsInto_product` splits an assignment on `n + 1` into its
  restriction to `n` and its last value.
- `ZFC.assignmentSet_injectsInto_of_square` and `ZFC.finiteAssignmentSet_injectsInto_of_square`
  prove that `a^n` and `⋃_{n < ω} a^n` inject into `k` whenever `a` and `ω` inject into `k` and
  `k × k` injects into `k`.
-/

/-- An assignment on a successor ordinal injects into the product of restrictions and values. -/
fol_theorem successor_assignmentSet_injectsInto_product : ZFC ⊢ ∀ a n m b d c,
    successor n m → assignmentSet(a, n, b) → assignmentSet(a, m, d) →
    cartesianProduct(b, a, c) → injectsInto(d, c) := by
  pintro a n m b d c succ earlier later product
  phave graph : ∃ h, functionOn h d ∧ ∀ s v, s ∈ d → valueAt h s v →
      v ∈ c ∧ assignmentSplit(n, s, v)
  · papply (ZFC.exists_choice_graph (fun s v => assignmentSplit(n, s, v)))(d, c)
    pintro s hs
    pcases and_left[later(s), hs] with ⟨whole, range⟩
    phave existsRestriction : ∃ t, functionOn t n ∧
        ∀ j x, valueAt t j x ↔ j ∈ n ∧ valueAt s j x
    · papply ZF.functionOn_restrict(s, m, n)
      · pexact whole
      · pintro j hj
        pexact and_right[succ(j), or_left[hj]]
    pcases existsRestriction with ⟨t, ht, lookups⟩
    pcases and_right[whole](n)[ZF.successor_mem_self(n, m)[succ]] with ⟨y, value, _⟩
    pcases ZF.orderedPair_exists(t, y) with ⟨v, pair⟩
    pexists v
    pconstructor
    · papply product(v)
      pexists t, y
      pconstructor
      · papply earlier(t)
        pconstructor
        · pexact ht
        · pintro j x htx
          pexact range(j, x)[and_right[and_left[lookups(j, x), htx]]]
      · pexact ⟨range(n, y)[value], pair⟩
    · pexists t, y
      pconstructor
      · pconstructor
        · pexact ht
        · pintro j x hj
          pconstructor
          · pintro htx
            pexact and_right[and_left[lookups(j, x), htx]]
          · pintro hsx
            pexact and_right[lookups(j, x), ⟨hj, hsx⟩]
      · pexact ⟨value, pair⟩
  pcases graph with ⟨h, hh, read⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro s v hs hsv
      pexact and_left[read(s, v)[hs, hsv]]
    · pintro s r v hs hr hsv hrv
      phave splitS := and_right[read(s, v)[hs, hsv]]
      phave splitR := and_right[read(r, v)[hr, hrv]]
      pexact ZF.assignment_eq_of_same_split(a, n, m, s, r, v)[succ, and_left[later(s), hs],
          and_left[later(r), hr], splitS, splitR]

/-- A pairing injection bounds each set of assignments of one finite length. -/
fol_theorem assignmentSet_injectsInto_of_square : ZFC ⊢ ∀ a k q,
    (∃ x, x ∈ k) → injectsInto(a, k) → cartesianProduct(k, k, q) → injectsInto(q, k) →
    ∀ n, finiteOrdinal n → ∀ b, assignmentSet(a, n, b) → injectsInto(b, k) := by
  pintro a k q ⟨v, hv⟩ aInto square qInto n fn
  pinduction n using ZF.finiteOrdinal_induction
  · pintro e he b rows
    phave emptyRows : ∀ s, s ∈ b → s = e
    · pintro s hs
      pcases and_left[rows(s), hs] with ⟨⟨entries, _⟩, _⟩
      papply ZF.eq_of_empty(s, e)
      · pintro p hp
        pcases entries(p)[hp] with ⟨i, x, hi, _⟩
        pexact he(i)[hi]
      · pexact he
    phave graph : ∃ f, functionOn f b ∧
        ∀ s u, s ∈ b → valueAt f s u → u ∈ k ∧ u = v
    · papply (ZFC.exists_choice_graph (fun s u => u = v))(b, k)
      pintro s hs
      pexact ⟨v, hv, rfl⟩
    pcases graph with ⟨f, hf, read⟩
    pexists f
    pconstructor
    · pexact hf
    · pconstructor
      · pintro s u hs hsu
        pexact and_left[read(s, u)[hs, hsu]]
      · pintro s r u hs hr hsu hru
        psubst emptyRows(s)[hs]
        pexact eq_symm[emptyRows(r)[hr]]
  · pintro n m finite succ previous d later
    pcases ZF.assignmentSet_exists(a, n) with ⟨b, earlier⟩
    pcases ZF.exists_cartesianProduct(b, a) with ⟨c, product⟩
    papply ZF.injectsInto_trans(d, c, k)
    · pexact successor_assignmentSet_injectsInto_product(..)[succ, earlier, later, product]
    · papply ZF.injectsInto_trans(c, q, k)
      · pexact cartesianProduct_injectsInto(..)[product, square, previous(b)[earlier], aInto]
      · pexact qInto
  · pexact fn

/-- A pairing injection and an injection of ω bound all finite assignments together. -/
fol_theorem finiteAssignmentSet_injectsInto_of_square : ZFC ⊢ ∀ a t w k q,
    finiteAssignmentSet(a, t) → omega(w) → injectsInto(w, k) →
    injectsInto(a, k) → cartesianProduct(k, k, q) → injectsInto(q, k) → injectsInto(t, k) := by
  pintro a t w k q assignments numbers wInto aInto square qInto
  phave inhabited : ∃ x, x ∈ k
  · pcases ZF.emptySet with ⟨e, he⟩
    phave ew : e ∈ w := and_right[numbers(e), ZF.finiteOrdinal_empty(e)[he]]
    pcases wInto with ⟨f, ⟨_, total⟩, into, _⟩
    pcases total(e)[ew] with ⟨x, fx, _⟩
    pexact ⟨x, into(e, x)[ew, fx]⟩
  pcases ZF.exists_cartesianProduct(w, k) with ⟨p, product⟩
  papply ZF.injectsInto_trans(t, p, k)
  · papply (indexed_union_injectsInto_product (fun n b => assignmentSet(a, n, b)))(w, t, k, p)
    · pintro n hn
      pcases ZF.assignmentSet_exists(a, n) with ⟨b, hb⟩
      pexists b
      pconstructor
      · pexact hb
      · pintro d hd
        papply ZF.extensionality(d, b)
        pintro s
        pconstructor
        · pintro hs
          pexact and_right[hb(s), and_left[hd(s), hs]]
        · pintro hs
          pexact and_right[hd(s), and_left[hb(s), hs]]
    · pintro s
      pconstructor
      · pintro hs
        pcases and_left[assignments(s), hs] with ⟨n, hn, assigned⟩
        pcases ZF.assignmentSet_exists(a, n) with ⟨b, hb⟩
        pexact ⟨n, b, and_right[numbers(n), hn], hb, and_right[hb(s), assigned]⟩
      · pintro ⟨n, b, hn, hb, hs⟩
        pexact and_right[assignments(s), ⟨n, and_left[numbers(n), hn], and_left[hb(s), hs]⟩]
    · pexact product
    · pintro n b hn hb
      phave bounds := assignmentSet_injectsInto_of_square(a, k, q)[inhabited, aInto, square, qInto]
      pexact bounds(n)[and_left[numbers(n), hn]](b)[hb]
  · papply ZF.injectsInto_trans(p, q, k)
    · papply cartesianProduct_injectsInto(w, k, k, k, p, q)[product, square, wInto]
      papply ZF.injectsInto_of_subset(k, k)
      pintro x hx
      pexact hx
    · pexact qInto

end ZFC

end FOL

end
