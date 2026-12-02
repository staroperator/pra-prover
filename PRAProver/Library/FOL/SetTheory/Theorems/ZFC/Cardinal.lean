module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function.Assignment
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Choice

/-!
# Infinite cardinal products, ordinal covers, and finite assignments in ZFC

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
    phave existsStage : ∃ s, P(j, s) ∧ ∀ z, P(j, z) → z = s
    · papply stages[j]
      pexact hj
    pcases existsStage with ⟨s, _, unique⟩
    phave same : a = s
    · papply unique[a]
      pexact ha
    psubst same
    psymm
    papply unique[r]
    pexact hr
  pcases ZF.exists_cartesianProduct[b, k] with ⟨pairs, allPairs⟩
  pcases ZF.powerSet[pairs] with ⟨graphs, graphsPower⟩
  phave chosen : ∃ g, functionOn(g, i) ∧ ∀ j f,
      j ∈ i → valueAt(g, j, f) → f ∈ graphs ∧
        ∃ a, P(j, a) ∧ injectiveGraph(f, a, k)
  · papply (ZFC.exists_choice_graph
        (fun j f => ∃ a, P(j, a) ∧ injectiveGraph(f, a, k)))[i, graphs]
    pintro j hj
    phave existsStage : ∃ a, P(j, a) ∧ ∀ r, P(j, r) → r = a
    · papply stages[j]
      pexact hj
    pcases existsStage with ⟨a, ha, _⟩
    phave inj : injectsInto(a, k)
    · papply smaller[j, a]
      · pexact hj
      · pexact ha
    pcases inj with ⟨f, hf, into, distinct⟩
    pexists f
    pconstructor
    · papply graphsPower[f]
      pintro v hv
      pcases hf with ⟨entries, _⟩
      phave entry : ∃ x y, x ∈ a ∧ orderedPair(x, y, v)
      · papply entries[v]
        pexact hv
      pcases entry with ⟨x, y, hx, pair⟩
      papply allPairs[v]
      pexists x
      pexists y
      pconstructor
      · papply membership[x]
        pexists j
        pexists a
        pconstructor
        · pexact hj
        · pconstructor
          · pexact ha
          · pexact hx
      · pconstructor
        · papply into[x, y]
          · pexact hx
          · papply ZF.valueAt_of_orderedPair[f, x, y, v]
            · pexact hv
            · pexact pair
        · pexact pair
    · pexists a
      pconstructor
      · pexact ha
      · pconstructor
        · pexact hf
        · pconstructor
          · pexact into
          · pexact distinct
  pcases chosen with ⟨g, hg, values⟩
  phave graph : ∃ h, functionOn(h, b) ∧ ∀ x v, x ∈ b → valueAt(h, x, v) →
      v ∈ c ∧ (∃ j f y a, j ∈ i ∧ valueAt(g, j, f) ∧
        P(j, a) ∧ x ∈ a ∧ valueAt(f, x, y) ∧ orderedPair(j, y, v))
  · papply (ZFC.exists_choice_graph (fun x v => ∃ j f y a, j ∈ i ∧ valueAt(g, j, f) ∧
        P(j, a) ∧ x ∈ a ∧ valueAt(f, x, y) ∧ orderedPair(j, y, v)))[b, c]
    pintro x hx
    phave occurs : ∃ j a, j ∈ i ∧ P(j, a) ∧ x ∈ a
    · papply membership[x]
      pexact hx
    pcases occurs with ⟨j, a, hj, ha, inA⟩
    pcases hg with ⟨_, total⟩
    phave hasGraph : ∃ f, valueAt(g, j, f) ∧ ∀ q, valueAt(g, j, q) → q = f
    · papply total[j]
      pexact hj
    pcases hasGraph with ⟨f, read, _⟩
    phave selected : f ∈ graphs ∧ ∃ r, P(j, r) ∧ injectiveGraph(f, r, k)
    · papply values[j, f]
      · pexact hj
      · pexact read
    pcases selected with ⟨_, r, hr, injective⟩
    phave same : a = r
    · papply sameStage[j, a, r]
      · pexact hj
      · pexact ha
      · pexact hr
    phave inR : x ∈ r
    · prw [← same]
      pexact inA
    pcases injective with ⟨domain, into, _⟩
    pcases domain with ⟨_, total⟩
    phave output : ∃ y, valueAt(f, x, y) ∧ ∀ u, valueAt(f, x, u) → u = y
    · papply total[x]
      pexact inR
    pcases output with ⟨y, val, _⟩
    pcases ZF.orderedPair_exists[j, y] with ⟨v, pair⟩
    pexists v
    pconstructor
    · papply product[v]
      pexists j
      pexists y
      pconstructor
      · pexact hj
      · pconstructor
        · papply into[x, y]
          · pexact inR
          · pexact val
        · pexact pair
    · pexists j
      pexists f
      pexists y
      pexists a
      pconstructor
      · pexact hj
      · pconstructor
        · pexact read
        · pconstructor
          · pexact ha
          · pconstructor
            · pexact inA
            · pconstructor
              · pexact val
              · pexact pair
  pcases graph with ⟨h, hh, read⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro x v hx hxv
      phave info : v ∈ c ∧ (∃ j f y a, j ∈ i ∧ valueAt(g, j, f) ∧
          P(j, a) ∧ x ∈ a ∧ valueAt(f, x, y) ∧ orderedPair(j, y, v))
      · papply read[x, v]
        · pexact hx
        · pexact hxv
      pcases info with ⟨inProduct, _⟩
      pexact inProduct
    · pintro x z v hx hz hxv hzv
      phave infoX : v ∈ c ∧ (∃ j f y a, j ∈ i ∧ valueAt(g, j, f) ∧
          P(j, a) ∧ x ∈ a ∧ valueAt(f, x, y) ∧ orderedPair(j, y, v))
      · papply read[x, v]
        · pexact hx
        · pexact hxv
      phave infoZ : v ∈ c ∧ (∃ j f y a, j ∈ i ∧ valueAt(g, j, f) ∧
          P(j, a) ∧ z ∈ a ∧ valueAt(f, z, y) ∧ orderedPair(j, y, v))
      · papply read[z, v]
        · pexact hz
        · pexact hzv
      pcases infoX with ⟨_, j, f, y, a, hj, fx, levelX, inX, yx, pairX⟩
      pcases infoZ with ⟨_, l, q, w, d, _, fz, levelZ, inZ, yz, pairZ⟩
      phave coords : j = l ∧ y = w
      · papply ZF.orderedPair_inj[j, y, l, w, v]
        · pexact pairX
        · pexact pairZ
      pcases coords with ⟨sameIndex, sameValue⟩
      phave sameGraph : f = q
      · papply ZF.valueAt_unique[g, i, j, f, q]
        · pexact hg
        · pexact hj
        · pexact fx
        · psubst sameIndex
          pexact fz
      phave sameLevel : a = d
      · papply sameStage[j, a, d]
        · pexact hj
        · pexact levelX
        · psubst sameIndex
          pexact levelZ
      phave selected : f ∈ graphs ∧ ∃ r, P(j, r) ∧ injectiveGraph(f, r, k)
      · papply values[j, f]
        · pexact hj
        · pexact fx
      pcases selected with ⟨_, r, hr, injective⟩
      phave same : r = a
      · papply sameStage[j, r, a]
        · pexact hj
        · pexact hr
        · pexact levelX
      pcases injective with ⟨_, _, distinct⟩
      papply distinct[x, z, y]
      · psubst same
        pexact inX
      · psubst same
        psubst sameLevel
        pexact inZ
      · pexact yx
      · psubst sameGraph
        psubst sameValue
        pexact yz

/-- Two injections give an injection between the corresponding Cartesian products. -/
fol_theorem cartesianProduct_injectsInto : ZFC ⊢ ∀ a b c d p q,
    cartesianProduct(a, b, p) → cartesianProduct(c, d, q) →
    injectsInto(a, c) → injectsInto(b, d) → injectsInto(p, q) := by
  pintro a b c d p q product target left right
  pcases left with ⟨f, hf, fInto, fDistinct⟩
  pcases right with ⟨g, hg, gInto, gDistinct⟩
  pcases hf with ⟨_, fTotal⟩
  pcases hg with ⟨_, gTotal⟩
  phave graph : ∃ h, functionOn(h, p) ∧ ∀ u v, u ∈ p → valueAt(h, u, v) → v ∈ q ∧
      ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, u) ∧
        valueAt(f, x, z) ∧ valueAt(g, y, w) ∧ orderedPair(z, w, v)
  · papply (ZFC.exists_choice_graph (fun u v =>
      ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, u) ∧
        valueAt(f, x, z) ∧ valueAt(g, y, w) ∧ orderedPair(z, w, v)))[p, q]
    pintro u hu
    phave coords : ∃ x y, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, u)
    · papply product[u]
      pexact hu
    pcases coords with ⟨x, y, hx, hy, pair⟩
    phave first : ∃ z, valueAt(f, x, z) ∧ ∀ s, valueAt(f, x, s) → s = z
    · papply fTotal[x]
      pexact hx
    pcases first with ⟨z, hz, _⟩
    phave second : ∃ w, valueAt(g, y, w) ∧ ∀ s, valueAt(g, y, s) → s = w
    · papply gTotal[y]
      pexact hy
    pcases second with ⟨w, hw, _⟩
    pcases ZF.orderedPair_exists[z, w] with ⟨v, encoded⟩
    pexists v
    pconstructor
    · papply target[v]
      pexists z
      pexists w
      pconstructor
      · papply fInto[x, z]
        · pexact hx
        · pexact hz
      · pconstructor
        · papply gInto[y, w]
          · pexact hy
          · pexact hw
        · pexact encoded
    · pexists x
      pexists y
      pexists z
      pexists w
      pconstructor
      · pexact hx
      · pconstructor
        · pexact hy
        · pconstructor
          · pexact pair
          · pconstructor
            · pexact hz
            · pconstructor
              · pexact hw
              · pexact encoded
  pcases graph with ⟨h, hh, read⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro u v hu huv
      phave output : v ∈ q ∧ ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, u) ∧
          valueAt(f, x, z) ∧ valueAt(g, y, w) ∧ orderedPair(z, w, v)
      · papply read[u, v]
        · pexact hu
        · pexact huv
      pcases output with ⟨hq, _⟩
      pexact hq
    · pintro u t v hu ht huv htv
      phave outputU : v ∈ q ∧ ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, u) ∧
          valueAt(f, x, z) ∧ valueAt(g, y, w) ∧ orderedPair(z, w, v)
      · papply read[u, v]
        · pexact hu
        · pexact huv
      phave outputT : v ∈ q ∧ ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, t) ∧
          valueAt(f, x, z) ∧ valueAt(g, y, w) ∧ orderedPair(z, w, v)
      · papply read[t, v]
        · pexact ht
        · pexact htv
      pcases outputU with ⟨_, x, y, z, w, hx, hy, pairU, fx, gy, pairV⟩
      pcases outputT with ⟨_, s, r, l, m, hs, hr, pairT, fs, gr, pairV'⟩
      phave coords : z = l ∧ w = m
      · papply ZF.orderedPair_inj[z, w, l, m, v]
        · pexact pairV
        · pexact pairV'
      pcases coords with ⟨sameLeft, sameRight⟩
      phave sameX : x = s
      · papply fDistinct[x, s, z]
        · pexact hx
        · pexact hs
        · pexact fx
        · psubst sameLeft
          pexact fs
      phave sameY : y = r
      · papply gDistinct[y, r, w]
        · pexact hy
        · pexact hr
        · pexact gy
        · psubst sameRight
          pexact gr
      papply ZF.orderedPair_unique[x, y, u, t]
      · pexact pairU
      · psubst sameX
        psubst sameY
        pexact pairT

/-- A pairing injection bounds the union of two sets that each inject into its target. -/
fol_theorem union_injectsInto_of_square : ZFC ⊢ ∀ a b u w k q,
    union(a, b, u) → omega(w) → injectsInto(w, k) →
    injectsInto(a, k) → injectsInto(b, k) → cartesianProduct(k, k, q) →
    injectsInto(q, k) → injectsInto(u, k) := by
  pintro a b u w k q hu numbers wInto aInto bInto square qInto
  pcases ZF.unorderedPair_exists[a, b] with ⟨d, pair⟩
  pcases ZF.exists_cartesianProduct[d, k] with ⟨p, product⟩
  papply ZF.injectsInto_trans[u, p, k]
  · papply (indexed_union_injectsInto_product (fun i s => s = i))[d, u, k, p]
    · pintro i hi
      pexists i
      pconstructor
      · prefl
      · pintro r ri
        pexact ri
    · pintro x
      pconstructor
      · pintro hx
        phave cases : x ∈ a ∨ x ∈ b
        · papply hu[x]
          pexact hx
        pcases cases with ha | hb
        · pexists a
          pexists a
          pconstructor
          · papply ZF.unorderedPair_mem_left[a, b, d]
            pexact pair
          · pconstructor
            · prefl
            · pexact ha
        · pexists b
          pexists b
          pconstructor
          · papply ZF.unorderedPair_mem_right[a, b, d]
            pexact pair
          · pconstructor
            · prefl
            · pexact hb
      · pintro witness
        pcases witness with ⟨i, s, hi, same, hx⟩
        phave cases : i = a ∨ i = b
        · papply ZF.unorderedPair_mem_cases[a, b, d, i]
          · pexact pair
          · pexact hi
        papply hu[x]
        pcases cases with eq | eq
        · pleft
          prw [same, eq] at hx
          pexact hx
        · pright
          prw [same, eq] at hx
          pexact hx
    · pexact product
    · pintro i s hi same
      phave cases : i = a ∨ i = b
      · papply ZF.unorderedPair_mem_cases[a, b, d, i]
        · pexact pair
        · pexact hi
      psubst same
      pcases cases with eq | eq
      · psubst eq
        pexact aInto
      · psubst eq
        pexact bInto
  · papply ZF.injectsInto_trans[p, q, k]
    · papply cartesianProduct_injectsInto[d, k, k, k, p, q]
      · pexact product
      · pexact square
      · papply ZF.injectsInto_trans[d, w, k]
        · papply ZF.unorderedPair_injectsInto_omega[a, b, d, w]
          · pexact pair
          · pexact numbers
        · pexact wInto
      · papply ZF.injectsInto_of_subset[k, k]
        pintro x hx
        pexact hx
    · pexact qInto

/-!
## Ordinal covers and the square of an infinite cardinal
- `ZFC.exists_firstStage_selector` chooses from the earliest ordinal stage meeting each nonempty
  subset.
- `ZFC.injectsInto_of_ordinal_cover` bounds an increasing union along an ordinal `k` by `k × k`
  when each stage injects into `k`.
- `ZFC.infinite_cardinal_square_injectsInto` proves by transfinite induction on initial ordinals
  that `k × k` injects into `k` for every infinite cardinal `k`.
-/

/-- Choice supplies one selector for all nonempty subsets, with each choice in the first
stage meeting that subset. -/
fol_theorem exists_firstStage_selector (B : formula of 2) : ZFC ⊢ ∀ k a, ordinal(k) →
    (∀ x, x ∈ a → ∃ i, i ∈ k ∧ B(i, x)) →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    ∃ f, subsetChoiceFunction(a, f) ∧ ∀ r y, nonempty(r) ∧ subset(r, a) → valueAt(f, r, y) →
      (firstStageChoice B)(k, r, y) := by
  pintro k a ok covers increasing
  pcases ZF.powerSet[a] with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))[p] with ⟨d, domain⟩
  phave inDomain : ∀ r, r ∈ d ↔ nonempty(r) ∧ subset(r, a)
  · pintro r
    pconstructor
    · pintro hr
      phave parts : r ∈ p ∧ ∃ x, x ∈ r
      · papply domain[r]
        pexact hr
      pcases parts with ⟨sub, inhabited⟩
      pconstructor
      · pexact inhabited
      · papply power[r]
        pexact sub
    · pintro hr
      pcases hr with ⟨inhabited, sub⟩
      papply domain[r]
      pconstructor
      · papply power[r]
        pexact sub
      · pexact inhabited
  phave choices : ∃ f, functionOn(f, d) ∧ ∀ r y, r ∈ d → valueAt(f, r, y) →
      y ∈ a ∧ (firstStageChoice B)(k, r, y)
  · papply (ZFC.exists_choice_graph (fun r y => (firstStageChoice B)(k, r, y)))[d, a]
    pintro r hr
    phave valid : nonempty(r) ∧ subset(r, a)
    · papply inDomain[r]
      pexact hr
    pcases valid with ⟨inhabited, sub⟩
    phave chosen : ∃ y, (firstStageChoice B)(k, r, y)
    · papply (ZF.exists_firstStageChoice B)[k, r]
      · pexact ok
      · pexact increasing
      · pintro x hx
        papply covers[x]
        papply sub[x]
        pexact hx
      · pexact inhabited
    pcases chosen with ⟨y, chosen⟩
    pexists y
    pconstructor
    · papply sub[y]
      pcases chosen with ⟨hy, _⟩
      pexact hy
    · pexact chosen
  pcases choices with ⟨f, graph, selected⟩
  phave earliest : ∀ r y, nonempty(r) ∧ subset(r, a) → valueAt(f, r, y) →
      (firstStageChoice B)(k, r, y)
  · pintro r y hr value
    phave both : y ∈ a ∧ (firstStageChoice B)(k, r, y)
    · papply selected[r, y]
      · papply inDomain[r]
        pexact hr
      · pexact value
    pcases both with ⟨_, chosen⟩
    pexact chosen
  pexists f
  pconstructor
  · pintro r hr
    phave hd : r ∈ d
    · papply inDomain[r]
      pexact hr
    pcases graph with ⟨_, total⟩
    phave entry : ∃ y, valueAt(f, r, y) ∧ ∀ z, valueAt(f, r, z) → z = y
    · papply total[r]
      pexact hd
    pcases entry with ⟨y, value, unique⟩
    pexists y
    pconstructor
    · pexact value
    pconstructor
    · phave chosen : (firstStageChoice B)(k, r, y)
      · papply earliest[r, y]
        · pexact hr
        · pexact value
      pcases chosen with ⟨member, _⟩
      pexact member
    · pexact unique
  · pexact earliest

/-- A selector enumeration covering a by stage k gives an injection back into k. -/
fol_theorem injectsInto_of_enumerationCovers : ZFC ⊢ ∀ a f k,
    subsetChoiceFunction(a, f) → ordinal(k) → enumerationCovers(a, f, k) → injectsInto(a, k) := by
  pintro a f k select ok covered
  phave choices : ∃ g, functionOn(g, a) ∧ ∀ x j, x ∈ a → valueAt(g, x, j) →
      j ∈ k ∧ enumerationValue(a, f, j, x)
  · papply (ZFC.exists_choice_graph (fun x j => enumerationValue(a, f, j, x)))[a, k]
    pexact covered
  pcases choices with ⟨g, graph, entry⟩
  pexists g
  pconstructor
  · pexact graph
  pconstructor
  · pintro x j hx hv
    papply entry[x, j]
    · pexact hx
    · pexact hv
  · pintro x y j hx hy vx vy
    phave first : j ∈ k ∧ enumerationValue(a, f, j, x)
    · papply entry[x, j]
      · pexact hx
      · pexact vx
    phave second : j ∈ k ∧ enumerationValue(a, f, j, y)
    · papply entry[y, j]
      · pexact hy
      · pexact vy
    pcases first with ⟨hj, ex⟩
    pcases second with ⟨_, ey⟩
    phave one : ∃ z, enumerationValue(a, f, j, z) ∧ ∀ t, enumerationValue(a, f, j, t) → t = z
    · papply ZF.enumerationValue_exists_unique[a, f, j]
      · pexact select
      · papply ZF.ordinal_of_mem[k, j]
        · pexact ok
        · pexact hj
    pcases one with ⟨z, _, unique⟩
    phave sameX : x = z
    · papply unique[x]
      pexact ex
    phave sameY : y = z
    · papply unique[y]
      pexact ey
    prw [sameX, sameY]

/-- An increasing union indexed by k injects into k if no stage admits an injection from k. -/
fol_theorem injectsInto_of_ordinal_cover (B : formula of 2) : ZFC ⊢ ∀ k a, ordinal(k) →
    (∀ x, x ∈ a → ∃ i, i ∈ k ∧ B(i, x)) →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    (∀ i, i ∈ k → ∃ s, (∀ x, x ∈ a → B(i, x) → x ∈ s) ∧ ¬ injectsInto(k, s)) →
    injectsInto(a, k) := by
  pintro k a ok covers increasing small
  phave selectors : ∃ f, subsetChoiceFunction(a, f) ∧ ∀ r y,
      nonempty(r) ∧ subset(r, a) → valueAt(f, r, y) → (firstStageChoice B)(k, r, y)
  · papply (exists_firstStage_selector B)[k, a]
    · pexact ok
    · pexact covers
    · pexact increasing
  pcases selectors with ⟨f, select, earliest⟩
  papply injectsInto_of_enumerationCovers[a, f, k]
  · pexact select
  · pexact ok
  · pcontradiction
    pintro missing
    phave last : ∃ z, enumerationValue(a, f, k, z) ∧
        ∀ y, enumerationValue(a, f, k, y) → y = z
    · papply ZF.enumerationValue_exists_unique[a, f, k]
      · pexact select
      · pexact ok
    pcases last with ⟨z, last, _⟩
    phave omitted : z ∈ a ∧ ∀ t, t ∈ k → ¬ enumerationValue(a, f, t, z)
    · papply ZF.enumerationValue_of_not_covered[a, f, k, z]
      · pexact select
      · pexact ok
      · pexact last
      · pexact missing
    pcases omitted with ⟨za, fresh⟩
    phave stage : ∃ i, i ∈ k ∧ B(i, z)
    · papply covers[z]
      pexact za
    pcases stage with ⟨i, hi, zi⟩
    phave bounded : ∃ s, (∀ x, x ∈ a → B(i, x) → x ∈ s) ∧ ¬ injectsInto(k, s)
    · papply small[i]
      pexact hi
    pcases bounded with ⟨s, bound, narrow⟩
    phave previous : ∀ t y, t ∈ k → enumerationValue(a, f, t, y) →
        y ∈ a ∧ ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, y)
    · pintro t y ht vy
      papply ZF.enumerationValue_of_not_covered[a, f, t, y]
      · pexact select
      · papply ZF.ordinal_of_mem[k, t]
        · pexact ok
        · pexact ht
      · pexact vy
      · pintro covered
        phave occurs : ∃ j, j ∈ t ∧ enumerationValue(a, f, j, z)
        · papply covered[z]
          pexact za
        pcases occurs with ⟨j, hj, vj⟩
        papply fresh[j]
        · papply ZF.mem_of_mem_of_ordinal[k, t, j]
          · pexact ok
          · pexact ht
          · pexact hj
        · pexact vj
    papply narrow
    papply (ZF.injectsInto_of_relation (fun t y => enumerationValue(a, f, t, y)))[k, s]
    · pintro t ht
      phave ot : ordinal(t)
      · papply ZF.ordinal_of_mem[k, t]
        · pexact ok
        · pexact ht
      phave value : ∃ y, enumerationValue(a, f, t, y) ∧ ∀ v, enumerationValue(a, f, t, v) → v = y
      · papply ZF.enumerationValue_exists_unique[a, f, t]
        · pexact select
        · pexact ot
      pcases value with ⟨y, vy, only⟩
      pexists y
      pconstructor
      · papply bound[y]
        · papply previous[t, y]
          · pexact ht
          · pexact vy
        · papply (ZF.enumerationValue_stage_of_available B)[k, a, f, i, z, t, y]
          · pexact select
          · pexact earliest
          · pexact hi
          · pexact zi
          · pexact za
          · pexact ot
          · pintro j hj
            papply fresh[j]
            papply ZF.mem_of_mem_of_ordinal[k, t, j]
            · pexact ok
            · pexact ht
            · pexact hj
          · pexact vy
      pconstructor
      · pexact vy
      · pexact only
    · pintro t u y ht hu vt vu
      phave cmp : t ∈ u ∨ t = u ∨ u ∈ t
      · papply ZF.ordinal_trichotomy[t, u]
        · papply ZF.ordinal_of_mem[k, t]
          · pexact ok
          · pexact ht
        · papply ZF.ordinal_of_mem[k, u]
          · pexact ok
          · pexact hu
      pcases cmp with lt | eq | gt
      · pexfalso
        phave parts : y ∈ a ∧ ∀ j, j ∈ u → ¬ enumerationValue(a, f, j, y)
        · papply previous[u, y]
          · pexact hu
          · pexact vu
        pcases parts with ⟨_, earlier⟩
        papply earlier[t]
        · pexact lt
        · pexact vt
      · pexact eq
      · pexfalso
        phave parts : y ∈ a ∧ ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, y)
        · papply previous[t, y]
          · pexact ht
          · pexact vt
        pcases parts with ⟨_, earlier⟩
        papply earlier[u]
        · pexact gt
        · pexact vu

/-- A smaller ordinal's square injects into a single ordinal below k. -/
fol_theorem smaller_square_injectsInto_below : ZFC ⊢ ∀ w i k p,
    omega(w) → cardinal(k) → w ∈ k → i ∈ k → cartesianProduct(i, i, p) →
    (∀ j, j ∈ k → cardinal(j) → infinite(j) →
      ∀ q, cartesianProduct(j, j, q) → injectsInto(q, j)) →
    ∃ j, j ∈ k ∧ injectsInto(p, j) := by
  pintro w i k p numbers ck hw hi product induction
  phave ok : ordinal(k)
  · pcases ck with ⟨ord, _⟩
    pexact ord
  phave sizes : finiteOrdinal(i) ∨ ¬ finiteOrdinal(i)
  · pcontradiction
    pintro neither
    papply neither
    pright
    pintro finite
    papply neither
    pleft
    pexact finite
  pcases sizes with finite | notFinite
  · phave iw : i ∈ w
    · papply numbers[i]
      pexact finite
    phave iInto : injectsInto(i, w)
    · papply ZF.injectsInto_of_subset[i, w]
      pintro x hx
      papply ZF.mem_of_mem_of_ordinal[w, i, x]
      · papply ZF.ordinal_omega[w]
        pexact numbers
      · pexact iw
      · pexact hx
    pcases ZF.exists_cartesianProduct[w, w] with ⟨q, square⟩
    pexists w
    pconstructor
    · pexact hw
    · papply ZF.injectsInto_trans[p, q, w]
      · papply cartesianProduct_injectsInto[i, i, w, w, p, q]
        · pexact product
        · pexact square
        · pexact iInto
        · pexact iInto
      · papply ZF.cartesianProduct_omega_injectsInto[w, q]
        · pexact numbers
        · pexact square
  · phave oi : ordinal(i)
    · papply ZF.ordinal_of_mem[k, i]
      · pexact ok
      · pexact hi
    phave infinite : infinite(i)
    · pintro contrary
      pcases contrary with ⟨n, hn, ni⟩
      phave wn : injectsInto(w, n)
      · papply ZF.injectsInto_trans[w, i, n]
        · papply ZF.injectsInto_of_subset[w, i]
          papply ZF.omega_subset_of_not_finiteOrdinal[w, i]
          · pexact numbers
          · pexact oi
          · pexact notFinite
        · papply ZF.injectsInto_of_equinumerous[i, n]
          papply ZF.equinumerous_symm[n, i]
          pexact ni
      papply ZF.not_injectsInto_of_mem_cardinal[n, w]
      · papply ZF.cardinal_omega[w]
        pexact numbers
      · papply numbers[n]
        pexact hn
      · pexact wn
    phave representative : ∃ j, cardinal(j) ∧ equinumerous(j, i)
    · papply ZF.exists_cardinal_equinumerous_of_ordinal[i]
      pexists i
      pconstructor
      · pexact oi
      · pexact ZF.equinumerous_refl[i]
    pcases representative with ⟨j, cj, ji⟩
    phave ij : injectsInto(i, j)
    · papply ZF.injectsInto_of_equinumerous[i, j]
      papply ZF.equinumerous_symm[j, i]
      pexact ji
    phave jBelow : j ∈ k
    · phave jk : injectsInto(j, k)
      · papply ZF.injectsInto_trans[j, i, k]
        · papply ZF.injectsInto_of_equinumerous[j, i]
          pexact ji
        · papply ZF.injectsInto_of_subset[i, k]
          pintro x hx
          papply ZF.mem_of_mem_of_ordinal[k, i, x]
          · pexact ok
          · pexact hi
          · pexact hx
      phave compared : j ∈ k ∨ j = k
      · papply ZF.mem_or_eq_of_cardinal_injectsInto[j, k]
        · pexact cj
        · pexact ck
        · pexact jk
      pcases compared with below | eq
      · pexact below
      · pexfalso
        papply ZF.not_injectsInto_of_mem_cardinal[i, k]
        · pexact ck
        · pexact hi
        · prw [← eq]
          papply ZF.injectsInto_of_equinumerous[j, i]
          pexact ji
    phave infiniteJ : infinite(j)
    · papply ZF.infinite_of_equinumerous[i, j]
      · pexact infinite
      · papply ZF.equinumerous_symm[j, i]
        pexact ji
    pcases ZF.exists_cartesianProduct[j, j] with ⟨q, square⟩
    pexists j
    pconstructor
    · pexact jBelow
    · papply ZF.injectsInto_trans[p, q, j]
      · papply cartesianProduct_injectsInto[i, i, j, j, p, q]
        · pexact product
        · pexact square
        · pexact ij
        · pexact ij
      · phave before : cardinal(j) → infinite(j) →
            ∀ r, cartesianProduct(j, j, r) → injectsInto(r, j)
        · papply induction[j]
          pexact jBelow
        phave bounds : ∀ r, cartesianProduct(j, j, r) → injectsInto(r, j)
        · papply before
          · pexact cj
          · pexact infiniteJ
        papply bounds[q]
        pexact square

/-- The square of an infinite initial ordinal injects into the ordinal itself. -/
fol_theorem infinite_cardinal_square_injectsInto : ZFC ⊢ ∀ k q,
    cardinal(k) → infinite(k) → cartesianProduct(k, k, q) → injectsInto(q, k) := by
  pintro k q cardinalK infiniteK productK
  phave ordinalK : ordinal(k)
  · pcases cardinalK with ⟨ord, _⟩
    pexact ord
  pcases ZF.successor_exists[k] with ⟨d, succ⟩
  pcases ZF.exists_omega with ⟨w, numbers⟩
  phave ordinalW : ordinal(w)
  · papply ZF.ordinal_omega[w]
    pexact numbers
  phave through : ∀ a, a ∈ d → cardinal(a) → infinite(a) →
      ∀ b, cartesianProduct(a, a, b) → injectsInto(b, a)
  · papply (ZF.ordinal_induction (fun a => cardinal(a) → infinite(a) →
        ∀ b, cartesianProduct(a, a, b) → injectsInto(b, a)))[d]
    · papply ZF.ordinal_successor[k, d]
      · pexact ordinalK
      · pexact succ
    · pintro a ha previous ca inf b product
      phave oa : ordinal(a)
      · pcases ca with ⟨ord, _⟩
        pexact ord
      phave limit : limitOrdinal(a)
      · papply ZF.limitOrdinal_of_infinite_cardinal[a]
        · pexact ca
        · pexact inf
      phave cmp : w ∈ a ∨ w = a ∨ a ∈ w
      · papply ZF.ordinal_trichotomy[w, a]
        · pexact ordinalW
        · pexact oa
      pcases cmp with less | equal | greater
      · papply (injectsInto_of_ordinal_cover (fun i x => ∃ u v,
            u ∈ i ∧ v ∈ i ∧ orderedPair(u, v, x)))[a, b]
        · pexact oa
        · pintro x hx
          phave coords : ∃ u v, u ∈ a ∧ v ∈ a ∧ orderedPair(u, v, x)
          · papply product[x]
            pexact hx
          pcases coords with ⟨u, v, hu, hv, pair⟩
          phave existsTop : ∃ t, t ∈ a ∧ (u ∈ t ∨ u = t) ∧ (v ∈ t ∨ v = t)
          · phave comparison : u ∈ v ∨ u = v ∨ v ∈ u
            · papply ZF.ordinal_trichotomy[u, v]
              · papply ZF.ordinal_of_mem[a, u]
                · pexact oa
                · pexact hu
              · papply ZF.ordinal_of_mem[a, v]
                · pexact oa
                · pexact hv
            pcases comparison with lt | eq | gt
            · pexists v
              pconstructor
              · pexact hv
              · pconstructor
                · pleft
                  pexact lt
                · pright
                  prefl
            · pexists v
              pconstructor
              · pexact hv
              · pconstructor
                · pright
                  pexact eq
                · pright
                  prefl
            · pexists u
              pconstructor
              · pexact hu
              · pconstructor
                · pright
                  prefl
                · pleft
                  pexact gt
          pcases existsTop with ⟨t, ht, ut, vt⟩
          pcases ZF.successor_exists[t] with ⟨i, hi⟩
          pexists i
          pconstructor
          · papply ZF.successor_mem_of_mem_limitOrdinal[a, t, i]
            · pexact limit
            · pexact ht
            · pexact hi
          · pexists u
            pexists v
            pconstructor
            · papply hi[u]
              pexact ut
            · pconstructor
              · papply hi[v]
                pexact vt
              · pexact pair
        · pintro i j x ij ja included
          pcases included with ⟨u, v, ui, vi, pair⟩
          phave oj : ordinal(j)
          · papply ZF.ordinal_of_mem[a, j]
            · pexact oa
            · pexact ja
          pexists u
          pexists v
          pconstructor
          · papply ZF.mem_of_mem_of_ordinal[j, i, u]
            · pexact oj
            · pexact ij
            · pexact ui
          · pconstructor
            · papply ZF.mem_of_mem_of_ordinal[j, i, v]
              · pexact oj
              · pexact ij
              · pexact vi
            · pexact pair
        · pintro i ia
          pcases ZF.exists_cartesianProduct[i, i] with ⟨s, slice⟩
          pexists s
          pconstructor
          · pintro x hx inSlice
            papply slice[x]
            pexact inSlice
          · pintro contrary
            phave bound : ∃ j, j ∈ a ∧ injectsInto(s, j)
            · papply smaller_square_injectsInto_below[w, i, a, s]
              · pexact numbers
              · pexact ca
              · pexact less
              · pexact ia
              · pexact slice
              · pexact previous
            pcases bound with ⟨j, ja, sj⟩
            papply ZF.not_injectsInto_of_mem_cardinal[j, a]
            · pexact ca
            · pexact ja
            · papply ZF.injectsInto_trans[a, s, j]
              · pexact contrary
              · pexact sj
      · prw [← equal]
        papply ZF.cartesianProduct_omega_injectsInto[w, b]
        · pexact numbers
        · prw [equal]
          pexact product
      · pexfalso
        papply ZF.not_finiteOrdinal_of_infinite[a]
        · pexact inf
        · papply numbers[a]
          pexact greater
  phave within : k ∈ d
  · papply ZF.successor_mem_self[k, d]
    pexact succ
  phave atK : cardinal(k) → infinite(k) →
      ∀ b, cartesianProduct(k, k, b) → injectsInto(b, k)
  · papply through[k]
    pexact within
  phave bounds : ∀ b, cartesianProduct(k, k, b) → injectsInto(b, k)
  · papply atK
    · pexact cardinalK
    · pexact infiniteK
  papply bounds[q]
  pexact productK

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
    successor(n, m) → assignmentSet(a, n, b) → assignmentSet(a, m, d) →
    cartesianProduct(b, a, c) → injectsInto(d, c) := by
  pintro a n m b d c succ earlier later product
  phave graph : ∃ h, functionOn(h, d) ∧ ∀ s v, s ∈ d → valueAt(h, s, v) →
      v ∈ c ∧ assignmentSplit(n, s, v)
  · papply (ZFC.exists_choice_graph (fun s v => assignmentSplit(n, s, v)))[d, c]
    pintro s hs
    phave assigned : assignment(a, m, s)
    · papply later[s]
      pexact hs
    pcases assigned with ⟨whole, range⟩
    phave existsRestriction : ∃ t, functionOn(t, n) ∧
        ∀ j x, valueAt(t, j, x) ↔ (j ∈ n ∧ valueAt(s, j, x))
    · papply ZF.functionOn_restrict[s, m, n]
      · pexact whole
      · pintro j hj
        papply succ[j]
        pleft
        pexact hj
    pcases existsRestriction with ⟨t, ht, lookups⟩
    phave existsLast : ∃ y, valueAt(s, n, y) ∧ ∀ z, valueAt(s, n, z) → z = y
    · pcases whole with ⟨_, total⟩
      papply total[n]
      papply ZF.successor_mem_self[n, m]
      pexact succ
    pcases existsLast with ⟨y, value, _⟩
    pcases ZF.orderedPair_exists[t, y] with ⟨v, pair⟩
    pexists v
    pconstructor
    · papply product[v]
      pexists t
      pexists y
      pconstructor
      · papply earlier[t]
        pconstructor
        · pexact ht
        · pintro j x htx
          phave reached : j ∈ n ∧ valueAt(s, j, x)
          · papply lookups[j, x]
            pexact htx
          pcases reached with ⟨_, inWhole⟩
          papply range[j, x]
          pexact inWhole
      · pconstructor
        · papply range[n, y]
          pexact value
        · pexact pair
    · pexists t
      pexists y
      pconstructor
      · pconstructor
        · pexact ht
        · pintro j x hj
          pconstructor
          · pintro htx
            phave both : j ∈ n ∧ valueAt(s, j, x)
            · papply lookups[j, x]
              pexact htx
            pcases both with ⟨_, hsx⟩
            pexact hsx
          · pintro hsx
            papply lookups[j, x]
            pconstructor
            · pexact hj
            · pexact hsx
      · pconstructor
        · pexact value
        · pexact pair
  pcases graph with ⟨h, hh, read⟩
  pexists h
  pconstructor
  · pexact hh
  · pconstructor
    · pintro s v hs hsv
      phave output : v ∈ c ∧ assignmentSplit(n, s, v)
      · papply read[s, v]
        · pexact hs
        · pexact hsv
      pcases output with ⟨member, _⟩
      pexact member
    · pintro s r v hs hr hsv hrv
      phave outputS : v ∈ c ∧ assignmentSplit(n, s, v)
      · papply read[s, v]
        · pexact hs
        · pexact hsv
      phave outputR : v ∈ c ∧ assignmentSplit(n, r, v)
      · papply read[r, v]
        · pexact hr
        · pexact hrv
      pcases outputS with ⟨_, splitS⟩
      pcases outputR with ⟨_, splitR⟩
      papply ZF.assignment_eq_of_same_split[a, n, m, s, r, v]
      · pexact succ
      · papply later[s]
        pexact hs
      · papply later[r]
        pexact hr
      · pexact splitS
      · pexact splitR

/-- A pairing injection bounds each set of assignments of one finite length. -/
fol_theorem assignmentSet_injectsInto_of_square : ZFC ⊢ ∀ a k q,
    (∃ x, x ∈ k) → injectsInto(a, k) → cartesianProduct(k, k, q) → injectsInto(q, k) →
    ∀ n, finiteOrdinal(n) → ∀ b, assignmentSet(a, n, b) → injectsInto(b, k) := by
  pintro a k q inhabited aInto square qInto
  pcases inhabited with ⟨v, hv⟩
  papply (ZF.finiteOrdinal_induction (fun n =>
    ∀ b, assignmentSet(a, n, b) → injectsInto(b, k)))
  · pintro e he b rows
    phave emptyRows : ∀ s, s ∈ b → s = e
    · pintro s hs
      phave assigned : assignment(a, e, s)
      · papply rows[s]
        pexact hs
      pcases assigned with ⟨domain, _⟩
      pcases domain with ⟨entries, _⟩
      papply ZF.eq_of_empty[s, e]
      · pintro p hp
        phave coords : ∃ i x, i ∈ e ∧ orderedPair(i, x, p)
        · papply entries[p]
          pexact hp
        pcases coords with ⟨i, x, hi, _⟩
        papply he[i]
        pexact hi
      · pexact he
    phave graph : ∃ f, functionOn(f, b) ∧
        ∀ s u, s ∈ b → valueAt(f, s, u) → u ∈ k ∧ u = v
    · papply (ZFC.exists_choice_graph (fun s u => u = v))[b, k]
      pintro s hs
      pexists v
      pconstructor
      · pexact hv
      · prefl
    pcases graph with ⟨f, hf, read⟩
    pexists f
    pconstructor
    · pexact hf
    · pconstructor
      · pintro s u hs hsu
        phave value : u ∈ k ∧ u = v
        · papply read[s, u]
          · pexact hs
          · pexact hsu
        pcases value with ⟨member, _⟩
        pexact member
      · pintro s r u hs hr hsu hru
        phave same : s = e
        · papply emptyRows[s]
          pexact hs
        psubst same
        psymm
        papply emptyRows[r]
        pexact hr
  · pintro n m finite succ previous d later
    pcases ZF.assignmentSet_exists[a, n] with ⟨b, earlier⟩
    pcases ZF.exists_cartesianProduct[b, a] with ⟨c, product⟩
    papply ZF.injectsInto_trans[d, c, k]
    · papply successor_assignmentSet_injectsInto_product[a, n, m, b, d, c]
      · pexact succ
      · pexact earlier
      · pexact later
      · pexact product
    · papply ZF.injectsInto_trans[c, q, k]
      · papply cartesianProduct_injectsInto[b, a, k, k, c, q]
        · pexact product
        · pexact square
        · papply previous[b]
          pexact earlier
        · pexact aInto
      · pexact qInto

/-- A pairing injection and an injection of ω bound all finite assignments together. -/
fol_theorem finiteAssignmentSet_injectsInto_of_square : ZFC ⊢ ∀ a t w k q,
    finiteAssignmentSet(a, t) → omega(w) → injectsInto(w, k) →
    injectsInto(a, k) → cartesianProduct(k, k, q) → injectsInto(q, k) → injectsInto(t, k) := by
  pintro a t w k q assignments numbers wInto aInto square qInto
  phave inhabited : ∃ x, x ∈ k
  · pcases ZF.emptySet with ⟨e, he⟩
    phave ew : e ∈ w
    · papply numbers[e]
      papply ZF.finiteOrdinal_empty[e]
      pexact he
    pcases wInto with ⟨f, hf, into, _⟩
    pcases hf with ⟨_, total⟩
    phave output : ∃ x, valueAt(f, e, x) ∧ ∀ y, valueAt(f, e, y) → y = x
    · papply total[e]
      pexact ew
    pcases output with ⟨x, fx, _⟩
    pexists x
    papply into[e, x]
    · pexact ew
    · pexact fx
  pcases ZF.exists_cartesianProduct[w, k] with ⟨p, product⟩
  papply ZF.injectsInto_trans[t, p, k]
  · papply (indexed_union_injectsInto_product (fun n b => assignmentSet(a, n, b)))[w, t, k, p]
    · pintro n hn
      pcases ZF.assignmentSet_exists[a, n] with ⟨b, hb⟩
      pexists b
      pconstructor
      · pexact hb
      · pintro d hd
        papply ZF.extensionality[d, b]
        pintro s
        pcases hd[s] with ⟨fromD, intoD⟩
        pcases hb[s] with ⟨fromB, intoB⟩
        pconstructor
        · pintro hs
          papply intoB
          papply fromD
          pexact hs
        · pintro hs
          papply intoD
          papply fromB
          pexact hs
    · pintro s
      pconstructor
      · pintro hs
        phave finite : ∃ n, finiteOrdinal(n) ∧ assignment(a, n, s)
        · papply assignments[s]
          pexact hs
        pcases finite with ⟨n, hn, assigned⟩
        pcases ZF.assignmentSet_exists[a, n] with ⟨b, hb⟩
        pexists n
        pexists b
        pconstructor
        · papply numbers[n]
          pexact hn
        · pconstructor
          · pexact hb
          · papply hb[s]
            pexact assigned
      · pintro found
        pcases found with ⟨n, b, hn, hb, hs⟩
        papply assignments[s]
        pexists n
        pconstructor
        · papply numbers[n]
          pexact hn
        · papply hb[s]
          pexact hs
    · pexact product
    · pintro n b hn hb
      phave bounds : ∀ l, finiteOrdinal(l) → ∀ d, assignmentSet(a, l, d) → injectsInto(d, k)
      · papply assignmentSet_injectsInto_of_square[a, k, q]
        · pexact inhabited
        · pexact aInto
        · pexact square
        · pexact qInto
      phave atLength : ∀ d, assignmentSet(a, n, d) → injectsInto(d, k)
      · papply bounds[n]
        papply numbers[n]
        pexact hn
      papply atLength[b]
      pexact hb
  · papply ZF.injectsInto_trans[p, q, k]
    · papply cartesianProduct_injectsInto[w, k, k, k, p, q]
      · pexact product
      · pexact square
      · pexact wInto
      · papply ZF.injectsInto_of_subset[k, k]
        pintro x hx
        pexact hx
    · pexact qInto

end ZFC

end FOL

end
