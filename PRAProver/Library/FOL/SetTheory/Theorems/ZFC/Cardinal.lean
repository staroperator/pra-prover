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
  phave chosen : ∃ g, functionOn g i ∧ ∀ j f,
      j ∈ i → valueAt g j f → f ∈ graphs ∧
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
      phave entry : ∃ x y, x ∈ a ∧ orderedPair x y v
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
  phave graph : ∃ h, functionOn h b ∧ ∀ x v, x ∈ b → valueAt h x v →
      v ∈ c ∧ ∃ j f y a, j ∈ i ∧ valueAt g j f ∧
        P(j, a) ∧ x ∈ a ∧ valueAt f x y ∧ orderedPair j y v
  · papply (ZFC.exists_choice_graph (fun x v => ∃ j f y a, j ∈ i ∧ valueAt g j f ∧
        P(j, a) ∧ x ∈ a ∧ valueAt f x y ∧ orderedPair j y v))[b, c]
    pintro x hx
    phave occurs : ∃ j a, j ∈ i ∧ P(j, a) ∧ x ∈ a
    · papply membership[x]
      pexact hx
    pcases occurs with ⟨j, a, hj, ha, inA⟩
    pcases hg with ⟨_, total⟩
    phave hasGraph : ∃ f, valueAt g j f ∧ ∀ q, valueAt g j q → q = f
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
    phave output : ∃ y, valueAt f x y ∧ ∀ u, valueAt f x u → u = y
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
      phave info : v ∈ c ∧ ∃ j f y a, j ∈ i ∧ valueAt g j f ∧
          P(j, a) ∧ x ∈ a ∧ valueAt f x y ∧ orderedPair j y v
      · papply read[x, v]
        · pexact hx
        · pexact hxv
      pcases info with ⟨inProduct, _⟩
      pexact inProduct
    · pintro x z v hx hz hxv hzv
      phave infoX : v ∈ c ∧ ∃ j f y a, j ∈ i ∧ valueAt g j f ∧
          P(j, a) ∧ x ∈ a ∧ valueAt f x y ∧ orderedPair j y v
      · papply read[x, v]
        · pexact hx
        · pexact hxv
      phave infoZ : v ∈ c ∧ ∃ j f y a, j ∈ i ∧ valueAt g j f ∧
          P(j, a) ∧ z ∈ a ∧ valueAt f z y ∧ orderedPair j y v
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
  pexact ZF.cartesianProduct_injectsInto

/-- A pairing injection bounds the union of two sets that each inject into its target. -/
fol_theorem union_injectsInto_of_square : ZFC ⊢ ∀ a b u w k q,
    union a b u → omega(w) → injectsInto(w, k) →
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
## The square of an infinite cardinal
- `ZFC.infinite_cardinal_square_injectsInto` states that `k × k` injects into `k` for every
  infinite cardinal `k`.
-/

/-- The square of an infinite initial ordinal injects into the ordinal itself. -/
fol_theorem infinite_cardinal_square_injectsInto : ZFC ⊢ ∀ k q,
    cardinal(k) → infinite(k) → cartesianProduct(k, k, q) → injectsInto(q, k) := by
  pintro k q cardinalK infiniteK productK
  papply ZF.infinite_cardinal_square_injectsInto[k, q]
  · pexact ZFC.AC
  · pexact cardinalK
  · pexact infiniteK
  · pexact productK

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
  · papply (ZFC.exists_choice_graph (fun s v => assignmentSplit(n, s, v)))[d, c]
    pintro s hs
    phave assigned : assignment a m s
    · papply later[s]
      pexact hs
    pcases assigned with ⟨whole, range⟩
    phave existsRestriction : ∃ t, functionOn t n ∧
        ∀ j x, valueAt t j x ↔ j ∈ n ∧ valueAt s j x
    · papply ZF.functionOn_restrict[s, m, n]
      · pexact whole
      · pintro j hj
        papply succ[j]
        pleft
        pexact hj
    pcases existsRestriction with ⟨t, ht, lookups⟩
    phave existsLast : ∃ y, valueAt s n y ∧ ∀ z, valueAt s n z → z = y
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
          phave reached : j ∈ n ∧ valueAt s j x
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
            phave both : j ∈ n ∧ valueAt s j x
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
    ∀ n, finiteOrdinal n → ∀ b, assignmentSet(a, n, b) → injectsInto(b, k) := by
  pintro a k q inhabited aInto square qInto
  pcases inhabited with ⟨v, hv⟩
  papply (ZF.finiteOrdinal_induction (fun n =>
    ∀ b, assignmentSet(a, n, b) → injectsInto(b, k)))
  · pintro e he b rows
    phave emptyRows : ∀ s, s ∈ b → s = e
    · pintro s hs
      phave assigned : assignment a e s
      · papply rows[s]
        pexact hs
      pcases assigned with ⟨domain, _⟩
      pcases domain with ⟨entries, _⟩
      papply ZF.eq_of_empty[s, e]
      · pintro p hp
        phave coords : ∃ i x, i ∈ e ∧ orderedPair i x p
        · papply entries[p]
          pexact hp
        pcases coords with ⟨i, x, hi, _⟩
        papply he[i]
        pexact hi
      · pexact he
    phave graph : ∃ f, functionOn f b ∧
        ∀ s u, s ∈ b → valueAt f s u → u ∈ k ∧ u = v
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
    phave output : ∃ x, valueAt f e x ∧ ∀ y, valueAt f e y → y = x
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
        phave finite : ∃ n, finiteOrdinal n ∧ assignment a n s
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
      phave bounds : ∀ l, finiteOrdinal l → ∀ d, assignmentSet(a, l, d) → injectsInto(d, k)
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
