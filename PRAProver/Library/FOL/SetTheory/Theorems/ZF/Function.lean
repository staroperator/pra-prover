module

public import PRAProver.Library.FOL.SetTheory.Defs.Function
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Ordinal

/-!
# Ordered pairs and function graphs in ZF

This module builds Kuratowski ordered pairs and set-sized function graphs in ZF, proves graph
formation from functional relations via Replacement and Separation, and supplies restriction
and one-point extension operations on graphs.

- `ZF.unorderedPair_exists`, `ZF.orderedPair_exists`, `ZF.orderedPair_eq_iff`, and
  `ZF.exists_cartesianProduct` construct unordered pairs, ordered pairs, and Cartesian products
  and prove coordinate injectivity.
- `ZF.functionOn_empty`, `ZF.functionOn_adjoin`, `ZF.functionOn_successor_empty`, and
  `ZF.functionOn_successor_successor_empty` build finite function graphs by adjoining pairs.
- `ZF.functionGraph_exists` collects any functional relation on a domain set into a function
  graph.
- `ZF.functionOn_restrict`, `ZF.functionOn_append`, and `ZF.iUnion_exists` restrict a function
  graph to a subset of its domain, append a single new value, and form the indexed union of its
  values.
-/

pra

/-! ## Unordered pairs, ordered pairs, and finite graphs -/

namespace FOL

open SetTheory

namespace ZF

fol_theorem unorderedPair_exists : ZF ⊢ ∀ x y, ∃ p, unorderedPair(x, y, p) := by
  pexact ZF.pairing

fol_theorem unorderedPair_mem_left : ZF ⊢ ∀ x y p, unorderedPair(x, y, p) → x ∈ p := by
  pintro x y p h
  papply h[x]
  pleft
  prefl

fol_theorem unorderedPair_mem_right : ZF ⊢ ∀ x y p, unorderedPair(x, y, p) → y ∈ p := by
  pintro x y p h
  papply h[y]
  pright
  prefl

fol_theorem unorderedPair_mem_cases : ZF ⊢ ∀ x y p u, unorderedPair(x, y, p) →
    u ∈ p → (u = x ∨ u = y) := by
  pintro x y p u h hu
  papply h[u]
  pexact hu

fol_theorem unorderedPair_self_mem : ZF ⊢ ∀ x p u, unorderedPair(x, x, p) →
    u ∈ p → u = x := by
  pintro x p u h hu
  phave cases : u = x ∨ u = x
  · papply unorderedPair_mem_cases[x, x, p, u]
    · pexact h
    · pexact hu
  · pcases cases with he | he
    · pexact he
    · pexact he

fol_theorem orderedPair_exists : ZF ⊢ ∀ x y, ∃ p, orderedPair(x, y, p) := by
  pintro x y
  pcases unorderedPair_exists[x, x] with ⟨s, hs⟩
  pcases unorderedPair_exists[x, y] with ⟨t, ht⟩
  pcases unorderedPair_exists[s, t] with ⟨p, hp⟩
  pexists p
  prw [orderedPair]
  pexists s
  pexists t
  pconstructor
  · pexact hs
  · pconstructor
    · pexact ht
    · pexact hp

fol_theorem orderedPair_left_iff : ZF ⊢ ∀ x y p u, orderedPair(x, y, p) →
    ((∀ s, s ∈ p → u ∈ s) ↔ u = x) := by
  pintro x y p u hp
  prw [orderedPair] at hp
  pcases hp with ⟨s, t, hs, ht, hst⟩
  pconstructor
  · pintro hu
    papply unorderedPair_self_mem[x, s, u]
    · pexact hs
    · papply hu[s]
      papply unorderedPair_mem_left[s, t, p]
      pexact hst
  · pintro he v hv
    phave cases : v = s ∨ v = t
    · papply unorderedPair_mem_cases[s, t, p, v]
      · pexact hst
      · pexact hv
    · pcases cases with ev | ev
      · psubst he
        psubst ev
        papply unorderedPair_mem_left[x, x, s]
        pexact hs
      · psubst he
        psubst ev
        papply unorderedPair_mem_left[x, y, t]
        pexact ht

fol_theorem orderedPair_mem_iff : ZF ⊢ ∀ x y p u, orderedPair(x, y, p) →
    ((∃ s, s ∈ p ∧ u ∈ s) ↔ (u = x ∨ u = y)) := by
  pintro x y p u hp
  prw [orderedPair] at hp
  pcases hp with ⟨s, t, hs, ht, hst⟩
  pconstructor
  · pintro hu
    pcases hu with ⟨v, hv, huv⟩
    phave cases : v = s ∨ v = t
    · papply unorderedPair_mem_cases[s, t, p, v]
      · pexact hst
      · pexact hv
    · pcases cases with ev | ev
      · pleft
        papply unorderedPair_self_mem[x, s, u]
        · pexact hs
        · phave es : s = v
          · psymm
            pexact ev
          · psubst es
            pexact huv
      · papply unorderedPair_mem_cases[x, y, t, u]
        · pexact ht
        · phave et : t = v
          · psymm
            pexact ev
          · psubst et
            pexact huv
  · pintro hu
    pexists t
    pconstructor
    · papply unorderedPair_mem_right[s, t, p]
      pexact hst
    · prw [unorderedPair] at ht
      papply ht[u]
      pexact hu

/-- Equal Kuratowski pairs have equal first and equal second coordinates. -/
fol_theorem orderedPair_inj : ZF ⊢ ∀ x y u v p, orderedPair(x, y, p) →
    orderedPair(u, v, p) → (x = u ∧ y = v) := by
  pintro x y u v p hp hq
  phave ex : x = u
  · phave hleft : (∀ s, s ∈ p → x ∈ s) ↔ x = x
    · papply orderedPair_left_iff[x, y, p, x]
      pexact hp
    · phave hright : (∀ s, s ∈ p → x ∈ s) ↔ x = u
      · papply orderedPair_left_iff[u, v, p, x]
        pexact hq
      · papply hright
        papply hleft
        prefl
  · pconstructor
    · pexact ex
    · phave hy : y = x ∨ y = v
      · phave hleft : (∃ s, s ∈ p ∧ y ∈ s) ↔ (y = x ∨ y = y)
        · papply orderedPair_mem_iff[x, y, p, y]
          pexact hp
        · phave hright : (∃ s, s ∈ p ∧ y ∈ s) ↔ (y = u ∨ y = v)
          · papply orderedPair_mem_iff[u, v, p, y]
            pexact hq
          · psubst ex
            papply hright
            papply hleft
            pright
            prefl
      · pcases hy with ey | ey
        · phave hv : v = x ∨ v = y
          · phave hleft : (∃ s, s ∈ p ∧ v ∈ s) ↔ (v = u ∨ v = v)
            · papply orderedPair_mem_iff[u, v, p, v]
              pexact hq
            · phave hright : (∃ s, s ∈ p ∧ v ∈ s) ↔ (v = x ∨ v = y)
              · papply orderedPair_mem_iff[x, y, p, v]
                pexact hp
              · papply hright
                papply hleft
                pright
                prefl
          · pcases hv with ev | ev
            · prw [ey, ev]
            · psymm
              pexact ev
        · pexact ey

fol_theorem valueAt_of_orderedPair : ZF ⊢ ∀ h a x p, p ∈ h → orderedPair(a, x, p) →
    valueAt(h, a, x) := by
  pintro h a x p hp hpair
  prw [valueAt]
  pexists p
  pconstructor
  · pexact hp
  · pexact hpair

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

fol_theorem valueAt_unique : ZF ⊢ ∀ h d i a b, functionOn(h, d) → i ∈ d →
    valueAt(h, i, a) → valueAt(h, i, b) → a = b := by
  pintro h d i a b hfun hi ha hb
  pcases hfun with ⟨_, total⟩
  phave entry : ∃ x, valueAt(h, i, x) ∧ ∀ z, valueAt(h, i, z) → z = x
  · papply total[i]
    pexact hi
  · pcases entry with ⟨x, _, unique⟩
    ptrans x
    · papply unique[a]
      pexact ha
    · psymm
      papply unique[b]
      pexact hb

fol_theorem valueAt_unorderedPair_cases : ZF ⊢
    ∀ h a b x y p q i z, unorderedPair(p, q, h) → orderedPair(a, x, p) →
      orderedPair(b, y, q) → valueAt(h, i, z) →
      ((i = a ∧ z = x) ∨ (i = b ∧ z = y)) := by
  pintro h a b x y p q i z hh hp hq hz
  prw [valueAt] at hz
  pcases hz with ⟨r, hrh, hr⟩
  phave cases : r = p ∨ r = q
  · papply unorderedPair_mem_cases[p, q, h, r]
    · pexact hh
    · pexact hrh
  · pcases cases with he | he
    · pleft
      papply orderedPair_inj[i, z, a, x, r]
      · pexact hr
      · psubst he
        pexact hp
    · pright
      papply orderedPair_inj[i, z, b, y, r]
      · pexact hr
      · psubst he
        pexact hq

/-- Two entries form a graph when their values agree if their inputs coincide. -/
fol_theorem functionOn_unorderedPair : ZF ⊢ ∀ a b d x y, unorderedPair(a, b, d) →
    (a = b → x = y) → ∃ h, functionOn(h, d) ∧ valueAt(h, a, x) ∧ valueAt(h, b, y) := by
  pintro a b d x y hd agree
  pcases orderedPair_exists[a, x] with ⟨p, hp⟩
  pcases orderedPair_exists[b, y] with ⟨q, hq⟩
  pcases unorderedPair_exists[p, q] with ⟨h, hh⟩
  phave ha : a ∈ d
  · papply unorderedPair_mem_left[a, b, d]
    pexact hd
  · phave hb : b ∈ d
    · papply unorderedPair_mem_right[a, b, d]
      pexact hd
    · phave hx : valueAt(h, a, x)
      · papply valueAt_of_orderedPair[h, a, x, p]
        · papply unorderedPair_mem_left[p, q, h]
          pexact hh
        · pexact hp
      · phave hy : valueAt(h, b, y)
        · papply valueAt_of_orderedPair[h, b, y, q]
          · papply unorderedPair_mem_right[p, q, h]
            pexact hh
          · pexact hq
        · phave entries : ∀ i z, valueAt(h, i, z) →
              ((i = a ∧ z = x) ∨ (i = b ∧ z = y))
          · pintro i z hz
            papply valueAt_unorderedPair_cases[h, a, b, x, y, p, q, i, z]
            · pexact hh
            · pexact hp
            · pexact hq
            · pexact hz
          · pexists h
            pconstructor
            · prw [functionOn]
              pconstructor
              · pintro r hr
                phave cases : r = p ∨ r = q
                · papply unorderedPair_mem_cases[p, q, h, r]
                  · pexact hh
                  · pexact hr
                · pcases cases with he | he
                  · psubst he
                    pexists a
                    pexists x
                    pconstructor
                    · pexact ha
                    · pexact hp
                  · psubst he
                    pexists b
                    pexists y
                    pconstructor
                    · pexact hb
                    · pexact hq
              · pintro i hi
                phave cases : i = a ∨ i = b
                · papply unorderedPair_mem_cases[a, b, d, i]
                  · pexact hd
                  · pexact hi
                · pcases cases with he | he
                  · psubst he
                    pexists x
                    pconstructor
                    · pexact hx
                    · pintro z hz
                      phave hzCases : (a = a ∧ z = x) ∨ (a = b ∧ z = y)
                      · papply entries[a, z]
                        pexact hz
                      · pcases hzCases with ⟨ea, ez⟩ | ⟨eb, ez⟩
                        · pexact ez
                        · ptrans y
                          · pexact ez
                          · psymm
                            papply agree
                            pexact eb
                  · psubst he
                    pexists y
                    pconstructor
                    · pexact hy
                    · pintro z hz
                      phave hzCases : (b = a ∧ z = x) ∨ (b = b ∧ z = y)
                      · papply entries[b, z]
                        pexact hz
                      · pcases hzCases with ⟨ea, ez⟩ | ⟨eb, ez⟩
                        · ptrans x
                          · pexact ez
                          · papply agree
                            psymm
                            pexact ea
                        · pexact ez
            · pconstructor
              · pexact hx
              · pexact hy

fol_theorem functionOn_successor_empty : ZF ⊢ ∀ e one x, empty(e) →
    successor(e, one) → ∃ h, functionOn(h, one) ∧ valueAt(h, e, x) := by
  pintro e one x he hone
  phave pairs : unorderedPair(e, e, one)
  · prw [unorderedPair]
    pintro i
    phave hmem : i ∈ one ↔ i = e
    · papply empty_successor_mem[e, one, i]
      · pexact he
      · pexact hone
    · pconstructor
      · pintro hi
        pleft
        papply hmem
        pexact hi
      · pintro cases
        papply hmem
        pcases cases with eq | eq
        · pexact eq
        · pexact eq
  · phave graph : ∃ h, functionOn(h, one) ∧ valueAt(h, e, x) ∧ valueAt(h, e, x)
    · papply functionOn_unorderedPair[e, e, one, x, x]
      · pexact pairs
      · pintro eq
        prefl
    · pcases graph with ⟨h, hh, hx, hx'⟩
      pexists h
      pconstructor
      · pexact hh
      · pexact hx

fol_theorem functionOn_successor_successor_empty : ZF ⊢ ∀ e one two x y, empty(e) →
    successor(e, one) → successor(one, two) →
      ∃ h, functionOn(h, two) ∧ valueAt(h, e, x) ∧ valueAt(h, one, y) := by
  pintro e one two x y he hone htwo
  papply functionOn_unorderedPair[e, one, two, x, y]
  · prw [unorderedPair]
    pintro i
    papply empty_successor_successor_mem[e, one, two, i]
    · pexact he
    · pexact hone
    · pexact htwo
  · pintro eq
    pexfalso
    papply empty_ne_successor[e, one]
    · pexact he
    · pexact hone
    · pexact eq

end ZF

end FOL

namespace FOL

namespace ZF

open SetTheory

/-! ## Inclusion of function graphs -/

fol_theorem unorderedPair_unique : ZF ⊢ ∀ x y p q, unorderedPair(x, y, p) →
    unorderedPair(x, y, q) → p = q := by
  pintro x y p q hp hq
  papply ZF.extensionality[p, q]
  pintro t
  pconstructor
  · pintro ht
    papply hq[t]
    papply hp[t]
    pexact ht
  · pintro ht
    papply hp[t]
    papply hq[t]
    pexact ht

fol_theorem orderedPair_unique : ZF ⊢ ∀ x y p q, orderedPair(x, y, p) →
    orderedPair(x, y, q) → p = q := by
  pintro x y p q hp hq
  pcases hp with ⟨s, t, hs, ht, hp⟩
  pcases hq with ⟨u, v, hu, hv, hq⟩
  phave hleft : u = s
  · papply unorderedPair_unique[x, x, u, s]
    · pexact hu
    · pexact hs
  · phave hright : v = t
    · papply unorderedPair_unique[x, y, v, t]
      · pexact hv
      · pexact ht
    · papply unorderedPair_unique[u, v, p, q]
      · psubst hleft
        psubst hright
        pexact hp
      · pexact hq

fol_theorem mem_graph_of_valueAt : ZF ⊢ ∀ h i a p, valueAt(h, i, a) →
    orderedPair(i, a, p) → p ∈ h := by
  pintro h i a p value hp
  pcases value with ⟨q, hq, pair⟩
  phave eq : p = q
  · papply orderedPair_unique[i, a, p, q]
    · pexact hp
    · pexact pair
  · psubst eq
    pexact hq

fol_theorem graph_subset_of_values : ZF ⊢ ∀ h k d, functionOn(h, d) →
    (∀ i a, i ∈ d → valueAt(h, i, a) → valueAt(k, i, a)) → ∀ p, p ∈ h → p ∈ k := by
  pintro h k d graph values p hp
  pcases graph with ⟨pairs, _⟩
  phave coordinates : ∃ i a, i ∈ d ∧ orderedPair(i, a, p)
  · papply pairs[p]
    pexact hp
  · pcases coordinates with ⟨i, a, hi, pair⟩
    papply mem_graph_of_valueAt[k, i, a, p]
    · papply values[i, a]
      · pexact hi
      · papply valueAt_of_orderedPair[h, i, a, p]
        · pexact hp
        · pexact pair
    · pexact pair

/-! ## The graph of a functional relation -/

fol_theorem functionGraph_exists (P : formula of 2) : ZF ⊢ ∀ d,
    (∀ i, i ∈ d → ∃ a, P(i, a) ∧ ∀ b, P(i, b) → b = a) →
    ∃ h, functionOn(h, d) ∧ ∀ i a, valueAt(h, i, a) ↔ (P(i, a) ∧ i ∈ d) := by
  pintro d total
  phave replacePairs :
      (∀ i, i ∈ d → ∃ p, (∃ a, P(i, a) ∧ orderedPair(i, a, p)) ∧
        ∀ q, (∃ a, P(i, a) ∧ orderedPair(i, a, q)) → q = p) →
      ∃ h, ∀ p, p ∈ h ↔
        ∃ i, i ∈ d ∧ ∃ a, P(i, a) ∧ orderedPair(i, a, p)
  · pexact (ZF.replacement
      (fun domain i p => ∃ a, P(i, a) ∧ orderedPair(i, a, p)))[d]
  phave graph : ∃ h, ∀ p, p ∈ h ↔
      ∃ i, i ∈ d ∧ ∃ a, P(i, a) ∧ orderedPair(i, a, p)
  · papply replacePairs
    pintro i hi
    phave entry : ∃ a, P(i, a) ∧ ∀ b, P(i, b) → b = a
    · papply total[i]
      pexact hi
    pcases entry with ⟨a, ha, unique⟩
    pcases orderedPair_exists[i, a] with ⟨p, hp⟩
    pexists p
    pconstructor
    · pexists a
      pconstructor
      · pexact ha
      · pexact hp
    · pintro q entry
      pcases entry with ⟨b, hb, hq⟩
      phave same : a = b
      · psymm
        papply unique[b]
        pexact hb
      papply orderedPair_unique[i, a, q, p]
      · psubst same
        pexact hq
      · pexact hp
  pcases graph with ⟨h, entries⟩
  phave values : ∀ i a, valueAt(h, i, a) ↔ P(i, a) ∧ i ∈ d
  · pintro i a
    pconstructor
    · pintro value
      pcases value with ⟨p, hp, pair⟩
      phave entry : ∃ j, j ∈ d ∧ ∃ b, P(j, b) ∧ orderedPair(j, b, p)
      · papply entries[p]
        pexact hp
      pcases entry with ⟨j, hj, b, hb, other⟩
      phave coords : i = j ∧ a = b
      · papply orderedPair_inj[i, a, j, b, p]
        · pexact pair
        · pexact other
      pcases coords with ⟨sameIndex, sameValue⟩
      psubst sameIndex
      psubst sameValue
      pconstructor
      · pexact hb
      · pexact hj
    · pintro both
      pcases both with ⟨ha, hi⟩
      pcases orderedPair_exists[i, a] with ⟨p, pair⟩
      pexists p
      pconstructor
      · papply entries[p]
        pexists i
        pconstructor
        · pexact hi
        · pexists a
          pconstructor
          · pexact ha
          · pexact pair
      · pexact pair
  pexists h
  pconstructor
  · pconstructor
    · pintro p hp
      phave entry : ∃ i, i ∈ d ∧ ∃ a, P(i, a) ∧ orderedPair(i, a, p)
      · papply entries[p]
        pexact hp
      pcases entry with ⟨i, hi, a, _, pair⟩
      pexists i
      pexists a
      pconstructor
      · pexact hi
      · pexact pair
    · pintro i hi
      phave entry : ∃ a, P(i, a) ∧ ∀ b, P(i, b) → b = a
      · papply total[i]
        pexact hi
      pcases entry with ⟨a, ha, unique⟩
      pexists a
      pconstructor
      · papply values[i, a]
        pconstructor
        · pexact ha
        · pexact hi
      · pintro b hb
        phave entry : P(i, b) ∧ i ∈ d
        · papply values[i, b]
          pexact hb
        pcases entry with ⟨otherValue, _⟩
        papply unique[b]
        pexact otherValue
  · pexact values

end ZF

end FOL

namespace FOL

open SetTheory

/-! ## Restricting function graphs -/

/-- Restrict a graph on `d` to a subset `f`, preserving its value at each input in `f`. -/
fol_theorem ZF.functionOn_restrict : ZF ⊢
    ∀ h d f, functionOn(h, d) → subset(f, d) →
      ∃ k, functionOn(k, f) ∧ ∀ x a, valueAt(k, x, a) ↔ (x ∈ f ∧ valueAt(h, x, a)) := by
  pintro h d f hh sub
  phave separated : ∃ k, ∀ p,
      p ∈ k ↔ (p ∈ h ∧ ∃ x a, x ∈ f ∧ orderedPair(x, a, p))
  · papply (ZF.separate (fun g p => ∃ x a, x ∈ f ∧ orderedPair(x, a, p)))[h]
  · pcases separated with ⟨k, hk⟩
    phave values : ∀ x a, valueAt(k, x, a) ↔ (x ∈ f ∧ valueAt(h, x, a))
    · pintro x a
      prw [valueAt]
      pconstructor
      · pintro hv
        pcases hv with ⟨p, hpk, pair⟩
        phave member : p ∈ h ∧ ∃ y b, y ∈ f ∧ orderedPair(y, b, p)
        · papply hk[p]
          pexact hpk
        · pcases member with ⟨hph, y, b, hyf, other⟩
          pconstructor
          · phave coords : x = y ∧ a = b
            · papply ZF.orderedPair_inj[x, a, y, b, p]
              · pexact pair
              · pexact other
            · pcases coords with ⟨ex, ea⟩
              psubst ex
              pexact hyf
          · pexists p
            pconstructor
            · pexact hph
            · pexact pair
      · pintro hv
        pcases hv with ⟨hxf, p, hph, pair⟩
        pexists p
        pconstructor
        · papply hk[p]
          pconstructor
          · pexact hph
          · pexists x
            pexists a
            pconstructor
            · pexact hxf
            · pexact pair
        · pexact pair
    · pexists k
      pconstructor
      · prw [functionOn] at hh
        pcases hh with ⟨entries, unique⟩
        prw [functionOn]
        pconstructor
        · pintro p hpk
          phave member : p ∈ h ∧ ∃ x a, x ∈ f ∧ orderedPair(x, a, p)
          · papply hk[p]
            pexact hpk
          · pcases member with ⟨hph, hf⟩
            pexact hf
        · pintro x hxf
          phave existsValue : ∃ y, valueAt(h, x, y) ∧ ∀ z, valueAt(h, x, z) → z = y
          · papply unique[x]
            papply sub[x]
            pexact hxf
          · pcases existsValue with ⟨y, hy, hyUnique⟩
            pexists y
            pconstructor
            · papply values[x, y]
              pconstructor
              · pexact hxf
              · pexact hy
            · pintro z hz
              papply hyUnique[z]
              phave hzInGraph : x ∈ f ∧ valueAt(h, x, z)
              · papply values[x, z]
                pexact hz
              · pcases hzInGraph with ⟨hzf, hzh⟩
                pexact hzh
      · pexact values

/-! ## Extending function graphs -/

namespace ZF

/-- Extend a graph on `d` to its successor by assigning `b` to the new input `d`. -/
fol_theorem functionOn_append : ZF ⊢
    ∀ h d f b, functionOn(h, d) → d ∉ d → successor(d, f) →
      ∃ k, functionOn(k, f) ∧
        (∀ i a, i ∈ d → (valueAt(k, i, a) ↔ valueAt(h, i, a))) ∧ valueAt(k, d, b) := by
  pintro h d f b graph fresh succ
  pcases orderedPair_exists[d, b] with ⟨p, hp⟩
  phave adjoin : ∃ k, ∀ q, q ∈ k ↔ (q ∈ h ∨ q = p)
  · pcases ZF.pairing[p, p] with ⟨s, hs⟩
    pcases ZF.pairing[h, s] with ⟨u, hu⟩
    pcases ZF.unionSet[u] with ⟨k, hk⟩
    pexists k
    pintro q
    pconstructor
    · pintro hq
      phave containing : ∃ t, t ∈ u ∧ q ∈ t
      · papply hk[q]
        pexact hq
      · pcases containing with ⟨t, ht, hqt⟩
        phave cases : t = h ∨ t = s
        · papply hu[t]
          pexact ht
        · pcases cases with eq | eq
          · pleft
            phave reverse : h = t
            · psymm
              pexact eq
            · psubst reverse
              pexact hqt
          · pright
            papply unorderedPair_self_mem[p, s, q]
            · pexact hs
            · phave reverse : s = t
              · psymm
                pexact eq
              · psubst reverse
                pexact hqt
    · pintro hq
      papply hk[q]
      pcases hq with old | new
      · pexists h
        pconstructor
        · papply hu[h]
          pleft
          prefl
        · pexact old
      · pexists s
        pconstructor
        · papply hu[s]
          pright
          prefl
        · papply hs[q]
          pleft
          pexact new
  · pcases adjoin with ⟨k, hk⟩
    phave values : ∀ i a, valueAt(k, i, a) ↔ (valueAt(h, i, a) ∨ (i = d ∧ a = b))
    · pintro i a
      pconstructor
      · pintro value
        pcases value with ⟨q, hq, pair⟩
        phave member : q ∈ h ∨ q = p
        · papply hk[q]
          pexact hq
        · pcases member with old | eq
          · pleft
            papply valueAt_of_orderedPair[h, i, a, q]
            · pexact old
            · pexact pair
          · pright
            papply orderedPair_inj[i, a, d, b, q]
            · pexact pair
            · psubst eq
              pexact hp
      · pintro value
        pcases value with old | ⟨ei, ea⟩
        · pcases old with ⟨q, hq, pair⟩
          papply valueAt_of_orderedPair[k, i, a, q]
          · papply hk[q]
            pleft
            pexact hq
          · pexact pair
        · psubst ei
          psubst ea
          papply valueAt_of_orderedPair[k, d, b, p]
          · papply hk[p]
            pright
            prefl
          · pexact hp
    · pcases graph with ⟨entries, total⟩
      phave agrees : ∀ i a, i ∈ d → (valueAt(k, i, a) ↔ valueAt(h, i, a))
      · pintro i a hi
        pconstructor
        · pintro value
          phave cases : valueAt(h, i, a) ∨ (i = d ∧ a = b)
          · papply values[i, a]
            pexact value
          · pcases cases with old | ⟨ei, _⟩
            · pexact old
            · pexfalso
              phave absent : i ∉ d
              · psubst ei
                pexact fresh
              · papply absent
                pexact hi
        · pintro old
          papply values[i, a]
          pleft
          pexact old
      · phave valueNew : valueAt(k, d, b)
        · papply values[d, b]
          pright
          pconstructor
          · prefl
          · prefl
        · pexists k
          pconstructor
          · pconstructor
            · pintro q hq
              phave member : q ∈ h ∨ q = p
              · papply hk[q]
                pexact hq
              · pcases member with old | eq
                · phave coords : ∃ i a, i ∈ d ∧ orderedPair(i, a, q)
                  · papply entries[q]
                    pexact old
                  · pcases coords with ⟨i, a, hi, pair⟩
                    pexists i
                    pexists a
                    pconstructor
                    · papply succ[i]
                      pleft
                      pexact hi
                    · pexact pair
                · psubst eq
                  pexists d
                  pexists b
                  pconstructor
                  · papply successor_mem_self[d, f]
                    pexact succ
                  · pexact hp
            · pintro i hi
              phave input : i ∈ d ∨ i = d
              · papply succ[i]
                pexact hi
              · pcases input with old | eq
                · phave entry : ∃ a, valueAt(h, i, a) ∧ ∀ z, valueAt(h, i, z) → z = a
                  · papply total[i]
                    pexact old
                  · pcases entry with ⟨a, ha, unique⟩
                    pexists a
                    pconstructor
                    · papply agrees[i, a]
                      · pexact old
                      · pexact ha
                    · pintro z hz
                      papply unique[z]
                      papply agrees[i, z]
                      · pexact old
                      · pexact hz
                · psubst eq
                  pexists b
                  pconstructor
                  · pexact valueNew
                  · pintro z hz
                    phave cases : valueAt(h, d, z) ∨ (d = d ∧ z = b)
                    · papply values[d, z]
                      pexact hz
                    · pcases cases with old | ⟨_, ez⟩
                      · pcases old with ⟨q, hq, pair⟩
                        phave coords : ∃ i a, i ∈ d ∧ orderedPair(i, a, q)
                        · papply entries[q]
                          pexact hq
                        · pcases coords with ⟨i, a, hi, other⟩
                          phave same : i = d ∧ a = z
                          · papply orderedPair_inj[i, a, d, z, q]
                            · pexact other
                            · pexact pair
                          · pcases same with ⟨ei, _⟩
                            pexfalso
                            phave absent : i ∉ d
                            · psubst ei
                              pexact fresh
                            · papply absent
                              pexact hi
                      · pexact ez
          · pconstructor
            · pexact agrees
            · pexact valueNew

/-- The desired pairs can be separated from the second power set of the union of a and b. -/
fol_theorem exists_cartesianProduct : ZF ⊢ ∀ a b, ∃ p, cartesianProduct(a, b, p) := by
  pintro a b
  pcases unorderedPair_exists[a, b] with ⟨s, hs⟩
  pcases ZF.unionSet[s] with ⟨u, hu⟩
  pcases ZF.powerSet[u] with ⟨p, hp⟩
  pcases ZF.powerSet[p] with ⟨q, hq⟩
  papply (separate_bounded_predicate
    (fun c => ∃ x y, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, c)))[q]
  pintro c described
  pcases described with ⟨x, y, hx, hy, pair⟩
  phave xu : x ∈ u
  · papply hu[x]
    pexists a
    pconstructor
    · papply unorderedPair_mem_left[a, b, s]
      pexact hs
    · pexact hx
  phave yu : y ∈ u
  · papply hu[y]
    pexists b
    pconstructor
    · papply unorderedPair_mem_right[a, b, s]
      pexact hs
    · pexact hy
  pcases pair with ⟨l, r, hl, hr, hpair⟩
  papply hq[c]
  pintro t ht
  phave cases : t = l ∨ t = r
  · papply unorderedPair_mem_cases[l, r, c, t]
    · pexact hpair
    · pexact ht
  pcases cases with eq | eq
  · psubst eq
    papply hp[l]
    pintro z hz
    phave same : z = x
    · papply unorderedPair_self_mem[x, l, z]
      · pexact hl
      · pexact hz
    psubst same
    pexact xu
  · psubst eq
    papply hp[r]
    pintro z hz
    phave cases : z = x ∨ z = y
    · papply unorderedPair_mem_cases[x, y, r, z]
      · pexact hr
      · pexact hz
    pcases cases with eq | eq
    · psubst eq
      pexact xu
    · psubst eq
      pexact yu

/-- The union of the values of a graph on a set exists. -/
fol_theorem iUnion_exists : ZF ⊢ ∀ h d, functionOn(h, d) →
    ∃ b, iUnion(h, d, b) := by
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

end ZF

end FOL

end
