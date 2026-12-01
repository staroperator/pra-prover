module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Transfinite recursion and countable iteration in ZF

This module proves the transfinite recursion theorem along ordinals for functional step
formulas and specializes countable iteration along ω to build sets closed under a functional
step operation.

- `SetTheory.recursiveHistory` and `SetTheory.recursiveValue` express computation histories on
  ordinal domains where each stage depends on the restricted graph of earlier values.
- `ZF.recursive_history_exists_unique` proves existence and uniqueness of the recursive
  history on every ordinal domain when the step formula defines a unique value.
- `ZF.exists_omega_iteration` and `ZF.exists_set_closed_under_iteration` iterate a set-valued
  step along ω and take the union of the stages to obtain a closed set containing the base.
-/

pra

/-! ## Transfinite recursion along ordinals -/

namespace FOL

namespace SetTheory

/-- The graph k agrees with h on d and has domain d. -/
fol_def graphRestriction over SetTheory : formula of 3 := fun h d k =>
  functionOn(k, d) ∧ ∀ i a, i ∈ d → (valueAt(k, i, a) ↔ valueAt(h, i, a))

/-- At index i, the step formula S receives only the graph of the values below i. -/
fol_def recursiveHistory over SetTheory (S : formula of 3) : formula of 2 := fun d h =>
  functionOn(h, d) ∧
    ∀ i a, i ∈ d → valueAt(h, i, a) → ∃ k, graphRestriction(h, i, k) ∧ S(i, k, a)

/-- The result of applying S at i to an earlier history. -/
fol_def recursiveValue over SetTheory (S : formula of 3) : formula of 2 := fun i a =>
  ∃ k, (recursiveHistory S)(i, k) ∧ S(i, k, a)

end SetTheory

namespace ZF

open SetTheory

fol_theorem graph_eq_of_agree : ZF ⊢ ∀ h k d, functionOn(h, d) → functionOn(k, d) →
    (∀ i a, i ∈ d → (valueAt(h, i, a) ↔ valueAt(k, i, a))) → h = k := by
  pintro h k d hf kf agree
  phave forward : ∀ p, p ∈ h → p ∈ k
  · papply graph_subset_of_values[h, k, d]
    · pexact hf
    · pintro i a hi ha
      papply agree[i, a]
      · pexact hi
      · pexact ha
  phave backward : ∀ p, p ∈ k → p ∈ h
  · papply graph_subset_of_values[k, h, d]
    · pexact kf
    · pintro i a hi ha
      papply agree[i, a]
      · pexact hi
      · pexact ha
  papply ZF.extensionality[h, k]
  pintro p
  pconstructor
  · pexact forward[p]
  · pexact backward[p]

fol_theorem recursive_history_restrict (S : formula of 3) : ZF ⊢
    ∀ h d e k, (recursiveHistory S)(d, h) → transitive(e) →
      (∀ i, i ∈ e → i ∈ d) → graphRestriction(h, e, k) →
      (recursiveHistory S)(e, k) := by
  pintro h d e k history trans subset restrict
  pcases history with ⟨_, stages⟩
  pcases restrict with ⟨graph, agrees⟩
  pconstructor
  · pexact graph
  · pintro i a hi ha
    phave previous : ∃ l, graphRestriction(h, i, l) ∧ S(i, l, a)
    · papply stages[i, a]
      · papply subset[i]
        pexact hi
      · papply agrees[i, a]
        · pexact hi
        · pexact ha
    pcases previous with ⟨l, ⟨lf, la⟩, step⟩
    pexists l
    pconstructor
    · pconstructor
      · pexact lf
      · pintro j b hj
        phave hje : j ∈ e
        · papply trans[i, j]
          · pexact hi
          · pexact hj
        pconstructor
        · pintro hv
          papply agrees[j, b]
          · pexact hje
          · papply la[j, b]
            · pexact hj
            · pexact hv
        · pintro hv
          papply la[j, b]
          · pexact hj
          · papply agrees[j, b]
            · pexact hje
            · pexact hv
    · pexact step

fol_theorem recursive_value_of_history (S : formula of 3) : ZF ⊢
    ∀ d h i a, ordinal(d) → (recursiveHistory S)(d, h) →
      i ∈ d → valueAt(h, i, a) → (recursiveValue S)(i, a) := by
  pintro d h i a hd history hi ha
  pcases history with ⟨graph, stages⟩
  phave previous : ∃ k, graphRestriction(h, i, k) ∧ S(i, k, a)
  · papply stages[i, a]
    · pexact hi
    · pexact ha
  pcases previous with ⟨k, restrict, step⟩
  pexists k
  pconstructor
  · papply (recursive_history_restrict S)[h, d, i, k]
    · pconstructor
      · pexact graph
      · pexact stages
    · phave ord : ordinal(i)
      · papply ordinal_of_mem[d, i]
        · pexact hd
        · pexact hi
      pcases ord with ⟨trans, _⟩
      pexact trans
    · pintro j hj
      papply mem_of_mem_of_ordinal[d, i, j]
      · pexact hd
      · pexact hi
      · pexact hj
    · pexact restrict
  · pexact step

fol_theorem graphRestriction_of_values : ZF ⊢ ∀ h d i k,
    functionOn(h, d) → functionOn(k, i) → (∀ j, j ∈ i → j ∈ d) →
    (∀ j b, j ∈ i → valueAt(k, j, b) → valueAt(h, j, b)) →
    graphRestriction(h, i, k) := by
  pintro h d i k graph kgraph subset forward
  pcases kgraph with ⟨pairs, total⟩
  pconstructor
  · pconstructor
    · pexact pairs
    · pexact total
  · pintro j b hj
    pconstructor
    · papply forward[j, b]
      pexact hj
    · pintro hb
      phave some : ∃ v, valueAt(k, j, v) ∧ ∀ z, valueAt(k, j, z) → z = v
      · papply total[j]
        pexact hj
      pcases some with ⟨v, hv, _⟩
      phave same : b = v
      · papply valueAt_unique[h, d, j, b, v]
        · pexact graph
        · papply subset[j]
          pexact hj
        · pexact hb
        · papply forward[j, v]
          · pexact hj
          · pexact hv
      psubst same
      pexact hv

fol_theorem recursive_history_graphRestriction (S : formula of 3) : ZF ⊢
    ∀ d h i k, ordinal(i) → functionOn(h, d) →
      (∀ j, j ∈ i → j ∈ d) →
      (∀ j b, j ∈ d → (recursiveValue S)(j, b) → valueAt(h, j, b)) →
      (recursiveHistory S)(i, k) → graphRestriction(h, i, k) := by
  pintro d h i k hi graph subset values history
  papply graphRestriction_of_values[h, d, i, k]
  · pexact graph
  · pcases history with ⟨kgraph, _⟩
    pexact kgraph
  · pexact subset
  · pintro j b hj hb
    papply values[j, b]
    · papply subset[j]
      pexact hj
    · papply (recursive_value_of_history S)[i, k, j, b]
      · pexact hi
      · pexact history
      · pexact hj
      · pexact hb

fol_theorem recursive_history_collect (S : formula of 3) : ZF ⊢
    ∀ d, ordinal(d) →
      (∀ i, i ∈ d → ∃ a, (recursiveValue S)(i, a) ∧
        ∀ b, (recursiveValue S)(i, b) → b = a) →
      ∃ h, (recursiveHistory S)(d, h) ∧ ∀ k, (recursiveHistory S)(d, k) → k = h := by
  pintro d hd total
  phave collected : ∃ h, functionOn(h, d) ∧
      ∀ i a, valueAt(h, i, a) ↔ ((recursiveValue S)(i, a) ∧ i ∈ d)
  · papply (functionGraph_exists (fun i a => (recursiveValue S)(i, a)))[d]
    pexact total
  pcases collected with ⟨h, graph, values⟩
  phave stage : ∀ i a, i ∈ d → valueAt(h, i, a) →
      ∃ k, graphRestriction(h, i, k) ∧ S(i, k, a)
  · pintro i a hi ha
    phave selected : (recursiveValue S)(i, a) ∧ i ∈ d
    · papply values[i, a]
      pexact ha
    pcases selected with ⟨⟨k, hk, step⟩, _⟩
    phave ord : ordinal(i)
    · papply ordinal_of_mem[d, i]
      · pexact hd
      · pexact hi
    pexists k
    pconstructor
    · papply (recursive_history_graphRestriction S)[d, h, i, k]
      · pexact ord
      · pexact graph
      · pintro j hj
        papply mem_of_mem_of_ordinal[d, i, j]
        · pexact hd
        · pexact hi
        · pexact hj
      · pintro j b hj hb
        papply values[j, b]
        pconstructor
        · pexact hb
        · pexact hj
      · pexact hk
    · pexact step
  pexists h
  pconstructor
  · pconstructor
    · pexact graph
    · pexact stage
  · pintro k hk
    phave restriction : graphRestriction(h, d, k)
    · papply (recursive_history_graphRestriction S)[d, h, d, k]
      · pexact hd
      · pexact graph
      · pintro i hi
        pexact hi
      · pintro j b hj hb
        papply values[j, b]
        pconstructor
        · pexact hb
        · pexact hj
      · pexact hk
    pcases restriction with ⟨kgraph, agrees⟩
    papply graph_eq_of_agree[k, h, d]
    · pexact kgraph
    · pexact graph
    · pexact agrees

/-- A step formula with a unique result on every earlier history determines a unique history
on each ordinal. -/
fol_theorem recursive_history_exists_unique (S : formula of 3) : ZF ⊢
    (∀ i k, ordinal(i) → (recursiveHistory S)(i, k) →
      ∃ a, S(i, k, a) ∧ ∀ b, S(i, k, b) → b = a) →
    ∀ d, ordinal(d) →
      ∃ h, (recursiveHistory S)(d, h) ∧ ∀ k, (recursiveHistory S)(d, k) → k = h := by
  pintro step d hd
  pcases successor_exists[d] with ⟨e, he⟩
  phave induction : ∀ t, t ∈ e →
      ∃ h, (recursiveHistory S)(t, h) ∧ ∀ k, (recursiveHistory S)(t, k) → k = h
  · papply (ordinal_induction (fun t =>
        ∃ h, (recursiveHistory S)(t, h) ∧ ∀ k, (recursiveHistory S)(t, k) → k = h))[e]
    · papply ordinal_successor[d, e]
      · pexact hd
      · pexact he
    · pintro t ht previous
      phave htord : ordinal(t)
      · papply ordinal_of_mem[e, t]
        · papply ordinal_successor[d, e]
          · pexact hd
          · pexact he
        · pexact ht
      papply (recursive_history_collect S)[t]
      · pexact htord
      · pintro i hi
        phave hiord : ordinal(i)
        · papply ordinal_of_mem[t, i]
          · pexact htord
          · pexact hi
        phave history : ∃ k, (recursiveHistory S)(i, k) ∧
            ∀ l, (recursiveHistory S)(i, l) → l = k
        · papply previous[i]
          pexact hi
        pcases history with ⟨k, hk, uniqueHistory⟩
        phave result : ∃ a, S(i, k, a) ∧ ∀ b, S(i, k, b) → b = a
        · papply step[i, k]
          · pexact hiord
          · pexact hk
        pcases result with ⟨a, ha, uniqueValue⟩
        pexists a
        pconstructor
        · pexists k
          pconstructor
          · pexact hk
          · pexact ha
        · pintro b hb
          pcases hb with ⟨l, hl, hb⟩
          phave same : l = k
          · papply uniqueHistory[l]
            pexact hl
          prw [same] at hb
          papply uniqueValue[b]
          pexact hb
  papply induction[d]
  papply successor_mem_self[d, e]
  pexact he

end ZF

end FOL

/-! ## Countable iteration and closure on ω -/

namespace FOL.ZF

open SetTheory

/-- A history ending at `n` is a graph on its successor, starting at the empty index `e`. -/
fol_def finiteIteration over SetTheory (P : formula of 2) : formula of 4 :=
  fun e a n v => finiteOrdinal(n) ∧ ∃ d h, successor(n, d) ∧ functionOn(h, d) ∧
    e ∈ d ∧ valueAt(h, e, a) ∧ valueAt(h, n, v) ∧
      ∀ i j u w, j ∈ d → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, w) → P(u, w)

fol_theorem finiteIteration_zero (P : formula of 2) : ZF ⊢ ∀ e a, isEmpty(e) →
    (finiteIteration (fun u v => P(u, v)))(e, a, e, a) := by
  pintro e a empty
  pcases successor_exists[e] with ⟨d, hd⟩
  phave initial : ∃ h, functionOn(h, d) ∧ valueAt(h, e, a)
  · papply functionOn_successor_empty[e, d, a]
    · pexact empty
    · pexact hd
  pcases initial with ⟨h, graph, base⟩
  pconstructor
  · papply finiteOrdinal_empty[e]
    pexact empty
  pexists d
  pexists h
  pconstructor
  · pexact hd
  pconstructor
  · pexact graph
  pconstructor
  · papply successor_mem_self[e, d]
    pexact hd
  pconstructor
  · pexact base
  pconstructor
  · pexact base
  pintro i j u v hj succ hu hv
  phave eq : j = e
  · papply empty_successor_mem[e, d, j]
    · pexact empty
    · pexact hd
    · pexact hj
  pexfalso
  papply empty_not_successor[e, i]
  · pexact empty
  · phave reverse : e = j
    · psymm
      pexact eq
    psubst reverse
    pexact succ

fol_theorem finiteIteration_unique (P : formula of 2) : ZF ⊢ ∀ e a n y z,
    (∀ j, isEmpty(j) → j = e) →
    (∀ u v w, P(u, v) → P(u, w) → v = w) →
    (finiteIteration (fun u v => P(u, v)))(e, a, n, y) →
    (finiteIteration (fun u v => P(u, v)))(e, a, n, z) → y = z := by
  pintro e a n y z sameEmpty deterministic leftHistory rightHistory
  pcases leftHistory with ⟨finite, d, h, nextD, leftGraph, _, leftBase, leftLast, leftStep⟩
  pcases rightHistory with ⟨_, c, g, nextC, rightGraph, eMem, rightBase, rightLast, rightStep⟩
  phave domains : c = d
  · papply successor_unique[n, c, d]
    · pexact nextC
    · pexact nextD
  phave ordinalD : ordinal(d)
  · papply ordinal_successor[n, d]
    · pcases finite with ⟨ord, _⟩
      pexact ord
    · pexact nextD
  pcases ordinalD with ⟨trans, _⟩
  phave agreement : ∀ j, finiteOrdinal(j) →
      ∀ u v, j ∈ d → valueAt(h, j, u) → valueAt(g, j, v) → u = v
  · papply (finiteOrdinal_induction (fun j =>
      ∀ u v, j ∈ d → valueAt(h, j, u) → valueAt(g, j, v) → u = v))
    · pintro j empty u v hj leftVal rightVal
      phave je : j = e
      · papply sameEmpty[j]
        pexact empty
      phave ub : u = a
      · papply valueAt_unique[h, d, j, u, a]
        · pexact leftGraph
        · pexact hj
        · pexact leftVal
        · psubst je
          pexact leftBase
      phave vb : v = a
      · papply valueAt_unique[g, c, j, v, a]
        · pexact rightGraph
        · psubst je
          pexact eMem
        · pexact rightVal
        · psubst je
          pexact rightBase
      psubst ub
      psubst vb
      prefl
    · pintro i j finiteI next agree u v hj leftVal rightVal
      phave hi : i ∈ d
      · papply trans[j, i]
        · pexact hj
        · papply successor_mem_self[i, j]
          pexact next
      phave jc : j ∈ c
      · psubst domains
        pexact hj
      phave ic : i ∈ c
      · psubst domains
        pexact hi
      pcases leftGraph with ⟨_, leftTotal⟩
      pcases rightGraph with ⟨_, rightTotal⟩
      phave leftInput : ∃ x, valueAt(h, i, x) ∧ ∀ w, valueAt(h, i, w) → w = x
      · papply leftTotal[i]
        pexact hi
      phave rightInput : ∃ x, valueAt(g, i, x) ∧ ∀ w, valueAt(g, i, w) → w = x
      · papply rightTotal[i]
        pexact ic
      pcases leftInput with ⟨x, hx, _⟩
      pcases rightInput with ⟨w, hw, _⟩
      phave same : x = w
      · papply agree[x, w]
        · pexact hi
        · pexact hx
        · pexact hw
      papply deterministic[x, u, v]
      · papply leftStep[i, j, x, u]
        · pexact hj
        · pexact next
        · pexact hx
        · pexact leftVal
      · papply rightStep[i, j, x, v]
        · pexact jc
        · pexact next
        · psubst same
          pexact hw
        · pexact rightVal
  papply agreement[n, y, z]
  · pexact finite
  · papply successor_mem_self[n, d]
    pexact nextD
  · pexact leftLast
  · pexact rightLast

fol_theorem finiteIteration_successor (P : formula of 2) : ZF ⊢ ∀ z a n d u v,
    finiteOrdinal(n) → successor(n, d) →
    (finiteIteration (fun x y => P(x, y)))(z, a, n, u) → P(u, v) →
    (finiteIteration (fun x y => P(x, y)))(z, a, d, v) := by
  pintro z a n d u v hn hd history next
  phave ord : ordinal(n)
  · pcases hn with ⟨ord, _⟩
    pexact ord
  pcases history with ⟨_, s, h, hs, hh, zd, initial, last, steps⟩
  phave eq : s = d
  · papply successor_unique[n, s, d]
    · pexact hs
    · pexact hd
  phave reverse : d = s
  · psymm
    pexact eq
  pcases successor_exists[d] with ⟨f, hf⟩
  phave extended : ∃ k, functionOn(k, f) ∧
        (∀ i a, i ∈ d → (valueAt(k, i, a) ↔ valueAt(h, i, a))) ∧ valueAt(k, d, v)
  · papply functionOn_append[h, d, f, v]
    · psubst reverse
      pexact hh
    · papply not_mem_self[d]
    · pexact hf
  pcases extended with ⟨k, hk, same, final⟩
  phave nd : n ∈ d
  · papply successor_mem_self[n, d]
    pexact hd
  phave df : d ∈ f
  · papply successor_mem_self[d, f]
    pexact hf
  phave od : ordinal(d)
  · papply ordinal_successor[n, d]
    · pexact ord
    · pexact hd
  pconstructor
  · papply finiteOrdinal_successor[n, d]
    · pexact hn
    · pexact hd
  pexists f
  pexists k
  pconstructor
  · pexact hf
  pconstructor
  · pexact hk
  pconstructor
  · papply hf[z]
    pleft
    psubst reverse
    pexact zd
  pconstructor
  · phave agree : valueAt(k, z, a) ↔ valueAt(h, z, a)
    · papply same[z, a]
      psubst reverse
      pexact zd
    papply agree
    pexact initial
  pconstructor
  · pexact final
  · pintro i j a b' hj hs ha hb'
    phave cases : j ∈ d ∨ j = d
    · papply hf[j]
      pexact hj
    pcases cases with old | new
    · phave hi : i ∈ d
      · papply mem_of_mem_of_ordinal[d, j, i]
        · pexact od
        · pexact old
        · papply successor_mem_self[i, j]
          pexact hs
      phave agi : valueAt(k, i, a) ↔ valueAt(h, i, a)
      · papply same[i, a]
        pexact hi
      phave agj : valueAt(k, j, b') ↔ valueAt(h, j, b')
      · papply same[j, b']
        pexact old
      phave stepOld : j ∈ d → successor(i, j) → valueAt(h, i, a) →
          valueAt(h, j, b') → P(a, b')
      · psubst reverse
        pexact steps[i, j, a, b']
      papply stepOld
      · pexact old
      · pexact hs
      · papply agi
        pexact ha
      · papply agj
        pexact hb'
    · phave revJ : d = j
      · psymm
        pexact new
      phave eq : i = n
      · papply successor_inj[i, n, d]
        · psubst revJ
          pexact hs
        · pexact hd
      psubst eq
      phave agree : valueAt(k, n, a) ↔ valueAt(h, n, a)
      · papply same[n, a]
        pexact nd
      phave useOld : a = u
      · papply valueAt_unique[h, d, n, a, u]
        · psubst reverse
          pexact hh
        · pexact nd
        · papply agree
          phave revI : n = i
          · psymm
            pexact eq
          · psubst revI
            pexact ha
        · pexact last
      phave useNew : b' = v
      · papply valueAt_unique[k, f, d, b', v]
        · pexact hk
        · pexact df
        · psubst revJ
          pexact hb'
        · pexact final
      psubst useOld
      psubst useNew
      pexact next

/-- A total, single-valued relation determines a set-valued iteration on the finite ordinals. -/
fol_theorem exists_omega_iteration (P : formula of 2) : ZF ⊢
    (∀ u, ∃ v, P(u, v) ∧ ∀ w, P(u, w) → w = v) →
    ∀ a omega, (∀ n, n ∈ omega ↔ finiteOrdinal(n)) →
    ∃ h, functionOn(h, omega) ∧ (∀ e, isEmpty(e) → valueAt(h, e, a)) ∧
      ∀ n m u v, n ∈ omega → successor(n, m) →
        valueAt(h, n, u) → valueAt(h, m, v) → P(u, v) := by
  pintro total a omega members
  pcases exists_unique_empty with ⟨e, empty, sameEmpty⟩
  phave deterministic : ∀ u v w, P(u, v) → P(u, w) → v = w
  · pintro u v w hv hw
    pcases total[u] with ⟨x, _, unique⟩
    phave vx : v = x
    · papply unique[v]
      pexact hv
    phave wx : w = x
    · papply unique[w]
      pexact hw
    psubst vx
    psymm
    pexact wx
  phave histories : ∀ n, finiteOrdinal(n) →
      ∃ v, (finiteIteration (fun u w => P(u, w)))(e, a, n, v)
  · papply (finiteOrdinal_induction (fun n =>
      ∃ v, (finiteIteration (fun u w => P(u, w)))(e, a, n, v)))
    · pintro z hz
      phave ze : z = e
      · papply sameEmpty[z]
        pexact hz
      psubst ze
      pexists a
      papply (finiteIteration_zero (fun u w => P(u, w)))[e, a]
      pexact empty
    · pintro n m hn next previous
      pcases previous with ⟨u, history⟩
      pcases total[u] with ⟨v, step, _⟩
      pexists v
      papply (finiteIteration_successor (fun x y => P(x, y)))[e, a, n, m, u, v]
      · pexact hn
      · pexact next
      · pexact history
      · pexact step
  phave collected : ∃ h, functionOn(h, omega) ∧ ∀ n v, valueAt(h, n, v) ↔
      ((finiteIteration (fun u w => P(u, w)))(e, a, n, v) ∧ n ∈ omega)
  · papply (functionGraph_exists
      (fun n v => (finiteIteration (fun u w => P(u, w)))(e, a, n, v)))[omega]
    pintro n hn
    phave someValue : ∃ v, (finiteIteration (fun u w => P(u, w)))(e, a, n, v)
    · papply histories[n]
      papply members[n]
      pexact hn
    pcases someValue with ⟨v, history⟩
    pexists v
    pconstructor
    · pexact history
    · pintro w other
      papply (finiteIteration_unique (fun u x => P(u, x)))[e, a, n, w, v]
      · pexact sameEmpty
      · pexact deterministic
      · pexact other
      · pexact history
  pcases collected with ⟨h, graph, values⟩
  pexists h
  pconstructor
  · pexact graph
  pconstructor
  · pintro z hz
    phave ze : z = e
    · papply sameEmpty[z]
      pexact hz
    psubst ze
    papply values[e, a]
    pconstructor
    · papply (finiteIteration_zero (fun u w => P(u, w)))[e, a]
      pexact empty
    · papply members[e]
      papply finiteOrdinal_empty[e]
      pexact empty
  · pintro n m u v hn next hu hv
    phave finite : finiteOrdinal(n)
    · papply members[n]
      pexact hn
    phave previous : (finiteIteration (fun x y => P(x, y)))(e, a, n, u) ∧ n ∈ omega
    · papply values[n, u]
      pexact hu
    pcases previous with ⟨history, _⟩
    pcases total[u] with ⟨w, step, _⟩
    phave extended : (finiteIteration (fun x y => P(x, y)))(e, a, m, w)
    · papply (finiteIteration_successor (fun x y => P(x, y)))[e, a, n, m, u, w]
      · pexact finite
      · pexact next
      · pexact history
      · pexact step
    phave last : (finiteIteration (fun x y => P(x, y)))(e, a, m, v) ∧ m ∈ omega
    · papply values[m, v]
      pexact hv
    pcases last with ⟨other, _⟩
    phave eq : v = w
    · papply (finiteIteration_unique (fun x y => P(x, y)))[e, a, m, v, w]
      · pexact sameEmpty
      · pexact deterministic
      · pexact other
      · pexact extended
    psubst eq
    pexact step

/-- Every ordinal belongs to a set of ordinals closed under a total, single-valued step
that maps ordinals to ordinals. -/
fol_theorem exists_set_closed_under_iteration (R : formula of 2) : ZF ⊢
    (∀ u, ∃ v, R(u, v) ∧ ∀ w, R(u, w) → w = v) →
    (∀ u v, ordinal(u) → R(u, v) → ordinal(v)) →
    ∀ i, ordinal(i) →
      ∃ r, i ∈ r ∧ (∀ j, j ∈ r → ordinal(j)) ∧
        ∀ j, j ∈ r → ∃ k, k ∈ r ∧ R(j, k) := by
  pintro total ordinalStep i hi
  pcases exists_omega_limit with ⟨omega, _, finite⟩
  phave history : ∃ h, functionOn(h, omega) ∧ (∀ e, isEmpty(e) → valueAt(h, e, i)) ∧
      ∀ n m u v, n ∈ omega → successor(n, m) →
        valueAt(h, n, u) → valueAt(h, m, v) → R(u, v)
  · papply (exists_omega_iteration (fun u v => R(u, v)))[i, omega]
    · pexact total
    · pexact finite
  pcases history with ⟨h, graph, start, next⟩
  pcases graph with ⟨_, values⟩
  phave image : ∃ s, ∀ j, j ∈ s ↔ (∃ n, n ∈ omega ∧ valueAt(h, n, j))
  · papply (ZF.replacement (fun d n j => valueAt(h, n, j)))[omega]
    pexact values
  pcases image with ⟨s, hs⟩
  pcases (ZF.separate (fun d j => ordinal(j)))[s] with ⟨r, hr⟩
  phave fromIndex : ∀ n j, n ∈ omega → valueAt(h, n, j) → ordinal(j) → j ∈ r
  · pintro n j hn v hj
    papply hr[j]
    pconstructor
    · papply hs[j]
      pexists n
      pconstructor
      · pexact hn
      · pexact v
    · pexact hj
  pexists r
  pconstructor
  · pcases ZF.emptySet with ⟨e, empty⟩
    papply fromIndex[e, i]
    · papply finite[e]
      papply finiteOrdinal_empty[e]
      pexact empty
    · papply start[e]
      pexact empty
    · pexact hi
  · pconstructor
    · pintro j hj
      phave member : j ∈ s ∧ ordinal(j)
      · papply hr[j]
        pexact hj
      pcases member with ⟨_, oj⟩
      pexact oj
    · pintro j hj
      phave member : j ∈ s ∧ ordinal(j)
      · papply hr[j]
        pexact hj
      pcases member with ⟨js, oj⟩
      phave index : ∃ n, n ∈ omega ∧ valueAt(h, n, j)
      · papply hs[j]
        pexact js
      pcases index with ⟨n, hn, value⟩
      pcases successor_exists[n] with ⟨m, succ⟩
      phave hm : m ∈ omega
      · papply finite[m]
        papply finiteOrdinal_successor[n, m]
        · papply finite[n]
          pexact hn
        · pexact succ
      phave existsValue : ∃ k, valueAt(h, m, k) ∧ ∀ w, valueAt(h, m, w) → w = k
      · papply values[m]
        pexact hm
      pcases existsValue with ⟨k, valueNext, _⟩
      phave step : R(j, k)
      · papply next[n, m, j, k]
        · pexact hn
        · pexact succ
        · pexact value
        · pexact valueNext
      pexists k
      pconstructor
      · papply fromIndex[m, k]
        · pexact hm
        · pexact valueNext
        · papply ordinalStep[j, k]
          · pexact oj
          · pexact step
      · pexact step

end FOL.ZF

end
