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

/-- At index i, the step formula S receives only the graph of the values below i. -/
fol_def recursiveHistory over SetTheory (S : formula of 3) : formula of 2 := fun d h =>
  functionOn h d ∧
    ∀ i a, i ∈ d → valueAt h i a → ∃ k, graphRestriction(h, i, k) ∧ S(i, k, a)

/-- The result of applying S at i to an earlier history. -/
fol_def recursiveValue over SetTheory (S : formula of 3) : formula of 2 := fun i a =>
  ∃ k, (recursiveHistory S)(i, k) ∧ S(i, k, a)

end SetTheory

namespace ZF

open SetTheory

fol_theorem graph_eq_of_agree : ZF ⊢ ∀ h k d, functionOn h d → functionOn k d →
    (∀ i a, i ∈ d → (valueAt h i a ↔ valueAt k i a)) → h = k := by
  pintro h k d hf kf agree
  phave forward : ∀ p, p ∈ h → p ∈ k
  · papply graph_subset_of_values(h, k, d)[hf]
    pintro i a hi ha
    pexact and_left[agree(i, a)[hi], ha]
  phave backward : ∀ p, p ∈ k → p ∈ h
  · papply graph_subset_of_values(k, h, d)[kf]
    pintro i a hi ha
    pexact and_right[agree(i, a)[hi], ha]
  papply ZF.extensionality(h, k)
  pintro p
  pconstructor
  · pexact forward(p)
  · pexact backward(p)

fol_theorem recursive_history_restrict (S : formula of 3) : ZF ⊢
    ∀ h d e k, (recursiveHistory S)(d, h) → transitive e →
      (∀ i, i ∈ e → i ∈ d) → graphRestriction(h, e, k) →
      (recursiveHistory S)(e, k) := by
  pintro h d e k ⟨_, stages⟩ trans subset ⟨graph, agrees⟩
  pconstructor
  · pexact graph
  · pintro i a hi ha
    pcases stages(i, a)[subset(i)[hi], and_left[agrees(i, a)[hi], ha]] with ⟨l, ⟨lf, la⟩, step⟩
    pexists l
    pconstructor
    · pconstructor
      · pexact lf
      · pintro j b hj
        phave hje : j ∈ e := trans(i, j)[hi, hj]
        pconstructor
        · pintro hv
          pexact and_right[agrees(j, b)[hje], and_left[la(j, b)[hj], hv]]
        · pintro hv
          pexact and_right[la(j, b)[hj], and_left[agrees(j, b)[hje], hv]]
    · pexact step

fol_theorem recursive_value_of_history (S : formula of 3) : ZF ⊢
    ∀ d h i a, ordinal d → (recursiveHistory S)(d, h) →
      i ∈ d → valueAt h i a → (recursiveValue S)(i, a) := by
  pintro d h i a hd history hi ha
  pcases and_right[history](i, a)[hi, ha] with ⟨k, restrict, step⟩
  phave trans : transitive i := and_left[ordinal_of_mem(d, i)[hd, hi]]
  phave subset : ∀ j, j ∈ i → j ∈ d
  · pintro j hj
    pexact mem_of_mem_of_ordinal(d, i, j)[hd, hi, hj]
  pexact ⟨k, (recursive_history_restrict S)(h, d, i, k)[history, trans, subset, restrict], step⟩

fol_theorem graphRestriction_of_values : ZF ⊢ ∀ h d i k,
    functionOn h d → functionOn k i → (∀ j, j ∈ i → j ∈ d) →
    (∀ j b, j ∈ i → valueAt k j b → valueAt h j b) →
    graphRestriction(h, i, k) := by
  pintro h d i k graph kgraph subset forward
  pconstructor
  · pexact kgraph
  · pintro j b hj
    pconstructor
    · pexact forward(j, b)[hj]
    · pintro hb
      pcases and_right[kgraph](j)[hj] with ⟨v, hv, _⟩
      phave same : b = v :=
          valueAt_unique(h, d, j, b, v)[graph, subset(j)[hj], hb, forward(j, v)[hj, hv]]
      psubst same
      pexact hv

fol_theorem recursive_history_graphRestriction (S : formula of 3) : ZF ⊢
    ∀ d h i k, ordinal i → functionOn h d →
      (∀ j, j ∈ i → j ∈ d) →
      (∀ j b, j ∈ d → (recursiveValue S)(j, b) → valueAt h j b) →
      (recursiveHistory S)(i, k) → graphRestriction(h, i, k) := by
  pintro d h i k hi graph subset values history
  papply graphRestriction_of_values(h, d, i, k)[graph, and_left[history], subset]
  pintro j b hj hb
  papply values(j, b)[subset(j)[hj]]
  pexact (recursive_value_of_history S)(i, k, j, b)[hi, history, hj, hb]

fol_theorem recursive_history_collect (S : formula of 3) : ZF ⊢
    ∀ d, ordinal d →
      (∀ i, i ∈ d → ∃ a, (recursiveValue S)(i, a) ∧
        ∀ b, (recursiveValue S)(i, b) → b = a) →
      ∃ h, (recursiveHistory S)(d, h) ∧ ∀ k, (recursiveHistory S)(d, k) → k = h := by
  pintro d hd total
  phave collected : ∃ h, functionOn h d ∧
      ∀ i a, valueAt h i a ↔ (recursiveValue S)(i, a) ∧ i ∈ d :=
    (functionGraph_exists (fun i a => (recursiveValue S)(i, a)))(d)[total]
  pcases collected with ⟨h, graph, values⟩
  phave stage : ∀ i a, i ∈ d → valueAt h i a →
      ∃ k, graphRestriction(h, i, k) ∧ S(i, k, a)
  · pintro i a hi ha
    pcases and_left[values(i, a), ha] with ⟨⟨k, hk, step⟩, _⟩
    phave ord : ordinal i := ordinal_of_mem(d, i)[hd, hi]
    pexists k
    pconstructor
    · papply (recursive_history_graphRestriction S)(d, h, i, k)[ord, graph]
      · pintro j hj
        pexact mem_of_mem_of_ordinal(d, i, j)[hd, hi, hj]
      · pintro j b hj hb
        pexact and_right[values(j, b), ⟨hb, hj⟩]
      · pexact hk
    · pexact step
  pexists h
  pconstructor
  · pexact ⟨graph, stage⟩
  · pintro k hk
    phave restriction : graphRestriction(h, d, k)
    · papply (recursive_history_graphRestriction S)(d, h, d, k)[hd, graph]
      · pintro i hi
        pexact hi
      · pintro j b hj hb
        pexact and_right[values(j, b), ⟨hb, hj⟩]
      · pexact hk
    pcases restriction with ⟨kgraph, agrees⟩
    pexact graph_eq_of_agree(k, h, d)[kgraph, graph, agrees]

/-- A step formula with a unique result on every earlier history determines a unique history
on each ordinal. -/
fol_theorem recursive_history_exists_unique (S : formula of 3) : ZF ⊢
    (∀ i k, ordinal i → (recursiveHistory S)(i, k) →
      ∃ a, S(i, k, a) ∧ ∀ b, S(i, k, b) → b = a) →
    ∀ d, ordinal d →
      ∃ h, (recursiveHistory S)(d, h) ∧ ∀ k, (recursiveHistory S)(d, k) → k = h := by
  pintro step d hd
  pcases successor_exists(d) with ⟨e, he⟩
  phave induction : ∀ t, t ∈ e →
      ∃ h, (recursiveHistory S)(t, h) ∧ ∀ k, (recursiveHistory S)(t, k) → k = h
  · pintro t ht
    pinduction t using ordinal_induction(e)
    · pexact ordinal_successor(d, e)[hd, he]
    · pintro t ht previous
      phave htord : ordinal t := ordinal_of_mem(e, t)[ordinal_successor(d, e)[hd, he], ht]
      papply (recursive_history_collect S)(t)[htord]
      pintro i hi
      phave hiord : ordinal i := ordinal_of_mem(t, i)[htord, hi]
      pcases previous(i)[hi] with ⟨k, hk, uniqueHistory⟩
      pcases step(i, k)[hiord, hk] with ⟨a, ha, uniqueValue⟩
      pexists a
      pconstructor
      · pexact ⟨k, hk, ha⟩
      · pintro b ⟨l, hl, hb⟩
        prw [uniqueHistory(l)[hl]] at hb
        pexact uniqueValue(b)[hb]
    · pexact ht
  pexact induction(d)[successor_mem_self(d, e)[he]]

end ZF

end FOL

/-! ## Countable iteration and closure on ω -/

namespace FOL.ZF

open SetTheory

/-- A history ending at `n` is a graph on its successor, starting at the empty index `e`. -/
fol_def finiteIteration over SetTheory (P : formula of 2) : formula of 4 :=
  fun e a n v => finiteOrdinal n ∧ ∃ d h, successor n d ∧ functionOn h d ∧
    e ∈ d ∧ valueAt h e a ∧ valueAt h n v ∧
      ∀ i j u w, j ∈ d → successor i j → valueAt h i u → valueAt h j w → P(u, w)

fol_theorem finiteIteration_zero (P : formula of 2) : ZF ⊢ ∀ e a, empty e →
    (finiteIteration (fun u v => P(u, v)))(e, a, e, a) := by
  pintro e a empty
  pcases successor_exists(e) with ⟨d, hd⟩
  pcases functionOn_successor_empty(e, d, a)[empty, hd] with ⟨h, graph, base⟩
  phave steps : ∀ i j u v, j ∈ d → successor i j → valueAt h i u → valueAt h j v → P(u, v)
  · pintro i j u v hj succ hu hv
    phave eq : j = e := and_left[empty_successor_mem(e, d, j)[empty, hd], hj]
    prw [eq] at succ
    pexact false_elim[empty_not_successor(e, i)[empty, succ]]
  pexact ⟨finiteOrdinal_empty(e)[empty], d, h, hd, graph, successor_mem_self(e, d)[hd], base,
      base, steps⟩

fol_theorem finiteIteration_unique (P : formula of 2) : ZF ⊢ ∀ e a n y z,
    (∀ j, empty j → j = e) →
    (∀ u v w, P(u, v) → P(u, w) → v = w) →
    (finiteIteration (fun u v => P(u, v)))(e, a, n, y) →
    (finiteIteration (fun u v => P(u, v)))(e, a, n, z) → y = z := by
  pintro e a n y z sameEmpty deterministic leftHistory rightHistory
  pcases leftHistory with ⟨finite, d, h, nextD, leftGraph, _, leftBase, leftLast, leftStep⟩
  pcases rightHistory with ⟨_, c, g, nextC, rightGraph, eMem, rightBase, rightLast, rightStep⟩
  phave domains : c = d := successor_unique(n, c, d)[nextC, nextD]
  pcases ordinal_successor(n, d)[and_left[finite], nextD] with ⟨trans, _⟩
  phave agreement : ∀ j, finiteOrdinal j →
      ∀ u v, j ∈ d → valueAt h j u → valueAt g j v → u = v
  · pintro j fj
    pinduction j using finiteOrdinal_induction
    · pintro j empty u v hj leftVal rightVal
      phave je : j = e := sameEmpty(j)[empty]
      prw [← je] at eMem
      prw [← je] at leftBase
      prw [← je] at rightBase
      phave ub : u = a := valueAt_unique(h, d, j, u, a)[leftGraph, hj, leftVal, leftBase]
      phave vb : v = a := valueAt_unique(g, c, j, v, a)[rightGraph, eMem, rightVal, rightBase]
      prw [ub, vb]
    · pintro i j finiteI next agree u v hj leftVal rightVal
      phave hi : i ∈ d := trans(j, i)[hj, successor_mem_self(i, j)[next]]
      phave jc : j ∈ c
      · psubst domains
        pexact hj
      phave ic : i ∈ c
      · psubst domains
        pexact hi
      pcases and_right[leftGraph](i)[hi] with ⟨x, hx, _⟩
      pcases and_right[rightGraph](i)[ic] with ⟨w, hw, _⟩
      phave same : x = w := agree(x, w)[hi, hx, hw]
      prw [← same] at hw
      pexact deterministic(x, u, v)[leftStep(i, j, x, u)[hj, next, hx, leftVal],
          rightStep(i, j, x, v)[jc, next, hw, rightVal]]
    · pexact fj
  pexact agreement(n)[finite](y, z)[successor_mem_self(n, d)[nextD], leftLast, rightLast]

fol_theorem finiteIteration_successor (P : formula of 2) : ZF ⊢ ∀ z a n d u v,
    finiteOrdinal n → successor n d →
    (finiteIteration (fun x y => P(x, y)))(z, a, n, u) → P(u, v) →
    (finiteIteration (fun x y => P(x, y)))(z, a, d, v) := by
  pintro z a n d u v hn hd history next
  pcases history with ⟨_, s, h, hs, hh, zd, initial, last, steps⟩
  phave eq : s = d := successor_unique(n, s, d)[hs, hd]
  prw [eq] at hh
  prw [eq] at zd
  prw [eq] at steps
  pcases successor_exists(d) with ⟨f, hf⟩
  pcases functionOn_append(h, d, f, v)[hh, not_mem_self(d), hf] with ⟨k, hk, same, final⟩
  phave nd : n ∈ d := successor_mem_self(n, d)[hd]
  phave df : d ∈ f := successor_mem_self(d, f)[hf]
  phave od : ordinal d := ordinal_successor(n, d)[and_left[hn], hd]
  phave zf : z ∈ f := and_right[hf(z), or_left[zd]]
  phave extendedSteps : ∀ i j a b', j ∈ f → successor i j → valueAt k i a →
      valueAt k j b' → P(a, b')
  · pintro i j a b' hj hs ha hb'
    pcases and_left[hf(j), hj] with old | new
    · phave hi : i ∈ d := mem_of_mem_of_ordinal(d, j, i)[od, old, successor_mem_self(i, j)[hs]]
      pexact steps(i, j, a, b')[old, hs, and_left[same(i, a)[hi], ha], and_left[same(j, b')[old],
          hb']]
    · prw [new] at hs
      prw [new] at hb'
      phave eq : i = n := successor_inj(i, n, d)[hs, hd]
      prw [eq] at ha
      phave useOld : a = u := valueAt_unique(h, d, n, a, u)[hh, nd, and_left[same(n, a)[nd], ha],
          last]
      phave useNew : b' = v := valueAt_unique(k, f, d, b', v)[hk, df, hb', final]
      prw [useOld, useNew]
      pexact next
  pexact ⟨finiteOrdinal_successor(n, d)[hn, hd], f, k, hf, hk, zf, and_right[same(z, a)[zd],
      initial],
      final, extendedSteps⟩

/-- A total, single-valued relation determines a set-valued iteration on the finite ordinals. -/
fol_theorem exists_omega_iteration (P : formula of 2) : ZF ⊢
    (∀ u, ∃ v, P(u, v) ∧ ∀ w, P(u, w) → w = v) →
    ∀ a naturals, (∀ n, n ∈ naturals ↔ finiteOrdinal n) →
    ∃ h, functionOn h naturals ∧ (∀ e, empty e → valueAt h e a) ∧
      ∀ n m u v, n ∈ naturals → successor n m →
        valueAt h n u → valueAt h m v → P(u, v) := by
  pintro total a naturals members
  pcases exists_unique_empty with ⟨e, empty, sameEmpty⟩
  phave deterministic : ∀ u v w, P(u, v) → P(u, w) → v = w
  · pintro u v w hv hw
    pcases total(u) with ⟨x, _, unique⟩
    prw [unique(v)[hv], unique(w)[hw]]
  phave histories : ∀ n, finiteOrdinal n →
      ∃ v, (finiteIteration (fun u w => P(u, w)))(e, a, n, v)
  · pintro n fn
    pinduction n using finiteOrdinal_induction
    · pintro z hz
      psubst sameEmpty(z)[hz]
      pexact ⟨a, (finiteIteration_zero (fun u w => P(u, w)))(e, a)[empty]⟩
    · pintro n m hn next ⟨u, history⟩
      pcases total(u) with ⟨v, step, _⟩
      pexists v
      pexact (finiteIteration_successor (fun x y => P(x, y)))(..)[hn, next, history, step]
    · pexact fn
  phave collected : ∃ h, functionOn h naturals ∧ ∀ n v, valueAt h n v ↔
      (finiteIteration (fun u w => P(u, w)))(e, a, n, v) ∧ n ∈ naturals
  · papply (functionGraph_exists
      (fun n v => (finiteIteration (fun u w => P(u, w)))(e, a, n, v)))(naturals)
    pintro n hn
    pcases histories(n)[and_left[members(n), hn]] with ⟨v, history⟩
    pexists v
    pconstructor
    · pexact history
    · pintro w other
      pexact (finiteIteration_unique (fun u x => P(u, x)))(e, a, n, w, v)[sameEmpty,
          deterministic, other, history]
  pcases collected with ⟨h, graph, values⟩
  pexists h
  pconstructor
  · pexact graph
  pconstructor
  · pintro z hz
    psubst sameEmpty(z)[hz]
    pexact and_right[values(e, a), ⟨(finiteIteration_zero (fun u w => P(u, w)))(e, a)[empty],
        and_right[members(e), finiteOrdinal_empty(e)[empty]]⟩]
  · pintro n m u v hn next hu hv
    phave finite : finiteOrdinal n := and_left[members(n), hn]
    pcases and_left[values(n, u), hu] with ⟨history, _⟩
    pcases total(u) with ⟨w, step, _⟩
    phave extended : (finiteIteration (fun x y => P(x, y)))(e, a, m, w) :=
        (finiteIteration_successor (fun x y => P(x, y)))(..)[finite, next, history, step]
    pcases and_left[values(m, v), hv] with ⟨other, _⟩
    phave eq : v = w := (finiteIteration_unique (fun x y => P(x, y)))(e, a, m, v, w)[sameEmpty,
        deterministic, other, extended]
    psubst eq
    pexact step

/-- Every ordinal belongs to a set of ordinals closed under a total, single-valued step
that maps ordinals to ordinals. -/
fol_theorem exists_set_closed_under_iteration (R : formula of 2) : ZF ⊢
    (∀ u, ∃ v, R(u, v) ∧ ∀ w, R(u, w) → w = v) →
    (∀ u v, ordinal u → R(u, v) → ordinal v) →
    ∀ i, ordinal i →
      ∃ r, i ∈ r ∧ (∀ j, j ∈ r → ordinal j) ∧
        ∀ j, j ∈ r → ∃ k, k ∈ r ∧ R(j, k) := by
  pintro total ordinalStep i hi
  pcases exists_omega_limit with ⟨naturals, _, finite⟩
  pcases (exists_omega_iteration (fun u v => R(u, v)))[total](i, naturals)[finite]
    with ⟨h, ⟨_, values⟩, start, next⟩
  phave image : ∃ s, ∀ j, j ∈ s ↔ ∃ n, n ∈ naturals ∧ valueAt h n j :=
    (ZF.replacement (fun d n j => (valueAt h n j)))(naturals)[values]
  pcases image with ⟨s, hs⟩
  pcases (ZF.separate (fun d j => (ordinal j)))(s) with ⟨r, hr⟩
  phave fromIndex : ∀ n j, n ∈ naturals → valueAt h n j → ordinal j → j ∈ r
  · pintro n j hn v hj
    pexact and_right[hr(j), ⟨and_right[hs(j), ⟨n, hn, v⟩], hj⟩]
  pexists r
  pconstructor
  · pcases ZF.emptySet with ⟨e, empty⟩
    pexact fromIndex(e, i)[and_right[finite(e), finiteOrdinal_empty(e)[empty]], start(e)[empty], hi]
  · pconstructor
    · pintro j hj
      pexact and_right[and_left[hr(j), hj]]
    · pintro j hj
      pcases and_left[hr(j), hj] with ⟨js, oj⟩
      pcases and_left[hs(j), js] with ⟨n, hn, value⟩
      pcases successor_exists(n) with ⟨m, succ⟩
      phave hm : m ∈ naturals :=
          and_right[finite(m), finiteOrdinal_successor(n, m)[and_left[finite(n), hn], succ]]
      pcases values(m)[hm] with ⟨k, valueNext, _⟩
      phave step : R(j, k) := next(n, m, j, k)[hn, succ, value, valueNext]
      pexact ⟨k, fromIndex(m, k)[hm, valueNext, ordinalStep(j, k)[oj, step]], step⟩

end FOL.ZF

end
