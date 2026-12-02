module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.SkolemHull.Elementarity
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Cardinal

/-!
# Countable Skolem iteration and cardinal bounds for hulls

This module constructs sets closed under witness queries on finite parameter tuples by iterating
one-step witness adjoinment along `ω`, specializes the closure to coded first-order
counterexamples, and proves in ZFC that closing a seed of size at most `k` under a single-valued
query relation preserves the infinite cardinal bound `k`.
-/

pra

namespace FOL

/-!
## Countable iteration of tuple witness steps
- `ZF.assignment_captured_by_stage` places any finite assignment from an increasing `ω`-union
  inside a single finite stage.
- `ZF.exists_skolem_history` and `ZF.exists_skolem_closed` iterate one-step witness adjoinment
  along `ω` and take the union of the stages to obtain a witness-closed subset.
- `ZF.counterexampleClosedSubset_of_skolem` derives Tarski–Vaught counterexample closure when a
  subset selector chooses counterexamples in an ambient domain.
- `ZFC.exists_small_skolem_closed_of_stage_bound` bounds the `ω`-union by `k` from a stage bound.
-/

namespace ZF

open SetTheory

/-- A finite family of upward-closed conditions, each attained below an inhabited ordinal,
is attained at a common index below that ordinal. -/
fol_theorem exists_finite_upper_bound (P : formula of 2) : ZF ⊢ ∀ w,
    ordinal(w) → (∃ j, j ∈ w) →
    (∀ i j k, j ∈ w → k ∈ w → j ∈ k → P(i, j) → P(i, k)) →
    ∀ n, finiteOrdinal(n) →
      (∀ i, i ∈ n → ∃ j, j ∈ w ∧ P(i, j)) →
      ∃ j, j ∈ w ∧ ∀ i, i ∈ n → P(i, j) := by
  pintro w ow inhabited monotone
  papply (finiteOrdinal_induction (fun n =>
    (∀ i, i ∈ n → ∃ j, j ∈ w ∧ P(i, j)) →
      ∃ j, j ∈ w ∧ ∀ i, i ∈ n → P(i, j)))
  · pintro e empty bounds
    pcases inhabited with ⟨j, hj⟩
    pexists j
    pconstructor
    · pexact hj
    · pintro i hi
      pexfalso
      papply empty[i]
      pexact hi
  · pintro n m finite succ before bounds
    phave old : ∃ j, j ∈ w ∧ ∀ i, i ∈ n → P(i, j)
    · papply before
      pintro i hi
      papply bounds[i]
      papply succ[i]
      pleft
      pexact hi
    phave new : ∃ j, j ∈ w ∧ P(n, j)
    · papply bounds[n]
      papply successor_mem_self[n, m]
      pexact succ
    pcases old with ⟨j, hj, earlier⟩
    pcases new with ⟨k, hk, last⟩
    phave both : ∃ l, l ∈ w ∧ subset(j, l) ∧ subset(k, l)
    · papply exists_mem_subset_subset[w, j, k]
      · pexact ow
      · pexact hj
      · pexact hk
    pcases both with ⟨l, hl, jl, kl⟩
    phave ol : ordinal(l)
    · papply ordinal_of_mem[w, l]
      · pexact ow
      · pexact hl
    phave comparison : ∀ u i, u ∈ w → subset(u, l) → P(i, u) → P(i, l)
    · pintro u i hu incl start
      phave ou : ordinal(u)
      · papply ordinal_of_mem[w, u]
        · pexact ow
        · pexact hu
      phave cases : u = l ∨ u ∈ l
      · papply ordinal_eq_or_mem_of_subset[u, l]
        · pexact ou
        · pexact ol
        · pexact incl
      pcases cases with eq | lt
      · prw [← eq]
        pexact start
      · papply monotone[i, u, l]
        · pexact hu
        · pexact hl
        · pexact lt
        · pexact start
    pexists l
    pconstructor
    · pexact hl
    · pintro i hi
      phave member : i ∈ n ∨ i = n
      · papply succ[i]
        pexact hi
      pcases member with previous | lastIndex
      · papply comparison[j, i]
        · pexact hj
        · pexact jl
        · papply earlier[i]
          pexact previous
      · psubst lastIndex
        papply comparison[k, n]
        · pexact hk
        · pexact kl
        · pexact last

/-- A finite assignment whose values lie in an increasing union already has all its values
in one stage. -/
fol_theorem assignment_captured_by_stage : ZF ⊢ ∀ w h a n s,
    ordinal(w) → (∃ i, i ∈ w) → functionOn(h, w) →
    (∀ i j u v, i ∈ w → j ∈ w → i ∈ j → valueAt(h, i, u) → valueAt(h, j, v) → subset(u, v)) →
    (∀ x, x ∈ a → ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ x ∈ u) →
    finiteOrdinal(n) → assignment(a, n, s) →
    ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ assignment(u, n, s) := by
  pintro w h a n s ow inhabited history monotone union finite row
  pcases row with ⟨graph, into⟩
  phave boundIndices : ∀ m, finiteOrdinal(m) →
      (∀ i, i ∈ m → ∃ j, j ∈ w ∧ ∀ x u, valueAt(s, i, x) → valueAt(h, j, u) → x ∈ u) →
      ∃ j, j ∈ w ∧ ∀ i, i ∈ m → ∀ x u, valueAt(s, i, x) → valueAt(h, j, u) → x ∈ u
  · papply (exists_finite_upper_bound
      (fun i j => ∀ x u, valueAt(s, i, x) → valueAt(h, j, u) → x ∈ u))[w]
    · pexact ow
    · pexact inhabited
    · pintro i j k hj hk jk earlier x u six hku
      phave atJ : ∃ v, valueAt(h, j, v) ∧ ∀ z, valueAt(h, j, z) → z = v
      · phave total : ∀ t, t ∈ w → ∃ v, valueAt(h, t, v) ∧ ∀ z, valueAt(h, t, z) → z = v
        · pcases history with ⟨_, total⟩
          pexact total
        · papply total[j]
          pexact hj
      pcases atJ with ⟨v, hjv, _⟩
      phave inclusion : subset(v, u)
      · papply monotone[j, k, v, u]
        · pexact hj
        · pexact hk
        · pexact jk
        · pexact hjv
        · pexact hku
      papply inclusion[x]
      papply earlier[x, v]
      · pexact six
      · pexact hjv
  phave bound : ∃ i, i ∈ w ∧ ∀ j, j ∈ n →
      ∀ x u, valueAt(s, j, x) → valueAt(h, i, u) → x ∈ u
  · papply boundIndices[n]
    · pexact finite
    · pintro j hj
      phave coordinate : ∃ x, valueAt(s, j, x) ∧ ∀ y, valueAt(s, j, y) → y = x
      · pcases graph with ⟨_, total⟩
        papply total[j]
        pexact hj
      pcases coordinate with ⟨x, sx, unique⟩
      phave occurs : ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ x ∈ u
      · papply union[x]
        papply into[j, x]
        pexact sx
      pcases occurs with ⟨i, u, hi, hiu, hxu⟩
      pexists i
      pconstructor
      · pexact hi
      · pintro y v sy hiv
        phave sameCoordinate : y = x
        · papply unique[y]
          pexact sy
        phave sameStage : v = u
        · papply valueAt_unique[h, w, i, v, u]
          · pexact history
          · pexact hi
          · pexact hiv
          · pexact hiu
        psubst sameCoordinate
        psubst sameStage
        pexact hxu
  pcases bound with ⟨i, hi, covers⟩
  pcases history with ⟨_, total⟩
  phave stage : ∃ u, valueAt(h, i, u) ∧ ∀ v, valueAt(h, i, v) → v = u
  · papply total[i]
    pexact hi
  pcases stage with ⟨u, hiu, _⟩
  pexists i
  pexists u
  pconstructor
  · pexact hi
  · pconstructor
    · pexact hiu
    · pconstructor
      · pexact graph
      · pintro j x sjx
        papply covers[j, x, u]
        · papply mem_of_valueAt[s, n, j, x]
          · pexact graph
          · pexact sjx
        · pexact sjx
        · pexact hiu

/-- If each consecutive pair of values in a sequence on ω is increasing by inclusion,
then every earlier value is included in every later one. -/
fol_theorem omega_iteration_monotone : ZF ⊢ ∀ w h, omega(w) → functionOn(h, w) →
    (∀ i j u v, i ∈ w → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, v) → subset(u, v)) →
    ∀ j, j ∈ w → ∀ i u v, i ∈ j → valueAt(h, i, u) → valueAt(h, j, v) → subset(u, v) := by
  pintro w h members graph next j hj
  phave induction : ∀ k, finiteOrdinal(k) →
      ∀ i u v, i ∈ k → valueAt(h, i, u) → valueAt(h, k, v) → subset(u, v)
  · papply (finiteOrdinal_induction (fun k =>
      ∀ i u v, i ∈ k → valueAt(h, i, u) → valueAt(h, k, v) → subset(u, v)))
    · pintro e empty i u v hi hiu hev x hx
      pexfalso
      papply empty[i]
      pexact hi
    · pintro n k fn succ prior i u v hi hiu hkv
      phave hn : n ∈ w
      · papply members[n]
        pexact fn
      phave cases : i ∈ n ∨ i = n
      · papply succ[i]
        pexact hi
      pcases cases with earlier | last
      · phave nStage : ∃ z, valueAt(h, n, z) ∧ ∀ y, valueAt(h, n, y) → y = z
        · pcases graph with ⟨_, total⟩
          papply total[n]
          pexact hn
        pcases nStage with ⟨z, hnz, _⟩
        phave nz : subset(u, z)
        · papply prior[i, u, z]
          · pexact earlier
          · pexact hiu
          · pexact hnz
        phave zv : subset(z, v)
        · papply next[n, k, z, v]
          · pexact hn
          · pexact succ
          · pexact hnz
          · pexact hkv
        pintro x hx
        papply zv[x]
        papply nz[x]
        pexact hx
      · papply next[n, k, u, v]
        · pexact hn
        · pexact succ
        · prw [← last]
          pexact hiu
        · pexact hkv
  papply induction[j]
  papply members[j]
  pexact hj

end ZF

namespace SetTheory

/-- A hull step adds the chosen witnesses for each coded query with a finite row in u. -/
fol_def skolemStep over SetTheory (W : formula of 2) : formula of 3 := fun a u v =>
  ∀ x, x ∈ v ↔ (x ∈ u ∨ (x ∈ a ∧ ∃ n e p q,
    finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, p) ∧ orderedPair(e, p, q) ∧ W(q, x)))

end SetTheory

namespace ZF

open SetTheory

/-- Pairing, union, and Separation form the next hull stage as a unique set. -/
fol_theorem exists_skolemStep (W : formula of 2) : ZF ⊢ ∀ a u,
    ∃ v, (skolemStep W)(a, u, v) ∧ ∀ z, (skolemStep W)(a, u, z) → z = v := by
  pintro a u
  pcases unorderedPair_exists[u, a] with ⟨p, pair⟩
  pcases ZF.unionSet[p] with ⟨d, union⟩
  phave stage : ∃ v, ∀ x, x ∈ v ↔ (x ∈ u ∨ (x ∈ a ∧ ∃ n e r q,
      finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, r) ∧ orderedPair(e, r, q) ∧
        W(q, x)))
  · papply (separate_bounded_predicate (fun x => x ∈ u ∨ (x ∈ a ∧ ∃ n e r q,
        finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, r) ∧ orderedPair(e, r, q) ∧
          W(q, x))))[d]
    pintro x hx
    papply union[x]
    pcases hx with old | added
    · pexists u
      pconstructor
      · papply unorderedPair_mem_left[u, a, p]
        pexact pair
      · pexact old
    · pcases added with ⟨ha, _⟩
      pexists a
      pconstructor
      · papply unorderedPair_mem_right[u, a, p]
        pexact pair
      · pexact ha
  pcases stage with ⟨v, hv⟩
  pexists v
  pconstructor
  · pexact hv
  · pintro z hz
    papply ZF.extensionality[z, v]
    pintro x
    pconstructor
    · pintro hx
      papply hv[x]
      papply hz[x]
      pexact hx
    · pintro hx
      papply hz[x]
      papply hv[x]
      pexact hx

/-- Iterate the hull step over ω and take the union of the resulting stages. -/
fol_theorem exists_skolem_history (W : formula of 2) : ZF ⊢ ∀ w a seed, omega(w) →
    ∃ h b, functionOn(h, w) ∧ (∀ e, empty(e) → valueAt(h, e, seed)) ∧
      (∀ i j u v, i ∈ w → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, v) →
        (skolemStep W)(a, u, v)) ∧
      (∀ x, x ∈ b ↔ ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ x ∈ u) := by
  pintro w a seed hw
  phave history : ∃ h, functionOn(h, w) ∧ (∀ e, empty(e) → valueAt(h, e, seed)) ∧
      ∀ i j u v, i ∈ w → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, v) →
        (skolemStep W)(a, u, v)
  · papply (exists_omega_iteration (fun u v => (skolemStep W)(a, u, v)))[seed, w]
    · pexact (exists_skolemStep W)[a]
    · pexact hw
  pcases history with ⟨h, graph, start, next⟩
  phave range : ∃ d, ∀ u, u ∈ d ↔ (∃ i, i ∈ w ∧ valueAt(h, i, u))
  · papply (ZF.replacement (fun s i u => valueAt(h, i, u)))[w]
    pcases graph with ⟨_, total⟩
    pexact total
  pcases range with ⟨d, hd⟩
  pcases ZF.unionSet[d] with ⟨b, hb⟩
  pexists h
  pexists b
  pconstructor
  · pexact graph
  · pconstructor
    · pexact start
    · pconstructor
      · pexact next
      · pintro x
        pconstructor
        · pintro hx
          phave stage : ∃ u, u ∈ d ∧ x ∈ u
          · papply hb[x]
            pexact hx
          pcases stage with ⟨u, hu, hxu⟩
          phave entry : ∃ i, i ∈ w ∧ valueAt(h, i, u)
          · papply hd[u]
            pexact hu
          pcases entry with ⟨i, hi, hiu⟩
          pexists i
          pexists u
          pconstructor
          · pexact hi
          · pconstructor
            · pexact hiu
            · pexact hxu
        · pintro entry
          pcases entry with ⟨i, u, hi, hiu, hxu⟩
          papply hb[x]
          pexists u
          pconstructor
          · papply hd[u]
            pexists i
            pconstructor
            · pexact hi
            · pexact hiu
          · pexact hxu

/-- The union of a hull history contains the seed, stays within a, and contains each chosen
witness for a finite row in the union. -/
fol_theorem skolem_history_closed (W : formula of 2) : ZF ⊢ ∀ w a seed h b, omega(w) →
    subset(seed, a) → functionOn(h, w) → (∀ e, empty(e) → valueAt(h, e, seed)) →
    (∀ i j u v, i ∈ w → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, v) →
      (skolemStep W)(a, u, v)) →
    (∀ x, x ∈ b ↔ ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ x ∈ u) →
    subset(seed, b) ∧ subset(b, a) ∧
      ∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(b, n, p) →
        orderedPair(e, p, q) → W(q, x) → x ∈ a → x ∈ b := by
  pintro w a seed h b hw seedSub graph start next union
  phave total : ∀ i, i ∈ w → ∃ u, valueAt(h, i, u) ∧ ∀ v, valueAt(h, i, v) → v = u
  · pcases graph with ⟨_, unique⟩
    pexact unique
  phave included : ∀ i, finiteOrdinal(i) → ∀ u, valueAt(h, i, u) → subset(u, a)
  · papply (finiteOrdinal_induction (fun i => ∀ u, valueAt(h, i, u) → subset(u, a)))
    · pintro e empty u value
      phave eq : u = seed
      · papply valueAt_unique[h, w, e, u, seed]
        · pexact graph
        · papply hw[e]
          papply finiteOrdinal_empty[e]
          pexact empty
        · pexact value
        · papply start[e]
          pexact empty
      psubst eq
      pexact seedSub
    · pintro i j fi succ prior v hjv x hx
      phave hi : i ∈ w
      · papply hw[i]
        pexact fi
      phave atI : ∃ u, valueAt(h, i, u) ∧ ∀ z, valueAt(h, i, z) → z = u
      · papply total[i]
        pexact hi
      pcases atI with ⟨u, hiu, _⟩
      phave step : (skolemStep W)(a, u, v)
      · papply next[i, j, u, v]
        · pexact hi
        · pexact succ
        · pexact hiu
        · pexact hjv
      phave member : x ∈ u ∨ (x ∈ a ∧ ∃ n e p q,
          finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, p) ∧
            orderedPair(e, p, q) ∧ W(q, x))
      · papply step[x]
        pexact hx
      pcases member with old | added
      · phave earlierStage : subset(u, a)
        · papply prior[u]
          pexact hiu
        · papply earlierStage[x]
          pexact old
      · pcases added with ⟨ha, _⟩
        pexact ha
  pconstructor
  · pintro x hx
    pcases ZF.emptySet with ⟨e, empty⟩
    papply union[x]
    pexists e
    pexists seed
    pconstructor
    · papply hw[e]
      papply finiteOrdinal_empty[e]
      pexact empty
    · pconstructor
      · papply start[e]
        pexact empty
      · pexact hx
  · pconstructor
    · pintro x hx
      phave entry : ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ x ∈ u
      · papply union[x]
        pexact hx
      pcases entry with ⟨i, u, hi, hiu, hxu⟩
      phave atI : ∀ v, valueAt(h, i, v) → subset(v, a)
      · papply included[i]
        papply hw[i]
        pexact hi
      phave stageSub : subset(u, a)
      · papply atI[u]
        pexact hiu
      · papply stageSub[x]
        pexact hxu
    · pintro n e p q x fn fe row pair witness ha
      phave limit : limitOrdinal(w)
      · papply limitOrdinal_omega[w]
        pexact hw
      pcases limit with ⟨ow, inhabited, _⟩
      phave singleStage : ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ assignment(u, n, p)
      · papply assignment_captured_by_stage[w, h, b, n, p]
        · pexact ow
        · pexact inhabited
        · pexact graph
        · pintro i j u v hi hj ij hiu hjv
          phave monotone : ∀ k, k ∈ w → ∀ t y z, t ∈ k → valueAt(h, t, y) →
              valueAt(h, k, z) → subset(y, z)
          · papply omega_iteration_monotone[w, h]
            · pexact hw
            · pexact graph
            · pintro k l y z hk kl hky hlz r hr
              phave step : (skolemStep W)(a, y, z)
              · papply next[k, l, y, z]
                · pexact hk
                · pexact kl
                · pexact hky
                · pexact hlz
              papply step[r]
              pleft
              pexact hr
          phave atJ : ∀ t y z, t ∈ j → valueAt(h, t, y) →
              valueAt(h, j, z) → subset(y, z)
          · papply monotone[j]
            pexact hj
          papply atJ[i, u, v]
          · pexact ij
          · pexact hiu
          · pexact hjv
        · pintro y hy
          papply union[y]
          pexact hy
        · pexact fn
        · pexact row
      pcases singleStage with ⟨i, u, hi, hiu, inU⟩
      pcases successor_exists[i] with ⟨j, ij⟩
      phave hj : j ∈ w
      · papply hw[j]
        papply finiteOrdinal_successor[i, j]
        · papply hw[i]
          pexact hi
        · pexact ij
      phave atJ : ∃ v, valueAt(h, j, v) ∧ ∀ z, valueAt(h, j, z) → z = v
      · papply total[j]
        pexact hj
      pcases atJ with ⟨v, hjv, _⟩
      phave step : (skolemStep W)(a, u, v)
      · papply next[i, j, u, v]
        · pexact hi
        · pexact ij
        · pexact hiu
        · pexact hjv
      papply union[x]
      pexists j
      pexists v
      pconstructor
      · pexact hj
      · pconstructor
        · pexact hjv
        · papply step[x]
          pright
          pconstructor
          · pexact ha
          · pexists n
            pexists e
            pexists p
            pexists q
            pconstructor
            · pexact fn
            · pconstructor
              · pexact fe
              · pconstructor
                · pexact inU
                · pconstructor
                  · pexact pair
                  · pexact witness

/-- Every subset of a sits inside a subset of a closed under the designated finite-row
witnesses from a. -/
fol_theorem exists_skolem_closed (W : formula of 2) : ZF ⊢ ∀ w a seed,
    omega(w) → subset(seed, a) →
    ∃ b, subset(seed, b) ∧ subset(b, a) ∧
      ∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(b, n, p) →
        orderedPair(e, p, q) → W(q, x) → x ∈ a → x ∈ b := by
  pintro w a seed hw seedSub
  phave history : ∃ h b, functionOn(h, w) ∧ (∀ e, empty(e) → valueAt(h, e, seed)) ∧
      (∀ i j u v, i ∈ w → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, v) →
        (skolemStep W)(a, u, v)) ∧
      (∀ x, x ∈ b ↔ ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ x ∈ u)
  · papply (exists_skolem_history W)[w, a, seed]
    pexact hw
  pcases history with ⟨h, b, graph, start, next, union⟩
  pexists b
  papply (skolem_history_closed W)[w, a, seed, h, b]
  · pexact hw
  · pexact seedSub
  · pexact graph
  · pexact start
  · pexact next
  · pexact union

end ZF

namespace SetTheory

/-- For the formula code e and row p, x supplies a counterexample in the ambient domain a. -/
fol_def skolemCounterexample over SetTheory : formula of 4 := fun a e p x =>
  x ∈ a ∧ ∃ n m r t, assignment(a, n, p) ∧ successor(n, m) ∧ formulaExtension(a, m, e, r) ∧
    prependAssignment(p, x, t) ∧ assignment(a, m, t) ∧ t ∉ r

/-- The query q specifies a formula code and a row. The selector f picks x among their
counterexamples in a. -/
fol_def skolemChoice over SetTheory : formula of 4 := fun a f q x =>
  ∃ e p d, orderedPair(e, p, q) ∧
    (∀ y, y ∈ d ↔ skolemCounterexample(a, e, p, y)) ∧ valueAt(f, d, x) ∧ x ∈ d

end SetTheory

namespace ZF

open SetTheory

/-- A selector chooses at most one counterexample for a given formula and row. -/
fol_theorem skolemChoice_unique : ZF ⊢ ∀ a f q x y, subsetChoiceFunction(a, f) →
    skolemChoice(a, f, q, x) → skolemChoice(a, f, q, y) → x = y := by
  pintro a f q x y select hx hy
  pcases hx with ⟨e, p, d, ep, entries, dx, inD⟩
  pcases hy with ⟨k, s, b, ks, otherEntries, pickedY, inB⟩
  phave coordinates : k = e ∧ s = p
  · papply orderedPair_inj[k, s, e, p, q]
    · pexact ks
    · pexact ep
  pcases coordinates with ⟨ke, sp⟩
  phave eq : b = d
  · papply ZF.extensionality[b, d]
    pintro z
    pconstructor
    · pintro hz
      papply entries[z]
      prw [← ke]
      prw [← sp]
      papply otherEntries[z]
      pexact hz
    · pintro hz
      papply otherEntries[z]
      psubst ke
      psubst sp
      papply entries[z]
      pexact hz
  phave chosen : ∃ z, valueAt(f, d, z) ∧ z ∈ d ∧ ∀ u, valueAt(f, d, u) → u = z
  · papply select[d]
    pconstructor
    · pexists x
      pexact inD
    · pintro z hz
      phave counter : skolemCounterexample(a, e, p, z)
      · papply entries[z]
        pexact hz
      pcases counter with ⟨ha, _⟩
      pexact ha
  pcases chosen with ⟨z, _, _, unique⟩
  phave xz : x = z
  · papply unique[x]
    pexact dx
  phave yz : y = z
  · papply unique[y]
    prw [← eq]
    pexact pickedY
  prw [xz, yz]

/-- Closure under the chosen witnesses gives the counterexample form of the witness criterion. -/
fol_theorem counterexampleClosedSubset_of_skolem : ZF ⊢ ∀ a b f, subset(b, a) →
    subsetChoiceFunction(a, f) →
    (∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(b, n, p) →
      orderedPair(e, p, q) → skolemChoice(a, f, q, x) → x ∈ a → x ∈ b) →
    counterexampleClosedSubset(b, a) := by
  pintro a b f included select closed n m p e r row succ truth counter
  phave ambientRow : assignment(a, n, p)
  · papply assignment_of_subset[b, a, n, p]
    · pexact included
    · pexact row
  phave candidates : ∃ d, ∀ x, x ∈ d ↔ skolemCounterexample(a, e, p, x)
  · papply (separate_bounded_predicate (fun x => skolemCounterexample(a, e, p, x)))[a]
    pintro x hx
    pcases hx with ⟨ha, _⟩
    pexact ha
  pcases candidates with ⟨d, entries⟩
  phave chosen : ∃ x, valueAt(f, d, x) ∧ x ∈ d ∧ ∀ y, valueAt(f, d, y) → y = x
  · papply select[d]
    pconstructor
    · pcases counter with ⟨x, t, hx, prepend, ht, outside⟩
      pexists x
      papply entries[x]
      pconstructor
      · pexact hx
      · pexists n
        pexists m
        pexists r
        pexists t
        pconstructor
        · pexact ambientRow
        · pconstructor
          · pexact succ
          · pconstructor
            · pexact truth
            · pconstructor
              · pexact prepend
              · pconstructor
                · pexact ht
                · pexact outside
    · pintro x hx
      phave details : skolemCounterexample(a, e, p, x)
      · papply entries[x]
        pexact hx
      pcases details with ⟨ha, _⟩
      pexact ha
  pcases chosen with ⟨x, picked, inD, _⟩
  phave details : skolemCounterexample(a, e, p, x)
  · papply entries[x]
    pexact inD
  pcases details with ⟨hx, i, j, u, t, aRow, iSucc, iTruth, prepend, extRow, missing⟩
  phave sameN : i = n
  · papply assignment_length_unique[a, p, i, n]
    · pexact aRow
    · pexact ambientRow
  phave sameM : j = m
  · papply successor_unique[n, j, m]
    · prw [← sameN]
      pexact iSucc
    · pexact succ
  phave sameR : u = r
  · papply formulaExtension_unique[a, m, e, u, r]
    · prw [← sameM]
      pexact iTruth
    · pexact truth
  phave finiteN : finiteOrdinal(n)
  · papply finiteOrdinal_of_mem[m, n]
    · phave info : finiteOrdinal(m) ∧ ∃ g, extensionRule(a, g, m, e, r) ∧
          ∀ l k v, extensionEntry(g, l, k, v) → formulaExtension(a, l, k, v)
      · papply formulaExtension_cases[a, m, e, r]
        pexact truth
      · pcases info with ⟨fm, _⟩
        pexact fm
    · papply successor_mem_self[n, m]
      pexact succ
  pcases orderedPair_exists[e, p] with ⟨q, pair⟩
  phave xb : x ∈ b
  · papply closed[n, e, p, q, x]
    · pexact finiteN
    · papply finiteOrdinal_of_formulaExtension_code[a, m, e, r]
      pexact truth
    · pexact row
    · pexact pair
    · pexists e
      pexists p
      pexists d
      pconstructor
      · pexact pair
      · pconstructor
        · pexact entries
        · pconstructor
          · pexact picked
          · pexact inD
    · pexact hx
  pexists x
  pexists t
  pconstructor
  · pexact xb
  · pconstructor
    · pexact prepend
    · pconstructor
      · prw [← sameM]
        pexact extRow
      · prw [← sameR]
        pexact missing

end ZF

namespace ZFC

open SetTheory

/-- If one Skolem step preserves the cardinal bound k, the union of the ω stages does too,
provided ω × k has size at most k. -/
fol_theorem exists_small_skolem_closed_of_stage_bound (W : formula of 2) : ZFC ⊢ ∀ w a seed k c,
    omega(w) → subset(seed, a) → injectsInto(seed, k) →
    cartesianProduct(w, k, c) → injectsInto(c, k) →
    (∀ u v, injectsInto(u, k) → (skolemStep W)(a, u, v) → injectsInto(v, k)) →
    ∃ b, subset(seed, b) ∧ subset(b, a) ∧ injectsInto(b, k) ∧
      ∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(b, n, p) →
        orderedPair(e, p, q) → W(q, x) → x ∈ a → x ∈ b := by
  pintro w a seed k c hw seedSub seedBound product productBound stageBound
  phave history : ∃ h b, functionOn(h, w) ∧ (∀ e, empty(e) → valueAt(h, e, seed)) ∧
      (∀ i j u v, i ∈ w → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, v) →
        (skolemStep W)(a, u, v)) ∧
      (∀ x, x ∈ b ↔ ∃ i u, i ∈ w ∧ valueAt(h, i, u) ∧ x ∈ u)
  · papply (ZF.exists_skolem_history W)[w, a, seed]
    pexact hw
  pcases history with ⟨h, b, graph, start, next, union⟩
  phave closure : subset(seed, b) ∧ subset(b, a) ∧
      ∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(b, n, p) →
        orderedPair(e, p, q) → W(q, x) → x ∈ a → x ∈ b
  · papply (ZF.skolem_history_closed W)[w, a, seed, h, b]
    · pexact hw
    · pexact seedSub
    · pexact graph
    · pexact start
    · pexact next
    · pexact union
  pcases closure with ⟨seedIn, sub, closed⟩
  phave total : ∀ i, i ∈ w → ∃ u, valueAt(h, i, u) ∧ ∀ v, valueAt(h, i, v) → v = u
  · pcases graph with ⟨_, total⟩
    pexact total
  phave bounds : ∀ i, finiteOrdinal(i) → ∀ u, valueAt(h, i, u) → injectsInto(u, k)
  · papply (ZF.finiteOrdinal_induction (fun i =>
      ∀ u, valueAt(h, i, u) → injectsInto(u, k)))
    · pintro e empty u value
      phave eq : u = seed
      · papply ZF.valueAt_unique[h, w, e, u, seed]
        · pexact graph
        · papply hw[e]
          papply ZF.finiteOrdinal_empty[e]
          pexact empty
        · pexact value
        · papply start[e]
          pexact empty
      psubst eq
      pexact seedBound
    · pintro i j fi succ prior v hjv
      phave hi : i ∈ w
      · papply hw[i]
        pexact fi
      phave atI : ∃ u, valueAt(h, i, u) ∧ ∀ z, valueAt(h, i, z) → z = u
      · papply total[i]
        pexact hi
      pcases atI with ⟨u, hiu, _⟩
      papply stageBound[u, v]
      · papply prior[u]
        pexact hiu
      · papply next[i, j, u, v]
        · pexact hi
        · pexact succ
        · pexact hiu
        · pexact hjv
  pexists b
  pconstructor
  · pexact seedIn
  · pconstructor
    · pexact sub
    · pconstructor
      · papply ZF.injectsInto_trans[b, c, k]
        · papply (indexed_union_injectsInto_product (fun i u => valueAt(h, i, u)))[w, b, k, c]
          · pexact total
          · pexact union
          · pexact product
          · pintro i u hi value
            phave atI : ∀ v, valueAt(h, i, v) → injectsInto(v, k)
            · papply bounds[i]
              papply hw[i]
              pexact hi
            papply atI[u]
            pexact value
        · pexact productBound
      · pexact closed

/-!
## Infinite cardinal bounds for Skolem closure and hull seeds
- `ZFC.skolemStep_injectsInto_of_square` and `ZFC.exists_small_skolem_closed` prove that closing
  a seed of size at most `k` under any single-valued query relation produces a closed set of
  size at most `k`.
- `ZFC.exists_small_counterexampleClosed` constructs a counterexample-closed subset of size at
  most `k` inside any ambient set.
- `ZFC.exists_small_hull_seed` builds the initial seed `k ∪ {k, x}` of size at most `k` inside a
  transitive ambient set containing `k` and `x`.
-/

/-- A hull step for a partial function preserves the bound by an infinite square. -/
fol_theorem skolemStep_injectsInto_of_square (W : formula of 2) : ZFC ⊢ ∀ a u v w k q,
    (∀ c x y, W(c, x) → W(c, y) → x = y) →
    (skolemStep W)(a, u, v) → omega(w) → injectsInto(w, k) → injectsInto(u, k) →
    cartesianProduct(k, k, q) → injectsInto(q, k) → injectsInto(v, k) := by
  pintro a u v w k q unique step numbers wInto uInto square qInto
  pcases ZF.exists_finiteAssignmentSet[u] with ⟨t, assignments⟩
  pcases ZF.exists_cartesianProduct[w, t] with ⟨p, product⟩
  phave image : ∃ d, ∀ x, x ∈ d ↔ (x ∈ v ∧ x ∈ a ∧ ∃ n e s c,
      finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, s) ∧
      orderedPair(e, s, c) ∧ W(c, x))
  · papply (ZF.separate (fun v x => x ∈ a ∧ ∃ n e s c,
      finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, s) ∧
      orderedPair(e, s, c) ∧ W(c, x)))[v]
  pcases image with ⟨d, hd⟩
  phave dInto : injectsInto(d, k)
  · papply ZF.injectsInto_trans[d, p, k]
    · phave graph : ∃ f, functionOn(f, d) ∧
          ∀ x c, x ∈ d → valueAt(f, x, c) → c ∈ p ∧ W(c, x)
      · papply (ZFC.exists_choice_graph (fun x c => W(c, x)))[d, p]
        pintro x hx
        phave source : x ∈ v ∧ x ∈ a ∧ ∃ n e s c,
            finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, s) ∧
            orderedPair(e, s, c) ∧ W(c, x)
        · papply hd[x]
          pexact hx
        pcases source with ⟨_, _, n, e, s, c, hn, he, hs, pair, chosen⟩
        pexists c
        pconstructor
        · papply product[c]
          pexists e
          pexists s
          pconstructor
          · papply numbers[e]
            pexact he
          · pconstructor
            · papply assignments[s]
              pexists n
              pconstructor
              · pexact hn
              · pexact hs
            · pexact pair
        · pexact chosen
      pcases graph with ⟨f, hf, values⟩
      pexists f
      pconstructor
      · pexact hf
      · pconstructor
        · pintro x c hx hxc
          phave read : c ∈ p ∧ W(c, x)
          · papply values[x, c]
            · pexact hx
            · pexact hxc
          pcases read with ⟨hc, _⟩
          pexact hc
        · pintro x y c hx hy hxc hyc
          phave readX : c ∈ p ∧ W(c, x)
          · papply values[x, c]
            · pexact hx
            · pexact hxc
          phave readY : c ∈ p ∧ W(c, y)
          · papply values[y, c]
            · pexact hy
            · pexact hyc
          pcases readX with ⟨_, wx⟩
          pcases readY with ⟨_, wy⟩
          papply unique[c, x, y]
          · pexact wx
          · pexact wy
    · papply ZF.injectsInto_trans[p, q, k]
      · papply cartesianProduct_injectsInto[w, t, k, k, p, q]
        · pexact product
        · pexact square
        · pexact wInto
        · papply finiteAssignmentSet_injectsInto_of_square[u, t, w, k, q]
          · pexact assignments
          · pexact numbers
          · pexact wInto
          · pexact uInto
          · pexact square
          · pexact qInto
      · pexact qInto
  papply union_injectsInto_of_square[u, d, v, w, k, q]
  · pintro x
    pconstructor
    · pintro hx
      phave included : x ∈ u ∨ (x ∈ a ∧ ∃ n e s c,
          finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, s) ∧
          orderedPair(e, s, c) ∧ W(c, x))
      · papply step[x]
        pexact hx
      pcases included with old | added
      · pleft
        pexact old
      · pright
        papply hd[x]
        pconstructor
        · pexact hx
        · pexact added
    · pintro included
      pcases included with old | added
      · papply step[x]
        pleft
        pexact old
      · phave source : x ∈ v ∧ x ∈ a ∧ ∃ n e s c,
          finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(u, n, s) ∧
          orderedPair(e, s, c) ∧ W(c, x)
        · papply hd[x]
          pexact added
        pcases source with ⟨hx, _⟩
        pexact hx
  · pexact numbers
  · pexact wInto
  · pexact uInto
  · pexact dInto
  · pexact square
  · pexact qInto

/-- An infinite cardinal bounds a hull grown by a partial function on coded queries. -/
fol_theorem exists_small_skolem_closed (W : formula of 2) : ZFC ⊢ ∀ a seed k,
    cardinal(k) → infinite(k) → subset(seed, a) → injectsInto(seed, k) →
    (∀ c x y, W(c, x) → W(c, y) → x = y) →
    ∃ b, subset(seed, b) ∧ subset(b, a) ∧ injectsInto(b, k) ∧
      ∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(b, n, p) →
        orderedPair(e, p, q) → W(q, x) → x ∈ a → x ∈ b := by
  pintro a seed k ck inf seedSub seedBound unique
  pcases ZF.exists_omega with ⟨w, numbers⟩
  pcases ZF.exists_cartesianProduct[k, k] with ⟨q, square⟩
  pcases ZF.exists_cartesianProduct[w, k] with ⟨p, product⟩
  phave wInto : injectsInto(w, k)
  · papply ZF.injectsInto_of_subset[w, k]
    papply ZF.omega_subset_of_infinite_ordinal[w, k]
    · pexact numbers
    · pcases ck with ⟨ord, _⟩
      pexact ord
    · pexact inf
  phave qInto : injectsInto(q, k)
  · papply infinite_cardinal_square_injectsInto[k, q]
    · pexact ck
    · pexact inf
    · pexact square
  papply (exists_small_skolem_closed_of_stage_bound W)[w, a, seed, k, p]
  · pexact numbers
  · pexact seedSub
  · pexact seedBound
  · pexact product
  · papply ZF.injectsInto_trans[p, q, k]
    · papply cartesianProduct_injectsInto[w, k, k, k, p, q]
      · pexact product
      · pexact square
      · pexact wInto
      · papply ZF.injectsInto_of_subset[k, k]
        pintro x hx
        pexact hx
    · pexact qInto
  · pintro u v uInto step
    papply (skolemStep_injectsInto_of_square W)[a, u, v, w, k, q]
    · pexact unique
    · pexact step
    · pexact numbers
    · pexact wInto
    · pexact uInto
    · pexact square
    · pexact qInto

/-- An infinite cardinal bounds a hull grown by selecting counterexamples from its ambient set. -/
fol_theorem exists_small_counterexampleClosed : ZFC ⊢ ∀ a seed k,
    cardinal(k) → infinite(k) → subset(seed, a) → injectsInto(seed, k) →
    ∃ b, subset(seed, b) ∧ subset(b, a) ∧ counterexampleClosedSubset(b, a) ∧ injectsInto(b, k) := by
  pintro a seed k ck inf seedSub seedBound
  pcases ZFC.exists_subsetChoiceFunction[a] with ⟨f, select⟩
  phave hull : ∃ b, subset(seed, b) ∧ subset(b, a) ∧ injectsInto(b, k) ∧
      ∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(b, n, p) →
        orderedPair(e, p, q) → skolemChoice(a, f, q, x) → x ∈ a → x ∈ b
  · papply (exists_small_skolem_closed (fun c x => skolemChoice(a, f, c, x)))[a, seed, k]
    · pexact ck
    · pexact inf
    · pexact seedSub
    · pexact seedBound
    · pintro c x y first second
      papply ZF.skolemChoice_unique[a, f, c, x, y]
      · pexact select
      · pexact first
      · pexact second
  pcases hull with ⟨b, seedIn, sub, size, closed⟩
  pexists b
  pconstructor
  · pexact seedIn
  · pconstructor
    · pexact sub
    · pconstructor
      · papply ZF.counterexampleClosedSubset_of_skolem[a, b, f]
        · pexact sub
        · pexact select
        · pexact closed
      · pexact size

/-- The set κ ∪ {κ, x} has size at most κ and lies in the transitive ambient domain. -/
fol_theorem exists_small_hull_seed : ZFC ⊢ ∀ a k x,
    transitive(a) → k ∈ a → x ∈ a → cardinal(k) → infinite(k) →
    ∃ seed, subset(k, seed) ∧ k ∈ seed ∧ x ∈ seed ∧
      subset(seed, a) ∧ injectsInto(seed, k) := by
  pintro a k x trans ka xa ck inf
  pcases ZF.unorderedPair_exists[k, x] with ⟨p, hp⟩
  pcases ZF.unorderedPair_exists[k, p] with ⟨r, hr⟩
  pcases ZF.unionSet[r] with ⟨seed, hs⟩
  phave membership : ∀ y, y ∈ seed ↔ y ∈ k ∨ y ∈ p
  · pintro y
    pconstructor
    · pintro hy
      phave existsSide : ∃ z, z ∈ r ∧ y ∈ z
      · papply hs[y]
        pexact hy
      pcases existsSide with ⟨z, hz, hyz⟩
      phave cases : z = k ∨ z = p
      · papply ZF.unorderedPair_mem_cases[k, p, r, z]
        · pexact hr
        · pexact hz
      pcases cases with eq | eq
      · pleft
        prw [← eq]
        pexact hyz
      · pright
        prw [← eq]
        pexact hyz
    · pintro side
      papply hs[y]
      pcases side with hk | hp'
      · pexists k
        pconstructor
        · papply ZF.unorderedPair_mem_left[k, p, r]
          pexact hr
        · pexact hk
      · pexists p
        pconstructor
        · papply ZF.unorderedPair_mem_right[k, p, r]
          pexact hr
        · pexact hp'
  pexists seed
  pconstructor
  · pintro y hy
    papply membership[y]
    pleft
    pexact hy
  · pconstructor
    · papply membership[k]
      pright
      papply ZF.unorderedPair_mem_left[k, x, p]
      pexact hp
    · pconstructor
      · papply membership[x]
        pright
        papply ZF.unorderedPair_mem_right[k, x, p]
        pexact hp
      · pconstructor
        · pintro y hy
          phave side : y ∈ k ∨ y ∈ p
          · papply membership[y]
            pexact hy
          pcases side with hky | hpy
          · papply trans[k, y]
            · pexact ka
            · pexact hky
          · phave cases : y = k ∨ y = x
            · papply ZF.unorderedPair_mem_cases[k, x, p, y]
              · pexact hp
              · pexact hpy
            pcases cases with eq | eq
            · psubst eq
              pexact ka
            · psubst eq
              pexact xa
        · pcases ZF.exists_omega with ⟨w, numbers⟩
          pcases ZF.exists_cartesianProduct[k, k] with ⟨q, square⟩
          phave wink : injectsInto(w, k)
          · papply ZF.injectsInto_of_subset[w, k]
            papply ZF.omega_subset_of_infinite_ordinal[w, k]
            · pexact numbers
            · pcases ck with ⟨ord, _⟩
              pexact ord
            · pexact inf
          papply union_injectsInto_of_square[k, p, seed, w, k, q]
          · pexact membership
          · pexact numbers
          · pexact wink
          · papply ZF.injectsInto_of_subset[k, k]
            pintro y hy
            pexact hy
          · papply ZF.injectsInto_trans[p, w, k]
            · papply ZF.unorderedPair_injectsInto_omega[k, x, p, w]
              · pexact hp
              · pexact numbers
            · pexact wink
          · pexact square
          · papply infinite_cardinal_square_injectsInto[k, q]
            · pexact ck
            · pexact inf
            · pexact square

end ZFC

end FOL

end
