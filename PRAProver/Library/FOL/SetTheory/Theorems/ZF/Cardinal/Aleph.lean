module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Hartogs
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.TransfiniteRecursion
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Union

/-!
# The aleph function in ZF

`aleph(i, k)` says that `k` is `ℵ_i`: a function on the ordinal `i` lists the infinite initial
ordinals below `k` in increasing order. This module shows that every ordinal `i` has exactly
one `ℵ_i` (`exists_aleph` and `aleph_unique`), that the alephs are exactly the infinite initial
ordinals, indexed by the ordinals in increasing order, and that they satisfy the usual
recursion: `ℵ_0` is ω, `ℵ_{i+1}` is the successor cardinal of `ℵ_i`, and at a limit index `ℵ_i`
is the union of the earlier alephs. The last section shows that the aleph function has
arbitrarily large fixed points, that is, cardinals `k` with `ℵ_k = k`. No proof uses the axiom
of choice.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## The alephs below an aleph
- `exists_functionOn_of_aleph`: the function in the definition of `ℵ_i` has the value `ℵ_j`
  at each index `j`.
- `exists_aleph_mem`: for `j` in `i`, some `ℵ_j` is a member of `ℵ_i`.
- `exists_index_of_mem_aleph`: an infinite initial ordinal below `ℵ_i` is `ℵ_j` for some `j`
  in `i`.
-/

/-- The function `f` in the definition of `ℵ_i` lists alephs: its restriction to an index `l`
lists the infinite initial ordinals below its value at `l`. -/
fol_theorem exists_functionOn_of_aleph : ZF ⊢ ∀ i k, aleph(i, k) → ∃ f, functionOn f i ∧
    (∀ j y, j ∈ i → valueAt f j y → aleph(j, y) ∧ y ∈ k) ∧
    ∀ y, y ∈ k → cardinal(y) → infinite(y) → ∃ j, j ∈ i ∧ valueAt f j y := by
  pintro i k ⟨oi, ck, _, f, fGraph, values, increasing, onto⟩
  phave ok : ordinal k := and_left[ck]
  pexists f
  pconstructor
  · pexact fGraph
  pconstructor
  · pintro l y hl fl
    pcases values(l, y)[hl, fl] with ⟨cy, infY, yk⟩
    pconstructor
    · phave sub : subset l i
      · pintro j hj
        pexact mem_of_mem_of_ordinal(i, l, j)[oi, hl, hj]
      pcases functionOn_restrict(f, i, l)[fGraph, sub] with ⟨g, gGraph, spec⟩
      pconstructor
      · pexact ordinal_of_mem(i, l)[oi, hl]
      pconstructor
      · pexact cy
      pconstructor
      · pexact infY
      · pexists g
        pconstructor
        · pexact gGraph
        pconstructor
        · pintro j z hj gz
          phave fz : valueAt f j z := and_right[and_left[spec(j, z), gz]]
          pcases values(j, z)[sub(j)[hj], fz] with ⟨cz, infZ, _⟩
          pexact ⟨cz, infZ, increasing(j, l, z, y)[hl, hj, fz, fl]⟩
        pconstructor
        · pintro j m z v hm hj gz gv
          pexact increasing(j, m, z, v)[sub(m)[hm], hj, and_right[and_left[spec(j, z), gz]],
              and_right[and_left[spec(m, v), gv]]]
        · pintro z zy cz infZ
          pcases onto(z)[mem_of_mem_of_ordinal(k, y, z)[ok, yk, zy], cz, infZ] with ⟨j, hj, fz⟩
          pexists j
          phave jl : j ∈ l
          · pcases ordinal_trichotomy(j, l)[ordinal_of_mem(i, j)[oi, hj],
                ordinal_of_mem(i, l)[oi, hl]] with lt | eq | gt
            · pexact lt
            · prw [eq] at fz
              prw [valueAt_unique(f, i, l, z, y)[fGraph, hl, fz, fl]] at zy
              pexact false_elim[not_mem_self(y)[zy]]
            · pexact false_elim[mem_asymm(z, y)[zy, increasing(l, j, y, z)[hj, gt, fl, fz]]]
          pexact ⟨jl, and_right[spec(j, z), ⟨jl, fz⟩]⟩
    · pexact yk
  · pexact onto

fol_theorem exists_aleph_mem : ZF ⊢ ∀ i k j, aleph(i, k) → j ∈ i →
    ∃ y, aleph(j, y) ∧ y ∈ k := by
  pintro i k j hk hj
  pcases exists_functionOn_of_aleph(i, k)[hk] with ⟨f, fGraph, values, _⟩
  pcases and_right[fGraph](j)[hj] with ⟨y, fy, _⟩
  pexact ⟨y, values(j, y)[hj, fy]⟩

fol_theorem exists_index_of_mem_aleph : ZF ⊢ ∀ i k y, aleph(i, k) → y ∈ k → cardinal(y) →
    infinite(y) → ∃ j, j ∈ i ∧ aleph(j, y) := by
  pintro i k y hk yk cy infY
  pcases exists_functionOn_of_aleph(i, k)[hk] with ⟨f, _, values, onto⟩
  pcases onto(y)[yk, cy, infY] with ⟨j, hj, fy⟩
  pexact ⟨j, hj, and_left[values(j, y)[hj, fy]]⟩

/-!
## Uniqueness and order
- `aleph_unique`: an index has at most one aleph.
- `aleph_mem_aleph`: a smaller index gives a smaller aleph.
- `aleph_inj`: an aleph has only one index.
-/

/-- An index has at most one aleph. By induction on the index, two candidates `u` and `v` have
the same alephs below them. If `u` were a member of `v`, it would be one of those alephs and
so a member of itself. -/
fol_theorem aleph_unique : ZF ⊢ ∀ i k m, aleph(i, k) → aleph(i, m) → k = m := by
  pintro i k m hk hm
  phave oi : ordinal i := and_left[hk]
  pcases successor_exists(i) with ⟨d, succ⟩
  phave through : ∀ j, j ∈ d → ∀ a b, aleph(j, a) → aleph(j, b) → a = b
  · pintro j hj
    pinduction j using ordinal_induction(d)
    · pexact ordinal_successor(i, d)[oi, succ]
    · pintro j hj previous a b ha hb
      phave half : ∀ u v, aleph(j, u) → aleph(j, v) → u ∉ v
      · pintro u v hu hv uv
        pcases exists_index_of_mem_aleph(j, v, u)[hv, uv, and_left[and_right[hu]],
            and_left[and_right[and_right[hu]]]] with ⟨l, hl, lu⟩
        pcases exists_aleph_mem(j, u, l)[hu, hl] with ⟨y, ly, yu⟩
        prw [previous(l)[hl](y, u)[ly, lu]] at yu
        pexact not_mem_self(u)[yu]
      pcases ordinal_trichotomy(a, b)[and_left[and_left[and_right[ha]]],
          and_left[and_left[and_right[hb]]]] with lt | eq | gt
      · pexact false_elim[half(a, b)[ha, hb, lt]]
      · pexact eq
      · pexact false_elim[half(b, a)[hb, ha, gt]]
    · pexact hj
  pexact through(i)[successor_mem_self(i, d)[succ]](k, m)[hk, hm]

/-- A smaller index gives a smaller aleph. -/
fol_theorem aleph_mem_aleph : ZF ⊢ ∀ j i a b, j ∈ i → aleph(j, a) → aleph(i, b) → a ∈ b := by
  pintro j i a b hj ha hb
  pcases exists_aleph_mem(i, b, j)[hb, hj] with ⟨y, jy, yb⟩
  prw [aleph_unique(j, a, y)[ha, jy]]
  pexact yb

fol_theorem aleph_inj : ZF ⊢ ∀ i j k, aleph(i, k) → aleph(j, k) → i = j := by
  pintro i j k hi hj
  pcases ordinal_trichotomy(i, j)[and_left[hi], and_left[hj]] with lt | eq | gt
  · pexact false_elim[not_mem_self(k)[aleph_mem_aleph(i, j, k, k)[lt, hi, hj]]]
  · pexact eq
  · pexact false_elim[not_mem_self(k)[aleph_mem_aleph(j, i, k, k)[gt, hj, hi]]]

/-!
## Existence
- `exists_aleph`: every ordinal is the index of an aleph.
- `exists_aleph_of_infinite_cardinal`: every infinite initial ordinal is an aleph.
-/

/-- Every ordinal `i` has an aleph. By induction, a function `f` on `i` lists the earlier
alephs. The Hartogs ordinal of the union of ω with these alephs is infinite and injects into
none of them, and `ℵ_i` is the least ordinal with these two properties. -/
fol_theorem exists_aleph : ZF ⊢ ∀ i, ordinal i → ∃ k, aleph(i, k) := by
  pintro i oi
  pcases successor_exists(i) with ⟨d, succ⟩
  phave od : ordinal d := ordinal_successor(i, d)[oi, succ]
  phave through : ∀ j, j ∈ d → ∃ k, aleph(j, k)
  · pintro j hj
    pinduction j using ordinal_induction(d)
    · pexact od
    · pintro j hj previous
      phave oj : ordinal j := ordinal_of_mem(d, j)[od, hj]
      phave graph : ∃ f, functionOn f j ∧ ∀ l y, valueAt f l y ↔ aleph(l, y) ∧ l ∈ j
      · papply (functionGraph_exists aleph)(j)
        pintro l hl
        pcases previous(l)[hl] with ⟨y, ly⟩
        phave only : ∀ z, aleph(l, z) → z = y
        · pintro z lz
          pexact aleph_unique(l, z, y)[lz, ly]
        pexact ⟨y, ly, only⟩
      pcases graph with ⟨f, fGraph, spec⟩
      pcases iUnion_exists(f, j)[fGraph] with ⟨u, hu⟩
      pcases exists_omega with ⟨w, hw⟩
      pcases union_exists(u, w) with ⟨t, ht⟩
      pcases exists_hartogs(t) with ⟨h, hh⟩
      phave first : ∃ k, ordinal k ∧
          (infinite(k) ∧ ∀ l y, l ∈ j → valueAt f l y → ¬ injectsInto(k, y)) ∧
          ∀ z, z ∈ k → ¬ (infinite(z) ∧ ∀ l y, l ∈ j → valueAt f l y → ¬ injectsInto(z, y))
      · papply (exists_least_ordinal (fun z =>
          infinite(z) ∧ ∀ l y, l ∈ j → valueAt f l y → ¬ injectsInto(z, y)))
        pexists h
        pconstructor
        · pexact and_left[hh]
        pconstructor
        · papply infinite_of_omega_subset(w, h)[hw]
          pintro n hn
          papply mem_of_mem_of_ordinal(h, w, n)[and_left[hh]]
          · papply and_right[hh](w)
            pconstructor
            · pexact ordinal_omega(w)[hw]
            · papply injectsInto_of_subset(w, t)
              pintro x hx
              pexact and_right[ht(x), or_right[hx]]
          · pexact hn
        · pintro l y hl fy hy
          papply not_injectsInto_hartogs_domain(t, h)[hh]
          papply injectsInto_trans(h, y, t)[hy]
          papply injectsInto_of_subset(y, t)
          pintro x hx
          pexact and_right[ht(x), or_left[and_right[hu(x), ⟨l, y, hl, fy, hx⟩]]]
      pcases first with ⟨k, ok, ⟨infK, large⟩, least⟩
      phave ck : cardinal(k)
      · pconstructor
        · pexact ok
        · pintro z zk same
          phave kz : injectsInto(k, z) :=
            injectsInto_of_equinumerous(k, z)[equinumerous_symm(z, k)[same]]
          papply least(z)[zk]
          pconstructor
          · pexact infinite_of_equinumerous(k, z)[infK, equinumerous_symm(z, k)[same]]
          · pintro l y hl fy zy
            pexact large(l, y)[hl, fy, injectsInto_trans(k, z, y)[kz, zy]]
      pexists k
      pconstructor
      · pexact oj
      pconstructor
      · pexact ck
      pconstructor
      · pexact infK
      · pexists f
        pconstructor
        · pexact fGraph
        pconstructor
        · pintro l y hl fy
          phave ly : aleph(l, y) := and_left[and_left[spec(l, y), fy]]
          phave cy : cardinal(y) := and_left[and_right[ly]]
          pconstructor
          · pexact cy
          pconstructor
          · pexact and_left[and_right[and_right[ly]]]
          · pcases ordinal_trichotomy(y, k)[and_left[cy], ok] with lt | rest
            · pexact lt
            · pexfalso
              papply large(l, y)[hl, fy]
              pcases rest with eq | gt
              · prw [eq]
                pexact injectsInto_of_equinumerous(k, k)[equinumerous_refl(k)]
              · papply injectsInto_of_subset(k, y)
                pintro x hx
                pexact mem_of_mem_of_ordinal(y, k, x)[and_left[cy], gt, hx]
        pconstructor
        · pintro l m y z hm hl fy fz
          pexact aleph_mem_aleph(l, m, y, z)[hl, and_left[and_left[spec(l, y), fy]],
              and_left[and_left[spec(m, z), fz]]]
        · pintro y yk cy infY
          pcontradiction
          pintro missing
          papply least(y)[yk]
          pconstructor
          · pexact infY
          · pintro l v hl fv yv
            phave lv : aleph(l, v) := and_left[and_left[spec(l, v), fv]]
            pcases mem_or_eq_of_cardinal_injectsInto(y, v)[cy, and_left[and_right[lv]], yv]
                with below | eq
            · pcases exists_index_of_mem_aleph(l, v, y)[lv, below, cy, infY] with ⟨n, nl, ny⟩
              phave nj : n ∈ j := mem_of_mem_of_ordinal(j, l, n)[oj, hl, nl]
              pexact missing[⟨n, nj, and_right[spec(n, y), ⟨ny, nj⟩]⟩]
            · prw [← eq] at fv
              pexact missing[⟨l, hl, fv⟩]
    · pexact hj
  pexact through(i)[successor_mem_self(i, d)[succ]]

/-- Every infinite initial ordinal `k` is an aleph. The alephs cannot all lie below `k`, since
every ordinal would then inject into `k`. For the least index `i` whose aleph is not below
`k`, the aleph is `k` itself: otherwise `k` would be an earlier aleph. -/
fol_theorem exists_aleph_of_infinite_cardinal : ZF ⊢ ∀ k, cardinal(k) → infinite(k) →
    ∃ i, aleph(i, k) := by
  pintro k ck inf
  phave ok : ordinal k := and_left[ck]
  phave outside : ∃ i, ordinal i ∧ ¬ ∃ y, aleph(i, y) ∧ y ∈ k
  · pcontradiction
    pintro all
    pcases exists_ordinal_not_injectsInto(k) with ⟨d, od, notInto⟩
    papply notInto
    papply (injectsInto_of_relation aleph)(d, k)
    · pintro i hi
      phave oi : ordinal i := ordinal_of_mem(d, i)[od, hi]
      phave inside : ∃ y, aleph(i, y) ∧ y ∈ k
      · pcontradiction
        pintro none
        pexact all[⟨i, oi, none⟩]
      pcases inside with ⟨y, iy, yk⟩
      phave only : ∀ t, aleph(i, t) → t = y
      · pintro t it
        pexact aleph_unique(i, t, y)[it, iy]
      pexact ⟨y, yk, iy, only⟩
    · pintro i j y _ _ iy jy
      pexact aleph_inj(i, j, y)[iy, jy]
  pcases (exists_least_ordinal (fun i => ¬ ∃ y, aleph(i, y) ∧ y ∈ k))[outside]
      with ⟨i, oi, notBelow, least⟩
  pcases exists_aleph(i)[oi] with ⟨m, im⟩
  pexists i
  pcases ordinal_trichotomy(m, k)[and_left[and_left[and_right[im]]], ok] with lt | eq | gt
  · pexact false_elim[notBelow[⟨m, im, lt⟩]]
  · prw [← eq]
    pexact im
  · pexfalso
    pcases exists_index_of_mem_aleph(i, m, k)[im, gt, ck, inf] with ⟨j, hj, jk⟩
    papply least(j)[hj]
    pintro ⟨y, jy, yk⟩
    prw [aleph_unique(j, y, k)[jy, jk]] at yk
    pexact not_mem_self(k)[yk]

/-!
## The recursion for alephs
- `aleph_empty`: `ℵ_0` is ω.
- `successorCardinal_of_aleph`: `ℵ_{i+1}` is the successor cardinal of `ℵ_i`.
- `hartogs_of_aleph`: `ℵ_{i+1}` is the Hartogs ordinal of `ℵ_i`.
- `aleph_limitOrdinal`: at a limit index, `ℵ_i` is the union of the earlier alephs.
-/

/-- `ℵ_0` is ω. -/
fol_theorem aleph_empty : ZF ⊢ ∀ e w, empty e → omega(w) → aleph(e, w) := by
  pintro e w he hw
  pconstructor
  · pexact ordinal_empty(e)[he]
  pconstructor
  · pexact cardinal_omega(w)[hw]
  pconstructor
  · pexact infinite_omega(w)[hw]
  · pexists e
    pconstructor
    · pconstructor
      · pintro p hp
        pexact false_elim[he(p)[hp]]
      · pintro x hx
        pexact false_elim[he(x)[hx]]
    pconstructor
    · pintro j y hj _
      pexact false_elim[he(j)[hj]]
    pconstructor
    · pintro j l y z hl _ _ _
      pexact false_elim[he(l)[hl]]
    · pintro y yw _ infY
      pexact false_elim[not_finiteOrdinal_of_infinite(y)[infY, and_left[hw(y), yw]]]

/-- `ℵ_{i+1}` is the successor cardinal of `ℵ_i`. -/
fol_theorem successorCardinal_of_aleph : ZF ⊢ ∀ i j k s, aleph(i, k) → successor i j →
    aleph(j, s) → successorCardinal(k, s) := by
  pintro i j k s hk succ hs
  phave ck : cardinal(k) := and_left[and_right[hk]]
  phave ks : k ∈ s := aleph_mem_aleph(i, j, k, s)[successor_mem_self(i, j)[succ], hk, hs]
  pconstructor
  · pexact ck
  pconstructor
  · pexact and_left[and_right[hs]]
  pconstructor
  · pexact ks
  · pintro m ms km cm
    phave infM : infinite(m)
    · pcases exists_omega with ⟨w, hw⟩
      papply infinite_of_omega_subset(w, m)[hw]
      pintro n hn
      pexact mem_of_mem_of_ordinal(m, k, n)[and_left[cm], km,
          omega_subset_of_infinite_ordinal(w, k)[hw, and_left[ck],
            and_left[and_right[and_right[hk]]]](n)[hn]]
    pcases exists_index_of_mem_aleph(j, s, m)[hs, ms, cm, infM] with ⟨l, lj, lm⟩
    pcases and_left[succ(l), lj] with below | eq
    · pexact mem_asymm(m, k)[aleph_mem_aleph(l, i, m, k)[below, lm, hk], km]
    · prw [eq] at lm
      prw [aleph_unique(i, m, k)[lm, hk]] at km
      pexact not_mem_self(k)[km]

/-- `ℵ_{i+1}` is the Hartogs ordinal of `ℵ_i`: its members are the ordinals that inject into
`ℵ_i`. -/
fol_theorem hartogs_of_aleph : ZF ⊢ ∀ i j k s, aleph(i, k) → successor i j → aleph(j, s) →
    hartogs(k, s) := by
  pintro i j k s hk succ hs
  pexact hartogs_of_successorCardinal(k, s)[successorCardinal_of_aleph(i, j, k, s)[hk, succ, hs]]

fol_theorem exists_empty_mem_of_ordinal : ZF ⊢ ∀ a, ordinal a → nonempty(a) →
    ∃ e, empty e ∧ e ∈ a := by
  pintro a oa ⟨x, hx⟩
  pcases (exists_least_ordinal (fun z => z ∈ a))[⟨x, ordinal_of_mem(a, x)[oa, hx], hx⟩]
      with ⟨e, _, ea, least⟩
  pexists e
  pconstructor
  · pintro z ze
    pexact least(z)[ze, mem_of_mem_of_ordinal(a, e, z)[oa, ea, ze]]
  · pexact ea

/-- At a limit index, `ℵ_i` is the union of the earlier alephs. A finite member of `ℵ_i`
belongs to `ℵ_0`. An infinite member `x` has an initial ordinal `ℵ_j` with `j` in `i`, and `x`
belongs to `ℵ_{j+1}`. -/
fol_theorem aleph_limitOrdinal : ZF ⊢ ∀ i k, limitOrdinal i → aleph(i, k) →
    ∀ x, x ∈ k ↔ ∃ j y, j ∈ i ∧ aleph(j, y) ∧ x ∈ y := by
  pintro i k limit hk x
  phave oi : ordinal i := and_left[limit]
  phave ck : cardinal(k) := and_left[and_right[hk]]
  phave ok : ordinal k := and_left[ck]
  pconstructor
  · pintro xk
    phave ox : ordinal x := ordinal_of_mem(k, x)[ok, xk]
    pcases exists_omega with ⟨w, hw⟩
    phave cases : finiteOrdinal x ∨ ¬ finiteOrdinal x
    · pcontradiction
      pintro neither
      pexact and_left[neither, and_right[neither]]
    pcases cases with finite | notFinite
    · pcases exists_empty_mem_of_ordinal(i)[oi, and_left[and_right[limit]]] with ⟨e, he, ei⟩
      pexact ⟨e, w, ei, aleph_empty(e, w)[he, hw], and_right[hw(x), finite]⟩
    · phave infX : infinite(x) := infinite_of_omega_subset(w, x)[hw,
          omega_subset_of_not_finiteOrdinal(w, x)[hw, ox, notFinite]]
      pcases exists_cardinal_equinumerous_of_ordinal(x)[⟨x, ox, equinumerous_refl(x)⟩]
          with ⟨m, cm, mx⟩
      phave xm : injectsInto(x, m) :=
        injectsInto_of_equinumerous(x, m)[equinumerous_symm(m, x)[mx]]
      phave mk : m ∈ k
      · pcases ordinal_trichotomy(m, k)[and_left[cm], ok] with lt | rest
        · pexact lt
        · pexfalso
          papply not_injectsInto_of_mem_cardinal(x, k)[ck, xk]
          papply injectsInto_trans(k, m, x)
          · pcases rest with eq | gt
            · prw [eq]
              pexact injectsInto_of_equinumerous(k, k)[equinumerous_refl(k)]
            · papply injectsInto_of_subset(k, m)
              pintro z hz
              pexact mem_of_mem_of_ordinal(m, k, z)[and_left[cm], gt, hz]
          · pexact injectsInto_of_equinumerous(m, x)[mx]
      phave infM : infinite(m) :=
        infinite_of_equinumerous(x, m)[infX, equinumerous_symm(m, x)[mx]]
      pcases exists_index_of_mem_aleph(i, k, m)[hk, mk, cm, infM] with ⟨j, hj, jm⟩
      pcases successor_exists(j) with ⟨l, succ⟩
      phave li : l ∈ i := successor_mem_of_mem_limitOrdinal(i, j, l)[limit, hj, succ]
      pcases exists_aleph_mem(i, k, l)[hk, li] with ⟨s, ls, _⟩
      phave next : successorCardinal(m, s) :=
        successorCardinal_of_aleph(j, l, m, s)[jm, succ, ls]
      pexact ⟨l, s, li, ls, ordinal_mem_of_injectsInto_cardinal(x, m, s)[ox, cm,
          and_left[and_right[ls]], and_left[and_right[and_right[next]]], xm]⟩
  · pintro ⟨j, y, hj, jy, xy⟩
    pexact mem_of_mem_of_ordinal(k, y, x)[ok, aleph_mem_aleph(j, i, y, k)[hj, jy, hk], xy]

/-!
## Fixed points
- `mem_or_eq_of_aleph`: an index `i` is a member of `ℵ_i` or equal to it.
- `exists_aleph_self`: above every ordinal there is a cardinal `k` with `ℵ_k = k`.
-/

/-- An index is a member of its aleph or equal to it. If `ℵ_j` were a member `y` of `j`, then
`ℵ_y` would be a member of `y`, and `y` is a smaller index. -/
fol_theorem mem_or_eq_of_aleph : ZF ⊢ ∀ i k, aleph(i, k) → i ∈ k ∨ i = k := by
  pintro i k hk
  phave oi : ordinal i := and_left[hk]
  pcases successor_exists(i) with ⟨d, succ⟩
  phave through : ∀ j, j ∈ d → ∀ y, aleph(j, y) → y ∉ j
  · pintro j hj
    pinduction j using ordinal_induction(d)
    · pexact ordinal_successor(i, d)[oi, succ]
    · pintro j hj previous y jy yj
      pcases exists_aleph_mem(j, y, y)[jy, yj] with ⟨z, yz, zy⟩
      pexact previous(y)[yj](z)[yz, zy]
    · pexact hj
  pcases ordinal_trichotomy(i, k)[oi, and_left[and_left[and_right[hk]]]] with lt | eq | gt
  · pexact or_left[lt]
  · pexact or_right[eq]
  · pexact false_elim[through(i)[successor_mem_self(i, d)[succ]](k)[hk, gt]]

/-- Above every ordinal `i` there is a fixed point of the aleph function. Starting from `i`,
pass from an ordinal `j` to `ℵ_{j+1}`, which is above `j`, and let `d` be the limit of the
ordinals reached after finitely many steps. A member of `ℵ_d` lies in `ℵ_j` for some `j` in
`d`, and `ℵ_j` is below one of the ordinals reached, so `ℵ_d` is `d`. -/
fol_theorem exists_aleph_self : ZF ⊢ ∀ i, ordinal i → ∃ k, i ∈ k ∧ aleph(k, k) := by
  pintro i oi
  phave iterate : ∀ i, ordinal i → ∃ r, i ∈ r ∧ (∀ j, j ∈ r → ordinal j) ∧
      ∀ j, j ∈ r → ∃ k, k ∈ r ∧
        ((∃ s, successor j s ∧ aleph(s, k)) ∨ k = j ∧ ¬ ordinal j)
  · papply (exists_set_closed_under_iteration (fun u v =>
        (∃ s, successor u s ∧ aleph(s, v)) ∨ v = u ∧ ¬ ordinal u))
    · pintro u
      phave cases : ordinal u ∨ ¬ ordinal u
      · pcontradiction
        pintro neither
        pexact and_left[neither, and_right[neither]]
      pcases cases with ou | notOrdinal
      · pcases successor_exists(u) with ⟨s, succ⟩
        pcases exists_aleph(s)[ordinal_successor(u, s)[ou, succ]] with ⟨v, sv⟩
        pexists v
        pconstructor
        · pexact or_left[⟨s, succ, sv⟩]
        · pintro t step
          pcases step with found | other
          · pcases found with ⟨r, succR, rt⟩
            prw [successor_unique(u, r, s)[succR, succ]] at rt
            pexact aleph_unique(s, t, v)[rt, sv]
          · pexact false_elim[and_right[other, ou]]
      · pexists u
        pconstructor
        · pexact or_right[⟨rfl, notOrdinal⟩]
        · pintro t step
          pcases step with found | other
          · pcases found with ⟨s, succ, st⟩
            pexact false_elim[notOrdinal[ordinal_of_mem(s, u)[and_left[st],
                successor_mem_self(u, s)[succ]]]]
          · pexact and_left[other]
    · pintro u v ou step
      pcases step with found | other
      · pcases found with ⟨s, _, sv⟩
        pexact and_left[and_left[and_right[sv]]]
      · pexact false_elim[and_right[other, ou]]
  pcases iterate(i)[oi] with ⟨r, start, ordinals, closed⟩
  phave next : ∀ j, j ∈ r → ∃ s k, successor j s ∧ aleph(s, k) ∧ k ∈ r
  · pintro j hj
    pcases closed(j)[hj] with ⟨k, kr, step⟩
    pcases step with found | other
    · pcases found with ⟨s, succ, sk⟩
      pexact ⟨s, k, succ, sk, kr⟩
    · pexact false_elim[and_right[other, ordinals(j)[hj]]]
  phave cofinal : ∃ d, limitOrdinal d ∧ (∀ j, j ∈ r → j ∈ d) ∧
      ∀ x, x ∈ d → ∃ j, j ∈ r ∧ x ∈ j
  · papply exists_limitOrdinal_cofinal(r)[⟨i, start⟩, ordinals]
    pintro j hj
    pcases next(j)[hj] with ⟨s, k, succ, sk, kr⟩
    pexists k
    pconstructor
    · pexact kr
    · pcases mem_or_eq_of_aleph(s, k)[sk] with lt | eq
      · pexact mem_of_mem_of_ordinal(k, s, j)[ordinals(k)[kr], lt,
            successor_mem_self(j, s)[succ]]
      · prw [← eq]
        pexact successor_mem_self(j, s)[succ]
  pcases cofinal with ⟨d, limit, below, above⟩
  phave od : ordinal d := and_left[limit]
  pcases exists_aleph(d)[od] with ⟨m, dm⟩
  phave same : m = d
  · papply ZF.extensionality(m, d)
    pintro x
    pconstructor
    · pintro xm
      pcases and_left[aleph_limitOrdinal(d, m)[limit, dm](x), xm] with ⟨j, y, hj, jy, xy⟩
      pcases above(j)[hj] with ⟨l, lr, jl⟩
      pcases next(l)[lr] with ⟨s, k, succ, sk, kr⟩
      phave yk : y ∈ k := aleph_mem_aleph(j, s, y, k)[and_right[succ(j), or_left[jl]], jy, sk]
      pexact mem_of_mem_of_ordinal(d, k, x)[od, below(k)[kr],
          mem_of_mem_of_ordinal(k, y, x)[ordinals(k)[kr], yk, xy]]
    · pintro xd
      pcases mem_or_eq_of_aleph(d, m)[dm] with lt | eq
      · pexact mem_of_mem_of_ordinal(m, d, x)[and_left[and_left[and_right[dm]]], lt, xd]
      · prw [← eq]
        pexact xd
  pexists d
  pconstructor
  · pexact below(i)[start]
  · prw [same] at dm
    pexact dm

end ZF

end FOL

end
