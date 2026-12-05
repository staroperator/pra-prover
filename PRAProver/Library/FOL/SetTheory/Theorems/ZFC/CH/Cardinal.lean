module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.CH.Aleph
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Cardinal.Cofinality

/-!
# Cardinal arithmetic under the continuum hypotheses in ZFC

`aleph(i, k)` says that `k` is `ℵ_i`. This module first shows that, in ZFC, CH and GCH are
equivalent to their formulations with alephs. It then computes the powers of infinite
cardinals under GCH. Write `k^l` for the set of functions from `l` to `k`. For infinite
cardinals `k` and `l`, GCH gives the size of `k^l` in three cases: it is the successor of `l`
when `k` is at most `l`, the successor of `k` when `l` is below `k` and at least the
cofinality of `k`, and `k` itself when `l` is below the cofinality of `k`.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

/-!
## Formulations with the aleph function
- `CH_iff_aleph`: CH holds exactly when `ℵ_1` is equinumerous with the power set of ω.
- `GCH_iff_aleph`: GCH holds exactly when every `ℵ_{i+1}` is equinumerous with the power set
  of `ℵ_i`.
-/

/-- The continuum hypothesis holds exactly when `ℵ_1` is equinumerous with the power set of
ω. -/
fol_theorem CH_iff_aleph : ZFC ⊢ CH ↔ ∀ e one w k p, empty e → successor e one → omega(w) →
    aleph(one, k) → powerset w p → equinumerous(k, p) := by
  pconstructor
  · pintro ⟨v, hv, gap⟩ e one w k p he succ hw hk power
    prw [ZF.omega_unique(v, w)[hv, hw]] at gap
    pexact ZF.equinumerous_powerset_of_continuumHypothesisAt(w, k, p)[
        exists_cardinal_equinumerous(p),
        ZF.successorCardinal_of_aleph(e, one, w, k)[ZF.aleph_empty(e, w)[he, hw], succ, hk],
        power, gap]
  · pexact ZF.CH_of_aleph

/-- The generalized continuum hypothesis holds exactly when, for every index `i`, `ℵ_{i+1}`
is equinumerous with the power set of `ℵ_i`. -/
fol_theorem GCH_iff_aleph : ZFC ⊢ GCH ↔ ∀ i j k s p, aleph(i, k) → successor i j →
    aleph(j, s) → powerset k p → equinumerous(s, p) := by
  pconstructor
  · pintro gch
    pexact and_right[and_left[ZF.GCH_iff_AC_and_aleph, gch]]
  · pintro form
    pexact and_right[ZF.GCH_iff_AC_and_aleph, ⟨ZFC.AC, form⟩]

/-!
## Powers of infinite cardinals under GCH
Let `k` and `l` be infinite cardinals, `p` the set of functions from `l` to `k`, and `c` the
cofinality of `k`.
- `equinumerous_powerset_of_GCH`: the successor of an infinite cardinal is equinumerous with
  its power set.
- `functionSet_equinumerous_successorCardinal_of_injectsInto`: if `k` injects into `l`, then
  `p` is equinumerous with the successor of `l`.
- `functionSet_equinumerous_successorCardinal_of_cofinality_injectsInto`: if `l` is below `k`
  and `c` injects into `l`, then `p` is equinumerous with the successor of `k`.
- `functionSet_equinumerous_of_mem_cofinality`: if `l` is below `c`, then `p` is equinumerous
  with `k`.
-/

fol_theorem equinumerous_powerset_of_GCH : ZFC ⊢ ∀ m s q, GCH → infinite(m) →
    successorCardinal(m, s) → powerset m q → equinumerous(s, q) := by
  pintro m s q gch inf next power
  pexact ZF.equinumerous_powerset_of_continuumHypothesisAt(m, s, q)[
      exists_cardinal_equinumerous(q), next, power, gch(m)[inf]]

/-- Under GCH, if the infinite cardinal `k` injects into the cardinal `l`, the set of functions
from `l` to `k` is equinumerous with the successor of `l`. Without GCH this set is already
equinumerous with the power set of `l`. -/
fol_theorem functionSet_equinumerous_successorCardinal_of_injectsInto : ZFC ⊢ ∀ k l p s,
    GCH → cardinal(k) → infinite(k) → cardinal(l) → injectsInto(k, l) →
    functionSet(l, k, p) → successorCardinal(l, s) → equinumerous(p, s) := by
  pintro k l p s gch ck infK cl kl hp next
  pcases ZF.exists_omega with ⟨w, hw⟩
  phave infL : infinite(l)
  · papply ZF.infinite_of_omega_injectsInto(w, l)[hw]
    pexact ZF.injectsInto_trans(w, k, l)[ZF.injectsInto_of_subset(w, k)[
        ZF.omega_subset_of_infinite_ordinal(w, k)[hw, and_left[ck], infK]], kl]
  pcases ZF.powerSet(l) with ⟨q, power⟩
  phave pq : equinumerous(p, q) :=
    ZF.functionSet_equinumerous_powerset_of_infinite_cardinal(l, k, q, p)[cl, infL, power,
      ZF.injectsInto_trans(k, l, q)[kl, ZF.injectsInto_powerset(l, q)[power]],
      ZF.exists_ne_mem_of_infinite_ordinal(k)[and_left[ck], infK], hp]
  pexact ZF.equinumerous_trans(p, q, s)[pq,
      ZF.equinumerous_symm(s, q)[equinumerous_powerset_of_GCH(l, s, q)[gch, infL, next, power]]]

/-- Under GCH, if the infinite cardinal `l` is below `k` and the cofinality `c` of `k` injects
into `l`, the set `p` of functions from `l` to `k` is equinumerous with the successor `s` of
`k`. By König's theorem `k` is smaller than the set of functions from `c` to `k`, which injects
into `p`. In the other direction `p` injects into the set of functions from `k` to `k`, which
GCH makes equinumerous with `s`. The cardinal of `p` is therefore above `k` and at most `s`. -/
fol_theorem functionSet_equinumerous_successorCardinal_of_cofinality_injectsInto : ZFC ⊢
    ∀ k l c p s, GCH → cardinal(k) → cardinal(l) → infinite(l) → l ∈ k → cofinality(k, c) →
    injectsInto(c, l) → functionSet(l, k, p) → successorCardinal(k, s) →
    equinumerous(p, s) := by
  pintro k l c p s gch ck cl infL lk hc cInto hp next
  phave ok : ordinal k := and_left[ck]
  phave lInto : injectsInto(l, k)
  · papply ZF.injectsInto_of_subset(l, k)
    pintro x hx
    pexact ZF.mem_of_mem_of_ordinal(k, l, x)[ok, lk, hx]
  pcases ZF.exists_omega with ⟨w, hw⟩
  phave infK : infinite(k)
  · papply ZF.infinite_of_omega_injectsInto(w, k)[hw]
    pexact ZF.injectsInto_trans(w, l, k)[ZF.injectsInto_of_subset(w, l)[
        ZF.omega_subset_of_infinite_ordinal(w, l)[hw, and_left[cl], infL]], lInto]
  pcases ZF.exists_functionSet(c, k) with ⟨f, hf⟩
  phave strict : strictlyInjectsInto(k, f) :=
    strictlyInjectsInto_functionSet_cofinality(k, c, f)[ck, infK, hc, hf]
  phave fp : injectsInto(f, p) :=
    ZF.functionSet_injectsInto_of_domain(c, l, k, f, p)[hf, hp, cInto, ⟨l, lk⟩]
  pcases ZF.exists_functionSet(k, k) with ⟨g, hg⟩
  pcases ZF.powerSet(k) with ⟨q, power⟩
  phave pg : injectsInto(p, g) :=
    ZF.functionSet_injectsInto_of_domain(l, k, k, p, g)[hp, hg, lInto, ⟨l, lk⟩]
  phave gq : equinumerous(g, q) :=
    ZF.functionSet_equinumerous_powerset_of_infinite_cardinal(k, k, q, g)[ck, infK, power,
      ZF.injectsInto_powerset(k, q)[power], ZF.exists_ne_mem_of_infinite_ordinal(k)[ok, infK],
      hg]
  phave sq : equinumerous(s, q) := equinumerous_powerset_of_GCH(k, s, q)[gch, infK, next, power]
  phave ps : injectsInto(p, s) := ZF.injectsInto_trans(p, g, s)[pg,
      ZF.injectsInto_of_equinumerous(g, s)[
        ZF.equinumerous_trans(g, q, s)[gq, ZF.equinumerous_symm(s, q)[sq]]]]
  pcases exists_cardinal_equinumerous(p) with ⟨m, cm, mp⟩
  phave km : injectsInto(k, m) := ZF.injectsInto_trans(k, f, m)[and_left[strict],
      ZF.injectsInto_trans(f, p, m)[fp,
        ZF.injectsInto_of_equinumerous(p, m)[ZF.equinumerous_symm(m, p)[mp]]]]
  phave ms : injectsInto(m, s) :=
    ZF.injectsInto_trans(m, p, s)[ZF.injectsInto_of_equinumerous(m, p)[mp], ps]
  pcases ZF.eq_or_eq_of_successorCardinal(k, m, s)[next, cm, km, ms] with small | large
  · prw [← small] at mp
    pexact false_elim[and_right[strict, ZF.injectsInto_trans(f, p, k)[fp,
        ZF.injectsInto_of_equinumerous(p, k)[ZF.equinumerous_symm(k, p)[mp]]]]]
  · prw [large] at mp
    pexact ZF.equinumerous_symm(s, p)[mp]

/-- Under GCH, if the infinite cardinal `l` is below the cofinality `c` of `k`, the set `p` of
functions from `l` to `k` is equinumerous with `k`. Since `l` is below `c`, the values of each
function lie below some member `a` of `k`, so `p` is the union over the members `a` of `k` of
the sets of functions from `l` to `a`. Each of these sets injects into `k`: with `m` an
infinite cardinal below `k` that `a` and `l` inject into, it injects into the set of functions
from `m` to `m`, which GCH makes equinumerous with the successor of `m`. So `p` injects into
`k × k`. -/
fol_theorem functionSet_equinumerous_of_mem_cofinality : ZFC ⊢ ∀ k l c p, GCH → cardinal(k) →
    cardinal(l) → infinite(l) → cofinality(k, c) → l ∈ c → functionSet(l, k, p) →
    equinumerous(p, k) := by
  pintro k l c p gch ck cl infL hc lc hp
  phave ok : ordinal k := and_left[ck]
  phave lk : l ∈ k
  · pcases ZF.cofinality_mem_or_eq(k, c)[ok, hc] with below | eq
    · pexact ZF.mem_of_mem_of_ordinal(k, c, l)[ok, below, lc]
    · prw [← eq]
      pexact lc
  pcases ZF.exists_omega with ⟨w, hw⟩
  phave infK : infinite(k)
  · papply ZF.infinite_of_omega_subset(w, k)[hw]
    pintro n hn
    pexact ZF.mem_of_mem_of_ordinal(k, l, n)[ok, lk,
        ZF.omega_subset_of_infinite_ordinal(w, l)[hw, and_left[cl], infL](n)[hn]]
  phave limit : limitOrdinal k := ZF.limitOrdinal_of_infinite_cardinal(k)[ck, infK]
  pcases ZF.exists_ne_mem_of_infinite_ordinal(l)[and_left[cl], infL] with ⟨n, _, nl, _, _⟩
  pcases ZF.exists_cartesianProduct(k, k) with ⟨q, square⟩
  papply ZF.equinumerous_of_injectsInto(p, k)
  · papply ZF.injectsInto_trans(p, q, k)
    · papply (indexed_union_injectsInto_product (fun a t => functionSet(l, a, t)))(k, p, k, q)
      · pintro a ha
        pcases ZF.exists_functionSet(l, a) with ⟨t, ht⟩
        pexists t
        pconstructor
        · pexact ht
        · pintro r hr
          papply ZF.extensionality(r, t)
          pintro x
          pconstructor
          · pintro xr
            pexact and_right[ht(x), and_left[hr(x), xr]]
          · pintro xt
            pexact and_right[hr(x), and_left[ht(x), xt]]
      · pintro x
        pconstructor
        · pintro xp
          pcases and_left[hp(x), xp] with ⟨xGraph, into⟩
          phave bounded : ∃ a, a ∈ k ∧ ∀ i y, i ∈ l → valueAt x i y → y ∈ a
          · pcontradiction
            pintro unbounded
            papply and_right[and_right[hc]](l)[lc]
            pexists x
            pconstructor
            · pexact xGraph
            pconstructor
            · pexact into
            · pintro z zk
              pcontradiction
              pintro missing
              pcases ZF.successor_exists(z) with ⟨a, succ⟩
              papply unbounded
              pexists a
              pconstructor
              · pexact ZF.successor_mem_of_mem_limitOrdinal(k, z, a)[limit, zk, succ]
              · pintro i y hi xy
                papply succ(y)
                pcases ZF.ordinal_trichotomy(y, z)[
                    ZF.ordinal_of_mem(k, y)[ok, into(i, y)[hi, xy]],
                    ZF.ordinal_of_mem(k, z)[ok, zk]] with lt | eq | gt
                · pexact or_left[lt]
                · pexact or_right[eq]
                · pexact false_elim[missing[⟨i, y, hi, xy, or_left[gt]⟩]]
          pcases bounded with ⟨a, ha, below⟩
          pcases ZF.exists_functionSet(l, a) with ⟨t, ht⟩
          pexact ⟨a, t, ha, ht, and_right[ht(x), ⟨xGraph, below⟩]⟩
        · pintro ⟨a, t, ha, ht, xt⟩
          pcases and_left[ht(x), xt] with ⟨xGraph, into⟩
          papply hp(x)
          pconstructor
          · pexact xGraph
          · pintro i y hi xy
            pexact ZF.mem_of_mem_of_ordinal(k, a, y)[ok, ha, into(i, y)[hi, xy]]
      · pexact square
      · pintro a t ha ht
        pcases ZF.exists_infinite_cardinal_mem_of_mem(k, l, a)[ck, cl, infL, lk, ha]
            with ⟨m, cm, infM, mk, am, lm⟩
        pcases ZF.exists_ne_mem_of_infinite_ordinal(m)[and_left[cm], infM]
            with ⟨u, v, um, vm, distinct⟩
        pcases ZF.exists_functionSet(l, m) with ⟨b, hb⟩
        pcases ZF.exists_functionSet(m, m) with ⟨g, hg⟩
        pcases ZF.powerSet(m) with ⟨r, power⟩
        pcases exists_successorCardinal(m)[cm] with ⟨s, next⟩
        phave tb := ZF.functionSet_injectsInto(l, a, m, t, b)[ht, hb, am]
        phave bg := ZF.functionSet_injectsInto_of_domain(l, m, m, b, g)[hb, hg, lm, ⟨u, um⟩]
        phave gr : equinumerous(g, r) :=
          ZF.functionSet_equinumerous_powerset_of_infinite_cardinal(m, m, r, g)[cm, infM, power,
            ZF.injectsInto_powerset(m, r)[power], ⟨u, v, um, vm, distinct⟩, hg]
        phave sr : equinumerous(s, r) :=
          equinumerous_powerset_of_GCH(m, s, r)[gch, infM, next, power]
        phave sk : injectsInto(s, k)
        · pcases ZF.ordinal_trichotomy(s, k)[and_left[and_left[and_right[next]]], ok]
              with below | eq | gt
          · papply ZF.injectsInto_of_subset(s, k)
            pintro x hx
            pexact ZF.mem_of_mem_of_ordinal(k, s, x)[ok, below, hx]
          · prw [eq]
            pexact ZF.injectsInto_of_equinumerous(k, k)[ZF.equinumerous_refl(k)]
          · pexact false_elim[and_right[and_right[and_right[next]]](k)[gt, mk, ck]]
        pexact ZF.injectsInto_trans(t, b, k)[tb, ZF.injectsInto_trans(b, g, k)[bg,
            ZF.injectsInto_trans(g, s, k)[ZF.injectsInto_of_equinumerous(g, s)[
              ZF.equinumerous_trans(g, r, s)[gr, ZF.equinumerous_symm(s, r)[sr]]], sk]]]
    · pexact ZF.infinite_cardinal_square_injectsInto(k, q)[ck, infK, square]
  · pexact ZF.injectsInto_functionSet(l, k, p)[hp, ⟨n, nl⟩]

end ZFC

end FOL

end
