module

public import PRAProver.Library.FOL.SetTheory.Defs.CH
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Countable

/-!
# The continuum hypothesis in ZF

This module proves general facts about the continuum hypothesis CH and the generalized
continuum hypothesis GCH in ZF. It first shows that `continuumHypothesisAt` is invariant under
bijections. When every infinite set has a cardinal representative, GCH follows once
`continuumHypothesisAt` holds at every infinite cardinal. Specializing GCH to ω gives CH. The
last section compares, for one cardinal `k`, three statements: `𝒫(k)` injects into `k⁺`, `k⁺`
is equinumerous with `𝒫(k)`, and no size lies strictly between `k` and `𝒫(k)`.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## General reductions
- `ZF.continuumHypothesisAt_of_equinumerous` transports the continuum hypothesis across bijections.
- `ZF.GCH_of_continuumHypothesisAt_cardinal` reduces GCH to infinite cardinals when every
  infinite set has a cardinal representative.
- `ZF.CH_of_GCH` specializes GCH to ω.
-/

/-- The continuum hypothesis at a set holds for every set of the same size. -/
fol_theorem continuumHypothesisAt_of_equinumerous : ZF ⊢ ∀ a b, continuumHypothesisAt(a) →
    equinumerous(a, b) → continuumHypothesisAt(b) := by
  pintro a b atA ab
  pcases ZF.powerSet(a) with ⟨p, hp⟩
  pintro q c hq bc cq
  phave pq : equinumerous(p, q) := equinumerous_powerset(a, b, p, q)[ab, hp, hq]
  phave ac : injectsInto(a, c) := injectsInto_trans(..)[injectsInto_of_equinumerous(..)[ab], bc]
  phave cp : injectsInto(c, p) :=
      injectsInto_trans(..)[cq, injectsInto_of_equinumerous(..)[equinumerous_symm(..)[pq]]]
  pcases atA(p, c)[hp, ac, cp] with first | last
  · pexact or_left[equinumerous_trans(b, a, c)[equinumerous_symm(a, b)[ab], first]]
  · pexact or_right[equinumerous_trans(c, p, q)[last, pq]]

/-- For sets with cardinal representatives, the gap statement at infinite cardinals implies GCH. -/
fol_theorem GCH_of_continuumHypothesisAt_cardinal : ZF ⊢
    (∀ a, infinite(a) → ∃ k, cardinal(k) ∧ equinumerous(k, a)) →
    (∀ k, cardinal(k) → infinite(k) → continuumHypothesisAt(k)) → GCH := by
  pintro representatives ordinalGCH a ha
  pcases representatives(a)[ha] with ⟨k, card, ka⟩
  phave ik := infinite_of_equinumerous(a, k)[ha, equinumerous_symm(k, a)[ka]]
  pexact continuumHypothesisAt_of_equinumerous(k, a)[ordinalGCH(k)[card, ik], ka]

/-- Specializing GCH to the infinite set ω gives CH in ZF. -/
fol_theorem CH_of_GCH : ZF ⊢ GCH → CH := by
  pintro gch
  pcases exists_omega with ⟨w, hw⟩
  pexact ⟨w, hw, gch(w)[infinite_omega(w)[hw]]⟩

/-!
## Successor cardinals and power sets
Let `s` be the successor cardinal of `k` and `p` the power set of `k`.
- `equinumerous_powerset_of_successorCardinal`: if `p` injects into `s`, then `s` is
  equinumerous with `p`.
- `continuumHypothesisAt_of_equinumerous_powerset`: if `s` is equinumerous with `p`, no size
  lies strictly between `k` and `p`.
- `continuumHypothesisAt_of_powerset_bound`: if `p` injects into `s`, no size lies strictly
  between `k` and `p`.
- `equinumerous_powerset_of_continuumHypothesisAt`: if no size lies strictly between `k` and
  `p`, and `p` is equinumerous with a cardinal, then `s` is equinumerous with `p`.
-/

/-- If the power set `p` of `k` injects into the successor cardinal `s` of `k`, then `s` is
equinumerous with `p`. Since `p` injects into an ordinal, it is equinumerous with a cardinal.
That cardinal lies between `k` and `s`, and by Cantor's theorem it differs from `k`. -/
fol_theorem equinumerous_powerset_of_successorCardinal : ZF ⊢ ∀ k s p,
    successorCardinal(k, s) → powerset k p → injectsInto(p, s) → equinumerous(s, p) := by
  pintro k s p next power ps
  phave os : ordinal s := and_left[and_left[and_right[next]]]
  pcases exists_cardinal_equinumerous_of_ordinal(p)[
      exists_ordinal_equinumerous_of_injectsInto_ordinal(p, s)[os, ps]] with ⟨j, card, jp⟩
  phave kj : injectsInto(k, j) := injectsInto_trans(k, p, j)[injectsInto_powerset(k, p)[power],
      injectsInto_of_equinumerous(p, j)[equinumerous_symm(j, p)[jp]]]
  phave js : injectsInto(j, s) :=
      injectsInto_trans(j, p, s)[injectsInto_of_equinumerous(j, p)[jp], ps]
  pcases eq_or_eq_of_successorCardinal(k, j, s)[next, card, kj, js] with small | large
  · prw [← small] at jp
    pexact false_elim[not_equinumerous_powerset(k, p)[power, jp]]
  · prw [← large]
    pexact jp

/-- If the successor cardinal `s` of `k` is equinumerous with the power set of `k`, no size
lies strictly between `k` and its power set. A set between them injects into the ordinal `s`,
so it is equinumerous with a cardinal, and that cardinal is `k` or `s`. -/
fol_theorem continuumHypothesisAt_of_equinumerous_powerset : ZF ⊢ ∀ k s p,
    successorCardinal(k, s) → powerset k p → equinumerous(s, p) →
    continuumHypothesisAt(k) := by
  pintro k s p next power sp q b hq kb bq
  phave sq : equinumerous(s, q) := equinumerous_trans(s, p, q)[sp,
      equinumerous_powerset(k, k, p, q)[equinumerous_refl(k), power, hq]]
  phave bs : injectsInto(b, s) := injectsInto_trans(b, q, s)[bq,
      injectsInto_of_equinumerous(q, s)[equinumerous_symm(s, q)[sq]]]
  phave os : ordinal s := and_left[and_left[and_right[next]]]
  pcases exists_cardinal_equinumerous_of_ordinal(b)[
      exists_ordinal_equinumerous_of_injectsInto_ordinal(b, s)[os, bs]] with ⟨j, cj, jb⟩
  phave bj := equinumerous_symm(j, b)[jb]
  phave kj : injectsInto(k, j) :=
    injectsInto_trans(k, b, j)[kb, injectsInto_of_equinumerous(b, j)[bj]]
  phave js : injectsInto(j, s) :=
    injectsInto_trans(j, b, s)[injectsInto_of_equinumerous(j, b)[jb], bs]
  pcases eq_or_eq_of_successorCardinal(k, j, s)[next, cj, kj, js] with small | large
  · prw [small]
    pexact or_left[jb]
  · prw [large] at bj
    pexact or_right[equinumerous_trans(b, s, q)[bj, sq]]

/-- If the power set of `k` injects into the successor cardinal `s` of `k`, no size lies
strictly between `k` and its power set. -/
fol_theorem continuumHypothesisAt_of_powerset_bound : ZF ⊢ ∀ k s, successorCardinal(k, s) →
    (∀ p, powerset k p → injectsInto(p, s)) → continuumHypothesisAt(k) := by
  pintro k s next bound
  pcases ZF.powerSet(k) with ⟨p, power⟩
  pexact continuumHypothesisAt_of_equinumerous_powerset(k, s, p)[next, power,
      equinumerous_powerset_of_successorCardinal(k, s, p)[next, power, bound(p)[power]]]

/-- Let the power set `p` of `k` be equinumerous with a cardinal `m`, and let no size lie
strictly between `k` and `p`. Then the successor cardinal `s` of `k` is equinumerous with `p`.
By Cantor's theorem `k` is below `m`, so `s` is `m` or lies below `m`, and the second case
would put `s` strictly between `k` and `p`. -/
fol_theorem equinumerous_powerset_of_continuumHypothesisAt : ZF ⊢ ∀ k s p,
    (∃ m, cardinal(m) ∧ equinumerous(m, p)) → successorCardinal(k, s) → powerset k p →
    continuumHypothesisAt(k) → equinumerous(s, p) := by
  pintro k s p ⟨m, cm, mp⟩ next power gap
  phave ck : cardinal(k) := and_left[next]
  phave cs : cardinal(s) := and_left[and_right[next]]
  phave ks : k ∈ s := and_left[and_right[and_right[next]]]
  phave pm := injectsInto_of_equinumerous(p, m)[equinumerous_symm(m, p)[mp]]
  phave km : k ∈ m
  · pcases ordinal_trichotomy(k, m)[and_left[ck], and_left[cm]] with lt | rest
    · pexact lt
    · pexfalso
      phave mk : injectsInto(m, k)
      · pcases rest with eq | gt
        · prw [eq]
          pexact injectsInto_of_equinumerous(m, m)[equinumerous_refl(m)]
        · papply injectsInto_of_subset(m, k)
          pintro x hx
          pexact mem_of_mem_of_ordinal(k, m, x)[and_left[ck], gt, hx]
      pexact not_equinumerous_powerset(k, p)[power, equinumerous_of_injectsInto(k, p)[
          injectsInto_powerset(k, p)[power], injectsInto_trans(p, m, k)[pm, mk]]]
  pcases ordinal_trichotomy(s, m)[and_left[cs], and_left[cm]] with lt | eq | gt
  · pexfalso
    phave sInto : injectsInto(s, p)
    · papply injectsInto_trans(s, m, p)
      · papply injectsInto_of_subset(s, m)
        pintro x hx
        pexact mem_of_mem_of_ordinal(m, s, x)[and_left[cm], lt, hx]
      · pexact injectsInto_of_equinumerous(m, p)[mp]
    phave kInto : injectsInto(k, s)
    · papply injectsInto_of_subset(k, s)
      pintro x hx
      pexact mem_of_mem_of_ordinal(s, k, x)[and_left[cs], ks, hx]
    pcases gap(p, s)[power, kInto, sInto] with small | large
    · pexact not_injectsInto_of_mem_cardinal(k, s)[cs, ks,
          injectsInto_of_equinumerous(s, k)[equinumerous_symm(k, s)[small]]]
    · pexact and_right[cm](s)[lt,
          equinumerous_trans(s, p, m)[large, equinumerous_symm(m, p)[mp]]]
  · prw [eq]
    pexact mp
  · pexact false_elim[and_right[and_right[and_right[next]]](m)[gt, km, cm]]

end ZF

end FOL

end
