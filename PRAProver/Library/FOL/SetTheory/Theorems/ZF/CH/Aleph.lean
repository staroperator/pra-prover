module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.CH
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.CH.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Aleph
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice

/-!
# The continuum hypotheses and the aleph function in ZF

`aleph(i, k)` says that `k` is `ℵ_i`. This module restates CH and GCH with alephs.
- `CH_of_aleph`: CH holds when `ℵ_1` is equinumerous with the power set of ω.
- `GCH_iff_AC_and_aleph`: GCH holds exactly when the axiom of choice holds and every
  `ℵ_{i+1}` is equinumerous with the power set of `ℵ_i`.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- The continuum hypothesis holds when `ℵ_1` is equinumerous with the power set of ω. -/
fol_theorem CH_of_aleph : ZF ⊢
    (∀ e one w k p, empty e → successor e one → omega(w) → aleph(one, k) → powerset w p →
      equinumerous(k, p)) → CH := by
  pintro form
  pcases ZF.emptySet with ⟨e, he⟩
  pcases successor_exists(e) with ⟨one, succ⟩
  pcases exists_omega with ⟨w, hw⟩
  pcases exists_aleph(one)[ordinal_successor(e, one)[ordinal_empty(e)[he], succ]]
      with ⟨k, hk⟩
  pcases ZF.powerSet(w) with ⟨p, power⟩
  phave next : successorCardinal(w, k) :=
    successorCardinal_of_aleph(e, one, w, k)[aleph_empty(e, w)[he, hw], succ, hk]
  pexact ⟨w, hw, continuumHypothesisAt_of_equinumerous_powerset(w, k, p)[next, power,
      form(e, one, w, k, p)[he, succ, hw, hk, power]]⟩

/-- The generalized continuum hypothesis holds exactly when the axiom of choice holds and,
for every index `i`, `ℵ_{i+1}` is equinumerous with the power set of `ℵ_i`. GCH gives the
axiom of choice, which makes every power set equinumerous with a cardinal. Conversely, under
choice every infinite set is equinumerous with some `ℵ_i`. -/
fol_theorem GCH_iff_AC_and_aleph : ZF ⊢ GCH ↔ AC ∧ ∀ i j k s p, aleph(i, k) →
    successor i j → aleph(j, s) → powerset k p → equinumerous(s, p) := by
  pconstructor
  · pintro gch
    phave choice : AC := AC_of_GCH[gch]
    pconstructor
    · pexact choice
    · pintro i j k s p hk succ hs power
      pexact equinumerous_powerset_of_continuumHypothesisAt(k, s, p)[
          exists_cardinal_equinumerous(p)[choice],
          successorCardinal_of_aleph(i, j, k, s)[hk, succ, hs], power,
          gch(k)[and_left[and_right[and_right[hk]]]]]
  · pintro ⟨choice, form⟩
    papply GCH_of_continuumHypothesisAt_cardinal
    · pintro a _
      pexact exists_cardinal_equinumerous(a)[choice]
    · pintro k ck inf
      pcases exists_aleph_of_infinite_cardinal(k)[ck, inf] with ⟨i, hk⟩
      pcases successor_exists(i) with ⟨j, succ⟩
      pcases exists_aleph(j)[ordinal_successor(i, j)[and_left[hk], succ]] with ⟨s, hs⟩
      pcases ZF.powerSet(k) with ⟨p, power⟩
      pexact continuumHypothesisAt_of_equinumerous_powerset(k, s, p)[
          successorCardinal_of_aleph(i, j, k, s)[hk, succ, hs], power,
          form(i, j, k, s, p)[hk, succ, hs, power]]

end ZF

end FOL

end
