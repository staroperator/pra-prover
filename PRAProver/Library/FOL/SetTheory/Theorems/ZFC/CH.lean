module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.CH
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Choice

/-!
# The continuum hypothesis in ZFC

- `ZFC.continuumHypothesisAt_of_powerset_bound` derives `continuumHypothesisAt(k)` when `𝒫(k)`
  injects into `k⁺`.
- `ZFC.GCH_of_cardinals` reduces GCH to infinite cardinals.
- `ZFC.GCH_of_powerset_bound` reduces GCH to bounds on the power sets of infinite cardinals.
- `ZFC.CH_iff_aleph`: CH holds exactly when `ℵ_1` is equinumerous with the power set of ω.
- `ZFC.GCH_iff_aleph`: GCH holds exactly when every `ℵ_{i+1}` is equinumerous with the power
  set of `ℵ_i`.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

fol_theorem continuumHypothesisAt_of_powerset_bound : ZFC ⊢
    ∀ k s, successorCardinal(k, s) →
      (∀ p, powerset k p → injectsInto(p, s)) → continuumHypothesisAt(k) := by
  pintro k s next bound
  pexact ZF.continuumHypothesisAt_of_powerset_bound(k, s)[exists_cardinal_equinumerous, next,
      bound]

/-- It suffices to prove GCH at every infinite initial ordinal. -/
fol_theorem GCH_of_cardinals : ZFC ⊢
    (∀ k, cardinal(k) → infinite(k) → continuumHypothesisAt(k)) → GCH := by
  pintro gap
  papply ZF.GCH_of_cardinals
  · pintro a infinite
    pexact exists_cardinal_equinumerous(a)
  · pexact gap

/-- A bound on the size of each infinite cardinal's power set by its successor implies GCH
in ZFC. -/
fol_theorem GCH_of_powerset_bound : ZFC ⊢
    (∀ k s p, infinite(k) → successorCardinal(k, s) → powerset k p →
      injectsInto(p, s)) → GCH := by
  pintro powerBound
  papply GCH_of_cardinals
  pintro k ck ik
  pcases exists_successorCardinal(k)[ck] with ⟨s, hs⟩
  papply continuumHypothesisAt_of_powerset_bound(k, s)[hs]
  pintro p hp
  pexact powerBound(k, s, p)[ik, hs, hp]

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

end ZFC

end FOL

end
