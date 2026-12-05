module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.CH.Aleph
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Choice

/-!
# The continuum hypotheses and the aleph function in ZFC

`aleph(i, k)` says that `k` is `ℵ_i`. In ZFC both hypotheses are equivalent to their
formulations with alephs.
- `CH_iff_aleph`: CH holds exactly when `ℵ_1` is equinumerous with the power set of ω.
- `GCH_iff_aleph`: GCH holds exactly when every `ℵ_{i+1}` is equinumerous with the power set
  of `ℵ_i`.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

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
