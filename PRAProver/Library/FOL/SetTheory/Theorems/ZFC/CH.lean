module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.CH
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Choice

/-!
# The continuum hypothesis in ZFC

- `ZFC.continuumHypothesisAt_of_powerset_bound` derives `continuumHypothesisAt(k)` when `𝒫(k)`
  injects into `k⁺`.
- `ZFC.GCH_of_cardinals` reduces GCH to infinite cardinals.
- `ZFC.GCH_of_powerset_bound` reduces GCH to bounds on the power sets of infinite cardinals.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

fol_theorem continuumHypothesisAt_of_powerset_bound : ZFC ⊢
    ∀ k s, successorCardinal(k, s) →
      (∀ p, powerset(k, p) → injectsInto(p, s)) → continuumHypothesisAt(k) := by
  pintro k s next bound
  papply ZF.continuumHypothesisAt_of_powerset_bound[k, s]
  · pexact exists_cardinal_equinumerous
  · pexact next
  · pexact bound

/-- It suffices to prove GCH at every infinite initial ordinal. -/
fol_theorem GCH_of_cardinals : ZFC ⊢
    (∀ k, cardinal(k) → infinite(k) → continuumHypothesisAt(k)) → GCH := by
  pintro gap
  papply ZF.GCH_of_cardinals
  · pintro a infinite
    pexact exists_cardinal_equinumerous[a]
  · pexact gap

/-- A bound on the size of each infinite cardinal's power set by its successor implies GCH
in ZFC. -/
fol_theorem GCH_of_powerset_bound : ZFC ⊢
    (∀ k s p, infinite(k) → successorCardinal(k, s) → powerset(k, p) →
      injectsInto(p, s)) → GCH := by
  pintro powerBound
  papply GCH_of_cardinals
  pintro k ck ik
  phave next : ∃ s, successorCardinal(k, s)
  · papply exists_successorCardinal[k]
    pexact ck
  pcases next with ⟨s, hs⟩
  papply continuumHypothesisAt_of_powerset_bound[k, s]
  · pexact hs
  · pintro p hp
    papply powerBound[k, s, p]
    · pexact ik
    · pexact hs
    · pexact hp

end ZFC

end FOL

end
