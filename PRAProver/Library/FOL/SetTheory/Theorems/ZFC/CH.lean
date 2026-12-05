module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.CH
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Choice

/-!
# The continuum hypothesis in ZFC

- `ZFC.GCH_of_continuumHypothesisAt_cardinal` reduces GCH to infinite cardinals.
- `ZFC.GCH_of_powerset_bound` reduces GCH to bounds on the power sets of infinite cardinals.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

/-- It suffices to prove GCH at every infinite initial ordinal. -/
fol_theorem GCH_of_continuumHypothesisAt_cardinal : ZFC ⊢
    (∀ k, cardinal(k) → infinite(k) → continuumHypothesisAt(k)) → GCH := by
  pintro gap
  papply ZF.GCH_of_continuumHypothesisAt_cardinal
  · pintro a infinite
    pexact exists_cardinal_equinumerous(a)
  · pexact gap

/-- A bound on the size of each infinite cardinal's power set by its successor implies GCH
in ZFC. -/
fol_theorem GCH_of_powerset_bound : ZFC ⊢
    (∀ k s p, infinite(k) → successorCardinal(k, s) → powerset k p →
      injectsInto(p, s)) → GCH := by
  pintro powerBound
  papply GCH_of_continuumHypothesisAt_cardinal
  pintro k ck ik
  pcases ZF.exists_successorCardinal(k)[ck] with ⟨s, hs⟩
  papply ZF.continuumHypothesisAt_of_powerset_bound(k, s)[hs]
  pintro p hp
  pexact powerBound(k, s, p)[ik, hs, hp]

end ZFC

end FOL

end
