module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Condensation
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.LevelBounds
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.CH

/-!
# The continuum hypothesis in the constructible universe

- `ZFC.GCH_of_level_bounds` reduces GCH to constructible-level membership and size bounds at
  successor cardinals.
- `ZFL.subset_mem_successor_cardinal_level` places each subset of κ in the level at κ⁺.
- `ZFL.GCH` and `ZFL.CH` prove the generalized continuum hypothesis and continuum hypothesis
  in `ZF + V = L`.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

/-- If every subset of an infinite cardinal k belongs to L at the successor cardinal,
and that level injects into the successor cardinal, then GCH holds. -/
fol_theorem GCH_of_level_bounds : ZFC ⊢
    (∀ k s a x, infinite(k) → successorCardinal(k, s) → constructibleLevel(s, a) →
      subset(x, k) → x ∈ a) →
    (∀ k s a, infinite(k) → successorCardinal(k, s) → constructibleLevel(s, a) →
      injectsInto(a, s)) → GCH := by
  pintro contains levelBound
  papply ZFC.GCH_of_powerset_bound
  pintro k s p inf next power
  phave os : ordinal(s)
  · pcases next with ⟨_, ⟨o, _⟩, _, _⟩
    pexact o
  phave level : ∃ a, constructibleLevel(s, a)
  · papply ZF.exists_level[s]
    pexact os
  pcases level with ⟨a, ha⟩
  papply ZF.injectsInto_trans[p, a, s]
  · papply ZF.injectsInto_of_subset[p, a]
    pintro x hx
    papply contains[k, s, a, x]
    · pexact inf
    · pexact next
    · pexact ha
    · papply power[x]
      pexact hx
  · papply levelBound[k, s, a]
    · pexact inf
    · pexact next
    · pexact ha

end ZFC

namespace ZFL

open SetTheory

/-- Every subset of an infinite cardinal κ belongs to the constructible level at κ⁺. -/
fol_theorem subset_mem_successor_cardinal_level : ZFL ⊢ ∀ k s a x,
    infinite(k) → successorCardinal(k, s) → constructibleLevel(s, a) →
    subset(x, k) → x ∈ a := by
  pintro k s a x inf next level xk
  phave hull : ∃ h, x ∈ h ∧ subset(k, h) ∧ injectsInto(h, k) ∧
      condensationStageClosed(h) ∧ condensationSuccessorClosed(h)
  · papply exists_condensation_hull[k, x]
    · pcases next with ⟨ck, _⟩
      pexact ck
    · pexact inf
  pcases hull with ⟨h, xh, kh, small, stages, definitions⟩
  phave collapse : ∃ f m, collapseRecursion(h, h, f) ∧ transitive(m) ∧
      (∀ b, b ∈ m ↔ ∃ y, y ∈ h ∧ valueAt(f, y, b)) ∧
      (∀ y, y ∈ h → ∀ z b, z ∈ h → valueAt(f, y, b) → valueAt(f, z, b) → y = z) ∧
      ∀ y z b c, y ∈ h → z ∈ h → valueAt(f, y, b) → valueAt(f, z, c) → (y ∈ z ↔ b ∈ c)
  · papply ZF.mostowski_collapse[h]
    pcases stages with ⟨_, _, _, _, _, ext⟩
    pexact ext
  pcases collapse with ⟨f, m, rec, _, range, inj, _⟩
  phave condensed : ∃ d, constructibleLevel(d, m) ∧ subset(d, m)
  · papply ZF.exists_constructibleLevel_of_collapse[h, f, m]
    · pexact stages
    · pexact definitions
    · pexact rec
    · pexact range
  pcases condensed with ⟨d, lm, dm⟩
  papply ZF.subset_mem_successor_level_of_small_collapse[k, s, a, x, h, f, m, d]
  · pexact next
  · pexact level
  · pexact xh
  · pexact xk
  · pexact kh
  · pexact small
  · pexact rec
  · pexact range
  · pexact inj
  · pexact lm
  · pexact dm

/-- In ZF with V = L, every infinite set satisfies the generalized continuum hypothesis. -/
fol_theorem GCH : ZFL ⊢ SetTheory.GCH := by
  papply ZFC.GCH_of_level_bounds
  · pexact subset_mem_successor_cardinal_level
  · pintro k s a inf next level
    pcases next with ⟨ck, cs, ks, _⟩
    pcases cs with ⟨os, initial⟩
    papply ZFC.level_injectsInto_infinite_index[s, a]
    · pexact os
    · pintro finite
      pcases finite with ⟨n, fn, ns⟩
      phave cases : n ∈ s ∨ n = s ∨ s ∈ n
      · papply ZF.ordinal_trichotomy[n, s]
        · pcases fn with ⟨on, _⟩
          pexact on
        · pexact os
      pcases cases with before | same | after
      · papply initial[n]
        · pexact before
        · pexact ns
      · papply inf
        pexists k
        pconstructor
        · papply ZF.finiteOrdinal_of_mem[s, k]
          · prw [← same]
            pexact fn
          · pexact ks
        · pexact ZF.equinumerous_refl[k]
      · papply inf
        pexists k
        pconstructor
        · papply ZF.finiteOrdinal_of_mem[s, k]
          · papply ZF.finiteOrdinal_of_mem[n, s]
            · pexact fn
            · pexact after
          · pexact ks
        · pexact ZF.equinumerous_refl[k]
    · pexact level

/-- In ZF with V = L, the continuum hypothesis holds at ω. -/
fol_theorem CH : ZFL ⊢ SetTheory.CH := by
  papply ZF.CH_of_GCH
  pexact GCH

end ZFL

end FOL

end
