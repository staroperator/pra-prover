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
    (∀ k s a x, infinite(k) → successorCardinal(k, s) → constructibleLevel s a →
      subset x k → x ∈ a) →
    (∀ k s a, infinite(k) → successorCardinal(k, s) → constructibleLevel s a →
      injectsInto(a, s)) → GCH := by
  pintro contains levelBound
  papply ZFC.GCH_of_powerset_bound
  pintro k s p inf next power
  phave os : ordinal s := and_left[and_left[and_right[next]]]
  pcases ZF.exists_level(s)[os] with ⟨a, ha⟩
  papply ZF.injectsInto_trans(p, a, s)
  · papply ZF.injectsInto_of_subset(p, a)
    pintro x hx
    pexact contains(k, s, a, x)[inf, next, ha, and_left[power(x), hx]]
  · pexact levelBound(k, s, a)[inf, next, ha]

end ZFC

namespace ZFL

open SetTheory

/-- Every subset of an infinite cardinal κ belongs to the constructible level at κ⁺. -/
fol_theorem subset_mem_successor_cardinal_level : ZFL ⊢ ∀ k s a x,
    infinite(k) → successorCardinal(k, s) → constructibleLevel s a →
    subset x k → x ∈ a := by
  pintro k s a x inf next level xk
  pcases exists_condensation_hull(k, x)[and_left[next], inf]
      with ⟨h, xh, kh, small, stages, definitions⟩
  phave extensional : ∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y
  · pcases stages with ⟨_, _, _, _, _, ext⟩
    pexact ext
  pcases ZF.mostowski_collapse(h)[extensional] with ⟨f, m, rec, _, range, inj, _⟩
  phave condensed : ∃ d, constructibleLevel d m ∧ subset d m :=
      ZF.exists_constructibleLevel_of_collapse(h, f, m)[stages, definitions, rec, range]
  pcases condensed with ⟨d, lm, dm⟩
  pexact ZF.subset_mem_successor_level_of_small_collapse(k, s, a, x, h, f, m, d)[next, level, xh,
      xk, kh, small, rec, range, inj, lm, dm]

/-- In ZF with V = L, every infinite set satisfies the generalized continuum hypothesis. -/
fol_theorem GCH : ZFL ⊢ SetTheory.GCH := by
  papply ZFC.GCH_of_level_bounds[subset_mem_successor_cardinal_level]
  pintro k s a inf next level
  pcases next with ⟨ck, ⟨os, initial⟩, ks, _⟩
  papply ZFC.level_injectsInto_infinite_index(s, a)[os]
  · pintro ⟨n, fn, ns⟩
    pcases ZF.ordinal_trichotomy(n, s)[and_left[fn], os] with before | same | after
    · pexact initial(n)[before, ns]
    · prw [same] at fn
      pexact inf[⟨k, ZF.finiteOrdinal_of_mem(s, k)[fn, ks], ZF.equinumerous_refl(k)⟩]
    · phave fs := ZF.finiteOrdinal_of_mem(n, s)[fn, after]
      pexact inf[⟨k, ZF.finiteOrdinal_of_mem(s, k)[fs, ks], ZF.equinumerous_refl(k)⟩]
  · pexact level

/-- In ZF with V = L, the continuum hypothesis holds at ω. -/
fol_theorem CH : ZFL ⊢ SetTheory.CH := by
  pexact ZF.CH_of_GCH[GCH]

end ZFL

end FOL

end
