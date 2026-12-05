module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal

/-!
# A diagonal comparison for power sets

The main theorem, `powerset_injectsInto_of_cover`, compares the power set of `a` with a set
`h`. Suppose the image of a function on `a` and the image of an injection on `h` together cover
a set `d`. If the pairs of subsets of `a` inject into `d`, then all subsets of `a` inject into
`h`. The proof uses a diagonal argument to find a subset `s` of `a` such that every pair with
first entry `s` is sent outside the image of the function on `a`.
-/

pra

namespace FOL

namespace SetTheory

fol_def valueAtPair over SetTheory : formula of 4 := fun f x y z =>
  ∃ k, orderedPair x y k ∧ valueAt f k z

end SetTheory

namespace ZF

open SetTheory

fol_theorem exists_valueAtPair : ZF ⊢ ∀ a b c d f x y, cartesianProduct(a, b, c) →
    injectiveGraph(f, c, d) → x ∈ a → y ∈ b → ∃ z, z ∈ d ∧ valueAtPair(f, x, y, z) := by
  pintro a b c d f x y product ⟨⟨_, total⟩, into, _⟩ hx hy
  pcases orderedPair_exists(x, y) with ⟨k, pair⟩
  phave kc : k ∈ c := and_right[product(k), ⟨x, y, hx, hy, pair⟩]
  pcases total(k)[kc] with ⟨z, kz, _⟩
  pexact ⟨z, into(k, z)[kc, kz], ⟨k, pair, kz⟩⟩

fol_theorem valueAtPair_unique : ZF ⊢ ∀ f c x y s t, functionOn f c →
    valueAtPair(f, x, y, s) → valueAtPair(f, x, y, t) → s = t := by
  pintro f c x y s t graph ⟨k, pk, ks⟩ ⟨l, pl, lt⟩
  phave eq : l = k := orderedPair_unique(x, y, l, k)[pl, pk]
  prw [eq] at lt
  pexact valueAt_unique(f, c, k, s, t)[graph, mem_of_valueAt(f, c, k, s)[graph, ks], ks, lt]

fol_theorem valueAtPair_inj : ZF ⊢ ∀ f c d x y u v s, injectiveGraph(f, c, d) →
    valueAtPair(f, x, y, s) → valueAtPair(f, u, v, s) → x = u ∧ y = v := by
  pintro f c d x y u v s ⟨graph, _, inj⟩ ⟨k, pk, ks⟩ ⟨l, pl, ls⟩
  phave eq : l = k := inj(l, k, s)[mem_of_valueAt(f, c, l, s)[graph, ls],
      mem_of_valueAt(f, c, k, s)[graph, ks], ls, ks]
  prw [eq] at pl
  pexact orderedPair_inj(x, y, u, v, k)[pk, pl]

/-!
## Comparing a power set with a covering set
`exists_row_disjoint_from_image` finds a whole row of an injection on pairs of subsets whose
values lie outside the image of a function on the base set.
-/

fol_theorem exists_row_disjoint_from_image : ZF ⊢ ∀ a p c d f k, powerset a p →
    functionOn f a → injectiveGraph(k, c, d) → ∃ s, s ∈ p ∧
      ∀ x t y, x ∈ a → valueAtPair(k, s, t, y) → ¬ valueAt f x y := by
  pintro a p c d f k power graph embedding
  phave diagonal : ∃ s, subset s a ∧
      ∀ x, x ∈ a → ¬ ∃ t y, valueAtPair(k, s, t, y) ∧ valueAt f x y
  · papply (exists_subset_omitted (fun x s => ∃ t y, valueAtPair(k, s, t, y) ∧ valueAt f x y))(a)
    pintro x u v hx ⟨t, y, kt, fy⟩ ⟨z, b, kz, fb⟩
    phave eq : b = y := valueAt_unique(f, a, x, b, y)[graph, hx, fb, fy]
    prw [eq] at kz
    pexact and_left[valueAtPair_inj(k, c, d, u, t, v, z, y)[embedding, kt, kz]]
  pcases diagonal with ⟨s, sub, absent⟩
  pexists s
  pconstructor
  · pexact and_right[power(s), sub]
  · pintro x t y hx kt fy
    pexact absent(x)[hx, ⟨t, y, kt, fy⟩]

/-- Suppose the image of a function on a and the image of an injection on h cover d.
If pairs of subsets of a inject into d, all subsets of a inject into h. -/
fol_theorem powerset_injectsInto_of_cover : ZF ⊢ ∀ a p c d h f g, powerset a p →
    cartesianProduct(p, p, c) → functionOn f a → injectiveGraph(g, h, d) →
    (∀ y, y ∈ d → (∃ x, x ∈ a ∧ valueAt f x y) ∨ (∃ v, v ∈ h ∧ valueAt g v y)) →
    injectsInto(c, d) → injectsInto(p, h) := by
  pintro a p c d h f g power product graph embedding cover ⟨k, pairs⟩
  pcases exists_row_disjoint_from_image(..)[power, graph, pairs] with ⟨s, hs, absent⟩
  phave total : ∀ t, t ∈ p → ∃ v, v ∈ h ∧ ∃ y, valueAtPair(k, s, t, y) ∧ valueAt g v y
  · pintro t ht
    pcases exists_valueAtPair(p, p, c, d, k, s, t)[product, pairs, hs, ht] with ⟨y, hy, ky⟩
    pcases cover(y)[hy] with ⟨x, hx, fx⟩ | ⟨v, hv, gv⟩
    · pexact false_elim[absent(x, t, y)[hx, ky, fx]]
    · pexact ⟨v, hv, y, ky, gv⟩
  phave kg : functionOn k c := and_left[pairs]
  pcases embedding with ⟨gg, _, ginj⟩
  papply (injectsInto_of_relation (fun t v => v ∈ h ∧ ∃ y, valueAtPair(k, s, t, y) ∧
    valueAt g v y))(p, h)
  · pintro t ht
    pcases total(t)[ht] with ⟨v, hv, y, ky, gv⟩
    pexists v
    pconstructor
    · pexact hv
    pconstructor
    · pexact ⟨hv, y, ky, gv⟩
    pintro u ⟨hu, z, kz, gu⟩
    phave eq : z = y := valueAtPair_unique(k, c, s, t, z, y)[kg, kz, ky]
    prw [eq] at gu
    pexact ginj(u, v, y)[hu, hv, gu, gv]
  · pintro t u v ht hu ⟨hv, y, ky, gy⟩ ⟨_, z, kz, gz⟩
    phave eq : y = z := valueAt_unique(g, h, v, y, z)[gg, hv, gy, gz]
    prw [eq] at ky
    pexact and_right[valueAtPair_inj(k, c, d, s, t, s, u, z)[pairs, ky, kz]]

end ZF

end FOL

end
