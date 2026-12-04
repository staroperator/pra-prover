module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal

/-!
# A diagonal comparison for power sets

- `exists_row_disjoint_from_image` finds a whole row of an injection on pairs of subsets
  whose values lie outside the image of a function on the base set.
- `powerset_injectsInto_of_cover` uses that row when two images cover the target.
-/

pra

namespace FOL

namespace SetTheory

fol_def valueAtPair over SetTheory : formula of 4 := fun f x y z =>
  ∃ k, (orderedPair x y k) ∧ (valueAt f k z)

end SetTheory

namespace ZF

open SetTheory

fol_theorem exists_valueAtPair : ZF ⊢ ∀ a b c d f x y, cartesianProduct(a, b, c) →
    injectiveGraph(f, c, d) → x ∈ a → y ∈ b → ∃ z, z ∈ d ∧ valueAtPair(f, x, y, z) := by
  pintro a b c d f x y product embedding hx hy
  pcases embedding with ⟨graph, into, _⟩
  pcases graph with ⟨_, total⟩
  pcases orderedPair_exists[x, y] with ⟨k, pair⟩
  phave kc : k ∈ c
  · papply product[k]
    pexists x
    pexists y
    pconstructor
    · pexact hx
    · pconstructor
      · pexact hy
      · pexact pair
  phave value : ∃ z, (valueAt f k z) ∧ ∀ t, (valueAt f k t) → t = z
  · papply total[k]
    pexact kc
  pcases value with ⟨z, kz, _⟩
  pexists z
  pconstructor
  · papply into[k, z]
    · pexact kc
    · pexact kz
  · pexists k
    pconstructor
    · pexact pair
    · pexact kz

fol_theorem valueAtPair_unique : ZF ⊢ ∀ f c x y s t, (functionOn f c) →
    valueAtPair(f, x, y, s) → valueAtPair(f, x, y, t) → s = t := by
  pintro f c x y s t graph first second
  pcases first with ⟨k, pk, ks⟩
  pcases second with ⟨l, pl, lt⟩
  phave eq : l = k
  · papply orderedPair_unique[x, y, l, k]
    · pexact pl
    · pexact pk
  prw [eq] at lt
  papply valueAt_unique[f, c, k, s, t]
  · pexact graph
  · papply mem_of_valueAt[f, c, k, s]
    · pexact graph
    · pexact ks
  · pexact ks
  · pexact lt

fol_theorem valueAtPair_inj : ZF ⊢ ∀ f c d x y u v s, injectiveGraph(f, c, d) →
    valueAtPair(f, x, y, s) → valueAtPair(f, u, v, s) → x = u ∧ y = v := by
  pintro f c d x y u v s embedding first second
  pcases embedding with ⟨graph, _, inj⟩
  pcases first with ⟨k, pk, ks⟩
  pcases second with ⟨l, pl, ls⟩
  phave eq : l = k
  · papply inj[l, k, s]
    · papply mem_of_valueAt[f, c, l, s]
      · pexact graph
      · pexact ls
    · papply mem_of_valueAt[f, c, k, s]
      · pexact graph
      · pexact ks
    · pexact ls
    · pexact ks
  prw [eq] at pl
  papply orderedPair_inj[x, y, u, v, k]
  · pexact pk
  · pexact pl

/-! ## Comparing a power set with a covering set -/

fol_theorem exists_row_disjoint_from_image : ZF ⊢ ∀ a p c d f k, (powerset a p) →
    (functionOn f a) → injectiveGraph(k, c, d) → ∃ s, s ∈ p ∧
      ∀ x t y, x ∈ a → valueAtPair(k, s, t, y) → ¬ (valueAt f x y) := by
  pintro a p c d f k power graph embedding
  phave diagonal : ∃ s, (subset s a) ∧
      ∀ x, x ∈ a → ¬ ∃ t y, valueAtPair(k, s, t, y) ∧ (valueAt f x y)
  · papply (exists_subset_omitted (fun x s => ∃ t y, valueAtPair(k, s, t, y) ∧ (valueAt f x y)))[a]
    pintro x u v hx first second
    pcases first with ⟨t, y, kt, fy⟩
    pcases second with ⟨z, b, kz, fb⟩
    phave eq : b = y
    · papply valueAt_unique[f, a, x, b, y]
      · pexact graph
      · pexact hx
      · pexact fb
      · pexact fy
    phave same : u = v ∧ t = z
    · papply valueAtPair_inj[k, c, d, u, t, v, z, y]
      · pexact embedding
      · pexact kt
      · prw [← eq]
        pexact kz
    pcases same with ⟨uv, _⟩
    pexact uv
  pcases diagonal with ⟨s, sub, absent⟩
  pexists s
  pconstructor
  · papply power[s]
    pexact sub
  · pintro x t y hx kt fy
    phave denied : ¬ ∃ v z, valueAtPair(k, s, v, z) ∧ (valueAt f x z)
    · papply absent[x]
      pexact hx
    papply denied
    pexists t
    pexists y
    pconstructor
    · pexact kt
    · pexact fy

/-- Suppose the image of a function on a and the image of an injection on h cover d.
If pairs of subsets of a inject into d, all subsets of a inject into h. -/
fol_theorem powerset_injectsInto_of_cover : ZF ⊢ ∀ a p c d h f g, (powerset a p) →
    cartesianProduct(p, p, c) → (functionOn f a) → injectiveGraph(g, h, d) →
    (∀ y, y ∈ d → (∃ x, x ∈ a ∧ (valueAt f x y)) ∨ (∃ v, v ∈ h ∧ (valueAt g v y))) →
    injectsInto(c, d) → injectsInto(p, h) := by
  pintro a p c d h f g power product graph embedding cover injection
  pcases injection with ⟨k, pairs⟩
  phave row : ∃ s, s ∈ p ∧ ∀ x t y, x ∈ a → valueAtPair(k, s, t, y) → ¬ (valueAt f x y)
  · papply exists_row_disjoint_from_image[a, p, c, d, f, k]
    · pexact power
    · pexact graph
    · pexact pairs
  pcases row with ⟨s, hs, absent⟩
  phave total : ∀ t, t ∈ p → ∃ v, v ∈ h ∧ ∃ y, valueAtPair(k, s, t, y) ∧ (valueAt g v y)
  · pintro t ht
    phave value : ∃ y, y ∈ d ∧ valueAtPair(k, s, t, y)
    · papply exists_valueAtPair[p, p, c, d, k, s, t]
      · pexact product
      · pexact pairs
      · pexact hs
      · pexact ht
    pcases value with ⟨y, hy, ky⟩
    phave cases : (∃ x, x ∈ a ∧ (valueAt f x y)) ∨ (∃ v, v ∈ h ∧ (valueAt g v y))
    · papply cover[y]
      pexact hy
    pcases cases with first | second
    · pcases first with ⟨x, hx, fx⟩
      pexfalso
      papply absent[x, t, y]
      · pexact hx
      · pexact ky
      · pexact fx
    · pcases second with ⟨v, hv, gv⟩
      pexists v
      pconstructor
      · pexact hv
      · pexists y
        pconstructor
        · pexact ky
        · pexact gv
  phave kg : (functionOn k c)
  · pcases pairs with ⟨domain, _⟩
    pexact domain
  pcases embedding with ⟨gg, _, ginj⟩
  papply (injectsInto_of_relation (fun t v => v ∈ h ∧ ∃ y, valueAtPair(k, s, t, y) ∧
    (valueAt g v y)))[p, h]
  · pintro t ht
    phave found : ∃ v, v ∈ h ∧ ∃ y, valueAtPair(k, s, t, y) ∧ (valueAt g v y)
    · papply total[t]
      pexact ht
    pcases found with ⟨v, hv, y, ky, gv⟩
    pexists v
    pconstructor
    · pexact hv
    · pconstructor
      · pconstructor
        · pexact hv
        · pexists y
          pconstructor
          · pexact ky
          · pexact gv
      · pintro u hit
        pcases hit with ⟨hu, z, kz, gu⟩
        phave eq : z = y
        · papply valueAtPair_unique[k, c, s, t, z, y]
          · pexact kg
          · pexact kz
          · pexact ky
        papply ginj[u, v, y]
        · pexact hu
        · pexact hv
        · prw [← eq]
          pexact gu
        · pexact gv
  · pintro t u v ht hu first second
    pcases first with ⟨hv, y, ky, gy⟩
    pcases second with ⟨_, z, kz, gz⟩
    phave eq : y = z
    · papply valueAt_unique[g, h, v, y, z]
      · pexact gg
      · pexact hv
      · pexact gy
      · pexact gz
    phave same : s = s ∧ t = u
    · papply valueAtPair_inj[k, c, d, s, t, s, u, z]
      · pexact pairs
      · prw [← eq]
        pexact ky
      · pexact kz
    pcases same with ⟨_, tu⟩
    pexact tu

end ZF

end FOL

end
