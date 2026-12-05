module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Powerset
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Union

/-!
# Coding pairs of families of subsets

Code a pair of families by adjoining one new element to each member of the second family and
taking the union with the first. If the underlying set contains ω, it absorbs the new element
by shifting the finite ordinals. This gives a square bound for its double power set in ZF.
-/

pra

namespace FOL

namespace SetTheory

fol_def taggedFamily over SetTheory : formula of 4 := fun a s u t =>
  t ∈ s ∨ ∃ v, v ∈ u ∧ insert(v, a, t)

end SetTheory

namespace ZF

open SetTheory

fol_theorem not_mem_of_subset_self : ZF ⊢ ∀ a t, subset t a → a ∉ t := by
  pintro a t sub member
  pexact not_mem_self(a)[sub(a)[member]]

fol_theorem taggedFamily_untagged : ZF ⊢ ∀ a s u t, subset t a →
    (taggedFamily(a, s, u, t) ↔ t ∈ s) := by
  pintro a s u t sub
  pconstructor
  · pintro (member | ⟨v, _, ins⟩)
    · pexact member
    · pexact false_elim[not_mem_of_subset_self(a, t)[sub, and_right[ins(a), or_right[rfl]]]]
  · pintro member
    pexact or_left[member]

fol_theorem taggedFamily_insert : ZF ⊢ ∀ a p q s u v t, powerset a p → powerset p q →
    s ∈ q → u ∈ q → v ∈ p → insert(v, a, t) → (taggedFamily(a, s, u, t) ↔ v ∈ u) := by
  pintro a p q s u v t pa pp hs hu hv ins
  pconstructor
  · pintro (member | ⟨b, bu, other⟩)
    · phave tp : t ∈ p := and_left[pp(s), hs](t)[member]
      pexact false_elim[not_mem_of_subset_self(a, t)[and_left[pa(t), tp], and_right[ins(a),
          or_right[rfl]]]]
    · phave bp : b ∈ p := and_left[pp(u), hu](b)[bu]
      phave av := not_mem_of_subset_self(a, v)[and_left[pa(v), hv]]
      phave ab := not_mem_of_subset_self(a, b)[and_left[pa(b), bp]]
      phave eq : v = b := insert_inj_of_not_mem(v, b, a, t)[av, ab, ins, other]
      prw [eq]
      pexact bu
  · pintro vu
    pexact or_right[⟨v, vu, ins⟩]

/-- Adjoining one marker to the base suffices to encode a pair of families of subsets. -/
fol_theorem square_injectsInto_double_powerset_successor : ZF ⊢ ∀ a b p q r t c,
    successor a b → powerset a p → powerset p q → powerset b r →
    powerset r t → cartesianProduct(q, q, c) → injectsInto(c, t) := by
  pintro a b p q r t c succ pa pp pb pr product
  papply (product_injectsInto_powerset_of_separates
    (fun s u v => taggedFamily(a, s, u, v)))(q, q, c, r, t)[product, pr]
  pintro s u h k hs hu hh hk agree
  pconstructor
  · papply eq_of_mem_powerset(p, q, s, h)[pp, hs, hh]
    pintro v vp
    phave sub : subset v a := and_left[pa(v), vp]
    phave vr : v ∈ r
    · papply pb(v)
      pintro z hz
      pexact and_right[succ(z), or_left[sub(z)[hz]]]
    phave iff : taggedFamily(a, s, u, v) ↔ taggedFamily(a, h, k, v) := agree(v)[vr]
    phave left : taggedFamily(a, s, u, v) ↔ v ∈ s := taggedFamily_untagged(a, s, u, v)[sub]
    phave right : taggedFamily(a, h, k, v) ↔ v ∈ h := taggedFamily_untagged(a, h, k, v)[sub]
    pconstructor
    · pintro member
      pexact and_left[right, and_left[iff, and_right[left, member]]]
    · pintro member
      pexact and_left[left, and_right[iff, and_right[right, member]]]
  · papply eq_of_mem_powerset(p, q, u, k)[pp, hu, hk]
    pintro v vp
    phave sub : subset v a := and_left[pa(v), vp]
    pcases insert_exists(v, a) with ⟨z, ins⟩
    phave zr : z ∈ r
    · papply pb(z)
      pintro x hx
      papply succ(x)
      pcases and_left[ins(x), hx] with xv | eq
      · pexact or_left[sub(x)[xv]]
      · pexact or_right[eq]
    phave iff : taggedFamily(a, s, u, z) ↔ taggedFamily(a, h, k, z) := agree(z)[zr]
    phave left : taggedFamily(a, s, u, z) ↔ v ∈ u :=
        taggedFamily_insert(a, p, q, s, u, v, z)[pa, pp, hs, hu, vp, ins]
    phave right : taggedFamily(a, h, k, z) ↔ v ∈ k :=
        taggedFamily_insert(a, p, q, h, k, v, z)[pa, pp, hh, hk, vp, ins]
    pconstructor
    · pintro member
      pexact and_left[right, and_left[iff, and_right[left, member]]]
    · pintro member
      pexact and_left[left, and_right[iff, and_right[right, member]]]

/-- The square of the double power set injects into the double power set whenever ω is
a subset of the base. -/
fol_theorem double_powerset_square_injectsInto : ZF ⊢ ∀ a w p q c, omega(w) →
    subset w a → powerset a p → powerset p q → cartesianProduct(q, q, c) →
    injectsInto(c, q) := by
  pintro a w p q c hw sub pa pp product
  pcases successor_exists(a) with ⟨b, succ⟩
  pcases ZF.powerSet(b) with ⟨r, pb⟩
  pcases ZF.powerSet(r) with ⟨t, pr⟩
  papply injectsInto_trans(c, t, q)
  · pexact square_injectsInto_double_powerset_successor(..)[succ, pa, pp, pb, pr, product]
  · phave ba := successor_injectsInto_of_omega_subset(w, a, b)[hw, sub, succ]
    pexact powerset_injectsInto_of_injectsInto(r, p, t, q)[pr, pp,
        powerset_injectsInto_of_injectsInto(b, a, r, p)[pb, pa, ba]]

end ZF

end FOL

end
