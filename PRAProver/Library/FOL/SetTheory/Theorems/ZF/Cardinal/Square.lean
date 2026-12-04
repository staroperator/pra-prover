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

fol_theorem not_mem_of_subset_self : ZF ⊢ ∀ a t, (subset t a) → a ∉ t := by
  pintro a t sub member
  papply not_mem_self[a]
  papply sub[a]
  pexact member

fol_theorem taggedFamily_untagged : ZF ⊢ ∀ a s u t, (subset t a) →
    (taggedFamily(a, s, u, t) ↔ t ∈ s) := by
  pintro a s u t sub
  pconstructor
  · pintro tag
    pcases tag with member | marked
    · pexact member
    · pcases marked with ⟨v, _, ins⟩
      pexfalso
      papply not_mem_of_subset_self[a, t]
      · pexact sub
      · papply ins[a]
        pright
        prefl
  · pintro member
    pleft
    pexact member

fol_theorem taggedFamily_insert : ZF ⊢ ∀ a p q s u v t, (powerset a p) → (powerset p q) →
    s ∈ q → u ∈ q → v ∈ p → insert(v, a, t) → (taggedFamily(a, s, u, t) ↔ v ∈ u) := by
  pintro a p q s u v t pa pp hs hu hv ins
  pconstructor
  · pintro tag
    pcases tag with member | marked
    · phave sp : (subset s p)
      · papply pp[s]
        pexact hs
      phave tp : t ∈ p
      · papply sp[t]
        pexact member
      pexfalso
      papply not_mem_of_subset_self[a, t]
      · papply pa[t]
        pexact tp
      · papply ins[a]
        pright
        prefl
    · pcases marked with ⟨b, bu, other⟩
      phave up : (subset u p)
      · papply pp[u]
        pexact hu
      phave bp : b ∈ p
      · papply up[b]
        pexact bu
      phave eq : v = b
      · papply insert_inj_of_not_mem[v, b, a, t]
        · papply not_mem_of_subset_self[a, v]
          papply pa[v]
          pexact hv
        · papply not_mem_of_subset_self[a, b]
          papply pa[b]
          pexact bp
        · pexact ins
        · pexact other
      prw [eq]
      pexact bu
  · pintro vu
    pright
    pexists v
    pconstructor
    · pexact vu
    · pexact ins

/-- Adjoining one marker to the base suffices to encode a pair of families of subsets. -/
fol_theorem square_injectsInto_double_powerset_successor : ZF ⊢ ∀ a b p q r t c,
    (successor a b) → (powerset a p) → (powerset p q) → (powerset b r) →
    (powerset r t) → cartesianProduct(q, q, c) → injectsInto(c, t) := by
  pintro a b p q r t c succ pa pp pb pr product
  papply (product_injectsInto_powerset_of_separates
    (fun s u v => taggedFamily(a, s, u, v)))[q, q, c, r, t]
  · pexact product
  · pexact pr
  · pintro s u h k hs hu hh hk agree
    pconstructor
    · papply eq_of_mem_powerset[p, q, s, h]
      · pexact pp
      · pexact hs
      · pexact hh
      · pintro v vp
        phave sub : (subset v a)
        · papply pa[v]
          pexact vp
        phave vr : v ∈ r
        · papply pb[v]
          pintro z hz
          papply succ[z]
          pleft
          papply sub[z]
          pexact hz
        phave iff : taggedFamily(a, s, u, v) ↔ taggedFamily(a, h, k, v)
        · papply agree[v]
          pexact vr
        phave left : taggedFamily(a, s, u, v) ↔ v ∈ s
        · papply taggedFamily_untagged[a, s, u, v]
          pexact sub
        phave right : taggedFamily(a, h, k, v) ↔ v ∈ h
        · papply taggedFamily_untagged[a, h, k, v]
          pexact sub
        pconstructor
        · pintro member
          papply right
          papply iff
          papply left
          pexact member
        · pintro member
          papply left
          papply iff
          papply right
          pexact member
    · papply eq_of_mem_powerset[p, q, u, k]
      · pexact pp
      · pexact hu
      · pexact hk
      · pintro v vp
        phave sub : (subset v a)
        · papply pa[v]
          pexact vp
        pcases insert_exists[v, a] with ⟨z, ins⟩
        phave zr : z ∈ r
        · papply pb[z]
          pintro x hx
          papply succ[x]
          phave cases : x ∈ v ∨ x = a
          · papply ins[x]
            pexact hx
          pcases cases with xv | eq
          · pleft
            papply sub[x]
            pexact xv
          · pright
            pexact eq
        phave iff : taggedFamily(a, s, u, z) ↔ taggedFamily(a, h, k, z)
        · papply agree[z]
          pexact zr
        phave left : taggedFamily(a, s, u, z) ↔ v ∈ u
        · papply taggedFamily_insert[a, p, q, s, u, v, z]
          · pexact pa
          · pexact pp
          · pexact hs
          · pexact hu
          · pexact vp
          · pexact ins
        phave right : taggedFamily(a, h, k, z) ↔ v ∈ k
        · papply taggedFamily_insert[a, p, q, h, k, v, z]
          · pexact pa
          · pexact pp
          · pexact hh
          · pexact hk
          · pexact vp
          · pexact ins
        pconstructor
        · pintro member
          papply right
          papply iff
          papply left
          pexact member
        · pintro member
          papply left
          papply iff
          papply right
          pexact member

/-- The square of the double power set injects into the double power set whenever ω is
a subset of the base. -/
fol_theorem double_powerset_square_injectsInto : ZF ⊢ ∀ a w p q c, omega(w) →
    (subset w a) → (powerset a p) → (powerset p q) → cartesianProduct(q, q, c) →
    injectsInto(c, q) := by
  pintro a w p q c hw sub pa pp product
  pcases successor_exists[a] with ⟨b, succ⟩
  pcases ZF.powerSet[b] with ⟨r, pb⟩
  pcases ZF.powerSet[r] with ⟨t, pr⟩
  papply injectsInto_trans[c, t, q]
  · papply square_injectsInto_double_powerset_successor[a, b, p, q, r, t, c]
    · pexact succ
    · pexact pa
    · pexact pp
    · pexact pb
    · pexact pr
    · pexact product
  · papply powerset_injectsInto_of_injectsInto[r, p, t, q]
    · pexact pr
    · pexact pp
    · papply powerset_injectsInto_of_injectsInto[b, a, r, p]
      · pexact pb
      · pexact pa
      · papply successor_injectsInto_of_omega_subset[w, a, b]
        · pexact hw
        · pexact sub
        · pexact succ

end ZF

end FOL

end
