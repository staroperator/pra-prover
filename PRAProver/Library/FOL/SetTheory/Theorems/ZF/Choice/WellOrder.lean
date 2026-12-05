module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Relation

/-!
# The well-ordering theorem is equivalent to the axiom of choice in ZF

- `exists_wellOrder_of_equinumerous_ordinal` well-orders a set that is in bijection with an
  ordinal. One member is below or equal to another when its index in the bijection is smaller
  or equal, and the least member of a nonempty subset has the least index occurring in it.
- `AC_iff_wellOrderingTheorem` proves in `ZF` that the axiom of choice is equivalent to the
  well-ordering theorem.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- A bijection from an ordinal `d` onto `a` orders `a` by comparing indices, and this order
is a well-order. -/
fol_theorem exists_wellOrder_of_equinumerous_ordinal : ZF ⊢ ∀ a d, ordinal d →
    equinumerous(d, a) → ∃ r, wellOrder(r, a) := by
  pintro a d od ⟨e, graph, _, onto⟩
  pcases exists_cartesianProduct(a, a) with ⟨c, product⟩
  pcases (exists_subrelation (fun x y => ∃ i j, valueAt e i x ∧ valueAt e j y ∧
      (i ∈ j ∨ i = j)))(a, a, c)[product] with ⟨r, _, rel⟩
  phave indexUnique : ∀ i j x, x ∈ a → valueAt e i x → valueAt e j x → i = j
  · pintro i j x hx ei ej
    pcases onto(x)[hx] with ⟨k, _, _, only⟩
    phave ik := only(i)[mem_of_valueAt(..)[graph, ei], ei]
    phave jk := only(j)[mem_of_valueAt(..)[graph, ej], ej]
    prw [ik, jk]
  pexists r
  pconstructor
  · pconstructor
    · pintro x hx
      pcases onto(x)[hx] with ⟨k, _, ek, _⟩
      pexact and_right[rel(x, x), ⟨hx, hx, k, k, ek, ek, or_right[rfl]⟩]
    · pconstructor
      · pintro x y hx hy xy yx
        pcases and_left[rel(x, y), xy] with ⟨_, _, i, j, ei, ej, le⟩
        pcases and_left[rel(y, x), yx] with ⟨_, _, k, l, ek, el, ge⟩
        prw [indexUnique(k, j, y)[hy, ek, ej], indexUnique(l, i, x)[hx, el, ei]] at ge
        phave hi := mem_of_valueAt(..)[graph, ei]
        pcases le with lt | eq
        · pcases ge with gt | back
          · pexact false_elim[mem_asymm(i, j)[lt, gt]]
          · prw [back] at ej
            pexact valueAt_unique(e, d, i, x, y)[graph, hi, ei, ej]
        · prw [← eq] at ej
          pexact valueAt_unique(e, d, i, x, y)[graph, hi, ei, ej]
      · pintro x y z hx hy hz xy yz
        pcases and_left[rel(x, y), xy] with ⟨_, _, i, j, ei, ej, le⟩
        pcases and_left[rel(y, z), yz] with ⟨_, _, k, l, ek, el, next⟩
        prw [indexUnique(k, j, y)[hy, ek, ej]] at next
        phave il : i ∈ l ∨ i = l
        · pcases le with lt | eq
          · pcases next with lt2 | eq2
            · phave ol := ordinal_of_mem(d, l)[od, mem_of_valueAt(..)[graph, el]]
              pexact or_left[mem_of_mem_of_ordinal(l, j, i)[ol, lt2, lt]]
            · prw [← eq2]
              pexact or_left[lt]
          · prw [← eq] at next
            pexact next
        pexact and_right[rel(x, z), ⟨hx, hz, i, l, ei, el, il⟩]
  · pintro b sub ⟨t, tb⟩
    pcases onto(t)[sub(t)[tb]] with ⟨k, kd, ek, _⟩
    phave ok := ordinal_of_mem(d, k)[od, kd]
    pcases (exists_least_ordinal (fun i => ∃ x, x ∈ b ∧ valueAt e i x))[⟨k, ok, t, tb, ek⟩]
        with ⟨i, oi, ⟨m, mb, em⟩, minimal⟩
    pexists m
    pconstructor
    · pexact mb
    · pintro x xb
      phave hx := sub(x)[xb]
      pcases onto(x)[hx] with ⟨j, jd, ej, _⟩
      phave ij : i ∈ j ∨ i = j
      · pcases ordinal_trichotomy(i, j)[oi, ordinal_of_mem(d, j)[od, jd]] with lt | eq | gt
        · pexact or_left[lt]
        · pexact or_right[eq]
        · pexact false_elim[minimal(j)[gt, ⟨x, xb, ej⟩]]
      pexact and_right[rel(m, x), ⟨sub(m)[mb], hx, i, j, em, ej, ij⟩]

/-- The axiom of choice is equivalent to the well-ordering theorem. Choice puts every set in
bijection with an ordinal, whose order carries over to the set. Conversely, a well-order of the
union of a family selects the least member of each set in the family. -/
fol_theorem AC_iff_wellOrderingTheorem : ZF ⊢ AC ↔ wellOrderingTheorem := by
  pconstructor
  · pintro choice a
    pcases exists_ordinal_equinumerous(a)[choice] with ⟨d, od, da⟩
    pexact exists_wellOrder_of_equinumerous_ordinal(a, d)[od, da]
  · pintro ordering a inhabited
    pcases ZF.unionSet(a) with ⟨u, un⟩
    pcases ordering(u) with ⟨r, ⟨_, antisymm, _⟩, least⟩
    papply (choice_function_of_unique_selection
      (fun x y => y ∈ x ∧ ∀ t, t ∈ x → valueAt r y t))(a)
    pintro x hx
    phave sub : subset x u
    · pintro t ht
      pexact and_right[un(t), ⟨x, hx, ht⟩]
    pcases least(x)[sub, inhabited(x)[hx]] with ⟨m, mx, below⟩
    phave only : ∀ z, (z ∈ x ∧ ∀ t, t ∈ x → valueAt r z t) → z = m
    · pintro z ⟨zx, above⟩
      pexact antisymm(z, m)[sub(z)[zx], sub(m)[mx], above(m)[mx], below(z)[zx]]
    pexact ⟨m, ⟨mx, below⟩, mx, only⟩

end ZF

end FOL

end
