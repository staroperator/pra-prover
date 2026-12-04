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
  pintro a d od bijection
  pcases bijection with ⟨e, graph, _, onto⟩
  pcases exists_cartesianProduct[a, a] with ⟨c, product⟩
  phave indexOrder : ∃ r, subset r c ∧ ∀ x y, valueAt r x y ↔ x ∈ a ∧ y ∈ a ∧
      ∃ i j, valueAt e i x ∧ valueAt e j y ∧ (i ∈ j ∨ i = j)
  · papply (exists_subrelation (fun x y => ∃ i j, valueAt e i x ∧ valueAt e j y ∧
      (i ∈ j ∨ i = j)))[a, a, c]
    pexact product
  pcases indexOrder with ⟨r, _, rel⟩
  phave indexUnique : ∀ i j x, x ∈ a → valueAt e i x → valueAt e j x → i = j
  · pintro i j x hx ei ej
    phave source : ∃ k, k ∈ d ∧ valueAt e k x ∧ ∀ z, z ∈ d → valueAt e z x → z = k
    · papply onto[x]
      pexact hx
    pcases source with ⟨k, _, _, only⟩
    phave ik : i = k
    · papply only[i]
      · papply mem_of_valueAt[e, d, i, x]
        · pexact graph
        · pexact ei
      · pexact ei
    phave jk : j = k
    · papply only[j]
      · papply mem_of_valueAt[e, d, j, x]
        · pexact graph
        · pexact ej
      · pexact ej
    prw [ik, jk]
  pexists r
  pconstructor
  · pconstructor
    · pintro x hx
      phave source : ∃ k, k ∈ d ∧ valueAt e k x ∧ ∀ z, z ∈ d → valueAt e z x → z = k
      · papply onto[x]
        pexact hx
      pcases source with ⟨k, _, ek, _⟩
      papply rel[x, x]
      pconstructor
      · pexact hx
      · pconstructor
        · pexact hx
        · pexists k
          pexists k
          pconstructor
          · pexact ek
          · pconstructor
            · pexact ek
            · pright
              prefl
    · pconstructor
      · pintro x y hx hy xy yx
        phave first : x ∈ a ∧ y ∈ a ∧
            ∃ i j, valueAt e i x ∧ valueAt e j y ∧ (i ∈ j ∨ i = j)
        · papply rel[x, y]
          pexact xy
        pcases first with ⟨_, _, i, j, ei, ej, le⟩
        phave second : y ∈ a ∧ x ∈ a ∧
            ∃ k l, valueAt e k y ∧ valueAt e l x ∧ (k ∈ l ∨ k = l)
        · papply rel[y, x]
          pexact yx
        pcases second with ⟨_, _, k, l, ek, el, ge⟩
        phave kj : k = j
        · papply indexUnique[k, j, y]
          · pexact hy
          · pexact ek
          · pexact ej
        phave li : l = i
        · papply indexUnique[l, i, x]
          · pexact hx
          · pexact el
          · pexact ei
        prw [kj, li] at ge
        phave hi : i ∈ d
        · papply mem_of_valueAt[e, d, i, x]
          · pexact graph
          · pexact ei
        pcases le with lt | eq
        · pcases ge with gt | back
          · pexfalso
            papply mem_asymm[i, j]
            · pexact lt
            · pexact gt
          · prw [back] at ej
            papply valueAt_unique[e, d, i, x, y]
            · pexact graph
            · pexact hi
            · pexact ei
            · pexact ej
        · prw [← eq] at ej
          papply valueAt_unique[e, d, i, x, y]
          · pexact graph
          · pexact hi
          · pexact ei
          · pexact ej
      · pintro x y z hx hy hz xy yz
        phave first : x ∈ a ∧ y ∈ a ∧
            ∃ i j, valueAt e i x ∧ valueAt e j y ∧ (i ∈ j ∨ i = j)
        · papply rel[x, y]
          pexact xy
        pcases first with ⟨_, _, i, j, ei, ej, le⟩
        phave second : y ∈ a ∧ z ∈ a ∧
            ∃ k l, valueAt e k y ∧ valueAt e l z ∧ (k ∈ l ∨ k = l)
        · papply rel[y, z]
          pexact yz
        pcases second with ⟨_, _, k, l, ek, el, next⟩
        phave kj : k = j
        · papply indexUnique[k, j, y]
          · pexact hy
          · pexact ek
          · pexact ej
        prw [kj] at next
        papply rel[x, z]
        pconstructor
        · pexact hx
        · pconstructor
          · pexact hz
          · pexists i
            pexists l
            pconstructor
            · pexact ei
            · pconstructor
              · pexact el
              · pcases le with lt | eq
                · pcases next with lt2 | eq2
                  · pleft
                    papply mem_of_mem_of_ordinal[l, j, i]
                    · papply ordinal_of_mem[d, l]
                      · pexact od
                      · papply mem_of_valueAt[e, d, l, z]
                        · pexact graph
                        · pexact el
                    · pexact lt2
                    · pexact lt
                  · pleft
                    prw [← eq2]
                    pexact lt
                · prw [← eq] at next
                  pexact next
  · pintro b sub inhabited
    pcases inhabited with ⟨t, tb⟩
    phave source : ∃ k, k ∈ d ∧ valueAt e k t ∧ ∀ z, z ∈ d → valueAt e z t → z = k
    · papply onto[t]
      papply sub[t]
      pexact tb
    pcases source with ⟨k, kd, ek, _⟩
    phave first : ∃ i, ordinal i ∧ (∃ x, x ∈ b ∧ valueAt e i x) ∧
        ∀ j, j ∈ i → ¬ ∃ x, x ∈ b ∧ valueAt e j x
    · papply (exists_least_ordinal (fun i => ∃ x, x ∈ b ∧ valueAt e i x))
      pexists k
      pconstructor
      · papply ordinal_of_mem[d, k]
        · pexact od
        · pexact kd
      · pexists t
        pconstructor
        · pexact tb
        · pexact ek
    pcases first with ⟨i, oi, attained, minimal⟩
    pcases attained with ⟨m, mb, em⟩
    pexists m
    pconstructor
    · pexact mb
    · pintro x xb
      phave hx : x ∈ a
      · papply sub[x]
        pexact xb
      phave index : ∃ j, j ∈ d ∧ valueAt e j x ∧ ∀ z, z ∈ d → valueAt e z x → z = j
      · papply onto[x]
        pexact hx
      pcases index with ⟨j, jd, ej, _⟩
      papply rel[m, x]
      pconstructor
      · papply sub[m]
        pexact mb
      · pconstructor
        · pexact hx
        · pexists i
          pexists j
          pconstructor
          · pexact em
          · pconstructor
            · pexact ej
            · phave compare : i ∈ j ∨ i = j ∨ j ∈ i
              · papply ordinal_trichotomy[i, j]
                · pexact oi
                · papply ordinal_of_mem[d, j]
                  · pexact od
                  · pexact jd
              pcases compare with lt | eq | gt
              · pleft
                pexact lt
              · pright
                pexact eq
              · pexfalso
                papply minimal[j]
                · pexact gt
                · pexists x
                  pconstructor
                  · pexact xb
                  · pexact ej

/-- The axiom of choice is equivalent to the well-ordering theorem. Choice puts every set in
bijection with an ordinal, whose order carries over to the set. Conversely, a well-order of the
union of a family selects the least member of each set in the family. -/
fol_theorem AC_iff_wellOrderingTheorem : ZF ⊢ AC ↔ wellOrderingTheorem := by
  pconstructor
  · pintro choice a
    phave enumeration : ∃ d, ordinal d ∧ equinumerous(d, a)
    · papply exists_ordinal_equinumerous[a]
      pexact choice
    pcases enumeration with ⟨d, od, da⟩
    papply exists_wellOrder_of_equinumerous_ordinal[a, d]
    · pexact od
    · pexact da
  · pintro ordering a inhabited
    pcases ZF.unionSet[a] with ⟨u, un⟩
    pcases ordering[u] with ⟨r, order, least⟩
    pcases order with ⟨_, antisymm, _⟩
    papply (choice_function_of_unique_selection
      (fun x y => y ∈ x ∧ ∀ t, t ∈ x → valueAt r y t))[a]
    pintro x hx
    phave sub : subset x u
    · pintro t ht
      papply un[t]
      pexists x
      pconstructor
      · pexact hx
      · pexact ht
    phave minimum : ∃ m, m ∈ x ∧ ∀ t, t ∈ x → valueAt r m t
    · papply least[x]
      · pexact sub
      · papply inhabited[x]
        pexact hx
    pcases minimum with ⟨m, mx, below⟩
    pexists m
    pconstructor
    · pconstructor
      · pexact mx
      · pexact below
    · pconstructor
      · pexact mx
      · pintro z hz
        pcases hz with ⟨zx, above⟩
        papply antisymm[z, m]
        · papply sub[z]
          pexact zx
        · papply sub[m]
          pexact mx
        · papply above[m]
          pexact mx
        · papply below[z]
          pexact zx

end ZF

end FOL

end
