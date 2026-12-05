module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Cofinality
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Cardinal

/-!
# Regular cardinals in ZFC

- `ZFC.regularCardinal_of_successorCardinal`: the successor of an infinite cardinal is a
  regular cardinal.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

/-!
## Successor cardinals
-/

/-- The successor `s` of an infinite cardinal `k` is regular. A cofinal map from a member `c`
of `s` would present `s` as a union, indexed by `c`, of members of `s`. The index set and each
of these members inject into `k`, so `s` would inject into `k × k` and then into `k`. -/
fol_theorem regularCardinal_of_successorCardinal : ZFC ⊢ ∀ k s, infinite(k) →
    successorCardinal(k, s) → regularCardinal(s) := by
  pintro k s inf next
  phave ck : cardinal(k) := and_left[next]
  phave cs : cardinal(s) := and_left[and_right[next]]
  phave ks : k ∈ s := and_left[and_right[and_right[next]]]
  phave os : ordinal s := and_left[cs]
  phave infS : infinite(s)
  · pcases ZF.exists_omega with ⟨w, hw⟩
    papply ZF.infinite_of_omega_subset(w, s)[hw]
    pintro n hn
    pexact ZF.mem_of_mem_of_ordinal(s, k, n)[os, ks,
        ZF.omega_subset_of_infinite_ordinal(w, k)[hw, and_left[ck], inf](n)[hn]]
  phave limit : limitOrdinal s := ZF.limitOrdinal_of_infinite_cardinal(s)[cs, infS]
  pcases ZF.exists_cofinality(s)[os] with ⟨c, hc⟩
  phave same : c = s
  · pcases ZF.cofinality_mem_or_eq(s, c)[os, hc] with below | eq
    · pexfalso
      pcases and_left[and_right[hc]] with ⟨f, fGraph, fInto, fCofinal⟩
      pcases ZF.exists_cartesianProduct(c, k) with ⟨p, product⟩
      pcases ZF.exists_cartesianProduct(k, k) with ⟨q, square⟩
      phave sp : injectsInto(s, p)
      · papply (indexed_union_injectsInto_product (fun i a =>
            ∃ y, valueAt f i y ∧ successor y a))(c, s, k, p)
        · pintro i hi
          pcases and_right[fGraph](i)[hi] with ⟨y, fy, onlyY⟩
          pcases ZF.successor_exists(y) with ⟨a, succ⟩
          pexists a
          pconstructor
          · pexact ⟨y, fy, succ⟩
          · pintro r ⟨z, fz, succZ⟩
            prw [onlyY(z)[fz]] at succZ
            pexact ZF.successor_unique(y, r, a)[succZ, succ]
        · pintro x
          pconstructor
          · pintro hx
            pcases fCofinal(x)[hx] with ⟨i, y, hi, fy, bounded⟩
            pcases ZF.successor_exists(y) with ⟨a, succ⟩
            pexact ⟨i, a, hi, ⟨y, fy, succ⟩, and_right[succ(x), bounded]⟩
          · pintro ⟨i, a, hi, ⟨y, fy, succ⟩, xa⟩
            phave ys : y ∈ s := fInto(i, y)[hi, fy]
            pcases and_left[succ(x), xa] with lt | same
            · pexact ZF.mem_of_mem_of_ordinal(s, y, x)[os, ys, lt]
            · prw [same]
              pexact ys
        · pexact product
        · pintro i a hi ⟨y, fy, succ⟩
          pexact ZF.injectsInto_of_mem_successorCardinal(k, s, a)[next,
              ZF.successor_mem_of_mem_limitOrdinal(s, y, a)[limit, fInto(i, y)[hi, fy], succ]]
      phave pq : injectsInto(p, q) := ZF.cartesianProduct_injectsInto(c, k, k, k, p, q)[product,
          square, ZF.injectsInto_of_mem_successorCardinal(k, s, c)[next, below],
          ZF.injectsInto_of_equinumerous(k, k)[ZF.equinumerous_refl(k)]]
      phave qk := ZF.infinite_cardinal_square_injectsInto(k, q)[ck, inf, square]
      pexact ZF.not_injectsInto_of_mem_cardinal(k, s)[cs, ks,
          ZF.injectsInto_trans(s, p, k)[sp, ZF.injectsInto_trans(p, q, k)[pq, qk]]]
    · pexact eq
  prw [same] at hc
  pexact ⟨cs, infS, hc⟩

end ZFC

end FOL

end
