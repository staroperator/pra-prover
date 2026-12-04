module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Diagonal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Hartogs
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Union

/-!
# Comparability of sets and squares of infinite sets

Two statements about cardinal comparison, each proved in `ZF` to be equivalent to the axiom of
choice.

- `AC_iff_cardinalComparability`: the axiom of choice holds exactly when, of any two sets, one
  injects into the other.
- `injectsInto_hartogs_of_union_square` embeds a set into its Hartogs ordinal, given an
  injection of the square of their union into that union.
- `AC_iff_infiniteSquareEquinumerous` is Tarski's theorem: the axiom of choice holds exactly
  when every infinite set is equinumerous with its square.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## Comparability of any two sets -/

/-- The axiom of choice is equivalent to the comparability of any two sets. Choice puts both
sets in bijection with ordinals, and one of two ordinals is a subset of the other. Conversely,
the Hartogs ordinal of a set does not inject into the set, so comparability embeds the set into
that ordinal. -/
fol_theorem AC_iff_cardinalComparability : ZF ⊢ AC ↔ cardinalComparability := by
  pconstructor
  · pintro choice a b
    phave first : ∃ d, ordinal d ∧ equinumerous(d, a)
    · papply exists_ordinal_equinumerous[a]
      pexact choice
    pcases first with ⟨d, od, da⟩
    phave second : ∃ e, ordinal e ∧ equinumerous(e, b)
    · papply exists_ordinal_equinumerous[b]
      pexact choice
    pcases second with ⟨e, oe, eb⟩
    phave fromA : injectsInto(a, d)
    · papply injectsInto_of_equinumerous[a, d]
      papply equinumerous_symm[d, a]
      pexact da
    phave intoA : injectsInto(d, a)
    · papply injectsInto_of_equinumerous[d, a]
      pexact da
    phave fromB : injectsInto(b, e)
    · papply injectsInto_of_equinumerous[b, e]
      papply equinumerous_symm[e, b]
      pexact eb
    phave intoB : injectsInto(e, b)
    · papply injectsInto_of_equinumerous[e, b]
      pexact eb
    phave compare : d ∈ e ∨ d = e ∨ e ∈ d
    · papply ordinal_trichotomy[d, e]
      · pexact od
      · pexact oe
    pcases compare with lt | eq | gt
    · pleft
      papply injectsInto_trans[a, d, b]
      · pexact fromA
      · papply injectsInto_trans[d, e, b]
        · papply injectsInto_of_subset[d, e]
          pintro t ht
          papply mem_of_mem_of_ordinal[e, d, t]
          · pexact oe
          · pexact lt
          · pexact ht
        · pexact intoB
    · pleft
      papply injectsInto_trans[a, d, b]
      · pexact fromA
      · prw [eq]
        pexact intoB
    · pright
      papply injectsInto_trans[b, e, a]
      · pexact fromB
      · papply injectsInto_trans[e, d, a]
        · papply injectsInto_of_subset[e, d]
          pintro t ht
          papply mem_of_mem_of_ordinal[d, e, t]
          · pexact od
          · pexact gt
          · pexact ht
        · pexact intoA
  · pintro comparable
    papply AC_of_injectsInto_ordinal
    pintro u
    pcases exists_hartogs[u] with ⟨h, hg⟩
    pexists h
    pconstructor
    · pcases hg with ⟨oh, _⟩
      pexact oh
    · pcases comparable[u, h] with uh | hu
      · pexact uh
      · pexfalso
        papply not_injectsInto_hartogs_domain[u, h]
        · pexact hg
        · pexact hu

/-! ## Squares of infinite sets -/

/-- Let `h` be the Hartogs ordinal of `y` and let `f` inject the square of `s = y ∪ h` into
`s`. For each `a` in `y`, the values `f(a, j)` with `j` in `h` cannot all lie in `y`, because
`h` does not inject into `y`. Sending `a` to the value at the least such `j` embeds `y` into
`h`. -/
fol_theorem injectsInto_hartogs_of_union_square : ZF ⊢ ∀ y h s c, hartogs(y, h) →
    union y h s → cartesianProduct(s, s, c) → injectsInto(c, s) → injectsInto(y, h) := by
  pintro y h s c hg ys product embedding
  pcases embedding with ⟨f, fc⟩
  phave graph : functionOn f c
  · pcases fc with ⟨domain, _⟩
    pexact domain
  papply (injectsInto_of_relation (fun a v => ∃ i,
    (leastOrdinal (fun j => j ∈ h ∧ ∃ t, valueAtPair(f, a, j, t) ∧ t ∉ y))(i) ∧
      valueAtPair(f, a, i, v)))[y, h]
  · pintro a ha
    phave member : a ∈ s
    · papply ys[a]
      pleft
      pexact ha
    phave outside : ∃ k, ordinal k ∧ k ∈ h ∧ ∃ t, valueAtPair(f, a, k, t) ∧ t ∉ y
    · pcontradiction
      pintro missing
      papply not_injectsInto_hartogs_domain[y, h]
      · pexact hg
      · papply (injectsInto_of_relation (fun j t => valueAtPair(f, a, j, t)))[h, y]
        · pintro j hj
          phave value : ∃ z, z ∈ s ∧ valueAtPair(f, a, j, z)
          · papply exists_valueAtPair[s, s, c, s, f, a, j]
            · pexact product
            · pexact fc
            · pexact member
            · papply ys[j]
              pright
              pexact hj
          pcases value with ⟨z, _, fz⟩
          pexists z
          pconstructor
          · pcontradiction
            pintro nz
            papply missing
            pexists j
            pconstructor
            · papply ordinal_of_mem[h, j]
              · pcases hg with ⟨oh, _⟩
                pexact oh
              · pexact hj
            · pconstructor
              · pexact hj
              · pexists z
                pconstructor
                · pexact fz
                · pexact nz
          · pconstructor
            · pexact fz
            · pintro t ft
              papply valueAtPair_unique[f, c, a, j, t, z]
              · pexact graph
              · pexact ft
              · pexact fz
        · pintro j k t hj hk fj fk
          phave eq : a = a ∧ j = k
          · papply valueAtPair_inj[f, c, s, a, j, a, k, t]
            · pexact fc
            · pexact fj
            · pexact fk
          pcases eq with ⟨_, jk⟩
          pexact jk
    phave least : ∃ i,
        (leastOrdinal (fun j => j ∈ h ∧ ∃ t, valueAtPair(f, a, j, t) ∧ t ∉ y))(i)
    · papply (exists_least_ordinal (fun j => j ∈ h ∧ ∃ t, valueAtPair(f, a, j, t) ∧ t ∉ y))
      pexact outside
    pcases least with ⟨i, first⟩
    phave attained : i ∈ h ∧ ∃ t, valueAtPair(f, a, i, t) ∧ t ∉ y
    · pcases first with ⟨_, occurs, _⟩
      pexact occurs
    pcases attained with ⟨hi, v, fv, vy⟩
    phave value : ∃ z, z ∈ s ∧ valueAtPair(f, a, i, z)
    · papply exists_valueAtPair[s, s, c, s, f, a, i]
      · pexact product
      · pexact fc
      · pexact member
      · papply ys[i]
        pright
        pexact hi
    pcases value with ⟨z, zs, fz⟩
    phave eq : v = z
    · papply valueAtPair_unique[f, c, a, i, v, z]
      · pexact graph
      · pexact fv
      · pexact fz
    pexists v
    pconstructor
    · phave side : v ∈ y ∨ v ∈ h
      · papply ys[v]
        prw [eq]
        pexact zs
      pcases side with inside | vh
      · pexfalso
        papply vy
        pexact inside
      · pexact vh
    · pconstructor
      · pexists i
        pconstructor
        · pexact first
        · pexact fv
      · pintro t ht
        pcases ht with ⟨j, other, ft⟩
        phave ji : j = i
        · papply (leastOrdinal_unique
            (fun k => k ∈ h ∧ ∃ u, valueAtPair(f, a, k, u) ∧ u ∉ y))[j, i]
          · pexact other
          · pexact first
        papply valueAtPair_unique[f, c, a, i, t, v]
        · pexact graph
        · prw [← ji]
          pexact ft
        · pexact fv
  · pintro a b v ha hb ra rb
    pcases ra with ⟨i, _, fa⟩
    pcases rb with ⟨j, _, fb⟩
    phave eq : a = b ∧ i = j
    · papply valueAtPair_inj[f, c, s, a, i, b, j, v]
      · pexact fc
      · pexact fa
      · pexact fb
    pcases eq with ⟨ab, _⟩
    pexact ab

/-- Tarski's theorem: the axiom of choice holds exactly when every infinite set is equinumerous
with its square. Under choice, the square of a set injects into the set through the initial
ordinal of the set, and the diagonal gives the reverse injection. Conversely, enlarge a set `x`
to `y = x ∪ ω` and let `h` be the Hartogs ordinal of `y`. The union `y ∪ h` is infinite, so its
square injects into it, and `y` embeds into `h`. -/
fol_theorem AC_iff_infiniteSquareEquinumerous : ZF ⊢ AC ↔ infiniteSquareEquinumerous := by
  pconstructor
  · pintro choice a c infiniteA product
    phave representative : ∃ k, cardinal(k) ∧ equinumerous(k, a)
    · papply exists_cardinal_equinumerous[a]
      pexact choice
    pcases representative with ⟨k, card, ka⟩
    pcases exists_cartesianProduct[k, k] with ⟨q, productK⟩
    phave ak : injectsInto(a, k)
    · papply injectsInto_of_equinumerous[a, k]
      papply equinumerous_symm[k, a]
      pexact ka
    papply equinumerous_of_injectsInto[c, a]
    · papply injectsInto_trans[c, q, a]
      · papply cartesianProduct_injectsInto[a, a, k, k, c, q]
        · pexact product
        · pexact productK
        · pexact ak
        · pexact ak
      · papply injectsInto_trans[q, k, a]
        · papply infinite_cardinal_square_injectsInto[k, q]
          · pexact choice
          · pexact card
          · papply infinite_of_equinumerous[a, k]
            · pexact infiniteA
            · papply equinumerous_symm[k, a]
              pexact ka
          · pexact productK
        · papply injectsInto_of_equinumerous[k, a]
          pexact ka
    · papply (injectsInto_of_relation (fun x p => (orderedPair x x p)))[a, c]
      · pintro x hx
        pcases orderedPair_exists[x, x] with ⟨p, pair⟩
        pexists p
        pconstructor
        · papply product[p]
          pexists x
          pexists x
          pconstructor
          · pexact hx
          · pconstructor
            · pexact hx
            · pexact pair
        · pconstructor
          · pexact pair
          · pintro t ht
            papply orderedPair_unique[x, x, t, p]
            · pexact ht
            · pexact pair
      · pintro x z p hx hz px pz
        phave eq : x = z ∧ x = z
        · papply orderedPair_inj[x, x, z, z, p]
          · pexact px
          · pexact pz
        pcases eq with ⟨xz, _⟩
        pexact xz
  · pintro square
    papply AC_of_injectsInto_ordinal
    pintro x
    pcases exists_omega with ⟨w, hw⟩
    pcases union_exists[x, w] with ⟨y, xy⟩
    pcases exists_hartogs[y] with ⟨h, hg⟩
    pcases union_exists[y, h] with ⟨s, ys⟩
    pcases exists_cartesianProduct[s, s] with ⟨c, product⟩
    pexists h
    pconstructor
    · pcases hg with ⟨oh, _⟩
      pexact oh
    · papply injectsInto_trans[x, y, h]
      · papply injectsInto_of_subset[x, y]
        pintro t ht
        papply xy[t]
        pleft
        pexact ht
      · papply injectsInto_hartogs_of_union_square[y, h, s, c]
        · pexact hg
        · pexact ys
        · pexact product
        · papply injectsInto_of_equinumerous[c, s]
          papply square[s, c]
          · papply infinite_of_omega_subset[w, s]
            · pexact hw
            · pintro t ht
              papply ys[t]
              pleft
              papply xy[t]
              pright
              pexact ht
          · pexact product

end ZF

end FOL

end
