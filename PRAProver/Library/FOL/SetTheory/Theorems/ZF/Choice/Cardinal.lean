module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Diagonal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Square
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Hartogs

/-!
# Comparability of sets and squares of infinite sets

Two statements about cardinal comparison, each proved in `ZF` to be equivalent to the axiom of
choice. `AC_iff_cardinalComparability` shows that the axiom of choice holds exactly when, of any
two sets, one injects into the other. `AC_iff_infiniteSquareEquinumerous` is Tarski's theorem:
the axiom of choice holds exactly when every infinite set is equinumerous with its square. In
both proofs, the direction towards choice embeds a set into its Hartogs ordinal, the ordinal of
all ordinals that inject into the set.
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
    pcases exists_ordinal_equinumerous(a)[choice] with ⟨d, od, da⟩
    pcases exists_ordinal_equinumerous(b)[choice] with ⟨e, oe, eb⟩
    phave fromA := injectsInto_of_equinumerous(a, d)[equinumerous_symm(d, a)[da]]
    phave intoA := injectsInto_of_equinumerous(d, a)[da]
    phave fromB := injectsInto_of_equinumerous(b, e)[equinumerous_symm(e, b)[eb]]
    phave intoB := injectsInto_of_equinumerous(e, b)[eb]
    pcases ordinal_trichotomy(d, e)[od, oe] with lt | eq | gt
    · phave de : injectsInto(d, e)
      · papply injectsInto_of_subset(d, e)
        pintro t ht
        pexact mem_of_mem_of_ordinal(e, d, t)[oe, lt, ht]
      pexact or_left[injectsInto_trans(a, d, b)[fromA, injectsInto_trans(d, e, b)[de, intoB]]]
    · prw [eq] at fromA
      pexact or_left[injectsInto_trans(a, e, b)[fromA, intoB]]
    · phave ed : injectsInto(e, d)
      · papply injectsInto_of_subset(e, d)
        pintro t ht
        pexact mem_of_mem_of_ordinal(d, e, t)[od, gt, ht]
      pexact or_right[injectsInto_trans(b, e, a)[fromB, injectsInto_trans(e, d, a)[ed, intoA]]]
  · pintro comparable
    papply AC_of_injectsInto_ordinal
    pintro u
    pcases exists_hartogs(u) with ⟨h, hg⟩
    pcases comparable(u, h) with uh | hu
    · pexact ⟨h, and_left[hg], uh⟩
    · pexact false_elim[not_injectsInto_hartogs_domain(u, h)[hg, hu]]

/-! ## Squares of infinite sets

`injectsInto_hartogs_of_union_square` embeds a set into its Hartogs ordinal, given an injection
of the square of their union into that union.
-/

/-- Let `h` be the Hartogs ordinal of `y` and let `f` inject the square of `s = y ∪ h` into
`s`. For each `a` in `y`, the values `f(a, j)` with `j` in `h` cannot all lie in `y`, because
`h` does not inject into `y`. Sending `a` to the value at the least such `j` embeds `y` into
`h`. -/
fol_theorem injectsInto_hartogs_of_union_square : ZF ⊢ ∀ y h s c, hartogs(y, h) →
    union y h s → cartesianProduct(s, s, c) → injectsInto(c, s) → injectsInto(y, h) := by
  pintro y h s c hg ys product ⟨f, fc⟩
  phave graph : functionOn f c := and_left[fc]
  papply (injectsInto_of_relation (fun a v => ∃ i,
    (leastOrdinal (fun j => j ∈ h ∧ ∃ t, valueAtPair(f, a, j, t) ∧ t ∉ y))(i) ∧
      valueAtPair(f, a, i, v)))(y, h)
  · pintro a ha
    phave member : a ∈ s := and_right[ys(a), or_left[ha]]
    phave outside : ∃ k, ordinal k ∧ k ∈ h ∧ ∃ t, valueAtPair(f, a, k, t) ∧ t ∉ y
    · pcontradiction
      pintro missing
      papply not_injectsInto_hartogs_domain(y, h)[hg]
      papply (injectsInto_of_relation (fun j t => valueAtPair(f, a, j, t)))(h, y)
      · pintro j hj
        pcases exists_valueAtPair(s, s, c, s, f, a, j)[product, fc, member, and_right[ys(j),
            or_right[hj]]]
            with ⟨z, _, fz⟩
        phave zy : z ∈ y
        · pcontradiction
          pintro nz
          pexact missing[⟨j, ordinal_of_mem(h, j)[and_left[hg], hj], hj, z, fz, nz⟩]
        phave unique : ∀ t, valueAtPair(f, a, j, t) → t = z
        · pintro t ft
          pexact valueAtPair_unique(f, c, a, j, t, z)[graph, ft, fz]
        pexact ⟨z, zy, fz, unique⟩
      · pintro j k t hj hk fj fk
        pexact and_right[valueAtPair_inj(f, c, s, a, j, a, k, t)[fc, fj, fk]]
    phave least : ∃ i,
        (leastOrdinal (fun j => j ∈ h ∧ ∃ t, valueAtPair(f, a, j, t) ∧ t ∉ y))(i)
    · pexact (exists_least_ordinal
        (fun j => j ∈ h ∧ ∃ t, valueAtPair(f, a, j, t) ∧ t ∉ y))[outside]
    pcases least with ⟨i, first⟩
    pcases and_left[and_right[first]] with ⟨hi, v, fv, vy⟩
    pcases exists_valueAtPair(s, s, c, s, f, a, i)[product, fc, member, and_right[ys(i),
        or_right[hi]]]
        with ⟨z, zs, fz⟩
    phave eq := valueAtPair_unique(f, c, a, i, v, z)[graph, fv, fz]
    pexists v
    pconstructor
    · prw [← eq] at zs
      pcases and_left[ys(v), zs] with inside | vh
      · pexact false_elim[vy[inside]]
      · pexact vh
    · pconstructor
      · pexact ⟨i, first, fv⟩
      · pintro t ⟨j, other, ft⟩
        phave ji := (leastOrdinal_unique
            (fun k => k ∈ h ∧ ∃ u, valueAtPair(f, a, k, u) ∧ u ∉ y))(j, i)[other, first]
        prw [ji] at ft
        pexact valueAtPair_unique(f, c, a, i, t, v)[graph, ft, fv]
  · pintro a b v ha hb ⟨i, _, fa⟩ ⟨j, _, fb⟩
    pexact and_left[valueAtPair_inj(f, c, s, a, i, b, j, v)[fc, fa, fb]]

/-- Tarski's theorem: the axiom of choice holds exactly when every infinite set is equinumerous
with its square. Under choice, every set is in bijection with an ordinal, and `ZF` proves the
statement for the infinite sets of this kind without choice. Conversely, enlarge a set `x`
to `y = x ∪ ω` and let `h` be the Hartogs ordinal of `y`. The union `y ∪ h` is infinite, so its
square injects into it, and `y` embeds into `h`. -/
fol_theorem AC_iff_infiniteSquareEquinumerous : ZF ⊢ AC ↔ infiniteSquareEquinumerous := by
  pconstructor
  · pintro choice a c infiniteA product
    pexact infinite_square_equinumerous_of_ordinal(a, c)[exists_ordinal_equinumerous(a)[choice],
        infiniteA, product]
  · pintro square
    papply AC_of_injectsInto_ordinal
    pintro x
    pcases exists_omega with ⟨w, hw⟩
    pcases union_exists(x, w) with ⟨y, xy⟩
    pcases exists_hartogs(y) with ⟨h, hg⟩
    pcases union_exists(y, h) with ⟨s, ys⟩
    pcases exists_cartesianProduct(s, s) with ⟨c, product⟩
    phave xIntoY : injectsInto(x, y)
    · papply injectsInto_of_subset(x, y)
      pintro t ht
      pexact and_right[xy(t), or_left[ht]]
    phave infiniteS : infinite(s)
    · papply infinite_of_omega_subset(w, s)[hw]
      pintro t ht
      pexact and_right[ys(t), or_left[and_right[xy(t), or_right[ht]]]]
    phave cs := injectsInto_of_equinumerous(c, s)[square(s, c)[infiniteS, product]]
    phave yIntoH := injectsInto_hartogs_of_union_square(y, h, s, c)[hg, ys, product, cs]
    pexact ⟨h, and_left[hg], injectsInto_trans(x, y, h)[xIntoY, yIntoH]⟩

end ZF

end FOL

end
