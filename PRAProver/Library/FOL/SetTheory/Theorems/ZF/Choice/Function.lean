module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice

/-!
# Right inverses of surjections and products of nonempty sets

Two restatements of the axiom of choice in terms of functions, each proved equivalent to it in
`ZF`.

- `AC_iff_surjectionRightInverse`: the axiom of choice holds exactly when every surjection has a
  right inverse.
- `exists_iProduct` shows that the product of an indexed family of sets is a set.
- `AC_iff_productNonempty`: the axiom of choice holds exactly when the product of every indexed
  family of nonempty sets is nonempty.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## Right inverses of surjections -/

/-- The axiom of choice is equivalent to the statement that every surjection has a right
inverse. Under choice, a right inverse selects a preimage of each point. Conversely, for a
family `a` of nonempty sets, the pairs `(x, v)` with `x ∈ a` and `v ∈ x` project onto `a`, and
a right inverse of this projection gives a member of each `x`. -/
fol_theorem AC_iff_surjectionRightInverse : ZF ⊢ AC ↔ surjectionRightInverse := by
  pconstructor
  · pintro choice f a b ⟨_, _, onto⟩
    pcases (exists_choice_graph (fun y x => valueAt f x y))(b, a)[choice, onto]
        with ⟨g, graph, values⟩
    pexists g
    pconstructor
    · pexact graph
    pintro y x value
    pexact and_right[values(y, x)[mem_of_valueAt(g, b, y, x)[graph, value], value]]
  · pintro inverse a inhabited
    pcases ZF.unionSet(a) with ⟨u, un⟩
    pcases exists_cartesianProduct(a, u) with ⟨c, product⟩
    pcases (ZF.separate (fun d q => ∃ x v, v ∈ x ∧ orderedPair x v q))(c) with ⟨t, ht⟩
    phave projection : ∃ f, functionOn f t ∧
        ∀ q x, valueAt f q x ↔ (∃ v, orderedPair x v q) ∧ q ∈ t
    · papply (functionGraph_exists (fun q x => ∃ v, orderedPair x v q))(t)
      pintro q qt
      pcases and_left[ht(q), qt] with ⟨_, x, v, _, pair⟩
      pexists x
      pconstructor
      · pexact ⟨v, pair⟩
      pintro z ⟨l, second⟩
      pexact and_left[orderedPair_inj(z, l, x, v, q)[second, pair]]
    pcases projection with ⟨f, graph, values⟩
    phave inverted : ∃ g, functionOn g a ∧ rightInverse(g, f)
    · papply inverse(f, t, a)
      pconstructor
      · pexact graph
      pconstructor
      · pintro q x qt value
        pcases and_left[values(q, x), value] with ⟨⟨v, pair⟩, _⟩
        pcases and_left[product(q), and_left[and_left[ht(q), qt]]] with ⟨i, j, ia, _, second⟩
        prw [and_left[orderedPair_inj(x, v, i, j, q)[pair, second]]]
        pexact ia
      · pintro x xa
        pcases inhabited(x)[xa] with ⟨v, vx⟩
        pcases orderedPair_exists(x, v) with ⟨q, pair⟩
        phave vu : v ∈ u := and_right[un(v), ⟨x, xa, vx⟩]
        phave qt : q ∈ t := and_right[ht(q), ⟨and_right[product(q), ⟨x, v, xa, vu, pair⟩], x, v,
            vx, pair⟩]
        pexact ⟨q, qt, and_right[values(q, x), ⟨⟨v, pair⟩, qt⟩]⟩
    pcases inverted with ⟨g, gGraph, back⟩
    papply (choice_function_of_unique_selection
      (fun x v => ∃ q, valueAt g x q ∧ orderedPair x v q))(a)
    pintro x xa
    pcases and_right[gGraph](x)[xa] with ⟨q, value, unique⟩
    pcases and_left[values(q, x), back(x, q)[value]] with ⟨⟨v, pair⟩, qt⟩
    pcases and_left[ht(q), qt] with ⟨_, i, j, ji, second⟩
    pcases orderedPair_inj(x, v, i, j, q)[pair, second] with ⟨xi, vj⟩
    pexists v
    pconstructor
    · pexact ⟨q, value, pair⟩
    pconstructor
    · prw [xi, vj]
      pexact ji
    pintro z ⟨l, atL, pairZ⟩
    prw [unique(l)[atL]] at pairZ
    pexact and_right[orderedPair_inj(x, z, x, v, q)[pairZ, pair]]

/-! ## Products of indexed families -/

/-- The product of a family `h` indexed by `d` exists: its members are graphs contained in the
Cartesian product of `d` and the union of the family. -/
fol_theorem exists_iProduct : ZF ⊢ ∀ h d, functionOn h d → ∃ p, iProduct(h, d, p) := by
  pintro h d graph
  pcases iUnion_exists(h, d)[graph] with ⟨u, un⟩
  pcases exists_cartesianProduct(d, u) with ⟨c, product⟩
  pcases ZF.powerSet(c) with ⟨q, power⟩
  pcases (ZF.separate (fun b s => functionOn s d ∧
    ∀ i x, i ∈ d → valueAt h i x → ∃ y, valueAt s i y ∧ y ∈ x))(q) with ⟨p, hp⟩
  pexists p
  pintro s
  pconstructor
  · pintro sp
    pexact and_right[and_left[hp(s), sp]]
  · pintro member
    papply hp(s)
    pconstructor
    · papply power(s)
      pintro t ts
      pcases member with ⟨⟨pairs, total⟩, values⟩
      pcases pairs(t)[ts] with ⟨i, y, hi, pair⟩
      papply product(t)
      pexists i, y
      pconstructor
      · pexact hi
      pconstructor
      · pcases and_right[graph](i)[hi] with ⟨x, hx, _⟩
        pcases values(i, x)[hi, hx] with ⟨v, sv, vx⟩
        phave sy : valueAt s i y := valueAt_of_orderedPair(s, i, y, t)[ts, pair]
        pcases total(i)[hi] with ⟨l, _, unique⟩
        phave yl : y = l := unique(y)[sy]
        phave vl : v = l := unique(v)[sv]
        prw [yl, ← vl]
        pexact and_right[un(v), ⟨i, x, hi, hx, vx⟩]
      · pexact pair
    · pexact member

/-- The axiom of choice is equivalent to the statement that the product of every indexed family
of nonempty sets is nonempty. Under choice, a choice graph on the index set is a member of the
product. Conversely, a family `a` of nonempty sets is indexed by itself, and a member of the
product of this family is a choice function on `a`. -/
fol_theorem AC_iff_productNonempty : ZF ⊢ AC ↔ productNonempty := by
  pconstructor
  · pintro choice h d p graph inhabited prod
    pcases iUnion_exists(h, d)[graph] with ⟨u, un⟩
    phave selection : ∃ s, functionOn s d ∧
        ∀ i y, i ∈ d → valueAt s i y → y ∈ u ∧ ∃ x, valueAt h i x ∧ y ∈ x
    · papply (exists_choice_graph (fun i y => ∃ x, valueAt h i x ∧ y ∈ x))(d, u)[choice]
      pintro i hi
      pcases and_right[graph](i)[hi] with ⟨x, hx, _⟩
      pcases inhabited(i, x)[hi, hx] with ⟨y, yx⟩
      pexact ⟨y, and_right[un(y), ⟨i, x, hi, hx, yx⟩], x, hx, yx⟩
    pcases selection with ⟨s, sGraph, values⟩
    pexists s
    papply prod(s)
    pconstructor
    · pexact sGraph
    pintro i x hi hx
    pcases and_right[sGraph](i)[hi] with ⟨y, sy, _⟩
    pcases values(i, y)[hi, sy] with ⟨_, t, ht, yt⟩
    phave same : t = x := valueAt_unique(h, d, i, t, x)[graph, hi, ht, hx]
    prw [same] at yt
    pexact ⟨y, sy, yt⟩
  · pintro product a inhabited
    phave identity : ∃ h, functionOn h a ∧ ∀ i x, valueAt h i x ↔ x = i ∧ i ∈ a
    · papply (functionGraph_exists (fun i x => x = i))(a)
      pintro i hi
      pexists i
      pconstructor
      · prefl
      pintro z hz
      pexact hz
    pcases identity with ⟨h, graph, values⟩
    pcases exists_iProduct(h, a)[graph] with ⟨p, hp⟩
    phave member : nonempty(p)
    · papply product(h, a, p)[graph]
      · pintro i x hi hx
        prw [and_left[and_left[values(i, x), hx]]]
        pexact inhabited(i)[hi]
      · pexact hp
    pcases member with ⟨s, sp⟩
    pcases and_left[hp(s), sp] with ⟨sGraph, chosen⟩
    pexists s
    pconstructor
    · pexact sGraph
    pintro x hx
    pexact chosen(x, x)[hx, and_right[values(x, x), ⟨rfl, hx⟩]]

end ZF

end FOL

end
