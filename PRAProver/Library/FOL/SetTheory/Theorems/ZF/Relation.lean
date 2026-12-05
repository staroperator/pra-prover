module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Relations and their ordinal order types

- `exists_subrelation` collects the pairs in a Cartesian product satisfying a given formula.
- `ordinalOrder_unique` shows that a relation has at most one ordinal order type.
- `exists_ordinalOrder_of_injectsInto` transports the order of an ordinal onto its image
  under an injection.
-/

pra

namespace FOL

namespace SetTheory

/-- The values of `f` enumerate `C` in order along `d`. At each index the earlier values
are exactly the predecessors under `R` of the value at that index. -/
fol_def ordinalEnumeration over SetTheory (C : formula of 1) (R : formula of 2) :
    formula of 2 := fun d f =>
  functionOn f d ∧ (∀ x, C(x) ↔ ∃ i, i ∈ d ∧ valueAt f i x) ∧
    ∀ i x, i ∈ d → valueAt f i x → ∀ t, R(t, x) ↔ ∃ j, j ∈ i ∧ valueAt f j t

/-- The reflexive pairs in `r` specify the domain, so the relation records isolated points. -/
fol_def ordinalOrder over SetTheory : formula of 2 := fun r d =>
  ordinal d ∧ ∃ f, (ordinalEnumeration (fun x => (valueAt r x x))
    (fun x y => (valueAt r x y) ∧ ¬ x = y))(d, f)

end SetTheory

namespace ZF

open SetTheory

fol_theorem exists_subrelation (R : formula of 2) : ZF ⊢ ∀ a b c, cartesianProduct(a, b, c) →
    ∃ r, subset r c ∧ ∀ x y, valueAt r x y ↔ x ∈ a ∧ y ∈ b ∧ R(x, y) := by
  pintro a b c product
  pcases (separate (fun d p => ∃ x y, orderedPair x y p ∧ R(x, y)))(c) with ⟨r, members⟩
  pexists r
  pconstructor
  · pintro p hp
    pexact and_left[and_left[members(p), hp]]
  pintro x y
  pconstructor
  · pintro ⟨p, hp, pair⟩
    pcases and_left[members(p), hp] with ⟨inside, u, v, other, rel⟩
    pcases orderedPair_inj(x, y, u, v, p)[pair, other] with ⟨ex, ey⟩
    pcases and_left[product(p), inside] with ⟨s, t, sa, tb, st⟩
    pcases orderedPair_inj(x, y, s, t, p)[pair, st] with ⟨xs, yt⟩
    pconstructor
    · prw [xs]
      pexact sa
    pconstructor
    · prw [yt]
      pexact tb
    psubst ex
    psubst ey
    pexact rel
  · pintro ⟨hx, hy, rel⟩
    pcases orderedPair_exists(x, y) with ⟨p, pair⟩
    phave inside : p ∈ c := and_right[product(p), ⟨x, y, hx, hy, pair⟩]
    pexact ⟨p, and_right[members(p), ⟨inside, x, y, pair, rel⟩], pair⟩

/-! ## Uniqueness and construction of ordinal order types -/

/-- An element has the same index in any two ordinal enumerations of the same order. -/
fol_theorem ordinalEnumeration_index_unique (C : formula of 1) (R : formula of 2) :
    ZF ⊢ ∀ d e f g, ordinal d → ordinal e → (ordinalEnumeration C R)(d, f) →
      (ordinalEnumeration C R)(e, g) → ∀ i, i ∈ d → ∀ j x, j ∈ e →
      valueAt f i x → valueAt g j x → i = j := by
  pintro d e f g od oe first second
  pcases first with ⟨⟨_, totalF⟩, _, predF⟩
  pcases second with ⟨⟨_, totalG⟩, _, predG⟩
  pintro i hi
  pinduction i using ordinal_induction(d)
  · pexact od
  · pintro i hi ih j x hj fx gx
    phave left : ∀ u, R(u, x) ↔ ∃ l, l ∈ i ∧ valueAt f l u := predF(i, x)[hi, fx]
    phave right : ∀ u, R(u, x) ↔ ∃ l, l ∈ j ∧ valueAt g l u := predG(j, x)[hj, gx]
    papply ZF.extensionality(i, j)
    pintro k
    pconstructor
    · pintro ki
      phave kd : k ∈ d := mem_of_mem_of_ordinal(d, i, k)[od, hi, ki]
      pcases totalF(k)[kd] with ⟨t, kt, _⟩
      phave before : R(t, x) := and_right[left(t), ⟨k, ki, kt⟩]
      pcases and_left[right(t), before] with ⟨l, lj, lt⟩
      phave eq : k = l := ih(k)[ki](l, t)[mem_of_mem_of_ordinal(e, j, l)[oe, hj, lj], kt, lt]
      prw [eq]
      pexact lj
    · pintro kj
      phave ke : k ∈ e := mem_of_mem_of_ordinal(e, j, k)[oe, hj, kj]
      pcases totalG(k)[ke] with ⟨t, kt, _⟩
      phave before : R(t, x) := and_right[right(t), ⟨k, kj, kt⟩]
      pcases and_left[left(t), before] with ⟨l, li, lt⟩
      phave eq : l = k := ih(l)[li](k, t)[ke, lt, kt]
      prw [← eq]
      pexact li
  · pexact hi

fol_theorem ordinalEnumeration_unique (C : formula of 1) (R : formula of 2) :
    ZF ⊢ ∀ d e f g, ordinal d → ordinal e → (ordinalEnumeration C R)(d, f) →
      (ordinalEnumeration C R)(e, g) → d = e := by
  pintro d e f g od oe first second
  phave agree := (ordinalEnumeration_index_unique C R)(d, e, f, g)[od, oe, first, second]
  pcases first with ⟨⟨_, totalF⟩, rangeF, _⟩
  pcases second with ⟨⟨_, totalG⟩, rangeG, _⟩
  papply ZF.extensionality(d, e)
  pintro i
  pconstructor
  · pintro hi
    pcases totalF(i)[hi] with ⟨x, fx, _⟩
    phave cx : C(x) := and_right[rangeF(x), ⟨i, hi, fx⟩]
    pcases and_left[rangeG(x), cx] with ⟨j, hj, gx⟩
    phave eq : i = j := agree(i)[hi](j, x)[hj, fx, gx]
    prw [eq]
    pexact hj
  · pintro hi
    pcases totalG(i)[hi] with ⟨x, gx, _⟩
    phave cx : C(x) := and_right[rangeG(x), ⟨i, hi, gx⟩]
    pcases and_left[rangeF(x), cx] with ⟨j, hj, fx⟩
    phave eq : j = i := agree(j)[hj](i, x)[hi, fx, gx]
    prw [← eq]
    pexact hj

fol_theorem ordinalOrder_unique : ZF ⊢ ∀ r d e, ordinalOrder(r, d) → ordinalOrder(r, e) →
    d = e := by
  pintro r d e ⟨od, f, enumF⟩ ⟨oe, g, enumG⟩
  pexact (ordinalEnumeration_unique (fun x => (valueAt r x x))
      (fun x y => (valueAt r x y) ∧ ¬ x = y))(d, e, f, g)[od, oe, enumF, enumG]

/-- Transport ordinal comparison along a given injection. -/
fol_theorem exists_ordinalOrder_of_injectsInto : ZF ⊢ ∀ d a c, ordinal d →
    cartesianProduct(a, a, c) → injectsInto(d, a) → ∃ r, subset r c ∧ ordinalOrder(r, d) := by
  pintro d a c od product ⟨f, graph, into, inj⟩
  phave order : ∃ r, subset r c ∧ ∀ x y, valueAt r x y ↔ x ∈ a ∧ y ∈ a ∧
      ∃ i j, i ∈ d ∧ j ∈ d ∧ valueAt f i x ∧ valueAt f j y ∧ (i ∈ j ∨ i = j) :=
    (exists_subrelation (fun x y => ∃ i j, i ∈ d ∧ j ∈ d ∧
      valueAt f i x ∧ valueAt f j y ∧ (i ∈ j ∨ i = j)))(a, a, c)[product]
  pcases order with ⟨r, bounded, edges⟩
  phave edge : ∀ i j x y, i ∈ d → j ∈ d → valueAt f i x →
      valueAt f j y → (i ∈ j ∨ i = j) → valueAt r x y
  · pintro i j x y hi hj fx fy le
    pexact and_right[edges(x, y), ⟨into(i, x)[hi, fx], into(j, y)[hj, fy], i, j, hi, hj, fx, fy,
        le⟩]
  pexists r
  pconstructor
  · pexact bounded
  pconstructor
  · pexact od
  pexists f
  pconstructor
  · pexact graph
  pconstructor
  · pintro x
    pconstructor
    · pintro loop
      pcases and_left[edges(x, x), loop] with ⟨_, _, i, j, hi, _, fx, _⟩
      pexact ⟨i, hi, fx⟩
    · pintro ⟨i, hi, fx⟩
      pexact edge(i, i, x, x)[hi, hi, fx, fx, or_right[rfl]]
  · pintro i x hi fx t
    pconstructor
    · pintro ⟨related, ne⟩
      pcases and_left[edges(t, x), related] with ⟨_, _, j, k, hj, hk, ft, fk, le⟩
      phave eq : k = i := inj(k, i, x)[hk, hi, fk, fx]
      pcases le with lt | same
      · prw [eq] at lt
        pexact ⟨j, lt, ft⟩
      · prw [same] at ft
        pexact false_elim[ne[valueAt_unique(f, d, k, t, x)[graph, hk, ft, fk]]]
    · pintro ⟨j, ji, ft⟩
      phave hj : j ∈ d := mem_of_mem_of_ordinal(d, i, j)[od, hi, ji]
      pconstructor
      · pexact edge(j, i, t, x)[hj, hi, ft, fx, or_left[ji]]
      · pintro eq
        prw [eq] at ft
        phave same : j = i := inj(j, i, x)[hj, hi, ft, fx]
        prw [same] at ji
        pexact not_mem_self(i)[ji]

end ZF

end FOL

end
