module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function

/-!
# Injections, surjections, and inverses

Basic facts about function graphs, proved in `ZF` without the axiom of choice. A graph `g` is a
left inverse of `f` when `g(f(x)) = x` on the domain of `f`, and a right inverse of `f` when
`f(g(y)) = y` on the domain of `g`.

- `bijectiveGraph_iff_injectiveGraph_and_surjectiveGraph`: a bijection is a function that is
  both an injection and a surjection.
- `injectiveGraph_of_leftInverse` and `surjectiveGraph_of_rightInverse`: a function with a left
  inverse is an injection, and a function with a right inverse is a surjection.
- `injectiveGraph_of_rightInverse` and `surjectiveGraph_of_leftInverse`: a right inverse of a
  function is an injection in the opposite direction, and a left inverse is a surjection in the
  opposite direction.
- `exists_leftInverse_of_injectiveGraph`: an injection from a nonempty set has a left inverse.
- `exists_inverse_of_bijectiveGraph`: a bijection has an inverse bijection, which is a left and
  a right inverse.

The statement that every surjection has a right inverse is equivalent to the axiom of choice.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-- A bijection from `a` onto `b` is a function that is both an injection and a surjection. -/
fol_theorem bijectiveGraph_iff_injectiveGraph_and_surjectiveGraph : ZF ⊢ ∀ f a b,
    bijectiveGraph(f, a, b) ↔ injectiveGraph(f, a, b) ∧ surjectiveGraph(f, a, b) := by
  pintro f a b
  pconstructor
  · pintro ⟨graph, into, onto⟩
    pconstructor
    · pconstructor
      · pexact graph
      pconstructor
      · pexact into
      pintro x z y xa za fx fz
      pcases onto(y)[into(x, y)[xa, fx]] with ⟨t, _, _, unique⟩
      prw [unique(x)[xa, fx], unique(z)[za, fz]]
    · pconstructor
      · pexact graph
      pconstructor
      · pexact into
      pintro y yb
      pcases onto(y)[yb] with ⟨t, ta, ft, _⟩
      pexact ⟨t, ta, ft⟩
  · pintro ⟨⟨graph, into, injective⟩, _, _, onto⟩
    pconstructor
    · pexact graph
    pconstructor
    · pexact into
    pintro y yb
    pcases onto(y)[yb] with ⟨x, xa, fx⟩
    pexists x
    pconstructor
    · pexact xa
    pconstructor
    · pexact fx
    pintro z za fz
    pexact injective(z, x, y)[za, xa, fz, fx]

/-- A function from `a` to `b` with a left inverse `g` on `b` is an injection. -/
fol_theorem injectiveGraph_of_leftInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) → functionOn g b → leftInverse(g, f) →
    injectiveGraph(f, a, b) := by
  pintro f g a b graph into gGraph leftInv
  pconstructor
  · pexact graph
  pconstructor
  · pexact into
  pintro x z y xa za fx fz
  pexact valueAt_unique(g, b, y, x, z)[gGraph, into(x, y)[xa, fx], leftInv(x, y)[fx],
      leftInv(z, y)[fz]]

/-- A function from `a` to `b` with a right inverse `g` on `b` is a surjection. -/
fol_theorem surjectiveGraph_of_rightInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) → functionOn g b → rightInverse(g, f) →
    surjectiveGraph(f, a, b) := by
  pintro f g a b graph into gGraph rightInv
  pconstructor
  · pexact graph
  pconstructor
  · pexact into
  pintro y yb
  pcases and_right[gGraph](y)[yb] with ⟨x, gx, _⟩
  phave fx : valueAt f x y := rightInv(y, x)[gx]
  pexact ⟨x, mem_of_valueAt(f, a, x, y)[graph, fx], fx⟩

/-- A right inverse `g` on `b` of a function `f` on `a` is an injection from `b` into `a`. -/
fol_theorem injectiveGraph_of_rightInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    functionOn g b → rightInverse(g, f) → injectiveGraph(g, b, a) := by
  pintro f g a b graph gGraph rightInv
  phave domain : ∀ y x, valueAt g y x → x ∈ a
  · pintro y x gx
    pexact mem_of_valueAt(f, a, x, y)[graph, rightInv(y, x)[gx]]
  pconstructor
  · pexact gGraph
  pconstructor
  · pintro y x yb gx
    pexact domain(y, x)[gx]
  pintro y z x yb zb gy gz
  pexact valueAt_unique(f, a, x, y, z)[graph, domain(y, x)[gy], rightInv(y, x)[gy],
      rightInv(z, x)[gz]]

/-- A left inverse `g` on `b` of a function `f` on `a`, with values in `a`, maps `b` onto
`a`. -/
fol_theorem surjectiveGraph_of_leftInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    functionOn g b → (∀ y x, y ∈ b → valueAt g y x → x ∈ a) → leftInverse(g, f) →
    surjectiveGraph(g, b, a) := by
  pintro f g a b graph gGraph into leftInv
  pconstructor
  · pexact gGraph
  pconstructor
  · pexact into
  pintro x xa
  pcases and_right[graph](x)[xa] with ⟨y, fx, _⟩
  phave gy : valueAt g y x := leftInv(x, y)[fx]
  pexact ⟨y, mem_of_valueAt(g, b, y, x)[gGraph, gy], gy⟩

/-- An injection `f` from a nonempty set `a` into `b` has a left inverse on `b` with values in
`a`. At a point outside the range of `f`, the left inverse takes a fixed member of `a`. -/
fol_theorem exists_leftInverse_of_injectiveGraph : ZF ⊢ ∀ f a b, injectiveGraph(f, a, b) →
    nonempty(a) → ∃ g, functionOn g b ∧ (∀ y x, y ∈ b → valueAt g y x → x ∈ a) ∧
      leftInverse(g, f) := by
  pintro f a b ⟨graph, into, injective⟩ ⟨start, startA⟩
  phave construction : ∃ g, functionOn g b ∧ ∀ y x, valueAt g y x ↔
      (x ∈ a ∧ valueAt f x y ∨ (¬ ∃ z, z ∈ a ∧ valueAt f z y) ∧ x = start) ∧ y ∈ b
  · papply (functionGraph_exists (fun y x =>
      x ∈ a ∧ valueAt f x y ∨ (¬ ∃ z, z ∈ a ∧ valueAt f z y) ∧ x = start))(b)
    pintro y yb
    phave cases : (∃ z, z ∈ a ∧ valueAt f z y) ∨ ¬ ∃ z, z ∈ a ∧ valueAt f z y
    · pcontradiction
      pintro neither
      pexact and_left[neither, and_right[neither]]
    pcases cases with ⟨x, xa, fx⟩ | unreached
    · pexists x
      pconstructor
      · pexact or_left[⟨xa, fx⟩]
      pintro t (⟨ta, ft⟩ | ⟨unreached, _⟩)
      · pexact injective(t, x, y)[ta, xa, ft, fx]
      · pexact false_elim[unreached[⟨x, xa, fx⟩]]
    · pexists start
      pconstructor
      · pexact or_right[⟨unreached, rfl⟩]
      pintro t (⟨ta, ft⟩ | ⟨_, eq⟩)
      · pexact false_elim[unreached[⟨t, ta, ft⟩]]
      · pexact eq
  pcases construction with ⟨g, gGraph, values⟩
  pexists g
  pconstructor
  · pexact gGraph
  pconstructor
  · pintro y x yb gx
    pcases and_left[and_left[values(y, x), gx]] with ⟨xa, _⟩ | ⟨_, eq⟩
    · pexact xa
    · prw [eq]
      pexact startA
  pintro x y fx
  phave xa : x ∈ a := mem_of_valueAt(f, a, x, y)[graph, fx]
  pexact and_right[values(y, x), ⟨or_left[⟨xa, fx⟩], into(x, y)[xa, fx]⟩]

/-- A bijection `f` from `a` onto `b` has an inverse: a bijection from `b` onto `a` that is both
a left and a right inverse of `f`. -/
fol_theorem exists_inverse_of_bijectiveGraph : ZF ⊢ ∀ f a b, bijectiveGraph(f, a, b) →
    ∃ g, bijectiveGraph(g, b, a) ∧ leftInverse(g, f) ∧ rightInverse(g, f) := by
  pintro f a b ⟨graph, into, onto⟩
  phave inverse : ∃ g, functionOn g b ∧ ∀ y x,
      valueAt g y x ↔ (x ∈ a ∧ valueAt f x y) ∧ y ∈ b
  · papply (functionGraph_exists (fun y x => x ∈ a ∧ valueAt f x y))(b)
    pintro y yb
    pcases onto(y)[yb] with ⟨x, xa, fx, unique⟩
    pexists x
    pconstructor
    · pexact ⟨xa, fx⟩
    pintro z ⟨za, fz⟩
    pexact unique(z)[za, fz]
  pcases inverse with ⟨g, gGraph, values⟩
  phave back : ∀ y x, valueAt g y x → valueAt f x y
  · pintro y x gx
    pexact and_right[and_left[and_left[values(y, x), gx]]]
  phave forth : ∀ x y, valueAt f x y → valueAt g y x
  · pintro x y fx
    phave xa : x ∈ a := mem_of_valueAt(f, a, x, y)[graph, fx]
    pexact and_right[values(y, x), ⟨⟨xa, fx⟩, into(x, y)[xa, fx]⟩]
  pexists g
  pconstructor
  · pconstructor
    · pexact gGraph
    pconstructor
    · pintro y x yb gx
      pexact mem_of_valueAt(f, a, x, y)[graph, back(y, x)[gx]]
    pintro x xa
    pcases and_right[graph](x)[xa] with ⟨y, fx, unique⟩
    pexists y
    pconstructor
    · pexact into(x, y)[xa, fx]
    pconstructor
    · pexact forth(x, y)[fx]
    pintro z zb gz
    pexact unique(z)[back(z, x)[gz]]
  pexact ⟨forth, back⟩

end ZF

end FOL

end
