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
  · pintro bij
    pcases bij with ⟨graph, into, onto⟩
    pconstructor
    · pconstructor
      · pexact graph
      · pconstructor
        · pexact into
        · pintro x z y xa za fx fz
          phave preimage : ∃ t, t ∈ a ∧ valueAt f t y ∧ ∀ l, l ∈ a → valueAt f l y → l = t
          · papply onto[y]
            papply into[x, y]
            · pexact xa
            · pexact fx
          pcases preimage with ⟨t, _, _, unique⟩
          phave xt : x = t
          · papply unique[x]
            · pexact xa
            · pexact fx
          phave zt : z = t
          · papply unique[z]
            · pexact za
            · pexact fz
          prw [xt, zt]
    · pconstructor
      · pexact graph
      · pconstructor
        · pexact into
        · pintro y yb
          phave preimage : ∃ t, t ∈ a ∧ valueAt f t y ∧ ∀ l, l ∈ a → valueAt f l y → l = t
          · papply onto[y]
            pexact yb
          pcases preimage with ⟨t, ta, ft, _⟩
          pexists t
          pconstructor
          · pexact ta
          · pexact ft
  · pintro both
    pcases both with ⟨⟨graph, into, injective⟩, _, _, onto⟩
    pconstructor
    · pexact graph
    · pconstructor
      · pexact into
      · pintro y yb
        phave preimage : ∃ x, x ∈ a ∧ valueAt f x y
        · papply onto[y]
          pexact yb
        pcases preimage with ⟨x, xa, fx⟩
        pexists x
        pconstructor
        · pexact xa
        · pconstructor
          · pexact fx
          · pintro z za fz
            papply injective[z, x, y]
            · pexact za
            · pexact xa
            · pexact fz
            · pexact fx

/-- A function from `a` to `b` with a left inverse `g` on `b` is an injection. -/
fol_theorem injectiveGraph_of_leftInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) → functionOn g b → leftInverse(g, f) →
    injectiveGraph(f, a, b) := by
  pintro f g a b graph into gGraph leftInv
  pconstructor
  · pexact graph
  · pconstructor
    · pexact into
    · pintro x z y xa za fx fz
      papply valueAt_unique[g, b, y, x, z]
      · pexact gGraph
      · papply into[x, y]
        · pexact xa
        · pexact fx
      · papply leftInv[x, y]
        pexact fx
      · papply leftInv[z, y]
        pexact fz

/-- A function from `a` to `b` with a right inverse `g` on `b` is a surjection. -/
fol_theorem surjectiveGraph_of_rightInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) → functionOn g b → rightInverse(g, f) →
    surjectiveGraph(f, a, b) := by
  pintro f g a b graph into gGraph rightInv
  pconstructor
  · pexact graph
  · pconstructor
    · pexact into
    · pintro y yb
      phave entry : ∃ x, valueAt g y x ∧ ∀ t, valueAt g y t → t = x
      · pcases gGraph with ⟨_, total⟩
        papply total[y]
        pexact yb
      pcases entry with ⟨x, gx, _⟩
      phave fx : valueAt f x y
      · papply rightInv[y, x]
        pexact gx
      pexists x
      pconstructor
      · papply mem_of_valueAt[f, a, x, y]
        · pexact graph
        · pexact fx
      · pexact fx

/-- A right inverse `g` on `b` of a function `f` on `a` is an injection from `b` into `a`. -/
fol_theorem injectiveGraph_of_rightInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    functionOn g b → rightInverse(g, f) → injectiveGraph(g, b, a) := by
  pintro f g a b graph gGraph rightInv
  phave back : ∀ y x, valueAt g y x → valueAt f x y
  · pintro y x gx
    papply rightInv[y, x]
    pexact gx
  phave domain : ∀ y x, valueAt g y x → x ∈ a
  · pintro y x gx
    papply mem_of_valueAt[f, a, x, y]
    · pexact graph
    · papply back[y, x]
      pexact gx
  pconstructor
  · pexact gGraph
  · pconstructor
    · pintro y x yb gx
      papply domain[y, x]
      pexact gx
    · pintro y z x yb zb gy gz
      papply valueAt_unique[f, a, x, y, z]
      · pexact graph
      · papply domain[y, x]
        pexact gy
      · papply back[y, x]
        pexact gy
      · papply back[z, x]
        pexact gz

/-- A left inverse `g` on `b` of a function `f` on `a`, with values in `a`, maps `b` onto
`a`. -/
fol_theorem surjectiveGraph_of_leftInverse : ZF ⊢ ∀ f g a b, functionOn f a →
    functionOn g b → (∀ y x, y ∈ b → valueAt g y x → x ∈ a) → leftInverse(g, f) →
    surjectiveGraph(g, b, a) := by
  pintro f g a b graph gGraph into leftInv
  pconstructor
  · pexact gGraph
  · pconstructor
    · pexact into
    · pintro x xa
      phave entry : ∃ y, valueAt f x y ∧ ∀ t, valueAt f x t → t = y
      · pcases graph with ⟨_, total⟩
        papply total[x]
        pexact xa
      pcases entry with ⟨y, fx, _⟩
      phave gy : valueAt g y x
      · papply leftInv[x, y]
        pexact fx
      pexists y
      pconstructor
      · papply mem_of_valueAt[g, b, y, x]
        · pexact gGraph
        · pexact gy
      · pexact gy

/-- An injection `f` from a nonempty set `a` into `b` has a left inverse on `b` with values in
`a`. At a point outside the range of `f`, the left inverse takes a fixed member of `a`. -/
fol_theorem exists_leftInverse_of_injectiveGraph : ZF ⊢ ∀ f a b, injectiveGraph(f, a, b) →
    nonempty(a) → ∃ g, functionOn g b ∧ (∀ y x, y ∈ b → valueAt g y x → x ∈ a) ∧
      leftInverse(g, f) := by
  pintro f a b injection inhabited
  pcases injection with ⟨graph, into, injective⟩
  pcases inhabited with ⟨start, startA⟩
  phave construction : ∃ g, functionOn g b ∧ ∀ y x, valueAt g y x ↔
      (x ∈ a ∧ valueAt f x y ∨ (¬ ∃ z, z ∈ a ∧ valueAt f z y) ∧ x = start) ∧ y ∈ b
  · papply (functionGraph_exists (fun y x =>
      x ∈ a ∧ valueAt f x y ∨ (¬ ∃ z, z ∈ a ∧ valueAt f z y) ∧ x = start))[b]
    pintro y yb
    phave cases : (∃ z, z ∈ a ∧ valueAt f z y) ∨ ¬ ∃ z, z ∈ a ∧ valueAt f z y
    · pcontradiction
      pintro neither
      papply neither
      pright
      pintro reached
      papply neither
      pleft
      pexact reached
    pcases cases with ⟨x, xa, fx⟩ | unreached
    · pexists x
      pconstructor
      · pleft
        pconstructor
        · pexact xa
        · pexact fx
      · pintro t other
        pcases other with ⟨ta, ft⟩ | ⟨unreached, _⟩
        · papply injective[t, x, y]
          · pexact ta
          · pexact xa
          · pexact ft
          · pexact fx
        · pexfalso
          papply unreached
          pexists x
          pconstructor
          · pexact xa
          · pexact fx
    · pexists start
      pconstructor
      · pright
        pconstructor
        · pexact unreached
        · prefl
      · pintro t other
        pcases other with ⟨ta, ft⟩ | ⟨_, eq⟩
        · pexfalso
          papply unreached
          pexists t
          pconstructor
          · pexact ta
          · pexact ft
        · pexact eq
  pcases construction with ⟨g, gGraph, values⟩
  pexists g
  pconstructor
  · pexact gGraph
  · pconstructor
    · pintro y x yb gx
      phave parts :
          (x ∈ a ∧ valueAt f x y ∨ (¬ ∃ z, z ∈ a ∧ valueAt f z y) ∧ x = start) ∧ y ∈ b
      · papply values[y, x]
        pexact gx
      pcases parts with ⟨side, _⟩
      pcases side with ⟨xa, _⟩ | ⟨_, eq⟩
      · pexact xa
      · prw [eq]
        pexact startA
    · pintro x y fx
      phave xa : x ∈ a
      · papply mem_of_valueAt[f, a, x, y]
        · pexact graph
        · pexact fx
      papply values[y, x]
      pconstructor
      · pleft
        pconstructor
        · pexact xa
        · pexact fx
      · papply into[x, y]
        · pexact xa
        · pexact fx

/-- A bijection `f` from `a` onto `b` has an inverse: a bijection from `b` onto `a` that is both
a left and a right inverse of `f`. -/
fol_theorem exists_inverse_of_bijectiveGraph : ZF ⊢ ∀ f a b, bijectiveGraph(f, a, b) →
    ∃ g, bijectiveGraph(g, b, a) ∧ leftInverse(g, f) ∧ rightInverse(g, f) := by
  pintro f a b bij
  pcases bij with ⟨graph, into, onto⟩
  phave inverse : ∃ g, functionOn g b ∧ ∀ y x,
      valueAt g y x ↔ (x ∈ a ∧ valueAt f x y) ∧ y ∈ b
  · papply (functionGraph_exists (fun y x => x ∈ a ∧ valueAt f x y))[b]
    pintro y yb
    phave preimage : ∃ x, x ∈ a ∧ valueAt f x y ∧
        ∀ z, z ∈ a → valueAt f z y → z = x
    · papply onto[y]
      pexact yb
    pcases preimage with ⟨x, xa, fx, unique⟩
    pexists x
    pconstructor
    · pconstructor
      · pexact xa
      · pexact fx
    · pintro z entry
      pcases entry with ⟨za, fz⟩
      papply unique[z]
      · pexact za
      · pexact fz
  pcases inverse with ⟨g, gGraph, values⟩
  phave back : ∀ y x, valueAt g y x → valueAt f x y
  · pintro y x gx
    phave reverse : (x ∈ a ∧ valueAt f x y) ∧ y ∈ b
    · papply values[y, x]
      pexact gx
    pcases reverse with ⟨⟨_, fx⟩, _⟩
    pexact fx
  phave forth : ∀ x y, valueAt f x y → valueAt g y x
  · pintro x y fx
    phave xa : x ∈ a
    · papply mem_of_valueAt[f, a, x, y]
      · pexact graph
      · pexact fx
    papply values[y, x]
    pconstructor
    · pconstructor
      · pexact xa
      · pexact fx
    · papply into[x, y]
      · pexact xa
      · pexact fx
  pexists g
  pconstructor
  · pconstructor
    · pexact gGraph
    · pconstructor
      · pintro y x yb gx
        papply mem_of_valueAt[f, a, x, y]
        · pexact graph
        · papply back[y, x]
          pexact gx
      · pintro x xa
        phave entry : ∃ y, valueAt f x y ∧ ∀ z, valueAt f x z → z = y
        · pcases graph with ⟨_, total⟩
          papply total[x]
          pexact xa
        pcases entry with ⟨y, fx, unique⟩
        pexists y
        pconstructor
        · papply into[x, y]
          · pexact xa
          · pexact fx
        · pconstructor
          · papply forth[x, y]
            pexact fx
          · pintro z zb gz
            papply unique[z]
            papply back[z, x]
            pexact gz
  · pconstructor
    · pexact forth
    · pexact back

end ZF

end FOL

end
