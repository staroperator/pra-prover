module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF

/-!
# Functions as sets of ordered pairs

- `orderedPair x y p` specifies the Kuratowski pair p = {{x}, {x, y}}.
- `cartesianProduct(a, b, p)` collects all ordered pairs `(x, y)` with `x ∈ a` and `y ∈ b`.
- `valueAt f x y` says that the pair (x, y) belongs to the graph f.
- `functionOn f d` requires a graph with domain d and exactly one value at each input.
- `injectiveGraph(f, a, b)`, `surjectiveGraph(f, a, b)`, and `bijectiveGraph(f, a, b)` say that
  `f` is an injection, a surjection, or a bijection from `a` to `b`.
- `iUnion h d b` specifies the indexed union `b = ⋃_{i ∈ d} h(i)`.
- `iProduct(h, d, p)` specifies the indexed product `p = ∏_{i ∈ d} h(i)`.
- `graphRestriction(h, d, k)` restricts a graph `h` to domain `d`.
-/

pra

namespace FOL

namespace SetTheory

fol_def orderedPair over SetTheory : term → term → term → formula := fun x y p =>
  ∃ s t, unorderedPair x x s ∧ unorderedPair x y t ∧ unorderedPair s t p

/-- Every member of `p` is an ordered pair from `a × b`, and every such pair belongs to `p`. -/
fol_def cartesianProduct over SetTheory : formula of 3 := fun a b p =>
  ∀ c, c ∈ p ↔ ∃ x y, x ∈ a ∧ y ∈ b ∧ orderedPair x y c

fol_def valueAt over SetTheory : term → term → term → formula := fun f x y =>
  ∃ p, p ∈ f ∧ orderedPair x y p

fol_def functionOn over SetTheory : term → term → formula := fun f d =>
  (∀ p, p ∈ f → ∃ x y, x ∈ d ∧ orderedPair x y p) ∧
  ∀ x, x ∈ d → ∃ y, valueAt f x y ∧ ∀ z, valueAt f x z → z = y

/-- The graph `f` gives an injection from `a` into `b`. -/
fol_def injectiveGraph over SetTheory : formula of 3 := fun f a b =>
  functionOn f a ∧
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) ∧
    ∀ x z y, x ∈ a → z ∈ a → valueAt f x y → valueAt f z y → x = z

/-- The graph `f` gives a surjection from `a` onto `b`. -/
fol_def surjectiveGraph over SetTheory : formula of 3 := fun f a b =>
  functionOn f a ∧
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) ∧
    ∀ y, y ∈ b → ∃ x, x ∈ a ∧ valueAt f x y

/-- The graph `f` gives a bijection from `a` onto `b`. -/
fol_def bijectiveGraph over SetTheory : formula of 3 := fun f a b =>
  functionOn f a ∧
    (∀ x y, x ∈ a → valueAt f x y → y ∈ b) ∧
    ∀ y, y ∈ b → ∃ x, x ∈ a ∧ valueAt f x y ∧
      ∀ z, z ∈ a → valueAt f z y → z = x

/-- The set `b` is the union of the values of `h` at indices in `beta`. -/
fol_def iUnion over SetTheory : term → term → term → formula := fun h beta b =>
  ∀ x, x ∈ b ↔ ∃ i a, i ∈ beta ∧ valueAt h i a ∧ x ∈ a

/-- The members of `p` are the functions `s` on `d` whose value at each index `i` belongs to
the value of `h` at `i`. -/
fol_def iProduct over SetTheory : formula of 3 := fun h d p =>
  ∀ s, s ∈ p ↔ functionOn s d ∧ ∀ i x, i ∈ d → valueAt h i x → ∃ y, valueAt s i y ∧ y ∈ x

/-- The graph k agrees with h on d and has domain d. -/
fol_def graphRestriction over SetTheory : formula of 3 := fun h d k =>
  functionOn k d ∧ ∀ i a, i ∈ d → (valueAt k i a ↔ valueAt h i a)

end SetTheory

end FOL

end
