module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF

/-!
# Functions as sets of ordered pairs

- `orderedPair(x, y, p)` specifies the Kuratowski pair p = {{x}, {x, y}}.
- `cartesianProduct(a, b, p)` collects all ordered pairs `(x, y)` with `x ∈ a` and `y ∈ b`.
- `valueAt(f, x, y)` says that the pair (x, y) belongs to the graph f.
- `functionOn(f, d)` requires a graph with domain d and exactly one value at each input.
- `iUnion(h, d, b)` specifies the indexed union `b = ⋃_{i ∈ d} h(i)`.
- `graphRestriction(h, d, k)` restricts a graph `h` to domain `d`.
-/

pra

namespace FOL

namespace SetTheory

fol_def orderedPair over SetTheory : formula of 3 := fun x y p =>
  ∃ s t, unorderedPair(x, x, s) ∧ unorderedPair(x, y, t) ∧ unorderedPair(s, t, p)

/-- Every member of `p` is an ordered pair from `a × b`, and every such pair belongs to `p`. -/
fol_def cartesianProduct over SetTheory : formula of 3 := fun a b p =>
  ∀ c, c ∈ p ↔ ∃ x y, x ∈ a ∧ y ∈ b ∧ orderedPair(x, y, c)

fol_def valueAt over SetTheory : formula of 3 := fun f x y =>
  ∃ p, p ∈ f ∧ orderedPair(x, y, p)

fol_def functionOn over SetTheory : formula of 2 := fun f d =>
  (∀ p, p ∈ f → ∃ x y, x ∈ d ∧ orderedPair(x, y, p)) ∧
  ∀ x, x ∈ d → ∃ y, valueAt(f, x, y) ∧ ∀ z, valueAt(f, x, z) → z = y

/-- The set `b` is the union of the values of `h` at indices in `beta`. -/
fol_def iUnion over SetTheory : formula of 3 := fun h beta b =>
  ∀ x, x ∈ b ↔ ∃ i a, i ∈ beta ∧ valueAt(h, i, a) ∧ x ∈ a

/-- The graph k agrees with h on d and has domain d. -/
fol_def graphRestriction over SetTheory : formula of 3 := fun h d k =>
  functionOn(k, d) ∧ ∀ i a, i ∈ d → (valueAt(k, i, a) ↔ valueAt(h, i, a))

end SetTheory

end FOL

end
