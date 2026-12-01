module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF

/-!
# Functions as sets of ordered pairs

- `orderedPair(x, y, p)` specifies the Kuratowski pair p = {{x}, {x, y}}.
- `valueAt(f, x, y)` says that the pair (x, y) belongs to the graph f.
- `functionOn(f, d)` requires a graph with domain d and exactly one value at each input.
-/

pra

namespace FOL

namespace SetTheory

fol_def orderedPair over SetTheory : formula of 3 := fun x y p =>
  ∃ s t, unorderedPair(x, x, s) ∧ unorderedPair(x, y, t) ∧ unorderedPair(s, t, p)

fol_def valueAt over SetTheory : formula of 3 := fun f x y =>
  ∃ p, p ∈ f ∧ orderedPair(x, y, p)

fol_def functionOn over SetTheory : formula of 2 := fun f d =>
  (∀ p, p ∈ f → ∃ x y, x ∈ d ∧ orderedPair(x, y, p)) ∧
  ∀ x, x ∈ d → ∃ y, valueAt(f, x, y) ∧ ∀ z, valueAt(f, x, z) → z = y

end SetTheory

end FOL

end
