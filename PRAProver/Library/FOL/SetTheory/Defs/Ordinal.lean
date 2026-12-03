module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF

/-!
# Von Neumann ordinals

- `transitive` says that a set contains every member of each of its elements.
- `ordinal` describes a transitive set of transitive sets. In ZF these are the ordinals.
- `limitOrdinal` and `finiteOrdinal` classify nonzero limit ordinals and finite ordinals.
- `omega(w)` says that the members of w are exactly the finite ordinals.
-/

pra

namespace FOL

namespace SetTheory

fol_def transitive over SetTheory : term → formula := fun a =>
  ∀ x y, x ∈ a → y ∈ x → y ∈ a

fol_def ordinal over SetTheory : term → formula := fun a =>
  (transitive a) ∧ ∀ x, x ∈ a → (transitive x)

fol_def limitOrdinal over SetTheory : term → formula := fun a =>
  (ordinal a) ∧ (∃ x, x ∈ a) ∧ ¬ ∃ b, (successor b a)

/-- An ordinal is finite when neither it nor any earlier ordinal is a nonzero limit. -/
fol_def finiteOrdinal over SetTheory : term → formula := fun n =>
  (ordinal n) ∧ ∀ k, k ∈ n ∨ k = n → (empty k) ∨ ∃ j, (successor j k)

/-- The set of all finite von Neumann ordinals. -/
fol_def omega over SetTheory : formula of 1 := fun w =>
  ∀ n, n ∈ w ↔ (finiteOrdinal n)

fol_def leastOrdinal over SetTheory (P : formula of 1) : formula of 1 := fun i =>
  (ordinal i) ∧ P(i) ∧ ∀ j, j ∈ i → ¬ P(j)

end SetTheory

end FOL

end
