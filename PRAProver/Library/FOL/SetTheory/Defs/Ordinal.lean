module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF

/-!
# Von Neumann ordinals

- `transitive` says that a set contains every member of each of its elements.
- `ordinal` describes a transitive set of transitive sets. In ZF these are the ordinals.
- `limitOrdinal` and `finiteOrdinal` classify nonzero limit ordinals and finite ordinals.
-/

pra

namespace FOL

namespace SetTheory

fol_def transitive over SetTheory : formula of 1 := fun a =>
  ∀ x y, x ∈ a → y ∈ x → y ∈ a

fol_def ordinal over SetTheory : formula of 1 := fun a =>
  transitive(a) ∧ ∀ x, x ∈ a → transitive(x)

fol_def limitOrdinal over SetTheory : formula of 1 := fun a =>
  ordinal(a) ∧ (∃ x, x ∈ a) ∧ ¬ (∃ b, successor(b, a))

/-- An ordinal is finite when neither it nor any earlier ordinal is a nonzero limit. -/
fol_def finiteOrdinal over SetTheory : formula of 1 := fun n =>
  ordinal(n) ∧ ∀ k, (k ∈ n ∨ k = n) → (isEmpty(k) ∨ ∃ j, successor(j, k))

end SetTheory

end FOL

end
