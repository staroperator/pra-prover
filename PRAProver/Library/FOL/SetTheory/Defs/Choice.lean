module

public import PRAProver.Library.FOL.SetTheory.Defs.Function

/-!
# The axiom of choice

This module formulates the axiom of choice in the membership language and defines `ZFC`:

- `SetTheory.choiceFunction(a, f)` says that `f` is a function with domain `a` whose value at each
  member `x` of `a` belongs to `x`.
- `SetTheory.AC` asserts that every family of nonempty sets has a choice function (allowing an
  empty family or overlapping members).
- `SetTheory.subsetChoiceFunction(a, f)` says that `f` assigns to every nonempty subset `b` of `a`
  a unique element belonging to `b`.
- `ZFC` is Zermelo–Fraenkel set theory with the axiom of choice, extending `ZF` by the sentence
  `SetTheory.AC` (`ZFC.choice`), with `ZFC.AC` and `ZF.subtheory_ZFC`.
-/

pra

namespace FOL

namespace SetTheory

/-- A graph `f` is a choice function on a family `a` if `f` has domain `a` and its value at each
member `x` of `a` belongs to `x`. -/
fol_def choiceFunction over SetTheory : formula of 2 := fun a f =>
  functionOn(f, a) ∧ ∀ x, x ∈ a → ∃ y, valueAt(f, x, y) ∧ y ∈ x

/-- The axiom of choice: every family `a` of nonempty sets has a choice function, even when `a`
is empty or its members overlap. -/
fol_def AC over SetTheory : formula :=
  ∀ a, (∀ x, x ∈ a → ∃ u, u ∈ x) → ∃ f, choiceFunction(a, f)

/-- A graph `f` selects a unique member from every nonempty subset `b` of `a`. -/
fol_def subsetChoiceFunction over SetTheory : formula of 2 := fun a f =>
  ∀ b, nonempty(b) ∧ subset(b, a) → ∃ x,
    valueAt(f, b, x) ∧ x ∈ b ∧ ∀ y, valueAt(f, b, y) → y = x

end SetTheory

/-- Zermelo–Fraenkel set theory with the axiom of choice (`ZFC`), extending `ZF` with
`SetTheory.AC`. -/
fol_theory ZFC over SetTheory extends ZF where
  /-- Every family of nonempty sets has a choice function (`SetTheory.AC`). -/
  axiom choice := SetTheory.AC

namespace ZFC

fol_theorem AC : ZFC ⊢ SetTheory.AC := by
  pexact ZFC.choice

end ZFC

namespace ZF

/-- Every theorem of `ZF` is a theorem of `ZFC`. -/
theorem subtheory_ZFC : Subtheory SetTheory.language isAxiom ZFC.isAxiom :=
  subtheory_of_axiom_inclusion SetTheory.language isAxiom ZFC.isAxiom ZFC.isAxiom_of_parent

end ZF

end FOL

end
