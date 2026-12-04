module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Defs.Order

/-!
# The axiom of choice

This module formulates the axiom of choice and statements equivalent to it in the membership
language, and defines `ZFC`:

- `SetTheory.choiceFunction(a, f)` says that `f` is a function with domain `a` whose value at each
  member `x` of `a` belongs to `x`.
- `SetTheory.AC` asserts that every family of nonempty sets has a choice function (allowing an
  empty family or overlapping members).
- `SetTheory.subsetChoiceFunction(a, f)` says that `f` assigns to every nonempty subset `b` of `a`
  a unique element belonging to `b`.
- `SetTheory.wellOrderingTheorem` asserts that every set has a well-order.
- `SetTheory.zornLemma` asserts that a partially ordered set has a maximal member when each of
  its chains has an upper bound.
- `SetTheory.cardinalComparability` asserts that of any two sets, one injects into the other.
- `SetTheory.infiniteSquareEquinumerous` asserts that every infinite set is equinumerous with
  its Cartesian square.
- `ZFC` is Zermelo–Fraenkel set theory with the axiom of choice, extending `ZF` by the sentence
  `SetTheory.AC` (`ZFC.choice`), with `ZFC.AC` and `ZF.subtheory_ZFC`.
-/

pra

namespace FOL

namespace SetTheory

/-- A graph `f` is a choice function on a family `a` if `f` has domain `a` and its value at each
member `x` of `a` belongs to `x`. -/
fol_def choiceFunction over SetTheory : formula of 2 := fun a f =>
  functionOn f a ∧ ∀ x, x ∈ a → ∃ y, valueAt f x y ∧ y ∈ x

/-- The axiom of choice: every family `a` of nonempty sets has a choice function, even when `a`
is empty or its members overlap. -/
fol_def AC over SetTheory : formula :=
  ∀ a, (∀ x, x ∈ a → ∃ u, u ∈ x) → ∃ f, choiceFunction(a, f)

/-- A graph `f` selects a unique member from every nonempty subset `b` of `a`. -/
fol_def subsetChoiceFunction over SetTheory : formula of 2 := fun a f =>
  ∀ b, nonempty(b) ∧ subset b a → ∃ x,
    valueAt f b x ∧ x ∈ b ∧ ∀ y, valueAt f b y → y = x

/-! ## Statements equivalent to the axiom of choice

`ZF` proves that each sentence below is equivalent to `AC`. -/

/-- Every set has a well-order. -/
fol_def wellOrderingTheorem over SetTheory : formula :=
  ∀ a, ∃ r, wellOrder(r, a)

/-- Zorn's lemma: if every chain `c` in a partially ordered set `a` has an upper bound in `a`,
then `a` has a maximal member `m`, one with no member of `a` strictly above it. The empty chain
is included, so its upper bound gives a member of `a`. -/
fol_def zornLemma over SetTheory : formula :=
  ∀ a r, partialOrder(r, a) →
    (∀ c, subset c a → chain(r, c) → ∃ u, u ∈ a ∧ ∀ x, x ∈ c → valueAt r x u) →
    ∃ m, m ∈ a ∧ ∀ x, x ∈ a → valueAt r m x → x = m

/-- Of any two sets, one injects into the other. -/
fol_def cardinalComparability over SetTheory : formula :=
  ∀ a b, injectsInto(a, b) ∨ injectsInto(b, a)

/-- Every infinite set `a` is equinumerous with its Cartesian square `c`. -/
fol_def infiniteSquareEquinumerous over SetTheory : formula :=
  ∀ a c, infinite(a) → cartesianProduct(a, a, c) → equinumerous(c, a)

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
