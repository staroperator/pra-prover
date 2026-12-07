module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal
public import PRAProver.Library.FOL.SetTheory.Defs.Order

/-!
# The axiom of choice

This module formulates the axiom of choice, statements equivalent to it, and weaker choice
principles in the membership language, and defines `ZFC`.

`SetTheory.choiceFunction(a, f)` says that `f` is a function with domain `a` whose value at each
member `x` of `a` belongs to `x`, and `SetTheory.nonemptyMembers(a)` says that every member of
`a` is nonempty. The axiom of choice, `SetTheory.AC`, asserts that every family of nonempty
sets has a choice function, allowing an empty family or overlapping members. The related
formula `SetTheory.subsetChoiceFunction(a, f)` says that `f` assigns to every nonempty
subset `b` of `a` a unique element belonging to `b`.

The two sections define the equivalent statements, such as the well-ordering theorem and Zorn's
lemma, and the weaker choice principles. Zermelo–Fraenkel set theory with the axiom of choice,
`ZFC`, extends `ZF` with `SetTheory.AC` as the axiom `ZFC.choice`. `ZFC.AC` proves `SetTheory.AC`
in `ZFC`, and `ZF.subtheory_ZFC` shows that every theorem of `ZF` is a theorem of `ZFC`.
-/

pra

namespace FOL

namespace SetTheory

/-- A graph `f` is a choice function on a family `a` if `f` has domain `a` and its value at each
member `x` of `a` belongs to `x`. -/
fol_def choiceFunction over SetTheory : formula of 2 := fun a f =>
  functionOn f a ∧ ∀ x, x ∈ a → ∃ y, valueAt f x y ∧ y ∈ x

/-- Every member of the family `a` is nonempty. -/
fol_def nonemptyMembers over SetTheory : formula of 1 := fun a =>
  ∀ x, x ∈ a → nonempty(x)

/-- The axiom of choice: every family `a` of nonempty sets has a choice function, even when `a`
is empty or its members overlap. -/
fol_def AC over SetTheory : formula :=
  ∀ a, nonemptyMembers(a) → ∃ f, choiceFunction(a, f)

/-- A graph `f` selects a unique member from every nonempty subset `b` of `a`. -/
fol_def subsetChoiceFunction over SetTheory : formula of 2 := fun a f =>
  ∀ b, nonempty(b) ∧ subset b a → ∃ x,
    valueAt f b x ∧ x ∈ b ∧ ∀ y, valueAt f b y → y = x

/-! ## Statements equivalent to the axiom of choice

`ZF` proves that each sentence below is equivalent to `AC`.
- `wellOrderingTheorem` asserts that every set has a well-order.
- `zornLemma` asserts that a partially ordered set has a maximal member when each of its chains
  has an upper bound.
- `hausdorffMaximalPrinciple` asserts that every partially ordered set has a maximal chain.
- `cardinalComparability` asserts that of any two sets, one injects into the other.
- `infiniteSquareEquinumerous` asserts that every infinite set is equinumerous with its
  Cartesian square.
- `surjectionRightInverse` asserts that every surjection has a right inverse.
- `productNonempty` asserts that the product of an indexed family of nonempty sets is nonempty.
-/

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

/-- Hausdorff's maximal principle: every partially ordered set `a` has a chain `c` that no
other chain in `a` properly extends. -/
fol_def hausdorffMaximalPrinciple over SetTheory : formula :=
  ∀ a r, partialOrder(r, a) →
    ∃ c, subset c a ∧ chain(r, c) ∧ ∀ k, subset k a → chain(r, k) → subset c k → k = c

/-- Of any two sets, one injects into the other. -/
fol_def cardinalComparability over SetTheory : formula :=
  ∀ a b, injectsInto(a, b) ∨ injectsInto(b, a)

/-- Every infinite set `a` is equinumerous with its Cartesian square `c`. -/
fol_def infiniteSquareEquinumerous over SetTheory : formula :=
  ∀ a c, infinite(a) → cartesianProduct(a, a, c) → equinumerous(c, a)

/-- Every surjection `f` from `a` onto `b` has a right inverse `g`: a function on `b` whose
value `x` at each `y` is sent back to `y` by `f`. -/
fol_def surjectionRightInverse over SetTheory : formula :=
  ∀ f a b, surjectiveGraph(f, a, b) → ∃ g, functionOn g b ∧ rightInverse(g, f)

/-- The product `p` of a family `h` of nonempty sets indexed by `d` is nonempty. -/
fol_def productNonempty over SetTheory : formula :=
  ∀ h d p, functionOn h d → (∀ i x, i ∈ d → valueAt h i x → nonempty(x)) →
    iProduct(h, d, p) → nonempty(p)

/-! ## Weak choice principles

`ZF` proves `AC → PP`, `PP → ACWO`, `ACWO → DC`, and `DC → CC`.
- `PP`, the partition principle, asserts that a set injects into every set that maps onto it.
- `ACWO`, the axiom of choice for well-ordered families, asserts that every family of nonempty
  sets that injects into an ordinal has a choice function.
- `DC`, the principle of dependent choice, asserts that a relation in which every member of a
  nonempty set has a successor admits an infinite sequence of successive members.
- `CC`, the axiom of countable choice, asserts that every countable family of nonempty sets has
  a choice function.
-/

/-- The partition principle: if some function `f` maps `a` onto `b`, then `b` injects into
`a`. Whether `ZF` proves that this principle gives the axiom of choice is an open problem. -/
fol_def PP over SetTheory : formula :=
  ∀ f a b, surjectiveGraph(f, a, b) → injectsInto(b, a)

/-- The axiom of choice for well-ordered families: every family `a` of nonempty sets that
injects into an ordinal has a choice function. The families that inject into an ordinal are
the ones that can be well-ordered. -/
fol_def ACWO over SetTheory : formula :=
  ∀ a, (∃ k, ordinal k ∧ injectsInto(a, k)) → nonemptyMembers(a) → ∃ f, choiceFunction(a, f)

/-- The principle of dependent choice: if every member `x` of a nonempty set `a` has a member
`y` of `a` with `valueAt r x y`, then some sequence `f`, indexed by the set `w` of finite
ordinals, takes values in `a` and relates each value to the next one by `r`. -/
fol_def DC over SetTheory : formula :=
  ∀ a r w, omega(w) → nonempty(a) → (∀ x, x ∈ a → ∃ y, y ∈ a ∧ valueAt r x y) →
    ∃ f, functionOn f w ∧ (∀ n x, valueAt f n x → x ∈ a) ∧
      ∀ n m x y, successor n m → valueAt f n x → valueAt f m y → valueAt r x y

/-- The axiom of countable choice: every countable family `a` of nonempty sets has a choice
function. -/
fol_def CC over SetTheory : formula :=
  ∀ a, countable(a) → nonemptyMembers(a) → ∃ f, choiceFunction(a, f)

end SetTheory

/-- Zermelo–Fraenkel set theory with the axiom of choice (`ZFC`), extending `ZF` with
`SetTheory.AC`. -/
fol_theory ZFC over SetTheory extends ZF where
  /-- Every family of nonempty sets has a choice function. -/
  axiom choice := SetTheory.AC

namespace ZFC

fol_theorem AC : ZFC ⊢ SetTheory.AC := by
  pexact ZFC.choice

end ZFC

namespace ZF

/-- Every theorem of `ZF` is a theorem of `ZFC`. -/
theorem subtheory_ZFC : Subtheory SetTheory.language isAxiomOf ZFC.isAxiomOf :=
  subtheory_of_axiom_inclusion SetTheory.language isAxiomOf ZFC.isAxiomOf ZFC.isAxiomOf_of_parent

end ZF

end FOL

end
