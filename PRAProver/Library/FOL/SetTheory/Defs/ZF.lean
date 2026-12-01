module

public import PRAProver.Library.FOL.SetTheory.Defs.Language

/-!
# Zermelo–Fraenkel set theory

This module defines elementary set operations and Zermelo–Fraenkel set theory (`ZF`) in the
membership language `SetTheory`:

- `SetTheory.isEmpty(x)` says that `x` has no members (`∀ z, z ∉ x`).
- `SetTheory.unorderedPair(x, y, p)` specifies `p = {x, y}`.
- `SetTheory.subset(a, b)` says that every member of `a` belongs to `b` (`a ⊆ b`).
- `SetTheory.isUnion(a, b)` specifies `b = ⋃ a`.
- `SetTheory.isPowerset(a, b)` specifies `b = 𝒫(a)`.
- `SetTheory.successor(a, b)` specifies the von Neumann successor `b = a ∪ {a}`.
- `SetTheory.inductiveSet(a)` says that `a` contains an empty set and is closed under `successor`.
- `ZF` axiomatizes Zermelo–Fraenkel set theory with seven single-sentence axioms (extensionality,
  empty set, unordered pairing, union, power set, infinity, and foundation) and the separation and
  replacement axiom schemas with set parameters.
-/

pra

namespace FOL

namespace SetTheory

/-- `isEmpty(x)` says that `x` has no members. -/
fol_def isEmpty over SetTheory : formula of 1 := fun x => ∀ z, z ∉ x

/-- `unorderedPair(x, y, p)` says that the members of `p` are `x` and `y`. -/
fol_def unorderedPair over SetTheory : formula of 3 := fun x y p =>
  ∀ z, z ∈ p ↔ (z = x ∨ z = y)

/-- `subset(a, b)` says that every member of `a` belongs to `b`. -/
fol_def subset over SetTheory : formula of 2 := fun a b =>
  ∀ z, z ∈ a → z ∈ b

/-- `isUnion(a, b)` says that `b` is the union of the members of `a`. -/
fol_def isUnion over SetTheory : formula of 2 := fun a b =>
  ∀ z, z ∈ b ↔ ∃ x, x ∈ a ∧ z ∈ x

/-- `isPowerset(a, b)` says that `b` consists of all subsets of `a`. -/
fol_def isPowerset over SetTheory : formula of 2 := fun a b =>
  ∀ x, x ∈ b ↔ subset(x, a)

/-- `successor(a, b)` says that `b` is `a ∪ {a}`. -/
fol_def successor over SetTheory : formula of 2 := fun a b =>
  ∀ z, z ∈ b ↔ (z ∈ a ∨ z = a)

/-- `inductiveSet(a)` says that `a` contains an empty set and contains the successor of each of
its members. -/
fol_def inductiveSet over SetTheory : formula of 1 := fun a =>
  (∃ e, e ∈ a ∧ isEmpty(e)) ∧ ∀ x, x ∈ a → ∃ y, y ∈ a ∧ successor(x, y)

end SetTheory

open SetTheory

/-- The first-order theory of Zermelo–Fraenkel set theory `ZF`. -/
fol_theory ZF over SetTheory where
  /-- The *axiom of extensionality* (`∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`). -/
  axiom extensionality := ∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  /-- The *axiom of empty set*: empty set exists (`∃ e, isEmpty(e)`). -/
  axiom emptySet := ∃ e, isEmpty(e)
  /-- The *axiom of pairing*: unordered pair `{x, y}` exists for any set `x` and `y`
  (`∀ x y, ∃ p, unorderedPair(x, y, p)`). -/
  axiom pairing := ∀ x y, ∃ p, unorderedPair(x, y, p)
  /-- The *axiom of union*: union `⋃ a` exists for any set `a` (`∀ a, ∃ b, isUnion(a, b)`). -/
  axiom unionSet := ∀ a, ∃ b, isUnion(a, b)
  /-- The *axiom of power set*: the power set `𝒫(a)` exists for any set `a`
  (`∀ a, ∃ b, isPowerset(a, b)`). -/
  axiom powerSet := ∀ a, ∃ b, isPowerset(a, b)
  /-- The *axiom of infinity*: there exists an inductive set (`∃ a, inductiveSet(a)`). -/
  axiom infinity := ∃ a, SetTheory.inductiveSet(a)
  /-- The *axiom of foundation*: every nonempty set `a` has an `∈`-minimal member disjoint from `a`
  (`∀ a, (∃ x, x ∈ a) → ∃ x, x ∈ a ∧ ∀ y, y ∈ x → y ∉ a`). -/
  axiom foundation := ∀ a, (∃ x, x ∈ a) →
    ∃ x, x ∈ a ∧ ∀ y, y ∈ x → y ∉ a
  /-- The *axiom schema of separation*: any subcollection of `a` defined by `p(a, x)` forms a set
  (`∀ a, (∀ x, p(a, x) → x ∈ a) → ∃ b, ∀ x, x ∈ b ↔ p(a, x)`). -/
  axiom separation (p : formula of 2) :=
    ∀ a, (∀ x, p(a, x) → x ∈ a) → ∃ b, ∀ x, x ∈ b ↔ p(a, x)
  /-- The *axiom schema of replacement*: any functional relation `p(a, x, y)` maps `a` onto a set
  (`∀ a, (∀ x, x ∈ a → ∃ y, p(a, x, y) ∧ (∀ z, p(a, x, z) → z = y)) → ∃ b, ∀ y, y ∈ b ↔ (∃ x, x ∈ a
  ∧ p(a, x, y))`. -/
  axiom replacement (p : formula of 3) :=
    ∀ a, (∀ x, x ∈ a → ∃ y, p(a, x, y) ∧ (∀ z, p(a, x, z) → z = y)) →
      ∃ b, ∀ y, y ∈ b ↔ (∃ x, x ∈ a ∧ p(a, x, y))

end FOL

end
