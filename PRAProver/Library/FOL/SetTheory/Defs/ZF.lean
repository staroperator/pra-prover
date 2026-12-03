module

public import PRAProver.Library.FOL.SetTheory.Defs.Language

/-!
# Zermelo–Fraenkel set theory

This module defines elementary set operations and Zermelo–Fraenkel set theory (`ZF`) in the
membership language `SetTheory`:

- `SetTheory.empty(x)` and `SetTheory.nonempty(x)` state whether `x` has any members.
- `SetTheory.unorderedPair(x, y, p)` specifies `p = {x, y}`.
- `SetTheory.subset(a, b)` says that every member of `a` belongs to `b` (`a ⊆ b`).
- `SetTheory.sUnion(a, b)`, `SetTheory.union(a, b, c)`, and `SetTheory.inter(a, b, c)` specify
  `b = ⋃ a`, `c = a ∪ b`, and `c = a ∩ b`.
- `SetTheory.powerset(a, b)` specifies `b = 𝒫(a)`.
- `SetTheory.successor(a, b)` specifies the von Neumann successor `b = a ∪ {a}`.
- `SetTheory.inductiveSet(a)` says that `a` contains an empty set and is closed under `successor`.
- `ZF` axiomatizes Zermelo–Fraenkel set theory with seven single-sentence axioms (extensionality,
  empty set, unordered pairing, union, power set, infinity, and foundation) and the separation and
  replacement axiom schemas with set parameters.
-/

pra

namespace FOL

namespace SetTheory

/-- `empty x` says that `x` has no members. -/
fol_def empty over SetTheory : term → formula := fun x => ∀ z, z ∉ x

/-- `nonempty(x)` says that `x` has at least one member. -/
fol_def nonempty over SetTheory : formula of 1 := fun x => ∃ z, z ∈ x

/-- `unorderedPair x y p` says that the members of `p` are `x` and `y`. -/
fol_def unorderedPair over SetTheory : term → term → term → formula := fun x y p =>
  ∀ z, z ∈ p ↔ z = x ∨ z = y

/-- `subset a b` says that every member of `a` belongs to `b`. -/
fol_def subset over SetTheory : term → term → formula := fun a b =>
  ∀ z, z ∈ a → z ∈ b

/-- `sUnion a b` says that `b` is the union of the members of `a`. -/
fol_def sUnion over SetTheory : term → term → formula := fun a b =>
  ∀ z, z ∈ b ↔ ∃ x, x ∈ a ∧ z ∈ x

/-- `union a b c` says that `c` is the binary union `a ∪ b`. -/
fol_def union over SetTheory : term → term → term → formula := fun a b c =>
  ∀ z, z ∈ c ↔ z ∈ a ∨ z ∈ b

/-- `inter(a, b, c)` says that `c` is the binary intersection `a ∩ b`. -/
fol_def inter over SetTheory : formula of 3 := fun a b c =>
  ∀ z, z ∈ c ↔ z ∈ a ∧ z ∈ b

/-- `powerset a b` says that `b` consists of all subsets of `a`. -/
fol_def powerset over SetTheory : term → term → formula := fun a b =>
  ∀ x, x ∈ b ↔ (subset x a)

/-- `successor a b` says that `b` is `a ∪ {a}`. -/
fol_def successor over SetTheory : term → term → formula := fun a b =>
  ∀ z, z ∈ b ↔ z ∈ a ∨ z = a

/-- `inductiveSet a` says that `a` contains an empty set and contains the successor of each of
its members. -/
fol_def inductiveSet over SetTheory : term → formula := fun a =>
  (∃ e, e ∈ a ∧ (empty e)) ∧ ∀ x, x ∈ a → ∃ y, y ∈ a ∧ (successor x y)

end SetTheory

open SetTheory

/-- The first-order theory of Zermelo–Fraenkel set theory `ZF`. -/
fol_theory ZF over SetTheory where
  /-- The *axiom of extensionality* (`∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y`). -/
  axiom extensionality := ∀ x y, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  /-- The *axiom of empty set*: empty set exists (`∃ e, (empty e)`). -/
  axiom emptySet := ∃ e, (empty e)
  /-- The *axiom of pairing*: unordered pair `{x, y}` exists for any set `x` and `y`
  (`∀ x y, ∃ p, (unorderedPair x y p)`). -/
  axiom pairing := ∀ x y, ∃ p, (unorderedPair x y p)
  /-- The *axiom of union*: union `⋃ a` exists for any set `a` (`∀ a, ∃ b, (sUnion a b)`). -/
  axiom unionSet := ∀ a, ∃ b, (sUnion a b)
  /-- The *axiom of power set*: the power set `𝒫(a)` exists for any set `a`
  (`∀ a, ∃ b, (powerset a b)`). -/
  axiom powerSet := ∀ a, ∃ b, (powerset a b)
  /-- The *axiom of infinity*: there exists an inductive set (`∃ a, (inductiveSet a)`). -/
  axiom infinity := ∃ a, (SetTheory.inductiveSet a)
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
    ∀ a, (∀ x, x ∈ a → ∃ y, p(a, x, y) ∧ ∀ z, p(a, x, z) → z = y) →
      ∃ b, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ p(a, x, y)

end FOL

end
