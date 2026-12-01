module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Definability

/-!
# Gödel's constructible universe

This module defines the constructible hierarchy `L_α`, the class `L` of constructible sets, and
the theory `ZFL` (`ZF + V = L`):

- `SetTheory.unionOfLevels(h, beta, b)` says that `b` is the union of the levels `h(i)` for
  `i ∈ beta`.
- `SetTheory.levelSequence(h, length)` says that `h` is a function on `length` satisfying the
  empty, definable-powerset successor, and union limit equations at every stage `beta ∈ length`.
- `SetTheory.constructibleLevel(alpha, a)` says that `a` is the constructible level `L_alpha`,
  witnessed by a level sequence of length `alpha + 1`.
- `SetTheory.L(x)` says that `x` is constructible, meaning `x ∈ L_alpha` for some ordinal `alpha`.
- `SetTheory.constructibleRank(x, i)` says that `i` is the constructible rank of `x` (the least
  ordinal `i` with `x ∈ L_i`).
- `SetTheory.vEqualsL` is the sentence `∀ x, L(x)` asserting that every set is constructible.
- `ZFL` extends `ZF` with `vEqualsL` as its axiom `ZFL.constructibility`.
-/

pra

namespace FOL

namespace SetTheory

/-- At a limit ordinal beta, b is the union of the levels h(i) for i < beta. -/
fol_def unionOfLevels over SetTheory : formula of 3 := fun h beta b =>
  ∀ x, x ∈ b ↔ ∃ i a, i ∈ beta ∧ valueAt(h, i, a) ∧ x ∈ a

/-- The graph h gives the levels indexed by the members of the ordinal length. -/
fol_def levelSequence over SetTheory : formula of 2 := fun h length =>
  functionOn(h, length) ∧ ∀ beta b, beta ∈ length → valueAt(h, beta, b) →
    ((isEmpty(beta) → isEmpty(b)) ∧
     (∀ i a, successor(i, beta) → valueAt(h, i, a) → definablePowerset(a, b)) ∧
     (limitOrdinal(beta) → unionOfLevels(h, beta, b)))

/-- A sequence of length alpha + 1 witnesses the construction up to and including level alpha. -/
fol_def constructibleLevel over SetTheory : formula of 2 := fun alpha a =>
  ordinal(alpha) ∧ ∃ length h, successor(alpha, length) ∧
    levelSequence(h, length) ∧ valueAt(h, alpha, a)

/-- Gödel's constructible universe `L`: a set `x` is constructible if it belongs to `L_alpha`
for some ordinal `alpha`. -/
fol_def L over SetTheory : formula of 1 := fun x =>
  ∃ alpha a, constructibleLevel(alpha, a) ∧ x ∈ a

/-- `constructibleRank(x, i)` says that `i` is the least ordinal stage whose constructible level
`L_i` contains `x`. -/
fol_def constructibleRank over SetTheory : formula of 2 := fun x i =>
  (∃ b, constructibleLevel(i, b) ∧ x ∈ b) ∧
    (∀ j, j ∈ i → ¬ (∃ c, constructibleLevel(j, c) ∧ x ∈ c))

/-- The axiom of constructibility (`V = L`), stating that every set belongs to `L`. -/
fol_def vEqualsL over SetTheory : formula := ∀ x, L(x)

end SetTheory

/-- Zermelo–Fraenkel set theory extended with the axiom of constructibility (`ZF + V = L`). -/
fol_theory ZFL over SetTheory extends ZF where
  /-- Every set belongs to Gödel's constructible universe `L` (`SetTheory.vEqualsL`). -/
  axiom constructibility := SetTheory.vEqualsL

end FOL

end
