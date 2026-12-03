module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Definability

/-!
# Gödel's constructible universe

This module defines the constructible hierarchy `L_α`, the class `L` of constructible sets, and
the theory `ZFL` (`ZF + V = L`):

- `SetTheory.levelSequence(h, length)` says that `h` is a function on `length` satisfying the
  empty, definable-powerset successor, and indexed-union limit equations at every stage
  `beta ∈ length`.
- `SetTheory.constructibleLevel(alpha, a)` says that `a` is the constructible level `L_alpha`,
  witnessed by a level sequence of length `alpha + 1`.
- `SetTheory.L(x)` says that `x` is constructible, meaning `x ∈ L_alpha` for some ordinal `alpha`.
- `SetTheory.vEqualsL` is the sentence `∀ x, L(x)` asserting that every set is constructible.
- `ZFL` extends `ZF` with `vEqualsL` as its axiom `ZFL.constructibility`.
-/

pra

namespace FOL

namespace SetTheory

/-- The graph h gives the levels indexed by the members of the ordinal length. -/
fol_def levelSequence over SetTheory : term → term → formula := fun h length =>
  (functionOn h length) ∧ ∀ beta b, beta ∈ length → (valueAt h beta b) →
    ((empty beta) → (empty b)) ∧
     (∀ i a, (successor i beta) → (valueAt h i a) → (definablePowerset a b)) ∧
     ((limitOrdinal beta) → (iUnion h beta b))

/-- A sequence of length alpha + 1 witnesses the construction up to and including level alpha. -/
fol_def constructibleLevel over SetTheory : term → term → formula := fun alpha a =>
  (ordinal alpha) ∧ ∃ length h, (successor alpha length) ∧
    (levelSequence h length) ∧ (valueAt h alpha a)

/-- Gödel's constructible universe `L`: a set `x` is constructible if it belongs to `L_alpha`
for some ordinal `alpha`. -/
fol_def L over SetTheory : formula of 1 := fun x =>
  ∃ alpha a, (constructibleLevel alpha a) ∧ x ∈ a

/-- The axiom of constructibility (`V = L`), stating that every set belongs to `L`. -/
fol_def vEqualsL over SetTheory : formula := ∀ x, L(x)

end SetTheory

/-- Zermelo–Fraenkel set theory extended with the axiom of constructibility (`ZF + V = L`). -/
fol_theory ZFL over SetTheory extends ZF where
  /-- Every set belongs to Gödel's constructible universe `L` (`SetTheory.vEqualsL`). -/
  axiom constructibility := SetTheory.vEqualsL

end FOL

end
