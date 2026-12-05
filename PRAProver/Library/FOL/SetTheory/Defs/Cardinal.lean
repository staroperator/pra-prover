module

public import PRAProver.Library.FOL.SetTheory.Defs.Function
public import PRAProver.Library.FOL.SetTheory.Defs.Ordinal

/-!
# Cardinal comparisons and initial ordinals

- `injectsInto(a, b)` and `equinumerous(a, b)` compare sets by injections and bijections.
- `strictlyInjectsInto(a, b)` says that `a` is strictly smaller than `b`.
- `cardinal(k)` and `successorCardinal(k, s)` describe initial ordinals and their successors.
- `hartogs(a, h)` says that the members of h are the ordinals that inject into a.
- `infinite(a)` says that no finite ordinal is equinumerous with `a`.
- `countable(a)` says that `a` injects into the set of finite ordinals.
-/

pra

namespace FOL

namespace SetTheory

fol_def injectsInto over SetTheory : formula of 2 := fun a b =>
  ∃ f, injectiveGraph(f, a, b)

fol_def equinumerous over SetTheory : formula of 2 := fun a b =>
  ∃ f, bijectiveGraph(f, a, b)

/-- The set `a` injects into `b`, and `b` does not inject into `a`. By the
Cantor–Schröder–Bernstein theorem, this says that `a` injects into `b` and the two sets are not
equinumerous. -/
fol_def strictlyInjectsInto over SetTheory : formula of 2 := fun a b =>
  injectsInto(a, b) ∧ ¬ injectsInto(b, a)

fol_def cardinal over SetTheory : formula of 1 := fun k =>
  ordinal k ∧ ∀ j, j ∈ k → ¬ equinumerous(j, k)

fol_def successorCardinal over SetTheory : formula of 2 := fun k s =>
  cardinal(k) ∧ cardinal(s) ∧ k ∈ s ∧ ∀ j, j ∈ s → k ∈ j → ¬ cardinal(j)

fol_def infinite over SetTheory : formula of 1 := fun a =>
  ¬ ∃ n, finiteOrdinal n ∧ equinumerous(n, a)

/-- The set `a` injects into the set `w` of finite ordinals. A finite set is countable in this
sense. -/
fol_def countable over SetTheory : formula of 1 := fun a =>
  ∃ w, omega(w) ∧ injectsInto(a, w)

/-- The members of the Hartogs ordinal of `a` are the ordinals that inject into `a`. -/
fol_def hartogs over SetTheory : formula of 2 := fun a h =>
  ordinal h ∧ ∀ i, i ∈ h ↔ ordinal i ∧ injectsInto(i, a)

end SetTheory

end FOL

end
