module

public import PRAProver.Library.FOL.SetTheory.Defs.Function
public import PRAProver.Library.FOL.SetTheory.Defs.Ordinal

/-!
# Cardinal comparisons and initial ordinals

- `injectsInto(a, b)` and `equinumerous(a, b)` compare sets by injections and bijections.
- `cardinal(k)` and `successorCardinal(k, s)` describe initial ordinals and their successors.
- `infinite(a)` says that no finite ordinal is equinumerous with `a`.
-/

pra

namespace FOL

namespace SetTheory

fol_def injectsInto over SetTheory : formula of 2 := fun a b =>
  ∃ f, injectiveGraph(f, a, b)

fol_def equinumerous over SetTheory : formula of 2 := fun a b =>
  ∃ f, bijectiveGraph(f, a, b)

fol_def cardinal over SetTheory : formula of 1 := fun k =>
  (ordinal k) ∧ ∀ j, j ∈ k → ¬ equinumerous(j, k)

fol_def successorCardinal over SetTheory : formula of 2 := fun k s =>
  cardinal(k) ∧ cardinal(s) ∧ k ∈ s ∧ ∀ j, j ∈ s → k ∈ j → ¬ cardinal(j)

fol_def infinite over SetTheory : formula of 1 := fun a =>
  ¬ ∃ n, (finiteOrdinal n) ∧ equinumerous(n, a)

end SetTheory

end FOL

end
