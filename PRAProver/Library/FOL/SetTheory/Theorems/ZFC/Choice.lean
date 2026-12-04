module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Comparability
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.InfiniteSquare
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.WellOrder
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Zorn

/-!
# Choice functions, Zermelo well-ordering, and cardinal representatives in ZFC

Each theorem follows from its counterpart in `ZF`, which takes the axiom of choice or one of its
consequences as a hypothesis. The theorems supply subset selectors and uniform choice graphs,
well-order every set, assign every set an initial-ordinal cardinal representative, construct
successor cardinals, and state the sentences that `ZF` proves equivalent to the axiom of choice.
-/

pra

namespace FOL

/-!
## Subset selectors and uniform choice graphs
- `ZFC.exists_subsetChoiceFunction` constructs a selector on the nonempty subsets of any set.
- `ZFC.exists_choice_graph` selects a value in a target set for every input of a total relation.
-/

namespace ZFC

open SetTheory

/-- Choice on the family of nonempty subsets of a supplies a selector on a. -/
fol_theorem exists_subsetChoiceFunction : ZFC ⊢ ∀ a, ∃ f, subsetChoiceFunction(a, f) := by
  pintro a
  papply ZF.exists_subsetChoiceFunction[a]
  pexact ZFC.AC

/-- Choice gives a function that selects a value of a total relation with values in a set. -/
fol_theorem exists_choice_graph (P : formula of 2) : ZFC ⊢ ∀ d c,
    (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c total
  papply (ZF.exists_choice_graph P)[d, c]
  · pexact ZFC.AC
  · pexact total

/-!
## Zermelo well-ordering and initial-ordinal representatives
- `ZFC.exists_ordinal_equinumerous` well-orders every set by placing it in bijection with an
  ordinal.
- `ZFC.exists_cardinal_equinumerous` supplies an initial ordinal equinumerous with every set.
- `ZFC.exists_successorCardinal` constructs the successor cardinal `k⁺` of any cardinal `k`.
- `ZFC.equinumerous_powerset_of_successorCardinal` equates a power set bounded by `k⁺` with `k⁺`.
-/

/-- The well-ordering theorem in its ordinal enumeration form. -/
fol_theorem exists_ordinal_equinumerous : ZFC ⊢ ∀ a, ∃ d, ordinal d ∧ equinumerous(d, a) := by
  pintro a
  papply ZF.exists_ordinal_equinumerous[a]
  pexact ZFC.AC

/-- Every set is in bijection with an initial ordinal. -/
fol_theorem exists_cardinal_equinumerous : ZFC ⊢ ∀ a, ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a
  papply ZF.exists_cardinal_equinumerous[a]
  pexact ZFC.AC

fol_theorem exists_successorCardinal : ZFC ⊢
    ∀ k, cardinal(k) → ∃ s, successorCardinal(k, s) := by
  pintro k card
  papply ZF.exists_successorCardinal[k]
  · pexact exists_cardinal_equinumerous
  · pexact card

fol_theorem equinumerous_powerset_of_successorCardinal : ZFC ⊢
    ∀ k s p, successorCardinal(k, s) → powerset k p → injectsInto(p, s) →
      equinumerous(s, p) := by
  pintro k s p next power bound
  papply ZF.equinumerous_powerset_of_successorCardinal[k, s, p]
  · pexact exists_cardinal_equinumerous
  · pexact next
  · pexact power
  · pexact bound

/-!
## Statements equivalent to the axiom of choice
`ZF` proves that each sentence below is equivalent to the axiom of choice, so `ZFC` proves the
sentence.
- `ZFC.wellOrderingTheorem`: every set has a well-order.
- `ZFC.zornLemma`: a partially ordered set has a maximal member when each of its chains has an
  upper bound.
- `ZFC.cardinalComparability`: of any two sets, one injects into the other.
- `ZFC.infiniteSquareEquinumerous`: every infinite set is equinumerous with its square.
-/

/-- Every set has a well-order. -/
fol_theorem wellOrderingTheorem : ZFC ⊢ SetTheory.wellOrderingTheorem := by
  papply ZF.AC_iff_wellOrderingTheorem
  pexact ZFC.AC

/-- Zorn's lemma: a partially ordered set has a maximal member when each of its chains has an
upper bound. -/
fol_theorem zornLemma : ZFC ⊢ SetTheory.zornLemma := by
  papply ZF.AC_iff_zornLemma
  pexact ZFC.AC

/-- Of any two sets, one injects into the other. -/
fol_theorem cardinalComparability : ZFC ⊢ SetTheory.cardinalComparability := by
  papply ZF.AC_iff_cardinalComparability
  pexact ZFC.AC

/-- Every infinite set is equinumerous with its square. -/
fol_theorem infiniteSquareEquinumerous : ZFC ⊢ SetTheory.infiniteSquareEquinumerous := by
  papply ZF.AC_iff_infiniteSquareEquinumerous
  pexact ZFC.AC

end ZFC

end FOL

end
