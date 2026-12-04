module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Weak
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.WellOrder

/-!
# Choice functions, Zermelo well-ordering, and cardinal representatives in ZFC

Each theorem follows from its counterpart in `ZF`, which takes the axiom of choice or one of its
consequences as a hypothesis. The theorems supply subset selectors and uniform choice graphs,
well-order every set, assign every set an initial-ordinal cardinal representative, construct
successor cardinals, and state the sentences that `ZF` proves equivalent to the axiom of choice
and the weaker principles of dependent choice, countable choice and partition, with two
consequences of countable choice for countable and infinite sets.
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
- `ZFC.hausdorffMaximalPrinciple`: every partially ordered set has a maximal chain.
- `ZFC.cardinalComparability`: of any two sets, one injects into the other.
- `ZFC.infiniteSquareEquinumerous`: every infinite set is equinumerous with its square.
- `ZFC.surjectionRightInverse`: every surjection has a right inverse.
- `ZFC.productNonempty`: the product of an indexed family of nonempty sets is nonempty.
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

/-- Hausdorff's maximal principle: every partially ordered set has a maximal chain. -/
fol_theorem hausdorffMaximalPrinciple : ZFC ⊢ SetTheory.hausdorffMaximalPrinciple := by
  papply ZF.AC_iff_hausdorffMaximalPrinciple
  pexact ZFC.AC

/-- Of any two sets, one injects into the other. -/
fol_theorem cardinalComparability : ZFC ⊢ SetTheory.cardinalComparability := by
  papply ZF.AC_iff_cardinalComparability
  pexact ZFC.AC

/-- Every infinite set is equinumerous with its square. -/
fol_theorem infiniteSquareEquinumerous : ZFC ⊢ SetTheory.infiniteSquareEquinumerous := by
  papply ZF.AC_iff_infiniteSquareEquinumerous
  pexact ZFC.AC

/-- Every surjection has a right inverse. -/
fol_theorem surjectionRightInverse : ZFC ⊢ SetTheory.surjectionRightInverse := by
  papply ZF.AC_iff_surjectionRightInverse
  pexact ZFC.AC

/-- The product of an indexed family of nonempty sets is nonempty. -/
fol_theorem productNonempty : ZFC ⊢ SetTheory.productNonempty := by
  papply ZF.AC_iff_productNonempty
  pexact ZFC.AC

/-!
## Weak choice principles
`ZF` proves that the axiom of choice gives each sentence below, so `ZFC` proves the sentence.
- `ZFC.DC`: the principle of dependent choice.
- `ZFC.CC`: the axiom of countable choice.
- `ZFC.PP`: the partition principle.
-/

/-- The principle of dependent choice. -/
fol_theorem DC : ZFC ⊢ SetTheory.DC := by
  papply ZF.DC_of_AC
  pexact ZFC.AC

/-- The axiom of countable choice. -/
fol_theorem CC : ZFC ⊢ SetTheory.CC := by
  papply ZF.CC_of_AC
  pexact ZFC.AC

/-- The partition principle: a set injects into every set that maps onto it. -/
fol_theorem PP : ZFC ⊢ SetTheory.PP := by
  papply ZF.PP_of_AC
  pexact ZFC.AC

/-!
## Countable and infinite sets
Each theorem follows from its counterpart in `ZF`, which takes the axiom of countable choice as
a hypothesis.
- `ZFC.countable_sUnion`: the union of a countable family of countable sets is countable.
- `ZFC.omega_injectsInto_of_infinite`: the set of finite ordinals injects into every infinite
  set.
- `ZFC.infinite_iff_omega_injectsInto`: a set is infinite exactly when the set of finite
  ordinals injects into it.
-/

/-- The union of a countable family of countable sets is countable. -/
fol_theorem countable_sUnion : ZFC ⊢ ∀ a u, countable(a) →
    (∀ x, x ∈ a → countable(x)) → sUnion a u → countable(u) := by
  pintro a u count members un
  papply ZF.countable_sUnion[a, u]
  · pexact ZFC.CC
  · pexact count
  · pexact members
  · pexact un

/-- The set of finite ordinals injects into every infinite set. -/
fol_theorem omega_injectsInto_of_infinite : ZFC ⊢ ∀ a w, omega(w) → infinite(a) →
    injectsInto(w, a) := by
  pintro a w hw unbounded
  papply ZF.omega_injectsInto_of_infinite[a, w]
  · pexact ZFC.CC
  · pexact hw
  · pexact unbounded

/-- A set is infinite exactly when the set of finite ordinals injects into it. -/
fol_theorem infinite_iff_omega_injectsInto : ZFC ⊢ ∀ a w, omega(w) →
    (infinite(a) ↔ injectsInto(w, a)) := by
  pintro a w hw
  papply ZF.infinite_iff_omega_injectsInto[a, w]
  · pexact ZFC.CC
  · pexact hw

end ZFC

end FOL

end
