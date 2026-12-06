module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Cardinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.WellFounded
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.WellOrder
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.WellOrderedFamily

/-!
# Choice functions, Zermelo well-ordering, and cardinal representatives in ZFC

Each theorem follows from its counterpart in `ZF`, which takes the axiom of choice or one of its
consequences as a hypothesis. The theorems supply subset selectors and uniform choice graphs,
well-order every set, assign every set an initial-ordinal cardinal representative, and state
the sentences that `ZF` proves equivalent to the axiom of choice and the weaker principles of
choice for well-ordered families, dependent choice, countable choice and partition, with
consequences of countable choice for countable and infinite sets and of dependent choice for
well-founded relations.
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
  pexact ZF.exists_subsetChoiceFunction(a)[ZFC.AC]

/-- Choice gives a function that selects a value of a total relation with values in a set. -/
fol_theorem exists_choice_graph (P : formula of 2) : ZFC ⊢ ∀ d c,
    (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c total
  pexact (ZF.exists_choice_graph P)(d, c)[ZFC.AC, total]

/-!
## Zermelo well-ordering and initial-ordinal representatives
- `ZFC.exists_ordinal_equinumerous` well-orders every set by placing it in bijection with an
  ordinal.
- `ZFC.exists_cardinal_equinumerous` supplies an initial ordinal equinumerous with every set.
-/

/-- The well-ordering theorem in its ordinal enumeration form. -/
fol_theorem exists_ordinal_equinumerous : ZFC ⊢ ∀ a, ∃ d, ordinal d ∧ equinumerous(d, a) := by
  pintro a
  pexact ZF.exists_ordinal_equinumerous(a)[ZFC.AC]

/-- Every set is in bijection with an initial ordinal. -/
fol_theorem exists_cardinal_equinumerous : ZFC ⊢ ∀ a, ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a
  pexact ZF.exists_cardinal_equinumerous(a)[ZFC.AC]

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
  pexact and_left[ZF.AC_iff_wellOrderingTheorem, ZFC.AC]

/-- Zorn's lemma: a partially ordered set has a maximal member when each of its chains has an
upper bound. -/
fol_theorem zornLemma : ZFC ⊢ SetTheory.zornLemma := by
  pexact and_left[ZF.AC_iff_zornLemma, ZFC.AC]

/-- Hausdorff's maximal principle: every partially ordered set has a maximal chain. -/
fol_theorem hausdorffMaximalPrinciple : ZFC ⊢ SetTheory.hausdorffMaximalPrinciple := by
  pexact and_left[ZF.AC_iff_hausdorffMaximalPrinciple, ZFC.AC]

/-- Of any two sets, one injects into the other. -/
fol_theorem cardinalComparability : ZFC ⊢ SetTheory.cardinalComparability := by
  pexact and_left[ZF.AC_iff_cardinalComparability, ZFC.AC]

/-- Every infinite set is equinumerous with its square. -/
fol_theorem infiniteSquareEquinumerous : ZFC ⊢ SetTheory.infiniteSquareEquinumerous := by
  pexact and_left[ZF.AC_iff_infiniteSquareEquinumerous, ZFC.AC]

/-- Every surjection has a right inverse. -/
fol_theorem surjectionRightInverse : ZFC ⊢ SetTheory.surjectionRightInverse := by
  pexact and_left[ZF.AC_iff_surjectionRightInverse, ZFC.AC]

/-- The product of an indexed family of nonempty sets is nonempty. -/
fol_theorem productNonempty : ZFC ⊢ SetTheory.productNonempty := by
  pexact and_left[ZF.AC_iff_productNonempty, ZFC.AC]

/-!
## Weak choice principles
`ZF` proves that the axiom of choice gives each sentence below, so `ZFC` proves the sentence.
- `ZFC.ACWO`: the axiom of choice for well-ordered families.
- `ZFC.DC`: the principle of dependent choice.
- `ZFC.CC`: the axiom of countable choice.
- `ZFC.PP`: the partition principle.
-/

/-- The axiom of choice for well-ordered families. -/
fol_theorem ACWO : ZFC ⊢ SetTheory.ACWO := by
  pexact ZF.ACWO_of_AC[ZFC.AC]

/-- The principle of dependent choice. -/
fol_theorem DC : ZFC ⊢ SetTheory.DC := by
  pexact ZF.DC_of_AC[ZFC.AC]

/-- The axiom of countable choice. -/
fol_theorem CC : ZFC ⊢ SetTheory.CC := by
  pexact ZF.CC_of_AC[ZFC.AC]

/-- The partition principle: a set injects into every set that maps onto it. -/
fol_theorem PP : ZFC ⊢ SetTheory.PP := by
  pexact ZF.PP_of_AC[ZFC.AC]

/-!
## Countable and infinite sets
Each theorem follows from its counterpart in `ZF`, which takes the axiom of countable choice as
a hypothesis.
- `ZFC.countable_sUnion`: the union of a countable family of countable sets is countable.
- `ZFC.omega_injectsInto_of_infinite`: the set of finite ordinals injects into every infinite
  set.
- `ZFC.infinite_iff_omega_injectsInto`: a set is infinite exactly when the set of finite
  ordinals injects into it.
- `ZFC.infinite_iff_dedekindInfinite`: a set is infinite exactly when it is Dedekind-infinite.
-/

/-- The union of a countable family of countable sets is countable. -/
fol_theorem countable_sUnion : ZFC ⊢ ∀ a u, countable(a) →
    (∀ x, x ∈ a → countable(x)) → sUnion a u → countable(u) := by
  pintro a u count members un
  pexact ZF.countable_sUnion(a, u)[ZFC.CC, count, members, un]

/-- The set of finite ordinals injects into every infinite set. -/
fol_theorem omega_injectsInto_of_infinite : ZFC ⊢ ∀ a w, omega(w) → infinite(a) →
    injectsInto(w, a) := by
  pintro a w hw unbounded
  pexact ZF.omega_injectsInto_of_infinite(a, w)[ZFC.CC, hw, unbounded]

/-- A set is infinite exactly when the set of finite ordinals injects into it. -/
fol_theorem infinite_iff_omega_injectsInto : ZFC ⊢ ∀ a w, omega(w) →
    (infinite(a) ↔ injectsInto(w, a)) := by
  pintro a w hw
  pexact ZF.infinite_iff_omega_injectsInto(a, w)[ZFC.CC, hw]

/-- A set is infinite exactly when it is Dedekind-infinite. -/
fol_theorem infinite_iff_dedekindInfinite : ZFC ⊢ ∀ a,
    infinite(a) ↔ dedekindInfinite(a) := by
  pintro a
  pexact ZF.infinite_iff_dedekindInfinite(a)[ZFC.CC]

/-!
## Well-founded relations
`ZFC.wellFounded_iff_not_exists_descendingSequence` follows from its counterpart in `ZF`, which
takes the principle of dependent choice as a hypothesis.
-/

/-- A relation is well-founded exactly when it has no infinite descending sequence. -/
fol_theorem wellFounded_iff_not_exists_descendingSequence : ZFC ⊢ ∀ r a w, omega(w) →
    (wellFounded(r, a) ↔ ¬ ∃ f, descendingSequence(r, a, w, f)) := by
  pintro r a w hw
  pexact ZF.wellFounded_iff_not_exists_descendingSequence(r, a, w)[ZFC.DC, hw]

end ZFC

end FOL

end
