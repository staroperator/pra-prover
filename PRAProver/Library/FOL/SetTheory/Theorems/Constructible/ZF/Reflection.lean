module

public import PRAProver.Library.FOL.Common.Bound
public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Relativization.ZF
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Hierarchy
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.TransfiniteRecursion
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Levy reflection for the constructible hierarchy and Collection in L

This module proves the Levy reflection principle for formulas relativized to `L` and derives
Collection and Replacement in `L` from Separation in `L`. For any external formula code,
countable iteration of least-witness stages produces unboundedly many limit levels `L_β` that
reflect the formula and all of its subformulas on packed parameter tuples.

The reflection principle is `SetTheory.Reflection.reflectingLevels_provable`: by structural
recursion on a formula code `A`, it constructs a ZF proof that every `L`-level can be extended
to a limit level reflecting `A`. `ZF.collection_in_L` proves Collection in `L`, and
`ZF.replacement_in_L_of_range_separation` reduces each instance of Replacement in `L` to a
single instance of Separation in `L`.
-/

pra

/-!
## Witness bounds in the constructible hierarchy
`ZF.exists_level_with_witnesses` finds a single level that contains a witness for every member
of a set that has a witness in `L`.
-/

namespace FOL

namespace ZF

open SetTheory

fol_def witnessStage over SetTheory (P : formula of 2) : formula of 2 :=
  fun x i => ∃ a, constructibleLevel i a ∧ ∃ y, y ∈ a ∧ P(x, y)

fol_def leastWitnessLevel over SetTheory (P : formula of 2) : formula of 2 :=
  fun x a => ∃ i, constructibleLevel i a ∧ (∃ y, y ∈ a ∧ P(x, y)) ∧
    ∀ j, j ∈ i → ¬ (witnessStage P)(x, j)

fol_theorem exists_least_witness_level (P : formula of 2) : ZF ⊢
    ∀ x, (∃ y, L(y) ∧ P(x, y)) → ∃ a, (leastWitnessLevel P)(x, a) := by
  pintro x ⟨y, ⟨k, c, levelC, hyc⟩, hP⟩
  phave stage : (witnessStage P)(x, k) := ⟨c, levelC, y, hyc, hP⟩
  pcases (exists_least_ordinal (fun i => (witnessStage P)(x, i)))[⟨k, and_left[levelC], stage⟩]
    with ⟨i, _, ⟨a, ha, atA⟩, beforeI⟩
  pexact ⟨a, i, ha, atA, beforeI⟩

fol_theorem leastWitnessLevel_unique (P : formula of 2) : ZF ⊢ ∀ x a b,
    (leastWitnessLevel P)(x, a) → (leastWitnessLevel P)(x, b) → b = a := by
  pintro x a b ⟨i, levelA, atA, beforeI⟩ ⟨j, levelB, atB, beforeJ⟩
  pcases ordinal_trichotomy(j, i)[and_left[levelB], and_left[levelA]] with hji | eq | hij
  · pexact false_elim[beforeI(j)[hji, ⟨b, levelB, atB⟩]]
  · prw [eq] at levelB
    pexact constructibleLevel_unique(i, b, a)[levelB, levelA]
  · pexact false_elim[beforeJ(i)[hij, ⟨a, levelA, atA⟩]]

fol_theorem exists_unique_witness_level (P : formula of 2) : ZF ⊢
    ∀ x, (∃ y, L(y) ∧ P(x, y)) → ∃ a, (leastWitnessLevel P)(x, a) ∧
      ∀ b, (leastWitnessLevel P)(x, b) → b = a := by
  pintro x witness
  pcases (exists_least_witness_level P)(x)[witness] with ⟨a, ha⟩
  pexists a
  pconstructor
  · pexact ha
  · pintro b hb
    pexact (leastWitnessLevel_unique P)(x, a, b)[ha, hb]

/-- A single level contains a witness for every member of s that has a constructible witness
for P. The formula may have additional free set parameters. -/
fol_theorem exists_level_with_witnesses (P : formula of 2) : ZF ⊢ ∀ s,
    ∃ i b, constructibleLevel i b ∧
      ∀ x, x ∈ s → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro s
  pcases (separate (fun domain x => ∃ y, L(y) ∧ P(x, y)))(s) with ⟨d, hd⟩
  phave unique : ∀ x, x ∈ d → ∃ a, (leastWitnessLevel P)(x, a) ∧
      ∀ b, (leastWitnessLevel P)(x, b) → b = a
  · pintro x hx
    pexact (exists_unique_witness_level P)(x)[and_right[and_left[hd(x), hx]]]
  pcases (ZF.replacement (fun domain x a => (leastWitnessLevel P)(x, a)))(d)[unique]
    with ⟨r, hr⟩
  phave inL : ∀ a, a ∈ r → L(a)
  · pintro a ha
    pcases and_left[hr(a), ha] with ⟨x, _, i, levelA, _⟩
    pexact constructibleLevel_constructible(i, a)[levelA]
  pcases exists_level_covering(r)[inL] with ⟨i, b, levelB, contains⟩
  phave trans : transitive b := and_left[level_transitive_and_contains_earlier(i, b)[levelB]]
  pexists i, b
  pconstructor
  · pexact levelB
  · pintro x hx witness
    phave hxd : x ∈ d := and_right[hd(x), ⟨hx, witness⟩]
    pcases (exists_unique_witness_level P)(x)[witness] with ⟨a, ha, _⟩
    phave hab : a ∈ b := contains(a)[and_right[hr(a), ⟨x, hxd, ha⟩]]
    pcases ha with ⟨j, levelA, ⟨y, hya, hP⟩, _⟩
    pexact ⟨y, trans(a, y)[hab, hya], hP⟩

end ZF

end FOL

/-! ## Collection and Replacement in L -/

namespace FOL.SetTheory

/-- Bounded comprehension in L for the range of an already interpreted relation `P`. -/
fol_def rangeSeparationInL over SetTheory (P : formula of 3) : formula :=
  ∀ a, L(a) → ∀ b, L(b) →
    (∀ y, L(y) → ¬ (∀ x, L(x) → ¬ (x ∈ a ∧ P(a, x, y))) → y ∈ b) →
    ¬ ∀ r, L(r) → ¬ ∀ y, L(y) →
      (y ∈ r ↔ ¬ ∀ x, L(x) → ¬ (x ∈ a ∧ P(a, x, y)))

end FOL.SetTheory

namespace FOL.ZF.replacement

open SetTheory

/-- Replacement inside L for a relation already interpreted there. -/
fol_def replacementInL over SetTheory (P : formula of 3) : formula :=
  ∀ a, L(a) →
    (∀ x, L(x) → x ∈ a →
      ¬ ∀ y, L(y) → ¬ (P(a, x, y) ∧ ∀ z, L(z) → P(a, x, z) → z = y)) →
    ¬ ∀ b, L(b) → ¬ ∀ y, L(y) →
      (y ∈ b ↔ ¬ ∀ x, L(x) → ¬ (x ∈ a ∧ P(a, x, y)))

end FOL.ZF.replacement

namespace FOL.ZF

open SetTheory

/-- A constructible set contains witnesses for every input of a total relation on a. -/
fol_theorem collection_in_L (P : formula of 2) : ZF ⊢ ∀ a,
    (∀ x, x ∈ a → ∃ y, L(y) ∧ P(x, y)) →
    ∃ b, L(b) ∧ ∀ x, x ∈ a → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro a total
  pcases (exists_level_with_witnesses P)(a) with ⟨i, b, level, witnesses⟩
  pexists b
  pconstructor
  · pexact constructibleLevel_constructible(i, b)[level]
  · pintro x hx
    pexact witnesses(x)[hx, total(x)[hx]]

fol_def constructibleRangeBounds over SetTheory : formula :=
  (∀ a x, L(a) → x ∈ a → L(x)) ∧
    ∀ s, (∀ y, y ∈ s → L(y)) → ∃ b, L(b) ∧ ∀ y, y ∈ s → y ∈ b

/-- Transitivity of L and a common constructible bound for any set of constructible objects. -/
fol_theorem constructibleRangeBounds_provable : ZF ⊢ constructibleRangeBounds := by
  pconstructor
  · pexact transitive_L
  · pintro s elements
    pcases exists_level_covering(s)[elements] with ⟨i, b, level, contains⟩
    pexact ⟨b, constructibleLevel_constructible(i, b)[level], contains⟩

/-- Ambient Replacement forms the range. The bound and the Separation instance place it in L. -/
fol_theorem replacement_in_L_of_range_bound_and_separation (P : formula of 3) : ZF ⊢
    constructibleRangeBounds → rangeSeparationInL P → replacement.replacementInL P := by
  pintro ⟨transitive, bound⟩ separate a ha functional
  phave total : ∀ x, x ∈ a → ∃ y, (L(y) ∧ P(a, x, y)) ∧ ∀ z, L(z) ∧ P(a, x, z) → z = y
  · pintro x hx
    pcontradiction
    pintro denied
    papply functional(x)[transitive(a, x)[ha, hx], hx]
    pintro y hy ⟨hxy, unique⟩
    papply denied
    pexists y
    pconstructor
    · pexact ⟨hy, hxy⟩
    · pintro z ⟨hlz, hxz⟩
      pexact unique(z)[hlz, hxz]
  pcases (replacement (fun d x y => L(y) ∧ P(d, x, y)))(a)[total] with ⟨s, members⟩
  phave bounded : ∃ b, L(b) ∧ ∀ y, y ∈ s → y ∈ b
  · papply bound(s)
    pintro y hy
    pcases and_left[members(y), hy] with ⟨x, _, hly, _⟩
    pexact hly
  pcases bounded with ⟨b, hb, contains⟩
  papply separate(a)[ha](b)[hb]
  pintro y hy image
  pcontradiction
  pintro outside
  papply image
  pintro x hlx ⟨hx, hxy⟩
  pexact outside[contains(y)[and_right[members(y), ⟨x, hx, hy, hxy⟩]]]

extract_witness replacement_in_L_of_range_bound_and_separation

/-- A single bounded Separation instance in L suffices for the given Replacement instance. -/
fol_theorem replacement_in_L_of_range_separation (P : formula of 3) : ZF ⊢
    rangeSeparationInL P → replacement.replacementInL P := by
  pexact (replacement_in_L_of_range_bound_and_separation P)[constructibleRangeBounds_provable]

end FOL.ZF

/-! ## Packing witness queries -/

namespace FOL

namespace SetTheory

/-- The witness `y` satisfies `R` on the coordinates of the ordered pair `t`. -/
fol_def packWitnessQuery over SetTheory (R : formula of 3) : formula of 2 :=
  fun t y => ∃ u x, orderedPair u x t ∧ R(u, x, y)

fol_def taggedWitnessQuery over SetTheory (P : formula of 2) (Q : formula of 2) : formula of 3 :=
  fun e x y => empty e ∧ P(x, y) ∨ ¬ empty e ∧ Q(x, y)

/-- The first coordinate of the input selects `P` when empty and `Q` otherwise. -/
fol_def combineWitnessQueries over SetTheory (P : formula of 2) (Q : formula of 2) :
    term → term → formula :=
  fun t y => (packWitnessQuery (fun e x z => (taggedWitnessQuery P Q)(e, x, z)))(t, y)

end SetTheory

namespace ZF

open SetTheory

/-- Closure under the packed query supplies witnesses for all pairs of inputs from the level. -/
fol_theorem witness_closed_of_packWitnessQuery (R : formula of 3) : ZF ⊢ ∀ d b,
    limitOrdinal d → constructibleLevel d b →
    (∀ t, t ∈ b → (∃ y, L(y) ∧ (packWitnessQuery R)(t, y)) →
      ∃ y, y ∈ b ∧ (packWitnessQuery R)(t, y)) →
    ∀ u x, u ∈ b → x ∈ b →
      (∃ y, L(y) ∧ R(u, x, y)) → ∃ y, y ∈ b ∧ R(u, x, y) := by
  pintro d b limit level closed u x hu hx ⟨w, lw, relatedW⟩
  pcases orderedPair_exists(u, x) with ⟨t, pair⟩
  phave ht : t ∈ b := orderedPair_mem_limit_level(d, b, u, x, t)[limit, level, hu, hx, pair]
  pcases closed(t)[ht, ⟨w, lw, u, x, pair, relatedW⟩] with ⟨y, hy, v, z, other, related⟩
  pcases orderedPair_inj(u, x, v, z, t)[pair, other] with ⟨eqU, eqX⟩
  psubst eqU
  psubst eqX
  pexact ⟨y, hy, related⟩

fol_theorem inductiveSet_of_limitOrdinal : ZF ⊢ ∀ d, limitOrdinal d → inductiveSet d := by
  pintro d limit
  pcases ZF.emptySet with ⟨e, empty⟩
  phave comparison : e ∈ d ∨ e = d ∨ d ∈ e :=
      ordinal_trichotomy(e, d)[ordinal_empty(e)[empty], and_left[limit]]
  pconstructor
  · pexists e
    pconstructor
    · pcases comparison with he | eq | hd
      · pexact he
      · pcases limit with ⟨_, ⟨x, hx⟩, _⟩
        prw [← eq] at hx
        pexact false_elim[empty(x)[hx]]
      · pexact false_elim[empty(d)[hd]]
    · pexact empty
  · pintro i hi
    pcases successor_exists(i) with ⟨j, next⟩
    pexact ⟨j, successor_mem_of_mem_limitOrdinal(d, i, j)[limit, hi, next], next⟩

/-- Closure under the combined query supplies witnesses for each query inside the level. -/
fol_theorem witness_closed_of_combineWitnessQueries (P : formula of 2) (Q : formula of 2) :
    ZF ⊢ ∀ d b, limitOrdinal d → constructibleLevel d b →
      (∀ t, t ∈ b → (∃ y, L(y) ∧ combineWitnessQueries P Q t y) →
        ∃ y, y ∈ b ∧ combineWitnessQueries P Q t y) →
      (∀ x, x ∈ b → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)) ∧
      ∀ x, x ∈ b → (∃ y, L(y) ∧ Q(x, y)) → ∃ y, y ∈ b ∧ Q(x, y) := by
  pintro d b limit level closed
  phave closedUnderSuccessor : inductiveSet b :=
      inductiveSet_of_limit_level(d, b)[limit, inductiveSet_of_limitOrdinal(d)[limit], level]
  pcases closedUnderSuccessor with ⟨⟨e, he, empty⟩, next⟩
  pcases next(e)[he] with ⟨o, ho, succ⟩
  phave nonempty : ¬ empty o
  · pintro denied
    pexact denied(e)[successor_mem_self(e, o)[succ]]
  phave unpacked : ∀ t x, t ∈ b → x ∈ b →
      (∃ y, L(y) ∧ (taggedWitnessQuery P Q)(t, x, y)) →
      ∃ y, y ∈ b ∧ (taggedWitnessQuery P Q)(t, x, y)
  · pexact (witness_closed_of_packWitnessQuery
      (fun t x y => (taggedWitnessQuery P Q)(t, x, y)))(d, b)[limit, level, closed]
  pconstructor
  · pintro x hx ⟨w, lw, related⟩
    pcases unpacked(e, x)[he, hx, ⟨w, lw, or_left[⟨empty, related⟩]⟩] with ⟨y, hy, tagged⟩
    pcases tagged with ⟨_, hp⟩ | ⟨denied, _⟩
    · pexact ⟨y, hy, hp⟩
    · pexact false_elim[denied[empty]]
  · pintro x hx ⟨w, lw, related⟩
    pcases unpacked(o, x)[ho, hx, ⟨w, lw, or_right[⟨nonempty, related⟩]⟩] with ⟨y, hy, tagged⟩
    pcases tagged with ⟨empty, _⟩ | ⟨_, hq⟩
    · pexact false_elim[nonempty[empty]]
    · pexact ⟨y, hy, hq⟩

end ZF

end FOL

/-!
## The next stage containing witnesses
- `SetTheory.witnessStageStep` takes an ordinal to the least later stage whose level contains
  witnesses for the elements of the original level. It fixes nonordinals.
- `ZF.exists_unique_witnessStageStep` proves that the step has exactly one value at every set.
- `ZF.witnessStageStep_of_ordinal` reads the order and witness properties of the resulting stage.
-/

namespace FOL

namespace SetTheory

/-- The level at j contains witnesses for all elements of the level at i that have witnesses
in L. -/
fol_def stageWitnesses over SetTheory (P : formula of 2) : formula of 2 :=
  fun i j => ∀ a b, constructibleLevel i a → constructibleLevel j b →
    ∀ x, x ∈ a → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)

/-- Take the least ordinal satisfying Q at i, with i itself as the value for nonordinal i. -/
fol_def leastOrdinalStep over SetTheory (Q : formula of 2) : formula of 2 :=
  fun i j => ordinal i ∧ ordinal j ∧ Q(i, j) ∧
    (∀ k, k ∈ j → ¬ Q(i, k)) ∨ ¬ ordinal i ∧ j = i

/-- Take the least ordinal above i whose level has the witnesses required at i. -/
fol_def witnessStageStep over SetTheory (P : formula of 2) : formula of 2 :=
  leastOrdinalStep (fun i j => i ∈ j ∧ (stageWitnesses P)(i, j))

end SetTheory

namespace ZF

open SetTheory

/-- If Q has an ordinal witness at every ordinal input, its least witnesses define a function
on the ordinal inputs. The function takes any other set to itself. -/
fol_theorem exists_unique_leastOrdinalStep (Q : formula of 2) : ZF ⊢
    (∀ i, ordinal i → ∃ j, ordinal j ∧ Q(i, j)) →
    ∀ i, ∃ j, (leastOrdinalStep Q)(i, j) ∧ ∀ k, (leastOrdinalStep Q)(i, k) → k = j := by
  pintro total i
  pcontradiction
  pintro noValue
  phave oi : ordinal i
  · pcontradiction
    pintro notOrdinal
    papply noValue
    pexists i
    pconstructor
    · pexact or_right[⟨notOrdinal, rfl⟩]
    · pintro k (⟨hi, _⟩ | ⟨_, eq⟩)
      · pexact false_elim[notOrdinal[hi]]
      · pexact eq
  pcases (exists_least_ordinal (fun j => Q(i, j)))[total(i)[oi]] with ⟨j, oj, hj, beforeJ⟩
  papply noValue
  pexists j
  pconstructor
  · pexact or_left[⟨oi, oj, hj, beforeJ⟩]
  · pintro k (⟨_, ok, qk, beforeK⟩ | ⟨notOrdinal, _⟩)
    · pcases ordinal_trichotomy(k, j)[ok, oj] with hkj | eq | hjk
      · pexact false_elim[beforeJ(k)[hkj, qk]]
      · pexact eq
      · pexact false_elim[beforeK(j)[hjk, hj]]
    · pexact false_elim[notOrdinal[oi]]

fol_theorem exists_later_stage_with_witnesses (P : formula of 2) : ZF ⊢
    ∀ i, ordinal i → ∃ j, ordinal j ∧ i ∈ j ∧ (stageWitnesses P)(i, j) := by
  pintro i oi
  pcases exists_level(i)[oi] with ⟨a, ha⟩
  pcases (exists_level_with_witnesses P)(a) with ⟨k, c, hc, atC⟩
  pcases ordinals_common_bound(i, k)[oi, and_left[hc]] with ⟨j, oj, hij, hkj⟩
  pexists j
  pconstructor
  · pexact oj
  pconstructor
  · pexact hij
  pintro a' b ha' hb x hx witness
  prw [constructibleLevel_unique(i, a', a)[ha', ha]] at hx
  pcases atC(x)[hx, witness] with ⟨y, hy, hP⟩
  phave contains := and_right[level_transitive_and_contains_earlier(j, b)[hb]]
  pexact ⟨y, contains(k, c)[hkj, hc](y)[hy], hP⟩

/-- The witness step is a total function, including at nonordinal inputs. -/
fol_theorem exists_unique_witnessStageStep (P : formula of 2) : ZF ⊢
    ∀ i, ∃ j, (witnessStageStep P)(i, j) ∧ ∀ k, (witnessStageStep P)(i, k) → k = j := by
  papply (exists_unique_leastOrdinalStep (fun i j => i ∈ j ∧ (stageWitnesses P)(i, j)))
  pexact (exists_later_stage_with_witnesses P)

/-- At an ordinal input, the witness step gives a strictly later level with the required
witnesses. -/
fol_theorem witnessStageStep_of_ordinal (P : formula of 2) : ZF ⊢
    ∀ i j, ordinal i → (witnessStageStep P)(i, j) → ordinal j ∧ i ∈ j ∧
      ∀ a b, constructibleLevel i a → constructibleLevel j b →
        ∀ x, x ∈ a → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro i j oi (⟨_, oj, ⟨hij, witnesses⟩, _⟩ | ⟨notOrdinal, _⟩)
  · pexact ⟨oj, hij, witnesses⟩
  · pexact false_elim[notOrdinal[oi]]

end ZF

end FOL

/-!
## Constructible levels closed under witnesses
`ZF.exists_witness_closed_level` builds a limit level above any given ordinal that contains
witnesses for its own elements, by iterating the least-witness stage along ω. At the limit,
any input appeared at an earlier stage and a witness appeared by the next one.
`ZF.exists_witness_closed_level_of_stages` proves this last step for a cofinal family of stages.
-/

namespace FOL.ZF

open SetTheory

/-- A family of stages closed under passing to larger witness bounds yields a level that
already contains the witnesses for its own elements. -/
fol_theorem exists_witness_closed_level_of_stages (P : formula of 2) : ZF ⊢ ∀ s r, s ∈ r →
    (∀ i, i ∈ r → ordinal i) →
    (∀ i, i ∈ r → ∃ j, j ∈ r ∧ i ∈ j ∧ ∀ a b, constructibleLevel i a →
      constructibleLevel j b → ∀ x, x ∈ a →
      (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)) →
    ∃ d b, limitOrdinal d ∧ s ∈ d ∧ constructibleLevel d b ∧
      ∀ x, x ∈ b → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro s r hs ordinals next
  phave cofinal : ∃ d, limitOrdinal d ∧ (∀ i, i ∈ r → i ∈ d) ∧
      ∀ k, k ∈ d → ∃ i, i ∈ r ∧ k ∈ i
  · papply exists_limitOrdinal_cofinal(r)[⟨s, hs⟩, ordinals]
    pintro i hi
    pcases next(i)[hi] with ⟨j, hj, hij, _⟩
    pexact ⟨j, hj, hij⟩
  pcases cofinal with ⟨d, limit, below, above⟩
  pcases exists_level(d)[and_left[limit]] with ⟨b, level⟩
  phave members : ∀ x, x ∈ b ↔ ∃ k u, k ∈ d ∧ constructibleLevel k u ∧ x ∈ u :=
      mem_limit_level_iff(d, b)[limit, level]
  pexists d, b
  pconstructor
  · pexact limit
  pconstructor
  · pexact below(s)[hs]
  pconstructor
  · pexact level
  pintro x hx hasWitness
  pcases and_left[members(x), hx] with ⟨k, u, hk, hu, hxu⟩
  pcases above(k)[hk] with ⟨i, hi, hki⟩
  pcases exists_level(i)[ordinals(i)[hi]] with ⟨a, ha⟩
  phave inc : ∀ x, x ∈ u → x ∈ a :=
      and_right[level_transitive_and_contains_earlier(i, a)[ha]](k, u)[hki, hu]
  pcases next(i)[hi] with ⟨j, hj, _, bounds⟩
  pcases exists_level(j)[ordinals(j)[hj]] with ⟨c, hc⟩
  pcases bounds(a, c)[ha, hc](x)[inc(x)[hxu], hasWitness] with ⟨y, hy, hP⟩
  pexact ⟨y, and_right[members(y), ⟨j, c, below(j)[hj], hc, hy⟩], hP⟩

/-- Above any given ordinal there is a limit level closed under witnesses for the given formula.
The formula may have additional free parameters. -/
fol_theorem exists_witness_closed_level (P : formula of 2) : ZF ⊢ ∀ s, ordinal s →
    ∃ d b, limitOrdinal d ∧ s ∈ d ∧ constructibleLevel d b ∧
      ∀ x, x ∈ b → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro s os
  phave iterate : ∀ i, ordinal i → ∃ r, i ∈ r ∧ (∀ j, j ∈ r → ordinal j) ∧
      ∀ j, j ∈ r → ∃ k, k ∈ r ∧ (witnessStageStep P)(j, k)
  · papply (exists_set_closed_under_iteration (fun u v => (witnessStageStep P)(u, v)))
    · pexact (exists_unique_witnessStageStep P)
    · pintro u v ou step
      pexact and_left[(witnessStageStep_of_ordinal P)(u, v)[ou, step]]
  pcases iterate(s)[os] with ⟨r, start, ordinals, closed⟩
  papply (exists_witness_closed_level_of_stages P)(s, r)[start, ordinals]
  pintro i hi
  pcases closed(i)[hi] with ⟨j, hj, step⟩
  pcases (witnessStageStep_of_ordinal P)(i, j)[ordinals(i)[hi], step] with ⟨_, properties⟩
  pexact ⟨j, hj, properties⟩

/-- The universal quantifier agrees between L and a level when its body agrees there
and every constructible counterexample has a counterexample in the level. -/
fol_theorem reflect_all_of_witness_closed (P : formula of 2) (Q : formula of 2) : ZF ⊢ ∀ d b,
    constructibleLevel d b →
    (∀ x, x ∈ b → (∃ y, L(y) ∧ ¬ P(x, y)) → ∃ y, y ∈ b ∧ ¬ P(x, y)) →
    (∀ x y, x ∈ b → y ∈ b → (P(x, y) ↔ Q(x, y))) →
    ∀ x, x ∈ b → ((∀ y, L(y) → P(x, y)) ↔ ∀ y, y ∈ b → Q(x, y)) := by
  pintro d b level closed agree x hx
  pconstructor
  · pintro allL y hy
    pexact and_left[agree(x, y)[hx, hy], allL(y)[⟨d, b, level, hy⟩]]
  · pintro allB y ly
    pcontradiction
    pintro counter
    pcases closed(x)[hx, ⟨y, ly, counter⟩] with ⟨z, hz, fails⟩
    pexact fails[and_right[agree(x, z)[hx, hz], allB(z)[hz]]]

end FOL.ZF

/-!
## Reflection for formulas evaluated on tuples
A tuple occupies one free variable. The other free variable of the level interpretation
names the level. A witness query specifies which witnesses must be present in that level
for the two interpretations to agree.
-/

namespace FOL

namespace SetTheory

/-- Each input from b that has a constructible witness has a witness in b. -/
fol_def witnessClosed over SetTheory (W : formula of 2) : term → formula := fun b =>
  ∀ x, x ∈ b → (∃ y, L(y) ∧ W(x, y)) → ∃ y, y ∈ b ∧ W(x, y)

/-- P and Q agree on tuples in every limit level closed under W. -/
fol_def reflectsPacked over SetTheory (W : formula of 2) (P : formula of 1)
    (Q : formula of 2) : formula :=
  ∀ d b, limitOrdinal d → constructibleLevel d b → witnessClosed W b →
    ∀ t, t ∈ b → (P(t) ↔ Q(b, t))

/-- Above every ordinal, a limit level agrees with the class interpretation on all its tuples. -/
fol_def reflectingLevels over SetTheory (P : formula of 1) (Q : formula of 2) : formula :=
  ∀ s, ordinal s → ∃ d b, limitOrdinal d ∧ s ∈ d ∧ constructibleLevel d b ∧
    ∀ t, t ∈ b → (P(t) ↔ Q(b, t))

/-- An atomic predicate reads the same tuple in both interpretations. -/
fol_def packedAtomLevel over SetTheory (P : formula of 1) : term → term → formula := fun b t => P(t)

fol_def packedImp over SetTheory (P R : formula of 1) : term → formula := fun t => P(t) → R(t)

fol_def packedLevelImp over SetTheory (Q S : formula of 2) : term → term → formula :=
  fun b t => Q(b, t) → S(b, t)

fol_def packedConj over SetTheory (P R : formula of 1) : term → formula := fun t => P(t) ∧ R(t)

fol_def packedLevelConj over SetTheory (Q S : formula of 2) : term → term → formula :=
  fun b t => Q(b, t) ∧ S(b, t)

fol_def packedDisj over SetTheory (P R : formula of 1) : term → formula := fun t => P(t) ∨ R(t)

fol_def packedLevelDisj over SetTheory (Q S : formula of 2) : term → term → formula :=
  fun b t => Q(b, t) ∨ S(b, t)

end SetTheory

namespace ZF

open SetTheory

fol_theorem reflectsPacked_atom (W : formula of 2) (P : formula of 1) : ZF ⊢
    reflectsPacked W P (packedAtomLevel P) := by
  pintro d b limit level closed t ht
  pconstructor
  all_goals (pintro h; pexact h)

/-- Both subformulas agree on the same level when it supplies witnesses for the combined query. -/
fol_theorem reflectsPacked_imp (W V : formula of 2) (P R : formula of 1)
    (Q S : formula of 2) : ZF ⊢
    reflectsPacked W P Q → reflectsPacked V R S →
    reflectsPacked (combineWitnessQueries W V) (packedImp P R) (packedLevelImp Q S) := by
  pintro agreeP agreeR d b limit level closed
  pcases (witness_closed_of_combineWitnessQueries W V)(d, b)[limit, level, closed]
    with ⟨closedW, closedV⟩
  pintro t ht
  phave left : P(t) ↔ Q(b, t) := agreeP(d, b)[limit, level, closedW](t)[ht]
  phave right : R(t) ↔ S(b, t) := agreeR(d, b)[limit, level, closedV](t)[ht]
  pconstructor
  · pintro f q
    pexact and_left[right, f[and_right[left, q]]]
  · pintro f p
    pexact and_right[right, f[and_left[left, p]]]

fol_theorem reflectsPacked_conj (W V : formula of 2) (P R : formula of 1)
    (Q S : formula of 2) : ZF ⊢
    reflectsPacked W P Q → reflectsPacked V R S →
    reflectsPacked (combineWitnessQueries W V) (packedConj P R) (packedLevelConj Q S) := by
  pintro agreeP agreeR d b limit level closed
  pcases (witness_closed_of_combineWitnessQueries W V)(d, b)[limit, level, closed]
    with ⟨closedW, closedV⟩
  pintro t ht
  phave left : P(t) ↔ Q(b, t) := agreeP(d, b)[limit, level, closedW](t)[ht]
  phave right : R(t) ↔ S(b, t) := agreeR(d, b)[limit, level, closedV](t)[ht]
  pconstructor
  · pintro ⟨p, r⟩
    pexact ⟨and_left[left, p], and_left[right, r]⟩
  · pintro ⟨q, s⟩
    pexact ⟨and_right[left, q], and_right[right, s]⟩

fol_theorem reflectsPacked_disj (W V : formula of 2) (P R : formula of 1)
    (Q S : formula of 2) : ZF ⊢
    reflectsPacked W P Q → reflectsPacked V R S →
    reflectsPacked (combineWitnessQueries W V) (packedDisj P R) (packedLevelDisj Q S) := by
  pintro agreeP agreeR d b limit level closed
  pcases (witness_closed_of_combineWitnessQueries W V)(d, b)[limit, level, closed]
    with ⟨closedW, closedV⟩
  pintro t ht
  phave left : P(t) ↔ Q(b, t) := agreeP(d, b)[limit, level, closedW](t)[ht]
  phave right : R(t) ↔ S(b, t) := agreeR(d, b)[limit, level, closedV](t)[ht]
  pconstructor
  · pintro (p | r)
    · pexact or_left[and_left[left, p]]
    · pexact or_right[and_left[right, r]]
  · pintro (q | s)
    · pexact or_left[and_right[left, q]]
    · pexact or_right[and_right[right, s]]

/-- A query certifying agreement supplies arbitrarily high levels reflecting the formula. -/
fol_theorem exists_level_of_reflectsPacked (W : formula of 2) (P : formula of 1)
    (Q : formula of 2) : ZF ⊢ reflectsPacked W P Q → reflectingLevels P Q := by
  pintro agrees s ord
  pcases (exists_witness_closed_level W)(s)[ord] with ⟨d, b, limit, above, level, closed⟩
  pexact ⟨d, b, limit, above, level, agrees(d, b)[limit, level, closed]⟩

/-- The reflecting level can contain every element of a prescribed set of parameters. -/
fol_theorem exists_reflecting_level_covering (P : formula of 1) (Q : formula of 2) : ZF ⊢
    reflectingLevels P Q → ∀ s, (∀ x, x ∈ s → L(x)) →
    ∃ d b, limitOrdinal d ∧ constructibleLevel d b ∧ (∀ x, x ∈ s → x ∈ b) ∧
      ∀ t, t ∈ b → (P(t) ↔ Q(b, t)) := by
  pintro reflect s parameters
  pcases exists_level_covering(s)[parameters] with ⟨i, a, first, contains⟩
  pcases reflect(i)[and_left[first]] with ⟨d, b, limit, above, level, agreement⟩
  phave includes : ∀ x, x ∈ a → x ∈ b :=
      and_right[level_transitive_and_contains_earlier(d, b)[level]](i, a)[above, first]
  phave covers : ∀ x, x ∈ s → x ∈ b
  · pintro x hx
    pexact includes(x)[contains(x)[hx]]
  pexact ⟨d, b, limit, level, covers, agreement⟩

extract_witness reflectsPacked_atom

end ZF

end FOL

/-!
## Quantification with ordered-pair environments
Both quantifiers extend a tuple by pairing the quantified value with the previous tuple.
`allPackedWitnessQuery` asks for a counterexample to the body, and `exPackedWitnessQuery` asks
for a witness satisfying it. Each query also includes the query for the body itself. Closure
under the combined query lets the class and level interpretations agree at the quantifier.
-/

namespace FOL

namespace SetTheory

/-- Universal quantification over constructible sets, with the quantified value first
in the ordered pair passed to `P`. -/
fol_def allPackedL over SetTheory (P : formula of 1) : term → formula :=
  fun e => ∀ x, L(x) → ∀ t, orderedPair x e t → P(t)

/-- Universal quantification over the members of `b`, with the quantified value first
in the ordered pair passed to `Q`. -/
fol_def allPackedLevel over SetTheory (Q : formula of 2) : term → term → formula :=
  fun b e => ∀ x, x ∈ b → ∀ t, orderedPair x e t → Q(b, t)

/-- The query for the subformula together with the search for a counterexample to `P`. -/
fol_def allPackedWitnessQuery over SetTheory (W : formula of 2) (P : formula of 1) :
    term → term → formula :=
  fun e y => combineWitnessQueries W (fun t x => ∃ u, (orderedPair x t u) ∧ ¬ P(u)) e y

fol_def exPackedL over SetTheory (P : formula of 1) : term → formula :=
  fun e => ∃ x t, L(x) ∧ orderedPair x e t ∧ P(t)

fol_def exPackedLevel over SetTheory (Q : formula of 2) : term → term → formula :=
  fun b e => ∃ x t, x ∈ b ∧ orderedPair x e t ∧ Q(b, t)

fol_def exPackedWitnessQuery over SetTheory (W : formula of 2) (P : formula of 1) :
    term → term → formula :=
  fun e y => combineWitnessQueries W (fun t x => ∃ u, orderedPair x t u ∧ P(u)) e y

end SetTheory

namespace ZF

open SetTheory

/-- If the tuple predicate reads the open subformula correctly after adding x, its
universal quantifier reads the relativized universal formula at the original tuple. -/
fol_theorem allPackedL_iff_of_orderedPair (P R : formula of 1) : ZF ⊢ ∀ t,
    (∀ x f, L(x) → orderedPair x t f → (P(f) ↔ R(x))) →
    (allPackedL P t ↔ ∀ x, L(x) → R(x)) := by
  pintro t agrees
  pconstructor
  · pintro allTuples x lx
    pcases orderedPair_exists(x, t) with ⟨f, pair⟩
    pexact and_left[agrees(x, f)[lx, pair], allTuples(x)[lx](f)[pair]]
  · pintro allValues x lx f pair
    pexact and_right[agrees(x, f)[lx, pair], allValues(x)[lx]]

/-- Agreement for the subformula under closure for its query yields agreement for
the universal quantifier under closure for the combined query. -/
fol_theorem reflect_all_packed_of_witness_closed (W : formula of 2) (P : formula of 1)
    (Q : formula of 2) : ZF ⊢ reflectsPacked W P Q →
    reflectsPacked (allPackedWitnessQuery W P) (allPackedL P) (allPackedLevel Q) := by
  pintro subformula d b limit level closed
  phave closures :
      (∀ t, t ∈ b → (∃ y, L(y) ∧ W(t, y)) → ∃ y, y ∈ b ∧ W(t, y)) ∧
      ∀ u, u ∈ b → (∃ x, L(x) ∧ ∃ t, orderedPair x u t ∧ ¬ P(t)) →
        ∃ x, x ∈ b ∧ ∃ t, orderedPair x u t ∧ ¬ P(t)
  · papply (witness_closed_of_combineWitnessQueries W
      (fun u x => ∃ t, (orderedPair x u t) ∧ ¬ P(t)))(d, b)[limit, level]
    prw [witnessClosed, allPackedWitnessQuery] at closed
    pexact closed
  pcases closures with ⟨closedW, closedCounter⟩
  phave agree : ∀ t, t ∈ b → (P(t) ↔ Q(b, t)) := subformula(d, b)[limit, level, closedW]
  pintro e he
  phave pairMem : ∀ x t, x ∈ b → orderedPair x e t → t ∈ b
  · pintro x t hx pair
    pexact orderedPair_mem_limit_level(d, b, x, e, t)[limit, level, hx, he, pair]
  prw [allPackedL, allPackedLevel]
  pconstructor
  · pintro allL x hx t pair
    phave ht : t ∈ b := pairMem(x, t)[hx, pair]
    pexact and_left[agree(t)[ht], allL(x)[⟨d, b, level, hx⟩](t)[pair]]
  · pintro allB x lx t pair
    pcontradiction
    pintro counter
    pcases closedCounter(e)[he, ⟨x, lx, t, pair, counter⟩] with ⟨z, hz, u, pairZ, fails⟩
    phave hu : u ∈ b := pairMem(z, u)[hz, pairZ]
    pexact fails[and_right[agree(u)[hu], allB(z)[hz](u)[pairZ]]]

fol_theorem reflectsPacked_ex (W : formula of 2) (P : formula of 1) (Q : formula of 2) : ZF ⊢
    reflectsPacked W P Q →
    reflectsPacked (exPackedWitnessQuery W P) (exPackedL P) (exPackedLevel Q) := by
  pintro subformula d b limit level closed
  phave closures : witnessClosed W b ∧
      ∀ e, e ∈ b → (∃ x, L(x) ∧ ∃ t, orderedPair x e t ∧ P(t)) →
        ∃ x, x ∈ b ∧ ∃ t, orderedPair x e t ∧ P(t)
  · papply (witness_closed_of_combineWitnessQueries W
        (fun e x => ∃ t, orderedPair x e t ∧ P(t)))(d, b)[limit, level]
    prw [witnessClosed, exPackedWitnessQuery] at closed
    pexact closed
  pcases closures with ⟨closedW, witnesses⟩
  phave agree := subformula(d, b)[limit, level, closedW]
  pintro e he
  pconstructor
  · pintro ⟨x, t, lx, pair, holds⟩
    pcases witnesses(e)[he, ⟨x, lx, t, pair, holds⟩] with ⟨y, hy, u, yu, hu⟩
    phave ub := orderedPair_mem_limit_level(d, b, y, e, u)[limit, level, hy, he, yu]
    pexact ⟨y, u, hy, yu, and_left[agree(u)[ub], hu]⟩
  · pintro ⟨x, t, hx, pair, holds⟩
    phave ht := orderedPair_mem_limit_level(d, b, x, e, t)[limit, level, hx, he, pair]
    pexact ⟨x, t, ⟨d, b, level, hx⟩, pair, and_right[agree(t)[ht], holds]⟩

end ZF

end FOL

/-! ## Coordinates of nested ordered pairs -/

namespace FOL.SetTheory

fol_def packedHead over SetTheory : term → term → formula := fun t x =>
  ∃ e, orderedPair x e t

fol_def packedTail over SetTheory (P : formula of 2) : term → term → formula := fun t x =>
  ∃ y e, orderedPair y e t ∧ P(e, x)

/-- The formula code for reading position `i` in a nested ordered pair.
The environment has slot 1 and the value has slot 0. -/
fol_def packedCoordinate over SetTheory (i : Nat) : formula of 2 :=
  ${primrec (fol_formula[SetTheory | packedHead #1 #0])
    (fun _ P => fol_formula[SetTheory | packedTail ${P} #1 #0]) i}

theorem packedCoordinate_zero : packedCoordinate 0 =
    packedHead (Term.var language 1) (Term.var language 0) := rfl

theorem packedCoordinate_succ : ∀ i, packedCoordinate (S i) =
    packedTail (packedCoordinate i) (Term.var language 1) (Term.var language 0) := by
  intro i
  rfl

fol_def equalPackedCoordinates over SetTheory (P Q : formula of 2) : term → formula := fun t =>
  ∃ x y, P(t, x) ∧ Q(t, y) ∧ x = y

fol_def memPackedCoordinates over SetTheory (P Q : formula of 2) : term → formula := fun t =>
  ∃ x y, P(t, x) ∧ Q(t, y) ∧ x ∈ y

/-- The unary formula code testing equality of coordinates `i` and `j`. -/
fol_def equalPacked over SetTheory (i j : Nat) : formula of 1 :=
  fun t => equalPackedCoordinates (packedCoordinate i) (packedCoordinate j) t

/-- The unary formula code testing membership of coordinate `i` in coordinate `j`. -/
fol_def memPacked over SetTheory (i j : Nat) : formula of 1 :=
  fun t => memPackedCoordinates (packedCoordinate i) (packedCoordinate j) t

theorem equalPacked_eq : ∀ i j, equalPacked i j =
    equalPackedCoordinates (packedCoordinate i) (packedCoordinate j) (Term.var language 0) := by
  intro i j
  rfl

theorem memPacked_eq : ∀ i j, memPacked i j =
    memPackedCoordinates (packedCoordinate i) (packedCoordinate j) (Term.var language 0) := by
  intro i j
  rfl

namespace PackedCoordinates

open Formula

theorem bound_neg : ∀ A, bound language (neg A) = bound language A := by
  intro A
  rw [neg, bound_imp language, bound_falsum language, max_of_ge _ _ (zero_le _)]

theorem bound_ex_le : ∀ A n, bound language A ≤ S n → bound language (ex A) ≤ n := by
  intro A n h
  rw [Formula.bound_ex language]
  change pred (bound language A) - n = 0
  rw [← pred_sub, ← sub_succ]
  exact h

theorem bound_conj_le : ∀ A B n, bound language A ≤ n → bound language B ≤ n →
    bound language (conj A B) ≤ n := by
  intro A B n hA hB
  rw [Formula.bound_conj language]
  exact max_le _ _ _ hA hB

theorem bound_disj_le : ∀ A B n, bound language A ≤ n → bound language B ≤ n →
    bound language (disj A B) ≤ n := by
  intro A B n hA hB
  rw [Formula.bound_disj language]
  exact max_le _ _ _ hA hB

theorem bound_unorderedPair_var_le : ∀ x y p n, x < n → y < n → p < n →
    bound language (unorderedPair (Term.var language x) (Term.var language y)
      (Term.var language p)) ≤ n := by
  intro x y p n hx hy hp
  let v := Term.var language
  let A := rel language language.mem (pair (v 0) (v (S p)))
  let B := disj (equal language (v 0) (v (S x))) (equal language (v 0) (v (S y)))
  have hz : 1 ≤ S n := and_right (succ_le_succ 0 n) (zero_le n)
  have ha : bound language A ≤ S n := by
    change bound language (rel language language.mem (pair (v 0) (v (S p)))) ≤ S n
    rw [bound_rel language language.mem _ isRelation_mem, mem_arity,
      Tuple.map_two (Term.bound language), Tuple.max_two, Term.bound_var language 0,
      Term.bound_var language (S p)]
    exact max_le _ _ _ hz (and_right (succ_le_succ (S p) n) hp)
  have he : ∀ j, j < n → bound language (equal language (v 0) (v (S j))) ≤ S n := by
    intro j hj
    rw [bound_equal language, Term.bound_var language 0, Term.bound_var language (S j)]
    exact max_le _ _ _ hz (and_right (succ_le_succ (S j) n) hj)
  have hb : bound language B ≤ S n := bound_disj_le _ _ _ (he x hx) (he y hy)
  rw [unorderedPair, Term.shift_var language 1 x, Term.shift_var language 1 y,
    Term.shift_var language 1 p, add_succ x 0, add_succ y 0, add_succ p 0,
    add_zero x, add_zero y, add_zero p]
  change bound language (all (conj (imp A B) (imp B A))) ≤ n
  rw [bound_all language]
  have h : bound language (conj (imp A B) (imp B A)) ≤ S n := by
    apply bound_conj_le
    · rw [bound_imp language]
      exact max_le _ _ _ ha hb
    · rw [bound_imp language]
      exact max_le _ _ _ hb ha
  change pred (bound language (conj (imp A B) (imp B A))) - n = 0
  rw [← pred_sub, ← sub_succ]
  exact h

theorem bound_orderedPair_var_le : ∀ x y p n, x < n → y < n → p < n →
    bound language (orderedPair (Term.var language x) (Term.var language y)
      (Term.var language p)) ≤ n := by
  intro x y p n hx hy hp
  have h0 : 0 < S (S n) := and_right (succ_le_succ 0 (S n)) (zero_le (S n))
  have h1 : 1 < S (S n) := and_right (succ_le_succ 1 (S n))
    (and_right (succ_le_succ 0 n) (zero_le n))
  have hs : ∀ j, j < n → j + 2 < S (S n) := by
    intro j hj
    rw [add_succ j 1, add_succ j 0, add_zero j, lt_succ, succ_le_succ]
    exact hj
  rw [orderedPair, Term.shift_var language 2 x, Term.shift_var language 2 y,
    Term.shift_var language 2 p]
  apply bound_ex_le
  apply bound_ex_le
  apply bound_conj_le
  · exact bound_unorderedPair_var_le _ _ _ _ (hs x hx) (hs x hx) h1
  · apply bound_conj_le
    · exact bound_unorderedPair_var_le _ _ _ _ (hs x hx) (hs y hy) h0
    · exact bound_unorderedPair_var_le _ _ _ _ h1 h0 (hs p hp)

theorem bound_packedHead : bound language
    (packedHead (Term.var language 1) (Term.var language 0)) ≤ 2 := by
  rw [packedHead, Term.shift_var language 1 0, Term.shift_var language 1 1]
  apply bound_ex_le
  exact bound_orderedPair_var_le 1 0 2 3 rfl rfl rfl

theorem eq_of_lt_two (f g : Nat → Nat) : f 0 = g 0 → f 1 = g 1 →
    ∀ i, i < 2 → f i = g i := by
  intro atZero atOne
  have first : 0 < 2 → f 0 = g 0 := fun _ => atZero
  have second : ∀ j, S j < 2 → f (S j) = g (S j) := by
    intro j hj
    have jZero : j = 0 := le_zero j
      (and_right (succ_le_succ j 0) (and_right (succ_le_succ (S j) 1) hj))
    have index : S j = 1 := eq_congr S jZero
    exact eq_trans (eq_congr f index) (eq_trans atOne (eq_symm (eq_congr g index)))
  exact nat_cases (fun i => i < 2 → f i = g i) first second

theorem bound_tail_lift : ∀ d i,
    Term.bound language (liftSubst (fun j => Term.var language (primrec 2 (fun _ _ => 0) j))
      language d i) ≤ 4 + d := by
  let v := Term.var language
  let g := fun i => v (primrec 2 (fun _ _ => 0) i)
  have result : ∀ d i, Term.bound language (liftSubst g language d i) ≤ 4 + d := by
    intro d i
    by_cases small : i < d
    · rw [liftSubst_of_lt g language d i small, Term.bound_var language i]
      exact le_trans (S i) d (4 + d) small (le_add_left 4 d)
    · have hd := le_of_not_lt d i small
      rw [liftSubst_of_le g language d i hd]
      let k := primrec 2 (fun _ _ => 0) (i - d)
      change Term.bound language (Term.shift language d (v k)) ≤ 4 + d
      rw [Term.shift_var language d k, Term.bound_var language (k + d), ← succ_add k d]
      have hk : ∀ j, S (primrec 2 (fun _ _ => 0) j) ≤ 4 := by
        apply nat_cases (fun j => S (primrec 2 (fun _ _ => 0) j) ≤ 4)
        · rfl
        · intro j
          rfl
      exact add_le_add_right (S k) 4 d (hk (i - d))
  exact result

theorem bound_subst_transport (f g : Nat → Nat) : ∀ P, bound language P ≤ 2 →
    (∀ i, i < 2 → f i = g i) →
    (∀ d i, Term.bound language (liftSubst g language d i) ≤ 4 + d) →
    bound language (subst f language P) ≤ 4 := by
  intro P hP agree lifted
  have same := subst_agree_below f g 2 agree P hP
  exact eq_subst (fun A => bound language A ≤ 4) (eq_symm same)
    (bound_subst_le g language 4 lifted P)

theorem tail_agree : ∀ i, i < 2 →
     consSubst (Term.var language 2) (consSubst (Term.var language 0) (shiftSubst language 2)) i =
       Term.var language (primrec 2 (fun _ _ => 0) i) := by
  let v := Term.var language
  let f := consSubst (v 2) (consSubst (v 0) (shiftSubst language 2))
  let g := fun i => v (primrec 2 (fun _ _ => 0) i)
  have first : 0 < 2 → f 0 = g 0 := fun _ => eq_refl (v 2)
  have second : ∀ j, S j < 2 → f (S j) = g (S j) := by
    intro j hi
    have hj : j = 0 := le_zero j
      (and_right (succ_le_succ j 0) (and_right (succ_le_succ (S j) 1) hi))
    let rest := consSubst (v 0) (shiftSubst language 2)
    have step : f (S j) = rest j := consSubst_succ (v 2) rest j
    have value : rest j = v 0 :=
      eq_trans (eq_congr rest hj) (consSubst_zero (v 0) (shiftSubst language 2))
    exact eq_trans step value
  exact nat_cases (fun i => i < 2 → f i = g i) first second

theorem bound_packedTail : ∀ P, bound language P ≤ 2 →
    bound language (packedTail P (Term.var language 1) (Term.var language 0)) ≤ 2 := by
  intro P hP
  let v := Term.var language
  let f := consSubst (v 2) (consSubst (v 0) (shiftSubst language 2))
  let g := fun i => v (primrec 2 (fun _ _ => 0) i)
  have agree : ∀ i, i < 2 → f i = g i := tail_agree
  have hB : bound language (subst f language P) ≤ 4 :=
    bound_subst_transport f g P hP agree bound_tail_lift
  rw [packedTail, Term.shift_var language 2 1, Term.shift_var language 2 0]
  apply bound_ex_le
  apply bound_ex_le
  apply bound_conj_le
  · exact bound_orderedPair_var_le 1 0 3 4 rfl rfl rfl
  · exact hB

end PackedCoordinates

/-- An indexed coordinate formula uses only the environment and the value slots. -/
theorem bound_packedCoordinate : ∀ i, Formula.bound language (packedCoordinate i) ≤ 2 := by
  intro i
  induction i with i ih
  · exact PackedCoordinates.bound_packedHead
  · rw [packedCoordinate_succ i]
    exact PackedCoordinates.bound_packedTail (packedCoordinate i) ih

theorem subst_consSubst_two (f g : Nat → Nat) : ∀ A t x, Formula.bound language A ≤ 2 →
    Formula.subst (consSubst x (consSubst t f)) language A =
      Formula.subst (consSubst x (consSubst t g)) language A := by
  intro A t x h
  let F := consSubst x (consSubst t f)
  let G := consSubst x (consSubst t g)
  exact subst_agree_below F G 2 (PackedCoordinates.eq_of_lt_two F G rfl rfl) A h

theorem subst_consSubst_var_zero_one (f : Nat → Nat) : ∀ A, Formula.bound language A ≤ 2 →
    Formula.subst (consSubst (Term.var language 0) (consSubst (Term.var language 1) f))
      language A = A := by
  intro A h
  let v := Term.var language
  let F := consSubst (v 0) (consSubst (v 1) f)
  have agree : ∀ i, i < 2 → F i = v i := PackedCoordinates.eq_of_lt_two F v rfl rfl
  exact eq_trans (subst_agree_below F v 2 agree A h) (Formula.subst_id language A)

fol_def packedCoordinateSuccAgreement over SetTheory (i : Nat) : formula :=
  ∀ x e t z, orderedPair x e t →
    ((packedCoordinate (S i))(t, z) ↔ (packedCoordinate i)(e, z))

fol_def packedTailAgreement over SetTheory (P : formula of 2) : formula :=
  ∀ x e t z, orderedPair x e t → (packedTail P t z ↔ P(e, z))

theorem packedCoordinateSuccAgreement_eq : ∀ i,
    packedCoordinateSuccAgreement i = packedTailAgreement (packedCoordinate i) := by
  intro i
  let C := packedCoordinate i
  let v := Term.var language
  let A := orderedPair (v 3) (v 2) (v 1)
  let B := Formula.subst (consSubst (v 0) (consSubst (v 2) (shiftSubst language 0))) language C
  let D := Formula.subst (consSubst (v 0) (consSubst (v 2) (shiftSubst language 4))) language C
  let E := Formula.subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 6))) language C
  let f := fun x y => Formula.all (Formula.all (Formula.all (Formula.all
    (Formula.imp A (Formula.conj (Formula.imp x y) (Formula.imp y x))))))
  have bd := bound_packedCoordinate i
  have hB : B = D := subst_consSubst_two (shiftSubst language 0) (shiftSubst language 4) C
    (v 2) (v 0) bd
  have hE : E = C := subst_consSubst_var_zero_one (shiftSubst language 6) C bd
  have hC : packedCoordinate (S i) = packedTail E (v 1) (v 0) := by
    rw [hE]
    exact packedCoordinate_succ i
  change f (packedCoordinate (S i)) B = f (packedTail E (v 1) (v 0)) D
  exact eq_congr₂ f hC hB

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem packedHead_iff_of_orderedPair : ZF ⊢ ∀ x e t z, orderedPair x e t →
    (packedHead t z ↔ z = x) := by
  pintro x e t z pair
  pconstructor
  · pintro ⟨f, other⟩
    pexact and_left[orderedPair_inj(z, f, x, e, t)[other, pair]]
  · pintro equal
    psubst equal
    pexact ⟨e, pair⟩

fol_theorem packedTail_iff_of_orderedPair (P : formula of 2) : ZF ⊢ ∀ x e t z,
    orderedPair x e t → (packedTail P t z ↔ P(e, z)) := by
  pintro x e t z pair
  pconstructor
  · pintro ⟨y, f, other, value⟩
    prw [and_right[orderedPair_inj(y, f, x, e, t)[other, pair]]] at value
    pexact value
  · pintro value
    pexact ⟨x, e, pair, value⟩

fol_theorem packedCoordinate_zero_iff_of_orderedPair : ZF ⊢ ∀ x e t z,
    orderedPair x e t → ((packedCoordinate 0)(t, z) ↔ z = x) := by
  pexact packedHead_iff_of_orderedPair

/-- Reading position `S i` of a formed pair is reading position `i` of its second component. -/
theorem packedCoordinate_succ_iff_of_orderedPair : ∀ i, (ZF ⊢ ∀ x e t z,
    orderedPair x e t → ((packedCoordinate (S i))(t, z) ↔ (packedCoordinate i)(e, z))) := by
  intro i
  change Provable language ZF.isAxiomOf (packedCoordinateSuccAgreement i)
  rw [packedCoordinateSuccAgreement_eq i]
  exact packedTail_iff_of_orderedPair (packedCoordinate i)

fol_theorem packedHead_unique : ZF ⊢ ∀ t x y, packedHead t x → packedHead t y → x = y :=
    by
  pintro t x y ⟨e, pair⟩ hy
  pexact eq_symm[and_left[packedHead_iff_of_orderedPair(x, e, t, y)[pair], hy]]

/-- Following the second component of a pair preserves uniqueness of the value read. -/
fol_theorem packedTail_unique (P : formula of 2) : ZF ⊢
    (∀ e x y, P(e, x) → P(e, y) → x = y) →
    ∀ t x y, packedTail P t x → packedTail P t y → x = y := by
  pintro unique t x y ⟨z, e, pair, value⟩ hy
  pexact unique(e, x, y)[value, and_left[(packedTail_iff_of_orderedPair P)(z, e, t, y)[pair], hy]]

/-- If each lookup has its specified value, the packed equality test compares those values. -/
fol_theorem equalPackedCoordinates_iff (P Q : formula of 2) : ZF ⊢ ∀ t x y,
    (∀ u, P(t, u) ↔ u = x) → (∀ v, Q(t, v) ↔ v = y) →
    (equalPackedCoordinates P Q t ↔ x = y) := by
  pintro t x y first second
  pconstructor
  · pintro ⟨u, v, pu, qv, same⟩
    prw [and_left[first(u), pu], and_left[second(v), qv]] at same
    pexact same
  · pintro same
    pexact ⟨x, y, and_right[first(x), rfl], and_right[second(y), rfl], same⟩

/-- If each lookup has its specified value, the packed membership test compares those values. -/
fol_theorem memPackedCoordinates_iff (P Q : formula of 2) : ZF ⊢ ∀ t x y,
    (∀ u, P(t, u) ↔ u = x) → (∀ v, Q(t, v) ↔ v = y) →
    (memPackedCoordinates P Q t ↔ x ∈ y) := by
  pintro t x y first second
  pconstructor
  · pintro ⟨u, v, pu, qv, member⟩
    prw [and_left[first(u), pu], and_left[second(v), qv]] at member
    pexact member
  · pintro member
    pexact ⟨x, y, and_right[first(x), rfl], and_right[second(y), rfl], member⟩

end FOL.ZF

/-!
## Indexed coordinate agreement
`ZF.equalPacked_iff` and `ZF.memPacked_iff` match atomic coordinate tests on nested ordered
pairs with shifted indexed coordinate formulas.
-/

namespace FOL.SetTheory

namespace PackedCoordinates

open Formula

fol_def coordinateTestCode over SetTheory (P Q R : formula of 2) (t : term of 2) : formula :=
  ∃ x y, P(t(x, y), x) ∧ Q(t(x, y), y) ∧ R(x, y)

theorem subst_packedCoordinateSlots (f g : Nat → Nat) : ∀ P x t,
    bound language P ≤ 2 →
    subst f language (subst (consSubst x (consSubst t g)) language P) =
      subst (consSubst (Term.subst f language x)
        (consSubst (Term.subst f language t) g)) language P := by
  intro P x t hp
  let G := consSubst x (consSubst t g)
  let A := fun i => Term.subst f language (G i)
  let B := consSubst (Term.subst f language x) (consSubst (Term.subst f language t) g)
  have a0 : G 0 = x := consSubst_zero x (consSubst t g)
  have a1 : G 1 = t := eq_trans (consSubst_succ x (consSubst t g) 0) (consSubst_zero t g)
  have b0 : B 0 = Term.subst f language x :=
    consSubst_zero (Term.subst f language x) (consSubst (Term.subst f language t) g)
  have b1 : B 1 = Term.subst f language t :=
    eq_trans (consSubst_succ (Term.subst f language x) (consSubst (Term.subst f language t) g) 0)
      (consSubst_zero (Term.subst f language t) g)
  have c0 : A 0 = B 0 := by
    change Term.subst f language (G 0) = B 0
    rw [a0, b0]
  have c1 : A 1 = B 1 := by
    change Term.subst f language (G 1) = B 1
    rw [a1, b1]
  have agree : ∀ i, i < 2 → A i = B i := eq_of_lt_two A B c0 c1
  exact eq_trans (subst_comp f G language P) (subst_agree_below A B 2 agree P hp)

theorem subst_neg (h : Nat → Nat) : ∀ a,
    subst h language (neg a) = neg (subst h language a) := by
  intro a
  rw [neg, subst_imp h, subst_falsum h]
  rfl

theorem subst_ex (h : Nat → Nat) : ∀ a,
    subst h language (ex a) = ex (subst (liftSubst h language 1) language a) :=
  Formula.subst_ex h language

theorem subst_conj (h : Nat → Nat) : ∀ a b,
    subst h language (conj a b) = conj (subst h language a) (subst h language b) :=
  Formula.subst_conj h language

theorem subst_coordinateTestCode (f : Nat → Nat) : ∀ P Q R,
    bound language P ≤ 2 → bound language Q ≤ 2 → bound language R ≤ 2 →
    subst f language (coordinateTestCode P Q R (Term.var language 2)) =
      coordinateTestCode P Q R (Term.shift language 2 (f 0)) := by
  intro P Q R hP hQ hR
  let v := Term.var language
  let g := shiftSubst language 2
  let F := liftSubst f language 2
  let p := subst (consSubst (v 1) (consSubst (v 2) g)) language P
  let q := subst (consSubst (v 0) (consSubst (v 2) g)) language Q
  let A := conj p (conj q R)
  have lift : ∀ i, liftSubst (liftSubst f language 1) language 1 i = F i :=
    liftSubst_liftSubst f language 1 1
  have h0 : F 0 = v 0 := liftSubst_of_lt f language 2 0 rfl
  have h1 : F 1 = v 1 := liftSubst_of_lt f language 2 1 rfl
  have h2 : F 2 = Term.shift language 2 (f 0) :=
    liftSubst_of_le f language 2 2 (le_refl 2)
  have hR' : subst F language R = R :=
    eq_trans (subst_agree_below F v 2 (eq_of_lt_two F v h0 h1) R hR) (subst_id language R)
  have hp : subst F language p =
      subst (consSubst (v 1) (consSubst (Term.shift language 2 (f 0)) g)) language P := by
    rw [subst_packedCoordinateSlots F g P (v 1) (v 2) hP,
      Term.subst_var F language 1, Term.subst_var F language 2, h1, h2]
  have hq : subst F language q =
      subst (consSubst (v 0) (consSubst (Term.shift language 2 (f 0)) g)) language Q := by
    rw [subst_packedCoordinateSlots F g Q (v 0) (v 2) hQ,
      Term.subst_var F language 0, Term.subst_var F language 2, h0, h2]
  change subst f language (ex (ex A)) = _
  rw [subst_ex f, subst_ex (liftSubst f language 1),
    subst_congr (liftSubst (liftSubst f language 1) language 1) F language lift A,
    subst_conj F p (conj q R), subst_conj F q R, hp, hq, hR']
  rfl

theorem coordinateTestCode_eq (P Q : Nat) : ∀ j,
    equalPackedCoordinates P Q (Term.var language j) =
      coordinateTestCode P Q (equal language (Term.var language 1) (Term.var language 0))
        (Term.var language (j + 2)) := by
  intro j
  rw [equalPackedCoordinates, Term.shift_var language 2 j]
  rfl

theorem coordinateTestCode_mem (P Q : Nat) : ∀ j,
    memPackedCoordinates P Q (Term.var language j) =
      coordinateTestCode P Q (rel language language.mem (pair (Term.var language 1)
        (Term.var language 0)))
        (Term.var language (j + 2)) := by
  intro j
  rw [memPackedCoordinates, Term.shift_var language 2 j]
  rfl

theorem bound_eq_atom :
    bound language (equal language (Term.var language 1) (Term.var language 0)) ≤ 2 := by
  rw [bound_equal language, Term.bound_var language 1, Term.bound_var language 0]
  exact max_le _ _ _ (le_refl 2) rfl

theorem bound_mem_atom :
    bound language (rel language language.mem (pair (Term.var language 1)
      (Term.var language 0))) ≤ 2 := by
  rw [bound_rel language language.mem _ isRelation_mem, mem_arity,
    Tuple.map_two (Term.bound language), Tuple.max_two, Term.bound_var language 1,
    Term.bound_var language 0]
  exact max_le _ _ _ (le_refl 2) rfl

theorem subst_testAtTwo : ∀ i j R, bound language R ≤ 2 →
    subst (consSubst (Term.var language 2) (shiftSubst language 0)) language
      (coordinateTestCode (packedCoordinate i) (packedCoordinate j) R (Term.var language 2)) =
        coordinateTestCode (packedCoordinate i) (packedCoordinate j) R (Term.var language 4) := by
  intro i j R hR
  let v := Term.var language
  let F := consSubst (v 2) (shiftSubst language 0)
  have eqn := subst_coordinateTestCode F (packedCoordinate i) (packedCoordinate j) R
    (bound_packedCoordinate i) (bound_packedCoordinate j) hR
  rw [consSubst_zero (v 2) (shiftSubst language 0), Term.shift_var language 2 2] at eqn
  exact eqn

fol_def equalPackedIndexedAgreement over SetTheory (i j : Nat) : formula :=
  ∀ t x y, (∀ u, (packedCoordinate i)(t, u) ↔ u = x) →
    (∀ v, (packedCoordinate j)(t, v) ↔ v = y) →
    ((equalPacked i j)(t) ↔ x = y)

fol_def memPackedIndexedAgreement over SetTheory (i j : Nat) : formula :=
  ∀ t x y, (∀ u, (packedCoordinate i)(t, u) ↔ u = x) →
    (∀ v, (packedCoordinate j)(t, v) ↔ v = y) →
    ((memPacked i j)(t) ↔ x ∈ y)

fol_def equalPackedLookupAgreement over SetTheory (P Q : formula of 2) : formula :=
  ∀ t x y, (∀ u, P(t, u) ↔ u = x) → (∀ v, Q(t, v) ↔ v = y) →
    (equalPackedCoordinates P Q t ↔ x = y)

fol_def memPackedLookupAgreement over SetTheory (P Q : formula of 2) : formula :=
  ∀ t x y, (∀ u, P(t, u) ↔ u = x) → (∀ v, Q(t, v) ↔ v = y) →
    (memPackedCoordinates P Q t ↔ x ∈ y)

def lookupAt (d i : Nat) : Nat :=
  let v := Term.var language;
  subst (consSubst (v 0) (consSubst (v 3) (shiftSubst language d))) language (packedCoordinate i)

fol_def coordinateAgreementCode over SetTheory (A B : formula of 4) (T R : formula of 3) :
    formula :=
  ∀ t x y, (∀ u, A(t, x, y, u) ↔ u = x) → (∀ v, B(t, x, y, v) ↔ v = y) →
    (T(t, x, y) ↔ R(t, x, y))

theorem lookupAt_eq : ∀ i, lookupAt 0 i = lookupAt 4 i := by
  intro i
  exact subst_consSubst_two (shiftSubst language 0) (shiftSubst language 4)
    (packedCoordinate i) (Term.var language 3) (Term.var language 0) (bound_packedCoordinate i)

theorem equalPackedIndexedAgreement_eq : ∀ i j,
    equalPackedIndexedAgreement i j =
      equalPackedLookupAgreement (packedCoordinate i) (packedCoordinate j) := by
  intro i j
  let v := Term.var language
  let F := consSubst (v 2) (shiftSubst language 0)
  let E := equal language (v 1) (v 0)
  let left := subst F language (equalPacked i j)
  let P := subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 5))) language
    (packedCoordinate i)
  let Q := subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 5))) language
    (packedCoordinate j)
  let right := equalPackedCoordinates P Q (v 2)
  have positions : 2 + 2 = 4 := rfl
  have eqn : left = right := by
    change subst F language (equalPacked i j) = right
    rw [equalPacked_eq i j, coordinateTestCode_eq (packedCoordinate i) (packedCoordinate j) 0]
    change subst (consSubst (v 2) (shiftSubst language 0)) language
      (coordinateTestCode (packedCoordinate i) (packedCoordinate j) E (v 2)) = right
    rw [subst_testAtTwo i j E bound_eq_atom]
    change coordinateTestCode (packedCoordinate i) (packedCoordinate j) E (v 4) =
      equalPackedCoordinates P Q (v 2)
    rw [subst_consSubst_var_zero_one (shiftSubst language 5) (packedCoordinate i)
      (bound_packedCoordinate i),
      subst_consSubst_var_zero_one (shiftSubst language 5) (packedCoordinate j)
        (bound_packedCoordinate j),
      coordinateTestCode_eq (packedCoordinate i) (packedCoordinate j) 2, positions]
  change coordinateAgreementCode (lookupAt 0 i) (lookupAt 0 j) left E =
    coordinateAgreementCode (lookupAt 4 i) (lookupAt 4 j) right E
  rw [lookupAt_eq i, lookupAt_eq j, eqn]

theorem memPackedIndexedAgreement_eq : ∀ i j,
    memPackedIndexedAgreement i j =
      memPackedLookupAgreement (packedCoordinate i) (packedCoordinate j) := by
  intro i j
  let v := Term.var language
  let F := consSubst (v 2) (shiftSubst language 0)
  let E := rel language language.mem (pair (v 1) (v 0))
  let left := subst F language (memPacked i j)
  let P := subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 5))) language
    (packedCoordinate i)
  let Q := subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 5))) language
    (packedCoordinate j)
  let right := memPackedCoordinates P Q (v 2)
  have positions : 2 + 2 = 4 := rfl
  have eqn : left = right := by
    change subst F language (memPacked i j) = right
    rw [memPacked_eq i j, coordinateTestCode_mem (packedCoordinate i) (packedCoordinate j) 0]
    change subst (consSubst (v 2) (shiftSubst language 0)) language
      (coordinateTestCode (packedCoordinate i) (packedCoordinate j) E (v 2)) = right
    rw [subst_testAtTwo i j E bound_mem_atom]
    change coordinateTestCode (packedCoordinate i) (packedCoordinate j) E (v 4) =
      memPackedCoordinates P Q (v 2)
    rw [subst_consSubst_var_zero_one (shiftSubst language 5) (packedCoordinate i)
      (bound_packedCoordinate i),
      subst_consSubst_var_zero_one (shiftSubst language 5) (packedCoordinate j)
        (bound_packedCoordinate j),
      coordinateTestCode_mem (packedCoordinate i) (packedCoordinate j) 2, positions]
  change coordinateAgreementCode (lookupAt 0 i) (lookupAt 0 j) left E =
    coordinateAgreementCode (lookupAt 4 i) (lookupAt 4 j) right E
  rw [lookupAt_eq i, lookupAt_eq j, eqn]

end PackedCoordinates

end FOL.SetTheory

namespace FOL.ZF

open SetTheory SetTheory.PackedCoordinates

/-- If coordinates `i` and `j` of `t` read exactly `x` and `y`, the indexed
equality test holds precisely when `x = y`. -/
theorem equalPacked_iff : ∀ i j, (ZF ⊢ ∀ t x y,
    (∀ u, (packedCoordinate i)(t, u) ↔ u = x) →
    (∀ v, (packedCoordinate j)(t, v) ↔ v = y) →
    ((equalPacked i j)(t) ↔ x = y)) := by
  intro i j
  change Provable language ZF.isAxiomOf (equalPackedIndexedAgreement i j)
  rw [equalPackedIndexedAgreement_eq i j]
  exact equalPackedCoordinates_iff (packedCoordinate i) (packedCoordinate j)

/-- If coordinates `i` and `j` of `t` read exactly `x` and `y`, the indexed
membership test holds precisely when `x ∈ y`. -/
theorem memPacked_iff : ∀ i j, (ZF ⊢ ∀ t x y,
    (∀ u, (packedCoordinate i)(t, u) ↔ u = x) →
    (∀ v, (packedCoordinate j)(t, v) ↔ v = y) →
    ((memPacked i j)(t) ↔ x ∈ y)) := by
  intro i j
  change Provable language ZF.isAxiomOf (memPackedIndexedAgreement i j)
  rw [memPackedIndexedAgreement_eq i j]
  exact memPackedCoordinates_iff (packedCoordinate i) (packedCoordinate j)

end FOL.ZF

/-! ## Structural recursion for reflecting levels -/

namespace FOL.SetTheory.Reflection

open Formula

/-- Insert k new slots after the argument of a unary predicate. -/
def underOne (k p : Nat) : Nat :=
  subst (consSubst (Term.var language 0) (shiftSubst language (S k))) language p

/-- Insert k new slots after the two arguments of a binary predicate. -/
def underTwo (k p : Nat) : Nat :=
  subst (consSubst (Term.var language 0)
    (consSubst (Term.var language 1) (shiftSubst language (S (S k))))) language p

theorem underOne_zero : ∀ p, underOne 0 p = p := by
  intro p
  exact eq_trans (subst_congr _ (Term.var language) language
    (fun i => eq_trans (consSubst_shiftSubst language 0 i) (shiftSubst_zero language i)) p)
    (subst_id language p)

theorem underTwo_zero : ∀ p, underTwo 0 p = p := ZF.separation.subst_identitySubst

/-- Codes for the witness query and the interpretations on a tuple in L and in a level. -/
def description (w p q : Nat) : Nat := pair w (pair p q)

def query (d : Nat) : Nat := unpairLeft d

def inL (d : Nat) : Nat := unpairLeft (unpairRight d)

def atLevel (d : Nat) : Nat := unpairRight (unpairRight d)

def claim (d : Nat) : Nat := reflectsPacked (query d) (inL d) (atLevel d)

theorem claim_description : ∀ w p q, claim (description w p q) = reflectsPacked w p q := by
  intro w p q
  let d := description w p q
  have hw : query d = w := unpairLeft_pair w (pair p q)
  have tail : unpairRight d = pair p q := unpairRight_pair w (pair p q)
  have hp : inL d = p := eq_trans (eq_congr unpairLeft tail) (unpairLeft_pair p q)
  have hq : atLevel d = q := eq_trans (eq_congr unpairRight tail) (unpairRight_pair p q)
  change reflectsPacked (query d) (inL d) (atLevel d) = _
  rw [hw, hp, hq]

def atomLevel (p : Nat) : Nat :=
  packedAtomLevel (underOne 2 p) (Term.var language 1) (Term.var language 0)

def binaryQuery (w v : Nat) : Nat :=
  combineWitnessQueries (underTwo 2 w) (underTwo 2 v) (Term.var language 1) (Term.var language 0)

def impInL (p r : Nat) : Nat :=
  packedImp (underOne 1 p) (underOne 1 r) (Term.var language 0)

def impAtLevel (q s : Nat) : Nat :=
  packedLevelImp (underTwo 2 q) (underTwo 2 s) (Term.var language 1) (Term.var language 0)

def conjInL (p r : Nat) : Nat :=
  packedConj (underOne 1 p) (underOne 1 r) (Term.var language 0)

def conjAtLevel (q s : Nat) : Nat :=
  packedLevelConj (underTwo 2 q) (underTwo 2 s) (Term.var language 1) (Term.var language 0)

def disjInL (p r : Nat) : Nat :=
  packedDisj (underOne 1 p) (underOne 1 r) (Term.var language 0)

def disjAtLevel (q s : Nat) : Nat :=
  packedLevelDisj (underTwo 2 q) (underTwo 2 s) (Term.var language 1) (Term.var language 0)

def allQuery (w p : Nat) : Nat :=
  allPackedWitnessQuery (underTwo 2 w) (underOne 2 p) (Term.var language 1) (Term.var language 0)

def allInL (p : Nat) : Nat := allPackedL (underOne 1 p) (Term.var language 0)

def allAtLevel (q : Nat) : Nat :=
  allPackedLevel (underTwo 2 q) (Term.var language 1) (Term.var language 0)

def exQuery (w p : Nat) : Nat :=
  exPackedWitnessQuery (underTwo 2 w) (underOne 2 p) (Term.var language 1) (Term.var language 0)

def exInL (p : Nat) : Nat := exPackedL (underOne 1 p) (Term.var language 0)

def exAtLevel (q : Nat) : Nat :=
  exPackedLevel (underTwo 2 q) (Term.var language 1) (Term.var language 0)

def atomDescription (p : Nat) : Nat := description falsum p (atomLevel p)

def impDescription : Nat → Nat → Nat := fun a b =>
  description (binaryQuery (query a) (query b)) (impInL (inL a) (inL b))
    (impAtLevel (atLevel a) (atLevel b))

def conjDescription : Nat → Nat → Nat := fun a b =>
  description (binaryQuery (query a) (query b)) (conjInL (inL a) (inL b))
    (conjAtLevel (atLevel a) (atLevel b))

def disjDescription : Nat → Nat → Nat := fun a b =>
  description (binaryQuery (query a) (query b)) (disjInL (inL a) (inL b))
    (disjAtLevel (atLevel a) (atLevel b))

def allDescription : Nat → Nat := fun a =>
  description (allQuery (query a) (inL a)) (allInL (inL a)) (allAtLevel (atLevel a))

def exDescription : Nat → Nat := fun a =>
  description (exQuery (query a) (inL a)) (exInL (inL a)) (exAtLevel (atLevel a))

def equalDescription : Nat → Nat → Nat := fun t u =>
  atomDescription (equalPacked (Term.arg language t) (Term.arg language u))

def memDescription : Nat → Nat → Nat := fun _ xs =>
  atomDescription (memPacked (Term.arg language (unpairLeft xs))
    (Term.arg language (unpairRight xs)))

/-- The query and interpretations computed by formula recursion without building a proof. -/
def formulaDescription : Nat → Nat :=
  Formula.rec equalDescription memDescription impDescription conjDescription disjDescription
    allDescription exDescription language (atomDescription falsum) (atomDescription verum)

theorem formulaDescription_falsum : formulaDescription falsum = atomDescription falsum := by
  rw [formulaDescription, Formula.rec_falsum _ _ _ _ _ _ _ language _ _]

theorem formulaDescription_verum : formulaDescription verum = atomDescription verum := by
  rw [formulaDescription, Formula.rec_verum _ _ _ _ _ _ _ language _ _]

theorem formulaDescription_equal : ∀ i j,
    formulaDescription (equal language (Term.var language i) (Term.var language j)) =
      atomDescription (equalPacked i j) := by
  intro i j
  rw [formulaDescription, Formula.rec_equal _ _ _ _ _ _ _ language _ _
    (Term.var language i) (Term.var language j), equalDescription,
    Term.arg_var language i, Term.arg_var language j]

theorem formulaDescription_mem : ∀ i j,
    formulaDescription (ZF.separation.member i j) = atomDescription (memPacked i j) := by
  intro i j
  let t := Term.var language i
  let u := Term.var language j
  change formulaDescription (rel language language.mem (pair t u)) = _
  rw [formulaDescription, Formula.rec_rel _ _ _ _ _ _ _ language _ _ language.mem (pair t u)
    isRelation_mem, memDescription,
    unpairLeft_pair t u, unpairRight_pair t u, Term.arg_var language i, Term.arg_var language j]

theorem formulaDescription_imp : ∀ A B, formulaDescription (imp A B) =
    impDescription (formulaDescription A) (formulaDescription B) := by
  intro A B
  rw [formulaDescription, Formula.rec_imp _ _ _ _ _ _ _ language _ _ A B]
  rfl

theorem formulaDescription_conj : ∀ A B, formulaDescription (conj A B) =
    conjDescription (formulaDescription A) (formulaDescription B) := by
  intro A B
  rw [formulaDescription, Formula.rec_conj _ _ _ _ _ _ _ language _ _ A B]
  rfl

theorem formulaDescription_disj : ∀ A B, formulaDescription (disj A B) =
    disjDescription (formulaDescription A) (formulaDescription B) := by
  intro A B
  rw [formulaDescription, Formula.rec_disj _ _ _ _ _ _ _ language _ _ A B]
  rfl

theorem formulaDescription_all : ∀ A,
    formulaDescription (all A) = allDescription (formulaDescription A) := by
  intro A
  rw [formulaDescription, Formula.rec_all _ _ _ _ _ _ _ language _ _ A]
  rfl

theorem formulaDescription_ex : ∀ A,
    formulaDescription (ex A) = exDescription (formulaDescription A) := by
  intro A
  rw [formulaDescription, Formula.rec_ex _ _ _ _ _ _ _ language _ _ A]
  rfl

theorem impDescription_provable : ∀ x y, Provable language ZF.isAxiomOf
    (imp (claim x) (imp (claim y) (claim (impDescription x y)))) := by
  intro x y
  rw [impDescription, claim_description]
  exact ZF.reflectsPacked_imp (query x) (query y) (inL x) (inL y) (atLevel x) (atLevel y)

theorem conjDescription_provable : ∀ x y, Provable language ZF.isAxiomOf
    (imp (claim x) (imp (claim y) (claim (conjDescription x y)))) := by
  intro x y
  rw [conjDescription, claim_description]
  exact ZF.reflectsPacked_conj (query x) (query y) (inL x) (inL y) (atLevel x) (atLevel y)

theorem disjDescription_provable : ∀ x y, Provable language ZF.isAxiomOf
    (imp (claim x) (imp (claim y) (claim (disjDescription x y)))) := by
  intro x y
  rw [disjDescription, claim_description]
  exact ZF.reflectsPacked_disj (query x) (query y) (inL x) (inL y) (atLevel x) (atLevel y)

theorem allDescription_provable : ∀ x, Provable language ZF.isAxiomOf
    (imp (claim x) (claim (allDescription x))) := by
  intro x
  rw [allDescription, claim_description]
  exact ZF.reflect_all_packed_of_witness_closed (query x) (inL x) (atLevel x)

theorem exDescription_provable : ∀ x, Provable language ZF.isAxiomOf
    (imp (claim x) (claim (exDescription x))) := by
  intro x
  rw [exDescription, claim_description]
  exact ZF.reflectsPacked_ex (query x) (inL x) (atLevel x)

/-- A reflection step pairs its description with a checked ZF proof of agreement. -/
def ProvesDescription (d r : Nat) : QFProp :=
  unpairLeft r = d ∧ IsProofOf language ZF.isAxiomOf (claim d) (unpairRight r)

theorem provesDescription_pair : ∀ d p, IsProofOf language ZF.isAxiomOf (claim d) p →
    ProvesDescription d (pair d p) := by
  intro d p checked
  rw [ProvesDescription, unpairLeft_pair, unpairRight_pair]
  exact ⟨rfl, checked⟩

def reflectAtom (p : Nat) : Nat :=
  pair (atomDescription p) (ZF.reflectsPacked_atom.witness falsum p)

theorem reflectAtom_correct : ∀ p, ProvesDescription (atomDescription p) (reflectAtom p) := by
  intro p
  apply provesDescription_pair
  rw [atomDescription, claim_description]
  exact ZF.reflectsPacked_atom.witness_correct falsum p

def reflectBinary (desc rule : Nat → Nat → Nat) : Nat → Nat → Nat := fun a b =>
  let x := unpairLeft a;
  let y := unpairLeft b;
  let d := desc x y;
  let first := Proof.mp (imp (claim y) (claim d)) (rule x y) (unpairRight a);
  pair d (Proof.mp (claim d) first (unpairRight b))

theorem reflectBinary_correct (desc rule : Nat → Nat → Nat) :
    (∀ x y, IsProofOf language ZF.isAxiomOf (imp (claim x) (imp (claim y) (claim (desc x y))))
      (rule x y)) → ∀ x y a b, ProvesDescription x a → ProvesDescription y b →
      ProvesDescription (desc x y) (reflectBinary desc rule a b) := by
  rintro checked x y a b ⟨hx, left⟩ ⟨hy, right⟩
  rw [reflectBinary, hx, hy]
  apply provesDescription_pair
  exact IsProofOf.mp language ZF.isAxiomOf _ _ _ _
    (IsProofOf.mp language ZF.isAxiomOf _ _ _ _ (checked x y) left) right

def reflectQuantifier (desc rule : Nat → Nat) : Nat → Nat := fun a =>
  let x := unpairLeft a;
  let d := desc x;
  pair d (Proof.mp (claim d) (rule x) (unpairRight a))

theorem reflectQuantifier_correct (desc rule : Nat → Nat) :
    (∀ x, IsProofOf language ZF.isAxiomOf (imp (claim x) (claim (desc x))) (rule x)) →
    ∀ x a, ProvesDescription x a → ProvesDescription (desc x) (reflectQuantifier desc rule a) := by
  rintro checked x a ⟨hx, child⟩
  rw [reflectQuantifier, hx]
  apply provesDescription_pair
  exact IsProofOf.mp language ZF.isAxiomOf _ _ _ _ (checked x) child

def reflectFormula (i c d : Nat → Nat → Nat) (a e : Nat → Nat) : Nat → Nat :=
  Formula.rec (fun t u => reflectAtom (equalPacked (Term.arg language t) (Term.arg language u)))
    (fun j xs => reflectAtom (memPacked (Term.arg language (unpairLeft xs))
      (Term.arg language (unpairRight xs))))
    (reflectBinary impDescription i) (reflectBinary conjDescription c)
    (reflectBinary disjDescription d) (reflectQuantifier allDescription a)
    (reflectQuantifier exDescription e) language (reflectAtom falsum) (reflectAtom verum)

extract_scoped_witness impDescription_provable conjDescription_provable disjDescription_provable
  allDescription_provable exDescription_provable

theorem claim_provable : ∀ A, Provable language ZF.isAxiomOf (claim (formulaDescription A)) := by
  obtain_witness
    i, hi from impDescription_provable
    c, hc from conjDescription_provable
    d, hd from disjDescription_provable
    a, ha from allDescription_provable
    e, he from exDescription_provable
  let run := reflectFormula i c d a e
  have result : ∀ A, ProvesDescription (formulaDescription A) (run A) := by
    intro A
    induction A using Formula.induction_of_bool _ language (by decide)
    · rw [reflectFormula, Formula.rec_falsum _ _ _ _ _ _ _ language _ _,
        formulaDescription_falsum]
      exact reflectAtom_correct falsum
    · rw [reflectFormula, Formula.rec_verum _ _ _ _ _ _ _ language _ _,
        formulaDescription_verum]
      exact reflectAtom_correct verum
    · intro t u
      rw [reflectFormula, Formula.rec_equal _ _ _ _ _ _ _ language _ _ t u,
        formulaDescription, Formula.rec_equal _ _ _ _ _ _ _ language _ _ t u]
      exact reflectAtom_correct (equalPacked (Term.arg language t) (Term.arg language u))
    · intro j xs hj
      rw [reflectFormula, Formula.rec_rel _ _ _ _ _ _ _ language _ _ j xs hj,
        formulaDescription, Formula.rec_rel _ _ _ _ _ _ _ language _ _ j xs hj]
      exact reflectAtom_correct (memPacked (Term.arg language (unpairLeft xs))
        (Term.arg language (unpairRight xs)))
    · intro A B hA hB
      rw [reflectFormula, Formula.rec_imp _ _ _ _ _ _ _ language _ _ A B,
        formulaDescription_imp]
      exact reflectBinary_correct impDescription i hi (formulaDescription A)
        (formulaDescription B) (run A) (run B) hA hB
    · intro A B hA hB
      rw [reflectFormula, Formula.rec_conj _ _ _ _ _ _ _ language _ _ A B,
        formulaDescription_conj]
      exact reflectBinary_correct conjDescription c hc (formulaDescription A)
        (formulaDescription B) (run A) (run B) hA hB
    · intro A B hA hB
      rw [reflectFormula, Formula.rec_disj _ _ _ _ _ _ _ language _ _ A B,
        formulaDescription_disj]
      exact reflectBinary_correct disjDescription d hd (formulaDescription A)
        (formulaDescription B) (run A) (run B) hA hB
    · intro A hA
      rw [reflectFormula, Formula.rec_all _ _ _ _ _ _ _ language _ _ A,
        formulaDescription_all]
      exact reflectQuantifier_correct allDescription a ha (formulaDescription A) (run A) hA
    · intro A hA
      rw [reflectFormula, Formula.rec_ex _ _ _ _ _ _ _ language _ _ A,
        formulaDescription_ex]
      exact reflectQuantifier_correct exDescription e he (formulaDescription A) (run A) hA
  intro A
  exact ⟨unpairRight (run A), and_right (result A)⟩

/-- At arbitrarily high levels the interpretations computed from A agree on all tuples. -/
theorem reflectingLevels_provable : ∀ A, Provable language ZF.isAxiomOf
    (reflectingLevels (inL (formulaDescription A)) (atLevel (formulaDescription A))) := by
  intro A
  let d := formulaDescription A
  let w := query d
  let p := inL d
  let q := atLevel d
  let result := reflectingLevels p q
  have rule : Provable language ZF.isAxiomOf (imp (claim d) result) :=
    ZF.exists_level_of_reflectsPacked w p q
  exact Provable.mp language ZF.isAxiomOf (claim d) result rule (claim_provable A)

end FOL.SetTheory.Reflection

end
