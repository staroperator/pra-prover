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

- `ZF.exists_level_with_witnesses`, `ZF.collection_in_L`, and
  `ZF.replacement_in_L_of_range_separation` bound existential witnesses in `L` and reduce
  Replacement in `L` to Separation in `L`.
- `ZF.exists_witness_closed_level` and `ZF.reflect_all_packed_of_witness_closed` build limit
  levels closed under witness queries and reflect universal quantifiers over packed tuples.
- `ZF.equalPacked_iff` and `ZF.memPacked_iff` match atomic coordinate tests on nested ordered
  pairs with shifted indexed coordinate formulas.
- `SetTheory.Reflection.reflectingLevels_provable` constructs, by structural recursion on any
  formula code `A`, a ZF proof that every `L`-level can be extended to a limit level
  reflecting `A`.
-/

pra

/-! ## Witness bounds in the constructible hierarchy -/

namespace FOL

namespace ZF

open SetTheory

fol_def witnessStage over SetTheory (P : formula of 2) : formula of 2 :=
  fun x i => ∃ a, (constructibleLevel i a) ∧ ∃ y, y ∈ a ∧ P(x, y)

fol_def leastWitnessLevel over SetTheory (P : formula of 2) : formula of 2 :=
  fun x a => ∃ i, (constructibleLevel i a) ∧ (∃ y, y ∈ a ∧ P(x, y)) ∧
    ∀ j, j ∈ i → ¬ (witnessStage P)(x, j)

fol_theorem exists_least_witness_level (P : formula of 2) : ZF ⊢
    ∀ x, (∃ y, L(y) ∧ P(x, y)) → ∃ a, (leastWitnessLevel P)(x, a) := by
  pintro x witness
  pcases witness with ⟨y, ⟨k, c, levelC, hyc⟩, hP⟩
  phave minimize : (∃ j, (ordinal j) ∧ (witnessStage P)(x, j)) →
      ∃ i, (ordinal i) ∧ (witnessStage P)(x, i) ∧
        ∀ j, j ∈ i → ¬ (witnessStage P)(x, j)
  · pexact (exists_least_ordinal (fun i => (witnessStage P)(x, i)))
  phave least : ∃ i, (ordinal i) ∧ (witnessStage P)(x, i) ∧
      ∀ j, j ∈ i → ¬ (witnessStage P)(x, j)
  · papply minimize
    pexists k
    pconstructor
    · pcases levelC with ⟨ok, _⟩
      pexact ok
    · pexists c
      pconstructor
      · pexact levelC
      · pexists y
        pconstructor
        · pexact hyc
        · pexact hP
  pcases least with ⟨i, _, ⟨a, ha, atA⟩, beforeI⟩
  pexists a
  pexists i
  pconstructor
  · pexact ha
  pconstructor
  · pexact atA
  · pexact beforeI

fol_theorem leastWitnessLevel_unique (P : formula of 2) : ZF ⊢ ∀ x a b,
    (leastWitnessLevel P)(x, a) → (leastWitnessLevel P)(x, b) → b = a := by
  pintro x a b leastA leastB
  pcases leastA with ⟨i, levelA, atA, beforeI⟩
  pcases leastB with ⟨j, levelB, atB, beforeJ⟩
  phave compare : j ∈ i ∨ j = i ∨ i ∈ j
  · papply ordinal_trichotomy[j, i]
    · pcases levelB with ⟨oj, _⟩
      pexact oj
    · pcases levelA with ⟨oi, _⟩
      pexact oi
  pcases compare with hji | eq | hij
  · pexfalso
    papply beforeI[j]
    · pexact hji
    · pexists b
      pconstructor
      · pexact levelB
      · pexact atB
  · papply constructibleLevel_unique[i, b, a]
    · prw [← eq]
      pexact levelB
    · pexact levelA
  · pexfalso
    papply beforeJ[i]
    · pexact hij
    · pexists a
      pconstructor
      · pexact levelA
      · pexact atA

fol_theorem exists_unique_witness_level (P : formula of 2) : ZF ⊢
    ∀ x, (∃ y, L(y) ∧ P(x, y)) → ∃ a, (leastWitnessLevel P)(x, a) ∧
      ∀ b, (leastWitnessLevel P)(x, b) → b = a := by
  pintro x witness
  phave first : ∃ a, (leastWitnessLevel P)(x, a)
  · papply (exists_least_witness_level P)[x]
    pexact witness
  pcases first with ⟨a, ha⟩
  pexists a
  pconstructor
  · pexact ha
  · pintro b hb
    papply (leastWitnessLevel_unique P)[x, a, b]
    · pexact ha
    · pexact hb

/-- A single level contains a witness for every member of s that has a constructible witness
for P. The formula may have additional free set parameters. -/
fol_theorem exists_level_with_witnesses (P : formula of 2) : ZF ⊢ ∀ s,
    ∃ i b, (constructibleLevel i b) ∧
      ∀ x, x ∈ s → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro s
  phave domain : ∃ d, ∀ x, x ∈ d ↔ x ∈ s ∧ ∃ y, L(y) ∧ P(x, y)
  · papply (separate (fun domain x => ∃ y, L(y) ∧ P(x, y)))[s]
  pcases domain with ⟨d, hd⟩
  phave levels : ∃ r, ∀ a, a ∈ r ↔ ∃ x, x ∈ d ∧ (leastWitnessLevel P)(x, a)
  · phave collect : (∀ x, x ∈ d → ∃ a, (leastWitnessLevel P)(x, a) ∧
          ∀ b, (leastWitnessLevel P)(x, b) → b = a) →
        ∃ r, ∀ a, a ∈ r ↔ ∃ x, x ∈ d ∧ (leastWitnessLevel P)(x, a)
    · pexact (ZF.replacement (fun domain x a => (leastWitnessLevel P)(x, a)))[d]
    · papply collect
      pintro x hx
      phave inDomain : x ∈ s ∧ ∃ y, L(y) ∧ P(x, y)
      · papply hd[x]
        pexact hx
      pcases inDomain with ⟨_, witness⟩
      papply (exists_unique_witness_level P)[x]
      pexact witness
  pcases levels with ⟨r, hr⟩
  phave cover : ∃ i b, (constructibleLevel i b) ∧ ∀ a, a ∈ r → a ∈ b
  · papply exists_level_covering[r]
    pintro a ha
    phave located : ∃ x, x ∈ d ∧ (leastWitnessLevel P)(x, a)
    · papply hr[a]
      pexact ha
    pcases located with ⟨x, _, ⟨i, levelA, _⟩⟩
    papply constructibleLevel_constructible[i, a]
    pexact levelA
  pcases cover with ⟨i, b, levelB, contains⟩
  phave trans : (transitive b)
  · papply level_transitive_and_contains_earlier[i, b]
    pexact levelB
  pexists i
  pexists b
  pconstructor
  · pexact levelB
  · pintro x hx witness
    phave hxd : x ∈ d
    · papply hd[x]
      pconstructor
      · pexact hx
      · pexact witness
    phave least : ∃ a, (leastWitnessLevel P)(x, a) ∧
        ∀ c, (leastWitnessLevel P)(x, c) → c = a
    · papply (exists_unique_witness_level P)[x]
      pexact witness
    pcases least with ⟨a, ha, _⟩
    phave hab : a ∈ b
    · papply contains[a]
      papply hr[a]
      pexists x
      pconstructor
      · pexact hxd
      · pexact ha
    pcases ha with ⟨j, levelA, ⟨y, hya, hP⟩, _⟩
    pexists y
    pconstructor
    · papply trans[a, y]
      · pexact hab
      · pexact hya
    · pexact hP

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
  pcases (exists_level_with_witnesses P)[a] with ⟨i, b, level, witnesses⟩
  pexists b
  pconstructor
  · papply constructibleLevel_constructible[i, b]
    pexact level
  · pintro x hx
    papply witnesses[x]
    · pexact hx
    · papply total[x]
      pexact hx

fol_def constructibleRangeBounds over SetTheory : formula :=
  (∀ a x, L(a) → x ∈ a → L(x)) ∧
    ∀ s, (∀ y, y ∈ s → L(y)) → ∃ b, L(b) ∧ ∀ y, y ∈ s → y ∈ b

/-- Transitivity of L and a common constructible bound for any set of constructible objects. -/
fol_theorem constructibleRangeBounds_provable : ZF ⊢ constructibleRangeBounds := by
  pconstructor
  · pexact transitive_L
  · pintro s elements
    phave bounded : ∃ i b, (constructibleLevel i b) ∧ ∀ x, x ∈ s → x ∈ b
    · papply exists_level_covering[s]
      pexact elements
    pcases bounded with ⟨i, b, level, contains⟩
    pexists b
    pconstructor
    · papply constructibleLevel_constructible[i, b]
      pexact level
    · pexact contains

/-- Ambient Replacement forms the range. The bound and the Separation instance place it in L. -/
fol_theorem replacement_in_L_of_range_bound_and_separation (P : formula of 3) : ZF ⊢
    constructibleRangeBounds → (rangeSeparationInL P) → (replacement.replacementInL P) := by
  pintro properties separate a ha functional
  pcases properties with ⟨transitive, bound⟩
  phave range : ∃ s, ∀ y, y ∈ s ↔ ∃ x, x ∈ a ∧ L(y) ∧ P(a, x, y)
  · phave replace :
        (∀ x, x ∈ a → ∃ y, (L(y) ∧ P(a, x, y)) ∧
          ∀ z, L(z) ∧ P(a, x, z) → z = y) →
        ∃ s, ∀ y, y ∈ s ↔ ∃ x, x ∈ a ∧ L(y) ∧ P(a, x, y)
    · pexact (replacement (fun d x y => L(y) ∧ P(d, x, y)))[a]
    · papply replace
      pintro x hx
      pcontradiction
      pintro denied
      papply functional[x]
      · papply transitive[a, x]
        · pexact ha
        · pexact hx
      · pexact hx
      · pintro y hy value
        pcases value with ⟨hxy, unique⟩
        papply denied
        pexists y
        pconstructor
        · pconstructor
          · pexact hy
          · pexact hxy
        · pintro z hz
          pcases hz with ⟨hlz, hxz⟩
          papply unique[z]
          · pexact hlz
          · pexact hxz
  pcases range with ⟨s, members⟩
  phave bounded : ∃ b, L(b) ∧ ∀ y, y ∈ s → y ∈ b
  · papply bound[s]
    pintro y hy
    phave inRange : ∃ x, x ∈ a ∧ L(y) ∧ P(a, x, y)
    · papply members[y]
      pexact hy
    pcases inRange with ⟨x, _, hly, _⟩
    pexact hly
  pcases bounded with ⟨b, hb, contains⟩
  phave atA : ∀ b, L(b) →
      (∀ y, L(y) → ¬ (∀ x, L(x) → ¬ (x ∈ a ∧ P(a, x, y))) → y ∈ b) →
      ¬ ∀ r, L(r) → ¬ ∀ y, L(y) → (y ∈ r ↔ ¬ ∀ x, L(x) → ¬ (x ∈ a ∧ P(a, x, y)))
  · papply separate[a]
    pexact ha
  papply atA[b]
  · pexact hb
  · pintro y hy image
    pcontradiction
    pintro outside
    papply image
    pintro x hlx witness
    pcases witness with ⟨hx, hxy⟩
    papply outside
    papply contains[y]
    papply members[y]
    pexists x
    pconstructor
    · pexact hx
    pconstructor
    · pexact hy
    · pexact hxy

extract_witness replacement_in_L_of_range_bound_and_separation

/-- A single bounded Separation instance in L suffices for the given Replacement instance. -/
fol_theorem replacement_in_L_of_range_separation (P : formula of 3) : ZF ⊢
    (rangeSeparationInL P) → (replacement.replacementInL P) := by
  papply (replacement_in_L_of_range_bound_and_separation P)
  pexact constructibleRangeBounds_provable

end FOL.ZF

/-! ## Packing witness queries -/

namespace FOL

namespace SetTheory

/-- The witness `y` satisfies `R` on the coordinates of the ordered pair `t`. -/
fol_def packWitnessQuery over SetTheory (R : formula of 3) : formula of 2 :=
  fun t y => ∃ u x, (orderedPair u x t) ∧ R(u, x, y)

fol_def taggedWitnessQuery over SetTheory (P : formula of 2) (Q : formula of 2) : formula of 3 :=
  fun e x y => (empty e) ∧ P(x, y) ∨ ¬ (empty e) ∧ Q(x, y)

/-- The first coordinate of the input selects `P` when empty and `Q` otherwise. -/
fol_def combineWitnessQueries over SetTheory (P : formula of 2) (Q : formula of 2) :
    term → term → formula :=
  fun t y => (packWitnessQuery (fun e x z => (taggedWitnessQuery P Q)(e, x, z)))(t, y)

end SetTheory

namespace ZF

open SetTheory

/-- Closure under the packed query supplies witnesses for all pairs of inputs from the level. -/
fol_theorem witness_closed_of_packWitnessQuery (R : formula of 3) : ZF ⊢ ∀ d b,
    (limitOrdinal d) → (constructibleLevel d b) →
    (∀ t, t ∈ b → (∃ y, L(y) ∧ (packWitnessQuery R)(t, y)) →
      ∃ y, y ∈ b ∧ (packWitnessQuery R)(t, y)) →
    ∀ u x, u ∈ b → x ∈ b →
      (∃ y, L(y) ∧ R(u, x, y)) → ∃ y, y ∈ b ∧ R(u, x, y) := by
  pintro d b limit level closed u x hu hx witness
  pcases orderedPair_exists[u, x] with ⟨t, pair⟩
  phave packed : ∃ y, y ∈ b ∧ (packWitnessQuery R)(t, y)
  · papply closed[t]
    · papply orderedPair_mem_limit_level[d, b, u, x, t]
      · pexact limit
      · pexact level
      · pexact hu
      · pexact hx
      · pexact pair
    · pcases witness with ⟨y, ly, related⟩
      pexists y
      pconstructor
      · pexact ly
      · pexists u
        pexists x
        pconstructor
        · pexact pair
        · pexact related
  pcases packed with ⟨y, hy, v, z, other, related⟩
  phave same : u = v ∧ x = z
  · papply orderedPair_inj[u, x, v, z, t]
    · pexact pair
    · pexact other
  pcases same with ⟨eqU, eqX⟩
  pexists y
  pconstructor
  · pexact hy
  · psubst eqU
    psubst eqX
    pexact related

fol_theorem inductiveSet_of_limitOrdinal : ZF ⊢ ∀ d, (limitOrdinal d) → (inductiveSet d) := by
  pintro d limit
  pcases ZF.emptySet with ⟨e, empty⟩
  phave ord : (ordinal d)
  · pcases limit with ⟨od, _⟩
    pexact od
  phave comparison : e ∈ d ∨ e = d ∨ d ∈ e
  · papply ordinal_trichotomy[e, d]
    · papply ordinal_empty[e]
      pexact empty
    · pexact ord
  pconstructor
  · pexists e
    pconstructor
    · pcases comparison with he | eq | hd
      · pexact he
      · pcases limit with ⟨_, inhabited, _⟩
        pcases inhabited with ⟨x, hx⟩
        pexfalso
        phave absent : x ∉ d
        · phave reverse : d = e
          · psymm
            pexact eq
          psubst reverse
          pexact empty[x]
        papply absent
        pexact hx
      · pexfalso
        papply empty[d]
        pexact hd
    · pexact empty
  · pintro i hi
    pcases successor_exists[i] with ⟨j, next⟩
    pexists j
    pconstructor
    · papply successor_mem_of_mem_limitOrdinal[d, i, j]
      · pexact limit
      · pexact hi
      · pexact next
    · pexact next

/-- Closure under the combined query supplies witnesses for each query inside the level. -/
fol_theorem witness_closed_of_combineWitnessQueries (P : formula of 2) (Q : formula of 2) :
    ZF ⊢ ∀ d b, (limitOrdinal d) → (constructibleLevel d b) →
      (∀ t, t ∈ b → (∃ y, L(y) ∧ (combineWitnessQueries P Q t y)) →
        ∃ y, y ∈ b ∧ (combineWitnessQueries P Q t y)) →
      (∀ x, x ∈ b → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)) ∧
      ∀ x, x ∈ b → (∃ y, L(y) ∧ Q(x, y)) → ∃ y, y ∈ b ∧ Q(x, y) := by
  pintro d b limit level closed
  phave closedUnderSuccessor : (inductiveSet b)
  · papply inductiveSet_of_limit_level[d, b]
    · pexact limit
    · papply inductiveSet_of_limitOrdinal[d]
      pexact limit
    · pexact level
  pcases closedUnderSuccessor with ⟨⟨e, he, empty⟩, next⟩
  phave existsOne : ∃ o, o ∈ b ∧ (successor e o)
  · papply next[e]
    pexact he
  pcases existsOne with ⟨o, ho, succ⟩
  phave nonempty : ¬ (empty o)
  · pintro denied
    papply denied[e]
    papply successor_mem_self[e, o]
    pexact succ
  phave unpacked : ∀ t x, t ∈ b → x ∈ b →
      (∃ y, L(y) ∧ (taggedWitnessQuery P Q)(t, x, y)) →
      ∃ y, y ∈ b ∧ (taggedWitnessQuery P Q)(t, x, y)
  · papply (witness_closed_of_packWitnessQuery
      (fun t x y => (taggedWitnessQuery P Q)(t, x, y)))[d, b]
    · pexact limit
    · pexact level
    · pexact closed
  pconstructor
  · pintro x hx witness
    phave found : ∃ y, y ∈ b ∧ (taggedWitnessQuery P Q)(e, x, y)
    · papply unpacked[e, x]
      · pexact he
      · pexact hx
      · pcases witness with ⟨y, ly, related⟩
        pexists y
        pconstructor
        · pexact ly
        · pleft
          pconstructor
          · pexact empty
          · pexact related
    pcases found with ⟨y, hy, related⟩
    pexists y
    pconstructor
    · pexact hy
    · pcases related with ⟨_, hp⟩ | ⟨denied, _⟩
      · pexact hp
      · pexfalso
        papply denied
        pexact empty
  · pintro x hx witness
    phave found : ∃ y, y ∈ b ∧ (taggedWitnessQuery P Q)(o, x, y)
    · papply unpacked[o, x]
      · pexact ho
      · pexact hx
      · pcases witness with ⟨y, ly, related⟩
        pexists y
        pconstructor
        · pexact ly
        · pright
          pconstructor
          · pexact nonempty
          · pexact related
    pcases found with ⟨y, hy, related⟩
    pexists y
    pconstructor
    · pexact hy
    · pcases related with ⟨empty, _⟩ | ⟨_, hq⟩
      · pexfalso
        papply nonempty
        pexact empty
      · pexact hq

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
  fun i j => ∀ a b, (constructibleLevel i a) → (constructibleLevel j b) →
    ∀ x, x ∈ a → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)

/-- Take the least ordinal satisfying Q at i, with i itself as the value for nonordinal i. -/
fol_def leastOrdinalStep over SetTheory (Q : formula of 2) : formula of 2 :=
  fun i j => (ordinal i) ∧ (ordinal j) ∧ Q(i, j) ∧
    (∀ k, k ∈ j → ¬ Q(i, k)) ∨ ¬ (ordinal i) ∧ j = i

/-- Take the least ordinal above i whose level has the witnesses required at i. -/
fol_def witnessStageStep over SetTheory (P : formula of 2) : formula of 2 :=
  leastOrdinalStep (fun i j => i ∈ j ∧ (stageWitnesses P)(i, j))

end SetTheory

namespace ZF

open SetTheory

/-- If Q has an ordinal witness at every ordinal input, its least witnesses define a function
on the ordinal inputs. The function takes any other set to itself. -/
fol_theorem exists_unique_leastOrdinalStep (Q : formula of 2) : ZF ⊢
    (∀ i, (ordinal i) → ∃ j, (ordinal j) ∧ Q(i, j)) →
    ∀ i, ∃ j, (leastOrdinalStep Q)(i, j) ∧ ∀ k, (leastOrdinalStep Q)(i, k) → k = j := by
  pintro total i
  pcontradiction
  pintro noValue
  phave oi : (ordinal i)
  · pcontradiction
    pintro notOrdinal
    papply noValue
    pexists i
    pconstructor
    · pright
      pconstructor
      · pexact notOrdinal
      · prefl
    · pintro k hk
      pcases hk with h | h
      · pcases h with ⟨hi, _⟩
        pexfalso
        papply notOrdinal
        pexact hi
      · pcases h with ⟨_, eq⟩
        pexact eq
  phave least : ∃ j, (ordinal j) ∧ Q(i, j) ∧ ∀ k, k ∈ j → ¬ Q(i, k)
  · papply (exists_least_ordinal (fun j => Q(i, j)))
    papply total[i]
    pexact oi
  pcases least with ⟨j, oj, hj, beforeJ⟩
  papply noValue
  pexists j
  pconstructor
  · pleft
    pconstructor
    · pexact oi
    pconstructor
    · pexact oj
    pconstructor
    · pexact hj
    · pexact beforeJ
  · pintro k hk
    pcases hk with h | h
    · pcases h with ⟨_, ok, qk, beforeK⟩
      phave compare : k ∈ j ∨ k = j ∨ j ∈ k
      · papply ordinal_trichotomy[k, j]
        · pexact ok
        · pexact oj
      pcases compare with hkj | eq | hjk
      · pexfalso
        papply beforeJ[k]
        · pexact hkj
        · pexact qk
      · pexact eq
      · pexfalso
        papply beforeK[j]
        · pexact hjk
        · pexact hj
    · pcases h with ⟨notOrdinal, _⟩
      pexfalso
      papply notOrdinal
      pexact oi

fol_theorem exists_later_stage_with_witnesses (P : formula of 2) : ZF ⊢
    ∀ i, (ordinal i) → ∃ j, (ordinal j) ∧ i ∈ j ∧ (stageWitnesses P)(i, j) := by
  pintro i oi
  phave level : ∃ a, (constructibleLevel i a)
  · papply exists_level[i]
    pexact oi
  pcases level with ⟨a, ha⟩
  phave witnesses : ∃ k c, (constructibleLevel k c) ∧
      ∀ x, x ∈ a → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ c ∧ P(x, y)
  · pexact (exists_level_with_witnesses P)[a]
  pcases witnesses with ⟨k, c, hc, atC⟩
  phave bound : ∃ j, (ordinal j) ∧ i ∈ j ∧ k ∈ j
  · papply ordinals_common_bound[i, k]
    · pexact oi
    · pcases hc with ⟨ok, _⟩
      pexact ok
  pcases bound with ⟨j, oj, hij, hkj⟩
  pexists j
  pconstructor
  · pexact oj
  pconstructor
  · pexact hij
  · pintro a' b ha' hb x hx witness
    phave eq : a' = a
    · papply constructibleLevel_unique[i, a', a]
      · pexact ha'
      · pexact ha
    phave fromC : ∃ y, y ∈ c ∧ P(x, y)
    · papply atC[x]
      · prw [← eq]
        pexact hx
      · pexact witness
    pcases fromC with ⟨y, hy, hP⟩
    phave properties : (transitive b) ∧
        ∀ t d, t ∈ j → (constructibleLevel t d) → ∀ z, z ∈ d → z ∈ b
    · papply level_transitive_and_contains_earlier[j, b]
      pexact hb
    pcases properties with ⟨_, contains⟩
    phave includes : ∀ z, z ∈ c → z ∈ b
    · papply contains[k, c]
      · pexact hkj
      · pexact hc
    pexists y
    pconstructor
    · papply includes[y]
      pexact hy
    · pexact hP

/-- The witness step is a total function, including at nonordinal inputs. -/
fol_theorem exists_unique_witnessStageStep (P : formula of 2) : ZF ⊢
    ∀ i, ∃ j, (witnessStageStep P)(i, j) ∧ ∀ k, (witnessStageStep P)(i, k) → k = j := by
  phave chooseLeast :
      (∀ i, (ordinal i) → ∃ j, (ordinal j) ∧ i ∈ j ∧ (stageWitnesses P)(i, j)) →
      ∀ i, ∃ j, (witnessStageStep P)(i, j) ∧ ∀ k, (witnessStageStep P)(i, k) → k = j
  · pexact (exists_unique_leastOrdinalStep (fun i j => i ∈ j ∧ (stageWitnesses P)(i, j)))
  · papply chooseLeast
    pexact (exists_later_stage_with_witnesses P)

/-- At an ordinal input, the witness step gives a strictly later level with the required
witnesses. -/
fol_theorem witnessStageStep_of_ordinal (P : formula of 2) : ZF ⊢
    ∀ i j, (ordinal i) → (witnessStageStep P)(i, j) → (ordinal j) ∧ i ∈ j ∧
      ∀ a b, (constructibleLevel i a) → (constructibleLevel j b) →
        ∀ x, x ∈ a → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro i j oi step
  pcases step with h | h
  · pcases h with ⟨_, oj, ⟨hij, witnesses⟩, _⟩
    pconstructor
    · pexact oj
    pconstructor
    · pexact hij
    · pexact witnesses
  · pcases h with ⟨notOrdinal, _⟩
    pexfalso
    papply notOrdinal
    pexact oi

end ZF

end FOL

/-!
## Constructible levels closed under witnesses
`ZF.exists_witness_closed_level` iterates the least witness stage along ω. At the limit,
any input appeared at an earlier stage and a witness appeared by the next one.
`ZF.exists_witness_closed_level_of_stages` proves this last step for a cofinal family of stages.
-/

namespace FOL.ZF

open SetTheory

/-- A family of stages closed under passing to larger witness bounds yields a level that
already contains the witnesses for its own elements. -/
fol_theorem exists_witness_closed_level_of_stages (P : formula of 2) : ZF ⊢ ∀ s r, s ∈ r →
    (∀ i, i ∈ r → (ordinal i)) →
    (∀ i, i ∈ r → ∃ j, j ∈ r ∧ i ∈ j ∧ ∀ a b, (constructibleLevel i a) →
      (constructibleLevel j b) → ∀ x, x ∈ a →
      (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)) →
    ∃ d b, (limitOrdinal d) ∧ s ∈ d ∧ (constructibleLevel d b) ∧
      ∀ x, x ∈ b → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro s r hs ordinals next
  phave cofinal : ∃ d, (limitOrdinal d) ∧ (∀ i, i ∈ r → i ∈ d) ∧
      ∀ k, k ∈ d → ∃ i, i ∈ r ∧ k ∈ i
  · papply exists_limitOrdinal_cofinal[r]
    · pexists s
      pexact hs
    · pexact ordinals
    · pintro i hi
      phave witness : ∃ j, j ∈ r ∧ i ∈ j ∧ ∀ a b, (constructibleLevel i a) →
          (constructibleLevel j b) → ∀ x, x ∈ a →
          (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)
      · papply next[i]
        pexact hi
      pcases witness with ⟨j, hj, hij, _⟩
      pexists j
      pconstructor
      · pexact hj
      · pexact hij
  pcases cofinal with ⟨d, limit, below, above⟩
  phave existsB : ∃ b, (constructibleLevel d b)
  · papply exists_level[d]
    pcases limit with ⟨ord, _⟩
    pexact ord
  pcases existsB with ⟨b, level⟩
  phave members : ∀ x, x ∈ b ↔ ∃ k u, k ∈ d ∧ (constructibleLevel k u) ∧ x ∈ u
  · papply mem_limit_level_iff[d, b]
    · pexact limit
    · pexact level
  pexists d
  pexists b
  pconstructor
  · pexact limit
  pconstructor
  · papply below[s]
    pexact hs
  pconstructor
  · pexact level
  · pintro x hx hasWitness
    phave atK : ∃ k u, k ∈ d ∧ (constructibleLevel k u) ∧ x ∈ u
    · papply members[x]
      pexact hx
    pcases atK with ⟨k, u, hk, hu, hxu⟩
    phave later : ∃ i, i ∈ r ∧ k ∈ i
    · papply above[k]
      pexact hk
    pcases later with ⟨i, hi, hki⟩
    phave existsA : ∃ a, (constructibleLevel i a)
    · papply exists_level[i]
      papply ordinals[i]
      pexact hi
    pcases existsA with ⟨a, ha⟩
    phave mono : (transitive a) ∧ ∀ k u, k ∈ i → (constructibleLevel k u) →
        ∀ x, x ∈ u → x ∈ a
    · papply level_transitive_and_contains_earlier[i, a]
      pexact ha
    pcases mono with ⟨_, includes⟩
    phave inc : ∀ x, x ∈ u → x ∈ a
    · papply includes[k, u]
      · pexact hki
      · pexact hu
    phave after : ∃ j, j ∈ r ∧ i ∈ j ∧ ∀ a c, (constructibleLevel i a) →
        (constructibleLevel j c) → ∀ x, x ∈ a →
        (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ c ∧ P(x, y)
    · papply next[i]
      pexact hi
    pcases after with ⟨j, hj, _, bounds⟩
    phave existsC : ∃ c, (constructibleLevel j c)
    · papply exists_level[j]
      papply ordinals[j]
      pexact hj
    pcases existsC with ⟨c, hc⟩
    phave bounded : ∀ z, z ∈ a → (∃ y, L(y) ∧ P(z, y)) → ∃ y, y ∈ c ∧ P(z, y)
    · papply bounds[a, c]
      · pexact ha
      · pexact hc
    phave witness : ∃ y, y ∈ c ∧ P(x, y)
    · papply bounded[x]
      · papply inc[x]
        pexact hxu
      · pexact hasWitness
    pcases witness with ⟨y, hy, hP⟩
    pexists y
    pconstructor
    · papply members[y]
      pexists j
      pexists c
      pconstructor
      · papply below[j]
        pexact hj
      pconstructor
      · pexact hc
      · pexact hy
    · pexact hP

/-- Above any given ordinal there is a limit level closed under witnesses for the given formula.
The formula may have additional free parameters. -/
fol_theorem exists_witness_closed_level (P : formula of 2) : ZF ⊢ ∀ s, (ordinal s) →
    ∃ d b, (limitOrdinal d) ∧ s ∈ d ∧ (constructibleLevel d b) ∧
      ∀ x, x ∈ b → (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y) := by
  pintro s os
  phave iterate : ∀ i, (ordinal i) → ∃ r, i ∈ r ∧ (∀ j, j ∈ r → (ordinal j)) ∧
      ∀ j, j ∈ r → ∃ k, k ∈ r ∧ (witnessStageStep P)(j, k)
  · papply (exists_set_closed_under_iteration (fun u v => (witnessStageStep P)(u, v)))
    · pexact (exists_unique_witnessStageStep P)
    · pintro u v ou step
      papply (witnessStageStep_of_ordinal P)[u, v]
      · pexact ou
      · pexact step
  phave orbit : ∃ r, s ∈ r ∧ (∀ j, j ∈ r → (ordinal j)) ∧
      ∀ j, j ∈ r → ∃ k, k ∈ r ∧ (witnessStageStep P)(j, k)
  · papply iterate[s]
    pexact os
  pcases orbit with ⟨r, start, ordinals, closed⟩
  papply (exists_witness_closed_level_of_stages P)[s, r]
  · pexact start
  · pexact ordinals
  · pintro i hi
    phave later : ∃ j, j ∈ r ∧ (witnessStageStep P)(i, j)
    · papply closed[i]
      pexact hi
    pcases later with ⟨j, hj, step⟩
    phave bounds : (ordinal j) ∧ i ∈ j ∧ ∀ a b, (constructibleLevel i a) →
        (constructibleLevel j b) → ∀ x, x ∈ a →
        (∃ y, L(y) ∧ P(x, y)) → ∃ y, y ∈ b ∧ P(x, y)
    · papply (witnessStageStep_of_ordinal P)[i, j]
      · papply ordinals[i]
        pexact hi
      · pexact step
    pcases bounds with ⟨_, properties⟩
    pexists j
    pconstructor
    · pexact hj
    · pexact properties

/-- The universal quantifier agrees between L and a level when its body agrees there
and every constructible counterexample has a counterexample in the level. -/
fol_theorem reflect_all_of_witness_closed (P : formula of 2) (Q : formula of 2) : ZF ⊢ ∀ d b,
    (constructibleLevel d b) →
    (∀ x, x ∈ b → (∃ y, L(y) ∧ ¬ P(x, y)) → ∃ y, y ∈ b ∧ ¬ P(x, y)) →
    (∀ x y, x ∈ b → y ∈ b → (P(x, y) ↔ Q(x, y))) →
    ∀ x, x ∈ b → ((∀ y, L(y) → P(x, y)) ↔ ∀ y, y ∈ b → Q(x, y)) := by
  pintro d b level closed agree x hx
  pconstructor
  · pintro allL y hy
    papply agree[x, y]
    · pexact hx
    · pexact hy
    · papply allL[y]
      pexists d
      pexists b
      pconstructor
      · pexact level
      · pexact hy
  · pintro allB y ly
    pcontradiction
    pintro counter
    phave witness : ∃ z, z ∈ b ∧ ¬ P(x, z)
    · papply closed[x]
      · pexact hx
      · pexists y
        pconstructor
        · pexact ly
        · pexact counter
    pcases witness with ⟨z, hz, fails⟩
    papply fails
    papply agree[x, z]
    · pexact hx
    · pexact hz
    · papply allB[z]
      pexact hz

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
  ∀ d b, (limitOrdinal d) → (constructibleLevel d b) → (witnessClosed W b) →
    ∀ t, t ∈ b → (P(t) ↔ Q(b, t))

/-- Above every ordinal, a limit level agrees with the class interpretation on all its tuples. -/
fol_def reflectingLevels over SetTheory (P : formula of 1) (Q : formula of 2) : formula :=
  ∀ s, (ordinal s) → ∃ d b, (limitOrdinal d) ∧ s ∈ d ∧ (constructibleLevel d b) ∧
    ∀ t, t ∈ b → (P(t) ↔ Q(b, t))

/-- An atomic predicate reads the same tuple in both interpretations. -/
fol_def packedAtomLevel over SetTheory (P : formula of 1) : term → term → formula := fun b t => P(t)

fol_def packedImp over SetTheory (P R : formula of 1) : term → formula := fun t => P(t) → R(t)

fol_def packedLevelImp over SetTheory (Q S : formula of 2) : term → term → formula :=
  fun b t => Q(b, t) → S(b, t)

end SetTheory

namespace ZF

open SetTheory

fol_theorem reflectsPacked_atom (W : formula of 2) (P : formula of 1) : ZF ⊢
    (reflectsPacked W P (packedAtomLevel P)) := by
  pintro d b limit level closed t ht
  pconstructor
  · pintro h
    pexact h
  · pintro h
    pexact h

/-- Both subformulas agree on the same level when it supplies witnesses for the combined query. -/
fol_theorem reflectsPacked_imp (W V : formula of 2) (P R : formula of 1)
    (Q S : formula of 2) : ZF ⊢
    (reflectsPacked W P Q) → (reflectsPacked V R S) →
    (reflectsPacked (combineWitnessQueries W V) (packedImp P R) (packedLevelImp Q S)) := by
  pintro agreeP agreeR d b limit level closed
  phave split : (witnessClosed W b) ∧ (witnessClosed V b)
  · papply (witness_closed_of_combineWitnessQueries W V)[d, b]
    · pexact limit
    · pexact level
    · pexact closed
  pcases split with ⟨closedW, closedV⟩
  phave allLeft : ∀ t, t ∈ b → (P(t) ↔ Q(b, t))
  · papply agreeP[d, b]
    · pexact limit
    · pexact level
    · pexact closedW
  phave allRight : ∀ t, t ∈ b → (R(t) ↔ S(b, t))
  · papply agreeR[d, b]
    · pexact limit
    · pexact level
    · pexact closedV
  pintro t ht
  phave left : P(t) ↔ Q(b, t)
  · papply allLeft[t]
    pexact ht
  phave right : R(t) ↔ S(b, t)
  · papply allRight[t]
    pexact ht
  pconstructor
  · pintro f q
    papply right
    papply f
    papply left
    pexact q
  · pintro f p
    papply right
    papply f
    papply left
    pexact p

/-- A query certifying agreement supplies arbitrarily high levels reflecting the formula. -/
fol_theorem exists_level_of_reflectsPacked (W : formula of 2) (P : formula of 1)
    (Q : formula of 2) : ZF ⊢ (reflectsPacked W P Q) → (reflectingLevels P Q) := by
  pintro agrees s ord
  phave found : ∃ d b, (limitOrdinal d) ∧ s ∈ d ∧ (constructibleLevel d b) ∧ (witnessClosed W b)
  · papply (exists_witness_closed_level W)[s]
    pexact ord
  pcases found with ⟨d, b, limit, above, level, closed⟩
  pexists d
  pexists b
  pconstructor
  · pexact limit
  pconstructor
  · pexact above
  pconstructor
  · pexact level
  · papply agrees[d, b]
    · pexact limit
    · pexact level
    · pexact closed

/-- The reflecting level can contain every element of a prescribed set of parameters. -/
fol_theorem exists_reflecting_level_covering (P : formula of 1) (Q : formula of 2) : ZF ⊢
    (reflectingLevels P Q) → ∀ s, (∀ x, x ∈ s → L(x)) →
    ∃ d b, (limitOrdinal d) ∧ (constructibleLevel d b) ∧ (∀ x, x ∈ s → x ∈ b) ∧
      ∀ t, t ∈ b → (P(t) ↔ Q(b, t)) := by
  pintro reflect s parameters
  phave start : ∃ i a, (constructibleLevel i a) ∧ ∀ x, x ∈ s → x ∈ a
  · papply exists_level_covering[s]
    pexact parameters
  pcases start with ⟨i, a, first, contains⟩
  phave found : ∃ d b, (limitOrdinal d) ∧ i ∈ d ∧ (constructibleLevel d b) ∧
      ∀ t, t ∈ b → (P(t) ↔ Q(b, t))
  · papply reflect[i]
    pcases first with ⟨ord, _⟩
    pexact ord
  pcases found with ⟨d, b, limit, above, level, agreement⟩
  phave props : (transitive b) ∧ ∀ j c, j ∈ d → (constructibleLevel j c) →
      ∀ x, x ∈ c → x ∈ b
  · papply level_transitive_and_contains_earlier[d, b]
    pexact level
  pcases props with ⟨_, earlier⟩
  phave includes : ∀ x, x ∈ a → x ∈ b
  · papply earlier[i, a]
    · pexact above
    · pexact first
  pexists d
  pexists b
  pconstructor
  · pexact limit
  pconstructor
  · pexact level
  pconstructor
  · pintro x hx
    papply includes[x]
    papply contains[x]
    pexact hx
  · pexact agreement

extract_witness reflectsPacked_atom

end ZF

end FOL

/-!
## Universal quantification with ordered-pair environments
- `SetTheory.allPackedL` and `SetTheory.allPackedLevel` extend an environment by pairing
  the quantified value with the previous environment.
- `SetTheory.allPackedWitnessQuery` combines the subformula's query with the search for
  a quantified value that makes the subformula false.
- `ZF.allPackedL_iff_of_orderedPair` transfers agreement with an open formula through a binder.
- `ZF.reflect_all_packed_of_witness_closed` proves agreement for the universal quantifier
  at a limit level closed under the combined query.
-/

namespace FOL

namespace SetTheory

/-- Universal quantification over constructible sets, with the quantified value first
in the ordered pair passed to `P`. -/
fol_def allPackedL over SetTheory (P : formula of 1) : term → formula :=
  fun e => ∀ x, L(x) → ∀ t, (orderedPair x e t) → P(t)

/-- Universal quantification over the members of `b`, with the quantified value first
in the ordered pair passed to `Q`. -/
fol_def allPackedLevel over SetTheory (Q : formula of 2) : term → term → formula :=
  fun b e => ∀ x, x ∈ b → ∀ t, (orderedPair x e t) → Q(b, t)

/-- The query for the subformula together with the search for a counterexample to `P`. -/
fol_def allPackedWitnessQuery over SetTheory (W : formula of 2) (P : formula of 1) :
    term → term → formula :=
  fun e y => (combineWitnessQueries W (fun t x => ∃ u, (orderedPair x t u) ∧ ¬ P(u)) e y)

end SetTheory

namespace ZF

open SetTheory

/-- If the tuple predicate reads the open subformula correctly after adding x, its
universal quantifier reads the relativized universal formula at the original tuple. -/
fol_theorem allPackedL_iff_of_orderedPair (P R : formula of 1) : ZF ⊢ ∀ t,
    (∀ x f, L(x) → (orderedPair x t f) → (P(f) ↔ R(x))) →
    ((allPackedL P t) ↔ ∀ x, L(x) → R(x)) := by
  pintro t agrees
  pconstructor
  · pintro allTuples x lx
    pcases orderedPair_exists[x, t] with ⟨f, pair⟩
    papply agrees[x, f]
    · pexact lx
    · pexact pair
    · papply allTuples[x, f]
      · pexact lx
      · pexact pair
  · pintro allValues x lx f pair
    papply agrees[x, f]
    · pexact lx
    · pexact pair
    · papply allValues[x]
      pexact lx

/-- Agreement for the subformula under closure for its query yields agreement for
the universal quantifier under closure for the combined query. -/
fol_theorem reflect_all_packed_of_witness_closed (W : formula of 2) (P : formula of 1)
    (Q : formula of 2) : ZF ⊢ (reflectsPacked W P Q) →
    (reflectsPacked (allPackedWitnessQuery W P) (allPackedL P) (allPackedLevel Q)) := by
  pintro subformula d b limit level closed
  phave closures :
      (∀ t, t ∈ b → (∃ y, L(y) ∧ W(t, y)) → ∃ y, y ∈ b ∧ W(t, y)) ∧
      ∀ u, u ∈ b → (∃ x, L(x) ∧ ∃ t, (orderedPair x u t) ∧ ¬ P(t)) →
        ∃ x, x ∈ b ∧ ∃ t, (orderedPair x u t) ∧ ¬ P(t)
  · papply (witness_closed_of_combineWitnessQueries W
      (fun u x => ∃ t, (orderedPair x u t) ∧ ¬ P(t)))[d, b]
    · pexact limit
    · pexact level
    · prw [witnessClosed, allPackedWitnessQuery] at closed
      pexact closed
  pcases closures with ⟨closedW, closedCounter⟩
  phave agree : ∀ t, t ∈ b → (P(t) ↔ Q(b, t))
  · papply subformula[d, b]
    · pexact limit
    · pexact level
    · pexact closedW
  pintro e he
  phave pairMem : ∀ x t, x ∈ b → (orderedPair x e t) → t ∈ b
  · pintro x t hx pair
    papply orderedPair_mem_limit_level[d, b, x, e, t]
    · pexact limit
    · pexact level
    · pexact hx
    · pexact he
    · pexact pair
  prw [allPackedL, allPackedLevel]
  pconstructor
  · pintro allL x hx t pair
    phave forPairs : ∀ u, (orderedPair x e u) → P(u)
    · papply allL[x]
      pexists d
      pexists b
      pconstructor
      · pexact level
      · pexact hx
    papply agree[t]
    · papply pairMem[x, t]
      · pexact hx
      · pexact pair
    · papply forPairs[t]
      pexact pair
  · pintro allB x lx t pair
    pcontradiction
    pintro counter
    phave witness : ∃ z, z ∈ b ∧ ∃ u, (orderedPair z e u) ∧ ¬ P(u)
    · papply closedCounter[e]
      · pexact he
      · pexists x
        pconstructor
        · pexact lx
        · pexists t
          pconstructor
          · pexact pair
          · pexact counter
    pcases witness with ⟨z, hz, u, pairZ, fails⟩
    phave forPairs : ∀ v, (orderedPair z e v) → Q(b, v)
    · papply allB[z]
      pexact hz
    papply fails
    papply agree[u]
    · papply pairMem[z, u]
      · pexact hz
      · pexact pairZ
    · papply forPairs[u]
      pexact pairZ

end ZF

end FOL

/-! ## Coordinates of nested ordered pairs -/

namespace FOL.SetTheory

fol_def packedHead over SetTheory : term → term → formula := fun t x =>
  ∃ e, (orderedPair x e t)

fol_def packedTail over SetTheory (P : formula of 2) : term → term → formula := fun t x =>
  ∃ y e, (orderedPair y e t) ∧ P(e, x)

/-- The formula code for reading position `i` in a nested ordered pair.
The environment has slot 1 and the value has slot 0. -/
fol_def packedCoordinate over SetTheory (i : Nat) : formula of 2 :=
  ${primrec (packedHead (Term.var language 1) (Term.var language 0))
    (fun _ P => packedTail P (Term.var language 1) (Term.var language 0)) i}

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
  ${equalPackedCoordinates (packedCoordinate i) (packedCoordinate j) (Term.var language 0)}

/-- The unary formula code testing membership of coordinate `i` in coordinate `j`. -/
fol_def memPacked over SetTheory (i j : Nat) : formula of 1 :=
  ${memPackedCoordinates (packedCoordinate i) (packedCoordinate j) (Term.var language 0)}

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
  rw [ex, bound_neg, bound_all language, bound_neg]
  change pred (bound language A) - n = 0
  rw [← pred_sub, ← sub_succ]
  exact h

theorem bound_conj_le : ∀ A B n, bound language A ≤ n → bound language B ≤ n →
    bound language (conj A B) ≤ n := by
  intro A B n hA hB
  rw [conj, bound_neg, bound_imp language, bound_neg]
  exact max_le _ _ _ hA hB

theorem bound_disj_le : ∀ A B n, bound language A ≤ n → bound language B ≤ n →
    bound language (disj A B) ≤ n := by
  intro A B n hA hB
  rw [disj, bound_imp language, bound_neg]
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
    rw [add_succ j 1, add_succ j 0, add_zero j]
    exact and_right (succ_le_succ (S (S j)) (S n))
      (and_right (succ_le_succ (S j) n) hj)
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
  induction i with
  | zero => exact PackedCoordinates.bound_packedHead
  | succ i ih =>
    rw [packedCoordinate_succ i]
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
  ∀ x e t z, (orderedPair x e t) →
    ((packedCoordinate (S i))(t, z) ↔ (packedCoordinate i)(e, z))

fol_def packedTailAgreement over SetTheory (P : formula of 2) : formula :=
  ∀ x e t z, (orderedPair x e t) → ((packedTail P t z) ↔ P(e, z))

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

fol_theorem packedHead_iff_of_orderedPair : ZF ⊢ ∀ x e t z, (orderedPair x e t) →
    ((packedHead t z) ↔ z = x) := by
  pintro x e t z pair
  pconstructor
  · pintro head
    pcases head with ⟨f, other⟩
    phave coordinates : z = x ∧ f = e
    · papply orderedPair_inj[z, f, x, e, t]
      · pexact other
      · pexact pair
    pcases coordinates with ⟨equal, _⟩
    pexact equal
  · pintro equal
    psubst equal
    pexists e
    pexact pair

fol_theorem packedTail_iff_of_orderedPair (P : formula of 2) : ZF ⊢ ∀ x e t z,
    (orderedPair x e t) → ((packedTail P t z) ↔ P(e, z)) := by
  pintro x e t z pair
  pconstructor
  · pintro tail
    pcases tail with ⟨y, f, other, value⟩
    phave coordinates : y = x ∧ f = e
    · papply orderedPair_inj[y, f, x, e, t]
      · pexact other
      · pexact pair
    pcases coordinates with ⟨_, equal⟩
    prw [equal] at value
    pexact value
  · pintro value
    pexists x
    pexists e
    pconstructor
    · pexact pair
    · pexact value

fol_theorem packedCoordinate_zero_iff_of_orderedPair : ZF ⊢ ∀ x e t z,
    (orderedPair x e t) → ((packedCoordinate 0)(t, z) ↔ z = x) := by
  pexact packedHead_iff_of_orderedPair

/-- Reading position `S i` of a formed pair is reading position `i` of its second component. -/
theorem packedCoordinate_succ_iff_of_orderedPair : ∀ i, (ZF ⊢ ∀ x e t z,
    (orderedPair x e t) → ((packedCoordinate (S i))(t, z) ↔ (packedCoordinate i)(e, z))) := by
  intro i
  change Provable language ZF.isAxiom (packedCoordinateSuccAgreement i)
  rw [packedCoordinateSuccAgreement_eq i]
  exact packedTail_iff_of_orderedPair (packedCoordinate i)

fol_theorem packedHead_unique : ZF ⊢ ∀ t x y, (packedHead t x) → (packedHead t y) → x = y :=
    by
  pintro t x y hx hy
  pcases hx with ⟨e, pair⟩
  phave result : y = x
  · papply packedHead_iff_of_orderedPair[x, e, t, y]
    · pexact pair
    · pexact hy
  psymm
  pexact result

/-- Following the second component of a pair preserves uniqueness of the value read. -/
fol_theorem packedTail_unique (P : formula of 2) : ZF ⊢
    (∀ e x y, P(e, x) → P(e, y) → x = y) →
    ∀ t x y, (packedTail P t x) → (packedTail P t y) → x = y := by
  pintro unique t x y hx hy
  pcases hx with ⟨z, e, pair, value⟩
  papply unique[e, x, y]
  · pexact value
  · papply (packedTail_iff_of_orderedPair P)[z, e, t, y]
    · pexact pair
    · pexact hy

/-- If each lookup has its specified value, the packed equality test compares those values. -/
fol_theorem equalPackedCoordinates_iff (P Q : formula of 2) : ZF ⊢ ∀ t x y,
    (∀ u, P(t, u) ↔ u = x) → (∀ v, Q(t, v) ↔ v = y) →
    ((equalPackedCoordinates P Q t) ↔ x = y) := by
  pintro t x y first second
  pconstructor
  · pintro test
    pcases test with ⟨u, v, pu, qv, same⟩
    phave hu : u = x
    · papply first[u]
      pexact pu
    phave hv : v = y
    · papply second[v]
      pexact qv
    prw [hu, hv] at same
    pexact same
  · pintro same
    pexists x
    pexists y
    pconstructor
    · papply first[x]
      prefl
    pconstructor
    · papply second[y]
      prefl
    · pexact same

/-- If each lookup has its specified value, the packed membership test compares those values. -/
fol_theorem memPackedCoordinates_iff (P Q : formula of 2) : ZF ⊢ ∀ t x y,
    (∀ u, P(t, u) ↔ u = x) → (∀ v, Q(t, v) ↔ v = y) →
    ((memPackedCoordinates P Q t) ↔ x ∈ y) := by
  pintro t x y first second
  pconstructor
  · pintro test
    pcases test with ⟨u, v, pu, qv, member⟩
    phave hu : u = x
    · papply first[u]
      pexact pu
    phave hv : v = y
    · papply second[v]
      pexact qv
    prw [hu, hv] at member
    pexact member
  · pintro member
    pexists x
    pexists y
    pconstructor
    · papply first[x]
      prefl
    pconstructor
    · papply second[y]
      prefl
    · pexact member

end FOL.ZF

/-! ## Indexed coordinate agreement -/

namespace FOL.SetTheory

namespace PackedCoordinates

open Formula

def coordinateTestCode (P Q R t : Nat) : Nat :=
  let v := Term.var language;
  let p := subst (consSubst (v 1) (consSubst t (shiftSubst language 2))) language P;
  let q := subst (consSubst (v 0) (consSubst t (shiftSubst language 2))) language Q;
  ex (ex (conj p (conj q R)))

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
    subst h language (ex a) = ex (subst (liftSubst h language 1) language a) := by
  intro a
  rw [ex, subst_neg h, subst_all h, subst_neg (liftSubst h language 1)]
  rfl

theorem subst_conj (h : Nat → Nat) : ∀ a b,
    subst h language (conj a b) = conj (subst h language a) (subst h language b) := by
  intro a b
  rw [conj, subst_neg h, subst_imp h, subst_neg h]
  rfl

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
    ((equalPackedCoordinates P Q t) ↔ x = y)

fol_def memPackedLookupAgreement over SetTheory (P Q : formula of 2) : formula :=
  ∀ t x y, (∀ u, P(t, u) ↔ u = x) → (∀ v, Q(t, v) ↔ v = y) →
    ((memPackedCoordinates P Q t) ↔ x ∈ y)

def lookupAt (d i : Nat) : Nat :=
  let v := Term.var language;
  subst (consSubst (v 0) (consSubst (v 3) (shiftSubst language d))) language (packedCoordinate i)

def coordinateAgreementCode (A B T R : Nat) : Nat :=
  let v := Term.var language;
  let E := equal language (v 0) (v 2);
  let F := equal language (v 0) (v 1);
  all (all (all (imp (all (conj (imp A E) (imp E A)))
    (imp (all (conj (imp B F) (imp F B))) (conj (imp T R) (imp R T))))))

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
  change Provable language ZF.isAxiom (equalPackedIndexedAgreement i j)
  rw [equalPackedIndexedAgreement_eq i j]
  exact equalPackedCoordinates_iff (packedCoordinate i) (packedCoordinate j)

/-- If coordinates `i` and `j` of `t` read exactly `x` and `y`, the indexed
membership test holds precisely when `x ∈ y`. -/
theorem memPacked_iff : ∀ i j, (ZF ⊢ ∀ t x y,
    (∀ u, (packedCoordinate i)(t, u) ↔ u = x) →
    (∀ v, (packedCoordinate j)(t, v) ↔ v = y) →
    ((memPacked i j)(t) ↔ x ∈ y)) := by
  intro i j
  change Provable language ZF.isAxiom (memPackedIndexedAgreement i j)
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

def Valid (a : Nat) : QFProp :=
  IsProofOf language ZF.isAxiom (claim (unpairLeft a)) (unpairRight a)

theorem valid_pair : ∀ d proof, IsProofOf language ZF.isAxiom (claim d) proof →
    Valid (pair d proof) := by
  intro d proof checked
  change IsProofOf language ZF.isAxiom (claim (unpairLeft (pair d proof)))
    (unpairRight (pair d proof))
  rw [unpairLeft_pair d proof, unpairRight_pair d proof]
  exact checked

def atomLevel (p : Nat) : Nat :=
  packedAtomLevel (underOne 2 p) (Term.var language 1) (Term.var language 0)

def impQuery (w v : Nat) : Nat :=
  combineWitnessQueries (underTwo 2 w) (underTwo 2 v) (Term.var language 1) (Term.var language 0)

def impInL (p r : Nat) : Nat :=
  packedImp (underOne 1 p) (underOne 1 r) (Term.var language 0)

def impAtLevel (q s : Nat) : Nat :=
  packedLevelImp (underTwo 2 q) (underTwo 2 s) (Term.var language 1) (Term.var language 0)

def allQuery (w p : Nat) : Nat :=
  allPackedWitnessQuery (underTwo 2 w) (underOne 2 p) (Term.var language 1) (Term.var language 0)

def allInL (p : Nat) : Nat := allPackedL (underOne 1 p) (Term.var language 0)

def allAtLevel (q : Nat) : Nat :=
  allPackedLevel (underTwo 2 q) (Term.var language 1) (Term.var language 0)

/-- Reapplying a schematic predicate to its own argument slots preserves the formula. -/
def instanceClaim (a : Nat) : Nat :=
  reflectsPacked (underTwo 0 (query a)) (underOne 0 (inL a)) (underTwo 0 (atLevel a))

theorem instanceClaim_eq : ∀ a, instanceClaim a = claim a := by
  intro a
  change reflectsPacked (underTwo 0 (query a)) (underOne 0 (inL a)) (underTwo 0 (atLevel a)) = _
  rw [underTwo_zero (query a), underOne_zero (inL a), underTwo_zero (atLevel a)]
  rfl

theorem valid_instance : ∀ a, Valid a →
    IsProofOf language ZF.isAxiom (instanceClaim (unpairLeft a)) (unpairRight a) := by
  intro a h
  exact eq_subst (fun A => IsProofOf language ZF.isAxiom A (unpairRight a))
    (eq_symm (instanceClaim_eq (unpairLeft a))) h

def atomDescription (p : Nat) : Nat := description falsum p (atomLevel p)

def impDescription (a b : Nat) : Nat :=
  description (impQuery (query a) (query b)) (impInL (inL a) (inL b))
    (impAtLevel (atLevel a) (atLevel b))

def allDescription (a : Nat) : Nat :=
  description (allQuery (query a) (inL a)) (allInL (inL a)) (allAtLevel (atLevel a))

def atom (witness : Nat → Nat) : Nat → Nat := fun p => pair (atomDescription p) (witness p)

def implication (witness : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Nat → Nat → Nat := fun a b =>
  let x := unpairLeft a;
  let y := unpairLeft b;
  let d := impDescription x y;
  let rule := witness (query x) (query y) (inL x) (inL y) (atLevel x) (atLevel y);
  let first := Proof.mp (imp (instanceClaim y) (claim d)) rule (unpairRight a);
  pair d (Proof.mp (claim d) first (unpairRight b))

def universal (witness : Nat → Nat → Nat → Nat) : Nat → Nat := fun a =>
  let x := unpairLeft a;
  let d := allDescription x;
  pair d (Proof.mp (claim d) (witness (query x) (inL x) (atLevel x)) (unpairRight a))

def atomRule (p : Nat) : Nat :=
  reflectsPacked (underTwo 0 falsum) (underOne 0 p) (atomLevel p)

def impRule (w v p r q s : Nat) : Nat :=
  imp (reflectsPacked (underTwo 0 w) (underOne 0 p) (underTwo 0 q))
    (imp (reflectsPacked (underTwo 0 v) (underOne 0 r) (underTwo 0 s))
      (reflectsPacked (impQuery w v) (impInL p r) (impAtLevel q s)))

def allRule (w p q : Nat) : Nat :=
  imp (reflectsPacked (underTwo 0 w) (underOne 0 p) (underTwo 0 q))
    (reflectsPacked (allQuery w p) (allInL p) (allAtLevel q))

theorem impRule_provable : ∀ w v p r q s, Provable language ZF.isAxiom (impRule w v p r q s) :=
  fun w v p r q s => ZF.reflectsPacked_imp w v p r q s

theorem allRule_provable : ∀ w p q, Provable language ZF.isAxiom (allRule w p q) :=
  fun w p q => ZF.reflect_all_packed_of_witness_closed w p q

theorem atom_valid (f : Nat → Nat) : ∀ p, IsProofOf language ZF.isAxiom (atomRule p) (f p) →
    Valid (atom f p) := by
  intro p checked
  have target : atomRule p = claim (atomDescription p) := by
    change reflectsPacked (underTwo 0 falsum) (underOne 0 p) (atomLevel p) = _
    rw [underTwo_zero falsum, underOne_zero p]
    exact eq_symm (claim_description falsum p (atomLevel p))
  exact valid_pair (atomDescription p) (f p)
    (eq_subst (fun A => IsProofOf language ZF.isAxiom A (f p)) target checked)

theorem implication_valid (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    (∀ w v p r q s, IsProofOf language ZF.isAxiom (impRule w v p r q s) (f w v p r q s)) →
    ∀ a b, Valid a → Valid b → Valid (implication f a b) := by
  intro checked a b ha hb
  let x := unpairLeft a
  let y := unpairLeft b
  let d := impDescription x y
  let rule := f (query x) (query y) (inL x) (inL y) (atLevel x) (atLevel y)
  let first := Proof.mp (imp (instanceClaim y) (claim d)) rule (unpairRight a)
  have eq := claim_description (impQuery (query x) (query y)) (impInL (inL x) (inL y))
    (impAtLevel (atLevel x) (atLevel y))
  have step := eq_subst (fun A => IsProofOf language ZF.isAxiom
    (imp (instanceClaim x) (imp (instanceClaim y) A)) rule) (eq_symm eq)
    (checked (query x) (query y) (inL x) (inL y) (atLevel x) (atLevel y))
  have applied := IsProofOf.mp language ZF.isAxiom (instanceClaim x) (imp (instanceClaim y)
    (claim d)) rule (unpairRight a) step (valid_instance a ha)
  exact valid_pair d (Proof.mp (claim d) first (unpairRight b))
    (IsProofOf.mp language ZF.isAxiom (instanceClaim y) (claim d) first (unpairRight b)
      applied (valid_instance b hb))

theorem universal_valid (f : Nat → Nat → Nat → Nat) :
    (∀ w p q, IsProofOf language ZF.isAxiom (allRule w p q) (f w p q)) →
    ∀ a, Valid a → Valid (universal f a) := by
  intro checked a ha
  let x := unpairLeft a
  let d := allDescription x
  let rule := f (query x) (inL x) (atLevel x)
  have eq := claim_description (allQuery (query x) (inL x)) (allInL (inL x))
    (allAtLevel (atLevel x))
  have step := eq_subst (fun A => IsProofOf language ZF.isAxiom (imp (instanceClaim x) A) rule)
    (eq_symm eq) (checked (query x) (inL x) (atLevel x))
  exact valid_pair d (Proof.mp (claim d) rule (unpairRight a))
    (IsProofOf.mp language ZF.isAxiom (instanceClaim x) (claim d) rule (unpairRight a)
      step (valid_instance a ha))

def equality (atomProof : Nat → Nat) : Nat → Nat → Nat := fun t u =>
  atom atomProof (equalPacked (Term.arg language t) (Term.arg language u))

def membership (atomProof : Nat → Nat) : Nat → Nat → Nat := fun _ xs =>
  atom atomProof (memPacked (Term.arg language (unpairLeft xs))
    (Term.arg language (unpairRight xs)))

/-- Starting from the atomic coordinate tests, compute the query and its proof together.
Membership is the only relation symbol of the language. -/
def reflectFormula (atomProof : Nat → Nat) (impProof : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (allProof : Nat → Nat → Nat → Nat) : Nat → Nat :=
  Formula.rec (equality atomProof) (membership atomProof) (implication impProof)
    (universal allProof) language (atom atomProof falsum)

theorem reflectFormula_valid (atomProof : Nat → Nat)
    (impProof : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (allProof : Nat → Nat → Nat → Nat) :
    (∀ p, Valid (atom atomProof p)) →
    (∀ a b, Valid a → Valid b → Valid (implication impProof a b)) →
    (∀ a, Valid a → Valid (universal allProof a)) →
    ∀ A, Valid (reflectFormula atomProof impProof allProof A) := by
  intro atoms implications quantifiers
  let run := reflectFormula atomProof impProof allProof
  let left := fun A => pair (isProof language ZF.isAxiom (unpairRight (run A)))
    (Proof.conclusion (unpairRight (run A)))
  let right := fun A => pair 1 (claim (unpairLeft (run A)))
  apply Formula.induction_of_bool (fun A => Valid (run A)) (fun A => eqb (left A) (right A))
    language
  · intro A
    constructor
    · intro h
      exact pair_injective _ _ _ _ (and_left (eqb_ne_zero (left A) (right A)) h)
    · intro h
      exact and_right (eqb_ne_zero (left A) (right A))
        (eq_congr₂ pair (and_left h) (and_right h))
  · rw [reflectFormula, Formula.rec_falsum (equality atomProof) (membership atomProof)
      (implication impProof) (universal allProof)]
    exact atoms falsum
  · intro t u
    rw [reflectFormula, Formula.rec_equal (equality atomProof) (membership atomProof)
      (implication impProof) (universal allProof)]
    exact atoms (equalPacked (Term.arg language t) (Term.arg language u))
  · intro j xs hj
    rw [reflectFormula, Formula.rec_rel (equality atomProof) (membership atomProof)
      (implication impProof) (universal allProof) language (atom atomProof falsum) j xs hj]
    exact atoms (memPacked (Term.arg language (unpairLeft xs)) (Term.arg language (unpairRight xs)))
  · intro A B hA hB
    rw [reflectFormula, Formula.rec_imp (equality atomProof) (membership atomProof)
      (implication impProof) (universal allProof)]
    exact implications (run A) (run B) hA hB
  · intro A h
    rw [reflectFormula, Formula.rec_all (equality atomProof) (membership atomProof)
      (implication impProof) (universal allProof)]
    exact quantifiers (run A) h

/-- The query and interpretations computed by formula recursion without building a proof. -/
def formulaDescription : Nat → Nat :=
  Formula.rec
    (fun t u => atomDescription (equalPacked (Term.arg language t) (Term.arg language u)))
    (fun j xs => atomDescription (memPacked (Term.arg language (unpairLeft xs))
      (Term.arg language (unpairRight xs))))
    (fun a b => impDescription a b) (fun a => allDescription a)
    language (atomDescription falsum)

theorem formulaDescription_falsum : formulaDescription falsum = atomDescription falsum := by
  rw [formulaDescription, Formula.rec_falsum _ _ _ _ language _]

theorem formulaDescription_equal : ∀ i j,
    formulaDescription (equal language (Term.var language i) (Term.var language j)) =
      atomDescription (equalPacked i j) := by
  intro i j
  rw [formulaDescription, Formula.rec_equal _ _ _ _ language _
    (Term.var language i) (Term.var language j), Term.arg_var language i, Term.arg_var language j]

theorem formulaDescription_mem : ∀ i j,
    formulaDescription (ZF.separation.member i j) = atomDescription (memPacked i j) := by
  intro i j
  let t := Term.var language i
  let u := Term.var language j
  change formulaDescription (rel language language.mem (pair t u)) = _
  rw [formulaDescription, Formula.rec_rel _ _ _ _ language _ language.mem (pair t u) isRelation_mem,
    unpairLeft_pair t u, unpairRight_pair t u, Term.arg_var language i, Term.arg_var language j]

theorem formulaDescription_imp : ∀ A B, formulaDescription (imp A B) =
    impDescription (formulaDescription A) (formulaDescription B) := by
  intro A B
  rw [formulaDescription, Formula.rec_imp _ _ _ _ language _ A B]
  rfl

theorem formulaDescription_all : ∀ A,
    formulaDescription (all A) = allDescription (formulaDescription A) := by
  intro A
  rw [formulaDescription, Formula.rec_all _ _ _ _ language _ A]
  rfl

/-- The description component of reflection is independent of the proof builders. -/
theorem reflectFormula_description (atomProof : Nat → Nat)
    (impProof : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (allProof : Nat → Nat → Nat → Nat) :
    ∀ A, unpairLeft (reflectFormula atomProof impProof allProof A) = formulaDescription A := by
  let run := reflectFormula atomProof impProof allProof
  have projection : ∀ A d, unpairLeft (run A) = formulaDescription A := by
    apply Formula.induction_eq (fun A d => unpairLeft (run A))
      (fun A d => formulaDescription A) language
    · intro d
      rw [reflectFormula, Formula.rec_falsum _ _ _ _ language _, formulaDescription_falsum]
      exact unpairLeft_pair (atomDescription falsum) (atomProof falsum)
    · intro t u d
      rw [reflectFormula, Formula.rec_equal _ _ _ _ language
        (atom atomProof falsum) t u]
      rw [formulaDescription, Formula.rec_equal _ _ _ _
        language (atomDescription falsum) t u]
      let p := equalPacked (Term.arg language t) (Term.arg language u)
      exact unpairLeft_pair (atomDescription p) (atomProof p)
    · intro j xs d hj
      rw [reflectFormula, Formula.rec_rel (equality atomProof) (membership atomProof)
        (implication impProof) (universal allProof) language (atom atomProof falsum) j xs hj]
      rw [formulaDescription, Formula.rec_rel _ _ _ _
        language (atomDescription falsum) j xs hj]
      let p := memPacked (Term.arg language (unpairLeft xs))
        (Term.arg language (unpairRight xs))
      exact unpairLeft_pair (atomDescription p) (atomProof p)
    · intro A B d hA hB
      rw [reflectFormula, Formula.rec_imp _ _ _ _ language
        (atom atomProof falsum) A B]
      rw [formulaDescription_imp A B]
      let x := unpairLeft (run A)
      let y := unpairLeft (run B)
      let desc := impDescription x y
      let rule := impProof (query x) (query y) (inL x) (inL y) (atLevel x) (atLevel y)
      let first := Proof.mp (imp (instanceClaim y) (claim desc)) rule (unpairRight (run A))
      have head : unpairLeft (implication impProof (run A) (run B)) = desc :=
        unpairLeft_pair desc (Proof.mp (claim desc) first (unpairRight (run B)))
      exact eq_trans head (eq_congr₂ (fun a b => impDescription a b) hA hB)
    · intro A d hA
      rw [reflectFormula, Formula.rec_all _ _ _ _ language
        (atom atomProof falsum) A]
      rw [formulaDescription_all A]
      let x := unpairLeft (run A)
      let desc := allDescription x
      let rule := allProof (query x) (inL x) (atLevel x)
      have head : unpairLeft (universal allProof (run A)) = desc :=
        unpairLeft_pair desc (Proof.mp (claim desc) rule (unpairRight (run A)))
      exact eq_trans head (eq_congr (fun a => allDescription a) hA)
  intro A
  exact projection A 0

extract_scoped_witness impRule_provable allRule_provable

/-- For every membership-language formula, ZF proves that the two tuple interpretations
agree on every limit level closed under the query computed from the formula. -/
theorem claim_provable : ∀ A, Provable language ZF.isAxiom (claim (formulaDescription A)) := by
  obtain_witness
    impProof, checkedImp from impRule_provable
    allProof, checkedAll from allRule_provable
  let atomProof := fun p => ZF.reflectsPacked_atom.witness falsum p
  have atoms : ∀ p, Valid (atom atomProof p) := fun p =>
    atom_valid atomProof p (ZF.reflectsPacked_atom.witness_correct falsum p)
  let run := reflectFormula atomProof impProof allProof
  have checked := reflectFormula_valid atomProof impProof allProof atoms
    (implication_valid impProof checkedImp) (universal_valid allProof checkedAll)
  intro A
  have accepted : IsProofOf language ZF.isAxiom
      (claim (unpairLeft (run A))) (unpairRight (run A)) := checked A
  exact ⟨unpairRight (run A), eq_subst
    (fun d => IsProofOf language ZF.isAxiom (claim d) (unpairRight (run A)))
    (reflectFormula_description atomProof impProof allProof A) accepted⟩

/-- At arbitrarily high levels the interpretations computed from A agree on all tuples. -/
theorem reflectingLevels_provable : ∀ A, Provable language ZF.isAxiom
    (reflectingLevels (inL (formulaDescription A)) (atLevel (formulaDescription A))) := by
  intro A
  let d := formulaDescription A
  let w := query d
  let p := inL d
  let q := atLevel d
  let result := reflectingLevels (underOne 0 p) (underTwo 0 q)
  have rule : Provable language ZF.isAxiom (imp (instanceClaim d) result) :=
    ZF.exists_level_of_reflectsPacked w p q
  have premise := eq_subst (fun B => Provable language ZF.isAxiom B)
    (eq_symm (instanceClaim_eq d)) (claim_provable A)
  have conclusion := Provable.mp language ZF.isAxiom (instanceClaim d) result rule premise
  have same : result = reflectingLevels p q := by
    change reflectingLevels (underOne 0 p) (underTwo 0 q) = _
    rw [underOne_zero p, underTwo_zero q]
  exact eq_subst (fun B => Provable language ZF.isAxiom B) same conclusion

end FOL.SetTheory.Reflection

end
