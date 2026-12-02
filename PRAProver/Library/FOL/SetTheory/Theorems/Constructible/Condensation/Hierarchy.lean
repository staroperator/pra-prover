module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.SkolemHull
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Mostowski

/-!
# Stage witnesses and identifying a collapsed constructible hierarchy

This module specifies the ordinal, constructible-level, constructible-rank, and extensionality
witnesses needed in a hull and proves that when the successor-stage definable powersets also
commute with the Mostowski collapse, the collapsed stages satisfy the transfinite recursion for
`L` and identify the entire transitive collapse as `L_d` at its collapsed ordinal height `d`.
-/

pra

namespace FOL

/-!
## Ordinal, rank, and extensionality closure for hulls
- `SetTheory.condensationStageQuery` and `SetTheory.condensationStageClosed` pack and state
  closure of a hull under zero, ordinal successors and predecessors, constructible levels, least
  constructible ranks, and extensionality difference witnesses.
- `ZFL.stage_closure_of_query` derives `condensationStageClosed(h)` in a pair-closed hull closed
  under `condensationStageQuery`.
- `ZF.stage_cover_of_rank` and `ZF.limit_stage_cover_of_rank` use least constructible ranks in
  the hull to place elements inside earlier levels.
-/

namespace SetTheory

/-- The tagged queries for an ordinal successor and a predecessor. -/
fol_def condensationOrdinalQuery over SetTheory : formula of 2 := fun x y =>
  (combineWitnessQueries (fun i j => successor(i, j)) (fun j i => successor(i, j)))(x, y)

/-- The tagged queries for a constructible level and a least constructible rank. -/
fol_def condensationLevelQuery over SetTheory : formula of 2 := fun x y =>
  (combineWitnessQueries (fun i a => constructibleLevel(i, a))
    (fun a i => constructibleRank(a, i)))(x, y)

/-- A witness distinguishes the first set from the second by belonging only to the first. -/
fol_def condensationDifferenceQuery over SetTheory : formula of 2 := fun x y =>
  (packWitnessQuery (fun a b z => z ∈ a ∧ z ∉ b))(x, y)

/-- One query combines the ordinal, level, rank, and distinguishing-element requirements. -/
fol_def condensationStageQuery over SetTheory : formula of 2 := fun x y =>
  (combineWitnessQueries (fun p z => condensationOrdinalQuery(p, z))
    (fun p z => (combineWitnessQueries (fun t v => condensationLevelQuery(t, v))
      (fun t v => condensationDifferenceQuery(t, v)))(p, z)))(x, y)

/-- The hull contains zero, successors and predecessors, and the stages and ranks it needs.
Membership on the hull distinguishes its members. -/
fol_def condensationStageClosed over SetTheory : formula of 1 := fun h =>
  (∃ z, z ∈ h ∧ empty(z)) ∧
  (∀ i j, i ∈ h → ordinal(i) → successor(i, j) → j ∈ h) ∧
  (∀ i j, j ∈ h → successor(i, j) → i ∈ h) ∧
  (∀ i, i ∈ h → ordinal(i) → ∃ a, a ∈ h ∧ constructibleLevel(i, a)) ∧
  (∀ x, x ∈ h → ∃ i, i ∈ h ∧ constructibleRank(x, i)) ∧
  ∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y

end SetTheory

namespace ZF

open SetTheory

/-- A partial single-valued operation takes inputs in a witness-closed hull to outputs in it. -/
fol_theorem mem_of_hullWitnessClosed_unique (P : formula of 2) : ZF ⊢ ∀ h,
    (hullWitnessClosed P)(h) → (∀ i x y, P(i, x) → P(i, y) → x = y) →
    ∀ i x, i ∈ h → P(i, x) → x ∈ h := by
  pintro h closed unique i x hi px
  phave result : ∃ y, y ∈ h ∧ P(i, y)
  · papply closed[i]
    · pexact hi
    · pexists x
      pexact px
  pcases result with ⟨y, hy, py⟩
  phave eq : x = y
  · papply unique[i, x, y]
    · pexact px
    · pexact py
  prw [eq]
  pexact hy

/-- A witness in h for each nonempty difference makes membership on h extensional. -/
fol_theorem extensional_of_difference_witnesses : ZF ⊢ ∀ h,
    (∀ a b, a ∈ h → b ∈ h → (∃ z, z ∈ a ∧ z ∉ b) → ∃ z, z ∈ h ∧ z ∈ a ∧ z ∉ b) →
    ∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y := by
  pintro h differences x y hx hy equalOnHull
  papply ZF.extensionality[x, y]
  pintro u
  pconstructor
  · pintro ux
    pcontradiction
    pintro notUy
    phave found : ∃ v, v ∈ h ∧ v ∈ x ∧ v ∉ y
    · papply differences[x, y]
      · pexact hx
      · pexact hy
      · pexists u
        pconstructor
        · pexact ux
        · pexact notUy
    pcases found with ⟨v, vh, vx, notVy⟩
    phave same : v ∈ x ↔ v ∈ y
    · papply equalOnHull[v]
      pexact vh
    papply notVy
    papply same
    pexact vx
  · pintro uy
    pcontradiction
    pintro notUx
    phave found : ∃ v, v ∈ h ∧ v ∈ y ∧ v ∉ x
    · papply differences[y, x]
      · pexact hy
      · pexact hx
      · pexists u
        pconstructor
        · pexact uy
        · pexact notUx
    pcases found with ⟨v, vh, vy, notVx⟩
    phave same : v ∈ x ↔ v ∈ y
    · papply equalOnHull[v]
      pexact vh
    papply notVx
    papply same
    pexact vy

end ZF

namespace ZFL

open SetTheory

/-- Separate witness requirements give all the ordinal and level witnesses. -/
fol_theorem stage_closure_of_witnesses : ZFL ⊢ ∀ h z,
    pairClosed(h) → z ∈ h → empty(z) →
    (hullWitnessClosed (fun i j => successor(i, j)))(h) →
    (hullWitnessClosed (fun j i => successor(i, j)))(h) →
    (hullWitnessClosed (fun i a => constructibleLevel(i, a)))(h) →
    (hullWitnessClosed (fun a i => constructibleRank(a, i)))(h) →
    (hullWitnessClosed (fun p z => condensationDifferenceQuery(p, z)))(h) →
    condensationStageClosed(h) := by
  pintro h z pairs hz empty next previous levels ranks differenceQuery
  pconstructor
  · pexists z
    pconstructor
    · pexact hz
    · pexact empty
  · pconstructor
    · phave closed : ∀ i j, i ∈ h → successor(i, j) → j ∈ h
      · papply (ZF.mem_of_hullWitnessClosed_unique (fun i j => successor(i, j)))[h]
        · pexact next
        · pexact ZF.successor_unique
      pintro i j hi oi step
      papply closed[i, j]
      · pexact hi
      · pexact step
    · pconstructor
      · phave closed : ∀ j i, j ∈ h → successor(i, j) → i ∈ h
        · papply (ZF.mem_of_hullWitnessClosed_unique (fun j i => successor(i, j)))[h]
          · pexact previous
          · pintro j i k first second
            papply ZF.successor_inj[i, k, j]
            · pexact first
            · pexact second
        pintro i j hj step
        papply closed[j, i]
        · pexact hj
        · pexact step
      · pconstructor
        · pintro i hi oi
          papply levels[i]
          · pexact hi
          · papply ZF.exists_level[i]
            pexact oi
        · pconstructor
          · pintro x hx
            papply ranks[x]
            · pexact hx
            · phave existsRank : ∃ i, constructibleRank(x, i) ∧
                  ∀ t, constructibleRank(x, t) → t = i
              · papply ZF.exists_unique_constructibleRank[x]
                pexact ZFL.all_constructible[x]
              pcases existsRank with ⟨i, rank, _⟩
              pexists i
              pexact rank
          · papply ZF.extensional_of_difference_witnesses[h]
            papply (ZF.witnessClosed_of_packWitnessQuery (fun a b z => z ∈ a ∧ z ∉ b))[h]
            · pexact pairs
            · pexact differenceQuery

/-- One packed query ensures the ordinal, level, rank, and extensionality conditions. -/
fol_theorem stage_closure_of_query : ZFL ⊢ ∀ h z o,
    pairClosed(h) → z ∈ h → o ∈ h → empty(z) → successor(z, o) →
    (hullWitnessClosed (fun u y => condensationStageQuery(u, y)))(h) →
    condensationStageClosed(h) := by
  pintro h z o pairs hz ho empty succ closed
  phave nonempty : ¬ empty(o)
  · pintro denied
    papply denied[z]
    papply ZF.successor_mem_self[z, o]
    pexact succ
  phave decoded : (hullWitnessClosed (fun p z => condensationOrdinalQuery(p, z)))(h) ∧
      (hullWitnessClosed (fun p z => (combineWitnessQueries
        (fun t v => condensationLevelQuery(t, v))
        (fun t v => condensationDifferenceQuery(t, v)))(p, z)))(h)
  · papply (ZF.witnessClosed_of_combineWitnessQueries
      (fun p z => condensationOrdinalQuery(p, z))
      (fun p z => (combineWitnessQueries (fun t v => condensationLevelQuery(t, v))
        (fun t v => condensationDifferenceQuery(t, v)))(p, z)))[h, z, o]
    · pexact pairs
    · pexact hz
    · pexact ho
    · pexact empty
    · pexact nonempty
    · pexact closed
  pcases decoded with ⟨ordinalQueries, remaining⟩
  phave decodedOrdinal : (hullWitnessClosed (fun i j => successor(i, j)))(h) ∧
      (hullWitnessClosed (fun j i => successor(i, j)))(h)
  · papply (ZF.witnessClosed_of_combineWitnessQueries
      (fun i j => successor(i, j)) (fun j i => successor(i, j)))[h, z, o]
    · pexact pairs
    · pexact hz
    · pexact ho
    · pexact empty
    · pexact nonempty
    · pexact ordinalQueries
  pcases decodedOrdinal with ⟨next, previous⟩
  phave decodedRemaining : (hullWitnessClosed (fun p z => condensationLevelQuery(p, z)))(h) ∧
      (hullWitnessClosed (fun p z => condensationDifferenceQuery(p, z)))(h)
  · papply (ZF.witnessClosed_of_combineWitnessQueries (fun p z => condensationLevelQuery(p, z))
      (fun p z => condensationDifferenceQuery(p, z)))[h, z, o]
    · pexact pairs
    · pexact hz
    · pexact ho
    · pexact empty
    · pexact nonempty
    · pexact remaining
  pcases decodedRemaining with ⟨levelQueries, differenceQuery⟩
  phave decodedLevel : (hullWitnessClosed (fun i a => constructibleLevel(i, a)))(h) ∧
      (hullWitnessClosed (fun a i => constructibleRank(a, i)))(h)
  · papply (ZF.witnessClosed_of_combineWitnessQueries
      (fun i a => constructibleLevel(i, a)) (fun a i => constructibleRank(a, i)))[h, z, o]
    · pexact pairs
    · pexact hz
    · pexact ho
    · pexact empty
    · pexact nonempty
    · pexact levelQueries
  pcases decodedLevel with ⟨levels, ranks⟩
  papply stage_closure_of_witnesses[h, z]
  · pexact pairs
  · pexact hz
  · pexact empty
  · pexact next
  · pexact previous
  · pexact levels
  · pexact ranks
  · pexact differenceQuery

end ZFL

namespace ZF

open SetTheory

/-- A member of a limit level has its least constructible rank below the limit. -/
fol_theorem constructibleRank_mem_of_mem_limit_level : ZF ⊢ ∀ x i j a,
    constructibleRank(x, i) → limitOrdinal(j) → constructibleLevel(j, a) →
    x ∈ a → i ∈ j := by
  pintro x i j a ir limit level hx
  pcases ir with ⟨atI, minimal⟩
  phave oi : ordinal(i)
  · pcases atI with ⟨b, atLevel, _⟩
    pcases atLevel with ⟨ord, _⟩
    pexact ord
  phave membership : ∀ y, y ∈ a ↔ ∃ k c, k ∈ j ∧ constructibleLevel(k, c) ∧ y ∈ c
  · papply mem_limit_level_iff[j, a]
    · pexact limit
    · pexact level
  phave earlier : ∃ k c, k ∈ j ∧ constructibleLevel(k, c) ∧ x ∈ c
  · papply membership[x]
    pexact hx
  pcases earlier with ⟨k, c, kj, atK, hc⟩
  phave ok : ordinal(k)
  · pcases atK with ⟨ord, _⟩
    pexact ord
  phave cmp : i ∈ k ∨ i = k ∨ k ∈ i
  · papply ordinal_trichotomy[i, k]
    · pexact oi
    · pexact ok
  pcases cmp with less | same | greater
  · papply mem_of_mem_of_ordinal[j, k, i]
    · pcases limit with ⟨ord, _, _⟩
      pexact ord
    · pexact kj
    · pexact less
  · psubst same
    pexact kj
  · pexfalso
    papply minimal[k]
    · pexact greater
    · pexists c
      pconstructor
      · pexact atK
      · pexact hc

/-- A hull containing ranks and levels covers its members by levels that it witnesses. -/
fol_theorem stage_cover_of_rank : ZF ⊢ ∀ h, condensationStageClosed(h) →
    ∀ x, x ∈ h → ∃ i a, i ∈ h ∧ a ∈ h ∧ constructibleLevel(i, a) ∧ x ∈ a := by
  pintro h closed x hx
  pcases closed with ⟨_, _, _, levels, ranks, _⟩
  phave rank : ∃ i, i ∈ h ∧ constructibleRank(x, i)
  · papply ranks[x]
    pexact hx
  pcases rank with ⟨i, ih, atI, _⟩
  pcases atI with ⟨b, levelB, xb⟩
  phave oi : ordinal(i)
  · pcases levelB with ⟨ord, _⟩
    pexact ord
  phave existsLevel : ∃ a, a ∈ h ∧ constructibleLevel(i, a)
  · papply levels[i]
    · pexact ih
    · pexact oi
  pcases existsLevel with ⟨a, ah, levelA⟩
  phave same : a = b
  · papply constructibleLevel_unique[i, a, b]
    · pexact levelA
    · pexact levelB
  pexists i
  pexists a
  pconstructor
  · pexact ih
  · pconstructor
    · pexact ah
    · pconstructor
      · pexact levelA
      · psubst same
        pexact xb

/-- At a limit, the same construction finds a witnessed level strictly below the limit. -/
fol_theorem limit_stage_cover_of_rank : ZF ⊢ ∀ h j b x,
    condensationStageClosed(h) → limitOrdinal(j) → constructibleLevel(j, b) →
    x ∈ h → x ∈ b → ∃ i a, i ∈ h ∧ i ∈ j ∧ a ∈ h ∧ constructibleLevel(i, a) ∧ x ∈ a := by
  pintro h j b x closed limit level hx xb
  pcases closed with ⟨_, _, _, levels, ranks, _⟩
  phave rank : ∃ i, i ∈ h ∧ constructibleRank(x, i)
  · papply ranks[x]
    pexact hx
  pcases rank with ⟨i, ih, ri⟩
  phave ij : i ∈ j
  · papply constructibleRank_mem_of_mem_limit_level[x, i, j, b]
    · pexact ri
    · pexact limit
    · pexact level
    · pexact xb
  pcases ri with ⟨atI, _⟩
  pcases atI with ⟨c, levelC, xc⟩
  phave oi : ordinal(i)
  · pcases levelC with ⟨ord, _⟩
    pexact ord
  phave existsLevel : ∃ a, a ∈ h ∧ constructibleLevel(i, a)
  · papply levels[i]
    · pexact ih
    · pexact oi
  pcases existsLevel with ⟨a, ah, levelA⟩
  phave same : a = c
  · papply constructibleLevel_unique[i, a, c]
    · pexact levelA
    · pexact levelC
  pexists i
  pexists a
  pconstructor
  · pexact ih
  · pconstructor
    · pexact ij
    · pconstructor
      · pexact ah
      · pconstructor
        · pexact levelA
        · psubst same
          pexact xc

/-!
## Identifying the collapsed hierarchy as a constructible level
- `ZF.levelSequence_exists_of_relation` and `ZF.constructibleLevel_of_stage_relation` identify
  any stage relation satisfying the zero, successor, and limit clauses of `L` with the
  constructible hierarchy up to its limit height.
- `ZF.exists_level_of_condensation_hull` applies this characterization to the collapsed images of
  levels in a stage-closed hull, proving that the transitive collapse equals `L_d`.
-/

/-- A relation satisfying the zero, successor and limit equations determines the initial
constructible hierarchy. -/
fol_theorem levelSequence_exists_of_relation (R : formula of 2) : ZF ⊢ ∀ d, ordinal(d) →
    (∀ i, i ∈ d → ∃ a, R(i, a) ∧ ∀ b, R(i, b) → b = a) →
    (∀ i a, i ∈ d → R(i, a) → empty(i) → empty(a)) →
    (∀ i j a b, i ∈ d → j ∈ d → R(i, a) → R(j, b) → successor(i, j) →
      definablePowerset(a, b)) →
    (∀ j b, j ∈ d → R(j, b) → limitOrdinal(j) →
      ∀ x, x ∈ b ↔ ∃ i a, i ∈ j ∧ R(i, a) ∧ x ∈ a) →
    ∃ h, levelSequence(h, d) ∧ ∀ i a, valueAt(h, i, a) ↔ (R(i, a) ∧ i ∈ d) := by
  pintro d ord total zero next limit
  phave sequence : ∃ h, functionOn(h, d) ∧ ∀ i a, valueAt(h, i, a) ↔ (R(i, a) ∧ i ∈ d)
  · papply (functionGraph_exists R)[d]
    pexact total
  pcases sequence with ⟨h, graph, values⟩
  pexists h
  pconstructor
  · pconstructor
    · pexact graph
    · pintro j b hj hjb
      phave present : R(j, b) ∧ j ∈ d
      · papply values[j, b]
        pexact hjb
      pcases present with ⟨jb, _⟩
      pconstructor
      · pintro empty
        papply zero[j, b]
        · pexact hj
        · pexact jb
        · pexact empty
      · pconstructor
        · pintro i a succ hia
          phave predecessor : R(i, a) ∧ i ∈ d
          · papply values[i, a]
            pexact hia
          pcases predecessor with ⟨ia, hi⟩
          papply next[i, j, a, b]
          · pexact hi
          · pexact hj
          · pexact ia
          · pexact jb
          · pexact succ
        · pintro limitJ
          phave parts : ∀ x, x ∈ b ↔ ∃ i a, i ∈ j ∧ R(i, a) ∧ x ∈ a
          · papply limit[j, b]
            · pexact hj
            · pexact jb
            · pexact limitJ
          pintro x
          pconstructor
          · pintro hx
            phave earlier : ∃ i a, i ∈ j ∧ R(i, a) ∧ x ∈ a
            · papply parts[x]
              pexact hx
            pcases earlier with ⟨i, a, hij, ia, hxa⟩
            pexists i
            pexists a
            pconstructor
            · pexact hij
            · pconstructor
              · papply values[i, a]
                pconstructor
                · pexact ia
                · papply mem_of_mem_of_ordinal[d, j, i]
                  · pexact ord
                  · pexact hj
                  · pexact hij
              · pexact hxa
          · pintro earlier
            pcases earlier with ⟨i, a, hij, hia, hxa⟩
            phave entry : R(i, a) ∧ i ∈ d
            · papply values[i, a]
              pexact hia
            pcases entry with ⟨ia, _⟩
            papply parts[x]
            pexists i
            pexists a
            pconstructor
            · pexact hij
            · pconstructor
              · pexact ia
              · pexact hxa
  · pexact values

/-- At a limit height, the union of stages satisfying the constructible recursion is the
level at that height. Each earlier stage is its corresponding level. -/
fol_theorem constructibleLevel_of_stage_relation (R : formula of 2) : ZF ⊢ ∀ d m,
    limitOrdinal(d) →
    (∀ i, i ∈ d → ∃ a, R(i, a) ∧ ∀ b, R(i, b) → b = a) →
    (∀ i a, i ∈ d → R(i, a) → empty(i) → empty(a)) →
    (∀ i j a b, i ∈ d → j ∈ d → R(i, a) → R(j, b) → successor(i, j) →
      definablePowerset(a, b)) →
    (∀ j b, j ∈ d → R(j, b) → limitOrdinal(j) →
      ∀ x, x ∈ b ↔ ∃ i a, i ∈ j ∧ R(i, a) ∧ x ∈ a) →
    (∀ x, x ∈ m ↔ ∃ i a, i ∈ d ∧ R(i, a) ∧ x ∈ a) →
    constructibleLevel(d, m) ∧ ∀ i a, i ∈ d → R(i, a) → constructibleLevel(i, a) := by
  pintro d m hLimit total zero next limit cover
  pcases hLimit with ⟨ord, inhabited, noPredecessor⟩
  phave graph : ∃ h, levelSequence(h, d) ∧ ∀ i a, valueAt(h, i, a) ↔ (R(i, a) ∧ i ∈ d)
  · papply (levelSequence_exists_of_relation R)[d]
    · pexact ord
    · pexact total
    · pexact zero
    · pexact next
    · pexact limit
  pcases graph with ⟨h, seq, values⟩
  pconstructor
  · pcases successor_exists[d] with ⟨f, succ⟩
    phave extended : ∃ k, levelSequence(k, f) ∧ valueAt(k, d, m)
    · papply levelSequence_append[h, d, f, m]
      · pexact ord
      · pexact seq
      · pexact succ
      · pconstructor
        · pintro empty
          pexfalso
          papply inhabited
          pexact empty
        · pconstructor
          · pintro i a prev value
            pexfalso
            papply noPredecessor
            pexists i
            pexact prev
          · pintro limitD x
            pconstructor
            · pintro hx
              phave earlier : ∃ i a, i ∈ d ∧ R(i, a) ∧ x ∈ a
              · papply cover[x]
                pexact hx
              pcases earlier with ⟨i, a, hi, ia, hxa⟩
              pexists i
              pexists a
              pconstructor
              · pexact hi
              · pconstructor
                · papply values[i, a]
                  pconstructor
                  · pexact ia
                  · pexact hi
                · pexact hxa
            · pintro earlier
              pcases earlier with ⟨i, a, hi, hia, hxa⟩
              phave entry : R(i, a) ∧ i ∈ d
              · papply values[i, a]
                pexact hia
              pcases entry with ⟨ia, _⟩
              papply cover[x]
              pexists i
              pexists a
              pconstructor
              · pexact hi
              · pconstructor
                · pexact ia
                · pexact hxa
    pcases extended with ⟨k, kSeq, last⟩
    pconstructor
    · pexact ord
    · pexists f
      pexists k
      pconstructor
      · pexact succ
      · pconstructor
        · pexact kSeq
        · pexact last
  · pintro i a hi ia
    papply constructibleLevel_of_valueAt[h, d, i, a]
    · pexact ord
    · pexact seq
    · pexact hi
    · papply values[i, a]
      pconstructor
      · pexact ia
      · pexact hi

end ZF

namespace SetTheory

/-- The image b of the constructible level at an ordinal in h, whose image is j. -/
fol_def collapsedLevel over SetTheory : formula of 4 := fun h f j b =>
  ∃ i a, i ∈ h ∧ a ∈ h ∧ constructibleLevel(i, a) ∧ valueAt(f, i, j) ∧ valueAt(f, a, b)

end SetTheory

namespace ZF

open SetTheory

/-- The collapse of a hull closed under hierarchy witnesses is an external constructible level
whose index lies inside the collapse. The successor premise identifies the collapsed
definable power set of each level in the hull. -/
fol_theorem exists_level_of_condensation_hull : ZF ⊢ ∀ h f m,
    collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    (∀ y, y ∈ m ↔ ∃ x, x ∈ h ∧ valueAt(f, x, y)) →
    (∃ e, e ∈ h ∧ empty(e)) →
    (∀ i j, i ∈ h → ordinal(i) → successor(i, j) → j ∈ h) →
    (∀ i j, i ∈ h → ordinal(i) → successor(j, i) → j ∈ h) →
    (∀ i, i ∈ h → ordinal(i) → ∃ a, a ∈ h ∧ constructibleLevel(i, a)) →
    (∀ x, x ∈ h → ∃ i a, i ∈ h ∧ a ∈ h ∧ constructibleRank(x, i) ∧
      constructibleLevel(i, a) ∧ x ∈ a) →
    (∀ a b u v, a ∈ h → b ∈ h → definablePowerset(a, b) → valueAt(f, a, u) →
      valueAt(f, b, v) → definablePowerset(u, v)) →
    ∃ d, constructibleLevel(d, m) ∧ subset(d, m) := by
  pintro h f m hf ext range seed succClosed predClosed levels covers powerTransfer
  phave height : ∃ d, limitOrdinal(d) ∧ subset(d, m) ∧
      ∀ j, j ∈ d ↔ ∃ i, i ∈ h ∧ ordinal(i) ∧ valueAt(f, i, j)
  · papply exists_collapse_ordinal_height[h, f, m]
    · pexact hf
    · pintro i j hi hij
      papply range[j]
      pexists i
      pconstructor
      · pexact hi
      · pexact hij
    · pexact seed
    · pexact succClosed
  pcases height with ⟨d, dLimit, dm, indices⟩
  phave graph : functionOn(f, h)
  · pcases hf with ⟨_, graph, _, _⟩
    pexact graph
  phave total : ∀ x, x ∈ h → ∃ y, valueAt(f, x, y) ∧ ∀ z, valueAt(f, x, z) → z = y
  · pcases graph with ⟨_, total⟩
    pexact total
  phave inj : ∀ x y b, x ∈ h → y ∈ h → valueAt(f, x, b) → valueAt(f, y, b) → x = y
  · phave guarded : ∀ x, x ∈ h → ∀ y b, y ∈ h →
        valueAt(f, x, b) → valueAt(f, y, b) → x = y
    · papply collapseRecursion_injective[h, f]
      · pexact hf
      · pexact ext
    · pintro x y b hx hy hxb hyb
      phave fixed : ∀ t v, t ∈ h → valueAt(f, x, v) → valueAt(f, t, v) → x = t
      · papply guarded[x]
        pexact hx
      papply fixed[y, b]
      · pexact hy
      · pexact hxb
      · pexact hyb
  phave membershipIff : ∀ x y a b, x ∈ h → y ∈ h →
      valueAt(f, x, a) → valueAt(f, y, b) → (x ∈ y ↔ a ∈ b)
  · papply collapseRecursion_mem_iff[h, f]
    · pexact hf
    · pexact ext
  phave members : ∀ x a, x ∈ h → valueAt(f, x, a) →
      ∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt(f, y, b)
  · pcases hf with ⟨_, _, _, rec⟩
    pexact rec
  phave levelImages : ∀ i a u v, i ∈ h → a ∈ h → constructibleLevel(i, a) →
      valueAt(f, i, u) → valueAt(f, a, v) → collapsedLevel(h, f, u, v)
  · pintro i a u v hi ha lev fi fa
    pexists i
    pexists a
    pconstructor
    · pexact hi
    · pconstructor
      · pexact ha
      · pconstructor
        · pexact lev
        · pconstructor
          · pexact fi
          · pexact fa
  phave stageTotal : ∀ j, j ∈ d → ∃ b, collapsedLevel(h, f, j, b) ∧
      ∀ v, collapsedLevel(h, f, j, v) → v = b
  · pintro j hj
    phave preimage : ∃ i, i ∈ h ∧ ordinal(i) ∧ valueAt(f, i, j)
    · papply indices[j]
      pexact hj
    pcases preimage with ⟨i, hi, oi, fij⟩
    phave lev : ∃ a, a ∈ h ∧ constructibleLevel(i, a)
    · papply levels[i]
      · pexact hi
      · pexact oi
    pcases lev with ⟨a, ha, levelA⟩
    phave image : ∃ b, valueAt(f, a, b) ∧ ∀ v, valueAt(f, a, v) → v = b
    · papply total[a]
      pexact ha
    pcases image with ⟨b, fab, unique⟩
    pexists b
    pconstructor
    · papply levelImages[i, a, j, b]
      · pexact hi
      · pexact ha
      · pexact levelA
      · pexact fij
      · pexact fab
    · pintro v other
      pcases other with ⟨t, c, th, ch, levelC, ftj, fcv⟩
      phave eqI : t = i
      · papply inj[t, i, j]
        · pexact th
        · pexact hi
        · pexact ftj
        · pexact fij
      phave eqA : c = a
      · papply constructibleLevel_unique[i, c, a]
        · prw [← eqI]
          pexact levelC
        · pexact levelA
      papply unique[v]
      prw [← eqA]
      pexact fcv
  phave zero : ∀ j b, j ∈ d → collapsedLevel(h, f, j, b) → empty(j) → empty(b)
  · pintro j b hj image empty
    pcases image with ⟨i, a, ih, ah, lev, fij, fab⟩
    phave oi : ordinal(i)
    · pcases lev with ⟨ord, _⟩
      pexact ord
    phave emptyI : empty(i)
    · phave iffEmpty : empty(i) ↔ empty(j)
      · papply collapseRecursion_empty_iff[h, f, i, j]
        · pexact hf
        · pexact seed
        · pexact ih
        · pexact oi
        · pexact fij
      · papply iffEmpty
        pexact empty
    phave eq : a = i
    · papply constructibleLevel_zero_value[i, a]
      · pexact emptyI
      · pexact lev
    prw [eq] at fab
    phave bj : b = j
    · papply valueAt_unique[f, h, i, b, j]
      · pexact graph
      · pexact ih
      · pexact fab
      · pexact fij
    psubst bj
    pexact empty
  phave next : ∀ j k u v, j ∈ d → k ∈ d → collapsedLevel(h, f, j, u) →
      collapsedLevel(h, f, k, v) → successor(j, k) → definablePowerset(u, v)
  · pintro j k u v hj hk first second step
    pcases first with ⟨i, a, ih, ah, levelA, fij, fau⟩
    pcases second with ⟨t, b, th, bh, levelB, ftk, fbv⟩
    phave oi : ordinal(i)
    · pcases levelA with ⟨ord, _⟩
      pexact ord
    pcases successor_exists[i] with ⟨s, nextS⟩
    phave sh : s ∈ h
    · papply succClosed[i, s]
      · pexact ih
      · pexact oi
      · pexact nextS
    phave image : ∃ q, valueAt(f, s, q) ∧ ∀ w, valueAt(f, s, w) → w = q
    · papply total[s]
      pexact sh
    pcases image with ⟨q, fsq, _⟩
    phave qk : q = k
    · papply successor_unique[j, q, k]
      · papply collapseRecursion_successor[h, f, i, s, j, q]
        · pexact hf
        · pexact ih
        · pexact sh
        · pexact nextS
        · pexact fij
        · pexact fsq
      · pexact step
    phave st : s = t
    · papply inj[s, t, k]
      · pexact sh
      · pexact th
      · prw [← qk]
        pexact fsq
      · pexact ftk
    prw [st] at nextS
    papply powerTransfer[a, b, u, v]
    · pexact ah
    · pexact bh
    · papply definablePowerset_of_successor_levels[i, t, a, b]
      · pexact nextS
      · pexact levelA
      · pexact levelB
    · pexact fau
    · pexact fbv
  phave unions : ∀ j b, j ∈ d → collapsedLevel(h, f, j, b) → limitOrdinal(j) →
      ∀ y, y ∈ b ↔ ∃ k v, k ∈ j ∧ collapsedLevel(h, f, k, v) ∧ y ∈ v
  · pintro j b hj atJ limitJ
    pcases atJ with ⟨i, a, ih, ah, levelA, fij, fab⟩
    phave oi : ordinal(i)
    · pcases levelA with ⟨ord, _⟩
      pexact ord
    phave limitI : limitOrdinal(i)
    · pconstructor
      · pexact oi
      · pconstructor
        · pcontradiction
          pintro noMember
          phave emptyI : empty(i)
          · pintro t ti
            papply noMember
            pexists t
            pexact ti
          papply empty_not_limitOrdinal[j]
          · phave iffEmpty : empty(i) ↔ empty(j)
            · papply collapseRecursion_empty_iff[h, f, i, j]
              · pexact hf
              · pexact seed
              · pexact ih
              · pexact oi
              · pexact fij
            papply iffEmpty
            pexact emptyI
          · pexact limitJ
        · pintro predecessor
          pcases predecessor with ⟨s, step⟩
          phave sh : s ∈ h
          · papply predClosed[i, s]
            · pexact ih
            · pexact oi
            · pexact step
          phave image : ∃ k, valueAt(f, s, k) ∧ ∀ v, valueAt(f, s, v) → v = k
          · papply total[s]
            pexact sh
          pcases image with ⟨k, fsk, _⟩
          papply successor_not_limitOrdinal[k, j]
          · papply collapseRecursion_successor[h, f, s, i, k, j]
            · pexact hf
            · pexact sh
            · pexact ih
            · pexact step
            · pexact fsk
            · pexact fij
          · pexact limitJ
    phave preimages : ∀ y, y ∈ b ↔ ∃ x, x ∈ h ∧ x ∈ a ∧ valueAt(f, x, y)
    · papply members[a, b]
      · pexact ah
      · pexact fab
    pintro y
    pconstructor
    · pintro hy
      phave preimage : ∃ x, x ∈ h ∧ x ∈ a ∧ valueAt(f, x, y)
      · papply preimages[y]
        pexact hy
      pcases preimage with ⟨x, xh, xa, fxy⟩
      phave rankCover : ∃ t c, t ∈ h ∧ c ∈ h ∧ constructibleRank(x, t) ∧
          constructibleLevel(t, c) ∧ x ∈ c
      · papply covers[x]
        pexact xh
      pcases rankCover with ⟨t, c, th, ch, rank, levelC, xc⟩
      phave ti : t ∈ i
      · papply constructibleRank_mem_of_mem_limit_level[x, t, i, a]
        · pexact rank
        · pexact limitI
        · pexact levelA
        · pexact xa
      phave tImage : ∃ k, valueAt(f, t, k) ∧ ∀ z, valueAt(f, t, z) → z = k
      · papply total[t]
        pexact th
      phave cImage : ∃ v, valueAt(f, c, v) ∧ ∀ z, valueAt(f, c, z) → z = v
      · papply total[c]
        pexact ch
      pcases tImage with ⟨k, ftk, _⟩
      pcases cImage with ⟨v, fcv, _⟩
      pexists k
      pexists v
      pconstructor
      · phave ordinalMembers : ∀ q, q ∈ j ↔ ∃ z, z ∈ h ∧ z ∈ i ∧ valueAt(f, z, q)
        · papply members[i, j]
          · pexact ih
          · pexact fij
        papply ordinalMembers[k]
        pexists t
        pconstructor
        · pexact th
        · pconstructor
          · pexact ti
          · pexact ftk
      · pconstructor
        · papply levelImages[t, c, k, v]
          · pexact th
          · pexact ch
          · pexact levelC
          · pexact ftk
          · pexact fcv
        · phave setMembers : ∀ q, q ∈ v ↔ ∃ z, z ∈ h ∧ z ∈ c ∧ valueAt(f, z, q)
          · papply members[c, v]
            · pexact ch
            · pexact fcv
          papply setMembers[y]
          pexists x
          pconstructor
          · pexact xh
          · pconstructor
            · pexact xc
            · pexact fxy
    · pintro earlier
      pcases earlier with ⟨k, v, kj, atK, yv⟩
      pcases atK with ⟨t, c, th, ch, levelC, ftk, fcv⟩
      phave ti : t ∈ i
      · phave agrees : t ∈ i ↔ k ∈ j
        · papply membershipIff[t, i, k, j]
          · pexact th
          · pexact ih
          · pexact ftk
          · pexact fij
        · papply agrees
          pexact kj
      phave setMembers : ∀ q, q ∈ v ↔ ∃ z, z ∈ h ∧ z ∈ c ∧ valueAt(f, z, q)
      · papply members[c, v]
        · pexact ch
        · pexact fcv
      phave preimage : ∃ x, x ∈ h ∧ x ∈ c ∧ valueAt(f, x, y)
      · papply setMembers[y]
        pexact yv
      pcases preimage with ⟨x, xh, xc, fxy⟩
      phave earlierLevels : ∀ t c, t ∈ i → constructibleLevel(t, c) → ∀ q, q ∈ c → q ∈ a
      · phave all : ∀ b, constructibleLevel(i, b) → transitive(b) ∧
            ∀ t c, t ∈ i → constructibleLevel(t, c) → ∀ q, q ∈ c → q ∈ b
        · papply constructibleLevel_transitive_mono[i]
          pexact oi
        phave atA : transitive(a) ∧
            ∀ t c, t ∈ i → constructibleLevel(t, c) → ∀ q, q ∈ c → q ∈ a
        · papply all[a]
          pexact levelA
        pcases atA with ⟨_, earlier⟩
        pexact earlier
      phave included : ∀ q, q ∈ c → q ∈ a
      · papply earlierLevels[t, c]
        · pexact ti
        · pexact levelC
      papply preimages[y]
      pexists x
      pconstructor
      · pexact xh
      · pconstructor
        · papply included[x]
          pexact xc
        · pexact fxy
  phave unionAll : ∀ y, y ∈ m ↔ ∃ j b, j ∈ d ∧ collapsedLevel(h, f, j, b) ∧ y ∈ b
  · pintro y
    pconstructor
    · pintro ym
      phave preimage : ∃ x, x ∈ h ∧ valueAt(f, x, y)
      · papply range[y]
        pexact ym
      pcases preimage with ⟨x, xh, fxy⟩
      phave rankCover : ∃ i a, i ∈ h ∧ a ∈ h ∧ constructibleRank(x, i) ∧
          constructibleLevel(i, a) ∧ x ∈ a
      · papply covers[x]
        pexact xh
      pcases rankCover with ⟨i, a, ih, ah, _, levelA, xa⟩
      phave atI : ∃ j, valueAt(f, i, j) ∧ ∀ k, valueAt(f, i, k) → k = j
      · papply total[i]
        pexact ih
      phave atA : ∃ b, valueAt(f, a, b) ∧ ∀ c, valueAt(f, a, c) → c = b
      · papply total[a]
        pexact ah
      pcases atI with ⟨j, fij, _⟩
      pcases atA with ⟨b, fab, _⟩
      pexists j
      pexists b
      pconstructor
      · papply indices[j]
        pexists i
        pconstructor
        · pexact ih
        · pconstructor
          · pcases levelA with ⟨oi, _⟩
            pexact oi
          · pexact fij
      · pconstructor
        · papply levelImages[i, a, j, b]
          · pexact ih
          · pexact ah
          · pexact levelA
          · pexact fij
          · pexact fab
        · phave setMembers : ∀ q, q ∈ b ↔ ∃ z, z ∈ h ∧ z ∈ a ∧ valueAt(f, z, q)
          · papply members[a, b]
            · pexact ah
            · pexact fab
          papply setMembers[y]
          pexists x
          pconstructor
          · pexact xh
          · pconstructor
            · pexact xa
            · pexact fxy
    · pintro earlier
      pcases earlier with ⟨j, b, jd, atJ, yb⟩
      pcases atJ with ⟨i, a, ih, ah, levelA, fij, fab⟩
      phave setMembers : ∀ q, q ∈ b ↔ ∃ z, z ∈ h ∧ z ∈ a ∧ valueAt(f, z, q)
      · papply members[a, b]
        · pexact ah
        · pexact fab
      phave preimage : ∃ z, z ∈ h ∧ z ∈ a ∧ valueAt(f, z, y)
      · papply setMembers[y]
        pexact yb
      pcases preimage with ⟨z, zh, _, fzy⟩
      papply range[y]
      pexists z
      pconstructor
      · pexact zh
      · pexact fzy
  phave identified : constructibleLevel(d, m) ∧
      ∀ j b, j ∈ d → collapsedLevel(h, f, j, b) → constructibleLevel(j, b)
  · papply (constructibleLevel_of_stage_relation (fun j b => collapsedLevel(h, f, j, b)))[d, m]
    · pexact dLimit
    · pexact stageTotal
    · pexact zero
    · pexact next
    · pexact unions
    · pexact unionAll
  pcases identified with ⟨levelD, _⟩
  pexists d
  pconstructor
  · pexact levelD
  · pexact dm

end ZF

end FOL

end
