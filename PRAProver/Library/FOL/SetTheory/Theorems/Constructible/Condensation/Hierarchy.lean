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
  combineWitnessQueries (fun i j => (successor i j)) (fun j i => (successor i j)) x y

/-- The tagged queries for a constructible level and a least constructible rank. -/
fol_def condensationLevelQuery over SetTheory : formula of 2 := fun x y =>
  combineWitnessQueries (fun i a => (constructibleLevel i a))
    (fun a i => constructibleRank(a, i)) x y

/-- A witness distinguishes the first set from the second by belonging only to the first. -/
fol_def condensationDifferenceQuery over SetTheory : formula of 2 := fun x y =>
  (packWitnessQuery (fun a b z => z ∈ a ∧ z ∉ b))(x, y)

/-- One query combines the ordinal, level, rank, and distinguishing-element requirements. -/
fol_def condensationStageQuery over SetTheory : formula of 2 := fun x y =>
  combineWitnessQueries (fun p z => condensationOrdinalQuery(p, z))
    (fun p z => (combineWitnessQueries (fun t v => condensationLevelQuery(t, v))
      (fun t v => condensationDifferenceQuery(t, v)) p z)) x y

/-- The hull contains zero, successors and predecessors, and the stages and ranks it needs.
Membership on the hull distinguishes its members. -/
fol_def condensationStageClosed over SetTheory : formula of 1 := fun h =>
  (∃ z, z ∈ h ∧ empty z) ∧
  (∀ i j, i ∈ h → ordinal i → successor i j → j ∈ h) ∧
  (∀ i j, j ∈ h → successor i j → i ∈ h) ∧
  (∀ i, i ∈ h → ordinal i → ∃ a, a ∈ h ∧ constructibleLevel i a) ∧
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
  pcases closed(i)[hi, ⟨x, px⟩] with ⟨y, hy, py⟩
  prw [unique(i, x, y)[px, py]]
  pexact hy

/-- A witness in h for each nonempty difference makes membership on h extensional. -/
fol_theorem extensional_of_difference_witnesses : ZF ⊢ ∀ h,
    (∀ a b, a ∈ h → b ∈ h → (∃ z, z ∈ a ∧ z ∉ b) → ∃ z, z ∈ h ∧ z ∈ a ∧ z ∉ b) →
    ∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y := by
  pintro h differences x y hx hy equalOnHull
  papply ZF.extensionality(x, y)
  pintro u
  pconstructor
  · pintro ux
    pcontradiction
    pintro notUy
    pcases differences(x, y)[hx, hy, ⟨u, ux, notUy⟩] with ⟨v, vh, vx, notVy⟩
    pexact notVy[and_left[equalOnHull(v)[vh], vx]]
  · pintro uy
    pcontradiction
    pintro notUx
    pcases differences(y, x)[hy, hx, ⟨u, uy, notUx⟩] with ⟨v, vh, vy, notVx⟩
    pexact notVx[and_right[equalOnHull(v)[vh], vy]]

end ZF

namespace ZFL

open SetTheory

/-- Separate witness requirements give all the ordinal and level witnesses. -/
fol_theorem stage_closure_of_witnesses : ZFL ⊢ ∀ h z,
    pairClosed(h) → z ∈ h → empty z →
    (hullWitnessClosed (fun i j => (successor i j)))(h) →
    (hullWitnessClosed (fun j i => (successor i j)))(h) →
    (hullWitnessClosed (fun i a => (constructibleLevel i a)))(h) →
    (hullWitnessClosed (fun a i => constructibleRank(a, i)))(h) →
    (hullWitnessClosed (fun p z => condensationDifferenceQuery(p, z)))(h) →
    condensationStageClosed(h) := by
  pintro h z pairs hz empty next previous levels ranks differenceQuery
  pconstructor
  · pexact ⟨z, hz, empty⟩
  · pconstructor
    · phave closed : ∀ i j, i ∈ h → successor i j → j ∈ h :=
          (ZF.mem_of_hullWitnessClosed_unique (fun i j => (successor i j)))(h)[next,
            ZF.successor_unique]
      pintro i j hi oi step
      pexact closed(i, j)[hi, step]
    · pconstructor
      · phave closed : ∀ j i, j ∈ h → successor i j → i ∈ h
        · papply (ZF.mem_of_hullWitnessClosed_unique (fun j i => (successor i j)))(h)[previous]
          pintro j i k first second
          pexact ZF.successor_inj(i, k, j)[first, second]
        pintro i j hj step
        pexact closed(j, i)[hj, step]
      · pconstructor
        · pintro i hi oi
          pexact levels(i)[hi, ZF.exists_level(i)[oi]]
        · pconstructor
          · pintro x hx
            pcases ZF.exists_unique_constructibleRank(x)[ZFL.all_constructible(x)]
                with ⟨i, rank, _⟩
            pexact ranks(x)[hx, ⟨i, rank⟩]
          · papply ZF.extensional_of_difference_witnesses(h)
            pexact (ZF.witnessClosed_of_packWitnessQuery (fun a b z => z ∈ a ∧ z ∉ b))(h)[pairs,
                differenceQuery]

/-- One packed query ensures the ordinal, level, rank, and extensionality conditions. -/
fol_theorem stage_closure_of_query : ZFL ⊢ ∀ h z o,
    pairClosed(h) → z ∈ h → o ∈ h → empty z → successor z o →
    (hullWitnessClosed (fun u y => condensationStageQuery(u, y)))(h) →
    condensationStageClosed(h) := by
  pintro h z o pairs hz ho empty succ closed
  phave nonempty : ¬ empty o
  · pintro denied
    pexact denied(z)[ZF.successor_mem_self(z, o)[succ]]
  pcases (ZF.witnessClosed_of_combineWitnessQueries
      (fun p z => condensationOrdinalQuery(p, z))
      (fun p z => (combineWitnessQueries (fun t v => condensationLevelQuery(t, v))
        (fun t v => condensationDifferenceQuery(t, v)) p z)))(h, z, o)[pairs, hz, ho, empty,
      nonempty, closed] with ⟨ordinalQueries, remaining⟩
  pcases (ZF.witnessClosed_of_combineWitnessQueries
      (fun i j => (successor i j)) (fun j i => (successor i j)))(h, z, o)[pairs, hz, ho, empty,
      nonempty, ordinalQueries] with ⟨next, previous⟩
  pcases (ZF.witnessClosed_of_combineWitnessQueries (fun p z => condensationLevelQuery(p, z))
      (fun p z => condensationDifferenceQuery(p, z)))(h, z, o)[pairs, hz, ho, empty, nonempty,
      remaining] with ⟨levelQueries, differenceQuery⟩
  pcases (ZF.witnessClosed_of_combineWitnessQueries
      (fun i a => (constructibleLevel i a)) (fun a i => constructibleRank(a, i)))(h, z, o)[pairs,
      hz, ho, empty, nonempty, levelQueries] with ⟨levels, ranks⟩
  pexact stage_closure_of_witnesses(h, z)[pairs, hz, empty, next, previous, levels, ranks,
      differenceQuery]

end ZFL

namespace ZF

open SetTheory

/-- A member of a limit level has its least constructible rank below the limit. -/
fol_theorem constructibleRank_mem_of_mem_limit_level : ZF ⊢ ∀ x i j a,
    constructibleRank(x, i) → limitOrdinal j → constructibleLevel j a →
    x ∈ a → i ∈ j := by
  pintro x i j a ⟨atI, minimal⟩ limit level hx
  pcases atI with ⟨b, ⟨oi, _⟩, _⟩
  pcases and_left[mem_limit_level_iff(j, a)[limit, level](x), hx] with ⟨k, c, kj, atK, hc⟩
  pcases ordinal_trichotomy(i, k)[oi, and_left[atK]] with less | same | greater
  · pexact mem_of_mem_of_ordinal(j, k, i)[and_left[limit], kj, less]
  · psubst same
    pexact kj
  · pexact false_elim[minimal(k)[greater, ⟨c, atK, hc⟩]]

/-- A hull containing ranks and levels covers its members by levels that it witnesses. -/
fol_theorem stage_cover_of_rank : ZF ⊢ ∀ h, condensationStageClosed(h) →
    ∀ x, x ∈ h → ∃ i a, i ∈ h ∧ a ∈ h ∧ constructibleLevel i a ∧ x ∈ a := by
  pintro h ⟨_, _, _, levels, ranks, _⟩ x hx
  pcases ranks(x)[hx] with ⟨i, ih, ⟨b, levelB, xb⟩, _⟩
  pcases levels(i)[ih, and_left[levelB]] with ⟨a, ah, levelA⟩
  prw [← constructibleLevel_unique(i, a, b)[levelA, levelB]] at xb
  pexact ⟨i, a, ih, ah, levelA, xb⟩

/-- At a limit, the same construction finds a witnessed level strictly below the limit. -/
fol_theorem limit_stage_cover_of_rank : ZF ⊢ ∀ h j b x,
    condensationStageClosed(h) → limitOrdinal j → constructibleLevel j b →
    x ∈ h → x ∈ b → ∃ i a, i ∈ h ∧ i ∈ j ∧ a ∈ h ∧ constructibleLevel i a ∧ x ∈ a := by
  pintro h j b x ⟨_, _, _, levels, ranks, _⟩ limit level hx xb
  pcases ranks(x)[hx] with ⟨i, ih, ri⟩
  phave ij : i ∈ j := constructibleRank_mem_of_mem_limit_level(x, i, j, b)[ri, limit, level, xb]
  pcases ri with ⟨⟨c, levelC, xc⟩, _⟩
  pcases levels(i)[ih, and_left[levelC]] with ⟨a, ah, levelA⟩
  prw [← constructibleLevel_unique(i, a, c)[levelA, levelC]] at xc
  pexact ⟨i, a, ih, ij, ah, levelA, xc⟩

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
fol_theorem levelSequence_exists_of_relation (R : formula of 2) : ZF ⊢ ∀ d, ordinal d →
    (∀ i, i ∈ d → ∃ a, R(i, a) ∧ ∀ b, R(i, b) → b = a) →
    (∀ i a, i ∈ d → R(i, a) → empty i → empty a) →
    (∀ i j a b, i ∈ d → j ∈ d → R(i, a) → R(j, b) → successor i j →
      definablePowerset a b) →
    (∀ j b, j ∈ d → R(j, b) → limitOrdinal j →
      ∀ x, x ∈ b ↔ ∃ i a, i ∈ j ∧ R(i, a) ∧ x ∈ a) →
    ∃ h, levelSequence h d ∧ ∀ i a, valueAt h i a ↔ R(i, a) ∧ i ∈ d := by
  pintro d ord total zero next limit
  pcases (functionGraph_exists R)(d)[total] with ⟨h, graph, values⟩
  pexists h
  pconstructor
  · pconstructor
    · pexact graph
    · pintro j b hj hjb
      pcases and_left[values(j, b), hjb] with ⟨jb, _⟩
      pconstructor
      · pintro empty
        pexact zero(j, b)[hj, jb, empty]
      · pconstructor
        · pintro i a succ hia
          pcases and_left[values(i, a), hia] with ⟨ia, hi⟩
          pexact next(i, j, a, b)[hi, hj, ia, jb, succ]
        · pintro limitJ
          phave parts := limit(j, b)[hj, jb, limitJ]
          pintro x
          pconstructor
          · pintro hx
            pcases and_left[parts(x), hx] with ⟨i, a, hij, ia, hxa⟩
            phave hi : i ∈ d := mem_of_mem_of_ordinal(d, j, i)[ord, hj, hij]
            pexact ⟨i, a, hij, and_right[values(i, a), ⟨ia, hi⟩], hxa⟩
          · pintro ⟨i, a, hij, hia, hxa⟩
            pexact and_right[parts(x), ⟨i, a, hij, and_left[and_left[values(i, a), hia]], hxa⟩]
  · pexact values

/-- At a limit height, the union of stages satisfying the constructible recursion is the
level at that height. Each earlier stage is its corresponding level. -/
fol_theorem constructibleLevel_of_stage_relation (R : formula of 2) : ZF ⊢ ∀ d m,
    limitOrdinal d →
    (∀ i, i ∈ d → ∃ a, R(i, a) ∧ ∀ b, R(i, b) → b = a) →
    (∀ i a, i ∈ d → R(i, a) → empty i → empty a) →
    (∀ i j a b, i ∈ d → j ∈ d → R(i, a) → R(j, b) → successor i j →
      definablePowerset a b) →
    (∀ j b, j ∈ d → R(j, b) → limitOrdinal j →
      ∀ x, x ∈ b ↔ ∃ i a, i ∈ j ∧ R(i, a) ∧ x ∈ a) →
    (∀ x, x ∈ m ↔ ∃ i a, i ∈ d ∧ R(i, a) ∧ x ∈ a) →
    constructibleLevel d m ∧ ∀ i a, i ∈ d → R(i, a) → constructibleLevel i a := by
  pintro d m ⟨ord, ⟨e, ed⟩, noPredecessor⟩ total zero next limit cover
  pcases (levelSequence_exists_of_relation R)(d)[ord, total, zero, next, limit]
      with ⟨h, seq, values⟩
  pconstructor
  · pcases successor_exists(d) with ⟨f, succ⟩
    phave extended : ∃ k, levelSequence k f ∧ valueAt k d m
    · papply levelSequence_append(h, d, f, m)[ord, seq, succ]
      pconstructor
      · pintro empty
        pexact false_elim[empty(e)[ed]]
      · pconstructor
        · pintro i a prev value
          pexact false_elim[noPredecessor[⟨i, prev⟩]]
        · pintro limitD x
          pconstructor
          · pintro hx
            pcases and_left[cover(x), hx] with ⟨i, a, hi, ia, hxa⟩
            pexact ⟨i, a, hi, and_right[values(i, a), ⟨ia, hi⟩], hxa⟩
          · pintro ⟨i, a, hi, hia, hxa⟩
            pexact and_right[cover(x), ⟨i, a, hi, and_left[and_left[values(i, a), hia]], hxa⟩]
    pcases extended with ⟨k, kSeq, last⟩
    pexact ⟨ord, f, k, succ, kSeq, last⟩
  · pintro i a hi ia
    pexact constructibleLevel_of_valueAt(h, d, i, a)[ord, seq, hi, and_right[values(i, a), ⟨ia,
        hi⟩]]

end ZF

namespace SetTheory

/-- The image b of the constructible level at an ordinal in h, whose image is j. -/
fol_def collapsedLevel over SetTheory : formula of 4 := fun h f j b =>
  ∃ i a, i ∈ h ∧ a ∈ h ∧ constructibleLevel i a ∧ valueAt f i j ∧ valueAt f a b

end SetTheory

namespace ZF

open SetTheory

/-- The collapse of a hull closed under hierarchy witnesses is an external constructible level
whose index lies inside the collapse. The successor premise identifies the collapsed
definable power set of each level in the hull. -/
fol_theorem exists_level_of_condensation_hull : ZF ⊢ ∀ h f m,
    collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    (∀ y, y ∈ m ↔ ∃ x, x ∈ h ∧ valueAt f x y) →
    (∃ e, e ∈ h ∧ empty e) →
    (∀ i j, i ∈ h → ordinal i → successor i j → j ∈ h) →
    (∀ i j, i ∈ h → ordinal i → successor j i → j ∈ h) →
    (∀ i, i ∈ h → ordinal i → ∃ a, a ∈ h ∧ constructibleLevel i a) →
    (∀ x, x ∈ h → ∃ i a, i ∈ h ∧ a ∈ h ∧ constructibleRank(x, i) ∧
      constructibleLevel i a ∧ x ∈ a) →
    (∀ a b u v, a ∈ h → b ∈ h → definablePowerset a b → valueAt f a u →
      valueAt f b v → definablePowerset u v) →
    ∃ d, constructibleLevel d m ∧ subset d m := by
  pintro h f m hf ext range seed succClosed predClosed levels covers powerTransfer
  phave inRange : ∀ i j, i ∈ h → valueAt f i j → j ∈ m
  · pintro i j hi hij
    pexact and_right[range(j), ⟨i, hi, hij⟩]
  pcases exists_collapse_ordinal_height(h, f, m)[hf, inRange, seed, succClosed]
      with ⟨d, dLimit, dm, indices⟩
  phave graph : functionOn f h := and_left[and_right[hf]]
  phave total : ∀ x, x ∈ h → ∃ y, valueAt f x y ∧ ∀ z, valueAt f x z → z = y := and_right[graph]
  phave inj : ∀ x y b, x ∈ h → y ∈ h → valueAt f x b → valueAt f y b → x = y
  · pintro x y b hx hy hxb hyb
    pexact collapseRecursion_injective(h, f)[hf, ext](x)[hx](y, b)[hy, hxb, hyb]
  phave membershipIff : ∀ x y a b, x ∈ h → y ∈ h →
      valueAt f x a → valueAt f y b → (x ∈ y ↔ a ∈ b) :=
      collapseRecursion_mem_iff(h, f)[hf, ext]
  phave members : ∀ x a, x ∈ h → valueAt f x a →
      ∀ b, b ∈ a ↔ ∃ y, y ∈ h ∧ y ∈ x ∧ valueAt f y b := and_right[and_right[and_right[hf]]]
  phave levelImages : ∀ i a u v, i ∈ h → a ∈ h → constructibleLevel i a →
      valueAt f i u → valueAt f a v → collapsedLevel(h, f, u, v)
  · pintro i a u v hi ha lev fi fa
    pexact ⟨i, a, hi, ha, lev, fi, fa⟩
  phave stageTotal : ∀ j, j ∈ d → ∃ b, collapsedLevel(h, f, j, b) ∧
      ∀ v, collapsedLevel(h, f, j, v) → v = b
  · pintro j hj
    pcases and_left[indices(j), hj] with ⟨i, hi, oi, fij⟩
    pcases levels(i)[hi, oi] with ⟨a, ha, levelA⟩
    pcases total(a)[ha] with ⟨b, fab, unique⟩
    pexists b
    pconstructor
    · pexact levelImages(i, a, j, b)[hi, ha, levelA, fij, fab]
    · pintro v ⟨t, c, th, ch, levelC, ftj, fcv⟩
      prw [inj(t, i, j)[th, hi, ftj, fij]] at levelC
      prw [constructibleLevel_unique(i, c, a)[levelC, levelA]] at fcv
      pexact unique(v)[fcv]
  phave zero : ∀ j b, j ∈ d → collapsedLevel(h, f, j, b) → empty j → empty b
  · pintro j b hj ⟨i, a, ih, ah, lev, fij, fab⟩ empty
    phave emptyI : empty i :=
        and_right[collapseRecursion_empty_iff(h, f, i, j)[hf, seed, ih, and_left[lev], fij], empty]
    prw [constructibleLevel_zero_value(i, a)[emptyI, lev]] at fab
    psubst valueAt_unique(f, h, i, b, j)[graph, ih, fab, fij]
    pexact empty
  phave next : ∀ j k u v, j ∈ d → k ∈ d → collapsedLevel(h, f, j, u) →
      collapsedLevel(h, f, k, v) → successor j k → definablePowerset u v
  · pintro j k u v hj hk ⟨i, a, ih, ah, levelA, fij, fau⟩ ⟨t, b, th, bh, levelB, ftk, fbv⟩ step
    pcases successor_exists(i) with ⟨s, nextS⟩
    phave sh : s ∈ h := succClosed(i, s)[ih, and_left[levelA], nextS]
    pcases total(s)[sh] with ⟨q, fsq, _⟩
    phave imageStep : successor j q :=
        collapseRecursion_successor(h, f, i, s, j, q)[hf, ih, sh, nextS, fij, fsq]
    prw [successor_unique(j, q, k)[imageStep, step]] at fsq
    prw [inj(s, t, k)[sh, th, fsq, ftk]] at nextS
    phave power : definablePowerset a b :=
        definablePowerset_of_successor_levels(i, t, a, b)[nextS, levelA, levelB]
    pexact powerTransfer(a, b, u, v)[ah, bh, power, fau, fbv]
  phave unions : ∀ j b, j ∈ d → collapsedLevel(h, f, j, b) → limitOrdinal j →
      ∀ y, y ∈ b ↔ ∃ k v, k ∈ j ∧ collapsedLevel(h, f, k, v) ∧ y ∈ v
  · pintro j b hj ⟨i, a, ih, ah, levelA, fij, fab⟩ limitJ
    phave oi : ordinal i := and_left[levelA]
    phave limitI : limitOrdinal i
    · pconstructor
      · pexact oi
      · pconstructor
        · pcontradiction
          pintro noMember
          phave emptyI : empty i
          · pintro t ti
            pexact noMember[⟨t, ti⟩]
          phave emptyJ : empty j :=
              and_left[collapseRecursion_empty_iff(h, f, i, j)[hf, seed, ih, oi, fij], emptyI]
          pexact empty_not_limitOrdinal(j)[emptyJ, limitJ]
        · pintro ⟨s, step⟩
          phave sh : s ∈ h := predClosed(i, s)[ih, oi, step]
          pcases total(s)[sh] with ⟨k, fsk, _⟩
          phave imageStep : successor k j :=
              collapseRecursion_successor(h, f, s, i, k, j)[hf, sh, ih, step, fsk, fij]
          pexact successor_not_limitOrdinal(k, j)[imageStep, limitJ]
    phave preimages := members(a, b)[ah, fab]
    pintro y
    pconstructor
    · pintro hy
      pcases and_left[preimages(y), hy] with ⟨x, xh, xa, fxy⟩
      pcases covers(x)[xh] with ⟨t, c, th, ch, rank, levelC, xc⟩
      phave ti : t ∈ i := constructibleRank_mem_of_mem_limit_level(..)[rank, limitI, levelA, xa]
      pcases total(t)[th] with ⟨k, ftk, _⟩
      pcases total(c)[ch] with ⟨v, fcv, _⟩
      phave kj : k ∈ j := and_right[members(i, j)[ih, fij](k), ⟨t, th, ti, ftk⟩]
      phave yv : y ∈ v := and_right[members(c, v)[ch, fcv](y), ⟨x, xh, xc, fxy⟩]
      pexact ⟨k, v, kj, levelImages(t, c, k, v)[th, ch, levelC, ftk, fcv], yv⟩
    · pintro ⟨k, v, kj, ⟨t, c, th, ch, levelC, ftk, fcv⟩, yv⟩
      phave ti : t ∈ i := and_right[membershipIff(t, i, k, j)[th, ih, ftk, fij], kj]
      pcases and_left[members(c, v)[ch, fcv](y), yv] with ⟨x, xh, xc, fxy⟩
      phave included : ∀ q, q ∈ c → q ∈ a :=
          and_right[constructibleLevel_transitive_mono(i)[oi](a)[levelA]](t, c)[ti, levelC]
      pexact and_right[preimages(y), ⟨x, xh, included(x)[xc], fxy⟩]
  phave unionAll : ∀ y, y ∈ m ↔ ∃ j b, j ∈ d ∧ collapsedLevel(h, f, j, b) ∧ y ∈ b
  · pintro y
    pconstructor
    · pintro ym
      pcases and_left[range(y), ym] with ⟨x, xh, fxy⟩
      pcases covers(x)[xh] with ⟨i, a, ih, ah, _, levelA, xa⟩
      pcases total(i)[ih] with ⟨j, fij, _⟩
      pcases total(a)[ah] with ⟨b, fab, _⟩
      phave jd : j ∈ d := and_right[indices(j), ⟨i, ih, and_left[levelA], fij⟩]
      phave yb : y ∈ b := and_right[members(a, b)[ah, fab](y), ⟨x, xh, xa, fxy⟩]
      pexact ⟨j, b, jd, levelImages(i, a, j, b)[ih, ah, levelA, fij, fab], yb⟩
    · pintro ⟨j, b, jd, ⟨i, a, ih, ah, levelA, fij, fab⟩, yb⟩
      pcases and_left[members(a, b)[ah, fab](y), yb] with ⟨z, zh, _, fzy⟩
      pexact and_right[range(y), ⟨z, zh, fzy⟩]
  pcases (constructibleLevel_of_stage_relation (fun j b => collapsedLevel(h, f, j, b)))(d, m)[
      dLimit, stageTotal, zero, next, unions, unionAll] with ⟨levelD, _⟩
  pexact ⟨d, levelD, dm⟩

end ZF

end FOL

end
