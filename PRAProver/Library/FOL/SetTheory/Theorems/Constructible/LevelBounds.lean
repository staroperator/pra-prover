module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Hierarchy
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Cardinal

/-!
# Cardinal bounds on constructible levels

This module bounds the cardinality of every constructible level `L_i` at an infinite ordinal `i`
in ZFC. At successor stages, each definable subset of `L_j` is determined by a formula code in `ω`
and a finite parameter assignment over `L_j`; at limit stages, `L_i` is the union of the earlier
levels; and transfinite induction with infinite cardinal square bounds embeds `L_i` into `i`.
-/

pra

/-!
## Descriptions of definable subsets
- `SetTheory.describesSubset` pairs a formula code with a parameter assignment defining a subset.
- `ZF.describesSubset_unique` and `ZF.exists_description_of_mem_definablePowerset` show that every
  member of `Def(a)` has a description in `ω × a^{<ω}` that determines the subset uniquely.
- `ZFC.injectsInto_description_product` and `ZFC.successor_level_injectsInto_description_product`
  embed `Def(a)` and successor levels into `ω × a^{<ω}`.
-/

namespace FOL

namespace SetTheory

/-- The description c pairs a formula code with a parameter assignment for b over a. -/
fol_def describesSubset over SetTheory : formula of 3 := fun a c b =>
  ∃ e p m n r, (orderedPair e p c) ∧ (finiteOrdinal e) ∧ (finiteOrdinal m) ∧
    (assignment a m p) ∧ (successor m n) ∧ (formulaExtension a n e r) ∧
    ∀ x, x ∈ b ↔ x ∈ a ∧ ∃ s, (prependAssignment p x s) ∧ s ∈ r

end SetTheory

namespace ZF

open SetTheory

/-- Decoding the pair fixes the formula and assignment, then satisfaction fixes the subset. -/
fol_theorem describesSubset_unique : ZF ⊢ ∀ a c b d,
    describesSubset(a, c, b) → describesSubset(a, c, d) → b = d := by
  pintro a c b d hb hd
  pcases hb with ⟨e, p, m, n, r, pairB, _, _, assignB, succB, truthB, sectionB⟩
  pcases hd with ⟨f, q, k, l, s, pairD, _, _, assignD, succD, truthD, sectionD⟩
  phave coords : e = f ∧ p = q
  · papply orderedPair_inj[e, p, f, q, c]
    · pexact pairB
    · pexact pairD
  pcases coords with ⟨sameCode, sameParams⟩
  phave sameLength : m = k
  · papply assignment_length_unique[a, p, m, k]
    · pexact assignB
    · psubst sameParams
      pexact assignD
  papply definableSection_unique[a, m, p, e, b, d]
  · pexists n
    pexists r
    pconstructor
    · pexact succB
    · pconstructor
      · pexact truthB
      · pexact sectionB
  · pexists l
    pexists s
    pconstructor
    · psubst sameLength
      pexact succD
    · pconstructor
      · psubst sameCode
        pexact truthD
      · psubst sameParams
        pexact sectionD

/-- Every subset in the definable powerset has a description in the indicated product. -/
fol_theorem exists_description_of_mem_definablePowerset : ZF ⊢ ∀ a d w t c b,
    (definablePowerset a d) → omega(w) → finiteAssignmentSet(a, t) →
    cartesianProduct(w, t, c) → b ∈ d → ∃ v, v ∈ c ∧ describesSubset(a, v, b) := by
  pintro a d w t c b definable numbers assignments product hb
  phave hasParameters : (definableSubset a b)
  · papply definable[b]
    pexact hb
  pcases hasParameters with ⟨m, p, n, e, r, hm, hp, succ, he, truth, membership⟩
  pcases orderedPair_exists[e, p] with ⟨v, pair⟩
  pexists v
  pconstructor
  · papply product[v]
    pexists e
    pexists p
    pconstructor
    · papply numbers[e]
      pexact he
    · pconstructor
      · papply assignments[p]
        pexists m
        pconstructor
        · pexact hm
        · pexact hp
      · pexact pair
  · pexists e
    pexists p
    pexists m
    pexists n
    pexists r
    pconstructor
    · pexact pair
    · pconstructor
      · pexact he
      · pconstructor
        · pexact hm
        · pconstructor
          · pexact hp
          · pconstructor
            · pexact succ
            · pconstructor
              · pexact truth
              · pexact membership

end ZF

namespace ZFC

open SetTheory

/-- The definable powerset injects into the product of ω and the finite assignments. -/
fol_theorem injectsInto_description_product : ZFC ⊢ ∀ a d w t c,
    (definablePowerset a d) → omega(w) → finiteAssignmentSet(a, t) →
    cartesianProduct(w, t, c) → injectsInto(d, c) := by
  pintro a d w t c definable numbers assignments product
  phave collection : ∃ f, (functionOn f d) ∧ ∀ b v,
      b ∈ d → (valueAt f b v) → v ∈ c ∧ describesSubset(a, v, b)
  · papply (ZFC.exists_choice_graph (fun b v => describesSubset(a, v, b)))[d, c]
    pintro b hb
    papply ZF.exists_description_of_mem_definablePowerset[a, d, w, t, c, b]
    · pexact definable
    · pexact numbers
    · pexact assignments
    · pexact product
    · pexact hb
  pcases collection with ⟨f, hf, valid⟩
  pexists f
  pconstructor
  · pexact hf
  · pconstructor
    · pintro b v hb read
      phave info : v ∈ c ∧ describesSubset(a, v, b)
      · papply valid[b, v]
        · pexact hb
        · pexact read
      pcases info with ⟨inCodes, _⟩
      pexact inCodes
    · pintro b z v hb hz readB readZ
      phave infoB : v ∈ c ∧ describesSubset(a, v, b)
      · papply valid[b, v]
        · pexact hb
        · pexact readB
      phave infoZ : v ∈ c ∧ describesSubset(a, v, z)
      · papply valid[z, v]
        · pexact hz
        · pexact readZ
      pcases infoB with ⟨_, describesB⟩
      pcases infoZ with ⟨_, describesZ⟩
      papply ZF.describesSubset_unique[a, v, b, z]
      · pexact describesB
      · pexact describesZ

/-- A successor level injects into the corresponding product for the preceding level. -/
fol_theorem successor_level_injectsInto_description_product : ZFC ⊢ ∀ i j a b w,
    (successor i j) → (constructibleLevel i a) → (constructibleLevel j b) → omega(w) →
    ∃ t c, finiteAssignmentSet(a, t) ∧ cartesianProduct(w, t, c) ∧ injectsInto(b, c) := by
  pintro i j a b w succ earlier later numbers
  pcases ZF.exists_finiteAssignmentSet[a] with ⟨t, assignments⟩
  pcases ZF.exists_cartesianProduct[w, t] with ⟨c, product⟩
  pexists t
  pexists c
  pconstructor
  · pexact assignments
  · pconstructor
    · pexact product
    · papply injectsInto_description_product[a, b, w, t, c]
      · papply ZF.definablePowerset_of_successor_levels[i, j, a, b]
        · pexact succ
        · pexact earlier
        · pexact later
      · pexact numbers
      · pexact assignments
      · pexact product

/-!
## Transfinite induction on level sizes
- `ZFC.limit_level_injectsInto_product` bounds a limit level `L_i` by `i × k` from bounds on
  earlier levels.
- `ZFC.level_injectsInto_of_infinite_cardinal` bounds `L_i` by any infinite cardinal `k` into
  which `i` injects.
- `ZFC.level_injectsInto_infinite_index` proves that `L_i` injects into `i` for every infinite
  ordinal `i`.
-/

/-- If every earlier level injects into k, the limit level injects into i × k. -/
fol_theorem limit_level_injectsInto_product : ZFC ⊢ ∀ i b k c,
    (limitOrdinal i) → (constructibleLevel i b) → cartesianProduct(i, k, c) →
    (∀ j a, j ∈ i → (constructibleLevel j a) → injectsInto(a, k)) →
    injectsInto(b, c) := by
  pintro i b k c limit level product smaller
  papply (indexed_union_injectsInto_product (fun j a => (constructibleLevel j a)))[i, b, k, c]
  · pintro j hj
    papply ZF.exists_unique_level[j]
    papply ZF.ordinal_of_mem[i, j]
    · pcases limit with ⟨ord, _, _⟩
      pexact ord
    · pexact hj
  · papply ZF.mem_limit_level_iff[i, b]
    · pexact limit
    · pexact level
  · pexact product
  · pexact smaller

/-- Bounds for finite descriptions and indexed products give the level bound by induction. -/
fol_theorem level_injectsInto_of_product_bounds : ZFC ⊢ ∀ w k,
    omega(w) →
    (∀ a t c, injectsInto(a, k) → finiteAssignmentSet(a, t) →
      cartesianProduct(w, t, c) → injectsInto(c, k)) →
    (∀ i c, injectsInto(i, k) → cartesianProduct(i, k, c) → injectsInto(c, k)) →
    ∀ i, (ordinal i) → injectsInto(i, k) →
      ∀ a, (constructibleLevel i a) → injectsInto(a, k) := by
  pintro w k numbers descriptions indexed
  papply (ZF.ordinal_induction_cases (fun i => injectsInto(i, k) →
    ∀ a, (constructibleLevel i a) → injectsInto(a, k)))
  · pintro e empty index a level
    phave same : a = e
    · papply ZF.constructibleLevel_zero_value[e, a]
      · pexact empty
      · pexact level
    psubst same
    pexact index
  · pintro j i ord succ before index a level
    phave into : injectsInto(j, k)
    · papply ZF.injectsInto_trans[j, i, k]
      · papply ZF.injectsInto_of_subset[j, i]
        pintro x hx
        papply succ[x]
        pleft
        pexact hx
      · pexact index
    phave bounds : ∀ b, (constructibleLevel j b) → injectsInto(b, k)
    · papply before
      pexact into
    phave existsPrevious : ∃ b, (constructibleLevel j b)
    · papply ZF.exists_level[j]
      pexact ord
    pcases existsPrevious with ⟨b, previous⟩
    phave codes : ∃ t c,
        finiteAssignmentSet(b, t) ∧ cartesianProduct(w, t, c) ∧ injectsInto(a, c)
    · papply successor_level_injectsInto_description_product[j, i, b, a, w]
      · pexact succ
      · pexact previous
      · pexact level
      · pexact numbers
    pcases codes with ⟨t, c, assignments, product, toCodes⟩
    papply ZF.injectsInto_trans[a, c, k]
    · pexact toCodes
    · papply descriptions[b, t, c]
      · papply bounds[b]
        pexact previous
      · pexact assignments
      · pexact product
  · pintro i limit before index a level
    pcases ZF.exists_cartesianProduct[i, k] with ⟨c, product⟩
    papply ZF.injectsInto_trans[a, c, k]
    · papply limit_level_injectsInto_product[i, a, k, c]
      · pexact limit
      · pexact level
      · pexact product
      · pintro j b hj hb
        phave smaller : injectsInto(j, k)
        · papply ZF.injectsInto_trans[j, i, k]
          · papply ZF.injectsInto_of_subset[j, i]
            pintro x hx
            papply ZF.mem_of_mem_of_ordinal[i, j, x]
            · pcases limit with ⟨ord, _, _⟩
              pexact ord
            · pexact hj
            · pexact hx
          · pexact index
        phave bounds : injectsInto(j, k) → ∀ b, (constructibleLevel j b) → injectsInto(b, k)
        · papply before[j]
          pexact hj
        phave levels : ∀ b, (constructibleLevel j b) → injectsInto(b, k)
        · papply bounds
          pexact smaller
        papply levels[b]
        pexact hb
    · papply indexed[i, c]
      · pexact index
      · pexact product

/-- A set with a pairing injection bounds each level whose index injects into it. -/
fol_theorem level_injectsInto_of_square : ZFC ⊢ ∀ w k q,
    omega(w) → injectsInto(w, k) → cartesianProduct(k, k, q) → injectsInto(q, k) →
    ∀ i, (ordinal i) → injectsInto(i, k) →
      ∀ a, (constructibleLevel i a) → injectsInto(a, k) := by
  pintro w k q numbers wInto square qInto
  papply level_injectsInto_of_product_bounds[w, k]
  · pexact numbers
  · pintro a t c aInto assignments product
    papply ZF.injectsInto_trans[c, q, k]
    · papply cartesianProduct_injectsInto[w, t, k, k, c, q]
      · pexact product
      · pexact square
      · pexact wInto
      · papply finiteAssignmentSet_injectsInto_of_square[a, t, w, k, q]
        · pexact assignments
        · pexact numbers
        · pexact wInto
        · pexact aInto
        · pexact square
        · pexact qInto
    · pexact qInto
  · pintro i c iInto product
    papply ZF.injectsInto_trans[c, q, k]
    · papply cartesianProduct_injectsInto[i, k, k, k, c, q]
      · pexact product
      · pexact square
      · pexact iInto
      · papply ZF.injectsInto_of_subset[k, k]
        pintro x hx
        pexact hx
    · pexact qInto

/-- A constructible level is bounded by any infinite cardinal that bounds its index. -/
fol_theorem level_injectsInto_of_infinite_cardinal : ZFC ⊢ ∀ i a k,
    (ordinal i) → (constructibleLevel i a) → cardinal(k) → infinite(k) →
    injectsInto(i, k) → injectsInto(a, k) := by
  pintro i a k oi level ck inf bound
  phave ok : (ordinal k)
  · pcases ck with ⟨ord, _⟩
    pexact ord
  pcases ZF.exists_omega with ⟨w, hw⟩
  pcases ZF.exists_cartesianProduct[k, k] with ⟨q, product⟩
  phave levels : ∀ j, (ordinal j) → injectsInto(j, k) →
      ∀ b, (constructibleLevel j b) → injectsInto(b, k)
  · papply level_injectsInto_of_square[w, k, q]
    · pexact hw
    · papply ZF.injectsInto_of_subset[w, k]
      papply ZF.omega_subset_of_infinite_ordinal[w, k]
      · pexact hw
      · pexact ok
      · pexact inf
    · pexact product
    · papply infinite_cardinal_square_injectsInto[k, q]
      · pexact ck
      · pexact inf
      · pexact product
  phave result : ∀ b, (constructibleLevel i b) → injectsInto(b, k)
  · papply levels[i]
    · pexact oi
    · pexact bound
  papply result[a]
  pexact level

/-- A constructible level with an infinite index injects into that index. -/
fol_theorem level_injectsInto_infinite_index : ZFC ⊢ ∀ i a,
    (ordinal i) → infinite(i) → (constructibleLevel i a) → injectsInto(a, i) := by
  pintro i a oi inf level
  phave representative : ∃ k, cardinal(k) ∧ equinumerous(k, i)
  · papply ZF.exists_cardinal_equinumerous_of_ordinal[i]
    pexists i
    pconstructor
    · pexact oi
    · pexact ZF.equinumerous_refl[i]
  pcases representative with ⟨k, ck, ki⟩
  phave ik : equinumerous(i, k)
  · papply ZF.equinumerous_symm[k, i]
    pexact ki
  papply ZF.injectsInto_trans[a, k, i]
  · papply level_injectsInto_of_infinite_cardinal[i, a, k]
    · pexact oi
    · pexact level
    · pexact ck
    · papply ZF.infinite_of_equinumerous[i, k]
      · pexact inf
      · pexact ik
    · papply ZF.injectsInto_of_equinumerous[i, k]
      pexact ik
  · papply ZF.injectsInto_of_equinumerous[k, i]
    pexact ki

end ZFC

end FOL

end
