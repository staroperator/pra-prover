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
  ∃ e p m n r, orderedPair e p c ∧ finiteOrdinal e ∧ finiteOrdinal m ∧
    assignment a m p ∧ successor m n ∧ formulaExtension a n e r ∧
    ∀ x, x ∈ b ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r

end SetTheory

namespace ZF

open SetTheory

/-- Decoding the pair fixes the formula and assignment, then satisfaction fixes the subset. -/
fol_theorem describesSubset_unique : ZF ⊢ ∀ a c b d,
    describesSubset(a, c, b) → describesSubset(a, c, d) → b = d := by
  pintro a c b d hb hd
  pcases hb with ⟨e, p, m, n, r, pairB, _, _, assignB, succB, truthB, sectionB⟩
  pcases hd with ⟨f, q, k, l, s, pairD, _, _, assignD, succD, truthD, sectionD⟩
  pcases orderedPair_inj(e, p, f, q, c)[pairB, pairD] with ⟨sameCode, sameParams⟩
  prw [← sameParams] at assignD
  phave sameLength : m = k := assignment_length_unique(a, p, m, k)[assignB, assignD]
  prw [← sameLength] at succD
  prw [← sameCode] at truthD
  prw [← sameParams] at sectionD
  pexact definableSection_unique(a, m, p, e, b, d)[⟨n, r, succB, truthB, sectionB⟩,
      ⟨l, s, succD, truthD, sectionD⟩]

/-- Every subset in the definable powerset has a description in the indicated product. -/
fol_theorem exists_description_of_mem_definablePowerset : ZF ⊢ ∀ a d w t c b,
    definablePowerset a d → omega(w) → finiteAssignmentSet(a, t) →
    cartesianProduct(w, t, c) → b ∈ d → ∃ v, v ∈ c ∧ describesSubset(a, v, b) := by
  pintro a d w t c b definable numbers assignments product hb
  pcases and_left[definable(b), hb] with ⟨m, p, n, e, r, hm, hp, succ, he, truth, membership⟩
  pcases orderedPair_exists(e, p) with ⟨v, pair⟩
  pexists v
  pconstructor
  · pexact and_right[product(v), ⟨e, p, and_right[numbers(e), he], and_right[assignments(p), ⟨m,
        hm, hp⟩], pair⟩]
  · pexact ⟨e, p, m, n, r, pair, he, hm, hp, succ, truth, membership⟩

end ZF

namespace ZFC

open SetTheory

/-- The definable powerset injects into the product of ω and the finite assignments. -/
fol_theorem injectsInto_description_product : ZFC ⊢ ∀ a d w t c,
    definablePowerset a d → omega(w) → finiteAssignmentSet(a, t) →
    cartesianProduct(w, t, c) → injectsInto(d, c) := by
  pintro a d w t c definable numbers assignments product
  phave collection : ∃ f, functionOn f d ∧ ∀ b v,
      b ∈ d → valueAt f b v → v ∈ c ∧ describesSubset(a, v, b)
  · papply (ZFC.exists_choice_graph (fun b v => describesSubset(a, v, b)))(d, c)
    pintro b hb
    pexact ZF.exists_description_of_mem_definablePowerset(a, d, w, t, c, b)[definable,
        numbers, assignments, product, hb]
  pcases collection with ⟨f, hf, valid⟩
  pexists f
  pconstructor
  · pexact hf
  pconstructor
  · pintro b v hb read
    pexact and_left[valid(b, v)[hb, read]]
  · pintro b z v hb hz readB readZ
    pexact ZF.describesSubset_unique(a, v, b, z)[and_right[valid(b, v)[hb, readB]],
        and_right[valid(z, v)[hz, readZ]]]

/-- A successor level injects into the corresponding product for the preceding level. -/
fol_theorem successor_level_injectsInto_description_product : ZFC ⊢ ∀ i j a b w,
    successor i j → constructibleLevel i a → constructibleLevel j b → omega(w) →
    ∃ t c, finiteAssignmentSet(a, t) ∧ cartesianProduct(w, t, c) ∧ injectsInto(b, c) := by
  pintro i j a b w succ earlier later numbers
  pcases ZF.exists_finiteAssignmentSet(a) with ⟨t, assignments⟩
  pcases ZF.exists_cartesianProduct(w, t) with ⟨c, product⟩
  phave definable := ZF.definablePowerset_of_successor_levels(i, j, a, b)[succ, earlier, later]
  pexact ⟨t, c, assignments, product,
      injectsInto_description_product(a, b, w, t, c)[definable, numbers, assignments, product]⟩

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
    limitOrdinal i → constructibleLevel i b → cartesianProduct(i, k, c) →
    (∀ j a, j ∈ i → constructibleLevel j a → injectsInto(a, k)) →
    injectsInto(b, c) := by
  pintro i b k c limit level product smaller
  papply (indexed_union_injectsInto_product (fun j a => (constructibleLevel j a)))(i, b, k, c)
  · pintro j hj
    pexact ZF.exists_unique_level(j)[ZF.ordinal_of_mem(i, j)[and_left[limit], hj]]
  · pexact ZF.mem_limit_level_iff(i, b)[limit, level]
  · pexact product
  · pexact smaller

/-- Bounds for finite descriptions and indexed products give the level bound by induction. -/
fol_theorem level_injectsInto_of_product_bounds : ZFC ⊢ ∀ w k,
    omega(w) →
    (∀ a t c, injectsInto(a, k) → finiteAssignmentSet(a, t) →
      cartesianProduct(w, t, c) → injectsInto(c, k)) →
    (∀ i c, injectsInto(i, k) → cartesianProduct(i, k, c) → injectsInto(c, k)) →
    ∀ i, ordinal i → injectsInto(i, k) →
      ∀ a, constructibleLevel i a → injectsInto(a, k) := by
  pintro w k numbers descriptions indexed i oi
  pinduction i using ZF.ordinal_induction_cases
  · pintro e empty index a level
    psubst ZF.constructibleLevel_zero_value(e, a)[empty, level]
    pexact index
  · pintro j i ord succ before index a level
    phave into : injectsInto(j, k)
    · papply ZF.injectsInto_trans(j, i, k)
      · papply ZF.injectsInto_of_subset(j, i)
        pintro x hx
        pexact and_right[succ(x), or_left[hx]]
      · pexact index
    phave bounds : ∀ b, constructibleLevel j b → injectsInto(b, k) := before[into]
    pcases ZF.exists_level(j)[ord] with ⟨b, previous⟩
    pcases successor_level_injectsInto_description_product(..)[succ, previous, level, numbers]
        with ⟨t, c, assignments, product, toCodes⟩
    pexact ZF.injectsInto_trans(a, c, k)[toCodes,
        descriptions(b, t, c)[bounds(b)[previous], assignments, product]]
  · pintro i limit before index a level
    pcases ZF.exists_cartesianProduct(i, k) with ⟨c, product⟩
    papply ZF.injectsInto_trans(a, c, k)
    · papply limit_level_injectsInto_product(i, a, k, c)[limit, level, product]
      pintro j b hj hb
      phave smaller : injectsInto(j, k)
      · papply ZF.injectsInto_trans(j, i, k)
        · papply ZF.injectsInto_of_subset(j, i)
          pintro x hx
          pexact ZF.mem_of_mem_of_ordinal(i, j, x)[and_left[limit], hj, hx]
        · pexact index
      pexact before(j)[hj, smaller](b)[hb]
    · pexact indexed(i, c)[index, product]
  · pexact oi

/-- A set with a pairing injection bounds each level whose index injects into it. -/
fol_theorem level_injectsInto_of_square : ZFC ⊢ ∀ w k q,
    omega(w) → injectsInto(w, k) → cartesianProduct(k, k, q) → injectsInto(q, k) →
    ∀ i, ordinal i → injectsInto(i, k) →
      ∀ a, constructibleLevel i a → injectsInto(a, k) := by
  pintro w k q numbers wInto square qInto
  papply level_injectsInto_of_product_bounds(w, k)[numbers]
  · pintro a t c aInto assignments product
    papply ZF.injectsInto_trans(c, q, k)
    · papply ZF.cartesianProduct_injectsInto(w, t, k, k, c, q)[product, square, wInto]
      pexact finiteAssignmentSet_injectsInto_of_square(a, t, w, k, q)[assignments, numbers,
          wInto, aInto, square, qInto]
    · pexact qInto
  · pintro i c iInto product
    papply ZF.injectsInto_trans(c, q, k)
    · papply ZF.cartesianProduct_injectsInto(i, k, k, k, c, q)[product, square, iInto]
      papply ZF.injectsInto_of_subset(k, k)
      pintro x hx
      pexact hx
    · pexact qInto

/-- A constructible level is bounded by any infinite cardinal that bounds its index. -/
fol_theorem level_injectsInto_of_infinite_cardinal : ZFC ⊢ ∀ i a k,
    ordinal i → constructibleLevel i a → cardinal(k) → infinite(k) →
    injectsInto(i, k) → injectsInto(a, k) := by
  pintro i a k oi level ck inf bound
  pcases ZF.exists_omega with ⟨w, hw⟩
  pcases ZF.exists_cartesianProduct(k, k) with ⟨q, product⟩
  phave levels : ∀ j, ordinal j → injectsInto(j, k) →
      ∀ b, constructibleLevel j b → injectsInto(b, k)
  · papply level_injectsInto_of_square(w, k, q)[hw]
    · papply ZF.injectsInto_of_subset(w, k)
      pexact ZF.omega_subset_of_infinite_ordinal(w, k)[hw, and_left[ck], inf]
    · pexact product
    · pexact ZF.infinite_cardinal_square_injectsInto(k, q)[ck, inf, product]
  pexact levels(i)[oi, bound](a)[level]

/-- A constructible level with an infinite index injects into that index. -/
fol_theorem level_injectsInto_infinite_index : ZFC ⊢ ∀ i a,
    ordinal i → infinite(i) → constructibleLevel i a → injectsInto(a, i) := by
  pintro i a oi inf level
  pcases ZF.exists_cardinal_equinumerous_of_ordinal(i)[⟨i, oi, ZF.equinumerous_refl(i)⟩]
      with ⟨k, ck, ki⟩
  phave ik : equinumerous(i, k) := ZF.equinumerous_symm(k, i)[ki]
  papply ZF.injectsInto_trans(a, k, i)
  · pexact level_injectsInto_of_infinite_cardinal(i, a, k)[oi, level, ck,
        ZF.infinite_of_equinumerous(i, k)[inf, ik], ZF.injectsInto_of_equinumerous(i, k)[ik]]
  · pexact ZF.injectsInto_of_equinumerous(k, i)[ki]

end ZFC

end FOL

end
