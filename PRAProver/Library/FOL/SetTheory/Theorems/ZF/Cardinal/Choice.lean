module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Enumeration
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega

/-!
# Cardinals under the axiom of choice in ZF

The theorems of this module are proved in `ZF`. Those that need the axiom of choice take the
sentence `AC` as a hypothesis, placed after the universal quantifiers of the statement.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Selectors, choice graphs, and ordinal enumerations
- `exists_subsetChoiceFunction` constructs a selector on the nonempty subsets of any set.
- `exists_choice_graph` selects a value in a target set for every input of a total relation.
- `exists_ordinal_equinumerous` places every set in bijection with an ordinal.
- `exists_cardinal_equinumerous` places every set in bijection with an initial ordinal.
-/

/-- Choice on the family of nonempty subsets of a supplies a selector on a. -/
fol_theorem exists_subsetChoiceFunction : ZF ⊢ ∀ a, AC → ∃ f, subsetChoiceFunction(a, f) := by
  pintro a choice
  pcases ZF.powerSet(a) with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))(p) with ⟨s, hs⟩
  phave choices : ∃ f, choiceFunction(s, f)
  · papply choice(s)
    pintro r hr
    pexact and_right[and_left[hs(r), hr]]
  pcases choices with ⟨f, graph, choices⟩
  pexists f
  pintro r ⟨inhabited, included⟩
  phave hr : r ∈ s := and_right[hs(r), ⟨and_right[power(r), included], inhabited⟩]
  pcases choices(r)[hr] with ⟨x, value, member⟩
  pexists x
  pconstructor
  · pexact value
  pconstructor
  · pexact member
  · pintro y hy
    pexact valueAt_unique(f, s, r, y, x)[graph, hr, hy, value]

/-- Choice gives a function that selects a value of a total relation with values in a set. -/
fol_theorem exists_choice_graph (P : formula of 2) : ZF ⊢ ∀ d c, AC →
    (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c choice total
  pcases exists_subsetChoiceFunction(c)[choice] with ⟨g, hg⟩
  phave collection : ∃ f, functionOn f d ∧ ∀ b v,
      valueAt f b v ↔ (∃ s,
        (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
        valueAt g s v ∧ v ∈ s) ∧ b ∈ d
  · papply (functionGraph_exists (fun b v => ∃ s,
      (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
      valueAt g s v ∧ v ∈ s))(d)
    pintro b hb
    pcases (ZF.separate (fun z u => P(b, u)))(c) with ⟨s, hs⟩
    phave inhabited : nonempty(s) ∧ subset s c
    · pconstructor
      · pcases total(b)[hb] with ⟨v, hv⟩
        pexact ⟨v, and_right[hs(v), hv]⟩
      · pintro v hv
        pexact and_left[and_left[hs(v), hv]]
    pcases hg(s)[inhabited] with ⟨v, value, member, unique⟩
    pexists v
    pconstructor
    · pexact ⟨s, hs, value, member⟩
    · pintro u ⟨r, hr, read, _⟩
      phave same : s = r
      · papply ZF.extensionality(s, r)
        pintro q
        pconstructor
        · pintro hq
          pexact and_right[hr(q), and_left[hs(q), hq]]
        · pintro hq
          pexact and_right[hs(q), and_left[hr(q), hq]]
      papply unique(u)
      psubst same
      pexact read
  pcases collection with ⟨f, hf, graph⟩
  pexists f
  pconstructor
  · pexact hf
  · pintro b v hb value
    pcases and_left[and_left[graph(b, v), value]] with ⟨s, hs, _, member⟩
    pexact and_left[hs(v), member]

/-- Under choice, every set is in bijection with an ordinal. -/
fol_theorem exists_ordinal_equinumerous : ZF ⊢ ∀ a, AC →
    ∃ d, ordinal d ∧ equinumerous(d, a) := by
  pintro a choice
  pcases exists_subsetChoiceFunction(a)[choice] with ⟨f, select⟩
  pexact exists_ordinal_equinumerous_of_subsetChoiceFunction(a, f)[select]

/-- Under choice, every set is in bijection with an initial ordinal. -/
fol_theorem exists_cardinal_equinumerous : ZF ⊢ ∀ a, AC →
    ∃ k, cardinal(k) ∧ equinumerous(k, a) := by
  pintro a choice
  pexact exists_cardinal_equinumerous_of_ordinal(a)[exists_ordinal_equinumerous(a)[choice]]

/-!
## Products
- `cartesianProduct_injectsInto` combines injections on both factors of a Cartesian product.
  It does not use choice.
-/

/-- Two injections give an injection between the corresponding Cartesian products. -/
fol_theorem cartesianProduct_injectsInto : ZF ⊢ ∀ a b c d p q,
    cartesianProduct(a, b, p) → cartesianProduct(c, d, q) →
    injectsInto(a, c) → injectsInto(b, d) → injectsInto(p, q) := by
  pintro a b c d p q product target ⟨f, ⟨_, fTotal⟩, fInto, fDistinct⟩
  pintro ⟨g, ⟨_, gTotal⟩, gInto, gDistinct⟩
  papply (injectsInto_of_relation (fun u v =>
    ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair x y u ∧
      valueAt f x z ∧ valueAt g y w ∧ orderedPair z w v))(p, q)
  · pintro u hu
    pcases and_left[product(u), hu] with ⟨x, y, hx, hy, pair⟩
    pcases fTotal(x)[hx] with ⟨z, hz, onlyZ⟩
    pcases gTotal(y)[hy] with ⟨w, hw, onlyW⟩
    pcases orderedPair_exists(z, w) with ⟨v, encoded⟩
    pexists v
    pconstructor
    · pexact and_right[target(v), ⟨z, w, fInto(x, z)[hx, hz], gInto(y, w)[hy, hw], encoded⟩]
    pconstructor
    · pexact ⟨x, y, z, w, hx, hy, pair, hz, hw, encoded⟩
    · pintro t ⟨s, r, l, m, _, _, pairT, fs, gr, encodedT⟩
      pcases orderedPair_inj(x, y, s, r, u)[pair, pairT] with ⟨xs, yr⟩
      prw [← xs] at fs
      prw [← yr] at gr
      phave lz : l = z := onlyZ(l)[fs]
      phave mw : m = w := onlyW(m)[gr]
      prw [lz, mw] at encodedT
      pexact orderedPair_unique(z, w, t, v)[encodedT, encoded]
  · pintro u t v hu ht ⟨x, y, z, w, hx, hy, pairU, fx, gy, pairV⟩
    pintro ⟨s, r, l, m, hs, hr, pairT, fs, gr, pairV'⟩
    pcases orderedPair_inj(z, w, l, m, v)[pairV, pairV'] with ⟨sameLeft, sameRight⟩
    prw [← sameLeft] at fs
    prw [← sameRight] at gr
    phave sameX : x = s := fDistinct(x, s, z)[hx, hs, fx, fs]
    phave sameY : y = r := gDistinct(y, r, w)[hy, hr, gy, gr]
    prw [← sameX, ← sameY] at pairT
    pexact orderedPair_unique(x, y, u, t)[pairU, pairT]

/-!
## Ordinal covers and the square of an infinite cardinal
- `exists_firstStage_selector` chooses from the earliest ordinal stage meeting each nonempty
  subset.
- `injectsInto_of_ordinal_cover` bounds an increasing union along an ordinal `k` by `k × k`
  when each stage injects into `k`.
- `infinite_cardinal_square_injectsInto` proves by transfinite induction on initial ordinals
  that `k × k` injects into `k` for every infinite cardinal `k`.
-/

/-- Choice supplies one selector for all nonempty subsets, with each choice in the first
stage meeting that subset. -/
fol_theorem exists_firstStage_selector (B : formula of 2) : ZF ⊢ ∀ k a, AC → ordinal k →
    (∀ x, x ∈ a → ∃ i, i ∈ k ∧ B(i, x)) →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    ∃ f, subsetChoiceFunction(a, f) ∧ ∀ r y, nonempty(r) ∧ subset r a → valueAt f r y →
      (firstStageChoice B)(k, r, y) := by
  pintro k a choice ok covers increasing
  pcases ZF.powerSet(a) with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))(p) with ⟨d, domain⟩
  phave inDomain : ∀ r, r ∈ d ↔ nonempty(r) ∧ subset r a
  · pintro r
    pconstructor
    · pintro hr
      pcases and_left[domain(r), hr] with ⟨sub, inhabited⟩
      pexact ⟨inhabited, and_left[power(r), sub]⟩
    · pintro ⟨inhabited, sub⟩
      pexact and_right[domain(r), ⟨and_right[power(r), sub], inhabited⟩]
  phave choices : ∃ f, functionOn f d ∧ ∀ r y, r ∈ d → valueAt f r y →
      y ∈ a ∧ (firstStageChoice B)(k, r, y)
  · papply (exists_choice_graph (fun r y => (firstStageChoice B)(k, r, y)))(d, a)[choice]
    pintro r hr
    pcases and_left[inDomain(r), hr] with ⟨inhabited, sub⟩
    phave covered : ∀ x, x ∈ r → ∃ i, i ∈ k ∧ B(i, x)
    · pintro x hx
      pexact covers(x)[sub(x)[hx]]
    pcases (exists_firstStageChoice B)(k, r)[ok, increasing, covered, inhabited]
        with ⟨y, chosen⟩
    pexact ⟨y, sub(y)[and_left[chosen]], chosen⟩
  pcases choices with ⟨f, ⟨_, total⟩, selected⟩
  phave earliest : ∀ r y, nonempty(r) ∧ subset r a → valueAt f r y →
      (firstStageChoice B)(k, r, y)
  · pintro r y hr value
    pexact and_right[selected(r, y)[and_right[inDomain(r), hr], value]]
  pexists f
  pconstructor
  · pintro r hr
    pcases total(r)[and_right[inDomain(r), hr]] with ⟨y, value, unique⟩
    pexact ⟨y, value, and_left[earliest(r, y)[hr, value]], unique⟩
  · pexact earliest

/-- A selector enumeration covering a by stage k gives an injection back into k. -/
fol_theorem injectsInto_of_enumerationCovers : ZF ⊢ ∀ a f k, AC →
    subsetChoiceFunction(a, f) → ordinal k → enumerationCovers(a, f, k) → injectsInto(a, k) := by
  pintro a f k choice select ok covered
  pcases (exists_choice_graph (fun x j => enumerationValue(a, f, j, x)))(a, k)[choice, covered]
      with ⟨g, graph, entry⟩
  pexists g
  pconstructor
  · pexact graph
  pconstructor
  · pintro x j hx hv
    pexact and_left[entry(x, j)[hx, hv]]
  · pintro x y j hx hy vx vy
    pcases entry(x, j)[hx, vx] with ⟨hj, ex⟩
    phave ey := and_right[entry(y, j)[hy, vy]]
    pcases enumerationValue_exists_unique(a, f, j)[select, ordinal_of_mem(k, j)[ok, hj]]
        with ⟨z, _, unique⟩
    prw [unique(x)[ex], unique(y)[ey]]

/-- An increasing union indexed by k injects into k if no stage admits an injection from k. -/
fol_theorem injectsInto_of_ordinal_cover (B : formula of 2) : ZF ⊢ ∀ k a, AC → ordinal k →
    (∀ x, x ∈ a → ∃ i, i ∈ k ∧ B(i, x)) →
    (∀ i j x, i ∈ j → j ∈ k → B(i, x) → B(j, x)) →
    (∀ i, i ∈ k → ∃ s, (∀ x, x ∈ a → B(i, x) → x ∈ s) ∧ ¬ injectsInto(k, s)) →
    injectsInto(a, k) := by
  pintro k a choice ok covers increasing small
  pcases (exists_firstStage_selector B)(k, a)[choice, ok, covers, increasing]
      with ⟨f, select, earliest⟩
  papply injectsInto_of_enumerationCovers(a, f, k)[choice, select, ok]
  pcontradiction
  pintro missing
  pcases enumerationValue_exists_unique(a, f, k)[select, ok] with ⟨z, last, _⟩
  pcases enumerationValue_of_not_covered(a, f, k, z)[select, ok, last, missing]
      with ⟨za, fresh⟩
  pcases covers(z)[za] with ⟨i, hi, zi⟩
  pcases small(i)[hi] with ⟨s, bound, narrow⟩
  phave previous : ∀ t y, t ∈ k → enumerationValue(a, f, t, y) →
      y ∈ a ∧ ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, y)
  · pintro t y ht vy
    papply enumerationValue_of_not_covered(a, f, t, y)[select, ordinal_of_mem(k, t)[ok, ht], vy]
    pintro covered
    pcases covered(z)[za] with ⟨j, hj, vj⟩
    pexact fresh(j)[mem_of_mem_of_ordinal(k, t, j)[ok, ht, hj], vj]
  papply narrow
  papply (injectsInto_of_relation (fun t y => enumerationValue(a, f, t, y)))(k, s)
  · pintro t ht
    phave ot : ordinal t := ordinal_of_mem(k, t)[ok, ht]
    pcases enumerationValue_exists_unique(a, f, t)[select, ot] with ⟨y, vy, only⟩
    phave available : ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, z)
    · pintro j hj
      pexact fresh(j)[mem_of_mem_of_ordinal(k, t, j)[ok, ht, hj]]
    phave stage : B(i, y) := (enumerationValue_stage_of_available B)(k, a, f, i, z, t, y)[select,
        earliest, hi, zi, za, ot, available, vy]
    pexact ⟨y, bound(y)[and_left[previous(t, y)[ht, vy]], stage], vy, only⟩
  · pintro t u y ht hu vt vu
    phave ot : ordinal t := ordinal_of_mem(k, t)[ok, ht]
    phave ou : ordinal u := ordinal_of_mem(k, u)[ok, hu]
    pcases ordinal_trichotomy(t, u)[ot, ou] with lt | eq | gt
    · pexact false_elim[and_right[previous(u, y)[hu, vu]](t)[lt, vt]]
    · pexact eq
    · pexact false_elim[and_right[previous(t, y)[ht, vt]](u)[gt, vu]]

/-- A smaller ordinal's square injects into a single ordinal below k. -/
fol_theorem smaller_square_injectsInto_below : ZF ⊢ ∀ w i k p,
    omega(w) → cardinal(k) → w ∈ k → i ∈ k → cartesianProduct(i, i, p) →
    (∀ j, j ∈ k → cardinal(j) → infinite(j) →
      ∀ q, cartesianProduct(j, j, q) → injectsInto(q, j)) →
    ∃ j, j ∈ k ∧ injectsInto(p, j) := by
  pintro w i k p numbers ck hw hi product induction
  phave ok : ordinal k := and_left[ck]
  phave sizes : finiteOrdinal i ∨ ¬ finiteOrdinal i
  · pcontradiction
    pintro neither
    pexact and_left[neither, and_right[neither]]
  pcases sizes with finite | notFinite
  · phave iw : i ∈ w := and_right[numbers(i), finite]
    phave iInto : injectsInto(i, w)
    · papply injectsInto_of_subset(i, w)
      pintro x hx
      pexact mem_of_mem_of_ordinal(w, i, x)[ordinal_omega(w)[numbers], iw, hx]
    pcases exists_cartesianProduct(w, w) with ⟨q, square⟩
    phave pq := cartesianProduct_injectsInto(i, i, w, w, p, q)[product, square, iInto, iInto]
    phave qw := cartesianProduct_omega_injectsInto(w, q)[numbers, square]
    pexact ⟨w, hw, injectsInto_trans(p, q, w)[pq, qw]⟩
  · phave oi : ordinal i := ordinal_of_mem(k, i)[ok, hi]
    phave infinite : infinite(i)
    · pintro ⟨n, hn, ni⟩
      phave wi := injectsInto_of_subset(w, i)[
          omega_subset_of_not_finiteOrdinal(w, i)[numbers, oi, notFinite]]
      phave wn : injectsInto(w, n) := injectsInto_trans(w, i, n)[wi,
          injectsInto_of_equinumerous(i, n)[equinumerous_symm(n, i)[ni]]]
      pexact not_injectsInto_of_mem_cardinal(n, w)[cardinal_omega(w)[numbers],
          and_right[numbers(n), hn], wn]
    pcases exists_cardinal_equinumerous_of_ordinal(i)[⟨i, oi, equinumerous_refl(i)⟩]
        with ⟨j, cj, ji⟩
    phave ij : injectsInto(i, j) := injectsInto_of_equinumerous(i, j)[equinumerous_symm(j, i)[ji]]
    phave jBelow : j ∈ k
    · phave jInto : injectsInto(j, i) := injectsInto_of_equinumerous(j, i)[ji]
      phave ik : injectsInto(i, k)
      · papply injectsInto_of_subset(i, k)
        pintro x hx
        pexact mem_of_mem_of_ordinal(k, i, x)[ok, hi, hx]
      phave jk := injectsInto_trans(j, i, k)[jInto, ik]
      pcases mem_or_eq_of_cardinal_injectsInto(j, k)[cj, ck, jk] with below | eq
      · pexact below
      · prw [eq] at jInto
        pexact false_elim[not_injectsInto_of_mem_cardinal(i, k)[ck, hi, jInto]]
    phave infiniteJ : infinite(j) :=
        infinite_of_equinumerous(i, j)[infinite, equinumerous_symm(j, i)[ji]]
    pcases exists_cartesianProduct(j, j) with ⟨q, square⟩
    phave pq := cartesianProduct_injectsInto(i, i, j, j, p, q)[product, square, ij, ij]
    phave qj := induction(j)[jBelow, cj, infiniteJ](q)[square]
    pexact ⟨j, jBelow, injectsInto_trans(p, q, j)[pq, qj]⟩

/-- The square of an infinite initial ordinal injects into the ordinal itself. -/
fol_theorem infinite_cardinal_square_injectsInto : ZF ⊢ ∀ k q, AC →
    cardinal(k) → infinite(k) → cartesianProduct(k, k, q) → injectsInto(q, k) := by
  pintro k q choice cardinalK infiniteK productK
  phave ordinalK : ordinal k := and_left[cardinalK]
  pcases successor_exists(k) with ⟨d, succ⟩
  pcases exists_omega with ⟨w, numbers⟩
  phave ordinalW : ordinal w := ordinal_omega(w)[numbers]
  phave through : ∀ a, a ∈ d → cardinal(a) → infinite(a) →
      ∀ b, cartesianProduct(a, a, b) → injectsInto(b, a)
  · pintro a ha
    pinduction a using ordinal_induction(d)
    · pexact ordinal_successor(k, d)[ordinalK, succ]
    · pintro a ha previous ca inf b product
      phave oa : ordinal a := and_left[ca]
      phave limit : limitOrdinal a := limitOrdinal_of_infinite_cardinal(a)[ca, inf]
      pcases ordinal_trichotomy(w, a)[ordinalW, oa] with less | equal | greater
      · papply (injectsInto_of_ordinal_cover (fun i x => ∃ u v,
            u ∈ i ∧ v ∈ i ∧ orderedPair u v x))(a, b)[choice, oa]
        · pintro x hx
          pcases and_left[product(x), hx] with ⟨u, v, hu, hv, pair⟩
          phave existsTop : ∃ t, t ∈ a ∧ (u ∈ t ∨ u = t) ∧ (v ∈ t ∨ v = t)
          · phave ou : ordinal u := ordinal_of_mem(a, u)[oa, hu]
            phave ov : ordinal v := ordinal_of_mem(a, v)[oa, hv]
            pcases ordinal_trichotomy(u, v)[ou, ov] with lt | eq | gt
            · pexact ⟨v, hv, or_left[lt], or_right[rfl]⟩
            · pexact ⟨v, hv, or_right[eq], or_right[rfl]⟩
            · pexact ⟨u, hu, or_right[rfl], or_left[gt]⟩
          pcases existsTop with ⟨t, ht, ut, vt⟩
          pcases successor_exists(t) with ⟨i, hi⟩
          phave ia : i ∈ a := successor_mem_of_mem_limitOrdinal(a, t, i)[limit, ht, hi]
          pexact ⟨i, ia, u, v, and_right[hi(u), ut], and_right[hi(v), vt], pair⟩
        · pintro i j x ij ja ⟨u, v, ui, vi, pair⟩
          phave oj : ordinal j := ordinal_of_mem(a, j)[oa, ja]
          pexact ⟨u, v, mem_of_mem_of_ordinal(j, i, u)[oj, ij, ui],
              mem_of_mem_of_ordinal(j, i, v)[oj, ij, vi], pair⟩
        · pintro i ia
          pcases exists_cartesianProduct(i, i) with ⟨s, slice⟩
          pexists s
          pconstructor
          · pintro x hx inSlice
            pexact and_right[slice(x), inSlice]
          · pintro contrary
            pcases smaller_square_injectsInto_below(w, i, a, s)[numbers, ca, less, ia, slice,
                previous] with ⟨j, ja, sj⟩
            pexact not_injectsInto_of_mem_cardinal(j, a)[ca, ja,
                injectsInto_trans(a, s, j)[contrary, sj]]
      · prw [← equal] at product
        prw [← equal]
        pexact cartesianProduct_omega_injectsInto(w, b)[numbers, product]
      · pexact false_elim[not_finiteOrdinal_of_infinite(a)[inf, and_left[numbers(a), greater]]]
    · pexact ha
  pexact through(k)[successor_mem_self(k, d)[succ], cardinalK, infiniteK](q)[productK]

end ZF

end FOL

end
