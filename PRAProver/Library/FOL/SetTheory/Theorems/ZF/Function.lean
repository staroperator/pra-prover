module

public import PRAProver.Library.FOL.SetTheory.Defs.Function
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Ordinal

/-!
# Ordered pairs and function graphs in ZF

This module constructs Kuratowski ordered pairs and set-sized function graphs in ZF. The main
construction is `ZF.functionGraph_exists`, which uses Replacement to collect any functional
relation on a domain set into a function graph. Later sections restrict a graph to a subset of
its domain, extend a graph by one value, and form Cartesian products and indexed unions.
-/

pra

/-!
## Unordered pairs, ordered pairs, and finite graphs
- `ZF.unorderedPair_exists` and `ZF.orderedPair_exists` construct unordered and ordered pairs,
  and `ZF.orderedPair_inj` proves that equal ordered pairs have equal coordinates.
- `ZF.functionOn_unorderedPair`, `ZF.functionOn_successor_empty`, and
  `ZF.functionOn_successor_successor_empty` build function graphs with one or two values.
-/

namespace FOL

open SetTheory

namespace ZF

fol_theorem unorderedPair_exists : ZF ⊢ ∀ x y, ∃ p, unorderedPair x y p := by
  pexact ZF.pairing

fol_theorem unorderedPair_mem_left : ZF ⊢ ∀ x y p, unorderedPair x y p → x ∈ p := by
  pintro x y p h
  pexact and_right[h(x), or_left[rfl]]

fol_theorem unorderedPair_mem_right : ZF ⊢ ∀ x y p, unorderedPair x y p → y ∈ p := by
  pintro x y p h
  pexact and_right[h(y), or_right[rfl]]

fol_theorem unorderedPair_mem_cases : ZF ⊢ ∀ x y p u, unorderedPair x y p →
    u ∈ p → u = x ∨ u = y := by
  pintro x y p u h hu
  pexact and_left[h(u), hu]

fol_theorem unorderedPair_self_mem : ZF ⊢ ∀ x p u, unorderedPair x x p →
    u ∈ p → u = x := by
  pintro x p u h hu
  pcases unorderedPair_mem_cases(..)[h, hu] with he | he
  all_goals pexact he

fol_theorem orderedPair_exists : ZF ⊢ ∀ x y, ∃ p, orderedPair x y p := by
  pintro x y
  pcases unorderedPair_exists(x, x) with ⟨s, hs⟩
  pcases unorderedPair_exists(x, y) with ⟨t, ht⟩
  pcases unorderedPair_exists(s, t) with ⟨p, hp⟩
  pexact ⟨p, s, t, hs, ht, hp⟩

fol_theorem orderedPair_left_iff : ZF ⊢ ∀ x y p u, orderedPair x y p →
    ((∀ s, s ∈ p → u ∈ s) ↔ u = x) := by
  pintro x y p u ⟨s, t, hs, ht, hst⟩
  pconstructor
  · pintro hu
    pexact unorderedPair_self_mem(x, s, u)[hs, hu(s)[unorderedPair_mem_left(s, t, p)[hst]]]
  · pintro he v hv
    psubst he
    pcases unorderedPair_mem_cases(s, t, p, v)[hst, hv] with ev | ev
    all_goals psubst ev
    · pexact unorderedPair_mem_left(..)[hs]
    · pexact unorderedPair_mem_left(..)[ht]

fol_theorem orderedPair_mem_iff : ZF ⊢ ∀ x y p u, orderedPair x y p →
    ((∃ s, s ∈ p ∧ u ∈ s) ↔ u = x ∨ u = y) := by
  pintro x y p u ⟨s, t, hs, ht, hst⟩
  pconstructor
  · pintro ⟨v, hv, huv⟩
    pcases unorderedPair_mem_cases(s, t, p, v)[hst, hv] with ev | ev
    all_goals prw [ev] at huv
    · pexact or_left[unorderedPair_self_mem(x, s, u)[hs, huv]]
    · pexact unorderedPair_mem_cases(x, y, t, u)[ht, huv]
  · pintro hu
    pexact ⟨t, unorderedPair_mem_right(s, t, p)[hst], and_right[ht(u), hu]⟩

/-- Equal Kuratowski pairs have equal first and equal second coordinates. -/
fol_theorem orderedPair_inj : ZF ⊢ ∀ x y u v p, orderedPair x y p →
    orderedPair u v p → x = u ∧ y = v := by
  pintro x y u v p hp hq
  phave ex : x = u :=
    and_left[orderedPair_left_iff(u, v, p, x)[hq], and_right[orderedPair_left_iff(x, y, p, x)[hp],
    rfl]]
  phave hy : y = x ∨ y = v
  · prw [ex]
    papply and_left[orderedPair_mem_iff(u, v, p, y)[hq]]
    pexact and_right[orderedPair_mem_iff(x, y, p, y)[hp], or_right[rfl]]
  pconstructor
  · pexact ex
  pcases hy with ey | ey
  · phave hv : v = x ∨ v = y :=
      and_left[orderedPair_mem_iff(x, y, p, v)[hp], and_right[orderedPair_mem_iff(u, v, p, v)[hq],
      or_right[rfl]]]
    pcases hv with ev | ev
    · prw [ey, ev]
    · pexact eq_symm[ev]
  · pexact ey

fol_theorem valueAt_of_orderedPair : ZF ⊢ ∀ h a x p, p ∈ h → orderedPair a x p →
    valueAt h a x := by
  pintro h a x p hp hpair
  pexact ⟨p, hp, hpair⟩

fol_theorem mem_of_valueAt : ZF ⊢ ∀ p m j y, functionOn p m → valueAt p j y → j ∈ m := by
  pintro p m j y ⟨entries, _⟩ ⟨q, hq, pair⟩
  pcases entries(q)[hq] with ⟨k, v, hk, other⟩
  pcases orderedPair_inj(j, y, k, v, q)[pair, other] with ⟨same, _⟩
  psubst same
  pexact hk

fol_theorem valueAt_unique : ZF ⊢ ∀ h d i a b, functionOn h d → i ∈ d →
    valueAt h i a → valueAt h i b → a = b := by
  pintro h d i a b ⟨_, total⟩ hi ha hb
  pcases total(i)[hi] with ⟨x, _, unique⟩
  ptrans x
  · pexact unique(a)[ha]
  · pexact eq_symm[unique(b)[hb]]

fol_theorem functionOn_unique : ZF ⊢ ∀ f a b, functionOn f a → functionOn f b → a = b := by
  pintro f a b fa fb
  papply ZF.extensionality(a, b)
  pintro x
  pconstructor
  · pintro xa
    pcases and_right[fa](x)[xa] with ⟨y, fy, _⟩
    pexact mem_of_valueAt(f, b, x, y)[fb, fy]
  · pintro xb
    pcases and_right[fb](x)[xb] with ⟨y, fy, _⟩
    pexact mem_of_valueAt(f, a, x, y)[fa, fy]

fol_theorem valueAt_unorderedPair_cases : ZF ⊢
    ∀ h a b x y p q i z, unorderedPair p q h → orderedPair a x p →
      orderedPair b y q → valueAt h i z →
      i = a ∧ z = x ∨ i = b ∧ z = y := by
  pintro h a b x y p q i z hh hp hq ⟨r, hrh, hr⟩
  pcases unorderedPair_mem_cases(p, q, h, r)[hh, hrh] with he | he
  all_goals prw [he] at hr
  · pexact or_left[orderedPair_inj(i, z, a, x, p)[hr, hp]]
  · pexact or_right[orderedPair_inj(i, z, b, y, q)[hr, hq]]

/-- Two entries form a graph when their values agree if their inputs coincide. -/
fol_theorem functionOn_unorderedPair : ZF ⊢ ∀ a b d x y, unorderedPair a b d →
    (a = b → x = y) → ∃ h, functionOn h d ∧ valueAt h a x ∧ valueAt h b y := by
  pintro a b d x y hd agree
  pcases orderedPair_exists(a, x) with ⟨p, hp⟩
  pcases orderedPair_exists(b, y) with ⟨q, hq⟩
  pcases unorderedPair_exists(p, q) with ⟨h, hh⟩
  phave ha := unorderedPair_mem_left(a, b, d)[hd]
  phave hb := unorderedPair_mem_right(a, b, d)[hd]
  phave hx : valueAt h a x := valueAt_of_orderedPair(..)[unorderedPair_mem_left(..)[hh], hp]
  phave hy : valueAt h b y := valueAt_of_orderedPair(..)[unorderedPair_mem_right(..)[hh], hq]
  phave entries : ∀ i z, valueAt h i z → i = a ∧ z = x ∨ i = b ∧ z = y
  · pintro i z hz
    pexact valueAt_unorderedPair_cases(..)[hh, hp, hq, hz]
  phave graph : functionOn h d
  · pconstructor
    · pintro r hr
      pcases unorderedPair_mem_cases(p, q, h, r)[hh, hr] with he | he
      all_goals psubst he
      · pexact ⟨a, x, ha, hp⟩
      · pexact ⟨b, y, hb, hq⟩
    · pintro i hi
      pcases unorderedPair_mem_cases(a, b, d, i)[hd, hi] with he | he
      all_goals psubst he
      · pexists x
        pconstructor
        · pexact hx
        pintro z hz
        pcases entries(a, z)[hz] with ⟨ea, ez⟩ | ⟨eb, ez⟩
        · pexact ez
        · ptrans y
          · pexact ez
          · pexact eq_symm[agree[eb]]
      · pexists y
        pconstructor
        · pexact hy
        pintro z hz
        pcases entries(b, z)[hz] with ⟨ea, ez⟩ | ⟨eb, ez⟩
        · ptrans x
          · pexact ez
          · pexact agree[eq_symm[ea]]
        · pexact ez
  pexact ⟨h, graph, hx, hy⟩

fol_theorem functionOn_successor_empty : ZF ⊢ ∀ e one x, empty e →
    successor e one → ∃ h, functionOn h one ∧ valueAt h e x := by
  pintro e one x he hone
  phave pairs : unorderedPair e e one
  · pintro i
    phave hmem := empty_successor_mem(e, one, i)[he, hone]
    pconstructor
    · pintro hi
      pexact or_left[and_left[hmem, hi]]
    · pintro (eq | eq)
      all_goals pexact and_right[hmem, eq]
  phave same : e = e → x = x
  · pintro eq
    prefl
  pcases functionOn_unorderedPair(e, e, one, x, x)[pairs, same] with ⟨h, hh, hx, _⟩
  pexact ⟨h, hh, hx⟩

fol_theorem functionOn_successor_successor_empty : ZF ⊢ ∀ e one two x y, empty e →
    successor e one → successor one two →
      ∃ h, functionOn h two ∧ valueAt h e x ∧ valueAt h one y := by
  pintro e one two x y he hone htwo
  papply functionOn_unorderedPair(e, one, two, x, y)
  · pintro i
    pexact empty_successor_successor_mem(e, one, two, i)[he, hone, htwo]
  · pintro eq
    pexact false_elim[empty_ne_successor(e, one)[he, hone, eq]]

end ZF

end FOL

namespace FOL

namespace ZF

open SetTheory

/-! ## Inclusion of function graphs -/

fol_theorem unorderedPair_unique : ZF ⊢ ∀ x y p q, unorderedPair x y p →
    unorderedPair x y q → p = q := by
  pintro x y p q hp hq
  papply ZF.extensionality(p, q)
  pintro t
  pconstructor
  · pintro ht
    pexact and_right[hq(t), and_left[hp(t), ht]]
  · pintro ht
    pexact and_right[hp(t), and_left[hq(t), ht]]

fol_theorem orderedPair_unique : ZF ⊢ ∀ x y p q, orderedPair x y p →
    orderedPair x y q → p = q := by
  pintro x y p q ⟨s, t, hs, ht, hp⟩ ⟨u, v, hu, hv, hq⟩
  phave hleft := unorderedPair_unique(x, x, u, s)[hu, hs]
  phave hright := unorderedPair_unique(x, y, v, t)[hv, ht]
  prw [← hleft, ← hright] at hp
  pexact unorderedPair_unique(u, v, p, q)[hp, hq]

fol_theorem mem_graph_of_valueAt : ZF ⊢ ∀ h i a p, valueAt h i a →
    orderedPair i a p → p ∈ h := by
  pintro h i a p ⟨q, hq, pair⟩ hp
  psubst orderedPair_unique(i, a, p, q)[hp, pair]
  pexact hq

fol_theorem graph_subset_of_values : ZF ⊢ ∀ h k d, functionOn h d →
    (∀ i a, i ∈ d → valueAt h i a → valueAt k i a) → ∀ p, p ∈ h → p ∈ k := by
  pintro h k d ⟨pairs, _⟩ values p hp
  pcases pairs(p)[hp] with ⟨i, a, hi, pair⟩
  phave value := values(i, a)[hi, valueAt_of_orderedPair(h, i, a, p)[hp, pair]]
  pexact mem_graph_of_valueAt(k, i, a, p)[value, pair]

/-!
## The graph of a functional relation
`ZF.functionGraph_exists` collects any functional relation on a domain set into a function
graph.
-/

fol_theorem functionGraph_exists (P : formula of 2) : ZF ⊢ ∀ d,
    (∀ i, i ∈ d → ∃ a, P(i, a) ∧ ∀ b, P(i, b) → b = a) →
    ∃ h, functionOn h d ∧ ∀ i a, valueAt h i a ↔ P(i, a) ∧ i ∈ d := by
  pintro d total
  phave replacePairs :
      (∀ i, i ∈ d → ∃ p, (∃ a, P(i, a) ∧ orderedPair i a p) ∧
        ∀ q, (∃ a, P(i, a) ∧ orderedPair i a q) → q = p) →
      ∃ h, ∀ p, p ∈ h ↔
        ∃ i, i ∈ d ∧ ∃ a, P(i, a) ∧ orderedPair i a p :=
    (ZF.replacement (fun domain i p => ∃ a, P(i, a) ∧ orderedPair i a p))(d)
  phave graph : ∃ h, ∀ p, p ∈ h ↔
      ∃ i, i ∈ d ∧ ∃ a, P(i, a) ∧ orderedPair i a p
  · papply replacePairs
    pintro i hi
    pcases total(i)[hi] with ⟨a, ha, unique⟩
    pcases orderedPair_exists(i, a) with ⟨p, hp⟩
    pexists p
    pconstructor
    · pexact ⟨a, ha, hp⟩
    · pintro q ⟨b, hb, hq⟩
      prw [unique(b)[hb]] at hq
      pexact orderedPair_unique(i, a, q, p)[hq, hp]
  pcases graph with ⟨h, entries⟩
  phave values : ∀ i a, valueAt h i a ↔ P(i, a) ∧ i ∈ d
  · pintro i a
    pconstructor
    · pintro ⟨p, hp, pair⟩
      pcases and_left[entries(p), hp] with ⟨j, hj, b, hb, other⟩
      pcases orderedPair_inj(i, a, j, b, p)[pair, other] with ⟨sameIndex, sameValue⟩
      psubst sameIndex
      psubst sameValue
      pexact ⟨hb, hj⟩
    · pintro ⟨ha, hi⟩
      pcases orderedPair_exists(i, a) with ⟨p, pair⟩
      pexact ⟨p, and_right[entries(p), ⟨i, hi, a, ha, pair⟩], pair⟩
  pexists h
  pconstructor
  · pconstructor
    · pintro p hp
      pcases and_left[entries(p), hp] with ⟨i, hi, a, _, pair⟩
      pexact ⟨i, a, hi, pair⟩
    · pintro i hi
      pcases total(i)[hi] with ⟨a, ha, unique⟩
      pexists a
      pconstructor
      · pexact and_right[values(i, a), ⟨ha, hi⟩]
      pintro b hb
      pexact unique(b)[and_left[and_left[values(i, b), hb]]]
  · pexact values

end ZF

end FOL

namespace FOL

open SetTheory

/-!
## Restricting function graphs
`ZF.functionOn_restrict` restricts a function graph to a subset of its domain.
-/

/-- Restrict a graph on `d` to a subset `f`, preserving its value at each input in `f`. -/
fol_theorem ZF.functionOn_restrict : ZF ⊢
    ∀ h d f, functionOn h d → subset f d →
      ∃ k, functionOn k f ∧ ∀ x a, valueAt k x a ↔ x ∈ f ∧ valueAt h x a := by
  pintro h d f hh sub
  pcases (ZF.separate (fun g p => ∃ x a, x ∈ f ∧ orderedPair x a p))(h) with ⟨k, hk⟩
  phave values : ∀ x a, valueAt k x a ↔ x ∈ f ∧ valueAt h x a
  · pintro x a
    pconstructor
    · pintro ⟨p, hpk, pair⟩
      pcases and_left[hk(p), hpk] with ⟨hph, y, b, hyf, other⟩
      pcases ZF.orderedPair_inj(x, a, y, b, p)[pair, other] with ⟨ex, _⟩
      prw [← ex] at hyf
      pexact ⟨hyf, p, hph, pair⟩
    · pintro ⟨hxf, p, hph, pair⟩
      pexact ⟨p, and_right[hk(p), ⟨hph, x, a, hxf, pair⟩], pair⟩
  pexists k
  pconstructor
  · pcases hh with ⟨_, unique⟩
    pconstructor
    · pintro p hpk
      pexact and_right[and_left[hk(p), hpk]]
    · pintro x hxf
      pcases unique(x)[sub(x)[hxf]] with ⟨y, hy, hyUnique⟩
      pexists y
      pconstructor
      · pexact and_right[values(x, y), ⟨hxf, hy⟩]
      pintro z hz
      pexact hyUnique(z)[and_right[and_left[values(x, z), hz]]]
  · pexact values

/-!
## Extending function graphs
- `ZF.functionOn_append` extends a graph on `d` to its successor by assigning a new value to
  the input `d`.
- `ZF.exists_cartesianProduct` constructs the Cartesian product of two sets.
- `ZF.iUnion_exists` forms the union of the values of a function graph.
-/

namespace ZF

/-- Extend a graph on `d` to its successor by assigning `b` to the new input `d`. -/
fol_theorem functionOn_append : ZF ⊢
    ∀ h d f b, functionOn h d → d ∉ d → successor d f →
      ∃ k, functionOn k f ∧
        (∀ i a, i ∈ d → (valueAt k i a ↔ valueAt h i a)) ∧ valueAt k d b := by
  pintro h d f b graph fresh succ
  pcases orderedPair_exists(d, b) with ⟨p, hp⟩
  phave adjoin : ∃ k, ∀ q, q ∈ k ↔ q ∈ h ∨ q = p
  · pcases ZF.pairing(p, p) with ⟨s, hs⟩
    pcases ZF.pairing(h, s) with ⟨u, hu⟩
    pcases ZF.unionSet(u) with ⟨k, hk⟩
    pexists k
    pintro q
    pconstructor
    · pintro hq
      pcases and_left[hk(q), hq] with ⟨t, ht, hqt⟩
      pcases and_left[hu(t), ht] with eq | eq
      all_goals prw [eq] at hqt
      · pexact or_left[hqt]
      · pexact or_right[unorderedPair_self_mem(p, s, q)[hs, hqt]]
    · pintro (old | new)
      · pexact and_right[hk(q), ⟨h, unorderedPair_mem_left(h, s, u)[hu], old⟩]
      · psubst new
        papply hk(p)
        pexact ⟨s, unorderedPair_mem_right(h, s, u)[hu], unorderedPair_mem_left(..)[hs]⟩
  pcases adjoin with ⟨k, hk⟩
  phave values : ∀ i a, valueAt k i a ↔ valueAt h i a ∨ i = d ∧ a = b
  · pintro i a
    pconstructor
    · pintro ⟨q, hq, pair⟩
      pcases and_left[hk(q), hq] with old | eq
      · pexact or_left[valueAt_of_orderedPair(h, i, a, q)[old, pair]]
      · prw [eq] at pair
        pexact or_right[orderedPair_inj(i, a, d, b, p)[pair, hp]]
    · pintro (⟨q, hq, pair⟩ | ⟨ei, ea⟩)
      · pexact valueAt_of_orderedPair(k, i, a, q)[and_right[hk(q), or_left[hq]], pair]
      · psubst ei
        psubst ea
        pexact valueAt_of_orderedPair(k, d, b, p)[and_right[hk(p), or_right[rfl]], hp]
  pcases graph with ⟨entries, total⟩
  phave agrees : ∀ i a, i ∈ d → (valueAt k i a ↔ valueAt h i a)
  · pintro i a hi
    pconstructor
    · pintro value
      pcases and_left[values(i, a), value] with old | ⟨ei, _⟩
      · pexact old
      · prw [ei] at hi
        pexact false_elim[fresh[hi]]
    · pintro old
      pexact and_right[values(i, a), or_left[old]]
  phave valueNew : valueAt k d b := and_right[values(d, b), or_right[⟨rfl, rfl⟩]]
  pexists k
  pconstructor
  · pconstructor
    · pintro q hq
      pcases and_left[hk(q), hq] with old | eq
      · pcases entries(q)[old] with ⟨i, a, hi, pair⟩
        pexact ⟨i, a, and_right[succ(i), or_left[hi]], pair⟩
      · psubst eq
        pexact ⟨d, b, successor_mem_self(d, f)[succ], hp⟩
    · pintro i hi
      pcases and_left[succ(i), hi] with old | eq
      · pcases total(i)[old] with ⟨a, ha, unique⟩
        pexists a
        pconstructor
        · pexact and_right[agrees(i, a)[old], ha]
        pintro z hz
        pexact unique(z)[and_left[agrees(i, z)[old], hz]]
      · psubst eq
        pexists b
        pconstructor
        · pexact valueNew
        pintro z hz
        pcases and_left[values(d, z), hz] with ⟨q, hq, pair⟩ | ⟨_, ez⟩
        · pcases entries(q)[hq] with ⟨i, a, hi, other⟩
          pcases orderedPair_inj(i, a, d, z, q)[other, pair] with ⟨ei, _⟩
          prw [ei] at hi
          pexact false_elim[fresh[hi]]
        · pexact ez
  · pexact ⟨agrees, valueNew⟩

/-- The desired pairs can be separated from the second power set of the union of a and b. -/
fol_theorem exists_cartesianProduct : ZF ⊢ ∀ a b, ∃ p, cartesianProduct(a, b, p) := by
  pintro a b
  pcases unorderedPair_exists(a, b) with ⟨s, hs⟩
  pcases ZF.unionSet(s) with ⟨u, hu⟩
  pcases ZF.powerSet(u) with ⟨p, hp⟩
  pcases ZF.powerSet(p) with ⟨q, hq⟩
  papply (separate_bounded_predicate
    (fun c => ∃ x y, x ∈ a ∧ y ∈ b ∧ orderedPair x y c))(q)
  pintro c ⟨x, y, hx, hy, pair⟩
  phave xu : x ∈ u := and_right[hu(x), ⟨a, unorderedPair_mem_left(a, b, s)[hs], hx⟩]
  phave yu : y ∈ u := and_right[hu(y), ⟨b, unorderedPair_mem_right(a, b, s)[hs], hy⟩]
  pcases pair with ⟨l, r, hl, hr, hpair⟩
  papply hq(c)
  pintro t ht
  pcases unorderedPair_mem_cases(l, r, c, t)[hpair, ht] with eq | eq
  all_goals psubst eq
  · papply hp(l)
    pintro z hz
    psubst unorderedPair_self_mem(x, l, z)[hl, hz]
    pexact xu
  · papply hp(r)
    pintro z hz
    pcases unorderedPair_mem_cases(x, y, r, z)[hr, hz] with eq | eq
    all_goals psubst eq
    · pexact xu
    · pexact yu

/-- The union of the values of a graph on a set exists. -/
fol_theorem iUnion_exists : ZF ⊢ ∀ h d, functionOn h d →
    ∃ b, iUnion h d b := by
  pintro h d ⟨_, total⟩
  phave range : ∃ r, ∀ a, a ∈ r ↔ ∃ i, i ∈ d ∧ valueAt h i a :=
    (ZF.replacement (fun domain input output => (valueAt h input output)))(d)[total]
  pcases range with ⟨r, hr⟩
  pcases ZF.unionSet(r) with ⟨b, hb⟩
  pexists b
  pintro x
  pconstructor
  · pintro hx
    pcases and_left[hb(x), hx] with ⟨a, ha, hxa⟩
    pcases and_left[hr(a), ha] with ⟨i, hi, value⟩
    pexact ⟨i, a, hi, value, hxa⟩
  · pintro ⟨i, a, hi, value, hxa⟩
    pexact and_right[hb(x), ⟨a, and_right[hr(a), ⟨i, hi, value⟩], hxa⟩]

end ZF

end FOL

end
