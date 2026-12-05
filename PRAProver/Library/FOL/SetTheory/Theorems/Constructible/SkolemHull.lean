module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.SkolemHull.Closure
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Reflection

/-!
# Small witness-closed Skolem hulls in ZFL

This module packs pairing, finite-assignment closure, and multi-argument witness queries into a
single query on tagged finite tuples, uses Levy reflection in `L` to bound witnesses for all
realized tuple queries inside a single constructible level `L_β`, and applies the constructible
well-ordering selector to close any seed of size at most `k` into a hull of size at most `k`.
-/

pra

namespace FOL

/-!
## Packing pairing, finite assignments, and witness queries
- `SetTheory.hullWitnessClosed`, `SetTheory.pairClosed`, and `SetTheory.finiteAssignmentClosed`
  express closure of a hull under a unary witness query, ordered pairs, and finite assignments.
- `ZF.pairClosed_witnessClosed_of_raw` recovers all three closure properties from a single tagged
  tuple query.
- `ZF.witnessClosed_of_combineWitnessQueries` and `ZF.witnessClosed_of_triple_query` unpack
  combined binary and ternary witness queries using pair tags in a pair-closed hull.
-/

namespace SetTheory

/-- Whenever R has a witness at an input in h, it has one in h. -/
fol_def hullWitnessClosed over SetTheory (R : formula of 2) : formula of 1 := fun h =>
  ∀ u, u ∈ h → (∃ y, R(u, y)) → ∃ y, y ∈ h ∧ R(u, y)

/-- The ordered pair of any two members of h belongs to h. -/
fol_def pairClosed over SetTheory : formula of 1 := fun h =>
  ∀ u v, u ∈ h → v ∈ h → ∃ p, p ∈ h ∧ orderedPair u v p

/-- Every finite assignment taking values in h belongs to h. -/
fol_def finiteAssignmentClosed over SetTheory : formula of 1 := fun h =>
  ∀ n p, finiteOrdinal n → assignment h n p → p ∈ h

/-- A query indexed by a finite formula code and a finite row in h has a witness in h
whenever it has a witness. -/
fol_def rawWitnessClosed over SetTheory (Q : formula of 2) : formula of 1 := fun h =>
  ∀ n e p q, finiteOrdinal n → finiteOrdinal e → assignment h n p →
    orderedPair e p q → (∃ x, Q(q, x)) → ∃ x, x ∈ h ∧ Q(q, x)

/-- Tag zero asks for the pair of the first two entries. Tag one asks for an R-witness
at the first entry. Tag two asks for the assignment itself. -/
fol_def hullWitnessAction over SetTheory (R : formula of 2) : formula of 5 :=
  fun z o e p x =>
    (e = z ∧ ∃ u v, valueAt p z u ∧ valueAt p o v ∧ orderedPair u v x) ∨
    (e = o ∧ ∃ u, valueAt p z u ∧ R(u, x)) ∨ successor o e ∧ x = p

/-- Read the tag and the row from the query and apply the indicated witness requirement. -/
fol_def packHullWitness over SetTheory (R : formula of 2) : formula of 4 :=
  fun z o q x => ∃ e p, orderedPair e p q ∧ (hullWitnessAction R)(z, o, e, p, x)

end SetTheory

namespace ZF

open SetTheory

/-- Ordered-pair coordinates determine the tag and row of a packed query. -/
fol_theorem hullWitnessAction_of_packed (R : formula of 2) : ZF ⊢ ∀ z o e p q x,
    orderedPair e p q → (packHullWitness R)(z, o, q, x) →
    (hullWitnessAction R)(z, o, e, p, x) := by
  pintro z o e p q x pair ⟨t, s, encoded, action⟩
  pcases orderedPair_inj(e, p, t, s, q)[pair, encoded] with ⟨tag, row⟩
  psubst tag
  psubst row
  pexact action

/-- The tagged queries give pairing, witnesses for R, and the finite assignments. -/
fol_theorem pairClosed_witnessClosed_of_raw (R : formula of 2) : ZF ⊢ ∀ h z o,
    empty z → successor z o →
    (rawWitnessClosed (fun q x => (packHullWitness R)(z, o, q, x)))(h) →
    pairClosed(h) ∧ (hullWitnessClosed R)(h) ∧ finiteAssignmentClosed(h) := by
  pintro h z o empty one closed
  phave fz : finiteOrdinal z := finiteOrdinal_empty(z)[empty]
  phave fo : finiteOrdinal o := finiteOrdinal_successor(z, o)[fz, one]
  phave zo : z ∈ o := successor_mem_self(z, o)[one]
  phave notSame : ¬ z = o
  · pintro eq
    prw [← eq] at zo
    pexact empty(z)[zo]
  pconstructor
  · pintro x y hx hy
    pcases successor_exists(o) with ⟨two, next⟩
    pcases successor_exists(two) with ⟨three, last⟩
    phave fthree : finiteOrdinal three :=
        finiteOrdinal_successor(two, three)[finiteOrdinal_successor(o, two)[fo, next], last]
    phave zTwo : z ∈ two := and_right[next(z), or_left[zo]]
    phave zThree : z ∈ three := and_right[last(z), or_left[zTwo]]
    phave oThree : o ∈ three := and_right[last(o), or_left[successor_mem_self(o, two)[next]]]
    pcases assignmentSet_exists(h, three) with ⟨rows, hr⟩
    pcases assignmentSet_realize_three(h, z, o, two, three, rows, x, y, x)[empty, one,
        next, last, hr, hx, hy, hx] with ⟨p, hp, first, second, _⟩
    phave assigned : assignment h three p := and_left[hr(p), hp]
    pcases orderedPair_exists(z, p) with ⟨q, encoded⟩
    pcases orderedPair_exists(x, y) with ⟨xy, pair⟩
    phave asked : ∃ t, (packHullWitness R)(z, o, q, t) :=
        ⟨xy, z, p, encoded, or_left[⟨rfl, x, y, first, second, pair⟩]⟩
    pcases closed(three, z, p, q)[fthree, fz, assigned, encoded, asked] with ⟨t, ht, packed⟩
    phave action := (hullWitnessAction_of_packed R)(z, o, z, p, q, t)[encoded, packed]
    pexists t
    pconstructor
    · pexact ht
    · pcases action with ⟨_, u, v, vu, vv, result⟩ | ⟨eq, _⟩ | ⟨step, _⟩
      · psubst valueAt_unique(p, three, z, x, u)[and_left[assigned], zThree, first, vu]
        psubst valueAt_unique(p, three, o, y, v)[and_left[assigned], oThree, second, vv]
        pexact result
      · pexact false_elim[notSame[eq]]
      · pexact false_elim[empty(o)[successor_mem_self(o, z)[step]]]
  · pconstructor
    · pintro u hu ⟨y, given⟩
      pcases assignment_successor_empty(h, z, o, u)[empty, one, hu] with ⟨p, assigned, first⟩
      pcases orderedPair_exists(o, p) with ⟨q, encoded⟩
      phave asked : ∃ t, (packHullWitness R)(z, o, q, t) :=
          ⟨y, o, p, encoded, or_right[or_left[⟨rfl, u, first, given⟩]]⟩
      pcases closed(o, o, p, q)[fo, fo, assigned, encoded, asked] with ⟨t, ht, packed⟩
      phave action := (hullWitnessAction_of_packed R)(z, o, o, p, q, t)[encoded, packed]
      pexists t
      pconstructor
      · pexact ht
      · pcases action with ⟨eq, _⟩ | ⟨_, v, vv, related⟩ | ⟨step, _⟩
        · pexact false_elim[notSame[eq_symm[eq]]]
        · psubst valueAt_unique(p, o, z, u, v)[and_left[assigned], zo, first, vv]
          pexact related
        · pexact false_elim[not_mem_self(o)[successor_mem_self(o, o)[step]]]
    · pintro n p fn row
      pcases successor_exists(o) with ⟨two, step⟩
      phave fTwo : finiteOrdinal two := finiteOrdinal_successor(o, two)[fo, step]
      pcases orderedPair_exists(two, p) with ⟨q, encoded⟩
      phave asked : ∃ t, (packHullWitness R)(z, o, q, t) :=
          ⟨p, two, p, encoded, or_right[or_right[⟨step, rfl⟩]]⟩
      pcases closed(n, two, p, q)[fn, fTwo, row, encoded, asked] with ⟨t, ht, packed⟩
      phave action := (hullWitnessAction_of_packed R)(z, o, two, p, q, t)[encoded, packed]
      phave member : o ∈ two := successor_mem_self(o, two)[step]
      pcases action with ⟨same, _⟩ | ⟨same, _⟩ | ⟨_, same⟩
      · prw [same] at member
        pexact false_elim[empty(o)[member]]
      · prw [same] at member
        pexact false_elim[not_mem_self(o)[member]]
      · prw [same] at ht
        pexact ht

/-- Closure under the packed binary query supplies witnesses for both parameters. -/
fol_theorem witnessClosed_of_packWitnessQuery (R : formula of 3) : ZF ⊢ ∀ h,
    pairClosed(h) → (hullWitnessClosed (fun p y => (packWitnessQuery R)(p, y)))(h) →
    ∀ u v, u ∈ h → v ∈ h → (∃ y, R(u, v, y)) → ∃ y, y ∈ h ∧ R(u, v, y) := by
  pintro h pairs closed u v hu hv ⟨x, given⟩
  pcases pairs(u, v)[hu, hv] with ⟨p, hp, encoded⟩
  pcases closed(p)[hp, ⟨x, u, v, encoded, given⟩] with ⟨y, hy, a, b, actual, witness⟩
  pcases orderedPair_inj(u, v, a, b, p)[encoded, actual] with ⟨left, right⟩
  psubst left
  psubst right
  pexact ⟨y, hy, witness⟩

/-- A pair-closed hull containing both tags can recover either of two combined queries. -/
fol_theorem witnessClosed_of_combineWitnessQueries (P : formula of 2) (Q : formula of 2) :
    ZF ⊢ ∀ h z o, pairClosed(h) → z ∈ h → o ∈ h → empty z → ¬ empty o →
      (hullWitnessClosed (fun p y => (combineWitnessQueries P Q p y)))(h) →
      (hullWitnessClosed P)(h) ∧ (hullWitnessClosed Q)(h) := by
  pintro h z o pairs hz ho empty nonempty closed
  phave unpacked : ∀ t u, t ∈ h → u ∈ h →
      (∃ y, (taggedWitnessQuery P Q)(t, u, y)) →
      ∃ y, y ∈ h ∧ (taggedWitnessQuery P Q)(t, u, y) :=
      (witnessClosed_of_packWitnessQuery
        (fun t u y => (taggedWitnessQuery P Q)(t, u, y)))(h)[pairs, closed]
  pconstructor
  · pintro u hu ⟨x, given⟩
    pcases unpacked(z, u)[hz, hu, ⟨x, or_left[⟨empty, given⟩]⟩] with ⟨y, hy, tagged⟩
    pcases tagged with ⟨_, witness⟩ | ⟨denied, _⟩
    · pexact ⟨y, hy, witness⟩
    · pexact false_elim[denied[empty]]
  · pintro u hu ⟨x, given⟩
    pcases unpacked(o, u)[ho, hu, ⟨x, or_right[⟨nonempty, given⟩]⟩] with ⟨y, hy, tagged⟩
    pcases tagged with ⟨denied, _⟩ | ⟨_, witness⟩
    · pexact false_elim[nonempty[denied]]
    · pexact ⟨y, hy, witness⟩

/-- The witness query on three parameters packs the first two before adding the third. -/
fol_theorem witnessClosed_of_triple_query (R : formula of 4) : ZF ⊢ ∀ h,
    pairClosed(h) →
    (hullWitnessClosed (fun p y => (packWitnessQuery (fun t w z =>
      ∃ u v, orderedPair u v t ∧ R(u, v, w, z)))(p, y)))(h) →
    ∀ u v w, u ∈ h → v ∈ h → w ∈ h → (∃ y, R(u, v, w, y)) →
      ∃ y, y ∈ h ∧ R(u, v, w, y) := by
  pintro h pairs closed u v w hu hv hw ⟨x, given⟩
  pcases pairs(u, v)[hu, hv] with ⟨p, hp, encoded⟩
  phave atPairs : ∀ t r, t ∈ h → r ∈ h →
      (∃ y a b, orderedPair a b t ∧ R(a, b, r, y)) →
      ∃ y, y ∈ h ∧ ∃ a b, orderedPair a b t ∧ R(a, b, r, y) :=
      (witnessClosed_of_packWitnessQuery
        (fun t r y => ∃ a b, orderedPair a b t ∧ R(a, b, r, y)))(h)[pairs, closed]
  pcases atPairs(p, w)[hp, hw, ⟨x, u, v, encoded, given⟩] with ⟨y, hy, a, b, actual, related⟩
  pcases orderedPair_inj(u, v, a, b, p)[encoded, actual] with ⟨left, right⟩
  psubst left
  psubst right
  pexact ⟨y, hy, related⟩

end ZF

/-!
## Reflected witness levels and small packed hulls in ZFL
- `ZFL.exists_level_bounding_tuple_witnesses` uses Levy reflection to find a constructible level
  containing witnesses for all realized tuple queries over a set.
- `ZFL.exists_small_witness_hull` iterates reflected witness levels and canonical level selectors
  along `ω` to close a seed under a tuple query while keeping size at most `k`.
- `ZFL.exists_small_packed_hull` produces a pair-closed, finite-assignment-closed hull of size at
  most `k` closed under any chosen witness query `R`.
-/

namespace SetTheory

/-- A query pairs a natural number with a finite tuple of elements of a. -/
fol_def finiteTupleQuery over SetTheory : formula of 2 := fun a q =>
  ∃ n e p, finiteOrdinal n ∧ finiteOrdinal e ∧ assignment a n p ∧ orderedPair e p q

/-- The set v supplies a witness for every realized query on tuples from u. -/
fol_def boundsTupleWitnesses over SetTheory (P : formula of 2) : formula of 2 := fun u v =>
  ∀ q, finiteTupleQuery(u, q) → (∃ y, P(q, y)) → ∃ y, y ∈ v ∧ P(q, y)

end SetTheory

namespace ZF

open SetTheory

fol_theorem exists_tuple_query_set : ZF ⊢ ∀ a, ∃ c, ∀ q, q ∈ c ↔ finiteTupleQuery(a, q) := by
  pintro a
  pcases exists_omega with ⟨w, numbers⟩
  pcases exists_finiteAssignmentSet(a) with ⟨t, tuples⟩
  pcases exists_cartesianProduct(w, t) with ⟨c, product⟩
  pexists c
  pintro q
  pconstructor
  · pintro hq
    pcases and_left[product(q), hq] with ⟨e, p, he, hp, pair⟩
    pcases and_left[tuples(p), hp] with ⟨n, hn, ap⟩
    pexact ⟨n, e, p, hn, and_left[numbers(e), he], ap, pair⟩
  · pintro ⟨n, e, p, hn, he, ap, pair⟩
    pexact and_right[product(q), ⟨e, p, and_right[numbers(e), he], and_right[tuples(p), ⟨n, hn,
        ap⟩], pair⟩]

/-- A finite tuple in a limit level takes all of its values in a set belonging to the level. -/
fol_theorem assignment_bounded_in_limit_level : ZF ⊢ ∀ d a n p, limitOrdinal d →
    constructibleLevel d a → finiteOrdinal n → assignment a n p →
    ∃ u, u ∈ a ∧ assignment u n p := by
  pintro d a n p lim level hn row
  phave stages : ∃ h, functionOn h d ∧
      ∀ i u, i ∈ d → (valueAt h i u ↔ constructibleLevel i u)
  · papply collect_constructible_levels(d)
    pintro i hi
    pexact exists_level(i)[ordinal_of_mem(d, i)[and_left[lim], hi]]
  pcases stages with ⟨h, graph, values⟩
  phave members := mem_limit_level_iff(d, a)[lim, level]
  phave captured : ∃ i u, i ∈ d ∧ valueAt h i u ∧ assignment u n p
  · papply assignment_captured_by_stage(d, h, a, n, p)[and_left[lim], and_left[and_right[lim]],
        graph]
    · pintro i j u v hi hj ij iu jv
      phave lv : constructibleLevel j v := and_left[values(j, v)[hj], jv]
      pexact and_right[level_transitive_and_contains_earlier(j, v)[lv]](i, u)[ij,
          and_left[values(i, u)[hi], iu]]
    · pintro x hx
      pcases and_left[members(x), hx] with ⟨i, u, hi, lu, xu⟩
      pexact ⟨i, u, hi, and_right[values(i, u)[hi], lu], xu⟩
    · pexact hn
    · pexact row
  pcases captured with ⟨i, u, hi, iu, small⟩
  phave lu : constructibleLevel i u := and_left[values(i, u)[hi], iu]
  pcases inductiveSet_of_limitOrdinal(d)[lim] with ⟨_, next⟩
  pcases next(i)[hi] with ⟨j, hj, succ⟩
  pcases exists_level_successor(i, j, u)[succ, lu] with ⟨v, lv, defs⟩
  phave uv : u ∈ v := and_right[defs(u), definableSubset_self(u)]
  pexact ⟨u, and_right[members(u), ⟨j, v, hj, lv, uv⟩], small⟩

end ZF

namespace ZFL

open SetTheory

fol_theorem exists_boundsTupleWitnesses (P : formula of 2) : ZFL ⊢ ∀ u,
    ∃ v, (boundsTupleWitnesses P)(u, v) := by
  pintro u
  pcases ZF.exists_tuple_query_set(u) with ⟨c, queries⟩
  pcases (ZF.exists_level_with_witnesses P)(c) with ⟨i, v, _, supplies⟩
  pexists v
  pintro q query ⟨y, hy⟩
  pexact supplies(q)[and_right[queries(q), query], ⟨y, ZFL.all_constructible(y), hy⟩]

fol_theorem exists_level_bounding_tuple_witnesses (P : formula of 2) : ZFL ⊢ ∀ seed,
    ∃ a, subset seed a ∧ (boundsTupleWitnesses P)(a, a) := by
  pintro seed
  phave cover : ∃ i u, constructibleLevel i u ∧ subset seed u
  · papply ZF.exists_level_covering(seed)
    pintro x hx
    pexact ZFL.all_constructible(x)
  pcases cover with ⟨i, u, lu, cover⟩
  phave reflected : ∃ d a, limitOrdinal d ∧ i ∈ d ∧ constructibleLevel d a ∧
      ∀ x, x ∈ a → (∃ v, L(v) ∧ (boundsTupleWitnesses P)(x, v)) →
        ∃ v, v ∈ a ∧ (boundsTupleWitnesses P)(x, v) :=
      (ZF.exists_witness_closed_level (fun x v => (boundsTupleWitnesses P)(x, v)))(i)[and_left[lu]]
  pcases reflected with ⟨d, a, lim, earlier, la, closed⟩
  pcases ZF.level_transitive_and_contains_earlier(d, a)[la] with ⟨trans, includes⟩
  pexists a
  pconstructor
  · pintro x hx
    pexact includes(i, u)[earlier, lu](x)[cover(x)[hx]]
  · pintro q ⟨n, e, p, hn, he, row, pair⟩ found
    pcases ZF.assignment_bounded_in_limit_level(d, a, n, p)[lim, la, hn, row]
        with ⟨b, hb, brow⟩
    pcases (exists_boundsTupleWitnesses P)(b) with ⟨w, hw⟩
    pcases closed(b)[hb, ⟨w, ZFL.all_constructible(w), hw⟩] with ⟨v, va, supplies⟩
    pcases supplies(q)[⟨n, e, p, hn, he, brow, pair⟩, found] with ⟨y, yv, py⟩
    pexact ⟨y, trans(v, y)[va, yv], py⟩

/-- A seed of size at most κ extends to a set of the same cardinal bound containing a
witness to every realized definable query on its finite tuples. -/
fol_theorem exists_small_witness_hull (P : formula of 2) : ZFL ⊢ ∀ seed k,
    cardinal(k) → infinite(k) → injectsInto(seed, k) →
    ∃ h, subset seed h ∧ injectsInto(h, k) ∧ ∀ n e p q,
      finiteOrdinal n → finiteOrdinal e → assignment h n p → orderedPair e p q →
      (∃ y, P(q, y)) → ∃ y, y ∈ h ∧ P(q, y) := by
  pintro seed k ck inf size
  pcases (exists_level_bounding_tuple_witnesses P)(seed) with ⟨a, seedSub, supplies⟩
  pcases ZF.exists_tuple_query_set(a) with ⟨c, queries⟩
  pcases (ZF.separate (fun z q => ∃ y, P(q, y)))(c) with ⟨d, domain⟩
  phave selected : ∃ f, functionOn f d ∧
      ∀ q y, q ∈ d → valueAt f q y → y ∈ a ∧ P(q, y)
  · papply (ZFC.exists_choice_graph P)(d, a)
    pintro q hq
    pcases and_left[domain(q), hq] with ⟨qc, found⟩
    pexact supplies(q)[and_left[queries(q), qc], found]
  pcases selected with ⟨f, graph, picks⟩
  phave hull : ∃ h, subset seed h ∧ subset h a ∧ injectsInto(h, k) ∧
      ∀ n e p q x, finiteOrdinal n → finiteOrdinal e → assignment h n p →
        orderedPair e p q → q ∈ d ∧ valueAt f q x → x ∈ a → x ∈ h
  · papply (ZFC.exists_small_skolem_closed
        (fun q x => q ∈ d ∧ valueAt f q x))(a, seed, k)[ck, inf, seedSub, size]
    pintro q x y ⟨hq, fx⟩ ⟨_, fy⟩
    pexact ZF.valueAt_unique(f, d, q, x, y)[graph, hq, fx, fy]
  pcases hull with ⟨h, sh, ha, hk, closed⟩
  pexists h
  pconstructor
  · pexact sh
  pconstructor
  · pexact hk
  pintro n e p q hn he row pair found
  phave rowInA : assignment a n p := ZF.assignment_of_subset(h, a, n, p)[ha, row]
  phave hq : q ∈ d := and_right[domain(q), ⟨and_right[queries(q), ⟨n, e, p, hn, he, rowInA, pair⟩],
      found⟩]
  pcases and_right[graph](q)[hq] with ⟨y, fy, _⟩
  pcases picks(q, y)[hq, fy] with ⟨ya, py⟩
  pexact ⟨y, closed(n, e, p, q, y)[hn, he, row, pair, ⟨hq, fy⟩, ya], py⟩

/-- A small hull can satisfy the pairing, assignment, and unary witness requirements together. -/
fol_theorem exists_small_packed_hull (R : formula of 2) : ZFL ⊢ ∀ seed k,
    cardinal(k) → infinite(k) → injectsInto(seed, k) →
    ∃ h, subset seed h ∧ injectsInto(h, k) ∧ pairClosed(h) ∧
      (hullWitnessClosed R)(h) ∧ finiteAssignmentClosed(h) := by
  pintro seed k ck inf size
  pcases ZF.emptySet with ⟨z, empty⟩
  pcases ZF.successor_exists(z) with ⟨o, succ⟩
  phave hull : ∃ h, subset seed h ∧ injectsInto(h, k) ∧
      (rawWitnessClosed (fun q x => (packHullWitness R)(z, o, q, x)))(h) :=
      (exists_small_witness_hull
        (fun q x => (packHullWitness R)(z, o, q, x)))(seed, k)[ck, inf, size]
  pcases hull with ⟨h, sub, bound, closed⟩
  pexact ⟨h, sub, bound, (ZF.pairClosed_witnessClosed_of_raw R)(h, z, o)[empty, succ, closed]⟩

end ZFL

end FOL

end
