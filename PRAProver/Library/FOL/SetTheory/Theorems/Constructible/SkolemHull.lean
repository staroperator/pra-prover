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
  ∀ u v, u ∈ h → v ∈ h → ∃ p, p ∈ h ∧ orderedPair(u, v, p)

/-- Every finite assignment taking values in h belongs to h. -/
fol_def finiteAssignmentClosed over SetTheory : formula of 1 := fun h =>
  ∀ n p, finiteOrdinal(n) → assignment(h, n, p) → p ∈ h

/-- A query indexed by a finite formula code and a finite row in h has a witness in h
whenever it has a witness. -/
fol_def rawWitnessClosed over SetTheory (Q : formula of 2) : formula of 1 := fun h =>
  ∀ n e p q, finiteOrdinal(n) → finiteOrdinal(e) → assignment(h, n, p) →
    orderedPair(e, p, q) → (∃ x, Q(q, x)) → ∃ x, x ∈ h ∧ Q(q, x)

/-- Tag zero asks for the pair of the first two entries. Tag one asks for an R-witness
at the first entry. Tag two asks for the assignment itself. -/
fol_def hullWitnessAction over SetTheory (R : formula of 2) : formula of 5 :=
  fun z o e p x =>
    (e = z ∧ ∃ u v, valueAt(p, z, u) ∧ valueAt(p, o, v) ∧ orderedPair(u, v, x)) ∨
    (e = o ∧ ∃ u, valueAt(p, z, u) ∧ R(u, x)) ∨ (successor(o, e) ∧ x = p)

/-- Read the tag and the row from the query and apply the indicated witness requirement. -/
fol_def packHullWitness over SetTheory (R : formula of 2) : formula of 4 :=
  fun z o q x => ∃ e p, orderedPair(e, p, q) ∧ (hullWitnessAction R)(z, o, e, p, x)

end SetTheory

namespace ZF

open SetTheory

/-- Ordered-pair coordinates determine the tag and row of a packed query. -/
fol_theorem hullWitnessAction_of_packed (R : formula of 2) : ZF ⊢ ∀ z o e p q x,
    orderedPair(e, p, q) → (packHullWitness R)(z, o, q, x) →
    (hullWitnessAction R)(z, o, e, p, x) := by
  pintro z o e p q x pair packed
  pcases packed with ⟨t, s, encoded, action⟩
  phave same : e = t ∧ p = s
  · papply orderedPair_inj[e, p, t, s, q]
    · pexact pair
    · pexact encoded
  pcases same with ⟨tag, row⟩
  psubst tag
  psubst row
  pexact action

/-- The tagged queries give pairing, witnesses for R, and the finite assignments. -/
fol_theorem pairClosed_witnessClosed_of_raw (R : formula of 2) : ZF ⊢ ∀ h z o,
    empty(z) → successor(z, o) →
    (rawWitnessClosed (fun q x => (packHullWitness R)(z, o, q, x)))(h) →
    pairClosed(h) ∧ (hullWitnessClosed R)(h) ∧ finiteAssignmentClosed(h) := by
  pintro h z o empty one closed
  phave fz : finiteOrdinal(z)
  · papply finiteOrdinal_empty[z]
    pexact empty
  phave fo : finiteOrdinal(o)
  · papply finiteOrdinal_successor[z, o]
    · pexact fz
    · pexact one
  phave zo : z ∈ o
  · papply successor_mem_self[z, o]
    pexact one
  phave notSame : ¬ (z = o)
  · pintro eq
    prw [← eq] at zo
    papply empty[z]
    pexact zo
  pconstructor
  · pintro x y hx hy
    pcases successor_exists[o] with ⟨two, next⟩
    pcases successor_exists[two] with ⟨three, last⟩
    phave fthree : finiteOrdinal(three)
    · papply finiteOrdinal_successor[two, three]
      · papply finiteOrdinal_successor[o, two]
        · pexact fo
        · pexact next
      · pexact last
    phave zThree : z ∈ three
    · papply last[z]
      pleft
      papply next[z]
      pleft
      pexact zo
    phave oThree : o ∈ three
    · papply last[o]
      pleft
      papply successor_mem_self[o, two]
      pexact next
    pcases assignmentSet_exists[h, three] with ⟨rows, hr⟩
    phave tuple : ∃ p, p ∈ rows ∧ valueAt(p, z, x) ∧ valueAt(p, o, y) ∧ valueAt(p, two, x)
    · papply assignmentSet_realize_three[h, z, o, two, three, rows, x, y, x]
      · pexact empty
      · pexact one
      · pexact next
      · pexact last
      · pexact hr
      · pexact hx
      · pexact hy
      · pexact hx
    pcases tuple with ⟨p, hp, first, second, _⟩
    phave assigned : assignment(h, three, p)
    · papply hr[p]
      pexact hp
    pcases orderedPair_exists[z, p] with ⟨q, encoded⟩
    phave found : ∃ t, t ∈ h ∧ (packHullWitness R)(z, o, q, t)
    · papply closed[three, z, p, q]
      · pexact fthree
      · pexact fz
      · pexact assigned
      · pexact encoded
      · pcases orderedPair_exists[x, y] with ⟨t, pair⟩
        pexists t
        pexists z
        pexists p
        pconstructor
        · pexact encoded
        · pleft
          pconstructor
          · prefl
          · pexists x
            pexists y
            pconstructor
            · pexact first
            · pconstructor
              · pexact second
              · pexact pair
    pcases found with ⟨t, ht, packed⟩
    phave action : (hullWitnessAction R)(z, o, z, p, t)
    · papply (hullWitnessAction_of_packed R)[z, o, z, p, q, t]
      · pexact encoded
      · pexact packed
    pexists t
    pconstructor
    · pexact ht
    · pcases action with pair | unary | assignmentTag
      · pcases pair with ⟨_, u, v, vu, vv, result⟩
        pcases assigned with ⟨graph, _⟩
        phave sameX : x = u
        · papply valueAt_unique[p, three, z, x, u]
          · pexact graph
          · pexact zThree
          · pexact first
          · pexact vu
        phave sameY : y = v
        · papply valueAt_unique[p, three, o, y, v]
          · pexact graph
          · pexact oThree
          · pexact second
          · pexact vv
        psubst sameX
        psubst sameY
        pexact result
      · pcases unary with ⟨eq, _⟩
        pexfalso
        papply notSame
        pexact eq
      · pcases assignmentTag with ⟨step, _⟩
        pexfalso
        papply empty[o]
        papply successor_mem_self[o, z]
        pexact step
  · pconstructor
    · pintro u hu existsWitness
      phave tuple : ∃ p, assignment(h, o, p) ∧ valueAt(p, z, u)
      · papply assignment_successor_empty[h, z, o, u]
        · pexact empty
        · pexact one
        · pexact hu
      pcases tuple with ⟨p, assigned, first⟩
      pcases orderedPair_exists[o, p] with ⟨q, encoded⟩
      phave found : ∃ t, t ∈ h ∧ (packHullWitness R)(z, o, q, t)
      · papply closed[o, o, p, q]
        · pexact fo
        · pexact fo
        · pexact assigned
        · pexact encoded
        · pcases existsWitness with ⟨t, related⟩
          pexists t
          pexists o
          pexists p
          pconstructor
          · pexact encoded
          · pright
            pleft
            pconstructor
            · prefl
            · pexists u
              pconstructor
              · pexact first
              · pexact related
      pcases found with ⟨t, ht, packed⟩
      phave action : (hullWitnessAction R)(z, o, o, p, t)
      · papply (hullWitnessAction_of_packed R)[z, o, o, p, q, t]
        · pexact encoded
        · pexact packed
      pexists t
      pconstructor
      · pexact ht
      · pcases action with pair | unary | assignmentTag
        · pcases pair with ⟨eq, _⟩
          pexfalso
          papply notSame
          psymm
          pexact eq
        · pcases unary with ⟨_, v, vv, related⟩
          pcases assigned with ⟨graph, _⟩
          phave same : u = v
          · papply valueAt_unique[p, o, z, u, v]
            · pexact graph
            · pexact zo
            · pexact first
            · pexact vv
          psubst same
          pexact related
        · pcases assignmentTag with ⟨step, _⟩
          pexfalso
          papply not_mem_self[o]
          papply successor_mem_self[o, o]
          pexact step
    · pintro n p fn row
      pcases successor_exists[o] with ⟨two, step⟩
      phave fTwo : finiteOrdinal(two)
      · papply finiteOrdinal_successor[o, two]
        · pexact fo
        · pexact step
      pcases orderedPair_exists[two, p] with ⟨q, encoded⟩
      phave found : ∃ t, t ∈ h ∧ (packHullWitness R)(z, o, q, t)
      · papply closed[n, two, p, q]
        · pexact fn
        · pexact fTwo
        · pexact row
        · pexact encoded
        · pexists p
          pexists two
          pexists p
          pconstructor
          · pexact encoded
          · pright
            pright
            pconstructor
            · pexact step
            · prefl
      pcases found with ⟨t, ht, packed⟩
      phave action : (hullWitnessAction R)(z, o, two, p, t)
      · papply (hullWitnessAction_of_packed R)[z, o, two, p, q, t]
        · pexact encoded
        · pexact packed
      pcases action with pair | unary | assignmentTag
      · pcases pair with ⟨same, _⟩
        pexfalso
        papply empty[o]
        prw [← same]
        papply successor_mem_self[o, two]
        pexact step
      · pcases unary with ⟨same, _⟩
        pexfalso
        papply not_mem_self[o]
        phave member : o ∈ two
        · papply successor_mem_self[o, two]
          pexact step
        prw [same] at member
        pexact member
      · pcases assignmentTag with ⟨_, same⟩
        prw [same] at ht
        pexact ht

/-- Closure under the packed binary query supplies witnesses for both parameters. -/
fol_theorem witnessClosed_of_packWitnessQuery (R : formula of 3) : ZF ⊢ ∀ h,
    pairClosed(h) → (hullWitnessClosed (fun p y => (packWitnessQuery R)(p, y)))(h) →
    ∀ u v, u ∈ h → v ∈ h → (∃ y, R(u, v, y)) → ∃ y, y ∈ h ∧ R(u, v, y) := by
  pintro h pairs closed u v hu hv existsWitness
  phave represented : ∃ p, p ∈ h ∧ orderedPair(u, v, p)
  · papply pairs[u, v]
    · pexact hu
    · pexact hv
  pcases represented with ⟨p, hp, encoded⟩
  phave found : ∃ y, y ∈ h ∧ (packWitnessQuery R)(p, y)
  · papply closed[p]
    · pexact hp
    · pcases existsWitness with ⟨y, related⟩
      pexists y
      pexists u
      pexists v
      pconstructor
      · pexact encoded
      · pexact related
  pcases found with ⟨y, hy, a, b, actual, witness⟩
  phave same : u = a ∧ v = b
  · papply orderedPair_inj[u, v, a, b, p]
    · pexact encoded
    · pexact actual
  pcases same with ⟨left, right⟩
  pexists y
  pconstructor
  · pexact hy
  · psubst left
    psubst right
    pexact witness

/-- A pair-closed hull containing both tags can recover either of two combined queries. -/
fol_theorem witnessClosed_of_combineWitnessQueries (P : formula of 2) (Q : formula of 2) :
    ZF ⊢ ∀ h z o, pairClosed(h) → z ∈ h → o ∈ h → empty(z) → ¬ empty(o) →
      (hullWitnessClosed (fun p y => (combineWitnessQueries P Q)(p, y)))(h) →
      (hullWitnessClosed P)(h) ∧ (hullWitnessClosed Q)(h) := by
  pintro h z o pairs hz ho empty nonempty closed
  phave unpacked : ∀ t u, t ∈ h → u ∈ h →
      (∃ y, (taggedWitnessQuery P Q)(t, u, y)) →
      ∃ y, y ∈ h ∧ (taggedWitnessQuery P Q)(t, u, y)
  · papply (witnessClosed_of_packWitnessQuery (fun t u y => (taggedWitnessQuery P Q)(t, u, y)))[h]
    · pexact pairs
    · pexact closed
  pconstructor
  · pintro u hu witness
    phave found : ∃ y, y ∈ h ∧ (taggedWitnessQuery P Q)(z, u, y)
    · papply unpacked[z, u]
      · pexact hz
      · pexact hu
      · pcases witness with ⟨y, related⟩
        pexists y
        pleft
        pconstructor
        · pexact empty
        · pexact related
    pcases found with ⟨y, hy, tagged⟩
    pexists y
    pconstructor
    · pexact hy
    · pcases tagged with ⟨_, witness⟩ | ⟨denied, _⟩
      · pexact witness
      · pexfalso
        papply denied
        pexact empty
  · pintro u hu witness
    phave found : ∃ y, y ∈ h ∧ (taggedWitnessQuery P Q)(o, u, y)
    · papply unpacked[o, u]
      · pexact ho
      · pexact hu
      · pcases witness with ⟨y, related⟩
        pexists y
        pright
        pconstructor
        · pexact nonempty
        · pexact related
    pcases found with ⟨y, hy, tagged⟩
    pexists y
    pconstructor
    · pexact hy
    · pcases tagged with ⟨denied, _⟩ | ⟨_, witness⟩
      · pexfalso
        papply nonempty
        pexact denied
      · pexact witness

/-- The witness query on three parameters packs the first two before adding the third. -/
fol_theorem witnessClosed_of_triple_query (R : formula of 4) : ZF ⊢ ∀ h,
    pairClosed(h) →
    (hullWitnessClosed (fun p y => (packWitnessQuery (fun t w z =>
      ∃ u v, orderedPair(u, v, t) ∧ R(u, v, w, z)))(p, y)))(h) →
    ∀ u v w, u ∈ h → v ∈ h → w ∈ h → (∃ y, R(u, v, w, y)) →
      ∃ y, y ∈ h ∧ R(u, v, w, y) := by
  pintro h pairs closed u v w hu hv hw existsWitness
  phave represented : ∃ p, p ∈ h ∧ orderedPair(u, v, p)
  · papply pairs[u, v]
    · pexact hu
    · pexact hv
  pcases represented with ⟨p, hp, encoded⟩
  phave atPairs : ∀ t r, t ∈ h → r ∈ h →
      (∃ y a b, orderedPair(a, b, t) ∧ R(a, b, r, y)) →
      ∃ y, y ∈ h ∧ ∃ a b, orderedPair(a, b, t) ∧ R(a, b, r, y)
  · papply (witnessClosed_of_packWitnessQuery
      (fun t r y => ∃ a b, orderedPair(a, b, t) ∧ R(a, b, r, y)))[h]
    · pexact pairs
    · pexact closed
  phave found : ∃ y, y ∈ h ∧ ∃ a b, orderedPair(a, b, p) ∧ R(a, b, w, y)
  · papply atPairs[p, w]
    · pexact hp
    · pexact hw
    · pcases existsWitness with ⟨y, related⟩
      pexists y
      pexists u
      pexists v
      pconstructor
      · pexact encoded
      · pexact related
  pcases found with ⟨y, hy, a, b, actual, related⟩
  phave same : u = a ∧ v = b
  · papply orderedPair_inj[u, v, a, b, p]
    · pexact encoded
    · pexact actual
  pcases same with ⟨left, right⟩
  pexists y
  pconstructor
  · pexact hy
  · psubst left
    psubst right
    pexact related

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
  ∃ n e p, finiteOrdinal(n) ∧ finiteOrdinal(e) ∧ assignment(a, n, p) ∧ orderedPair(e, p, q)

/-- The set v supplies a witness for every realized query on tuples from u. -/
fol_def boundsTupleWitnesses over SetTheory (P : formula of 2) : formula of 2 := fun u v =>
  ∀ q, finiteTupleQuery(u, q) → (∃ y, P(q, y)) → ∃ y, y ∈ v ∧ P(q, y)

end SetTheory

namespace ZF

open SetTheory

fol_theorem exists_tuple_query_set : ZF ⊢ ∀ a, ∃ c, ∀ q, q ∈ c ↔ finiteTupleQuery(a, q) := by
  pintro a
  pcases exists_omega with ⟨w, numbers⟩
  pcases exists_finiteAssignmentSet[a] with ⟨t, tuples⟩
  pcases exists_cartesianProduct[w, t] with ⟨c, product⟩
  pexists c
  pintro q
  pconstructor
  · pintro hq
    phave coords : ∃ e p, e ∈ w ∧ p ∈ t ∧ orderedPair(e, p, q)
    · papply product[q]
      pexact hq
    pcases coords with ⟨e, p, he, hp, pair⟩
    phave row : ∃ n, finiteOrdinal(n) ∧ assignment(a, n, p)
    · papply tuples[p]
      pexact hp
    pcases row with ⟨n, hn, ap⟩
    pexists n
    pexists e
    pexists p
    pconstructor
    · pexact hn
    · pconstructor
      · papply numbers[e]
        pexact he
      · pconstructor
        · pexact ap
        · pexact pair
  · pintro query
    pcases query with ⟨n, e, p, hn, he, ap, pair⟩
    papply product[q]
    pexists e
    pexists p
    pconstructor
    · papply numbers[e]
      pexact he
    · pconstructor
      · papply tuples[p]
        pexists n
        pconstructor
        · pexact hn
        · pexact ap
      · pexact pair

/-- A finite tuple in a limit level takes all of its values in a set belonging to the level. -/
fol_theorem assignment_bounded_in_limit_level : ZF ⊢ ∀ d a n p, limitOrdinal(d) →
    constructibleLevel(d, a) → finiteOrdinal(n) → assignment(a, n, p) →
    ∃ u, u ∈ a ∧ assignment(u, n, p) := by
  pintro d a n p lim level hn row
  phave stages : ∃ h, functionOn(h, d) ∧
      ∀ i u, i ∈ d → (valueAt(h, i, u) ↔ constructibleLevel(i, u))
  · papply collect_constructible_levels[d]
    pintro i hi
    papply exists_level[i]
    papply ordinal_of_mem[d, i]
    · pcases lim with ⟨ord, _⟩
      pexact ord
    · pexact hi
  pcases stages with ⟨h, graph, values⟩
  phave members : ∀ x, x ∈ a ↔ ∃ i u, i ∈ d ∧ constructibleLevel(i, u) ∧ x ∈ u
  · papply mem_limit_level_iff[d, a]
    · pexact lim
    · pexact level
  phave captured : ∃ i u, i ∈ d ∧ valueAt(h, i, u) ∧ assignment(u, n, p)
  · papply assignment_captured_by_stage[d, h, a, n, p]
    · pcases lim with ⟨ord, _⟩
      pexact ord
    · pcases lim with ⟨_, inhabited, _⟩
      pexact inhabited
    · pexact graph
    · pintro i j u v hi hj ij iu jv
      phave lv : constructibleLevel(j, v)
      · papply values[j, v]
        · pexact hj
        · pexact jv
      phave facts : transitive(v) ∧ ∀ i u, i ∈ j → constructibleLevel(i, u) → subset(u, v)
      · papply level_transitive_and_contains_earlier[j, v]
        pexact lv
      pcases facts with ⟨_, includes⟩
      papply includes[i, u]
      · pexact ij
      · papply values[i, u]
        · pexact hi
        · pexact iu
    · pintro x hx
      phave stage : ∃ i u, i ∈ d ∧ constructibleLevel(i, u) ∧ x ∈ u
      · papply members[x]
        pexact hx
      pcases stage with ⟨i, u, hi, lu, xu⟩
      pexists i
      pexists u
      pconstructor
      · pexact hi
      · pconstructor
        · papply values[i, u]
          · pexact hi
          · pexact lu
        · pexact xu
    · pexact hn
    · pexact row
  pcases captured with ⟨i, u, hi, iu, small⟩
  phave lu : constructibleLevel(i, u)
  · papply values[i, u]
    · pexact hi
    · pexact iu
  phave ind : inductiveSet(d)
  · papply inductiveSet_of_limitOrdinal[d]
    pexact lim
  pcases ind with ⟨_, next⟩
  phave later : ∃ j, j ∈ d ∧ successor(i, j)
  · papply next[i]
    pexact hi
  pcases later with ⟨j, hj, succ⟩
  phave existsLevel : ∃ v, constructibleLevel(j, v) ∧ definablePowerset(u, v)
  · papply exists_level_successor[i, j, u]
    · pexact succ
    · pexact lu
  pcases existsLevel with ⟨v, lv, defs⟩
  pexists u
  pconstructor
  · papply members[u]
    pexists j
    pexists v
    pconstructor
    · pexact hj
    · pconstructor
      · pexact lv
      · papply defs[u]
        pexact definableSubset_self[u]
  · pexact small

end ZF

namespace ZFL

open SetTheory

fol_theorem exists_boundsTupleWitnesses (P : formula of 2) : ZFL ⊢ ∀ u,
    ∃ v, (boundsTupleWitnesses P)(u, v) := by
  pintro u
  pcases ZF.exists_tuple_query_set[u] with ⟨c, queries⟩
  pcases (ZF.exists_level_with_witnesses P)[c] with ⟨i, v, _, supplies⟩
  pexists v
  pintro q query found
  papply supplies[q]
  · papply queries[q]
    pexact query
  · pcases found with ⟨y, hy⟩
    pexists y
    pconstructor
    · pexact ZFL.all_constructible[y]
    · pexact hy

fol_theorem exists_level_bounding_tuple_witnesses (P : formula of 2) : ZFL ⊢ ∀ seed,
    ∃ a, subset(seed, a) ∧ (boundsTupleWitnesses P)(a, a) := by
  pintro seed
  phave cover : ∃ i u, constructibleLevel(i, u) ∧ subset(seed, u)
  · papply ZF.exists_level_covering[seed]
    pintro x hx
    pexact ZFL.all_constructible[x]
  pcases cover with ⟨i, u, lu, cover⟩
  phave reflected : ∃ d a, limitOrdinal(d) ∧ i ∈ d ∧ constructibleLevel(d, a) ∧
      ∀ x, x ∈ a → (∃ v, L(v) ∧ (boundsTupleWitnesses P)(x, v)) →
        ∃ v, v ∈ a ∧ (boundsTupleWitnesses P)(x, v)
  · papply (ZF.exists_witness_closed_level (fun x v => (boundsTupleWitnesses P)(x, v)))[i]
    pcases lu with ⟨oi, _⟩
    pexact oi
  pcases reflected with ⟨d, a, lim, earlier, la, closed⟩
  phave facts : transitive(a) ∧ ∀ j t, j ∈ d → constructibleLevel(j, t) → subset(t, a)
  · papply ZF.level_transitive_and_contains_earlier[d, a]
    pexact la
  pcases facts with ⟨trans, includes⟩
  pexists a
  pconstructor
  · phave sub : subset(u, a)
    · papply includes[i, u]
      · pexact earlier
      · pexact lu
    pintro x hx
    papply sub[x]
    papply cover[x]
    pexact hx
  · pintro q query found
    pcases query with ⟨n, e, p, hn, he, row, pair⟩
    phave smaller : ∃ b, b ∈ a ∧ assignment(b, n, p)
    · papply ZF.assignment_bounded_in_limit_level[d, a, n, p]
      · pexact lim
      · pexact la
      · pexact hn
      · pexact row
    pcases smaller with ⟨b, hb, brow⟩
    phave bound : ∃ v, v ∈ a ∧ (boundsTupleWitnesses P)(b, v)
    · papply closed[b]
      · pexact hb
      · pcases (exists_boundsTupleWitnesses P)[b] with ⟨v, hv⟩
        pexists v
        pconstructor
        · pexact ZFL.all_constructible[v]
        · pexact hv
    pcases bound with ⟨v, va, supplies⟩
    phave result : ∃ y, y ∈ v ∧ P(q, y)
    · papply supplies[q]
      · pexists n
        pexists e
        pexists p
        pconstructor
        · pexact hn
        · pconstructor
          · pexact he
          · pconstructor
            · pexact brow
            · pexact pair
      · pexact found
    pcases result with ⟨y, yv, py⟩
    pexists y
    pconstructor
    · papply trans[v, y]
      · pexact va
      · pexact yv
    · pexact py

/-- A seed of size at most κ extends to a set of the same cardinal bound containing a
witness to every realized definable query on its finite tuples. -/
fol_theorem exists_small_witness_hull (P : formula of 2) : ZFL ⊢ ∀ seed k,
    cardinal(k) → infinite(k) → injectsInto(seed, k) →
    ∃ h, subset(seed, h) ∧ injectsInto(h, k) ∧ ∀ n e p q,
      finiteOrdinal(n) → finiteOrdinal(e) → assignment(h, n, p) → orderedPair(e, p, q) →
      (∃ y, P(q, y)) → ∃ y, y ∈ h ∧ P(q, y) := by
  pintro seed k ck inf size
  pcases (exists_level_bounding_tuple_witnesses P)[seed] with ⟨a, seedSub, supplies⟩
  pcases ZF.exists_tuple_query_set[a] with ⟨c, queries⟩
  phave dom : ∃ d, ∀ q, q ∈ d ↔ (q ∈ c ∧ ∃ y, P(q, y))
  · papply (ZF.separate (fun z q => ∃ y, P(q, y)))[c]
  pcases dom with ⟨d, domain⟩
  phave selected : ∃ f, functionOn(f, d) ∧
      ∀ q y, q ∈ d → valueAt(f, q, y) → y ∈ a ∧ P(q, y)
  · papply (ZFC.exists_choice_graph P)[d, a]
    pintro q hq
    phave data : q ∈ c ∧ ∃ y, P(q, y)
    · papply domain[q]
      pexact hq
    pcases data with ⟨qc, found⟩
    papply supplies[q]
    · papply queries[q]
      pexact qc
    · pexact found
  pcases selected with ⟨f, graph, picks⟩
  phave hull : ∃ h, subset(seed, h) ∧ subset(h, a) ∧ injectsInto(h, k) ∧
      ∀ n e p q x, finiteOrdinal(n) → finiteOrdinal(e) → assignment(h, n, p) →
        orderedPair(e, p, q) → (q ∈ d ∧ valueAt(f, q, x)) → x ∈ a → x ∈ h
  · papply (ZFC.exists_small_skolem_closed (fun q x => q ∈ d ∧ valueAt(f, q, x)))[a, seed, k]
    · pexact ck
    · pexact inf
    · pexact seedSub
    · pexact size
    · pintro q x y left right
      pcases left with ⟨hq, fx⟩
      pcases right with ⟨_, fy⟩
      papply ZF.valueAt_unique[f, d, q, x, y]
      · pexact graph
      · pexact hq
      · pexact fx
      · pexact fy
  pcases hull with ⟨h, sh, ha, hk, closed⟩
  pexists h
  pconstructor
  · pexact sh
  · pconstructor
    · pexact hk
    · pintro n e p q hn he row pair found
      phave hq : q ∈ d
      · papply domain[q]
        pconstructor
        · papply queries[q]
          pexists n
          pexists e
          pexists p
          pconstructor
          · pexact hn
          · pconstructor
            · pexact he
            · pconstructor
              · papply ZF.assignment_of_subset[h, a, n, p]
                · pexact ha
                · pexact row
              · pexact pair
        · pexact found
      phave total : ∃ y, valueAt(f, q, y) ∧ ∀ z, valueAt(f, q, z) → z = y
      · pcases graph with ⟨_, total⟩
        papply total[q]
        pexact hq
      pcases total with ⟨y, fy, _⟩
      phave chosen : y ∈ a ∧ P(q, y)
      · papply picks[q, y]
        · pexact hq
        · pexact fy
      pcases chosen with ⟨ya, py⟩
      pexists y
      pconstructor
      · papply closed[n, e, p, q, y]
        · pexact hn
        · pexact he
        · pexact row
        · pexact pair
        · pconstructor
          · pexact hq
          · pexact fy
        · pexact ya
      · pexact py

/-- A small hull can satisfy the pairing, assignment, and unary witness requirements together. -/
fol_theorem exists_small_packed_hull (R : formula of 2) : ZFL ⊢ ∀ seed k,
    cardinal(k) → infinite(k) → injectsInto(seed, k) →
    ∃ h, subset(seed, h) ∧ injectsInto(h, k) ∧ pairClosed(h) ∧
      (hullWitnessClosed R)(h) ∧ finiteAssignmentClosed(h) := by
  pintro seed k ck inf size
  pcases ZF.emptySet with ⟨z, empty⟩
  pcases ZF.successor_exists[z] with ⟨o, succ⟩
  phave hull : ∃ h, subset(seed, h) ∧ injectsInto(h, k) ∧
      (rawWitnessClosed (fun q x => (packHullWitness R)(z, o, q, x)))(h)
  · papply (exists_small_witness_hull (fun q x => (packHullWitness R)(z, o, q, x)))[seed, k]
    · pexact ck
    · pexact inf
    · pexact size
  pcases hull with ⟨h, sub, bound, closed⟩
  pexists h
  pconstructor
  · pexact sub
  · pconstructor
    · pexact bound
    · papply (ZF.pairClosed_witnessClosed_of_raw R)[h, z, o]
      · pexact empty
      · pexact succ
      · pexact closed

end ZFL

end FOL

end
