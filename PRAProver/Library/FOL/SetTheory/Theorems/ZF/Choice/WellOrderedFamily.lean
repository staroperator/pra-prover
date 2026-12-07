module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Arithmetic
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Weak

/-!
# Choice for well-ordered families in ZF

`ACWO` asserts that every family of nonempty sets that injects into an ordinal has a choice
function. This module places `ACWO` among the other choice principles: the axiom of choice
gives `ACWO`, `ACWO` gives countable choice and dependent choice, and the partition principle
`PP` gives `ACWO`. So `ZF` proves `PP → DC`.

Each consequence of `ACWO` is proved in `ZF` with `ACWO` as a hypothesis, placed after the
universal quantifiers of the statement.

The proof of `ACWO → DC` assigns ordinals to the members of a set `a` with a relation `r`. A
rank witness is a set `t` of pairs `(x, i)` that injects into an ordinal, where each pair
promises that `x` has rank at least `i`: for every `j` below `i`, some pair `(y, l)` in `t` has
`x` related to `y` and `j ≤ l`. When no nonempty well-orderable subset of `a` is closed under
taking a related member, the ordinals in rank witnesses are bounded. Take the least ordinal `d`
that some member `x` does not reach in any rank witness, and a member `y` related to `x`.
`ACWO` selects, for every `j` below `d`, a rank witness in which `y` reaches `j`. Their union
with the pair `(x, d)` is a rank witness in which `x` reaches `d`, a contradiction.

The proof of `PP → ACWO` is an induction on the index ordinal. At a limit ordinal `d`, each
earlier index `i` has a choice function for the members with index below `i`. Give the choice
functions of level `i` the weight `l_i`, an ordinal too large to inject into the choice
functions of earlier levels with their weights. The pairs of a choice function and an ordinal
below its weight map onto the pairs `(i, z)` with `z` below `l_i`, so `PP` injects the second
set into the first. This injection sends some pair `(i, z)` to a choice function of level at
least `i`, and the least such `z` selects one choice function for every `i`.
-/

set_option pra.maxDepth 4096

pra

namespace FOL

namespace SetTheory

/-- `t` is a set of pairs `(x, i)` of a member `x` of `a` and an ordinal `i`, it injects into
an ordinal, and each pair promises that `x` has rank at least `i` under the relation `r`: for
every `j` below `i`, some pair `(y, l)` in `t` has `x` related to `y` and `j ≤ l`. -/
fol_def rankWitness over SetTheory : formula of 3 := fun a r t =>
  (∃ k, ordinal k ∧ injectsInto(t, k)) ∧
    (∀ q, q ∈ t → ∃ x i, x ∈ a ∧ ordinal i ∧ orderedPair x i q) ∧
    ∀ x i j, valueAt t x i → j ∈ i → ∃ y l, valueAt t y l ∧ valueAt r x y ∧ (j ∈ l ∨ j = l)

/-- `s` is a choice function for the members of the indexed family `h` with index in `i`. -/
fol_def indexedChoiceFunction over SetTheory : formula of 3 := fun h i s =>
  functionOn s i ∧ ∀ j x, j ∈ i → valueAt h j x → ∃ y, valueAt s j y ∧ y ∈ x

/-- The weight `v` of level `i`, given the weights `k` of the earlier levels: the Hartogs
ordinal of the product of `xs` with the union of the earlier weights. -/
fol_def weightStep over SetTheory : formula of 4 := fun xs i k v =>
  ∃ un c, iUnion k i un ∧ cartesianProduct(xs, un, c) ∧ hartogs(c, v)

end SetTheory

namespace ZF

open SetTheory

/-!
## Choice graphs for well-ordered families
- `ACWO_of_AC` restricts the axiom of choice to families that inject into an ordinal.
- `CC_of_ACWO` restricts `ACWO` to countable families.
- `exists_choice_graph_of_injectsInto_ordinal` selects a value of a total relation at every
  member of a set that injects into an ordinal.
- `indexed_union_injectsInto_product_of_injectiveGraph` injects a union of sets indexed by an
  ordinal into a product, given an injection of each set.
-/

/-- The axiom of choice gives choice for well-ordered families, since such a family is a
family. -/
fol_theorem ACWO_of_AC : ZF ⊢ AC → ACWO := by
  pintro choice a ordered inhabited
  pexact choice(a)[inhabited]

/-- Choice for well-ordered families gives countable choice: a countable family injects into
the ordinal ω. -/
fol_theorem CC_of_ACWO : ZF ⊢ ACWO → CC := by
  pintro choice a ⟨w, hw, aw⟩ inhabited
  pexact choice(a)[⟨w, ordinal_omega(w)[hw], aw⟩, inhabited]

/-- Choice for well-ordered families gives a function on a set `d` that injects into an
ordinal `k`, selecting for every member `b` a value `v` in `c` with `P(b, v)`. The sets of
admissible values form a family that injects into `k`, and a choice function on this family is
composed with the map from `b` to its set of values. -/
fol_theorem exists_choice_graph_of_injectsInto_ordinal (P : formula of 2) : ZF ⊢ ∀ d c k,
    ACWO → ordinal k → injectsInto(d, k) → (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c k choice ok ⟨e, eGraph, eInto, eInjective⟩ total
  pcases ZF.powerSet(c) with ⟨p, power⟩
  pcases (ZF.separate
    (fun q s => ∃ b, b ∈ d ∧ ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)))(p) with ⟨a, ha⟩
  phave fibers : ∀ s, s ∈ a → ∃ b, b ∈ d ∧ ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)
  · pintro s sa
    pexact and_right[and_left[ha(s), sa]]
  phave sameFiber : ∀ b s t, (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) →
      (∀ u, u ∈ t ↔ u ∈ c ∧ P(b, u)) → s = t
  · pintro b s t first second
    papply ZF.extensionality(s, t)
    pintro q
    pconstructor
    · pintro hq
      pexact and_right[second(q), and_left[first(q), hq]]
    · pintro hq
      pexact and_right[first(q), and_left[second(q), hq]]
  phave selector : ∃ g, choiceFunction(a, g)
  · papply choice(a)
    · pexists k
      pconstructor
      · pexact ok
      papply (injectsInto_ordinal_of_partial_surjection (fun i s =>
        ∃ b, b ∈ d ∧ valueAt e b i ∧ ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)))(a, k)[ok]
      · pintro s sa
        pcases fibers(s)[sa] with ⟨b, bd, hs⟩
        pcases and_right[eGraph](b)[bd] with ⟨i, ei, _⟩
        pexact ⟨i, eInto(b, i)[bd, ei], b, bd, ei, hs⟩
      · pintro i s t ⟨b, bd, eb, hs⟩ ⟨o, od, eo, ht⟩
        phave same : o = b := eInjective(o, b, i)[od, bd, eo, eb]
        prw [same] at ht
        pexact sameFiber(b, s, t)[hs, ht]
    · pintro s sa
      pcases fibers(s)[sa] with ⟨b, bd, hs⟩
      pcases total(b)[bd] with ⟨v, hv⟩
      pexact ⟨v, and_right[hs(v), hv]⟩
  pcases selector with ⟨g, gGraph, chosen⟩
  phave collection : ∃ f, functionOn f d ∧ ∀ b v,
      valueAt f b v ↔ (∃ s,
        (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
        valueAt g s v ∧ v ∈ s) ∧ b ∈ d
  · papply (functionGraph_exists (fun b v => ∃ s,
      (∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)) ∧
      valueAt g s v ∧ v ∈ s))(d)
    pintro b bd
    pcases (ZF.separate (fun z u => P(b, u)))(c) with ⟨s, hs⟩
    phave sa : s ∈ a
    · papply ha(s)
      pconstructor
      · papply power(s)
        pintro v vs
        pexact and_left[and_left[hs(v), vs]]
      · pexact ⟨b, bd, hs⟩
    pcases chosen(s)[sa] with ⟨v, value, member⟩
    pexists v
    pconstructor
    · pexact ⟨s, hs, value, member⟩
    pintro t ⟨r, hr, read, _⟩
    prw [sameFiber(b, r, s)[hr, hs]] at read
    pexact valueAt_unique(g, a, s, t, v)[gGraph, sa, read, value]
  pcases collection with ⟨f, hf, graph⟩
  pexists f
  pconstructor
  · pexact hf
  pintro b v bd value
  pcases and_left[graph(b, v), value] with ⟨⟨s, hs, _, member⟩, _⟩
  pexact and_left[hs(v), member]

/-- Let `g` assign to each index `j` in the ordinal `i` an injection into `k` of the set `a`
with `P(j, a)`. Then every set `b` covered by these sets injects into the product `c` of `i`
and `k`: a point `x` goes to the pair of the least index `j` whose set contains `x` and the
image of `x` under the injection at `j`. -/
fol_theorem indexed_union_injectsInto_product_of_injectiveGraph (P : formula of 2) : ZF ⊢
    ∀ i b k c g, ordinal i → functionOn g i →
    (∀ x, x ∈ b → ∃ j a, j ∈ i ∧ P(j, a) ∧ x ∈ a) →
    (∀ j a f, j ∈ i → P(j, a) → valueAt g j f → injectiveGraph(f, a, k)) →
    cartesianProduct(i, k, c) → injectsInto(b, c) := by
  pintro i b k c g oi gGraph cover injections product
  papply (injectsInto_of_relation (fun x v => ∃ j a f y, j ∈ i ∧ P(j, a) ∧ x ∈ a ∧
    (∀ l r, l ∈ j → P(l, r) → x ∉ r) ∧ valueAt g j f ∧ valueAt f x y ∧
    orderedPair j y v))(b, c)
  · pintro x xb
    pcases cover(x)[xb] with ⟨j0, a0, j0i, pa0, xa0⟩
    pcases (exists_least_ordinal (fun j => j ∈ i ∧ ∃ a, P(j, a) ∧ x ∈ a))[
        ⟨j0, ordinal_of_mem(i, j0)[oi, j0i], j0i, a0, pa0, xa0⟩]
      with ⟨j, oj, ⟨ji, a, pa, xa⟩, least⟩
    phave minimal : ∀ l r, l ∈ j → P(l, r) → x ∉ r
    · pintro l r lj pr xr
      pexact least(l)[lj, ⟨mem_of_mem_of_ordinal(i, j, l)[oi, ji, lj], r, pr, xr⟩]
    pcases and_right[gGraph](j)[ji] with ⟨f, gf, _⟩
    pcases injections(j, a, f)[ji, pa, gf] with ⟨fGraph, into, _⟩
    pcases and_right[fGraph](x)[xa] with ⟨y, fy, _⟩
    pcases orderedPair_exists(j, y) with ⟨v, pair⟩
    pexists v
    pconstructor
    · pexact and_right[product(v), ⟨j, y, ji, into(x, y)[xa, fy], pair⟩]
    pconstructor
    · pexact ⟨j, a, f, y, ji, pa, xa, minimal, gf, fy, pair⟩
    pintro t ⟨l, r, h, z, li, pr, xr, minimalL, gh, hz, pairT⟩
    phave same : l = j
    · pcases ordinal_trichotomy(l, j)[ordinal_of_mem(i, l)[oi, li], oj] with lt | eq | gt
      · pexact false_elim[minimal(l, r)[lt, pr, xr]]
      · pexact eq
      · pexact false_elim[minimalL(j, a)[gt, pa, xa]]
    prw [same] at gh
    prw [same] at pairT
    phave sameGraph : h = f := valueAt_unique(g, i, j, h, f)[gGraph, ji, gh, gf]
    prw [sameGraph] at hz
    phave sameValue : z = y := valueAt_unique(f, a, x, z, y)[fGraph, xa, hz, fy]
    prw [sameValue] at pairT
    pexact orderedPair_unique(j, y, t, v)[pairT, pair]
  · pintro x z v xb zb ⟨j, a, f, y, ji, pa, xa, _, gf, fx, pairX⟩
        ⟨l, r, h, u, li, pr, zr, _, gh, hz, pairZ⟩
    pcases orderedPair_inj(j, y, l, u, v)[pairX, pairZ] with ⟨sameIndex, sameValue⟩
    prw [← sameIndex] at gh
    phave sameGraph : h = f := valueAt_unique(g, i, j, h, f)[gGraph, ji, gh, gf]
    prw [sameGraph, ← sameValue] at hz
    pcases injections(j, a, f)[ji, pa, gf] with ⟨fGraph, _, injective⟩
    pexact injective(x, z, y)[xa, mem_of_valueAt(f, a, z, y)[fGraph, hz], fx, hz]

/-!
## Successor cardinals under choice for well-ordered families
- `regularCardinal_of_successorCardinal` shows that the successor of an infinite cardinal is a
  regular cardinal.
-/

/-- Under choice for well-ordered families, the successor cardinal `s` of an infinite cardinal
`k` is regular. A cofinal map from a member `c` of `s` would present `s` as a union, indexed by
`c`, of ordinals below `s`. Each of them injects into `k`, and `ACWO` selects the injections,
so `s` would inject into the product of `c` and `k`, which injects into `k`. -/
fol_theorem regularCardinal_of_successorCardinal : ZF ⊢ ∀ k s, ACWO → infinite(k) →
    successorCardinal(k, s) → regularCardinal(s) := by
  pintro k s choice inf next
  phave ck : cardinal(k) := and_left[next]
  phave cs : cardinal(s) := and_left[and_right[next]]
  phave ks : k ∈ s := and_left[and_right[and_right[next]]]
  phave os : ordinal s := and_left[cs]
  phave infS : infinite(s)
  · pcases exists_omega with ⟨w, hw⟩
    papply infinite_of_omega_subset(w, s)[hw]
    pintro n hn
    pexact mem_of_mem_of_ordinal(s, k, n)[os, ks,
        omega_subset_of_infinite_ordinal(w, k)[hw, and_left[ck], inf](n)[hn]]
  phave limit : limitOrdinal s := limitOrdinal_of_infinite_cardinal(s)[cs, infS]
  pcases exists_cofinality(s)[os] with ⟨c, hc⟩
  phave same : c = s
  · pcases cofinality_mem_or_eq(s, c)[os, hc] with below | eq
    · pexfalso
      phave oc : ordinal c := and_left[hc]
      pcases and_left[and_right[hc]] with ⟨f, fGraph, fInto, fCofinal⟩
      pcases exists_cartesianProduct(c, k) with ⟨p, product⟩
      pcases exists_cartesianProduct(k, k) with ⟨q, square⟩
      pcases exists_cartesianProduct(s, k) with ⟨pairs, allPairs⟩
      pcases ZF.powerSet(pairs) with ⟨graphs, graphsPower⟩
      phave chosen : ∃ g, functionOn g c ∧ ∀ i h, i ∈ c → valueAt g i h →
          h ∈ graphs ∧ ∃ y a, valueAt f i y ∧ successor y a ∧ injectiveGraph(h, a, k)
      · papply (exists_choice_graph_of_injectsInto_ordinal (fun i h =>
          ∃ y a, valueAt f i y ∧ successor y a ∧ injectiveGraph(h, a, k)))(c, graphs, c)[choice,
            oc]
        · pexact injectsInto_of_equinumerous(c, c)[equinumerous_refl(c)]
        · pintro i hi
          pcases and_right[fGraph](i)[hi] with ⟨y, fy, _⟩
          pcases successor_exists(y) with ⟨a, succ⟩
          phave below : a ∈ s :=
            successor_mem_of_mem_limitOrdinal(s, y, a)[limit, fInto(i, y)[hi, fy], succ]
          pcases injectsInto_of_mem_successorCardinal(k, s, a)[next, below]
            with ⟨h, hGraph, into, distinct⟩
          pexists h
          pconstructor
          · papply graphsPower(h)
            pintro v hv
            pcases and_left[hGraph](v)[hv] with ⟨x, z, hx, pair⟩
            phave xs : x ∈ s := mem_of_mem_of_ordinal(s, a, x)[os, below, hx]
            phave zk : z ∈ k := into(x, z)[hx, valueAt_of_orderedPair(h, x, z, v)[hv, pair]]
            pexact and_right[allPairs(v), ⟨x, z, xs, zk, pair⟩]
          · pexact ⟨y, a, fy, succ, hGraph, into, distinct⟩
      pcases chosen with ⟨g, gGraph, values⟩
      phave sp : injectsInto(s, p)
      · papply (indexed_union_injectsInto_product_of_injectiveGraph (fun i a =>
          ∃ y, valueAt f i y ∧ successor y a))(c, s, k, p, g)[oc, gGraph]
        · pintro x hx
          pcases fCofinal(x)[hx] with ⟨i, y, hi, fy, bounded⟩
          pcases successor_exists(y) with ⟨a, succ⟩
          pexact ⟨i, a, hi, ⟨y, fy, succ⟩, and_right[succ(x), bounded]⟩
        · pintro i a h hi ⟨y, fy, succ⟩ gh
          pcases values(i, h)[hi, gh] with ⟨_, z, r, fz, succZ, injection⟩
          phave zy : z = y := valueAt_unique(f, c, i, z, y)[fGraph, hi, fz, fy]
          prw [zy] at succZ
          prw [successor_unique(y, r, a)[succZ, succ]] at injection
          pexact injection
        · pexact product
      phave pq : injectsInto(p, q) := cartesianProduct_injectsInto(c, k, k, k, p, q)[product,
          square, injectsInto_of_mem_successorCardinal(k, s, c)[next, below],
          injectsInto_of_equinumerous(k, k)[equinumerous_refl(k)]]
      phave qk := infinite_cardinal_square_injectsInto(k, q)[ck, inf, square]
      pexact not_injectsInto_of_mem_cardinal(k, s)[cs, ks,
          injectsInto_trans(s, p, k)[sp, injectsInto_trans(p, q, k)[pq, qk]]]
    · pexact eq
  prw [same] at hc
  pexact ⟨cs, infS, hc⟩

/-!
## Dependent choice from choice for well-ordered families
Let every member of the nonempty set `a` be related by `r` to a member of `a`. Call a subset
`b` of `a` closed when every member of `b` is related to a member of `b`.
- `mem_of_rankWitness` reads off that the pairs of a rank witness consist of a member of `a`
  and an ordinal.
- `exists_closed_subset_of_rankWitness` finds a nonempty closed subset that injects into an
  ordinal, given a rank witness with an ordinal outside a regular cardinal that does not inject
  into `a`.
- `rankWitness_of_family` joins rank witnesses indexed by an ordinal `d`, in which `y` reaches
  every index, to a rank witness in which a member related to `y` reaches `d`.
- `exists_regularCardinal_not_injectsInto` gives a regular cardinal that does not inject into
  a given set.
- `exists_rankWitness_of_related` shows that a member reaches the ordinal `d` when a member
  related to it reaches every ordinal below `d`.
- `exists_closed_subset_of_ACWO` finds a nonempty closed subset that injects into an ordinal.
- `DC_of_ACWO` iterates a choice graph of the relation on this subset.
-/

fol_theorem mem_of_rankWitness : ZF ⊢ ∀ a r t x i, rankWitness(a, r, t) → valueAt t x i →
    x ∈ a ∧ ordinal i := by
  pintro a r t x i ⟨_, pairs, _⟩ ⟨q, qt, pair⟩
  pcases pairs(q)[qt] with ⟨z, j, za, oj, other⟩
  pcases orderedPair_inj(x, i, z, j, q)[pair, other] with ⟨xz, ij⟩
  prw [xz, ij]
  pexact ⟨za, oj⟩

/-- Let `s` be a regular cardinal that does not inject into `a`, and let the rank witness `t`
contain a pair `(x, i)` with `i` outside `s`. Then the members of `a` whose ordinals in `t` are
unbounded in `s` form a nonempty closed subset `b` that injects into an ordinal. If a member
`z` of `b` were related to no member of `b`, each member related to `z` would have a least
bound in `s` on its ordinals in `t`. These bounds would be unbounded in `s`, so their set would
be equinumerous with `s`, and choosing a member for each bound would inject `s` into `a`. -/
fol_theorem exists_closed_subset_of_rankWitness : ZF ⊢ ∀ a r t s x i, ACWO →
    regularCardinal(s) → ¬ injectsInto(s, a) → rankWitness(a, r, t) → valueAt t x i → i ∉ s →
    ∃ b k, nonempty(b) ∧ subset b a ∧ ordinal k ∧ injectsInto(b, k) ∧
      ∀ z, z ∈ b → ∃ y, y ∈ b ∧ valueAt r z y := by
  pintro a r t s x i choice regular notInto witness xi large
  phave cs : cardinal(s) := and_left[regular]
  phave os : ordinal s := and_left[cs]
  phave limit : limitOrdinal s :=
    limitOrdinal_of_infinite_cardinal(s)[cs, and_left[and_right[regular]]]
  phave members : ∀ z j, valueAt t z j → z ∈ a ∧ ordinal j
  · pintro z j zj
    pexact mem_of_rankWitness(a, r, t, z, j)[witness, zj]
  pcases witness with ⟨⟨k, ok, e, eGraph, eInto, eInjective⟩, _, steps⟩
  phave oi : ordinal i := and_right[members(x, i)[xi]]
  pcases (ZF.separate (fun d z => ∀ j, j ∈ s → ∃ l, valueAt t z l ∧ (j ∈ l ∨ j = l)))(a)
    with ⟨b, hb⟩
  pexists b
  pexists k
  pconstructor
  · pexists x
    papply hb(x)
    pconstructor
    · pexact and_left[members(x, i)[xi]]
    · pintro j js
      pexists i
      pconstructor
      · pexact xi
      · pcases ordinal_trichotomy(i, s)[oi, os] with lt | eq | gt
        · pexact false_elim[large[lt]]
        · prw [eq]
          pexact or_left[js]
        · pexact or_left[mem_of_mem_of_ordinal(i, s, j)[oi, gt, js]]
  pconstructor
  · pintro z zb
    pexact and_left[and_left[hb(z), zb]]
  pconstructor
  · pexact ok
  pconstructor
  · papply (injectsInto_ordinal_of_partial_surjection (fun n z =>
      ∃ q l, valueAt e q n ∧ orderedPair z l q))(b, k)[ok]
    · pintro z zb
      pcases and_left[and_right[limit]] with ⟨j, js⟩
      pcases and_right[and_left[hb(z), zb]](j)[js] with ⟨l, ⟨q, qt, pair⟩, _⟩
      pcases and_right[eGraph](q)[qt] with ⟨n, en, _⟩
      pexact ⟨n, eInto(q, n)[qt, en], q, l, en, pair⟩
    · pintro n z y ⟨q, l, eq, pairZ⟩ ⟨p, m, ep, pairY⟩
      phave same : q = p := eInjective(q, p, n)[mem_of_valueAt(e, t, q, n)[eGraph, eq],
          mem_of_valueAt(e, t, p, n)[eGraph, ep], eq, ep]
      prw [same] at pairZ
      pexact and_left[orderedPair_inj(z, l, y, m, p)[pairZ, pairY]]
  · pintro z zb
    pcases and_left[hb(z), zb] with ⟨za, unboundedZ⟩
    pcontradiction
    pintro noSuccessor
    pcases (ZF.separate (fun d y => valueAt r z y ∧ ∃ l, valueAt t y l))(a) with ⟨c, hc⟩
    phave bound : ∀ y, y ∈ c → ∃ n, (leastOrdinal (fun m =>
        m ∈ s ∧ ¬ ∃ l, valueAt t y l ∧ (m ∈ l ∨ m = l)))(n)
    · pintro y yc
      pcases and_left[hc(y), yc] with ⟨ya, zy, _⟩
      phave some : ∃ n, ordinal n ∧ n ∈ s ∧ ¬ ∃ l, valueAt t y l ∧ (n ∈ l ∨ n = l)
      · pcontradiction
        pintro noBound
        papply noSuccessor
        pexists y
        pconstructor
        · papply hb(y)
          pconstructor
          · pexact ya
          · pintro j js
            pcontradiction
            pintro noLabel
            pexact noBound[⟨j, ordinal_of_mem(s, j)[os, js], js, noLabel⟩]
        · pexact zy
      pexact (exists_least_ordinal (fun m =>
        m ∈ s ∧ ¬ ∃ l, valueAt t y l ∧ (m ∈ l ∨ m = l)))[some]
    pcases (ZF.separate (fun d n => ∃ y, y ∈ c ∧ (leastOrdinal (fun m =>
        m ∈ s ∧ ¬ ∃ l, valueAt t y l ∧ (m ∈ l ∨ m = l)))(n)))(s) with ⟨bounds, hBounds⟩
    phave selection : ∃ g, functionOn g bounds ∧ ∀ n y, n ∈ bounds → valueAt g n y →
        y ∈ c ∧ (leastOrdinal (fun m => m ∈ s ∧ ¬ ∃ l, valueAt t y l ∧ (m ∈ l ∨ m = l)))(n)
    · papply (exists_choice_graph_of_injectsInto_ordinal (fun n y => (leastOrdinal (fun m =>
        m ∈ s ∧ ¬ ∃ l, valueAt t y l ∧ (m ∈ l ∨ m = l)))(n)))(bounds, c, s)[choice, os]
      · papply injectsInto_of_subset(bounds, s)
        pintro n nb
        pexact and_left[and_left[hBounds(n), nb]]
      · pintro n nb
        pexact and_right[and_left[hBounds(n), nb]]
    pcases selection with ⟨g, gGraph, chosen⟩
    phave boundsInto : injectsInto(bounds, a)
    · pexists g
      pconstructor
      · pexact gGraph
      pconstructor
      · pintro n y nb gy
        pexact and_left[and_left[hc(y), and_left[chosen(n, y)[nb, gy]]]]
      · pintro n o y nb ob gn go
        pexact (leastOrdinal_unique (fun m => m ∈ s ∧
          ¬ ∃ l, valueAt t y l ∧ (m ∈ l ∨ m = l)))(n, o)[and_right[chosen(n, y)[nb, gn]],
            and_right[chosen(o, y)[ob, go]]]
    phave unbounded : ∀ j, j ∈ s → ∃ n, n ∈ bounds ∧ (j ∈ n ∨ j = n)
    · pintro j js
      pcases successor_exists(j) with ⟨j1, succ⟩
      phave j1s : j1 ∈ s := successor_mem_of_mem_limitOrdinal(s, j, j1)[limit, js, succ]
      pcases unboundedZ(j1)[j1s] with ⟨l, zl, above⟩
      phave ol : ordinal l := and_right[members(z, l)[zl]]
      phave jl : j ∈ l
      · pcases above with lt | eq
        · pexact mem_of_mem_of_ordinal(l, j1, j)[ol, lt, successor_mem_self(j, j1)[succ]]
        · prw [← eq]
          pexact successor_mem_self(j, j1)[succ]
      pcases steps(z, l, j)[zl, jl] with ⟨y, m, ym, zy, jm⟩
      pcases members(y, m)[ym] with ⟨ya, om⟩
      phave yc : y ∈ c := and_right[hc(y), ⟨ya, zy, m, ym⟩]
      pcases bound(y)[yc] with ⟨n, on, ⟨ns, noLabel⟩, minimal⟩
      pexists n
      pconstructor
      · pexact and_right[hBounds(n), ⟨ns, y, yc, on, ⟨ns, noLabel⟩, minimal⟩]
      · phave mn : m ∈ n
        · pcases ordinal_trichotomy(m, n)[om, on] with lt | eq | gt
          · pexact lt
          · pexact false_elim[noLabel[⟨m, ym, or_right[eq_symm[eq]]⟩]]
          · pexact false_elim[noLabel[⟨m, ym, or_left[gt]⟩]]
        pcases jm with lt | eq
        · pexact or_left[mem_of_mem_of_ordinal(n, m, j)[on, mn, lt]]
        · prw [eq]
          pexact or_left[mn]
    phave same : equinumerous(bounds, s)
    · papply equinumerous_of_unbounded_subset(s, bounds)[regular]
      · pintro n nb
        pexact and_left[and_left[hBounds(n), nb]]
      · pexact unbounded
    papply notInto
    pexact injectsInto_trans(s, bounds, a)[
        injectsInto_of_equinumerous(s, bounds)[equinumerous_symm(bounds, s)[same]], boundsInto]

/-- Let `g` assign to each index `j` in the ordinal `d` a rank witness in which `y` reaches
`j`, and let `e` assign to each index an injection of that witness into the infinite cardinal
`m`, which contains `d`. If `x` is related to `y`, the union `t` of these witnesses with the
pair `(x, d)` is a rank witness. It injects into `m` because the union injects into the product
of `d` and `m`. -/
fol_theorem rankWitness_of_family : ZF ⊢ ∀ a r x y d m g e t, ordinal d → cardinal(m) →
    infinite(m) → d ∈ m → x ∈ a → valueAt r x y → functionOn g d → functionOn e d →
    (∀ j u, j ∈ d → valueAt g j u → rankWitness(a, r, u) ∧ valueAt u y j) →
    (∀ j u f, j ∈ d → valueAt g j u → valueAt e j f → injectiveGraph(f, u, m)) →
    (∀ q, q ∈ t ↔ (∃ j u, j ∈ d ∧ valueAt g j u ∧ q ∈ u) ∨ orderedPair x d q) →
    rankWitness(a, r, t) := by
  pintro a r x y d m g e t od cm infM dm xa xy gGraph eGraph witnesses injections ht
  phave om : ordinal m := and_left[cm]
  pconstructor
  · pexists m
    pconstructor
    · pexact om
    pcases (ZF.separate (fun b q => ∃ j u, j ∈ d ∧ valueAt g j u ∧ q ∈ u))(t) with ⟨t0, h0⟩
    pcases orderedPair_exists(x, d) with ⟨p0, pair0⟩
    pcases unorderedPair_exists(p0, p0) with ⟨single, hSingle⟩
    pcases exists_omega with ⟨w, hw⟩
    pcases exists_cartesianProduct(d, m) with ⟨c, product⟩
    pcases exists_cartesianProduct(m, m) with ⟨sq, square⟩
    papply union_injectsInto_of_infinite_cardinal(m, t0, single, t)[cm, infM]
    · papply injectsInto_trans(t0, c, m)
      · papply (indexed_union_injectsInto_product_of_injectiveGraph
          (fun j u => valueAt g j u))(d, t0, m, c, e)[od, eGraph]
        · pintro q q0
          pexact and_right[and_left[h0(q), q0]]
        · pexact injections
        · pexact product
      · papply injectsInto_trans(c, sq, m)
        · papply cartesianProduct_injectsInto(d, m, m, m, c, sq)[product, square]
          · papply injectsInto_of_subset(d, m)
            pintro j jd
            pexact mem_of_mem_of_ordinal(m, d, j)[om, dm, jd]
          · pexact injectsInto_of_equinumerous(m, m)[equinumerous_refl(m)]
        · pexact infinite_cardinal_square_injectsInto(m, sq)[cm, infM, square]
    · papply injectsInto_trans(single, w, m)
      · pexact unorderedPair_injectsInto_omega(p0, p0, single, w)[hSingle, hw]
      · pexact injectsInto_of_subset(w, m)[omega_subset_of_infinite_ordinal(w, m)[hw, om, infM]]
    · pintro q
      pconstructor
      · pintro qt
        pcases and_left[ht(q), qt] with family | pair
        · pexact or_left[and_right[h0(q), ⟨qt, family⟩]]
        · pexact or_right[and_right[hSingle(q),
              or_left[orderedPair_unique(x, d, q, p0)[pair, pair0]]]]
      · pintro (q0 | qs)
        · pexact and_left[and_left[h0(q), q0]]
        · prw [unorderedPair_self_mem(p0, single, q)[hSingle, qs]]
          pexact and_right[ht(p0), or_right[pair0]]
  pconstructor
  · pintro q qt
    pcases and_left[ht(q), qt] with ⟨j, u, jd, gu, qu⟩ | pair
    · pcases witnesses(j, u)[jd, gu] with ⟨⟨_, pairs, _⟩, _⟩
      pexact pairs(q)[qu]
    · pexact ⟨x, d, xa, od, pair⟩
  · pintro z i j ⟨q, qt, pair⟩ ji
    pcases and_left[ht(q), qt] with ⟨n, u, nd, gu, qu⟩ | top
    · pcases witnesses(n, u)[nd, gu] with ⟨⟨_, _, steps⟩, _⟩
      pcases steps(z, i, j)[⟨q, qu, pair⟩, ji] with ⟨v, l, ⟨p, pu, pairP⟩, zv, jl⟩
      pexact ⟨v, l, ⟨p, and_right[ht(p), or_left[⟨n, u, nd, gu, pu⟩]], pairP⟩, zv, jl⟩
    · pcases orderedPair_inj(z, i, x, d, q)[pair, top] with ⟨zx, same⟩
      prw [same] at ji
      pcases and_right[gGraph](j)[ji] with ⟨u, gu, _⟩
      pcases and_right[witnesses(j, u)[ji, gu]] with ⟨p, pu, pairP⟩
      prw [zx]
      pexact ⟨y, j, ⟨p, and_right[ht(p), or_left[⟨j, u, ji, gu, pu⟩]], pairP⟩, xy, or_right[rfl]⟩

/-- Under choice for well-ordered families, every set `a` has a regular cardinal `s` that
does not inject into it: the successor cardinal of the Hartogs ordinal of the union of `a` and
ω. -/
fol_theorem exists_regularCardinal_not_injectsInto : ZF ⊢ ∀ a, ACWO →
    ∃ s, regularCardinal(s) ∧ ¬ injectsInto(s, a) := by
  pintro a choice
  pcases exists_omega with ⟨w, hw⟩
  pcases union_exists(a, w) with ⟨u, hu⟩
  pcases exists_hartogs(u) with ⟨m, hm⟩
  phave cm : cardinal(m) := cardinal_of_hartogs(u, m)[hm]
  phave om : ordinal m := and_left[cm]
  phave wu : subset w u
  · pintro n nw
    pexact and_right[hu(n), or_right[nw]]
  phave wm : w ∈ m :=
    and_right[and_right[hm](w), ⟨ordinal_omega(w)[hw], injectsInto_of_subset(w, u)[wu]⟩]
  phave infM : infinite(m)
  · papply infinite_of_omega_subset(w, m)[hw]
    pintro n nw
    pexact mem_of_mem_of_ordinal(m, w, n)[om, wm, nw]
  pcases exists_successorCardinal(m)[cm] with ⟨s, next⟩
  phave os : ordinal s := and_left[and_left[and_right[next]]]
  phave ms : m ∈ s := and_left[and_right[and_right[next]]]
  pexists s
  pconstructor
  · pexact regularCardinal_of_successorCardinal(m, s)[choice, infM, next]
  · pintro sa
    papply not_injectsInto_hartogs_domain(u, m)[hm]
    papply injectsInto_trans(m, s, u)
    · papply injectsInto_of_subset(m, s)
      pintro j jm
      pexact mem_of_mem_of_ordinal(s, m, j)[os, ms, jm]
    · papply injectsInto_trans(s, a, u)[sa]
      papply injectsInto_of_subset(a, u)
      pintro z za
      pexact and_right[hu(z), or_left[za]]

/-- Let the ordinals in rank witnesses lie in the infinite ordinal `s`, let `x` be related to
`y`, and let `y` reach every `j` below the ordinal `d` in some rank witness, where `d` is `s`
or lies in `s`. Then `x` reaches `d` in a rank witness. `ACWO` selects a rank witness for
every `j` and an injection of each selected witness into the Hartogs ordinal `n` of the set of
all possible pairs, and `rankWitness_of_family` joins them. -/
fol_theorem exists_rankWitness_of_related : ZF ⊢ ∀ a r s x y d, ACWO → ordinal s →
    infinite(s) → (∀ t z i, rankWitness(a, r, t) → valueAt t z i → i ∈ s) → x ∈ a →
    valueAt r x y → ordinal d → d ∈ s ∨ d = s →
    (∀ j, j ∈ d → ∃ t, rankWitness(a, r, t) ∧ valueAt t y j) →
    ∃ t, rankWitness(a, r, t) ∧ valueAt t x d := by
  pintro a r s x y d choice os infS bounded xa xy od below reached
  pcases exists_omega with ⟨w, hw⟩
  pcases successor_exists(s) with ⟨s1, succS⟩
  phave os1 : ordinal s1 := ordinal_successor(s, s1)[os, succS]
  phave ds1 : d ∈ s1 := and_right[succS(d), below]
  pcases exists_cartesianProduct(a, s1) with ⟨prod, product⟩
  pcases ZF.powerSet(prod) with ⟨pw, power⟩
  phave witnessSubset : ∀ t, rankWitness(a, r, t) → subset t prod
  · pintro t witness q qt
    pcases and_left[and_right[witness]](q)[qt] with ⟨z, i, za, _, pair⟩
    phave inS : i ∈ s := bounded(t, z, i)[witness, ⟨q, qt, pair⟩]
    pexact and_right[product(q), ⟨z, i, za, and_right[succS(i), or_left[inS]], pair⟩]
  phave family : ∃ g, functionOn g d ∧ ∀ j t, j ∈ d → valueAt g j t →
      t ∈ pw ∧ rankWitness(a, r, t) ∧ valueAt t y j
  · papply (exists_choice_graph_of_injectsInto_ordinal
      (fun j t => rankWitness(a, r, t) ∧ valueAt t y j))(d, pw, d)[choice, od]
    · pexact injectsInto_of_equinumerous(d, d)[equinumerous_refl(d)]
    · pintro j jd
      pcases reached(j)[jd] with ⟨t, witness, label⟩
      pexact ⟨t, and_right[power(t), witnessSubset(t)[witness]], witness, label⟩
  pcases family with ⟨g, gGraph, witnesses⟩
  pcases exists_hartogs(prod) with ⟨n, hn⟩
  phave cn : cardinal(n) := cardinal_of_hartogs(prod, n)[hn]
  phave on : ordinal n := and_left[cn]
  pcases exists_cartesianProduct(s1, a) with ⟨swap, swapped⟩
  phave s1Into : injectsInto(s1, prod) := injectsInto_trans(s1, swap, prod)[
      injectsInto_cartesianProduct_left(s1, a, swap)[swapped, ⟨x, xa⟩],
      cartesianProduct_swap_injectsInto(s1, a, swap, prod)[swapped, product]]
  phave s1n : s1 ∈ n := and_right[and_right[hn](s1), ⟨os1, s1Into⟩]
  phave dn : d ∈ n := mem_of_mem_of_ordinal(n, s1, d)[on, s1n, ds1]
  phave ws : subset w s := omega_subset_of_infinite_ordinal(w, s)[hw, os, infS]
  phave infN : infinite(n)
  · papply infinite_of_omega_subset(w, n)[hw]
    pintro i iw
    pexact mem_of_mem_of_ordinal(n, s1, i)[on, s1n, and_right[succS(i), or_left[ws(i)[iw]]]]
  pcases exists_cartesianProduct(prod, n) with ⟨pn, productN⟩
  pcases ZF.powerSet(pn) with ⟨graphs, graphsPower⟩
  phave embeddings : ∃ e, functionOn e d ∧ ∀ j f, j ∈ d → valueAt e j f →
      f ∈ graphs ∧ ∃ t, valueAt g j t ∧ injectiveGraph(f, t, n)
  · papply (exists_choice_graph_of_injectsInto_ordinal
      (fun j f => ∃ t, valueAt g j t ∧ injectiveGraph(f, t, n)))(d, graphs, d)[choice, od]
    · pexact injectsInto_of_equinumerous(d, d)[equinumerous_refl(d)]
    · pintro j jd
      pcases and_right[gGraph](j)[jd] with ⟨t, gt, _⟩
      pcases witnesses(j, t)[jd, gt] with ⟨tpw, witness, _⟩
      pcases and_left[witness] with ⟨k, ok, tk⟩
      pcases exists_ordinal_equinumerous_of_injectsInto_ordinal(t, k)[ok, tk] with ⟨i, oi, it⟩
      phave tProd : injectsInto(t, prod) :=
        injectsInto_of_subset(t, prod)[and_left[power(t), tpw]]
      phave im : i ∈ n := and_right[and_right[hn](i), ⟨oi, injectsInto_trans(i, t, prod)[
          injectsInto_of_equinumerous(i, t)[it], tProd]⟩]
      phave tn : injectsInto(t, n)
      · papply injectsInto_trans(t, i, n)
        · pexact injectsInto_of_equinumerous(t, i)[equinumerous_symm(i, t)[it]]
        · papply injectsInto_of_subset(i, n)
          pintro z zi
          pexact mem_of_mem_of_ordinal(n, i, z)[on, im, zi]
      pcases tn with ⟨f, fGraph, into, distinct⟩
      pexists f
      pconstructor
      · papply graphsPower(f)
        pintro v vf
        pcases and_left[fGraph](v)[vf] with ⟨q, z, qt, pair⟩
        phave qp : q ∈ prod := and_left[power(t), tpw](q)[qt]
        phave zn : z ∈ n := into(q, z)[qt, valueAt_of_orderedPair(f, q, z, v)[vf, pair]]
        pexact and_right[productN(v), ⟨q, z, qp, zn, pair⟩]
      · pexact ⟨t, gt, fGraph, into, distinct⟩
  pcases embeddings with ⟨e, eGraph, injections⟩
  pcases orderedPair_exists(x, d) with ⟨p0, pair0⟩
  pcases (ZF.separate (fun b q =>
      (∃ j t, j ∈ d ∧ valueAt g j t ∧ q ∈ t) ∨ orderedPair x d q))(prod) with ⟨top, hTop⟩
  phave topMem : ∀ q, q ∈ top ↔ (∃ j t, j ∈ d ∧ valueAt g j t ∧ q ∈ t) ∨ orderedPair x d q
  · pintro q
    pconstructor
    · pintro qt
      pexact and_right[and_left[hTop(q), qt]]
    · pintro cases
      papply hTop(q)
      pconstructor
      · pcases cases with ⟨j, t, jd, gt, qt⟩ | pair
        · pexact and_left[power(t), and_left[witnesses(j, t)[jd, gt]]](q)[qt]
        · pexact and_right[product(q), ⟨x, d, xa, ds1, pair⟩]
      · pexact cases
  phave witnessTop : rankWitness(a, r, top)
  · papply rankWitness_of_family(a, r, x, y, d, n, g, e, top)[od, cn, infN, dn, xa, xy, gGraph,
        eGraph]
    · pintro j t jd gt
      pexact and_right[witnesses(j, t)[jd, gt]]
    · pintro j t f jd gt ef
      pcases injections(j, f)[jd, ef] with ⟨_, v, gv, injection⟩
      prw [valueAt_unique(g, d, j, t, v)[gGraph, jd, gt, gv]]
      pexact injection
    · pexact topMem
  pexact ⟨top, witnessTop, p0, and_right[topMem(p0), or_right[pair0]], pair0⟩

/-- Under choice for well-ordered families, a nonempty set `a` whose members are each related
by `r` to a member of `a` has a nonempty subset `b` that injects into an ordinal and whose
members are each related to a member of `b`. Otherwise the ordinals in rank witnesses lie in a
regular cardinal `s` that does not inject into `a`. Take the least ordinal `d` that some member
`x` does not reach in any rank witness, and a member `y` related to `x`. Then `y` reaches every
ordinal below `d`, so `x` reaches `d`. -/
fol_theorem exists_closed_subset_of_ACWO : ZF ⊢ ∀ a r, ACWO → nonempty(a) →
    (∀ x, x ∈ a → ∃ y, y ∈ a ∧ valueAt r x y) →
    ∃ b k, nonempty(b) ∧ subset b a ∧ ordinal k ∧ injectsInto(b, k) ∧
      ∀ z, z ∈ b → ∃ y, y ∈ b ∧ valueAt r z y := by
  pintro a r choice ⟨start, startA⟩ entire
  pcontradiction
  pintro noSubset
  pcases exists_regularCardinal_not_injectsInto(a)[choice] with ⟨s, regular, notInto⟩
  phave os : ordinal s := and_left[and_left[regular]]
  phave bounded : ∀ t z i, rankWitness(a, r, t) → valueAt t z i → i ∈ s
  · pintro t z i witness zi
    pcontradiction
    pintro large
    pexact noSubset[exists_closed_subset_of_rankWitness(a, r, t, s, z, i)[choice, regular,
        notInto, witness, zi, large]]
  phave unreachable : ¬ ∃ t, rankWitness(a, r, t) ∧ valueAt t start s
  · pintro ⟨t, witness, label⟩
    pexact not_mem_self(s)[bounded(t, start, s)[witness, label]]
  pcases (exists_least_ordinal (fun i => ∃ z, z ∈ a ∧
      ¬ ∃ t, rankWitness(a, r, t) ∧ valueAt t z i))[⟨s, os, start, startA, unreachable⟩]
    with ⟨d, od, ⟨x, xa, noWitness⟩, minimal⟩
  phave below : d ∈ s ∨ d = s
  · pcases ordinal_trichotomy(d, s)[od, os] with lt | eq | gt
    · pexact or_left[lt]
    · pexact or_right[eq]
    · pexact false_elim[minimal(s)[gt, ⟨start, startA, unreachable⟩]]
  pcases entire(x)[xa] with ⟨y, ya, xy⟩
  papply noWitness
  papply exists_rankWitness_of_related(a, r, s, x, y, d)[choice, os,
      and_left[and_right[regular]], bounded, xa, xy, od, below]
  pintro j jd
  pcontradiction
  pintro unreached
  papply minimal(j)[jd]
  pexact ⟨y, ya, unreached⟩

/-- Choice for well-ordered families gives dependent choice. The relation has a nonempty
closed subset `b` that injects into an ordinal, `ACWO` gives a choice graph of the relation on
`b`, and iterating it from any member of `b` gives the sequence. -/
fol_theorem DC_of_ACWO : ZF ⊢ ACWO → DC := by
  pintro choice a r w hw inhabited entire
  pcases exists_closed_subset_of_ACWO(a, r)[choice, inhabited, entire]
    with ⟨b, k, bNonempty, ba, ok, bk, closed⟩
  phave selection : ∃ g, functionOn g b ∧ ∀ x y, x ∈ b → valueAt g x y →
      y ∈ b ∧ valueAt r x y
  · pexact (exists_choice_graph_of_injectsInto_ordinal
      (fun x y => valueAt r x y))(b, b, k)[choice, ok, bk, closed]
  pcases selection with ⟨g, gGraph, values⟩
  pcases exists_sequence_of_choice_graph(b, r, w, g)[hw, bNonempty, gGraph, values]
    with ⟨f, fGraph, inB, steps⟩
  pexists f
  pconstructor
  · pexact fGraph
  pconstructor
  · pintro n x fx
    pexact ba(x)[inB(n, x)[fx]]
  · pexact steps

/-!
## Choice for well-ordered families from the partition principle
- `exists_indexedChoiceFunction_of_limitOrdinal` is the limit step: if every index below the
  limit ordinal `d` has a choice function for the earlier members, so does `d`.
- `exists_indexedChoiceFunction` gives a choice function for every family of nonempty sets
  indexed by an ordinal.
- `ACWO_of_PP` indexes a family that injects into an ordinal by an ordinal.
- `DC_of_PP` concludes that the partition principle gives dependent choice.
-/

/-- A selector reaching at least each index gives a choice function at a limit ordinal. -/
fol_theorem exists_indexedChoiceFunction_of_selector : ZF ⊢ ∀ h d sel,
    limitOrdinal d → functionOn sel d →
    (∀ i s, i ∈ d → valueAt sel i s →
      ∃ j, indexedChoiceFunction(h, j, s) ∧ j ∈ d ∧ j ∉ i) →
    ∃ s, indexedChoiceFunction(h, d, s) := by
  pintro h d sel limit selGraph selected
  phave od : ordinal d := and_left[limit]
  phave covers : ∀ i n s, i ∈ d → successor i n → valueAt sel n s →
      ∃ j, indexedChoiceFunction(h, j, s) ∧ i ∈ j
  · pintro i n s hi succ selS
    phave nd : n ∈ d := successor_mem_of_mem_limitOrdinal(d, i, n)[limit, hi, succ]
    pcases selected(n, s)[nd, selS] with ⟨j, chosen, hj, outside⟩
    phave oj : ordinal j := ordinal_of_mem(d, j)[od, hj]
    phave ij : i ∈ j
    · pcases ordinal_trichotomy(j, n)[oj, ordinal_of_mem(d, n)[od, nd]] with lt | eq | gt
      · pexact false_elim[outside[lt]]
      · prw [eq]
        pexact successor_mem_self(i, n)[succ]
      · pexact mem_of_mem_of_ordinal(j, n, i)[oj, gt, successor_mem_self(i, n)[succ]]
    pexact ⟨j, chosen, ij⟩
  phave graph : ∃ f, functionOn f d ∧ ∀ i y, valueAt f i y ↔
      (∃ n s, successor i n ∧ valueAt sel n s ∧ valueAt s i y) ∧ i ∈ d
  · papply (functionGraph_exists (fun i y => ∃ n s, successor i n ∧ valueAt sel n s ∧
      valueAt s i y))(d)
    pintro i hi
    pcases successor_exists(i) with ⟨n, succ⟩
    phave nd : n ∈ d := successor_mem_of_mem_limitOrdinal(d, i, n)[limit, hi, succ]
    pcases and_right[selGraph](n)[nd] with ⟨s, selS, _⟩
    pcases covers(i, n, s)[hi, succ, selS] with ⟨j, ⟨sGraph, _⟩, ij⟩
    pcases and_right[sGraph](i)[ij] with ⟨y, sy, _⟩
    pexists y
    pconstructor
    · pexact ⟨n, s, succ, selS, sy⟩
    pintro z ⟨n2, s2, succ2, selS2, sz⟩
    prw [successor_unique(i, n2, n)[succ2, succ]] at selS2
    prw [valueAt_unique(sel, d, n, s2, s)[selGraph, nd, selS2, selS]] at sz
    pexact valueAt_unique(s, j, i, z, y)[sGraph, ij, sz, sy]
  pcases graph with ⟨f, fGraph, fValues⟩
  pexists f
  pconstructor
  · pexact fGraph
  · pintro i x hi hx
    pcases successor_exists(i) with ⟨n, succ⟩
    phave nd : n ∈ d := successor_mem_of_mem_limitOrdinal(d, i, n)[limit, hi, succ]
    pcases and_right[selGraph](n)[nd] with ⟨s, selS, _⟩
    pcases covers(i, n, s)[hi, succ, selS] with ⟨j, ⟨_, chooses⟩, ij⟩
    pcases chooses(i, x)[ij, hx] with ⟨y, sy, yx⟩
    pexact ⟨y, and_right[fValues(i, y), ⟨⟨n, s, succ, selS, sy⟩, hi⟩], yx⟩

/-- Select a partial choice function at each index using the least weight that reaches it. -/
fol_theorem exists_choiceSelector_of_weight : ZF ⊢ ∀ h d lam jm m,
    functionOn lam d → iSum(lam, d, m) → functionOn jm m →
    (∀ i l, i ∈ d → valueAt lam i l → ordinal l ∧ ∃ n, n ∈ l ∧ ∃ b q t v j,
      orderedPair i n b ∧ valueAt jm b q ∧ orderedPair t v q ∧
        indexedChoiceFunction(h, j, t) ∧ j ∈ d ∧ j ∉ i) →
    ∃ sel, functionOn sel d ∧ (∀ i s, i ∈ d → valueAt sel i s →
      ∃ j, indexedChoiceFunction(h, j, s) ∧ j ∈ d ∧ j ∉ i) := by
  pintro h d lam jm m lamGraph hm jGraph reach
  phave selection : ∃ sel, functionOn sel d ∧ ∀ i s, valueAt sel i s ↔
      (∃ l n b q v, valueAt lam i l ∧ (leastOrdinal (fun n => n ∈ l ∧ ∃ b q t v j,
        orderedPair i n b ∧ valueAt jm b q ∧ orderedPair t v q ∧
          indexedChoiceFunction(h, j, t) ∧ j ∈ d ∧ j ∉ i))(n) ∧
        orderedPair i n b ∧ valueAt jm b q ∧ orderedPair s v q) ∧ i ∈ d
  · papply (functionGraph_exists (fun i s => ∃ l n b q v, valueAt lam i l ∧
      (leastOrdinal (fun n => n ∈ l ∧ ∃ b q t v j,
        orderedPair i n b ∧ valueAt jm b q ∧ orderedPair t v q ∧
          indexedChoiceFunction(h, j, t) ∧ j ∈ d ∧ j ∉ i))(n) ∧
      orderedPair i n b ∧ valueAt jm b q ∧ orderedPair s v q))(d)
    pintro i hi
    pcases and_right[lamGraph](i)[hi] with ⟨l, lamL, _⟩
    pcases reach(i, l)[hi, lamL] with ⟨ol, n0, n0l, good0⟩
    pcases (exists_least_ordinal (fun n => n ∈ l ∧ ∃ b q t v j,
        orderedPair i n b ∧ valueAt jm b q ∧ orderedPair t v q ∧
          indexedChoiceFunction(h, j, t) ∧ j ∈ d ∧ j ∉ i))[
        ⟨n0, ordinal_of_mem(l, n0)[ol, n0l], n0l, good0⟩]
      with ⟨n, on, ⟨nl, b, q, t, v, j, pairB, jq, pairQ, chosen, hj, outside⟩, minimal⟩
    phave bm : b ∈ m := and_right[hm(b), ⟨i, l, n, hi, lamL, nl, pairB⟩]
    pexists t
    pconstructor
    · pexact ⟨l, n, b, q, v, lamL,
          ⟨on, ⟨nl, b, q, t, v, j, pairB, jq, pairQ, chosen, hj, outside⟩, minimal⟩,
          pairB, jq, pairQ⟩
    pintro s ⟨l2, n2, b2, q2, v2, lamL2, least2, pairB2, jq2, pairQ2⟩
    prw [valueAt_unique(lam, d, i, l2, l)[lamGraph, hi, lamL2, lamL]] at least2
    phave sameN : n2 = n := (leastOrdinal_unique (fun n => n ∈ l ∧ ∃ b q t v j,
        orderedPair i n b ∧ valueAt jm b q ∧ orderedPair t v q ∧
          indexedChoiceFunction(h, j, t) ∧ j ∈ d ∧ j ∉ i))(n2, n)[least2,
        ⟨on, ⟨nl, b, q, t, v, j, pairB, jq, pairQ, chosen, hj, outside⟩, minimal⟩]
    prw [sameN] at pairB2
    prw [orderedPair_unique(i, n, b2, b)[pairB2, pairB]] at jq2
    prw [valueAt_unique(jm, m, b, q2, q)[jGraph, bm, jq2, jq]] at pairQ2
    pexact and_left[orderedPair_inj(s, v2, t, v, q)[pairQ2, pairQ]]
  pcases selection with ⟨sel, selGraph, selValues⟩
  phave selected : ∀ i s, i ∈ d → valueAt sel i s →
      ∃ j, indexedChoiceFunction(h, j, s) ∧ j ∈ d ∧ j ∉ i
  · pintro i s hi selS
    pcases and_left[and_left[selValues(i, s), selS]]
      with ⟨l, n, b, q, v, _, ⟨_, ⟨_, b2, q2, t, v2, j, pairB2, jq2, pairQ2, chosen, hj,
        outside⟩, _⟩, pairB, jq, pairQ⟩
    prw [orderedPair_unique(i, n, b2, b)[pairB2, pairB]] at jq2
    pcases and_right[jGraph](b)[mem_of_valueAt(jm, m, b, q)[jGraph, jq]]
      with ⟨q3, jq3, onlyQ⟩
    prw [onlyQ(q2)[jq2]] at pairQ2
    prw [onlyQ(q)[jq]] at pairQ
    pcases orderedPair_inj(t, v2, s, v, q3)[pairQ2, pairQ] with ⟨sameS, _⟩
    prw [sameS] at chosen
    pexact ⟨j, chosen, hj, outside⟩
  pexact ⟨sel, selGraph, selected⟩

/-- Under the partition principle, let `h` be a family on `e`, and `d` a limit ordinal inside
`e` such that every `i` in `d` has a choice function for the members with index in `i`. Then
`d` has one. Let `xs` be the set of all these choice functions, and give level `i` the weight
`l_i`, the Hartogs ordinal of the product of `xs` with the union of the earlier weights. The
set `ys` of pairs `(s, z)` of a choice function `s` of level `i` and `z ∈ l_i` maps onto the
set `m` of pairs `(i, z)` with `z ∈ l_i`, so `m` injects into `ys`. This injection sends some
`(i, z)` to a pair whose choice function has level outside `i`, since `l_i` does not inject
into the pairs of earlier levels. The least such `z` selects a choice function `sel(i)` defined
on all of `i`, and the value at `i` of `sel(i + 1)` is a choice for index `i`. -/
fol_theorem exists_indexedChoiceFunction_of_limitOrdinal : ZF ⊢ ∀ h e d, PP →
    functionOn h e → subset d e → limitOrdinal d →
    (∀ i, i ∈ d → ∃ s, indexedChoiceFunction(h, i, s)) →
    ∃ s, indexedChoiceFunction(h, d, s) := by
  pintro h e d pp hGraph de limit earlier
  phave od : ordinal d := and_left[limit]
  pcases iUnion_exists(h, e)[hGraph] with ⟨u, hu⟩
  pcases exists_cartesianProduct(d, u) with ⟨du, productDU⟩
  pcases ZF.powerSet(du) with ⟨pw, power⟩
  phave choiceMem : ∀ i s, i ∈ d → indexedChoiceFunction(h, i, s) → s ∈ pw
  · pintro i s hi ⟨sGraph, chooses⟩
    papply power(s)
    pintro q qs
    pcases and_left[sGraph](q)[qs] with ⟨j, y, ji, pair⟩
    phave jd : j ∈ d := mem_of_mem_of_ordinal(d, i, j)[od, hi, ji]
    pcases and_right[hGraph](j)[de(j)[jd]] with ⟨x, hx, _⟩
    pcases chooses(j, x)[ji, hx] with ⟨z, sz, zx⟩
    phave same : y = z := valueAt_unique(s, i, j, y, z)[sGraph, ji,
        valueAt_of_orderedPair(s, j, y, q)[qs, pair], sz]
    prw [← same] at zx
    pexact and_right[productDU(q),
        ⟨j, y, jd, and_right[hu(y), ⟨j, x, de(j)[jd], hx, zx⟩], pair⟩]
  pcases (ZF.separate (fun b s => ∃ i, i ∈ d ∧ indexedChoiceFunction(h, i, s)))(pw)
    with ⟨xs, hxs⟩
  phave stepTotal : ∀ i k, ordinal i →
      (recursiveHistory (fun i k v => weightStep(xs, i, k, v)))(i, k) →
      ∃ v, weightStep(xs, i, k, v) ∧ ∀ b, weightStep(xs, i, k, b) → b = v
  · pintro i k oi ⟨kGraph, _⟩
    pcases iUnion_exists(k, i)[kGraph] with ⟨un, hun⟩
    pcases exists_cartesianProduct(xs, un) with ⟨c, hcp⟩
    pcases exists_hartogs(c) with ⟨v, hv⟩
    pexists v
    pconstructor
    · pexact ⟨un, c, hun, hcp, hv⟩
    pintro b ⟨un2, c2, hun2, hcp2, hb⟩
    phave sameUnion : un2 = un
    · papply ZF.extensionality(un2, un)
      pintro z
      pconstructor
      · pintro hz
        pexact and_right[hun(z), and_left[hun2(z), hz]]
      · pintro hz
        pexact and_right[hun2(z), and_left[hun(z), hz]]
    prw [sameUnion] at hcp2
    phave sameProduct : c2 = c
    · papply ZF.extensionality(c2, c)
      pintro z
      pconstructor
      · pintro hz
        pexact and_right[hcp(z), and_left[hcp2(z), hz]]
      · pintro hz
        pexact and_right[hcp2(z), and_left[hcp(z), hz]]
    prw [sameProduct] at hb
    pexact hartogs_unique(c, b, v)[hb, hv]
  pcases (recursive_history_exists_unique (fun i k v => weightStep(xs, i, k, v)))[stepTotal](d)[od]
    with ⟨lam, ⟨lamGraph, lamSteps⟩, _⟩
  pcases exists_iSum(lam, d)[lamGraph] with ⟨m, hm⟩
  pcases iUnion_exists(lam, d)[lamGraph] with ⟨lu, hlu⟩
  pcases exists_cartesianProduct(xs, lu) with ⟨xl, productXL⟩
  pcases (ZF.separate (fun b p => ∃ s z i l, i ∈ d ∧ functionOn s i ∧ valueAt lam i l ∧ z ∈ l ∧
      orderedPair s z p))(xl) with ⟨ys, hys⟩
  phave projection : ∃ fm, functionOn fm ys ∧ ∀ p c, valueAt fm p c ↔
      (∃ s z i, orderedPair s z p ∧ functionOn s i ∧ orderedPair i z c) ∧ p ∈ ys
  · papply (functionGraph_exists (fun p c => ∃ s z i, orderedPair s z p ∧ functionOn s i ∧
      orderedPair i z c))(ys)
    pintro p py
    pcases and_right[and_left[hys(p), py]] with ⟨s, z, i, l, hi, sGraph, _, _, pair⟩
    pcases orderedPair_exists(i, z) with ⟨c, pairC⟩
    pexists c
    pconstructor
    · pexact ⟨s, z, i, pair, sGraph, pairC⟩
    pintro b ⟨s2, z2, i2, pair2, sGraph2, pairB⟩
    pcases orderedPair_inj(s2, z2, s, z, p)[pair2, pair] with ⟨sameS, sameZ⟩
    prw [sameS] at sGraph2
    prw [functionOn_unique(s, i2, i)[sGraph2, sGraph], sameZ] at pairB
    pexact orderedPair_unique(i, z, b, c)[pairB, pairC]
  pcases projection with ⟨fm, fmGraph, fmValues⟩
  phave onto : surjectiveGraph(fm, ys, m)
  · pconstructor
    · pexact fmGraph
    pconstructor
    · pintro p c py pc
      pcases and_left[and_left[fmValues(p, c), pc]] with ⟨s, z, i, pair, sGraph, pairC⟩
      pcases and_right[and_left[hys(p), py]]
        with ⟨s2, z2, i2, l, hi2, sGraph2, lamL, zl, pair2⟩
      pcases orderedPair_inj(s, z, s2, z2, p)[pair, pair2] with ⟨sameS, sameZ⟩
      prw [sameS] at sGraph
      prw [functionOn_unique(s2, i, i2)[sGraph, sGraph2], sameZ] at pairC
      pexact and_right[hm(c), ⟨i2, l, z2, hi2, lamL, zl, pairC⟩]
    · pintro c cm
      pcases and_left[hm(c), cm] with ⟨i, l, z, hi, lamL, zl, pairC⟩
      pcases earlier(i)[hi] with ⟨s, chosen⟩
      pcases orderedPair_exists(s, z) with ⟨p, pair⟩
      phave sx : s ∈ xs := and_right[hxs(s), ⟨choiceMem(i, s)[hi, chosen], i, hi, chosen⟩]
      phave zlu : z ∈ lu := and_right[hlu(z), ⟨i, l, hi, lamL, zl⟩]
      phave py : p ∈ ys := and_right[hys(p), ⟨and_right[productXL(p), ⟨s, z, sx, zlu, pair⟩],
          s, z, i, l, hi, and_left[chosen], lamL, zl, pair⟩]
      pexact ⟨p, py, and_right[fmValues(p, c), ⟨⟨s, z, i, pair, and_left[chosen], pairC⟩, py⟩]⟩
  pcases pp(fm, ys, m)[onto] with ⟨jm, jGraph, jInto, jInjective⟩
  phave reach : ∀ i l, i ∈ d → valueAt lam i l → ordinal l ∧ ∃ n, n ∈ l ∧ ∃ b q t v j,
      orderedPair i n b ∧ valueAt jm b q ∧ orderedPair t v q ∧
        indexedChoiceFunction(h, j, t) ∧ j ∈ d ∧ j ∉ i
  · pintro i l hi lamL
    pcases lamSteps(i, l)[hi, lamL] with ⟨k, ⟨kGraph, agree⟩, un, cp, hun, productC, hl⟩
    pconstructor
    · pexact and_left[hl]
    pcontradiction
    pintro unreached
    papply not_injectsInto_hartogs_domain(cp, l)[hl]
    papply (injectsInto_of_relation (fun z p => ∃ c, orderedPair i z c ∧ valueAt jm c p))(l, cp)
    · pintro z zl
      pcases orderedPair_exists(i, z) with ⟨c, pairC⟩
      phave cm : c ∈ m := and_right[hm(c), ⟨i, l, z, hi, lamL, zl, pairC⟩]
      pcases and_right[jGraph](c)[cm] with ⟨p, jp, _⟩
      phave py : p ∈ ys := jInto(c, p)[cm, jp]
      pcases and_left[hys(p), py] with ⟨pxl, s, v, j, lj, hj, sGraph, lamJ, vl, pair⟩
      pcases and_left[productXL(p), pxl] with ⟨s2, v2, s2x, _, pair2⟩
      pcases orderedPair_inj(s2, v2, s, v, p)[pair2, pair] with ⟨sameS, _⟩
      prw [sameS] at s2x
      pcases and_right[and_left[hxs(s), s2x]] with ⟨o, od2, chosen⟩
      phave sameLevel : o = j := functionOn_unique(s, o, j)[and_left[chosen], sGraph]
      prw [sameLevel] at chosen
      pexists p
      pconstructor
      · phave ji : j ∈ i
        · pcontradiction
          pintro outside
          pexact unreached[⟨z, zl, c, p, s, v, j, pairC, jp, pair, chosen, hj, outside⟩]
        phave vun : v ∈ un :=
          and_right[hun(v), ⟨j, lj, ji, and_right[agree(j, lj)[ji], lamJ], vl⟩]
        pexact and_right[productC(p), ⟨s, v, s2x, vun, pair⟩]
      pconstructor
      · pexact ⟨c, pairC, jp⟩
      pintro t ⟨c2, pairC2, jt⟩
      prw [orderedPair_unique(i, z, c2, c)[pairC2, pairC]] at jt
      pexact valueAt_unique(jm, m, c, t, p)[jGraph, cm, jt, jp]
    · pintro z y p zl yl ⟨c, pairC, jc⟩ ⟨c2, pairC2, jc2⟩
      phave cm : c ∈ m := and_right[hm(c), ⟨i, l, z, hi, lamL, zl, pairC⟩]
      phave c2m : c2 ∈ m := and_right[hm(c2), ⟨i, l, y, hi, lamL, yl, pairC2⟩]
      phave same : c = c2 := jInjective(c, c2, p)[cm, c2m, jc, jc2]
      prw [same] at pairC
      pexact and_right[orderedPair_inj(i, z, i, y, c2)[pairC, pairC2]]
  pcases exists_choiceSelector_of_weight(h, d, lam, jm, m)[lamGraph, hm, jGraph, reach]
    with ⟨sel, selGraph, selected⟩
  pexact exists_indexedChoiceFunction_of_selector(h, d, sel)[limit, selGraph, selected]

/-- Under the partition principle, every family `h` of nonempty sets indexed by an ordinal `d`
has a choice function. The proof is an induction on the ordinals `i` inside `d`: the empty
graph serves at zero, a successor adds one value, and the limit step is
`exists_indexedChoiceFunction_of_limitOrdinal`. -/
fol_theorem exists_indexedChoiceFunction : ZF ⊢ ∀ h d, PP → ordinal d → functionOn h d →
    (∀ i x, i ∈ d → valueAt h i x → nonempty(x)) → ∃ s, indexedChoiceFunction(h, d, s) := by
  pintro h d pp od hGraph inhabited
  phave all : ∀ i, ordinal i → (subset i d → ∃ s, indexedChoiceFunction(h, i, s))
  · papply (ordinal_induction_cases
      (fun i => subset i d → ∃ s, indexedChoiceFunction(h, i, s)))
    · pintro e he _
      phave graph : ∃ s, functionOn s e ∧ ∀ i a, valueAt s i a ↔ i = a ∧ i ∈ e
      · papply (functionGraph_exists (fun i a => i = a))(e)
        pintro i ie
        pexact false_elim[he(i)[ie]]
      pcases graph with ⟨s, sGraph, _⟩
      pexists s
      pconstructor
      · pexact sGraph
      · pintro j x je
        pexact false_elim[he(j)[je]]
    · pintro j i oj succ ih sub
      phave ji : j ∈ i := successor_mem_self(j, i)[succ]
      phave jSub : subset j d
      · pintro z zj
        pexact sub(z)[and_right[succ(z), or_left[zj]]]
      pcases ih[jSub] with ⟨s, sGraph, chooses⟩
      phave jd : j ∈ d := sub(j)[ji]
      pcases and_right[hGraph](j)[jd] with ⟨x, hx, onlyX⟩
      pcases inhabited(j, x)[jd, hx] with ⟨y, yx⟩
      pcases functionOn_append(s, j, i, y)[sGraph, not_mem_self(j), succ]
        with ⟨k, kGraph, agree, kj⟩
      pexists k
      pconstructor
      · pexact kGraph
      · pintro l z li hz
        pcases and_left[succ(l), li] with lj | eq
        · pcases chooses(l, z)[lj, hz] with ⟨v, sv, vz⟩
          pexact ⟨v, and_right[agree(l, v)[lj], sv], vz⟩
        · prw [eq] at hz
          prw [eq, onlyX(z)[hz]]
          pexact ⟨y, kj, yx⟩
    · pintro i limit ih sub
      papply exists_indexedChoiceFunction_of_limitOrdinal(h, d, i)[pp, hGraph, sub, limit]
      pintro j ji
      papply ih(j)[ji]
      pintro z zj
      pexact sub(z)[mem_of_mem_of_ordinal(i, j, z)[and_left[limit], ji, zj]]
  papply all(d)[od]
  pintro z zd
  pexact zd

/-- The partition principle gives choice for well-ordered families. A family `a` that injects
into an ordinal is the range of a bijection `b` from an ordinal `d`, and a choice function for
the family `b` indexed by `d` is carried over to `a`. -/
fol_theorem ACWO_of_PP : ZF ⊢ PP → ACWO := by
  pintro pp a ⟨k, ok, ak⟩ inhabited
  pcases exists_ordinal_equinumerous_of_injectsInto_ordinal(a, k)[ok, ak]
    with ⟨d, od, b, bGraph, bInto, bOnto⟩
  phave members : ∀ i x, i ∈ d → valueAt b i x → nonempty(x)
  · pintro i x hi bx
    pexact inhabited(x)[bInto(i, x)[hi, bx]]
  pcases exists_indexedChoiceFunction(b, d)[pp, od, bGraph, members] with ⟨s, sGraph, chooses⟩
  phave graph : ∃ f, functionOn f a ∧ ∀ x y, valueAt f x y ↔
      (∃ i, valueAt b i x ∧ valueAt s i y) ∧ x ∈ a
  · papply (functionGraph_exists (fun x y => ∃ i, valueAt b i x ∧ valueAt s i y))(a)
    pintro x xa
    pcases bOnto(x)[xa] with ⟨i, hi, bx, onlyI⟩
    pcases and_right[sGraph](i)[hi] with ⟨y, sy, _⟩
    pexists y
    pconstructor
    · pexact ⟨i, bx, sy⟩
    pintro z ⟨j, bj, sz⟩
    phave jd : j ∈ d := mem_of_valueAt(b, d, j, x)[bGraph, bj]
    prw [onlyI(j)[jd, bj]] at sz
    pexact valueAt_unique(s, d, i, z, y)[sGraph, hi, sz, sy]
  pcases graph with ⟨f, fGraph, fValues⟩
  pexists f
  pconstructor
  · pexact fGraph
  · pintro x xa
    pcases bOnto(x)[xa] with ⟨i, hi, bx, _⟩
    pcases chooses(i, x)[hi, bx] with ⟨y, sy, yx⟩
    pexact ⟨y, and_right[fValues(x, y), ⟨⟨i, bx, sy⟩, xa⟩], yx⟩

/-- The partition principle gives dependent choice, through choice for well-ordered
families. -/
fol_theorem DC_of_PP : ZF ⊢ PP → DC := by
  pintro pp
  pexact DC_of_ACWO[ACWO_of_PP[pp]]

end ZF

end FOL

end
