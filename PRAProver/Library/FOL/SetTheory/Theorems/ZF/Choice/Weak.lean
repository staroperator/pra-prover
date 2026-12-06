module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Cofinality
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.DedekindInfinite
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Function
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice.Zorn

/-!
# Weak choice principles: dependent choice, countable choice, and the partition principle

`ZF` proves that the axiom of choice gives the principle of dependent choice `DC`
(`DC_of_AC`), that dependent choice gives the axiom of countable choice `CC` (`CC_of_DC`), and
that the axiom of choice gives the partition principle `PP` (`PP_of_AC`). The last section
derives consequences of countable choice, among them `countable_sUnion`: the union of a
countable family of countable sets is countable, `infinite_iff_dedekindInfinite`: a set is
infinite exactly when it is Dedekind-infinite, and `regularCardinal_aleph_one`: `ℵ_1` is a
regular cardinal. These consequences are proved in `ZF` with `CC` as a hypothesis, placed after
the universal quantifiers of the statement.
-/

pra

namespace FOL

namespace SetTheory

/-- The graph `k` is the next step after the partial choice function `g` on the family `a`,
whose members are indexed by the injection `e`. If `g` has no value at some member of `a`, let
`x` be the one with the least index `j` among them; then `k` adds one pair `(x, v)` with
`v ∈ x` to `g`. If `g` has a value at every member of `a`, then `k` is `g`. -/
fol_def choiceExtension over SetTheory : formula of 4 := fun a e g k =>
  (∃ x v q j, x ∈ a ∧ valueAt e x j ∧ (¬ ∃ y, valueAt g x y) ∧
      (∀ z i, z ∈ a → valueAt e z i → i ∈ j → ∃ y, valueAt g z y) ∧
      v ∈ x ∧ orderedPair x v q ∧ insert(g, q, k)) ∨
    (∀ x, x ∈ a → ∃ y, valueAt g x y) ∧ k = g

end SetTheory

namespace ZF

open SetTheory

/-! ## Dependent choice from the axiom of choice

- `exists_sequence_of_choice_graph` iterates a function that sends each member of a set to a
  member related to it, along the finite ordinals.
- `DC_of_AC` applies this to a choice graph of the relation.
-/

/-- Let `g` be a function on a nonempty set `a` whose value at each member `x` is a member of
`a` related to `x` by `r`. Iterating `g` from any member of `a` gives a sequence `f` on the set
`w` of finite ordinals with values in `a`, each related to the next one by `r`. -/
fol_theorem exists_sequence_of_choice_graph : ZF ⊢ ∀ a r w g, omega(w) → nonempty(a) →
    functionOn g a → (∀ x y, x ∈ a → valueAt g x y → y ∈ a ∧ valueAt r x y) →
    ∃ f, functionOn f w ∧ (∀ n x, valueAt f n x → x ∈ a) ∧
      ∀ n m x y, successor n m → valueAt f n x → valueAt f m y → valueAt r x y := by
  pintro a r w g hw ⟨start, startA⟩ graph values
  phave iterations : ∀ b naturals, (∀ n, n ∈ naturals ↔ finiteOrdinal n) →
      ∃ f, functionOn f naturals ∧ (∀ z, empty z → valueAt f z b) ∧
        ∀ n m u v, n ∈ naturals → successor n m →
          valueAt f n u → valueAt f m v → (valueAt g u v ∨ u ∉ a ∧ v = u)
  · papply (exists_omega_iteration (fun u v => valueAt g u v ∨ u ∉ a ∧ v = u))
    pintro u
    phave cases : u ∈ a ∨ u ∉ a
    · pcontradiction
      pintro neither
      pexact and_left[neither, and_right[neither]]
    pcases cases with ua | outside
    · pcases and_right[graph](u)[ua] with ⟨v, gv, unique⟩
      pexists v
      pconstructor
      · pexact or_left[gv]
      pintro z (gz | ⟨outside, _⟩)
      · pexact unique(z)[gz]
      · pexact false_elim[outside[ua]]
    · pexists u
      pconstructor
      · pexact or_right[⟨outside, rfl⟩]
      pintro z (gz | ⟨_, zu⟩)
      · pexact false_elim[outside[mem_of_valueAt(g, a, u, z)[graph, gz]]]
      · pexact zu
  pcases iterations(start, w)[hw] with ⟨f, fGraph, initial, steps⟩
  phave inA : ∀ n, finiteOrdinal n → ∀ x, valueAt f n x → x ∈ a
  · pintro n fn
    pinduction n using finiteOrdinal_induction
    · pintro z hz x value
      phave zw : z ∈ w := and_right[hw(z), finiteOrdinal_empty(z)[hz]]
      phave same : x = start := valueAt_unique(f, w, z, x, start)[fGraph, zw, value, initial(z)[hz]]
      prw [same]
      pexact startA
    · pintro j k fj step ih x value
      phave jw : j ∈ w := and_right[hw(j), fj]
      pcases and_right[fGraph](j)[jw] with ⟨u, fu, _⟩
      phave ua : u ∈ a := ih(u)[fu]
      pcases steps(j, k, u, x)[jw, step, fu, value] with gx | ⟨outside, _⟩
      · pexact and_left[values(u, x)[ua, gx]]
      · pexact false_elim[outside[ua]]
    · pexact fn
  phave valuesInA : ∀ n x, valueAt f n x → x ∈ a
  · pintro n x value
    phave nw := mem_of_valueAt(f, w, n, x)[fGraph, value]
    pexact inA(n)[and_left[hw(n), nw]](x)[value]
  pexists f
  pconstructor
  · pexact fGraph
  pconstructor
  · pexact valuesInA
  pintro n m x y step fx fy
  phave xa : x ∈ a := valuesInA(n, x)[fx]
  pcases steps(n, m, x, y)[mem_of_valueAt(f, w, n, x)[fGraph, fx], step, fx, fy]
    with gy | ⟨outside, _⟩
  · pexact and_right[values(x, y)[xa, gy]]
  · pexact false_elim[outside[xa]]

/-- The axiom of choice gives dependent choice. A choice graph `g` selects for each member of
`a` a member related to it, and iterating `g` from any member of `a` gives the sequence. -/
fol_theorem DC_of_AC : ZF ⊢ AC → DC := by
  pintro choice a r w hw inhabited entire
  pcases (exists_choice_graph (fun x y => valueAt r x y))(a, a)[choice, entire]
    with ⟨g, graph, values⟩
  pexact exists_sequence_of_choice_graph(a, r, w, g)[hw, inhabited, graph, values]

/-! ## Countable choice from dependent choice

Let `e` inject the family `a` of nonempty sets into the finite ordinals. Dependent choice is
applied to the partial choice functions on `a`, with the relation `choiceExtension`: each step
adds a value at the member of least index that has none. Along the resulting sequence, the
members of index below `n` all have values after finitely many steps. The choice function takes
at each member `x` the value given by the first graph of the sequence that has a value at `x`.

- `exists_choiceExtension` extends a partial choice function on a countable family by one step.
- `choiceExtension_defined_below_successor` shows that such a step reaches the next index.
- `choiceFunction_of_partialChoice_sequence` reads a choice function off a sequence of partial
  choice functions.
- `CC_of_DC` applies dependent choice to the partial choice functions on a countable family.
- `CC_of_AC` restricts the axiom of choice to countable families.
-/

/-- Every partial choice function `g` on a family `a` of nonempty sets that injects into an
ordinal has a next step `k`, which is again a partial choice function contained in the product
`c` of `a` and its union. -/
fol_theorem exists_choiceExtension : ZF ⊢ ∀ a e w u c g, ordinal w →
    injectiveGraph(e, a, w) → (∀ x, x ∈ a → ∃ v, v ∈ x) → sUnion a u →
    cartesianProduct(a, u, c) → partialChoice(g) → subset g c →
    ∃ k, choiceExtension(a, e, g, k) ∧ partialChoice(k) ∧ subset k c := by
  pintro a e w u c g ow ⟨eGraph, into, _⟩ inhabited un product choice gc
  phave cases : (∀ x, x ∈ a → ∃ y, valueAt g x y) ∨ ¬ ∀ x, x ∈ a → ∃ y, valueAt g x y
  · pcontradiction
    pintro neither
    pexact and_left[neither, and_right[neither]]
  pcases cases with everywhere | missing
  · pexact ⟨g, or_right[⟨everywhere, rfl⟩], choice, gc⟩
  · phave least : ∃ j, ordinal j ∧ (∃ x, x ∈ a ∧ valueAt e x j ∧ ¬ ∃ y, valueAt g x y) ∧
        ∀ i, i ∈ j → ¬ ∃ x, x ∈ a ∧ valueAt e x i ∧ ¬ ∃ y, valueAt g x y
    · papply (exists_least_ordinal
        (fun j => ∃ x, x ∈ a ∧ valueAt e x j ∧ ¬ ∃ y, valueAt g x y))
      pcontradiction
      pintro absent
      papply missing
      pintro x xa
      pcontradiction
      pintro undefined
      papply absent
      pcases and_right[eGraph](x)[xa] with ⟨j, ej, _⟩
      pexact ⟨j, ordinal_of_mem(w, j)[ow, into(x, j)[xa, ej]], x, xa, ej, undefined⟩
    pcases least with ⟨j, _, ⟨x, xa, ej, undefined⟩, minimal⟩
    pcases inhabited(x)[xa] with ⟨v, vx⟩
    pcases orderedPair_exists(x, v) with ⟨q, pair⟩
    pcases insert_exists(g, q) with ⟨k, ins⟩
    phave earlier : ∀ z i, z ∈ a → valueAt e z i → i ∈ j → ∃ y, valueAt g z y
    · pintro z i za ei ij
      pcontradiction
      pintro absent
      pexact minimal(i)[ij, ⟨z, za, ei, absent⟩]
    pexists k
    pconstructor
    · pexact or_left[⟨x, v, q, j, xa, ej, undefined, earlier, vx, pair, ins⟩]
    pconstructor
    · pexact partialChoice_insert(g, x, v, q, k)[choice, undefined, vx, pair, ins]
    pintro t tk
    pcases and_left[ins(t), tk] with tg | tq
    · pexact gc(t)[tg]
    · prw [tq]
      pexact and_right[product(q), ⟨x, v, xa, and_right[un(v), ⟨x, xa, vx⟩], pair⟩]

/-- One step of `choiceExtension` reaches the next index. If `g` has a value at every member of
`a` with index below `n`, then its next step `h` has a value at every member with index below
the successor `m` of `n`. -/
fol_theorem choiceExtension_defined_below_successor : ZF ⊢ ∀ a e w g h n m, ordinal w →
    injectiveGraph(e, a, w) → choiceExtension(a, e, g, h) → ordinal n → successor n m →
    (∀ x j, x ∈ a → valueAt e x j → j ∈ n → ∃ y, valueAt g x y) →
    ∀ x j, x ∈ a → valueAt e x j → j ∈ m → ∃ y, valueAt h x y := by
  pintro a e w g h n m ow ⟨_, into, injective⟩ extension on step below x j xa ej jm
  pcases extension with
    ⟨first, v, t, i, firstA, ei, undefined, minimal, _, pair, ins⟩ | ⟨everywhere, same⟩
  · phave old : ∀ y, valueAt g x y → ∃ y, valueAt h x y
    · pintro y value
      pexists y
      papply valueAt_of_subset(g, h, x, y)
      · pintro d dg
        pexact and_right[ins(d), or_left[dg]]
      · pexact value
    pcases and_left[step(j), jm] with jn | jeq
    · pcases below(x, j)[xa, ej, jn] with ⟨y, gy⟩
      pexact old(y)[gy]
    · phave cases : (∃ y, valueAt g x y) ∨ ¬ ∃ y, valueAt g x y
      · pcontradiction
        pintro neither
        pexact and_left[neither, and_right[neither]]
      pcases cases with ⟨y, gy⟩ | absent
      · pexact old(y)[gy]
      · phave io : ordinal i := ordinal_of_mem(w, i)[ow, into(first, i)[firstA, ei]]
        pcases ordinal_trichotomy(i, n)[io, on] with lt | eq | gt
        · pexact false_elim[undefined[below(first, i)[firstA, ei, lt]]]
        · prw [jeq, ← eq] at ej
          phave sameMember : first = x := injective(first, x, i)[firstA, xa, ei, ej]
          prw [sameMember] at pair
          pexact ⟨v, valueAt_of_orderedPair(h, x, v, t)[and_right[ins(t), or_right[rfl]], pair]⟩
        · prw [← jeq] at gt
          pexact false_elim[absent[minimal(x, j)[xa, ej, gt]]]
  · prw [same]
    pexact everywhere(x)[xa]

/-- A sequence `f` of partial choice functions, indexed by an ordinal `w`, gives a choice
function on a family `a` when each member of `a` has a value in some graph of the sequence. The
value at `x` is the one given by the first graph that has a value at `x`. -/
fol_theorem choiceFunction_of_partialChoice_sequence : ZF ⊢ ∀ a f w, ordinal w →
    functionOn f w → (∀ k g, valueAt f k g → partialChoice(g)) →
    (∀ x, x ∈ a → ∃ k g, valueAt f k g ∧ ∃ y, valueAt g x y) →
    ∃ s, choiceFunction(a, s) := by
  pintro a f w ow fGraph choices covered
  papply (choice_function_of_unique_selection (fun x y => ∃ k g, valueAt f k g ∧
    valueAt g x y ∧ ∀ i h, i ∈ k → valueAt f i h → ¬ ∃ z, valueAt h x z))(a)
  pintro x xa
  pcases covered(x)[xa] with ⟨start, first, atStart, defined⟩
  phave least : ∃ k, ordinal k ∧ (∃ g, valueAt f k g ∧ ∃ y, valueAt g x y) ∧
      ∀ i, i ∈ k → ¬ ∃ g, valueAt f i g ∧ ∃ y, valueAt g x y
  · papply (exists_least_ordinal (fun k => ∃ g, valueAt f k g ∧ ∃ y, valueAt g x y))
    phave startW := mem_of_valueAt(f, w, start, first)[fGraph, atStart]
    pexact ⟨start, ordinal_of_mem(w, start)[ow, startW], first, atStart, defined⟩
  pcases least with ⟨k, ok, ⟨g, fg, y, gy⟩, minimal⟩
  phave kw : k ∈ w := mem_of_valueAt(f, w, k, g)[fGraph, fg]
  pcases choices(k, g)[fg] with ⟨members, single⟩
  pexists y
  pconstructor
  · phave earlier : ∀ i h, i ∈ k → valueAt f i h → ¬ ∃ z, valueAt h x z
    · pintro i h ik fh value
      pexact minimal(i)[ik, ⟨h, fh, value⟩]
    pexact ⟨k, g, fg, gy, earlier⟩
  pconstructor
  · pexact members(x, y)[gy]
  pintro z ⟨l, h, fh, hz, minimalL⟩
  phave lo : ordinal l := ordinal_of_mem(w, l)[ow, mem_of_valueAt(f, w, l, h)[fGraph, fh]]
  pcases ordinal_trichotomy(k, l)[ok, lo] with lt | eq | gt
  · pexact false_elim[minimalL(k, g)[lt, fg, ⟨y, gy⟩]]
  · prw [← eq] at fh
    phave same : h = g := valueAt_unique(f, w, k, h, g)[fGraph, kw, fh, fg]
    prw [same] at hz
    pexact single(x, z, y)[hz, gy]
  · pexact false_elim[minimal(l)[gt, ⟨h, fh, z, hz⟩]]

/-- Dependent choice gives countable choice. -/
fol_theorem CC_of_DC : ZF ⊢ DC → CC := by
  pintro dc a ⟨w, hw, e, injection⟩ inhabited
  phave ow : ordinal w := ordinal_omega(w)[hw]
  pcases ZF.unionSet(a) with ⟨u, un⟩
  pcases exists_cartesianProduct(a, u) with ⟨c, product⟩
  pcases ZF.powerSet(c) with ⟨p, power⟩
  pcases (separate (fun b g => partialChoice(g)))(p) with ⟨s, hs⟩
  pcases exists_cartesianProduct(s, s) with ⟨q, square⟩
  pcases (exists_subrelation (fun g k => choiceExtension(a, e, g, k)))(s, s, q)[square]
    with ⟨r, _, rel⟩
  phave sequence : ∃ f, functionOn f w ∧ (∀ n g, valueAt f n g → g ∈ s) ∧
      ∀ n m g k, successor n m → valueAt f n g → valueAt f m k → valueAt r g k
  · papply dc(s, r, w)[hw]
    · pcases ZF.emptySet with ⟨z, hz⟩
      pexists z
      papply hs(z)
      pconstructor
      · papply power(z)
        pintro t tz
        pexact false_elim[hz(t)[tz]]
      pconstructor
      · pintro x y ⟨t, tz, _⟩
        pexact false_elim[hz(t)[tz]]
      · pintro x y l ⟨t, tz, _⟩ second
        pexact false_elim[hz(t)[tz]]
    · pintro g gs
      pcases and_left[hs(g), gs] with ⟨gp, choice⟩
      pcases exists_choiceExtension(a, e, w, u, c, g)[ow, injection, inhabited, un,
          product, choice, and_left[power(g), gp]] with ⟨k, step, choiceK, kc⟩
      phave ks : k ∈ s := and_right[hs(k), ⟨and_right[power(k), kc], choiceK⟩]
      pexact ⟨k, ks, and_right[rel(g, k), ⟨gs, ks, step⟩]⟩
  pcases sequence with ⟨f, fGraph, inS, steps⟩
  phave covered : ∀ n, finiteOrdinal n → ∃ k g, valueAt f k g ∧
      ∀ x j, x ∈ a → valueAt e x j → j ∈ n → ∃ y, valueAt g x y
  · pintro n fn
    pinduction n using finiteOrdinal_induction
    · pintro z hz
      pcases and_right[fGraph](z)[and_right[hw(z), finiteOrdinal_empty(z)[hz]]] with ⟨g, fg, _⟩
      pexists z, g
      pconstructor
      · pexact fg
      pintro x j xa ej jz
      pexact false_elim[hz(j)[jz]]
    · pintro n m fn step ⟨k, g, fg, below⟩
      pcases successor_exists(k) with ⟨l, next⟩
      phave kw : k ∈ w := mem_of_valueAt(f, w, k, g)[fGraph, fg]
      phave lw : l ∈ w := and_right[hw(l), finiteOrdinal_successor(k, l)[and_left[hw(k), kw], next]]
      pcases and_right[fGraph](l)[lw] with ⟨h, fh, _⟩
      pcases and_left[rel(g, h), steps(k, l, g, h)[next, fg, fh]] with ⟨_, _, extension⟩
      pexists l, h
      pconstructor
      · pexact fh
      pexact choiceExtension_defined_below_successor(a, e, w, g, h, n, m)[ow, injection,
          extension, and_left[fn], step, below]
    · pexact fn
  papply choiceFunction_of_partialChoice_sequence(a, f, w)[ow, fGraph]
  · pintro k g fg
    pexact and_right[and_left[hs(g), inS(k, g)[fg]]]
  · pintro x xa
    pcases injection with ⟨eGraph, into, _⟩
    pcases and_right[eGraph](x)[xa] with ⟨j, ej, _⟩
    pcases successor_exists(j) with ⟨n, step⟩
    phave jw : j ∈ w := into(x, j)[xa, ej]
    pcases covered(n)[finiteOrdinal_successor(j, n)[and_left[hw(j), jw], step]]
      with ⟨k, g, fg, below⟩
    pexact ⟨k, g, fg, below(x, j)[xa, ej, successor_mem_self(j, n)[step]]⟩

/-- The axiom of choice gives countable choice, since a countable family is a family. -/
fol_theorem CC_of_AC : ZF ⊢ AC → CC := by
  pintro choice a count inhabited
  pexact choice(a)[inhabited]

/-! ## The partition principle from the axiom of choice

`PP_of_AC` turns a right inverse of a surjection into an injection.
-/

/-- The axiom of choice gives the partition principle. Under choice, a surjection from `a` onto
`b` has a right inverse, and a right inverse is an injection from `b` into `a`. -/
fol_theorem PP_of_AC : ZF ⊢ AC → PP := by
  pintro choice f a b surjection
  pcases and_left[AC_iff_surjectionRightInverse, choice](f, a, b)[surjection]
    with ⟨g, gGraph, rightInv⟩
  pcases surjection with ⟨graph, _, _⟩
  pexact ⟨g, injectiveGraph_of_rightInverse(f, g, a, b)[graph, gGraph, rightInv]⟩

/-! ## Consequences of countable choice

- `exists_choice_graph_of_countable` selects a value of a total relation at every member of a
  countable set.
- `countable_sUnion` shows that the union of a countable family of countable sets is countable.
- `omega_injectsInto_of_infinite` injects the set of finite ordinals into every infinite set.
- `infinite_iff_omega_injectsInto` states that a set is infinite exactly when the set of finite
  ordinals injects into it.
- `dedekindInfinite_of_infinite` and `infinite_iff_dedekindInfinite` show that the infinite
  sets are the Dedekind-infinite sets.
- `regularCardinal_of_successorCardinal_omega` and `regularCardinal_aleph_one` show that the
  successor cardinal of ω, which is `ℵ_1`, is a regular cardinal.
-/

/-- Countable choice gives a function on a countable set `d` that selects, for every member
`b`, a value `v` in `c` with `P(b, v)`. The sets of admissible values form a countable family,
and a choice function on this family is composed with the map from `b` to its set of
values. -/
fol_theorem exists_choice_graph_of_countable (P : formula of 2) : ZF ⊢ ∀ d c, CC →
    countable(d) → (∀ b, b ∈ d → ∃ v, v ∈ c ∧ P(b, v)) →
    ∃ f, functionOn f d ∧ ∀ b v, b ∈ d → valueAt f b v → v ∈ c ∧ P(b, v) := by
  pintro d c choice count total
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
    · pexact (countable_of_partial_surjection
        (fun b s => ∀ u, u ∈ s ↔ u ∈ c ∧ P(b, u)))(d, a)[count, fibers, sameFiber]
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

/-- Under countable choice, the union `u` of a countable family `a` of countable sets is
countable. Countable choice selects an injection of each member of `a` into the finite
ordinals. A point `y` of the union is then indexed by the pairs `(n, i)` where `n` is the index
of a member `x` of `a` containing `y` and `i` is the image of `y` under the injection selected
for `x`. -/
fol_theorem countable_sUnion : ZF ⊢ ∀ a u, CC → countable(a) →
    (∀ x, x ∈ a → countable(x)) → sUnion a u → countable(u) := by
  pintro a u choice count members un
  pcases exists_omega with ⟨w, hw⟩
  pcases exists_cartesianProduct(u, w) with ⟨c, product⟩
  pcases ZF.powerSet(c) with ⟨p, power⟩
  phave selection : ∃ g, functionOn g a ∧
      ∀ x f, x ∈ a → valueAt g x f → f ∈ p ∧ injectiveGraph(f, x, w)
  · papply (exists_choice_graph_of_countable
      (fun x f => injectiveGraph(f, x, w)))(a, p)[choice, count]
    pintro x xa
    pcases members(x)[xa] with ⟨v, hv, f, injection⟩
    prw [omega_unique(v, w)[hv, hw]] at injection
    pexists f
    pconstructor
    · papply power(f)
      pintro t tf
      pcases injection with ⟨⟨pairs, _⟩, into, _⟩
      pcases pairs(t)[tf] with ⟨y, i, yx, pair⟩
      phave yu : y ∈ u := and_right[un(y), ⟨x, xa, yx⟩]
      phave iw : i ∈ w := into(y, i)[yx, valueAt_of_orderedPair(f, y, i, t)[tf, pair]]
      pexact and_right[product(t), ⟨y, i, yu, iw, pair⟩]
    · pexact injection
  pcases selection with ⟨g, gGraph, valid⟩
  pcases count with ⟨v, hv, e, indexing⟩
  prw [omega_unique(v, w)[hv, hw]] at indexing
  pcases indexing with ⟨eGraph, eInto, eInjective⟩
  papply (countable_of_pair_partial_surjection (fun n i y => ∃ x f,
    x ∈ a ∧ valueAt e x n ∧ valueAt g x f ∧ valueAt f y i))(u, w)[hw]
  · pintro y yu
    pcases and_left[un(y), yu] with ⟨x, xa, yx⟩
    pcases and_right[eGraph](x)[xa] with ⟨n, en, _⟩
    pcases and_right[gGraph](x)[xa] with ⟨f, gf, _⟩
    pcases valid(x, f)[xa, gf] with ⟨_, fGraph, into, _⟩
    pcases and_right[fGraph](y)[yx] with ⟨i, fi, _⟩
    pexact ⟨n, i, eInto(x, n)[xa, en], into(y, i)[yx, fi], x, f, xa, en, gf, fi⟩
  · pintro n i y z ⟨x, f, xa, ex, gx, fy⟩ ⟨t, h, ta, et, atT, hz⟩
    phave sameMember : t = x := eInjective(t, x, n)[ta, xa, et, ex]
    prw [sameMember] at atT
    phave sameGraph : h = f := valueAt_unique(g, a, x, h, f)[gGraph, xa, atT, gx]
    prw [sameGraph] at hz
    pcases valid(x, f)[xa, gx] with ⟨_, fGraph, _, injective⟩
    pexact injective(y, z, i)[mem_of_valueAt(f, x, y, i)[fGraph, fy],
        mem_of_valueAt(f, x, z, i)[fGraph, hz], fy, hz]

/-- Under countable choice, the set `w` of finite ordinals injects into every infinite set `a`.
Countable choice selects an injection of each finite ordinal into `a`. The points reached by
these injections form a countable subset `u` of `a`. This subset is infinite, since each finite
ordinal injects into it, so `w` injects into `u`. -/
fol_theorem omega_injectsInto_of_infinite : ZF ⊢ ∀ a w, CC → omega(w) → infinite(a) →
    injectsInto(w, a) := by
  pintro a w choice hw unbounded
  pcases exists_cartesianProduct(w, a) with ⟨c, product⟩
  pcases ZF.powerSet(c) with ⟨p, power⟩
  phave ow : ordinal w := ordinal_omega(w)[hw]
  phave injections := finiteOrdinal_injectsInto_of_infinite(a)[unbounded]
  phave selection : ∃ g, functionOn g w ∧
      ∀ n f, n ∈ w → valueAt g n f → f ∈ p ∧ injectiveGraph(f, n, a)
  · papply (exists_choice_graph_of_countable
      (fun n f => injectiveGraph(f, n, a)))(w, p)[choice]
    · pexists w
      pconstructor
      · pexact hw
      papply injectsInto_of_subset(w, w)
      pintro t ht
      pexact ht
    pintro n nw
    pcases injections(n)[and_left[hw(n), nw]] with ⟨f, injection⟩
    pexists f
    pconstructor
    · papply power(f)
      pintro t tf
      pcases injection with ⟨⟨pairs, _⟩, into, _⟩
      pcases pairs(t)[tf] with ⟨i, y, hi, pair⟩
      phave iw : i ∈ w := mem_of_mem_of_ordinal(w, n, i)[ow, nw, hi]
      phave ya : y ∈ a := into(i, y)[hi, valueAt_of_orderedPair(f, i, y, t)[tf, pair]]
      pexact and_right[product(t), ⟨i, y, iw, ya, pair⟩]
    · pexact injection
  pcases selection with ⟨g, gGraph, valid⟩
  pcases (ZF.separate (fun b y => ∃ n i f, valueAt g n f ∧ valueAt f i y))(a) with ⟨u, hu⟩
  phave small : countable(u)
  · papply (countable_of_pair_partial_surjection
      (fun n i y => ∃ f, valueAt g n f ∧ valueAt f i y))(u, w)[hw]
    · pintro y yu
      pcases and_left[hu(y), yu] with ⟨_, n, i, f, gn, fi⟩
      phave nw : n ∈ w := mem_of_valueAt(g, w, n, f)[gGraph, gn]
      pcases valid(n, f)[nw, gn] with ⟨_, fGraph, _, _⟩
      phave im := mem_of_valueAt(f, n, i, y)[fGraph, fi]
      pexact ⟨n, i, nw, mem_of_mem_of_ordinal(w, n, i)[ow, nw, im], f, gn, fi⟩
    · pintro n i y z ⟨f, gn, fy⟩ ⟨h, hn, hz⟩
      phave nw : n ∈ w := mem_of_valueAt(g, w, n, f)[gGraph, gn]
      phave sameGraph : h = f := valueAt_unique(g, w, n, h, f)[gGraph, nw, hn, gn]
      prw [sameGraph] at hz
      pcases valid(n, f)[nw, gn] with ⟨_, fGraph, _, _⟩
      pexact valueAt_unique(f, n, i, y, z)[fGraph, mem_of_valueAt(f, n, i, y)[fGraph, fy], fy, hz]
  pcases small with ⟨v, hv, uv⟩
  prw [omega_unique(v, w)[hv, hw]] at uv
  phave unboundedU : infinite(u)
  · pintro ⟨k, fk, bij⟩
    pcases successor_exists(k) with ⟨m, step⟩
    papply not_successor_injectsInto_of_finiteOrdinal(k)[fk](m)[step]
    papply injectsInto_trans(m, u, k)
    · phave mw : m ∈ w := and_right[hw(m), finiteOrdinal_successor(k, m)[fk, step]]
      pcases and_right[gGraph](m)[mw] with ⟨f, gm, _⟩
      pcases valid(m, f)[mw, gm] with ⟨_, injection⟩
      pexists f
      papply injectiveGraph_of_values_mem(f, m, a, u)[injection]
      pintro i y im fi
      pexact and_right[hu(y), ⟨and_left[and_right[injection]](i, y)[im, fi], m, i, f, gm, fi⟩]
    · pexact injectsInto_of_equinumerous(u, k)[equinumerous_symm(k, u)[bij]]
  papply injectsInto_trans(w, u, a)
  · pexact omega_injectsInto_of_infinite_countable(w, u)[hw, uv, unboundedU]
  · papply injectsInto_of_subset(u, a)
    pintro y yu
    pexact and_left[and_left[hu(y), yu]]

/-- Under countable choice, a set is infinite exactly when the set of finite ordinals injects
into it. The direction from the injection to infinity does not use choice. -/
fol_theorem infinite_iff_omega_injectsInto : ZF ⊢ ∀ a w, CC → omega(w) →
    (infinite(a) ↔ injectsInto(w, a)) := by
  pintro a w choice hw
  pconstructor
  · pexact omega_injectsInto_of_infinite(a, w)[choice, hw]
  · pexact infinite_of_omega_injectsInto(w, a)[hw]

/-- Under countable choice, every infinite set is Dedekind-infinite, because the set of finite
ordinals injects into it. -/
fol_theorem dedekindInfinite_of_infinite : ZF ⊢ ∀ a, CC → infinite(a) →
    dedekindInfinite(a) := by
  pintro a choice inf
  pcases exists_omega with ⟨w, hw⟩
  pexact dedekindInfinite_of_omega_injectsInto(w, a)[hw,
      omega_injectsInto_of_infinite(a, w)[choice, hw, inf]]

/-- Under countable choice, a set is infinite exactly when it is Dedekind-infinite. The
direction from Dedekind-infinite to infinite does not use choice. -/
fol_theorem infinite_iff_dedekindInfinite : ZF ⊢ ∀ a, CC →
    (infinite(a) ↔ dedekindInfinite(a)) := by
  pintro a choice
  pconstructor
  · pexact dedekindInfinite_of_infinite(a)[choice]
  · pexact infinite_of_dedekindInfinite(a)

/-- Under countable choice, the successor cardinal `s` of ω is regular. A cofinal map from a
member `c` of `s` would present `s` as the union of its values. The set of these values is
countable, because `c` is, and each value is a countable ordinal. So `s` would be a countable
union of countable sets. -/
fol_theorem regularCardinal_of_successorCardinal_omega : ZF ⊢ ∀ w s, CC → omega(w) →
    successorCardinal(w, s) → regularCardinal(s) := by
  pintro w s choice hw next
  phave cs : cardinal(s) := and_left[and_right[next]]
  phave ws : w ∈ s := and_left[and_right[and_right[next]]]
  phave os : ordinal s := and_left[cs]
  phave infS : infinite(s)
  · papply infinite_of_omega_subset(w, s)[hw]
    pintro n hn
    pexact mem_of_mem_of_ordinal(s, w, n)[os, ws, hn]
  phave limit : limitOrdinal s := limitOrdinal_of_infinite_cardinal(s)[cs, infS]
  pcases exists_cofinality(s)[os] with ⟨c, hc⟩
  phave same : c = s
  · pcases cofinality_mem_or_eq(s, c)[os, hc] with below | eq
    · pexfalso
      pcases and_left[and_right[hc]] with ⟨f, fGraph, fInto, fCofinal⟩
      pcases (ZF.separate (fun d y => ∃ i, i ∈ c ∧ valueAt f i y))(s) with ⟨a, ha⟩
      pcases ZF.unionSet(a) with ⟨u, hu⟩
      phave small : countable(u)
      · papply countable_sUnion(a, u)[choice]
        · papply (countable_of_partial_surjection (fun i y => valueAt f i y))(c, a)
          · pexact ⟨w, hw, injectsInto_of_mem_successorCardinal(w, s, c)[next, below]⟩
          · pintro y ya
            pexact and_right[and_left[ha(y), ya]]
          · pintro i y z fy fz
            pexact valueAt_unique(f, c, i, y, z)[fGraph, mem_of_valueAt(f, c, i, y)[fGraph, fy],
                fy, fz]
        · pintro y ya
          pexact ⟨w, hw, injectsInto_of_mem_successorCardinal(w, s, y)[next,
              and_left[and_left[ha(y), ya]]]⟩
        · pexact hu
      pcases small with ⟨v, hv, uInto⟩
      prw [omega_unique(v, w)[hv, hw]] at uInto
      papply not_injectsInto_of_mem_cardinal(w, s)[cs, ws]
      papply injectsInto_trans(s, u, w)
      · papply injectsInto_of_subset(s, u)
        pintro x hx
        pcases successor_exists(x) with ⟨n, succ⟩
        pcases fCofinal(n)[successor_mem_of_mem_limitOrdinal(s, x, n)[limit, hx, succ]]
            with ⟨i, y, hi, fy, above⟩
        phave ys : y ∈ s := fInto(i, y)[hi, fy]
        phave xy : x ∈ y
        · pcases above with lt | eq
          · pexact mem_of_mem_of_ordinal(y, n, x)[ordinal_of_mem(s, y)[os, ys], lt,
                successor_mem_self(x, n)[succ]]
          · prw [← eq]
            pexact successor_mem_self(x, n)[succ]
        pexact and_right[hu(x), ⟨y, and_right[ha(y), ⟨ys, i, hi, fy⟩], xy⟩]
      · pexact uInto
    · pexact eq
  prw [same] at hc
  pexact ⟨cs, infS, hc⟩

/-- Under countable choice, `ℵ_1` is a regular cardinal. -/
fol_theorem regularCardinal_aleph_one : ZF ⊢ ∀ e one k, CC → empty e → successor e one →
    aleph(one, k) → regularCardinal(k) := by
  pintro e one k choice he succ hk
  pcases exists_omega with ⟨w, hw⟩
  pexact regularCardinal_of_successorCardinal_omega(w, k)[choice, hw,
      successorCardinal_of_aleph(e, one, w, k)[aleph_empty(e, w)[he, hw], succ, hk]]

end ZF

end FOL

end
