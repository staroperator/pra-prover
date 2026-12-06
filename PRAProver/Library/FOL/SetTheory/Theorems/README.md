# Theorems of set theory

This folder holds the theorems proved inside set theory. Each one has the form `T ⊢ A`: the
first-order theory `T` proves the sentence `A` of the membership language. Three theories occur:

- `ZF`, Zermelo–Fraenkel set theory;
- `ZFC`, which adds the axiom of choice `AC`;
- `ZFL`, which adds the sentence `vEqualsL` ("every set is constructible") to `ZF`.

The definitions used in the statements are in [`../Defs`](../Defs). This page lists the
well-known results; the many lemmas behind them are in the files it links to.

## Ordinals and cardinals (`ZF`)

| Result | Theorem | File |
| --- | --- | --- |
| Transfinite induction | `ZF.ordinal_induction` | [`ZF/Ordinal.lean`](ZF/Ordinal.lean) |
| Transfinite recursion | `ZF.recursive_history_exists_unique` | [`ZF/TransfiniteRecursion.lean`](ZF/TransfiniteRecursion.lean) |
| Mostowski collapse: a set on which membership is extensional is isomorphic to a transitive set | `ZF.mostowski_collapse` | [`ZF/Mostowski.lean`](ZF/Mostowski.lean) |
| Cantor's theorem: no function maps a set onto its power set, so no set is equinumerous with its power set | `ZF.not_surjectiveGraph_powerset`, `ZF.not_equinumerous_powerset` | [`ZF/Cardinal.lean`](ZF/Cardinal.lean) |
| Cantor–Schröder–Bernstein theorem: two sets that inject into each other are equinumerous | `ZF.equinumerous_of_injectsInto` | [`ZF/Cardinal.lean`](ZF/Cardinal.lean) |
| Hartogs' theorem: for every set there is a least ordinal that does not inject into it | `ZF.exists_hartogs` | [`ZF/Hartogs.lean`](ZF/Hartogs.lean) |
| The Hartogs ordinal of a cardinal is its successor cardinal, so every cardinal has a successor cardinal | `ZF.successorCardinal_of_hartogs`, `ZF.hartogs_of_successorCardinal`, `ZF.exists_successorCardinal` | [`ZF/Hartogs.lean`](ZF/Hartogs.lean) |
| A set is Dedekind-infinite exactly when ω injects into it; a Dedekind-infinite set is infinite, and the converse holds for sets that inject into an ordinal | `ZF.dedekindInfinite_iff_omega_injectsInto`, `ZF.infinite_of_dedekindInfinite`, `ZF.dedekindInfinite_of_injectsInto_ordinal` | [`ZF/Cardinal/DedekindInfinite.lean`](ZF/Cardinal/DedekindInfinite.lean) |
| The double power set of an infinite set is Dedekind-infinite | `ZF.dedekindInfinite_powerset_powerset` | [`ZF/Cardinal/DedekindInfinite.lean`](ZF/Cardinal/DedekindInfinite.lean) |
| Hessenberg's theorem: the square of an infinite cardinal injects into the cardinal | `ZF.infinite_cardinal_square_injectsInto` | [`ZF/Cardinal/Square.lean`](ZF/Cardinal/Square.lean) |
| The cofinality of a limit ordinal is a regular cardinal | `ZF.regularCardinal_of_cofinality` | [`ZF/Cardinal/Cofinality.lean`](ZF/Cardinal/Cofinality.lean) |
| The alephs are the infinite cardinals: every ordinal `i` has an `ℵ_i`, and every infinite cardinal is some `ℵ_i` | `ZF.exists_aleph`, `ZF.exists_aleph_of_infinite_cardinal` | [`ZF/Cardinal/Aleph.lean`](ZF/Cardinal/Aleph.lean) |
| Fixed points of the aleph function: above every ordinal there is a cardinal `k` with `ℵ_k = k` | `ZF.exists_aleph_self` | [`ZF/Cardinal/Aleph.lean`](ZF/Cardinal/Aleph.lean) |
| For a limit ordinal `i`, `ℵ_i` has the same cofinality as `i`; so `ℵ_ω` has cofinality ω and is a singular cardinal | `ZF.cofinality_aleph_of_limitOrdinal`, `ZF.cofinality_aleph_omega`, `ZF.not_regularCardinal_aleph_omega` | [`ZF/Cardinal/Cofinality.lean`](ZF/Cardinal/Cofinality.lean) |
| Pigeonhole principle: a function from a regular cardinal `k` into a smaller ordinal takes some value at `k` many arguments | `ZF.exists_fiber_equinumerous_of_regularCardinal` | [`ZF/Cardinal/Cofinality.lean`](ZF/Cardinal/Cofinality.lean) |

## Cardinal arithmetic (`ZF`)

Sets are compared by injections. The sum of two sets is their disjoint union, the product is
the Cartesian product, and the power `b^a` is the set of functions from `a` to `b`. The
theorems are in [`ZF/Cardinal/Arithmetic.lean`](ZF/Cardinal/Arithmetic.lean); `k` is an
infinite cardinal.

| Result | Theorem |
| --- | --- |
| The functions from `a` to a set with two members correspond to the subsets of `a` | `ZF.functionSet_equinumerous_powerset` |
| `k + a` is equinumerous with `k` when `a` injects into `k` | `ZF.disjointUnion_equinumerous_of_infinite_cardinal` |
| `k × a` is equinumerous with `k` when `a` is nonempty and injects into `k` | `ZF.cartesianProduct_equinumerous_of_infinite_cardinal` |
| `b^k` is equinumerous with the power set of `k` when `b` has two members and injects into that power set | `ZF.functionSet_equinumerous_powerset_of_infinite_cardinal` |

## The axiom of choice

`ZF` proves that each of the following sentences is equivalent to the axiom of choice.

| Sentence | Theorem | File |
| --- | --- | --- |
| Well-ordering theorem: every set has a well-order | `ZF.AC_iff_wellOrderingTheorem` | [`ZF/Choice/WellOrder.lean`](ZF/Choice/WellOrder.lean) |
| Zorn's lemma | `ZF.AC_iff_zornLemma` | [`ZF/Choice/Zorn.lean`](ZF/Choice/Zorn.lean) |
| Hausdorff's maximal principle: every partially ordered set has a maximal chain | `ZF.AC_iff_hausdorffMaximalPrinciple` | [`ZF/Choice/Zorn.lean`](ZF/Choice/Zorn.lean) |
| Of any two sets, one injects into the other | `ZF.AC_iff_cardinalComparability` | [`ZF/Choice/Cardinal.lean`](ZF/Choice/Cardinal.lean) |
| Tarski's theorem: every infinite set is equinumerous with its square | `ZF.AC_iff_infiniteSquareEquinumerous` | [`ZF/Choice/Cardinal.lean`](ZF/Choice/Cardinal.lean) |

The generalized continuum hypothesis gives the axiom of choice
([`ZF/CH/Choice.lean`](ZF/CH/Choice.lean)):

```lean
theorem ZF.AC_of_GCH : ZF ⊢ GCH → AC
```

With the aleph function, where `aleph(i, k)` says that `k` is `ℵ_i`, the two continuum
hypotheses take their familiar forms: `ℵ_1` is equinumerous with the power set of ω, and every
`ℵ_{i+1}` is equinumerous with the power set of `ℵ_i`
([`ZF/CH/Aleph.lean`](ZF/CH/Aleph.lean), [`ZFC/CH/Cardinal.lean`](ZFC/CH/Cardinal.lean)):

```lean
theorem ZF.GCH_iff_AC_and_aleph : ZF ⊢ GCH ↔ AC ∧ ∀ i j k s p, aleph(i, k) →
    successor i j → aleph(j, s) → powerset k p → equinumerous(s, p)
theorem ZFC.GCH_iff_aleph : ZFC ⊢ GCH ↔ ∀ i j k s p, aleph(i, k) → successor i j →
    aleph(j, s) → powerset k p → equinumerous(s, p)
theorem ZFC.CH_iff_aleph : ZFC ⊢ CH ↔ ∀ e one w k p, empty e → successor e one → omega(w) →
    aleph(one, k) → powerset w p → equinumerous(k, p)
```

Under GCH, `ZFC` computes the powers of infinite cardinals
([`ZFC/CH/Cardinal.lean`](ZFC/CH/Cardinal.lean)). Let `k` and `l` be infinite cardinals, `p`
the set of functions from `l` to `k`, and `c` the cofinality of `k`.

| Case | Size of `p` | Theorem |
| --- | --- | --- |
| `k` injects into `l` | the successor of `l` | `ZFC.functionSet_equinumerous_successorCardinal_of_injectsInto` |
| `l` is below `k`, and `c` injects into `l` | the successor of `k` | `ZFC.functionSet_equinumerous_successorCardinal_of_cofinality_injectsInto` |
| `l` is below `c` | `k` | `ZFC.functionSet_equinumerous_of_mem_cofinality` |

The axiom of choice gives three weaker principles: dependent choice `DC`, countable choice `CC`,
and the partition principle `PP`, which says that a set injects into every set that maps onto
it ([`ZF/Choice/Weak.lean`](ZF/Choice/Weak.lean)):

```lean
theorem ZF.DC_of_AC : ZF ⊢ AC → DC
theorem ZF.CC_of_DC : ZF ⊢ DC → CC
theorem ZF.PP_of_AC : ZF ⊢ AC → PP
```

The partition principle gives dependent choice. The proof passes through `ACWO`, the axiom of
choice for well-ordered families: every family of nonempty sets that injects into an ordinal
has a choice function
([`ZF/Choice/WellOrderedFamily.lean`](ZF/Choice/WellOrderedFamily.lean)):

```lean
theorem ZF.ACWO_of_PP : ZF ⊢ PP → ACWO
theorem ZF.DC_of_ACWO : ZF ⊢ ACWO → DC
theorem ZF.DC_of_PP : ZF ⊢ PP → DC
```

Under `ACWO`, the successor of an infinite cardinal is already a regular cardinal
(`ZF.regularCardinal_of_successorCardinal` in the same file).

Countable choice already gives four familiar facts, proved in `ZF` with `CC` as a hypothesis
in [`ZF/Choice/Weak.lean`](ZF/Choice/Weak.lean): the union of a countable family of countable
sets is countable (`ZF.countable_sUnion`), every infinite set contains a copy of ω
(`ZF.omega_injectsInto_of_infinite`), a set is infinite exactly when it is Dedekind-infinite
(`ZF.infinite_iff_dedekindInfinite`), and `ℵ_1` is a regular cardinal
(`ZF.regularCardinal_aleph_one`).

Dependent choice is equivalent to a statement about well-founded relations
([`ZF/Choice/WellFounded.lean`](ZF/Choice/WellFounded.lean)). A relation is well-founded when
every nonempty subset has a minimal member, one with no other member of the subset below it.
The well-orders are the well-founded total orders
(`ZF.wellOrder_iff_totalOrder_and_wellFounded`). A well-founded relation has no infinite
descending sequence (`ZF.not_exists_descendingSequence_of_wellFounded`), and
`DC` holds exactly when every relation without an infinite descending sequence is well-founded
(`ZF.DC_iff_wellFounded_of_not_exists_descendingSequence`).

In `ZFC`, every set is equinumerous with a cardinal (`ZFC.exists_cardinal_equinumerous` in
[`ZFC/Choice.lean`](ZFC/Choice.lean)), and the successor of an infinite cardinal is a regular
cardinal (`ZFC.regularCardinal_of_successorCardinal` in
[`ZFC/Cardinal/Cofinality.lean`](ZFC/Cardinal/Cofinality.lean)). A regular cardinal `k` is not
a union of fewer than `k` sets that are each smaller than `k`
(`ZFC.strictlyInjectsInto_iUnion_of_regularCardinal` in the same file).

König's theorem compares sums and products of indexed families in `ZFC`
([`ZFC/Cardinal/Cofinality.lean`](ZFC/Cardinal/Cofinality.lean)). If `g(i)` is smaller than
`h(i)` for every index `i` in `d`, then the sum `s` of the sets `g(i)` is smaller than the
product `p` of the sets `h(i)`:

```lean
theorem ZFC.konig_theorem : ZFC ⊢ ∀ g h d s p, functionOn g d → functionOn h d →
    (∀ i a b, i ∈ d → valueAt g i a → valueAt h i b → strictlyInjectsInto(a, b)) →
    iSum(g, d, s) → iProduct(h, d, p) → strictlyInjectsInto(s, p)
```

Two consequences are proved in the same file: an infinite cardinal `k` is smaller than the set
of functions from its cofinality to `k` (`ZFC.strictlyInjectsInto_functionSet_cofinality`), and
the cofinality of the cardinal of the power set of `k` does not inject into `k`
(`ZFC.not_injectsInto_cofinality_powerset`). In particular the cofinality of the continuum is
uncountable (`ZFC.not_countable_cofinality_powerset_omega`), so the continuum is not `ℵ_ω`
(`ZFC.not_equinumerous_aleph_omega_powerset_omega`), and `ℵ_ω` is smaller than the set of
functions from ω to `ℵ_ω` (`ZFC.strictlyInjectsInto_functionSet_aleph_omega`).

Hausdorff's formula, in the same file, computes the powers of a successor cardinal. Let `s` be
the successor of an infinite cardinal `k`, and `l` a nonzero cardinal. Write `p` for the set of
functions from `l` to `s` and `q` for the set of functions from `l` to `k`. Then `p` is
equinumerous with the product `q × s`:

```lean
theorem ZFC.hausdorff_formula : ZFC ⊢ ∀ k s l p q r, infinite(k) → successorCardinal(k, s) →
    cardinal(l) → nonempty(l) → functionSet(l, s, p) → functionSet(l, k, q) →
    cartesianProduct(q, s, r) → equinumerous(p, r)
```

## Gödel's constructible universe

`L(x)` says that `x` belongs to some level `L_α` of the constructible hierarchy. The modules are
in [`Constructible`](Constructible).

| Result | Theorem | File |
| --- | --- | --- |
| Levy reflection: every formula is reflected by unboundedly many levels of `L` | `SetTheory.Reflection.reflectingLevels_provable` | [`Constructible/ZF/Reflection.lean`](Constructible/ZF/Reflection.lean) |
| Condensation: the Mostowski collapse of a suitably closed set is a level of `L` | `ZF.exists_constructibleLevel_of_collapse` | [`Constructible/Condensation.lean`](Constructible/Condensation.lean) |

If every set is constructible, then the axiom of choice and the generalized continuum hypothesis
hold ([`Constructible/Choice.lean`](Constructible/Choice.lean),
[`Constructible/CH.lean`](Constructible/CH.lean)):

```lean
theorem ZF.AC_of_vEqualsL : ZF ⊢ vEqualsL → AC
theorem ZFL.AC : ZFL ⊢ AC
theorem ZFL.GCH : ZFL ⊢ GCH
theorem ZFL.CH : ZFL ⊢ CH
```
