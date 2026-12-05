module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Arithmetic
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Cardinal

/-!
# Regular cardinals and König's theorem in ZFC

This module proves results about infinite cardinals in `ZFC`. It first shows that the
successor of an infinite cardinal is regular, that is, equal to its own cofinality. It then
proves König's theorem, `ZFC.konig_theorem`: if `g(i)` is smaller than `h(i)` for every index
`i`, then the sum of the sets `g(i)` is smaller than the product of the sets `h(i)`. The next
two sections apply König's theorem to an infinite cardinal and its cofinality. They conclude
that the cofinality of the continuum is uncountable, so the continuum is not `ℵ_ω`. The last
two sections show that a regular cardinal is not a union of fewer smaller sets, and prove
Hausdorff's formula for the powers of a successor cardinal.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

/-!
## Successor cardinals
`regularCardinal_of_successorCardinal`: the successor of an infinite cardinal is a regular
cardinal.
-/

/-- The successor `s` of an infinite cardinal `k` is regular. A cofinal map from a member `c`
of `s` would present `s` as a union, indexed by `c`, of members of `s`. The index set and each
of these members inject into `k`, so `s` would inject into `k × k` and then into `k`. -/
fol_theorem regularCardinal_of_successorCardinal : ZFC ⊢ ∀ k s, infinite(k) →
    successorCardinal(k, s) → regularCardinal(s) := by
  pintro k s inf next
  phave ck : cardinal(k) := and_left[next]
  phave cs : cardinal(s) := and_left[and_right[next]]
  phave ks : k ∈ s := and_left[and_right[and_right[next]]]
  phave os : ordinal s := and_left[cs]
  phave infS : infinite(s)
  · pcases ZF.exists_omega with ⟨w, hw⟩
    papply ZF.infinite_of_omega_subset(w, s)[hw]
    pintro n hn
    pexact ZF.mem_of_mem_of_ordinal(s, k, n)[os, ks,
        ZF.omega_subset_of_infinite_ordinal(w, k)[hw, and_left[ck], inf](n)[hn]]
  phave limit : limitOrdinal s := ZF.limitOrdinal_of_infinite_cardinal(s)[cs, infS]
  pcases ZF.exists_cofinality(s)[os] with ⟨c, hc⟩
  phave same : c = s
  · pcases ZF.cofinality_mem_or_eq(s, c)[os, hc] with below | eq
    · pexfalso
      pcases and_left[and_right[hc]] with ⟨f, fGraph, fInto, fCofinal⟩
      pcases ZF.exists_cartesianProduct(c, k) with ⟨p, product⟩
      pcases ZF.exists_cartesianProduct(k, k) with ⟨q, square⟩
      phave sp : injectsInto(s, p)
      · papply (indexed_union_injectsInto_product (fun i a =>
            ∃ y, valueAt f i y ∧ successor y a))(c, s, k, p)
        · pintro i hi
          pcases and_right[fGraph](i)[hi] with ⟨y, fy, onlyY⟩
          pcases ZF.successor_exists(y) with ⟨a, succ⟩
          pexists a
          pconstructor
          · pexact ⟨y, fy, succ⟩
          · pintro r ⟨z, fz, succZ⟩
            prw [onlyY(z)[fz]] at succZ
            pexact ZF.successor_unique(y, r, a)[succZ, succ]
        · pintro x
          pconstructor
          · pintro hx
            pcases fCofinal(x)[hx] with ⟨i, y, hi, fy, bounded⟩
            pcases ZF.successor_exists(y) with ⟨a, succ⟩
            pexact ⟨i, a, hi, ⟨y, fy, succ⟩, and_right[succ(x), bounded]⟩
          · pintro ⟨i, a, hi, ⟨y, fy, succ⟩, xa⟩
            phave ys : y ∈ s := fInto(i, y)[hi, fy]
            pcases and_left[succ(x), xa] with lt | same
            · pexact ZF.mem_of_mem_of_ordinal(s, y, x)[os, ys, lt]
            · prw [same]
              pexact ys
        · pexact product
        · pintro i a hi ⟨y, fy, succ⟩
          pexact ZF.injectsInto_of_mem_successorCardinal(k, s, a)[next,
              ZF.successor_mem_of_mem_limitOrdinal(s, y, a)[limit, fInto(i, y)[hi, fy], succ]]
      phave pq : injectsInto(p, q) := ZF.cartesianProduct_injectsInto(c, k, k, k, p, q)[product,
          square, ZF.injectsInto_of_mem_successorCardinal(k, s, c)[next, below],
          ZF.injectsInto_of_equinumerous(k, k)[ZF.equinumerous_refl(k)]]
      phave qk := ZF.infinite_cardinal_square_injectsInto(k, q)[ck, inf, square]
      pexact ZF.not_injectsInto_of_mem_cardinal(k, s)[cs, ks,
          ZF.injectsInto_trans(s, p, k)[sp, ZF.injectsInto_trans(p, q, k)[pq, qk]]]
    · pexact eq
  prw [same] at hc
  pexact ⟨cs, infS, hc⟩

/-!
## König's theorem
Let `g` and `h` be families indexed by `d` such that `g(i)` is smaller than `h(i)` for every
index `i`.
- `injectsInto_of_partial_surjection`: a relation that sends each member of `a` to at most
  one value and reaches every member of `b` gives an injection of `b` into `a`.
- `not_injectsInto_iProduct_iSum`: the product of the sets `h(i)` does not inject into the sum
  of the sets `g(i)`.
- `konig_theorem`: the sum of the sets `g(i)` is smaller than the product of the sets `h(i)`.
-/

/-- A relation that sends each member of `a` to at most one value and reaches every member of
`b` gives an injection of `b` into `a`: choose a preimage for each member of `b`. -/
fol_theorem injectsInto_of_partial_surjection (R : formula of 2) : ZFC ⊢ ∀ a b,
    (∀ y, y ∈ b → ∃ x, x ∈ a ∧ R(x, y)) → (∀ x y z, R(x, y) → R(x, z) → y = z) →
    injectsInto(b, a) := by
  pintro a b onto functional
  pcases (exists_choice_graph (fun y x => R(x, y)))(b, a)[onto] with ⟨f, fGraph, spec⟩
  pexists f
  pconstructor
  · pexact fGraph
  pconstructor
  · pintro y x hy value
    pexact and_left[spec(y, x)[hy, value]]
  · pintro y z x hy hz fy fz
    pexact functional(x, y, z)[and_right[spec(y, x)[hy, fy]], and_right[spec(z, x)[hz, fz]]]

/-- Suppose `h(i)` does not inject into `g(i)` for any index `i`, and let `k` be an injection
of the product of the sets `h(i)` into the sum of the sets `g(i)`. For each `i`, the members of
the product that `k` sends into the copy of `g(i)` cannot take every value in `h(i)` at `i`,
because their values at `i` would be the images of members of `g(i)`. Choose for each `i` a
value `z(i)` in `h(i)` that they omit. Then `z` belongs to the product, and `k` cannot send it
into any copy `g(i)`. -/
fol_theorem not_injectsInto_iProduct_iSum : ZFC ⊢ ∀ g h d s p, functionOn g d →
    functionOn h d →
    (∀ i a b, i ∈ d → valueAt g i a → valueAt h i b → ¬ injectsInto(b, a)) →
    iSum(g, d, s) → iProduct(h, d, p) → ¬ injectsInto(p, s) := by
  pintro g h d s p gGraph hGraph smaller hs hp ⟨k, kGraph, kInto, kDistinct⟩
  pcases ZF.iUnion_exists(h, d)[hGraph] with ⟨u, hu⟩
  phave diagonal : ∃ z, functionOn z d ∧ ∀ i y, i ∈ d → valueAt z i y → y ∈ u ∧
      ∃ b, valueAt h i b ∧ y ∈ b ∧
        ∀ x v t, valueAt k x v → orderedPair i t v → ¬ valueAt x i y
  · papply (exists_choice_graph (fun i y => ∃ b, valueAt h i b ∧ y ∈ b ∧
        ∀ x v t, valueAt k x v → orderedPair i t v → ¬ valueAt x i y))(d, u)
    pintro i hi
    pcases and_right[gGraph](i)[hi] with ⟨a, ga, _⟩
    pcases and_right[hGraph](i)[hi] with ⟨b, hb, _⟩
    pcontradiction
    pintro none
    papply smaller(i, a, b)[hi, ga, hb]
    papply (injectsInto_of_partial_surjection (fun t y =>
      ∃ x v, valueAt k x v ∧ orderedPair i t v ∧ valueAt x i y))(a, b)
    · pintro y hy
      pcontradiction
      pintro missing
      papply none
      pexists y
      pconstructor
      · pexact and_right[hu(y), ⟨i, b, hi, hb, hy⟩]
      · pexists b
        pconstructor
        · pexact hb
        pconstructor
        · pexact hy
        · pintro x v t kx pair xi
          phave xp : x ∈ p := ZF.mem_of_valueAt(k, p, x, v)[kGraph, kx]
          pcases and_left[hs(v), kInto(x, v)[xp, kx]] with ⟨j, c, r, hj, gc, rc, pairJ⟩
          pcases ZF.orderedPair_inj(i, t, j, r, v)[pair, pairJ] with ⟨ij, tr⟩
          prw [← ij] at gc
          prw [← tr] at rc
          prw [ZF.valueAt_unique(g, d, i, c, a)[gGraph, hi, gc, ga]] at rc
          pexact missing[⟨t, rc, x, v, kx, pair, xi⟩]
    · pintro t y w ⟨x, v, kx, pair, xi⟩ ⟨m, n, km, pairN, mi⟩
      phave xp : x ∈ p := ZF.mem_of_valueAt(k, p, x, v)[kGraph, kx]
      phave mp : m ∈ p := ZF.mem_of_valueAt(k, p, m, n)[kGraph, km]
      prw [ZF.orderedPair_unique(i, t, n, v)[pairN, pair]] at km
      prw [← kDistinct(x, m, v)[xp, mp, kx, km]] at mi
      pexact ZF.valueAt_unique(x, d, i, y, w)[and_left[and_left[hp(x), xp]], hi, xi, mi]
  pcases diagonal with ⟨z, zGraph, spec⟩
  phave zp : z ∈ p
  · papply hp(z)
    pconstructor
    · pexact zGraph
    · pintro i b hi hb
      pcases and_right[zGraph](i)[hi] with ⟨y, zy, _⟩
      pcases and_right[spec(i, y)[hi, zy]] with ⟨c, hc, yc, _⟩
      prw [ZF.valueAt_unique(h, d, i, b, c)[hGraph, hi, hb, hc]]
      pexact ⟨y, zy, yc⟩
  pcases and_right[kGraph](z)[zp] with ⟨v, kv, _⟩
  pcases and_left[hs(v), kInto(z, v)[zp, kv]] with ⟨i, a, t, hi, _, _, pair⟩
  pcases and_right[zGraph](i)[hi] with ⟨y, zy, _⟩
  pcases and_right[spec(i, y)[hi, zy]] with ⟨_, _, _, omitted⟩
  pexact omitted(z, v, t)[kv, pair, zy]

/-- König's theorem: if `g(i)` is smaller than `h(i)` for every index `i` in `d`, then the sum
of the sets `g(i)` is smaller than the product of the sets `h(i)`. The product does not inject
into the sum, and of any two sets one injects into the other. -/
fol_theorem konig_theorem : ZFC ⊢ ∀ g h d s p, functionOn g d → functionOn h d →
    (∀ i a b, i ∈ d → valueAt g i a → valueAt h i b → strictlyInjectsInto(a, b)) →
    iSum(g, d, s) → iProduct(h, d, p) → strictlyInjectsInto(s, p) := by
  pintro g h d s p gGraph hGraph smaller hs hp
  phave notBack : ¬ injectsInto(p, s)
  · papply not_injectsInto_iProduct_iSum(g, h, d, s, p)[gGraph, hGraph]
    · pintro i a b hi ga hb
      pexact and_right[smaller(i, a, b)[hi, ga, hb]]
    · pexact hs
    · pexact hp
  pcases cardinalComparability(s, p) with into | back
  · pexact ⟨into, notBack⟩
  · pexact false_elim[notBack[back]]

/-!
## Cofinality and powers
- `strictlyInjectsInto_functionSet_cofinality`: an infinite cardinal `k` is smaller than the
  set of functions from its cofinality to `k`.
- `not_injectsInto_cofinality_powerset`: the cofinality of the cardinal of the power set of an
  infinite cardinal `k` does not inject into `k`.
- `not_countable_cofinality_powerset_omega`: the cofinality of the cardinal of the continuum
  is uncountable.
-/

/-- An infinite cardinal `k` with cofinality `c` is smaller than the set of functions from `c`
to `k`. A cofinal map `f` on `c` presents `k` as the union of the ordinals `f(i)`, each smaller
than `k`, so `k` injects into their sum, and König's theorem compares that sum with the product
of `c` copies of `k`. -/
fol_theorem strictlyInjectsInto_functionSet_cofinality : ZFC ⊢ ∀ k c p, cardinal(k) →
    infinite(k) → cofinality(k, c) → functionSet(c, k, p) → strictlyInjectsInto(k, p) := by
  pintro k c p ck inf hc hp
  phave ok : ordinal k := and_left[ck]
  phave limit : limitOrdinal k := ZF.limitOrdinal_of_infinite_cardinal(k)[ck, inf]
  phave oc : ordinal c := and_left[hc]
  pcases and_left[and_right[hc]] with ⟨f, fGraph, fInto, fCofinal⟩
  phave family : ∃ h, functionOn h c ∧ ∀ i b, valueAt h i b ↔ b = k ∧ i ∈ c
  · papply (ZF.functionGraph_exists (fun i b => b = k))(c)
    pintro i hi
    pexists k
    pconstructor
    · prefl
    · pintro b eq
      pexact eq
  pcases family with ⟨h, hGraph, spec⟩
  pcases ZF.exists_iSum(f, c)[fGraph] with ⟨s, hs⟩
  pcases ZF.exists_iProduct(h, c)[hGraph] with ⟨q, hq⟩
  phave strict : strictlyInjectsInto(s, q)
  · papply konig_theorem(f, h, c, s, q)[fGraph, hGraph]
    · pintro i a b hi fa hb
      prw [and_left[and_left[spec(i, b), hb]]]
      pexact ZF.strictlyInjectsInto_of_mem_cardinal(a, k)[ck, fInto(i, a)[hi, fa]]
    · pexact hs
    · pexact hq
  phave qp : injectsInto(q, p)
  · papply ZF.injectsInto_of_subset(q, p)
    pintro x hx
    pcases and_left[hq(x), hx] with ⟨xGraph, values⟩
    papply hp(x)
    pconstructor
    · pexact xGraph
    · pintro i y hi xy
      pcases values(i, k)[hi, and_right[spec(i, k), ⟨rfl, hi⟩]] with ⟨z, xz, zk⟩
      prw [ZF.valueAt_unique(x, c, i, y, z)[xGraph, hi, xy, xz]]
      pexact zk
  phave ks : injectsInto(k, s)
  · papply (ZF.injectsInto_of_relation (fun x v => ∃ i,
      (leastOrdinal (fun j => j ∈ c ∧ ∃ y, valueAt f j y ∧ x ∈ y))(i) ∧
        orderedPair i x v))(k, s)
    · pintro x hx
      pcases ZF.successor_exists(x) with ⟨n, succ⟩
      phave nk : n ∈ k := ZF.successor_mem_of_mem_limitOrdinal(k, x, n)[limit, hx, succ]
      pcases fCofinal(n)[nk] with ⟨j, y, hj, fy, above⟩
      phave xy : x ∈ y
      · pcases above with lt | eq
        · pexact ZF.mem_of_mem_of_ordinal(y, n, x)[
              ZF.ordinal_of_mem(k, y)[ok, fInto(j, y)[hj, fy]], lt,
              ZF.successor_mem_self(x, n)[succ]]
        · prw [← eq]
          pexact ZF.successor_mem_self(x, n)[succ]
      pcases (ZF.exists_least_ordinal (fun j => j ∈ c ∧ ∃ y, valueAt f j y ∧ x ∈ y))[
          ⟨j, ZF.ordinal_of_mem(c, j)[oc, hj], hj, y, fy, xy⟩] with ⟨i, first⟩
      pcases and_left[and_right[first]] with ⟨hi, z, fz, xz⟩
      pcases ZF.orderedPair_exists_unique(i, x) with ⟨v, pair, only⟩
      pexists v
      pconstructor
      · pexact and_right[hs(v), ⟨i, z, x, hi, fz, xz, pair⟩]
      pconstructor
      · pexact ⟨i, first, pair⟩
      · pintro w ⟨m, other, pairW⟩
        prw [(ZF.leastOrdinal_unique (fun j =>
            j ∈ c ∧ ∃ y, valueAt f j y ∧ x ∈ y))(m, i)[other, first]] at pairW
        pexact only(w)[pairW]
    · pintro x z v _ _ ⟨i, _, pairX⟩ ⟨j, _, pairZ⟩
      pexact and_right[ZF.orderedPair_inj(i, x, j, z, v)[pairX, pairZ]]
  pexact ZF.strictlyInjectsInto_of_injectsInto_left(k, s, p)[ks,
      ZF.strictlyInjectsInto_of_injectsInto_right(s, q, p)[strict, qp]]

/-- Let `m` be the cardinal of the power set `p` of an infinite cardinal `k`. The cofinality
`c` of `m` does not inject into `k`. Otherwise the functions from `c` to `m` would inject into
the functions from `k` to `p`, then into the subsets of `k × k`, and so into `m`, while `m` is
smaller than the set of functions from `c` to `m`. -/
fol_theorem not_injectsInto_cofinality_powerset : ZFC ⊢ ∀ k p m c, cardinal(k) →
    infinite(k) → powerset k p → cardinal(m) → equinumerous(m, p) → cofinality(m, c) →
    ¬ injectsInto(c, k) := by
  pintro k p m c ck inf power cm mp hc cInto
  pcases ZF.exists_omega with ⟨w, hw⟩
  phave ok : ordinal k := and_left[ck]
  phave mInto : injectsInto(m, p) := ZF.injectsInto_of_equinumerous(m, p)[mp]
  phave pInto : injectsInto(p, m) :=
    ZF.injectsInto_of_equinumerous(p, m)[ZF.equinumerous_symm(m, p)[mp]]
  phave infM : infinite(m)
  · papply ZF.infinite_of_omega_injectsInto(w, m)[hw]
    pexact ZF.injectsInto_trans(w, k, m)[
        ZF.injectsInto_of_subset(w, k)[ZF.omega_subset_of_infinite_ordinal(w, k)[hw, ok, inf]],
        ZF.injectsInto_trans(k, p, m)[ZF.injectsInto_powerset(k, p)[power], pInto]]
  pcases ZF.exists_ne_mem_of_infinite_ordinal(m)[and_left[cm], infM] with ⟨u, _, um, _, _⟩
  pcases ZF.exists_functionSet(c, m) with ⟨f, hf⟩
  pcases ZF.exists_functionSet(k, m) with ⟨g, hg⟩
  pcases ZF.exists_functionSet(k, p) with ⟨h, hh⟩
  pcases ZF.exists_cartesianProduct(k, k) with ⟨q, square⟩
  pcases ZF.powerSet(q) with ⟨r, powerQ⟩
  phave qk : equinumerous(q, k) := ZF.infinite_square_equinumerous_of_ordinal(k, q)[
      ⟨k, ok, ZF.equinumerous_refl(k)⟩, inf, square]
  phave fg := ZF.functionSet_injectsInto_of_domain(c, k, m, f, g)[hf, hg, cInto, ⟨u, um⟩]
  phave gh := ZF.functionSet_injectsInto(k, m, p, g, h)[hg, hh, mInto]
  phave hr := ZF.functionSet_powerset_injectsInto(k, k, p, h, q, r)[power, hh, square, powerQ]
  phave rp := ZF.injectsInto_of_equinumerous(r, p)[
      ZF.equinumerous_powerset(q, k, r, p)[qk, powerQ, power]]
  pexact and_right[strictlyInjectsInto_functionSet_cofinality(m, c, f)[cm, infM, hc, hf],
      ZF.injectsInto_trans(f, g, m)[fg, ZF.injectsInto_trans(g, h, m)[gh,
        ZF.injectsInto_trans(h, r, m)[hr, ZF.injectsInto_trans(r, p, m)[rp, pInto]]]]]

/-- The cofinality of the cardinal of the continuum is uncountable. -/
fol_theorem not_countable_cofinality_powerset_omega : ZFC ⊢ ∀ w p m c, omega(w) →
    powerset w p → cardinal(m) → equinumerous(m, p) → cofinality(m, c) → ¬ countable(c) := by
  pintro w p m c hw power cm mp hc ⟨v, hv, cInto⟩
  prw [ZF.omega_unique(v, w)[hv, hw]] at cInto
  pexact not_injectsInto_cofinality_powerset(w, p, m, c)[ZF.cardinal_omega(w)[hw],
      ZF.infinite_omega(w)[hw], power, cm, mp, hc, cInto]

/-!
## The cardinal `ℵ_ω`
The cofinality of `ℵ_ω` is ω, so the two results of the previous section apply to it.
- `not_equinumerous_aleph_omega_powerset_omega`: the continuum is not `ℵ_ω`.
- `strictlyInjectsInto_functionSet_aleph_omega`: `ℵ_ω` is smaller than the set of functions
  from ω to `ℵ_ω`.
-/

/-- The power set of ω is not equinumerous with `ℵ_ω`: the cofinality of `ℵ_ω` is countable,
and the cofinality of the cardinal of the continuum is uncountable. -/
fol_theorem not_equinumerous_aleph_omega_powerset_omega : ZFC ⊢ ∀ w k p, omega(w) →
    aleph(w, k) → powerset w p → ¬ equinumerous(k, p) := by
  pintro w k p hw hk power same
  pexact not_countable_cofinality_powerset_omega(w, p, k, w)[hw, power,
      and_left[and_right[hk]], same, ZF.cofinality_aleph_omega(w, k)[hw, hk],
      ⟨w, hw, ZF.injectsInto_of_equinumerous(w, w)[ZF.equinumerous_refl(w)]⟩]

/-- `ℵ_ω` is smaller than the set of functions from ω to `ℵ_ω`. -/
fol_theorem strictlyInjectsInto_functionSet_aleph_omega : ZFC ⊢ ∀ w k p, omega(w) →
    aleph(w, k) → functionSet(w, k, p) → strictlyInjectsInto(k, p) := by
  pintro w k p hw hk hp
  pexact strictlyInjectsInto_functionSet_cofinality(k, w, p)[and_left[and_right[hk]],
      and_left[and_right[and_right[hk]]], ZF.cofinality_aleph_omega(w, k)[hw, hk], hp]

/-!
## Unions of fewer smaller sets
`strictlyInjectsInto_iUnion_of_regularCardinal`: a union of sets smaller than a regular
cardinal `k`, indexed by a set smaller than `k`, is smaller than `k`.
-/

/-- Let `k` be a regular cardinal, `d` a set smaller than `k`, and `h` a family on `d` of sets
smaller than `k`. The union of the family is smaller than `k`. The cardinal `m` of `d` is a
member of `k`, and composing `h` with a bijection from `m` onto `d` gives a family indexed by
`m` with the same union, to which `ZF.not_injectsInto_iUnion_of_regularCardinal` applies. -/
fol_theorem strictlyInjectsInto_iUnion_of_regularCardinal : ZFC ⊢ ∀ k d h u,
    regularCardinal(k) → strictlyInjectsInto(d, k) → functionOn h d →
    (∀ i a, i ∈ d → valueAt h i a → strictlyInjectsInto(a, k)) → iUnion h d u →
    strictlyInjectsInto(u, k) := by
  pintro k d h u regular ⟨_, notBelow⟩ hGraph small hu
  phave ok : ordinal k := and_left[and_left[regular]]
  pcases exists_cardinal_equinumerous(d) with ⟨m, cm, md⟩
  phave mk : m ∈ k
  · pcases ZF.ordinal_trichotomy(m, k)[and_left[cm], ok] with lt | rest
    · pexact lt
    · pexfalso
      papply notBelow
      papply ZF.injectsInto_trans(k, m, d)
      · pcases rest with eq | gt
        · prw [eq]
          pexact ZF.injectsInto_of_equinumerous(k, k)[ZF.equinumerous_refl(k)]
        · papply ZF.injectsInto_of_subset(k, m)
          pintro x hx
          pexact ZF.mem_of_mem_of_ordinal(m, k, x)[and_left[cm], gt, hx]
      · pexact ZF.injectsInto_of_equinumerous(m, d)[md]
  pcases md with ⟨e, eGraph, eInto, eOnto⟩
  pcases ZF.functionGraph_comp(m, d, e, h)[eGraph, hGraph, eInto] with ⟨g, gGraph, spec⟩
  phave notBack : ¬ injectsInto(k, u)
  · papply ZF.not_injectsInto_iUnion_of_regularCardinal(k, m, g, u)[regular, mk, gGraph]
    · pintro i a hi value
      pcases and_left[and_left[spec(i, a), value]] with ⟨t, td, _, ta⟩
      pexact and_right[small(t, a)[td, ta]]
    · pintro x
      pconstructor
      · pintro xu
        pcases and_left[hu(x), xu] with ⟨t, a, td, ta, xa⟩
        pcases eOnto(t)[td] with ⟨i, hi, et, _⟩
        pexact ⟨i, a, hi, and_right[spec(i, a), ⟨⟨t, td, et, ta⟩, hi⟩], xa⟩
      · pintro ⟨i, a, hi, value, xa⟩
        pcases and_left[and_left[spec(i, a), value]] with ⟨t, td, _, ta⟩
        pexact and_right[hu(x), ⟨t, a, td, ta, xa⟩]
  pcases cardinalComparability(u, k) with into | back
  · pexact ⟨into, notBack⟩
  · pexact false_elim[notBack[back]]

/-!
## Hausdorff's formula
Write `k^l` for the set of functions from `l` to `k`.
- `functionSet_injectsInto_cartesianProduct_of_mem_cofinality`: for a cardinal `l` below the
  cofinality of an infinite cardinal `k`, the set `k^l` is the union of the sets `a^l` over
  the members `a` of `k`. If each `a^l` injects into `b`, then `k^l` injects into `k × b`.
- `hausdorff_formula`: for the successor `s` of an infinite cardinal `k` and a nonzero cardinal
  `l`, the set `s^l` is equinumerous with `k^l × s`.
-/

/-- Let `c` be the cofinality of an infinite cardinal `k`, and `l` a member of `c`. The values
of a function from `l` to `k` lie below some member `a` of `k`, since the function would
otherwise be a cofinal map on `l`. So the set `p` of functions from `l` to `k` is the union,
over the members `a` of `k`, of the sets of functions from `l` to `a`. If each of these sets
injects into `b`, then `p` injects into `k × b`. -/
fol_theorem functionSet_injectsInto_cartesianProduct_of_mem_cofinality : ZFC ⊢ ∀ k c l p b q,
    cardinal(k) → infinite(k) → cofinality(k, c) → l ∈ c → functionSet(l, k, p) →
    (∀ a t, a ∈ k → functionSet(l, a, t) → injectsInto(t, b)) → cartesianProduct(k, b, q) →
    injectsInto(p, q) := by
  pintro k c l p b q ck infK hc lc hp small product
  phave ok : ordinal k := and_left[ck]
  phave limit : limitOrdinal k := ZF.limitOrdinal_of_infinite_cardinal(k)[ck, infK]
  papply (indexed_union_injectsInto_product (fun a t => functionSet(l, a, t)))(k, p, b, q)
  · pintro a ha
    pcases ZF.exists_functionSet(l, a) with ⟨t, ht⟩
    pexists t
    pconstructor
    · pexact ht
    · pintro r hr
      papply ZF.extensionality(r, t)
      pintro x
      pconstructor
      · pintro xr
        pexact and_right[ht(x), and_left[hr(x), xr]]
      · pintro xt
        pexact and_right[hr(x), and_left[ht(x), xt]]
  · pintro x
    pconstructor
    · pintro xp
      pcases and_left[hp(x), xp] with ⟨xGraph, into⟩
      phave bounded : ∃ a, a ∈ k ∧ ∀ i y, i ∈ l → valueAt x i y → y ∈ a
      · pcontradiction
        pintro unbounded
        papply and_right[and_right[hc]](l)[lc]
        pexists x
        pconstructor
        · pexact xGraph
        pconstructor
        · pexact into
        · pintro z zk
          pcontradiction
          pintro missing
          pcases ZF.successor_exists(z) with ⟨a, succ⟩
          papply unbounded
          pexists a
          pconstructor
          · pexact ZF.successor_mem_of_mem_limitOrdinal(k, z, a)[limit, zk, succ]
          · pintro i y hi xy
            papply succ(y)
            pcases ZF.ordinal_trichotomy(y, z)[
                ZF.ordinal_of_mem(k, y)[ok, into(i, y)[hi, xy]],
                ZF.ordinal_of_mem(k, z)[ok, zk]] with lt | eq | gt
            · pexact or_left[lt]
            · pexact or_right[eq]
            · pexact false_elim[missing[⟨i, y, hi, xy, or_left[gt]⟩]]
      pcases bounded with ⟨a, ha, below⟩
      pcases ZF.exists_functionSet(l, a) with ⟨t, ht⟩
      pexact ⟨a, t, ha, ht, and_right[ht(x), ⟨xGraph, below⟩]⟩
    · pintro ⟨a, t, ha, ht, xt⟩
      pcases and_left[ht(x), xt] with ⟨xGraph, into⟩
      papply hp(x)
      pconstructor
      · pexact xGraph
      · pintro i y hi xy
        pexact ZF.mem_of_mem_of_ordinal(k, a, y)[ok, ha, into(i, y)[hi, xy]]
  · pexact product
  · pexact small

/-- Hausdorff's formula. Let `s` be the successor of an infinite cardinal `k`, and `l` a nonzero
cardinal. Write `p` for the set of functions from `l` to `s` and `q` for the set of functions
from `l` to `k`. Then `p` is equinumerous with `q × s`.

Both `q` and `s` inject into `p`, and `p × p` is equinumerous with `p`, so `q × s` injects into
`p`. For the other direction, suppose first that `l` is a member of `s`. Since `s` is regular,
`p` is the union over the members `a` of `s` of the sets of functions from `l` to `a`, and each
`a` injects into `k`. Otherwise `s` injects into `l`, and then `p` and `q` are both equinumerous
with the power set of `l`. -/
fol_theorem hausdorff_formula : ZFC ⊢ ∀ k s l p q r, infinite(k) → successorCardinal(k, s) →
    cardinal(l) → nonempty(l) → functionSet(l, s, p) → functionSet(l, k, q) →
    cartesianProduct(q, s, r) → equinumerous(p, r) := by
  pintro k s l p q r inf next cl ⟨n, nl⟩ hp hq hr
  phave cs : cardinal(s) := and_left[and_right[next]]
  phave ks : k ∈ s := and_left[and_right[and_right[next]]]
  phave os : ordinal s := and_left[cs]
  phave regular : regularCardinal(s) := regularCardinal_of_successorCardinal(k, s)[inf, next]
  phave infS : infinite(s) := and_left[and_right[regular]]
  pcases ZF.exists_omega with ⟨w, hw⟩
  phave ws : injectsInto(w, s) :=
    ZF.injectsInto_of_subset(w, s)[ZF.omega_subset_of_infinite_ordinal(w, s)[hw, os, infS]]
  phave kInto : injectsInto(k, s)
  · papply ZF.injectsInto_of_subset(k, s)
    pintro x hx
    pexact ZF.mem_of_mem_of_ordinal(s, k, x)[os, ks, hx]
  phave qp : injectsInto(q, p) := ZF.functionSet_injectsInto(l, k, s, q, p)[hq, hp, kInto]
  phave sp : injectsInto(s, p) := ZF.injectsInto_functionSet(l, s, p)[hp, ⟨n, nl⟩]
  papply ZF.equinumerous_of_injectsInto(p, r)
  · pcases ZF.ordinal_trichotomy(l, s)[and_left[cl], os] with below | rest
    · pcases ZF.exists_cartesianProduct(s, q) with ⟨t, ht⟩
      papply ZF.injectsInto_trans(p, t, r)
      · papply functionSet_injectsInto_cartesianProduct_of_mem_cofinality(s, s, l, p, q, t)[
            cs, infS, and_right[and_right[regular]], below, hp]
        · pintro a b ha hb
          pexact ZF.functionSet_injectsInto(l, a, k, b, q)[hb, hq,
              ZF.injectsInto_of_mem_successorCardinal(k, s, a)[next, ha]]
        · pexact ht
      · pexact ZF.cartesianProduct_swap_injectsInto(s, q, t, r)[ht, hr]
    · phave sl : injectsInto(s, l)
      · pcases rest with eq | gt
        · prw [eq]
          pexact ZF.injectsInto_of_equinumerous(s, s)[ZF.equinumerous_refl(s)]
        · papply ZF.injectsInto_of_subset(s, l)
          pintro x hx
          pexact ZF.mem_of_mem_of_ordinal(l, s, x)[and_left[cl], gt, hx]
      phave infL : infinite(l) :=
        ZF.infinite_of_omega_injectsInto(w, l)[hw, ZF.injectsInto_trans(w, s, l)[ws, sl]]
      pcases ZF.powerSet(l) with ⟨m, power⟩
      phave sm : injectsInto(s, m) :=
        ZF.injectsInto_trans(s, l, m)[sl, ZF.injectsInto_powerset(l, m)[power]]
      phave pm : equinumerous(p, m) :=
        ZF.functionSet_equinumerous_powerset_of_infinite_cardinal(l, s, m, p)[cl, infL, power,
          sm, ZF.exists_ne_mem_of_infinite_ordinal(s)[os, infS], hp]
      phave qm : equinumerous(q, m) :=
        ZF.functionSet_equinumerous_powerset_of_infinite_cardinal(l, k, m, q)[cl, infL, power,
          ZF.injectsInto_trans(k, s, m)[kInto, sm],
          ZF.exists_ne_mem_of_infinite_ordinal(k)[and_left[and_left[next]], inf], hq]
      pexact ZF.injectsInto_trans(p, q, r)[
          ZF.injectsInto_of_equinumerous(p, q)[
            ZF.equinumerous_trans(p, m, q)[pm, ZF.equinumerous_symm(q, m)[qm]]],
          ZF.injectsInto_cartesianProduct_left(q, s, r)[hr, ⟨k, ks⟩]]
  · pcases ZF.exists_cartesianProduct(p, p) with ⟨t, square⟩
    papply ZF.injectsInto_trans(r, t, p)
    · pexact ZF.cartesianProduct_injectsInto(q, s, p, p, r, t)[hr, square, qp, sp]
    · pexact ZF.injectsInto_of_equinumerous(t, p)[
          ZF.infinite_square_equinumerous_of_ordinal(p, t)[exists_ordinal_equinumerous(p),
            ZF.infinite_of_omega_injectsInto(w, p)[hw, ZF.injectsInto_trans(w, s, p)[ws, sp]],
            square]]

end ZFC

end FOL

end
