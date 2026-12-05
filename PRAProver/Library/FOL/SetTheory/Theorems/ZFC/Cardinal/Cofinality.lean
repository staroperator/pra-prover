module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Arithmetic
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Cofinality
public import PRAProver.Library.FOL.SetTheory.Theorems.ZFC.Cardinal

/-!
# Regular cardinals and König's theorem in ZFC

- `ZFC.regularCardinal_of_successorCardinal`: the successor of an infinite cardinal is a
  regular cardinal.
- `ZFC.konig_theorem` is König's theorem: if `g(i)` is smaller than `h(i)` for every index
  `i`, then the sum of the sets `g(i)` is smaller than the product of the sets `h(i)`.
- `ZFC.strictlyInjectsInto_functionSet_cofinality`: an infinite cardinal `k` is smaller than
  the set of functions from its cofinality to `k`.
- `ZFC.not_injectsInto_cofinality_powerset`: the cofinality of the cardinal of the power set
  of an infinite cardinal `k` does not inject into `k`. For `k = ω` this says that the
  cofinality of the continuum is uncountable.
-/

pra

namespace FOL

namespace ZFC

open SetTheory

/-!
## Successor cardinals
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

end ZFC

end FOL

end
