module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Aleph
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Countable

/-!
# Cofinality in ZF

A map from an ordinal `b` into an ordinal `a` is cofinal when every member of `a` is below or
equal to one of its values. The cofinality of `a` is the least ordinal with a cofinal map into
`a`, and a regular cardinal is an infinite initial ordinal that is its own cofinality.

The first section shows that every ordinal has exactly one cofinality and that it is an initial
ordinal. The second section proves `regularCardinal_of_cofinality`: the cofinality of a limit
ordinal is a regular cardinal. From this it follows that ω is a regular cardinal. The third
section shows that `ℵ_i` and `i` have the same cofinality when `i` is a limit ordinal, so `ℵ_ω`
has cofinality ω and is a singular cardinal. The last section proves the pigeonhole principle
for regular cardinals.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Existence and first properties
- `exists_cofinalMap_self`: the identity on `a` is a cofinal map.
- `exists_cofinality` and `cofinality_unique`: every ordinal has exactly one cofinality.
- `cofinality_mem_or_eq`: the cofinality of `a` is a member of `a` or equal to `a`.
- `cardinal_of_cofinality`: a cofinality is an initial ordinal, since composing a cofinal map
  with a bijection from a smaller ordinal would give a cofinal map on that ordinal.
-/

fol_theorem exists_cofinalMap_self : ZF ⊢ ∀ a, ∃ f, cofinalMap(f, a, a) := by
  pintro a
  phave graph : ∃ f, functionOn f a ∧ ∀ i y, valueAt f i y ↔ y = i ∧ i ∈ a
  · papply (functionGraph_exists (fun i y => y = i))(a)
    pintro i hi
    pexists i
    pconstructor
    · prefl
    · pintro y eq
      pexact eq
  pcases graph with ⟨f, fGraph, spec⟩
  pexists f
  pconstructor
  · pexact fGraph
  pconstructor
  · pintro i y hi value
    prw [and_left[and_left[spec(i, y), value]]]
    pexact hi
  · pintro x hx
    pexact ⟨x, x, hx, and_right[spec(x, x), ⟨rfl, hx⟩], or_right[rfl]⟩

/-- Every ordinal has a cofinality. -/
fol_theorem exists_cofinality : ZF ⊢ ∀ a, ordinal a → ∃ c, cofinality(a, c) := by
  pintro a oa
  pcases (exists_least_ordinal (fun b => ∃ f, cofinalMap(f, b, a)))[
      ⟨a, oa, exists_cofinalMap_self(a)⟩] with ⟨c, least⟩
  pexact ⟨c, least⟩

fol_theorem cofinality_unique : ZF ⊢ ∀ a c d, cofinality(a, c) → cofinality(a, d) →
    c = d := by
  pintro a c d hc hd
  pexact (leastOrdinal_unique (fun b => ∃ f, cofinalMap(f, b, a)))(c, d)[hc, hd]

/-- The cofinality of an ordinal is a member of the ordinal or the ordinal itself. -/
fol_theorem cofinality_mem_or_eq : ZF ⊢ ∀ a c, ordinal a → cofinality(a, c) →
    c ∈ a ∨ c = a := by
  pintro a c oa ⟨oc, _, least⟩
  pcases ordinal_trichotomy(c, a)[oc, oa] with lt | eq | gt
  · pexact or_left[lt]
  · pexact or_right[eq]
  · pexact false_elim[least(a)[gt, exists_cofinalMap_self(a)]]

/-- A cofinality is an initial ordinal. -/
fol_theorem cardinal_of_cofinality : ZF ⊢ ∀ a c, cofinality(a, c) → cardinal(c) := by
  pintro a c ⟨oc, ⟨f, fGraph, fInto, fCofinal⟩, least⟩
  pconstructor
  · pexact oc
  · pintro j hj ⟨h, hGraph, hInto, hOnto⟩
    pcases functionGraph_comp(j, c, h, f)[hGraph, fGraph, hInto] with ⟨g, gGraph, spec⟩
    papply least(j)[hj]
    pexists g
    pconstructor
    · pexact gGraph
    pconstructor
    · pintro m z hm value
      pcases and_left[and_left[spec(m, z), value]] with ⟨y, yc, _, fy⟩
      pexact fInto(y, z)[yc, fy]
    · pintro x hx
      pcases fCofinal(x)[hx] with ⟨i, y, hi, fi, below⟩
      pcases hOnto(i)[hi] with ⟨m, hm, hmi, _⟩
      pexact ⟨m, y, hm, and_right[spec(m, y), ⟨⟨i, hi, hmi, fi⟩, hm⟩], below⟩

/-!
## The cofinality of a limit ordinal
Let `c` be the cofinality of a limit ordinal `a`, with a cofinal map `f`.
- `limitOrdinal_of_cofinality`: `c` is a limit ordinal.
- `bounded_of_mem_cofinality`: the values of `f` below a member of `c` have an upper bound
  in `a`.
- `cofinality_cofinality`: `c` is its own cofinality. A cofinal map `g` from a smaller ordinal
  `e` into `c` would give a cofinal map from `e` into `a`, which sends `m` to the least upper
  bound in `a` of the values of `f` below `g(m)`.
- `regularCardinal_of_cofinality`: `c` is a regular cardinal.
- `regularCardinal_omega`: ω is a regular cardinal.
-/

fol_theorem mem_or_eq_trans : ZF ⊢ ∀ x v y, ordinal y → x ∈ v ∨ x = v → v ∈ y ∨ v = y →
    x ∈ y ∨ x = y := by
  pintro x v y oy first second
  pcases second with vy | eq
  · pcases first with xv | same
    · pexact or_left[mem_of_mem_of_ordinal(y, v, x)[oy, vy, xv]]
    · prw [same]
      pexact or_left[vy]
  · prw [← eq]
    pexact first

fol_theorem infinite_of_limitOrdinal : ZF ⊢ ∀ a, limitOrdinal a → infinite(a) := by
  pintro a limit
  pcases exists_omega with ⟨w, hw⟩
  papply infinite_of_omega_subset(w, a)[hw]
  papply omega_subset_of_not_finiteOrdinal(w, a)[hw, and_left[limit]]
  pintro ⟨_, cases⟩
  pcases cases(a)[or_right[rfl]] with none | pred
  · pcases and_left[and_right[limit]] with ⟨x, hx⟩
    pexact none(x)[hx]
  · pexact and_right[and_right[limit], pred]

/-- The cofinality of a limit ordinal is a limit ordinal. If it had a last member `m`, the
cofinal map would take a value above its value at `m` somewhere below `m`, and its restriction
to `m` would be cofinal. -/
fol_theorem limitOrdinal_of_cofinality : ZF ⊢ ∀ a c, limitOrdinal a → cofinality(a, c) →
    limitOrdinal c := by
  pintro a c limit ⟨oc, ⟨f, fGraph, fInto, fCofinal⟩, least⟩
  phave oa : ordinal a := and_left[limit]
  pconstructor
  · pexact oc
  pconstructor
  · pcases and_left[and_right[limit]] with ⟨x, hx⟩
    pcases fCofinal(x)[hx] with ⟨i, _, hi, _, _⟩
    pexact ⟨i, hi⟩
  · pintro ⟨m, succ⟩
    phave mc : m ∈ c := successor_mem_self(m, c)[succ]
    phave sub : subset m c
    · pintro i hi
      pexact and_right[succ(i), or_left[hi]]
    pcases and_right[fGraph](m)[mc] with ⟨top, ft, _⟩
    phave ta : top ∈ a := fInto(m, top)[mc, ft]
    pcases successor_exists(top) with ⟨next, succTop⟩
    phave na : next ∈ a := successor_mem_of_mem_limitOrdinal(a, top, next)[limit, ta, succTop]
    pcases fCofinal(next)[na] with ⟨j, y, hj, fj, above⟩
    phave oy : ordinal y := ordinal_of_mem(a, y)[oa, fInto(j, y)[hj, fj]]
    phave ty : top ∈ y
    · pcases above with lt | eq
      · pexact mem_of_mem_of_ordinal(y, next, top)[oy, lt,
            successor_mem_self(top, next)[succTop]]
      · prw [← eq]
        pexact successor_mem_self(top, next)[succTop]
    phave jm : j ∈ m
    · pcases and_left[succ(j), hj] with below | eq
      · pexact below
      · prw [eq] at fj
        prw [valueAt_unique(f, c, m, y, top)[fGraph, mc, fj, ft]] at ty
        pexact false_elim[not_mem_self(top)[ty]]
    pcases functionOn_restrict(f, c, m)[fGraph, sub] with ⟨g, gGraph, spec⟩
    papply least(m)[mc]
    pexists g
    pconstructor
    · pexact gGraph
    pconstructor
    · pintro i v hi value
      pexact fInto(i, v)[sub(i)[hi], and_right[and_left[spec(i, v), value]]]
    · pintro x hx
      pcases fCofinal(x)[hx] with ⟨i, v, hi, fi, below⟩
      pcases and_left[succ(i), hi] with inside | eq
      · pexact ⟨i, v, inside, and_right[spec(i, v), ⟨inside, fi⟩], below⟩
      · prw [eq] at fi
        prw [valueAt_unique(f, c, m, v, top)[fGraph, mc, fi, ft]] at below
        phave xy : x ∈ y
        · pcases below with lt | same
          · pexact mem_of_mem_of_ordinal(y, top, x)[oy, ty, lt]
          · prw [same]
            pexact ty
        pexact ⟨j, y, jm, and_right[spec(j, y), ⟨jm, fj⟩], or_left[xy]⟩

/-- The values of a cofinal map on the cofinality `c` of `a` at the arguments below a member
`j` of `c` have an upper bound in `a`. Otherwise the restriction of the map to `j` would be
cofinal. -/
fol_theorem bounded_of_mem_cofinality : ZF ⊢ ∀ a c f j, ordinal a → cofinality(a, c) →
    cofinalMap(f, c, a) → j ∈ c →
    ∃ y, y ∈ a ∧ ∀ i v, i ∈ j → valueAt f i v → v ∈ y ∨ v = y := by
  pintro a c f j oa ⟨oc, _, least⟩ ⟨fGraph, fInto, _⟩ hj
  pcontradiction
  pintro unbounded
  phave sub : subset j c
  · pintro i hi
    pexact mem_of_mem_of_ordinal(c, j, i)[oc, hj, hi]
  pcases functionOn_restrict(f, c, j)[fGraph, sub] with ⟨g, gGraph, spec⟩
  papply least(j)[hj]
  pexists g
  pconstructor
  · pexact gGraph
  pconstructor
  · pintro i y hi value
    pexact fInto(i, y)[sub(i)[hi], and_right[and_left[spec(i, y), value]]]
  · pintro x hx
    pcontradiction
    pintro missing
    papply unbounded
    pexists x
    pconstructor
    · pexact hx
    · pintro i v hi value
      phave va : v ∈ a := fInto(i, v)[sub(i)[hi], value]
      pcases ordinal_trichotomy(v, x)[ordinal_of_mem(a, v)[oa, va],
          ordinal_of_mem(a, x)[oa, hx]] with lt | eq | gt
      · pexact or_left[lt]
      · pexact or_right[eq]
      · pexact false_elim[missing[⟨i, v, hi, and_right[spec(i, v), ⟨hi, value⟩],
            or_left[gt]⟩]]

/-- The cofinality of a limit ordinal is its own cofinality. -/
fol_theorem cofinality_cofinality : ZF ⊢ ∀ a c, limitOrdinal a → cofinality(a, c) →
    cofinality(c, c) := by
  pintro a c limit hc
  phave oa : ordinal a := and_left[limit]
  phave oc : ordinal c := and_left[hc]
  phave limitC : limitOrdinal c := limitOrdinal_of_cofinality(a, c)[limit, hc]
  pcases and_left[and_right[hc]] with ⟨f, hf⟩
  pconstructor
  · pexact oc
  pconstructor
  · pexact exists_cofinalMap_self(c)
  · pintro e he ⟨g, gGraph, gInto, gCofinal⟩
    papply and_right[and_right[hc]](e)[he]
    phave graph : ∃ h, functionOn h e ∧ ∀ m y, valueAt h m y ↔ (∃ n, valueAt g m n ∧
        (leastOrdinal (fun z => z ∈ a ∧
          ∀ i v, i ∈ n → valueAt f i v → v ∈ z ∨ v = z))(y)) ∧ m ∈ e
    · papply (functionGraph_exists (fun m y => ∃ n, valueAt g m n ∧
          (leastOrdinal (fun z => z ∈ a ∧
            ∀ i v, i ∈ n → valueAt f i v → v ∈ z ∨ v = z))(y)))(e)
      pintro m hm
      pcases and_right[gGraph](m)[hm] with ⟨n, gn, onlyN⟩
      pcases bounded_of_mem_cofinality(a, c, f, n)[oa, hc, hf, gInto(m, n)[hm, gn]]
          with ⟨b, ba, bound⟩
      pcases (exists_least_ordinal (fun z => z ∈ a ∧
          ∀ i v, i ∈ n → valueAt f i v → v ∈ z ∨ v = z))[
          ⟨b, ordinal_of_mem(a, b)[oa, ba], ba, bound⟩] with ⟨y, first⟩
      pexists y
      pconstructor
      · pexact ⟨n, gn, first⟩
      · pintro z ⟨k, gk, other⟩
        prw [onlyN(k)[gk]] at other
        pexact (leastOrdinal_unique (fun z => z ∈ a ∧
            ∀ i v, i ∈ n → valueAt f i v → v ∈ z ∨ v = z))(z, y)[other, first]
    pcases graph with ⟨h, hGraph, spec⟩
    pexists h
    pconstructor
    · pexact hGraph
    pconstructor
    · pintro m y hm value
      pcases and_left[and_left[spec(m, y), value]] with ⟨n, _, first⟩
      pexact and_left[and_left[and_right[first]]]
    · pintro x hx
      pcases and_right[and_right[hf]](x)[hx] with ⟨i, v, hi, fi, below⟩
      pcases successor_exists(i) with ⟨s, succ⟩
      phave sc : s ∈ c := successor_mem_of_mem_limitOrdinal(c, i, s)[limitC, hi, succ]
      pcases gCofinal(s)[sc] with ⟨m, n, hm, gn, sn⟩
      phave on : ordinal n := ordinal_of_mem(c, n)[oc, gInto(m, n)[hm, gn]]
      phave inN : i ∈ n
      · pcases sn with lt | eq
        · pexact mem_of_mem_of_ordinal(n, s, i)[on, lt, successor_mem_self(i, s)[succ]]
        · prw [← eq]
          pexact successor_mem_self(i, s)[succ]
      pcases and_right[hGraph](m)[hm] with ⟨y, hy, _⟩
      pcases and_left[and_left[spec(m, y), hy]] with ⟨k, gk, first⟩
      prw [valueAt_unique(g, e, m, k, n)[gGraph, hm, gk, gn]] at first
      phave vy : v ∈ y ∨ v = y := and_right[and_left[and_right[first]]](i, v)[inN, fi]
      pexact ⟨m, y, hm, hy, mem_or_eq_trans(x, v, y)[and_left[first], below, vy]⟩

/-- The cofinality of a limit ordinal is a regular cardinal. -/
fol_theorem regularCardinal_of_cofinality : ZF ⊢ ∀ a c, limitOrdinal a → cofinality(a, c) →
    regularCardinal(c) := by
  pintro a c limit hc
  pexact ⟨cardinal_of_cofinality(a, c)[hc],
      infinite_of_limitOrdinal(c)[limitOrdinal_of_cofinality(a, c)[limit, hc]],
      cofinality_cofinality(a, c)[limit, hc]⟩

/-- ω is a regular cardinal: its cofinality is a limit ordinal, and the members of ω are
finite. -/
fol_theorem regularCardinal_omega : ZF ⊢ ∀ w, omega(w) → regularCardinal(w) := by
  pintro w hw
  phave limit : limitOrdinal w := limitOrdinal_omega(w)[hw]
  pcases exists_cofinality(w)[and_left[limit]] with ⟨c, hc⟩
  phave regular : regularCardinal(c) := regularCardinal_of_cofinality(w, c)[limit, hc]
  pcases cofinality_mem_or_eq(w, c)[and_left[limit], hc] with below | eq
  · pexact false_elim[not_finiteOrdinal_of_infinite(c)[and_left[and_right[regular]],
        and_left[hw(c), below]]]
  · prw [← eq]
    pexact regular

/-!
## The cofinality of an aleph
Let `i` be a limit ordinal, so that `ℵ_i` is the union of the alephs `ℵ_j` with `j` in `i`.
- `exists_cofinalMap_aleph_iff`: an ordinal has a cofinal map into `i` exactly when it has one
  into `ℵ_i`.
- `cofinality_aleph_of_limitOrdinal`: `ℵ_i` has the same cofinality as `i`.
- `cofinality_aleph_omega`: the cofinality of `ℵ_ω` is ω.
- `not_regularCardinal_aleph_omega`: `ℵ_ω` is a singular cardinal.
-/

/-- For a limit ordinal `i`, an ordinal `b` has a cofinal map into `i` exactly when it has one
into `ℵ_i`. A cofinal map `f` into `i` gives the cofinal map that sends `t` to `ℵ_{f(t)}`. A
cofinal map `g` into `ℵ_i` gives the cofinal map that sends `t` to the least index `j` with
`g(t)` in `ℵ_j`. -/
fol_theorem exists_cofinalMap_aleph_iff : ZF ⊢ ∀ i k b, limitOrdinal i → aleph(i, k) →
    ((∃ f, cofinalMap(f, b, i)) ↔ ∃ g, cofinalMap(g, b, k)) := by
  pintro i k b limit hk
  phave oi : ordinal i := and_left[limit]
  phave members : ∀ x, x ∈ k ↔ ∃ j y, j ∈ i ∧ aleph(j, y) ∧ x ∈ y :=
    aleph_limitOrdinal(i, k)[limit, hk]
  pconstructor
  · pintro ⟨f, fGraph, fInto, fCofinal⟩
    phave graph : ∃ g, functionOn g b ∧
        ∀ t y, valueAt g t y ↔ (∃ j, valueAt f t j ∧ aleph(j, y)) ∧ t ∈ b
    · papply (functionGraph_exists (fun t y => ∃ j, valueAt f t j ∧ aleph(j, y)))(b)
      pintro t ht
      pcases and_right[fGraph](t)[ht] with ⟨j, fj, onlyJ⟩
      pcases exists_aleph_mem(i, k, j)[hk, fInto(t, j)[ht, fj]] with ⟨y, jy, _⟩
      pexists y
      pconstructor
      · pexact ⟨j, fj, jy⟩
      · pintro z ⟨l, fl, lz⟩
        prw [onlyJ(l)[fl]] at lz
        pexact aleph_unique(j, z, y)[lz, jy]
    pcases graph with ⟨g, gGraph, spec⟩
    pexists g
    pconstructor
    · pexact gGraph
    pconstructor
    · pintro t y ht value
      pcases and_left[and_left[spec(t, y), value]] with ⟨j, fj, jy⟩
      pexact aleph_mem_aleph(j, i, y, k)[fInto(t, j)[ht, fj], jy, hk]
    · pintro x hx
      pcases and_left[members(x), hx] with ⟨j, y, hj, jy, xy⟩
      pcases fCofinal(j)[hj] with ⟨t, l, ht, fl, below⟩
      pcases exists_aleph_mem(i, k, l)[hk, fInto(t, l)[ht, fl]] with ⟨z, lz, _⟩
      pexists t, z
      pconstructor
      · pexact ht
      pconstructor
      · pexact and_right[spec(t, z), ⟨⟨l, fl, lz⟩, ht⟩]
      · pcases below with lt | eq
        · pexact or_left[mem_of_mem_of_ordinal(z, y, x)[and_left[and_left[and_right[lz]]],
              aleph_mem_aleph(j, l, y, z)[lt, jy, lz], xy]]
        · prw [eq] at jy
          prw [aleph_unique(l, y, z)[jy, lz]] at xy
          pexact or_left[xy]
  · pintro ⟨g, gGraph, gInto, gCofinal⟩
    phave graph : ∃ f, functionOn f b ∧ ∀ t j, valueAt f t j ↔ (∃ v, valueAt g t v ∧
        (leastOrdinal (fun n => n ∈ i ∧ ∃ z, aleph(n, z) ∧ v ∈ z))(j)) ∧ t ∈ b
    · papply (functionGraph_exists (fun t j => ∃ v, valueAt g t v ∧
          (leastOrdinal (fun n => n ∈ i ∧ ∃ z, aleph(n, z) ∧ v ∈ z))(j)))(b)
      pintro t ht
      pcases and_right[gGraph](t)[ht] with ⟨v, gv, onlyV⟩
      pcases and_left[members(v), gInto(t, v)[ht, gv]] with ⟨l, y, hl, ly, vy⟩
      pcases (exists_least_ordinal (fun n => n ∈ i ∧ ∃ z, aleph(n, z) ∧ v ∈ z))[
          ⟨l, ordinal_of_mem(i, l)[oi, hl], hl, y, ly, vy⟩] with ⟨j, first⟩
      pexists j
      pconstructor
      · pexact ⟨v, gv, first⟩
      · pintro m ⟨u, gu, other⟩
        prw [onlyV(u)[gu]] at other
        pexact (leastOrdinal_unique (fun n => n ∈ i ∧ ∃ z, aleph(n, z) ∧ v ∈ z))(m, j)[
            other, first]
    pcases graph with ⟨f, fGraph, spec⟩
    pexists f
    pconstructor
    · pexact fGraph
    pconstructor
    · pintro t j ht value
      pcases and_left[and_left[spec(t, j), value]] with ⟨v, _, first⟩
      pexact and_left[and_left[and_right[first]]]
    · pintro j hj
      pcases exists_aleph_mem(i, k, j)[hk, hj] with ⟨a, ja, ak⟩
      pcases gCofinal(a)[ak] with ⟨t, v, ht, gv, below⟩
      pcases and_right[fGraph](t)[ht] with ⟨l, fl, _⟩
      pcases and_left[and_left[spec(t, l), fl]] with ⟨u, gu, first⟩
      prw [valueAt_unique(g, b, t, u, v)[gGraph, ht, gu, gv]] at first
      pcases and_left[and_right[first]] with ⟨li, y, ly, vy⟩
      phave ay : a ∈ y
      · pcases below with lt | eq
        · pexact mem_of_mem_of_ordinal(y, v, a)[and_left[and_left[and_right[ly]]], vy, lt]
        · prw [eq]
          pexact vy
      pexists t, l
      pconstructor
      · pexact ht
      pconstructor
      · pexact fl
      · pcases ordinal_trichotomy(j, l)[ordinal_of_mem(i, j)[oi, hj],
            ordinal_of_mem(i, l)[oi, li]] with lt | eq | gt
        · pexact or_left[lt]
        · pexact or_right[eq]
        · pexact false_elim[mem_asymm(a, y)[ay, aleph_mem_aleph(l, j, y, a)[gt, ly, ja]]]

/-- For a limit ordinal `i`, the cofinality of `i` is the cofinality of `ℵ_i`. -/
fol_theorem cofinality_aleph_of_limitOrdinal : ZF ⊢ ∀ i k c, limitOrdinal i → aleph(i, k) →
    cofinality(i, c) → cofinality(k, c) := by
  pintro i k c limit hk ⟨oc, map, least⟩
  pconstructor
  · pexact oc
  pconstructor
  · pexact and_left[exists_cofinalMap_aleph_iff(i, k, c)[limit, hk], map]
  · pintro j hj other
    pexact least(j)[hj, and_right[exists_cofinalMap_aleph_iff(i, k, j)[limit, hk], other]]

/-- The cofinality of `ℵ_ω` is ω. -/
fol_theorem cofinality_aleph_omega : ZF ⊢ ∀ w k, omega(w) → aleph(w, k) →
    cofinality(k, w) := by
  pintro w k hw hk
  pexact cofinality_aleph_of_limitOrdinal(w, k, w)[limitOrdinal_omega(w)[hw], hk,
      and_right[and_right[regularCardinal_omega(w)[hw]]]]

/-- `ℵ_ω` is a singular cardinal: its cofinality ω is a member of it. -/
fol_theorem not_regularCardinal_aleph_omega : ZF ⊢ ∀ w k, omega(w) → aleph(w, k) →
    ¬ regularCardinal(k) := by
  pintro w k hw hk ⟨_, _, self⟩
  pcases ZF.emptySet with ⟨e, he⟩
  phave wk : w ∈ k := aleph_mem_aleph(e, w, w, k)[and_right[hw(e), finiteOrdinal_empty(e)[he]],
      aleph_empty(e, w)[he, hw], hk]
  prw [cofinality_unique(k, k, w)[self, cofinality_aleph_omega(w, k)[hw, hk]]] at wk
  pexact not_mem_self(w)[wk]

/-!
## The pigeonhole principle for regular cardinals
Let `k` be a regular cardinal.
- `equinumerous_of_unbounded_subset`: a subset of `k` with no upper bound in `k` is
  equinumerous with `k`.
- `exists_fiber_equinumerous_of_regularCardinal`: a function from `k` into a member of `k`
  takes some value at `k` many arguments.
- `not_injectsInto_iUnion_of_regularCardinal`: `k` does not inject into a union, indexed by a
  member of `k`, of sets that `k` does not inject into.
-/

/-- A subset `a` of a regular cardinal `k` with no upper bound in `k` is equinumerous with `k`.
The set `a` is equinumerous with an initial ordinal `m`, which is a member of `k` or `k`
itself. A bijection from `m` onto `a` is a cofinal map into `k`, so `m` is not a member
of `k`. -/
fol_theorem equinumerous_of_unbounded_subset : ZF ⊢ ∀ k a, regularCardinal(k) → subset a k →
    (∀ y, y ∈ k → ∃ x, x ∈ a ∧ (y ∈ x ∨ y = x)) → equinumerous(a, k) := by
  pintro k a ⟨ck, _, self⟩ sub unbounded
  phave into : injectsInto(a, k) := injectsInto_of_subset(a, k)[sub]
  pcases exists_cardinal_equinumerous_of_ordinal(a)[
      exists_ordinal_equinumerous_of_injectsInto_ordinal(a, k)[and_left[ck], into]]
      with ⟨m, cm, ma⟩
  pcases mem_or_eq_of_cardinal_injectsInto(m, k)[cm, ck,
      injectsInto_trans(m, a, k)[injectsInto_of_equinumerous(m, a)[ma], into]] with below | eq
  · pexfalso
    pcases ma with ⟨e, eGraph, eInto, eOnto⟩
    papply and_right[and_right[self]](m)[below]
    pexists e
    pconstructor
    · pexact eGraph
    pconstructor
    · pintro t x ht value
      pexact sub(x)[eInto(t, x)[ht, value]]
    · pintro y hy
      pcases unbounded(y)[hy] with ⟨x, xa, above⟩
      pcases eOnto(x)[xa] with ⟨t, ht, value, _⟩
      pexact ⟨t, x, ht, value, above⟩
  · prw [eq] at ma
    pexact equinumerous_symm(k, a)[ma]

/-- The pigeonhole principle for a regular cardinal `k`: a function `f` from `k` into a member
`j` of `k` takes some value `i` at `k` many arguments. Otherwise the arguments with value `i`
would have a least upper bound `h(i)` in `k` for every `i` in `j`. The map `h` from `j` into
`k` is not cofinal, so some `z` in `k` is above all its values, although `z` is below
`h(f(z))`. -/
fol_theorem exists_fiber_equinumerous_of_regularCardinal : ZF ⊢ ∀ k j f, regularCardinal(k) →
    j ∈ k → functionOn f k → (∀ x i, x ∈ k → valueAt f x i → i ∈ j) →
    ∃ i a, i ∈ j ∧ (∀ x, x ∈ a ↔ x ∈ k ∧ valueAt f x i) ∧ equinumerous(a, k) := by
  pintro k j f ⟨ck, inf, self⟩ hj fGraph fInto
  phave ok : ordinal k := and_left[ck]
  pcontradiction
  pintro none
  phave bounded : ∀ i, i ∈ j → ∃ y, y ∈ k ∧ ∀ x, x ∈ k → valueAt f x i → x ∈ y
  · pintro i hi
    pcontradiction
    pintro unbounded
    pcases (ZF.separate (fun d x => valueAt f x i))(k) with ⟨a, ha⟩
    papply none
    pexists i, a
    pconstructor
    · pexact hi
    pconstructor
    · pexact ha
    · papply equinumerous_of_unbounded_subset(k, a)[⟨ck, inf, self⟩]
      · pintro x xa
        pexact and_left[and_left[ha(x), xa]]
      · pintro y hy
        pcontradiction
        pintro missing
        papply unbounded
        pexists y
        pconstructor
        · pexact hy
        · pintro x hx value
          pcases ordinal_trichotomy(x, y)[ordinal_of_mem(k, x)[ok, hx],
              ordinal_of_mem(k, y)[ok, hy]] with lt | eq | gt
          · pexact lt
          · pexact false_elim[missing[⟨x, and_right[ha(x), ⟨hx, value⟩],
                or_right[eq_symm[eq]]⟩]]
          · pexact false_elim[missing[⟨x, and_right[ha(x), ⟨hx, value⟩], or_left[gt]⟩]]
  phave graph : ∃ h, functionOn h j ∧ ∀ i y, valueAt h i y ↔
      (leastOrdinal (fun z => z ∈ k ∧ ∀ x, x ∈ k → valueAt f x i → x ∈ z))(y) ∧ i ∈ j
  · papply (functionGraph_exists (fun i y =>
        (leastOrdinal (fun z => z ∈ k ∧ ∀ x, x ∈ k → valueAt f x i → x ∈ z))(y)))(j)
    pintro i hi
    pcases bounded(i)[hi] with ⟨b, bk, bound⟩
    pcases (exists_least_ordinal (fun z => z ∈ k ∧ ∀ x, x ∈ k → valueAt f x i → x ∈ z))[
        ⟨b, ordinal_of_mem(k, b)[ok, bk], bk, bound⟩] with ⟨y, first⟩
    pexists y
    pconstructor
    · pexact first
    · pintro z other
      pexact (leastOrdinal_unique (fun z =>
          z ∈ k ∧ ∀ x, x ∈ k → valueAt f x i → x ∈ z))(z, y)[other, first]
  pcases graph with ⟨h, hGraph, spec⟩
  phave values : ∀ i y, i ∈ j → valueAt h i y → y ∈ k
  · pintro i y hi value
    pcases and_left[and_left[spec(i, y), value]] with ⟨_, ⟨yk, _⟩, _⟩
    pexact yk
  phave gap : ∃ z, z ∈ k ∧ ∀ i y, i ∈ j → valueAt h i y → y ∈ z
  · pcontradiction
    pintro cofinal
    papply and_right[and_right[self]](j)[hj]
    pexists h
    pconstructor
    · pexact hGraph
    pconstructor
    · pexact values
    · pintro z hz
      pcontradiction
      pintro missing
      papply cofinal
      pexists z
      pconstructor
      · pexact hz
      · pintro i y hi value
        pcases ordinal_trichotomy(y, z)[ordinal_of_mem(k, y)[ok, values(i, y)[hi, value]],
            ordinal_of_mem(k, z)[ok, hz]] with lt | eq | gt
        · pexact lt
        · pexact false_elim[missing[⟨i, y, hi, value, or_right[eq_symm[eq]]⟩]]
        · pexact false_elim[missing[⟨i, y, hi, value, or_left[gt]⟩]]
  pcases gap with ⟨z, hz, above⟩
  pcases and_right[fGraph](z)[hz] with ⟨i, fi, _⟩
  phave hi : i ∈ j := fInto(z, i)[hz, fi]
  pcases and_right[hGraph](i)[hi] with ⟨y, hy, _⟩
  pcases and_left[and_left[spec(i, y), hy]] with ⟨_, ⟨_, bound⟩, _⟩
  pexact mem_asymm(z, y)[bound(z)[hz, fi], above(i, y)[hi, hy]]

/-- A regular cardinal `k` does not inject into the union of a family `h`, indexed by a member
`j` of `k`, of sets that `k` does not inject into. Given an injection `g` of `k` into the
union, send each `x` in `k` to the least index `i` with `g(x)` in `h(i)`. By the pigeonhole
principle some index `i` is the value at `k` many arguments, and `g` injects them
into `h(i)`. -/
fol_theorem not_injectsInto_iUnion_of_regularCardinal : ZF ⊢ ∀ k j h u, regularCardinal(k) →
    j ∈ k → functionOn h j → (∀ i a, i ∈ j → valueAt h i a → ¬ injectsInto(k, a)) →
    iUnion h j u → ¬ injectsInto(k, u) := by
  pintro k j h u regular hj hGraph small hu ⟨g, gGraph, gInto, gDistinct⟩
  phave oj : ordinal j := ordinal_of_mem(k, j)[and_left[and_left[regular]], hj]
  phave graph : ∃ f, functionOn f k ∧ ∀ x i, valueAt f x i ↔ (∃ v, valueAt g x v ∧
      (leastOrdinal (fun l => l ∈ j ∧ ∃ a, valueAt h l a ∧ v ∈ a))(i)) ∧ x ∈ k
  · papply (functionGraph_exists (fun x i => ∃ v, valueAt g x v ∧
        (leastOrdinal (fun l => l ∈ j ∧ ∃ a, valueAt h l a ∧ v ∈ a))(i)))(k)
    pintro x hx
    pcases and_right[gGraph](x)[hx] with ⟨v, gv, onlyV⟩
    pcases and_left[hu(v), gInto(x, v)[hx, gv]] with ⟨l, a, hl, la, va⟩
    pcases (exists_least_ordinal (fun l => l ∈ j ∧ ∃ a, valueAt h l a ∧ v ∈ a))[
        ⟨l, ordinal_of_mem(j, l)[oj, hl], hl, a, la, va⟩] with ⟨i, first⟩
    pexists i
    pconstructor
    · pexact ⟨v, gv, first⟩
    · pintro m ⟨t, gt, other⟩
      prw [onlyV(t)[gt]] at other
      pexact (leastOrdinal_unique (fun l => l ∈ j ∧ ∃ a, valueAt h l a ∧ v ∈ a))(m, i)[
          other, first]
  pcases graph with ⟨f, fGraph, spec⟩
  phave fiber : ∃ i b, i ∈ j ∧ (∀ x, x ∈ b ↔ x ∈ k ∧ valueAt f x i) ∧ equinumerous(b, k)
  · papply exists_fiber_equinumerous_of_regularCardinal(k, j, f)[regular, hj, fGraph]
    pintro x i hx value
    pcases and_left[and_left[spec(x, i), value]] with ⟨v, _, first⟩
    pexact and_left[and_left[and_right[first]]]
  pcases fiber with ⟨i, b, hi, hb, same⟩
  pcases and_right[hGraph](i)[hi] with ⟨a, ia, _⟩
  papply small(i, a)[hi, ia]
  papply injectsInto_trans(k, b, a)[
      injectsInto_of_equinumerous(k, b)[equinumerous_symm(b, k)[same]]]
  papply (injectsInto_of_relation (fun x v => valueAt g x v))(b, a)
  · pintro x xb
    pcases and_left[hb(x), xb] with ⟨hx, value⟩
    pcases and_left[and_left[spec(x, i), value]] with ⟨v, gv, first⟩
    pcases and_left[and_right[first]] with ⟨_, c, ic, vc⟩
    prw [valueAt_unique(h, j, i, c, a)[hGraph, hi, ic, ia]] at vc
    pexists v
    pconstructor
    · pexact vc
    pconstructor
    · pexact gv
    · pintro t gt
      pexact valueAt_unique(g, k, x, t, v)[gGraph, hx, gt, gv]
  · pintro x z v xb zb gx gz
    pexact gDistinct(x, z, v)[and_left[and_left[hb(x), xb]], and_left[and_left[hb(z), zb]],
        gx, gz]

end ZF

end FOL

end
