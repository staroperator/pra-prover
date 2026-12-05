module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega

/-!
# Cofinality in ZF

A map from an ordinal `b` into an ordinal `a` is cofinal when every member of `a` is below or
equal to one of its values. The cofinality of `a` is the least ordinal with a cofinal map into
`a`, and a regular cardinal is an infinite initial ordinal that is its own cofinality.

The first section shows that every ordinal has exactly one cofinality and that it is an initial
ordinal. The second section proves `regularCardinal_of_cofinality`: the cofinality of a limit
ordinal is a regular cardinal. From this it follows that ω is a regular cardinal.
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

end ZF

end FOL

end
