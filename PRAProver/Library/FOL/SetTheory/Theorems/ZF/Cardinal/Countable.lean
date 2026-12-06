module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Enumeration
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega

/-!
# Finite ordinals and countable sets

The theorems of this module are proved in `ZF` without the axiom of choice. The first section
compares finite ordinals with other sets by injections, starting with the pigeonhole principle,
`not_successor_injectsInto_of_finiteOrdinal`: the successor of a finite ordinal does not inject
into it. The second section shows how to prove that sets are countable, using
`countable_of_partial_surjection`: if a partial surjection maps a countable set onto `b`, then
`b` is countable. Here a partial surjection onto `b` is a relation that relates each input to at
most one output and reaches every member of `b`.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Finite ordinals
- `not_successor_injectsInto_of_finiteOrdinal` is the pigeonhole principle: the successor of a
  finite ordinal does not inject into it.
- `finiteOrdinal_eq_of_equinumerous` shows that equinumerous finite ordinals are equal.
- `finiteOrdinal_injectsInto_of_infinite` injects every finite ordinal into an infinite set.
- `infinite_of_omega_injectsInto` shows that a set is infinite when the set of finite ordinals
  injects into it.
-/

/-- The pigeonhole principle: the successor `m` of a finite ordinal `n` does not inject into
`n`. In the induction step, an injection `f` from `k ∪ {k}` into `k = j ∪ {j}` gives an
injection from `k` into `j`: it agrees with `f`, except that the input sent to `j` takes the
value of `f` at `k`. -/
fol_theorem not_successor_injectsInto_of_finiteOrdinal : ZF ⊢ ∀ n, finiteOrdinal n →
    ∀ m, successor n m → ¬ injectsInto(m, n) := by
  pintro n fn
  pinduction n using finiteOrdinal_induction
  · pintro z hz m step ⟨f, ⟨_, total⟩, into, _⟩
    phave zm := successor_mem_self(z, m)[step]
    pcases total(z)[zm] with ⟨y, fy, _⟩
    pexact hz(y)[into(z, y)[zm, fy]]
  · pintro j k fj step ih m next ⟨f, graph, into, injective⟩
    papply ih(k)[step]
    phave total : ∀ x, x ∈ m → ∃ y, valueAt f x y ∧ ∀ t, valueAt f x t → t = y := and_right[graph]
    phave km := successor_mem_self(k, m)[next]
    phave lift : ∀ x, x ∈ k → x ∈ m
    · pintro x xk
      pexact and_right[next(x), or_left[xk]]
    pcases total(k)[km] with ⟨v, fv, _⟩
    phave distinct : ∀ x y, x ∈ k → valueAt f x y → ¬ valueAt f k y
    · pintro x y xk fx fk
      phave same : x = k := injective(x, k, y)[lift(x)[xk], km, fx, fk]
      prw [same] at xk
      pexact not_mem_self(k)[xk]
    papply (injectsInto_of_relation
      (fun i y => valueAt f i y ∧ ¬ y = j ∨ valueAt f i j ∧ valueAt f k y))(k, j)
    · pintro x xk
      phave xm := lift(x)[xk]
      pcases total(x)[xm] with ⟨y, fy, unique⟩
      pcases and_left[step(y), into(x, y)[xm, fy]] with yj | eq
      · phave different : ¬ y = j
        · pintro eq
          prw [eq] at yj
          pexact not_mem_self(j)[yj]
        pexists y
        pconstructor
        · pexact yj
        pconstructor
        · pexact or_left[⟨fy, different⟩]
        · pintro t (⟨ft, _⟩ | ⟨atJ, _⟩)
          · pexact unique(t)[ft]
          · pexact false_elim[different[eq_symm[unique(j)[atJ]]]]
      · phave atJ : valueAt f x j
        · prw [← eq]
          pexact fy
        pcases and_left[step(v), into(k, v)[km, fv]] with vj | vEq
        · pexists v
          pconstructor
          · pexact vj
          pconstructor
          · pexact or_right[⟨atJ, fv⟩]
          · pintro t (⟨ft, different⟩ | ⟨_, fk⟩)
            · pexact false_elim[different[valueAt_unique(f, m, x, t, j)[graph, xm, ft, atJ]]]
            · pexact valueAt_unique(f, m, k, t, v)[graph, km, fk, fv]
        · prw [vEq] at fv
          pexact false_elim[distinct(x, j)[xk, atJ, fv]]
    · pintro x z y xk zk (⟨fx, _⟩ | ⟨xJ, fk⟩) (⟨fz, _⟩ | ⟨zJ, fk⟩)
      · pexact injective(x, z, y)[lift(x)[xk], lift(z)[zk], fx, fz]
      · pexact false_elim[distinct(x, y)[xk, fx, fk]]
      · pexact false_elim[distinct(z, y)[zk, fz, fk]]
      · pexact injective(x, z, j)[lift(x)[xk], lift(z)[zk], xJ, zJ]
  · pexact fn

/-- Equinumerous finite ordinals are equal. If `i` were a member of `j`, the successor of `i`
would be included in `j` and so inject into `i`. -/
fol_theorem finiteOrdinal_eq_of_equinumerous : ZF ⊢ ∀ n m, finiteOrdinal n →
    finiteOrdinal m → equinumerous(n, m) → n = m := by
  pintro n m fn fm same
  phave below : ∀ i j, finiteOrdinal i → finiteOrdinal j → i ∈ j → ¬ equinumerous(i, j)
  · pintro i j fi fj ij bij
    pcases successor_exists(i) with ⟨k, succ⟩
    papply not_successor_injectsInto_of_finiteOrdinal(i)[fi](k)[succ]
    papply injectsInto_trans(k, j, i)
    · papply injectsInto_of_subset(k, j)
      pintro x xk
      pcases and_left[succ(x), xk] with lt | eq
      · pexact mem_of_mem_of_ordinal(j, i, x)[and_left[fj], ij, lt]
      · prw [eq]
        pexact ij
    · pexact injectsInto_of_equinumerous(j, i)[equinumerous_symm(i, j)[bij]]
  pcases ordinal_trichotomy(n, m)[and_left[fn], and_left[fm]] with lt | eq | gt
  · pexact false_elim[below(n, m)[fn, fm, lt, same]]
  · pexact eq
  · pexact false_elim[below(m, n)[fm, fn, gt, equinumerous_symm(n, m)[same]]]

/-- Every finite ordinal injects into an infinite set. An injection from `j` into `a` is not
onto, because `a` is infinite, and a point outside its range extends it to the successor of
`j`. -/
fol_theorem finiteOrdinal_injectsInto_of_infinite : ZF ⊢ ∀ a, infinite(a) →
    ∀ n, finiteOrdinal n → injectsInto(n, a) := by
  pintro a unbounded n fn
  pinduction n using finiteOrdinal_induction
  · pintro z hz
    papply injectsInto_of_subset(z, a)
    pintro t tz
    pexact false_elim[hz(t)[tz]]
  · pintro j k fj step ⟨f, graph, into, injective⟩
    phave fresh : ∃ x, x ∈ a ∧ ¬ ∃ i, i ∈ j ∧ valueAt f i x
    · pcontradiction
      pintro exhausted
      papply unbounded
      pexists j
      pconstructor
      · pexact fj
      pexists f
      pconstructor
      · pexact graph
      pconstructor
      · pexact into
      · pintro y ya
        pcontradiction
        pintro unreached
        papply exhausted
        pexists y
        pconstructor
        · pexact ya
        · pintro ⟨i, ij, fi⟩
          papply unreached
          pexists i
          pconstructor
          · pexact ij
          pconstructor
          · pexact fi
          · pintro z zj fz
            pexact injective(z, i, y)[zj, ij, fz, fi]
    pcases fresh with ⟨x, xa, unreached⟩
    pcases functionOn_append(f, j, k, x)[graph, not_mem_self(j), step]
        with ⟨g, gGraph, agree, atJ⟩
    phave lastValue : ∀ y, valueAt g j y → y = x
    · pintro y gy
      pexact valueAt_unique(g, k, j, y, x)[gGraph, successor_mem_self(j, k)[step], gy, atJ]
    pexists g
    pconstructor
    · pexact gGraph
    pconstructor
    · pintro i y ik gy
      pcases and_left[step(i), ik] with ij | eq
      · pexact into(i, y)[ij, and_left[agree(i, y)[ij], gy]]
      · prw [eq] at gy
        prw [lastValue(y)[gy]]
        pexact xa
    · pintro i l y ik lk gi gl
      pcases and_left[step(i), ik] with ij | iEq
      · pcases and_left[step(l), lk] with lj | lEq
        · pexact injective(i, l, y)[ij, lj, and_left[agree(i, y)[ij], gi], and_left[agree(l,
              y)[lj], gl]]
        · prw [lEq] at gl
          prw [lastValue(y)[gl]] at gi
          pexact false_elim[unreached[⟨i, ij, and_left[agree(i, x)[ij], gi]⟩]]
      · pcases and_left[step(l), lk] with lj | lEq
        · prw [iEq] at gi
          prw [lastValue(y)[gi]] at gl
          pexact false_elim[unreached[⟨l, lj, and_left[agree(l, x)[lj], gl]⟩]]
        · prw [iEq, lEq]
  · pexact fn

/-- A set is infinite when the set of finite ordinals injects into it. -/
fol_theorem infinite_of_omega_injectsInto : ZF ⊢ ∀ w a, omega(w) → injectsInto(w, a) →
    infinite(a) := by
  pintro w a hw wa ⟨n, fn, bij⟩
  papply not_injectsInto_of_mem_cardinal(n, w)[cardinal_omega(w)[hw], and_right[hw(n), fn]]
  papply injectsInto_trans(w, a, n)[wa]
  pexact injectsInto_of_equinumerous(a, n)[equinumerous_symm(n, a)[bij]]

/-!
## Countable sets
- `injectsInto_ordinal_of_partial_surjection` injects a set into an ordinal that maps onto it,
  by sending each member to its least index.
- `countable_of_partial_surjection` shows that a set reached from a countable set is countable.
- `countable_of_pair_partial_surjection` shows that a set whose members are indexed by pairs of
  finite ordinals is countable.
- `exists_ordinal_equinumerous_of_injectsInto_ordinal` places a set that injects into an ordinal
  in bijection with an ordinal.
- `omega_injectsInto_of_infinite_countable` injects the set of finite ordinals into every
  infinite countable set.
-/

/-- If every member of `b` is the output of `R` at some index in the ordinal `d`, and each
index has at most one output, then `b` injects into `d`: each member goes to its least
index. -/
fol_theorem injectsInto_ordinal_of_partial_surjection (R : formula of 2) : ZF ⊢ ∀ b d,
    ordinal d → (∀ y, y ∈ b → ∃ i, i ∈ d ∧ R(i, y)) →
    (∀ i y z, R(i, y) → R(i, z) → y = z) → injectsInto(b, d) := by
  pintro b d od cover functional
  papply (injectsInto_of_relation
    (fun y i => i ∈ d ∧ R(i, y) ∧ ∀ l, l ∈ i → ¬ R(l, y)))(b, d)
  · pintro y yb
    phave least : ∃ i, ordinal i ∧ (i ∈ d ∧ R(i, y)) ∧ ∀ l, l ∈ i → ¬ (l ∈ d ∧ R(l, y))
    · papply (exists_least_ordinal (fun i => i ∈ d ∧ R(i, y)))
      pcases cover(y)[yb] with ⟨i, hi, ri⟩
      pexact ⟨i, ordinal_of_mem(d, i)[od, hi], hi, ri⟩
    pcases least with ⟨i, oi, ⟨hi, ri⟩, minimal⟩
    phave below : ∀ l, l ∈ i → ¬ R(l, y)
    · pintro l li rl
      pexact minimal(l)[li, ⟨mem_of_mem_of_ordinal(d, i, l)[od, hi, li], rl⟩]
    pexists i
    pconstructor
    · pexact hi
    pconstructor
    · pexact ⟨hi, ri, below⟩
    · pintro t ⟨td, rt, belowT⟩
      pcases ordinal_trichotomy(t, i)[ordinal_of_mem(d, t)[od, td], oi] with lt | eq | gt
      · pexact false_elim[below(t)[lt, rt]]
      · pexact eq
      · pexact false_elim[belowT(i)[gt, ri]]
  · pintro x z i xb zb ⟨_, rx, _⟩ ⟨_, rz, _⟩
    pexact functional(i, x, z)[rx, rz]

/-- If every member of `b` is the output of `R` at some member of a countable set `a`, and each
input has at most one output, then `b` is countable. -/
fol_theorem countable_of_partial_surjection (R : formula of 2) : ZF ⊢ ∀ a b,
    countable(a) → (∀ y, y ∈ b → ∃ x, x ∈ a ∧ R(x, y)) →
    (∀ x y z, R(x, y) → R(x, z) → y = z) → countable(b) := by
  pintro a b ⟨w, hw, e, ⟨_, total⟩, into, injective⟩ cover functional
  pexists w
  pconstructor
  · pexact hw
  papply (injectsInto_ordinal_of_partial_surjection
    (fun i y => ∃ x, x ∈ a ∧ valueAt e x i ∧ R(x, y)))(b, w)[ordinal_omega(w)[hw]]
  · pintro y yb
    pcases cover(y)[yb] with ⟨x, xa, rx⟩
    pcases total(x)[xa] with ⟨i, ei, _⟩
    pexact ⟨i, into(x, i)[xa, ei], x, xa, ei, rx⟩
  · pintro i y z ⟨x, xa, ex, rx⟩ ⟨t, ta, et, rt⟩
    phave same : t = x := injective(t, x, i)[ta, xa, et, ex]
    prw [same] at rt
    pexact functional(x, y, z)[rx, rt]

/-- If every member of `b` is the output of `S` at some pair of finite ordinals, and each pair
has at most one output, then `b` is countable. The pairs of finite ordinals form a countable
set. -/
fol_theorem countable_of_pair_partial_surjection (S : formula of 3) : ZF ⊢ ∀ b w,
    omega(w) → (∀ y, y ∈ b → ∃ n i, n ∈ w ∧ i ∈ w ∧ S(n, i, y)) →
    (∀ n i y z, S(n, i, y) → S(n, i, z) → y = z) → countable(b) := by
  pintro b w hw cover functional
  pcases exists_cartesianProduct(w, w) with ⟨c, product⟩
  papply (countable_of_partial_surjection
    (fun q y => ∃ n i, orderedPair n i q ∧ S(n, i, y)))(c, b)
  · pexact ⟨w, hw, cartesianProduct_omega_injectsInto(w, c)[hw, product]⟩
  · pintro y yb
    pcases cover(y)[yb] with ⟨n, i, nw, iw, s⟩
    pcases orderedPair_exists(n, i) with ⟨q, pair⟩
    pexact ⟨q, and_right[product(q), ⟨n, i, nw, iw, pair⟩], n, i, pair, s⟩
  · pintro q y z ⟨n, i, pair, sy⟩ ⟨m, j, other, sz⟩
    pcases orderedPair_inj(m, j, n, i, q)[other, pair] with ⟨mn, ji⟩
    prw [mn, ji] at sz
    pexact functional(n, i, y, z)[sy, sz]

/-- A set that injects into an ordinal is in bijection with an ordinal. The injection selects
the member of least image from each nonempty subset, and this selector enumerates the set. -/
fol_theorem exists_ordinal_equinumerous_of_injectsInto_ordinal : ZF ⊢ ∀ u d, ordinal d →
    injectsInto(u, d) → ∃ k, ordinal k ∧ equinumerous(k, u) := by
  pintro u d od injection
  pcases ZF.powerSet(u) with ⟨p, power⟩
  pcases (ZF.separate (fun b r => ∃ x, x ∈ r))(p) with ⟨s, hs⟩
  pcases ZF.unionSet(s) with ⟨t, un⟩
  phave included : ∀ r, r ∈ s → subset r u ∧ ∃ x, x ∈ r
  · pintro r rs
    pcases and_left[hs(r), rs] with ⟨rp, inhabited⟩
    pexact ⟨and_left[power(r), rp], inhabited⟩
  phave choices : ∃ f, choiceFunction(s, f)
  · papply choiceFunction_of_injectsInto_ordinal(s, t, d)[un, od]
    · papply injectsInto_trans(t, u, d)
      · papply injectsInto_of_subset(t, u)
        pintro z zt
        pcases and_left[un(z), zt] with ⟨r, rs, zr⟩
        pexact and_left[included(r)[rs]](z)[zr]
      · pexact injection
    · pintro r rs
      pexact and_right[included(r)[rs]]
  pcases choices with ⟨f, graph, chosen⟩
  papply exists_ordinal_equinumerous_of_subsetChoiceFunction(u, f)
  pintro r ⟨inhabited, ru⟩
  phave rs : r ∈ s := and_right[hs(r), ⟨and_right[power(r), ru], inhabited⟩]
  pcases chosen(r)[rs] with ⟨x, value, member⟩
  pexists x
  pconstructor
  · pexact value
  pconstructor
  · pexact member
  · pintro y hy
    pexact valueAt_unique(f, s, r, y, x)[graph, rs, hy, value]

/-- The set `w` of finite ordinals injects into every infinite set `u` that injects into `w`.
Such a set is in bijection with an ordinal that is not finite, and `w` is contained in that
ordinal. -/
fol_theorem omega_injectsInto_of_infinite_countable : ZF ⊢ ∀ w u, omega(w) →
    injectsInto(u, w) → infinite(u) → injectsInto(w, u) := by
  pintro w u hw uw unbounded
  pcases exists_ordinal_equinumerous_of_injectsInto_ordinal(u, w)[ordinal_omega(w)[hw], uw]
      with ⟨k, ok, ku⟩
  papply injectsInto_trans(w, k, u)
  · papply injectsInto_of_subset(w, k)
    papply omega_subset_of_infinite_ordinal(w, k)[hw, ok]
    pexact infinite_of_equinumerous(u, k)[unbounded, equinumerous_symm(k, u)[ku]]
  · pexact injectsInto_of_equinumerous(k, u)[ku]

end ZF

end FOL

end
