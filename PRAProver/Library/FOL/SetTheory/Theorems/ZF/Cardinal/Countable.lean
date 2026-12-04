module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Choice
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Enumeration
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega

/-!
# Finite ordinals and countable sets

The theorems of this module are proved in `ZF` without the axiom of choice. A partial surjection
onto `b` is a relation that relates each input to at most one output and reaches every member
of `b`.

Finite ordinals:
- `not_successor_injectsInto_of_finiteOrdinal` is the pigeonhole principle: the successor of a
  finite ordinal does not inject into it.
- `finiteOrdinal_injectsInto_of_infinite` injects every finite ordinal into an infinite set.
- `infinite_of_omega_injectsInto` shows that a set is infinite when the set of finite ordinals
  injects into it.

Countable sets:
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

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## Finite ordinals -/

/-- The pigeonhole principle: the successor `m` of a finite ordinal `n` does not inject into
`n`. In the induction step, an injection `f` from `k ∪ {k}` into `k = j ∪ {j}` gives an
injection from `k` into `j`: it agrees with `f`, except that the input sent to `j` takes the
value of `f` at `k`. -/
fol_theorem not_successor_injectsInto_of_finiteOrdinal : ZF ⊢ ∀ n, finiteOrdinal n →
    ∀ m, successor n m → ¬ injectsInto(m, n) := by
  papply (finiteOrdinal_induction (fun n => ∀ m, successor n m → ¬ injectsInto(m, n)))
  · pintro z hz m step injection
    pcases injection with ⟨f, graph, into, _⟩
    phave zm : z ∈ m
    · papply successor_mem_self[z, m]
      pexact step
    phave entry : ∃ y, valueAt f z y ∧ ∀ t, valueAt f z t → t = y
    · pcases graph with ⟨_, total⟩
      papply total[z]
      pexact zm
    pcases entry with ⟨y, fy, _⟩
    papply hz[y]
    papply into[z, y]
    · pexact zm
    · pexact fy
  · pintro j k fj step ih m next injection
    papply ih[k]
    · pexact step
    pcases injection with ⟨f, graph, into, injective⟩
    phave total : ∀ x, x ∈ m → ∃ y, valueAt f x y ∧ ∀ t, valueAt f x t → t = y
    · pcases graph with ⟨_, total⟩
      pexact total
    phave km : k ∈ m
    · papply successor_mem_self[k, m]
      pexact next
    phave lift : ∀ x, x ∈ k → x ∈ m
    · pintro x xk
      papply next[x]
      pleft
      pexact xk
    phave last : ∃ v, valueAt f k v ∧ ∀ t, valueAt f k t → t = v
    · papply total[k]
      pexact km
    pcases last with ⟨v, fv, _⟩
    phave distinct : ∀ x y, x ∈ k → valueAt f x y → ¬ valueAt f k y
    · pintro x y xk fx fk
      phave same : x = k
      · papply injective[x, k, y]
        · papply lift[x]
          pexact xk
        · pexact km
        · pexact fx
        · pexact fk
      prw [same] at xk
      papply not_mem_self[k]
      pexact xk
    papply (injectsInto_of_relation
      (fun i y => valueAt f i y ∧ ¬ y = j ∨ valueAt f i j ∧ valueAt f k y))[k, j]
    · pintro x xk
      phave xm : x ∈ m
      · papply lift[x]
        pexact xk
      phave entry : ∃ y, valueAt f x y ∧ ∀ t, valueAt f x t → t = y
      · papply total[x]
        pexact xm
      pcases entry with ⟨y, fy, unique⟩
      phave side : y ∈ j ∨ y = j
      · papply step[y]
        papply into[x, y]
        · pexact xm
        · pexact fy
      pcases side with yj | eq
      · phave different : ¬ y = j
        · pintro eq
          prw [eq] at yj
          papply not_mem_self[j]
          pexact yj
        pexists y
        pconstructor
        · pexact yj
        · pconstructor
          · pleft
            pconstructor
            · pexact fy
            · pexact different
          · pintro t related
            pcases related with ⟨ft, _⟩ | ⟨atJ, _⟩
            · papply unique[t]
              pexact ft
            · pexfalso
              papply different
              psymm
              papply unique[j]
              pexact atJ
      · phave atJ : valueAt f x j
        · prw [← eq]
          pexact fy
        phave side : v ∈ j ∨ v = j
        · papply step[v]
          papply into[k, v]
          · pexact km
          · pexact fv
        pcases side with vj | vEq
        · pexists v
          pconstructor
          · pexact vj
          · pconstructor
            · pright
              pconstructor
              · pexact atJ
              · pexact fv
            · pintro t related
              pcases related with ⟨ft, different⟩ | ⟨_, fk⟩
              · pexfalso
                papply different
                papply valueAt_unique[f, m, x, t, j]
                · pexact graph
                · pexact xm
                · pexact ft
                · pexact atJ
              · papply valueAt_unique[f, m, k, t, v]
                · pexact graph
                · pexact km
                · pexact fk
                · pexact fv
        · pexfalso
          papply distinct[x, j]
          · pexact xk
          · pexact atJ
          · prw [← vEq]
            pexact fv
    · pintro x z y xk zk first second
      pcases first with ⟨fx, _⟩ | ⟨xJ, fk⟩
      · pcases second with ⟨fz, _⟩ | ⟨_, fk⟩
        · papply injective[x, z, y]
          · papply lift[x]
            pexact xk
          · papply lift[z]
            pexact zk
          · pexact fx
          · pexact fz
        · pexfalso
          papply distinct[x, y]
          · pexact xk
          · pexact fx
          · pexact fk
      · pcases second with ⟨fz, _⟩ | ⟨zJ, _⟩
        · pexfalso
          papply distinct[z, y]
          · pexact zk
          · pexact fz
          · pexact fk
        · papply injective[x, z, j]
          · papply lift[x]
            pexact xk
          · papply lift[z]
            pexact zk
          · pexact xJ
          · pexact zJ

/-- Every finite ordinal injects into an infinite set. An injection from `j` into `a` is not
onto, because `a` is infinite, and a point outside its range extends it to the successor of
`j`. -/
fol_theorem finiteOrdinal_injectsInto_of_infinite : ZF ⊢ ∀ a, infinite(a) →
    ∀ n, finiteOrdinal n → injectsInto(n, a) := by
  pintro a unbounded
  papply (finiteOrdinal_induction (fun n => injectsInto(n, a)))
  · pintro z hz
    papply injectsInto_of_subset[z, a]
    pintro t tz
    pexfalso
    papply hz[t]
    pexact tz
  · pintro j k fj step ih
    pcases ih with ⟨f, graph, into, injective⟩
    phave fresh : ∃ x, x ∈ a ∧ ¬ ∃ i, i ∈ j ∧ valueAt f i x
    · pcontradiction
      pintro exhausted
      papply unbounded
      pexists j
      pconstructor
      · pexact fj
      · pexists f
        pconstructor
        · pexact graph
        · pconstructor
          · pexact into
          · pintro y ya
            pcontradiction
            pintro unreached
            papply exhausted
            pexists y
            pconstructor
            · pexact ya
            · pintro reached
              pcases reached with ⟨i, ij, fi⟩
              papply unreached
              pexists i
              pconstructor
              · pexact ij
              · pconstructor
                · pexact fi
                · pintro z zj fz
                  papply injective[z, i, y]
                  · pexact zj
                  · pexact ij
                  · pexact fz
                  · pexact fi
    pcases fresh with ⟨x, xa, unreached⟩
    phave extended : ∃ g, functionOn g k ∧
        (∀ i y, i ∈ j → (valueAt g i y ↔ valueAt f i y)) ∧ valueAt g j x
    · papply functionOn_append[f, j, k, x]
      · pexact graph
      · papply not_mem_self[j]
      · pexact step
    pcases extended with ⟨g, gGraph, agree, atJ⟩
    phave jk : j ∈ k
    · papply successor_mem_self[j, k]
      pexact step
    phave lastValue : ∀ y, valueAt g j y → y = x
    · pintro y gy
      papply valueAt_unique[g, k, j, y, x]
      · pexact gGraph
      · pexact jk
      · pexact gy
      · pexact atJ
    pexists g
    pconstructor
    · pexact gGraph
    · pconstructor
      · pintro i y ik gy
        phave side : i ∈ j ∨ i = j
        · papply step[i]
          pexact ik
        pcases side with ij | eq
        · papply into[i, y]
          · pexact ij
          · papply agree[i, y]
            · pexact ij
            · pexact gy
        · phave yx : y = x
          · papply lastValue[y]
            prw [← eq]
            pexact gy
          prw [yx]
          pexact xa
      · pintro i l y ik lk gi gl
        phave sideI : i ∈ j ∨ i = j
        · papply step[i]
          pexact ik
        phave sideL : l ∈ j ∨ l = j
        · papply step[l]
          pexact lk
        pcases sideI with ij | iEq
        · pcases sideL with lj | lEq
          · papply injective[i, l, y]
            · pexact ij
            · pexact lj
            · papply agree[i, y]
              · pexact ij
              · pexact gi
            · papply agree[l, y]
              · pexact lj
              · pexact gl
          · pexfalso
            papply unreached
            pexists i
            pconstructor
            · pexact ij
            · phave yx : y = x
              · papply lastValue[y]
                prw [← lEq]
                pexact gl
              prw [← yx]
              papply agree[i, y]
              · pexact ij
              · pexact gi
        · pcases sideL with lj | lEq
          · pexfalso
            papply unreached
            pexists l
            pconstructor
            · pexact lj
            · phave yx : y = x
              · papply lastValue[y]
                prw [← iEq]
                pexact gi
              prw [← yx]
              papply agree[l, y]
              · pexact lj
              · pexact gl
          · prw [iEq, lEq]

/-- A set is infinite when the set of finite ordinals injects into it. -/
fol_theorem infinite_of_omega_injectsInto : ZF ⊢ ∀ w a, omega(w) → injectsInto(w, a) →
    infinite(a) := by
  pintro w a hw wa bounded
  pcases bounded with ⟨n, fn, bij⟩
  papply not_injectsInto_of_mem_cardinal[n, w]
  · papply cardinal_omega[w]
    pexact hw
  · papply hw[n]
    pexact fn
  · papply injectsInto_trans[w, a, n]
    · pexact wa
    · papply injectsInto_of_equinumerous[a, n]
      papply equinumerous_symm[n, a]
      pexact bij

/-! ## Countable sets -/

/-- If every member of `b` is the output of `R` at some index in the ordinal `d`, and each
index has at most one output, then `b` injects into `d`: each member goes to its least
index. -/
fol_theorem injectsInto_ordinal_of_partial_surjection (R : formula of 2) : ZF ⊢ ∀ b d,
    ordinal d → (∀ y, y ∈ b → ∃ i, i ∈ d ∧ R(i, y)) →
    (∀ i y z, R(i, y) → R(i, z) → y = z) → injectsInto(b, d) := by
  pintro b d od cover functional
  papply (injectsInto_of_relation
    (fun y i => i ∈ d ∧ R(i, y) ∧ ∀ l, l ∈ i → ¬ R(l, y)))[b, d]
  · pintro y yb
    phave least : ∃ i, ordinal i ∧ (i ∈ d ∧ R(i, y)) ∧ ∀ l, l ∈ i → ¬ (l ∈ d ∧ R(l, y))
    · papply (exists_least_ordinal (fun i => i ∈ d ∧ R(i, y)))
      phave indexed : ∃ i, i ∈ d ∧ R(i, y)
      · papply cover[y]
        pexact yb
      pcases indexed with ⟨i, hi, ri⟩
      pexists i
      pconstructor
      · papply ordinal_of_mem[d, i]
        · pexact od
        · pexact hi
      · pconstructor
        · pexact hi
        · pexact ri
    pcases least with ⟨i, oi, ⟨hi, ri⟩, minimal⟩
    phave below : ∀ l, l ∈ i → ¬ R(l, y)
    · pintro l li rl
      papply minimal[l]
      · pexact li
      · pconstructor
        · papply mem_of_mem_of_ordinal[d, i, l]
          · pexact od
          · pexact hi
          · pexact li
        · pexact rl
    pexists i
    pconstructor
    · pexact hi
    · pconstructor
      · pconstructor
        · pexact hi
        · pconstructor
          · pexact ri
          · pexact below
      · pintro t other
        pcases other with ⟨td, rt, belowT⟩
        phave compare : t ∈ i ∨ t = i ∨ i ∈ t
        · papply ordinal_trichotomy[t, i]
          · papply ordinal_of_mem[d, t]
            · pexact od
            · pexact td
          · pexact oi
        pcases compare with lt | eq | gt
        · pexfalso
          papply below[t]
          · pexact lt
          · pexact rt
        · pexact eq
        · pexfalso
          papply belowT[i]
          · pexact gt
          · pexact ri
  · pintro x z i xb zb first second
    pcases first with ⟨_, rx, _⟩
    pcases second with ⟨_, rz, _⟩
    papply functional[i, x, z]
    · pexact rx
    · pexact rz

/-- If every member of `b` is the output of `R` at some member of a countable set `a`, and each
input has at most one output, then `b` is countable. -/
fol_theorem countable_of_partial_surjection (R : formula of 2) : ZF ⊢ ∀ a b,
    countable(a) → (∀ y, y ∈ b → ∃ x, x ∈ a ∧ R(x, y)) →
    (∀ x y z, R(x, y) → R(x, z) → y = z) → countable(b) := by
  pintro a b count cover functional
  pcases count with ⟨w, hw, e, eGraph, into, injective⟩
  pexists w
  pconstructor
  · pexact hw
  · papply (injectsInto_ordinal_of_partial_surjection
      (fun i y => ∃ x, x ∈ a ∧ valueAt e x i ∧ R(x, y)))[b, w]
    · papply ordinal_omega[w]
      pexact hw
    · pintro y yb
      phave source : ∃ x, x ∈ a ∧ R(x, y)
      · papply cover[y]
        pexact yb
      pcases source with ⟨x, xa, rx⟩
      phave entry : ∃ i, valueAt e x i ∧ ∀ t, valueAt e x t → t = i
      · pcases eGraph with ⟨_, total⟩
        papply total[x]
        pexact xa
      pcases entry with ⟨i, ei, _⟩
      pexists i
      pconstructor
      · papply into[x, i]
        · pexact xa
        · pexact ei
      · pexists x
        pconstructor
        · pexact xa
        · pconstructor
          · pexact ei
          · pexact rx
    · pintro i y z first second
      pcases first with ⟨x, xa, ex, rx⟩
      pcases second with ⟨t, ta, et, rt⟩
      phave same : t = x
      · papply injective[t, x, i]
        · pexact ta
        · pexact xa
        · pexact et
        · pexact ex
      prw [same] at rt
      papply functional[x, y, z]
      · pexact rx
      · pexact rt

/-- If every member of `b` is the output of `S` at some pair of finite ordinals, and each pair
has at most one output, then `b` is countable. The pairs of finite ordinals form a countable
set. -/
fol_theorem countable_of_pair_partial_surjection (S : formula of 3) : ZF ⊢ ∀ b w,
    omega(w) → (∀ y, y ∈ b → ∃ n i, n ∈ w ∧ i ∈ w ∧ S(n, i, y)) →
    (∀ n i y z, S(n, i, y) → S(n, i, z) → y = z) → countable(b) := by
  pintro b w hw cover functional
  pcases exists_cartesianProduct[w, w] with ⟨c, product⟩
  papply (countable_of_partial_surjection
    (fun q y => ∃ n i, orderedPair n i q ∧ S(n, i, y)))[c, b]
  · pexists w
    pconstructor
    · pexact hw
    · papply cartesianProduct_omega_injectsInto[w, c]
      · pexact hw
      · pexact product
  · pintro y yb
    phave indexed : ∃ n i, n ∈ w ∧ i ∈ w ∧ S(n, i, y)
    · papply cover[y]
      pexact yb
    pcases indexed with ⟨n, i, nw, iw, s⟩
    pcases orderedPair_exists[n, i] with ⟨q, pair⟩
    pexists q
    pconstructor
    · papply product[q]
      pexists n
      pexists i
      pconstructor
      · pexact nw
      · pconstructor
        · pexact iw
        · pexact pair
    · pexists n
      pexists i
      pconstructor
      · pexact pair
      · pexact s
  · pintro q y z first second
    pcases first with ⟨n, i, pair, sy⟩
    pcases second with ⟨m, j, other, sz⟩
    phave same : m = n ∧ j = i
    · papply orderedPair_inj[m, j, n, i, q]
      · pexact other
      · pexact pair
    pcases same with ⟨mn, ji⟩
    prw [mn, ji] at sz
    papply functional[n, i, y, z]
    · pexact sy
    · pexact sz

/-- A set that injects into an ordinal is in bijection with an ordinal. The injection selects
the member of least image from each nonempty subset, and this selector enumerates the set. -/
fol_theorem exists_ordinal_equinumerous_of_injectsInto_ordinal : ZF ⊢ ∀ u d, ordinal d →
    injectsInto(u, d) → ∃ k, ordinal k ∧ equinumerous(k, u) := by
  pintro u d od injection
  pcases ZF.powerSet[u] with ⟨p, power⟩
  pcases (ZF.separate (fun b r => ∃ x, x ∈ r))[p] with ⟨s, hs⟩
  pcases ZF.unionSet[s] with ⟨t, un⟩
  phave included : ∀ r, r ∈ s → subset r u ∧ ∃ x, x ∈ r
  · pintro r rs
    phave parts : r ∈ p ∧ ∃ x, x ∈ r
    · papply hs[r]
      pexact rs
    pcases parts with ⟨rp, inhabited⟩
    pconstructor
    · papply power[r]
      pexact rp
    · pexact inhabited
  phave choices : ∃ f, choiceFunction(s, f)
  · papply choiceFunction_of_injectsInto_ordinal[s, t, d]
    · pexact un
    · pexact od
    · papply injectsInto_trans[t, u, d]
      · papply injectsInto_of_subset[t, u]
        pintro z zt
        phave source : ∃ r, r ∈ s ∧ z ∈ r
        · papply un[z]
          pexact zt
        pcases source with ⟨r, rs, zr⟩
        phave parts : subset r u ∧ ∃ x, x ∈ r
        · papply included[r]
          pexact rs
        pcases parts with ⟨ru, _⟩
        papply ru[z]
        pexact zr
      · pexact injection
    · pintro r rs
      phave parts : subset r u ∧ ∃ x, x ∈ r
      · papply included[r]
        pexact rs
      pcases parts with ⟨_, inhabited⟩
      pexact inhabited
  pcases choices with ⟨f, graph, chosen⟩
  papply exists_ordinal_equinumerous_of_subsetChoiceFunction[u, f]
  pintro r nonemptySubset
  pcases nonemptySubset with ⟨inhabited, ru⟩
  phave rs : r ∈ s
  · papply hs[r]
    pconstructor
    · papply power[r]
      pexact ru
    · pexact inhabited
  phave selected : ∃ x, valueAt f r x ∧ x ∈ r
  · papply chosen[r]
    pexact rs
  pcases selected with ⟨x, value, member⟩
  pexists x
  pconstructor
  · pexact value
  · pconstructor
    · pexact member
    · pintro y hy
      papply valueAt_unique[f, s, r, y, x]
      · pexact graph
      · pexact rs
      · pexact hy
      · pexact value

/-- The set `w` of finite ordinals injects into every infinite set `u` that injects into `w`.
Such a set is in bijection with an ordinal that is not finite, and `w` is contained in that
ordinal. -/
fol_theorem omega_injectsInto_of_infinite_countable : ZF ⊢ ∀ w u, omega(w) →
    injectsInto(u, w) → infinite(u) → injectsInto(w, u) := by
  pintro w u hw uw unbounded
  phave enumeration : ∃ k, ordinal k ∧ equinumerous(k, u)
  · papply exists_ordinal_equinumerous_of_injectsInto_ordinal[u, w]
    · papply ordinal_omega[w]
      pexact hw
    · pexact uw
  pcases enumeration with ⟨k, ok, ku⟩
  papply injectsInto_trans[w, k, u]
  · papply injectsInto_of_subset[w, k]
    papply omega_subset_of_infinite_ordinal[w, k]
    · pexact hw
    · pexact ok
    · papply infinite_of_equinumerous[u, k]
      · pexact unbounded
      · papply equinumerous_symm[k, u]
        pexact ku
  · papply injectsInto_of_equinumerous[k, u]
    pexact ku

end ZF

end FOL

end
