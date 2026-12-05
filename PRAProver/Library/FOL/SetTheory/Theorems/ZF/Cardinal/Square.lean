module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Enumeration
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Omega
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Powerset
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Union

/-!
# Squares of sets in ZF

This module bounds the Cartesian square of a set by the set itself in two cases. No proof here
uses the axiom of choice.

The first case is the double power set of a set that contains ω, handled by
`double_powerset_square_injectsInto`. The second is an infinite initial ordinal `k`:
`infinite_cardinal_square_injectsInto` shows that `k × k` injects into `k`, by enumerating the
pairs in the canonical order of pairs of ordinals and by transfinite induction on initial
ordinals. As a consequence, an infinite set in bijection with an ordinal is equinumerous with
its square.
-/

pra

namespace FOL

namespace SetTheory

fol_def taggedFamily over SetTheory : formula of 4 := fun a s u t =>
  t ∈ s ∨ ∃ v, v ∈ u ∧ insert(v, a, t)

/-- `y` is the first member of `r` in the canonical order of pairs of ordinals. Let `i` be the
least ordinal whose square meets `r`. Among the pairs of `r` in that square, `u` is the least
first entry, and `v` is the least second entry that occurs together with `u`. Then `y` is the
pair of `u` and `v`. -/
fol_def firstPair over SetTheory : formula of 2 := fun r y => ∃ i u v,
  (leastOrdinal (fun j => ∃ s t z, s ∈ j ∧ t ∈ j ∧ orderedPair s t z ∧ z ∈ r))(i) ∧
  (leastOrdinal (fun s => s ∈ i ∧ ∃ t z, t ∈ i ∧ orderedPair s t z ∧ z ∈ r))(u) ∧
  (leastOrdinal (fun t => t ∈ i ∧ ∃ z, orderedPair u t z ∧ z ∈ r))(v) ∧
  orderedPair u v y ∧ y ∈ r

end SetTheory

namespace ZF

open SetTheory

/-!
## Double power sets
Code a pair of families by adjoining one new element to each member of the second family and
taking the union with the first. If the underlying set contains ω, it absorbs the new element
by shifting the finite ordinals.
- `square_injectsInto_double_powerset_successor` codes a pair of families of subsets of `a` as
  one family of subsets of the successor of `a`.
- `double_powerset_square_injectsInto` bounds the square of the double power set of a set
  that contains ω.
-/

fol_theorem not_mem_of_subset_self : ZF ⊢ ∀ a t, subset t a → a ∉ t := by
  pintro a t sub member
  pexact not_mem_self(a)[sub(a)[member]]

fol_theorem taggedFamily_untagged : ZF ⊢ ∀ a s u t, subset t a →
    (taggedFamily(a, s, u, t) ↔ t ∈ s) := by
  pintro a s u t sub
  pconstructor
  · pintro (member | ⟨v, _, ins⟩)
    · pexact member
    · pexact false_elim[not_mem_of_subset_self(a, t)[sub, and_right[ins(a), or_right[rfl]]]]
  · pintro member
    pexact or_left[member]

fol_theorem taggedFamily_insert : ZF ⊢ ∀ a p q s u v t, powerset a p → powerset p q →
    s ∈ q → u ∈ q → v ∈ p → insert(v, a, t) → (taggedFamily(a, s, u, t) ↔ v ∈ u) := by
  pintro a p q s u v t pa pp hs hu hv ins
  pconstructor
  · pintro (member | ⟨b, bu, other⟩)
    · phave tp : t ∈ p := and_left[pp(s), hs](t)[member]
      pexact false_elim[not_mem_of_subset_self(a, t)[and_left[pa(t), tp], and_right[ins(a),
          or_right[rfl]]]]
    · phave bp : b ∈ p := and_left[pp(u), hu](b)[bu]
      phave av := not_mem_of_subset_self(a, v)[and_left[pa(v), hv]]
      phave ab := not_mem_of_subset_self(a, b)[and_left[pa(b), bp]]
      phave eq : v = b := insert_inj_of_not_mem(v, b, a, t)[av, ab, ins, other]
      prw [eq]
      pexact bu
  · pintro vu
    pexact or_right[⟨v, vu, ins⟩]

/-- Adjoining one marker to the base suffices to encode a pair of families of subsets. -/
fol_theorem square_injectsInto_double_powerset_successor : ZF ⊢ ∀ a b p q r t c,
    successor a b → powerset a p → powerset p q → powerset b r →
    powerset r t → cartesianProduct(q, q, c) → injectsInto(c, t) := by
  pintro a b p q r t c succ pa pp pb pr product
  papply (product_injectsInto_powerset_of_separates
    (fun s u v => taggedFamily(a, s, u, v)))(q, q, c, r, t)[product, pr]
  pintro s u h k hs hu hh hk agree
  pconstructor
  · papply eq_of_mem_powerset(p, q, s, h)[pp, hs, hh]
    pintro v vp
    phave sub : subset v a := and_left[pa(v), vp]
    phave vr : v ∈ r
    · papply pb(v)
      pintro z hz
      pexact and_right[succ(z), or_left[sub(z)[hz]]]
    phave iff : taggedFamily(a, s, u, v) ↔ taggedFamily(a, h, k, v) := agree(v)[vr]
    phave left : taggedFamily(a, s, u, v) ↔ v ∈ s := taggedFamily_untagged(a, s, u, v)[sub]
    phave right : taggedFamily(a, h, k, v) ↔ v ∈ h := taggedFamily_untagged(a, h, k, v)[sub]
    pconstructor
    · pintro member
      pexact and_left[right, and_left[iff, and_right[left, member]]]
    · pintro member
      pexact and_left[left, and_right[iff, and_right[right, member]]]
  · papply eq_of_mem_powerset(p, q, u, k)[pp, hu, hk]
    pintro v vp
    phave sub : subset v a := and_left[pa(v), vp]
    pcases insert_exists(v, a) with ⟨z, ins⟩
    phave zr : z ∈ r
    · papply pb(z)
      pintro x hx
      papply succ(x)
      pcases and_left[ins(x), hx] with xv | eq
      · pexact or_left[sub(x)[xv]]
      · pexact or_right[eq]
    phave iff : taggedFamily(a, s, u, z) ↔ taggedFamily(a, h, k, z) := agree(z)[zr]
    phave left : taggedFamily(a, s, u, z) ↔ v ∈ u :=
        taggedFamily_insert(a, p, q, s, u, v, z)[pa, pp, hs, hu, vp, ins]
    phave right : taggedFamily(a, h, k, z) ↔ v ∈ k :=
        taggedFamily_insert(a, p, q, h, k, v, z)[pa, pp, hh, hk, vp, ins]
    pconstructor
    · pintro member
      pexact and_left[right, and_left[iff, and_right[left, member]]]
    · pintro member
      pexact and_left[left, and_right[iff, and_right[right, member]]]

/-- The square of the double power set injects into the double power set whenever ω is
a subset of the base. -/
fol_theorem double_powerset_square_injectsInto : ZF ⊢ ∀ a w p q c, omega(w) →
    subset w a → powerset a p → powerset p q → cartesianProduct(q, q, c) →
    injectsInto(c, q) := by
  pintro a w p q c hw sub pa pp product
  pcases successor_exists(a) with ⟨b, succ⟩
  pcases ZF.powerSet(b) with ⟨r, pb⟩
  pcases ZF.powerSet(r) with ⟨t, pr⟩
  papply injectsInto_trans(c, t, q)
  · pexact square_injectsInto_double_powerset_successor(..)[succ, pa, pp, pb, pr, product]
  · phave ba := successor_injectsInto_of_omega_subset(w, a, b)[hw, sub, succ]
    pexact powerset_injectsInto_of_injectsInto(r, p, t, q)[pr, pp,
        powerset_injectsInto_of_injectsInto(b, a, r, p)[pb, pa, ba]]

/-!
## Products
- `cartesianProduct_injectsInto` combines injections on both factors of a Cartesian product.
-/

/-- Two injections give an injection between the corresponding Cartesian products. -/
fol_theorem cartesianProduct_injectsInto : ZF ⊢ ∀ a b c d p q,
    cartesianProduct(a, b, p) → cartesianProduct(c, d, q) →
    injectsInto(a, c) → injectsInto(b, d) → injectsInto(p, q) := by
  pintro a b c d p q product target ⟨f, ⟨_, fTotal⟩, fInto, fDistinct⟩
  pintro ⟨g, ⟨_, gTotal⟩, gInto, gDistinct⟩
  papply (injectsInto_of_relation (fun u v =>
    ∃ x y z w, x ∈ a ∧ y ∈ b ∧ orderedPair x y u ∧
      valueAt f x z ∧ valueAt g y w ∧ orderedPair z w v))(p, q)
  · pintro u hu
    pcases and_left[product(u), hu] with ⟨x, y, hx, hy, pair⟩
    pcases fTotal(x)[hx] with ⟨z, hz, onlyZ⟩
    pcases gTotal(y)[hy] with ⟨w, hw, onlyW⟩
    pcases orderedPair_exists(z, w) with ⟨v, encoded⟩
    pexists v
    pconstructor
    · pexact and_right[target(v), ⟨z, w, fInto(x, z)[hx, hz], gInto(y, w)[hy, hw], encoded⟩]
    pconstructor
    · pexact ⟨x, y, z, w, hx, hy, pair, hz, hw, encoded⟩
    · pintro t ⟨s, r, l, m, _, _, pairT, fs, gr, encodedT⟩
      pcases orderedPair_inj(x, y, s, r, u)[pair, pairT] with ⟨xs, yr⟩
      prw [← xs] at fs
      prw [← yr] at gr
      phave lz : l = z := onlyZ(l)[fs]
      phave mw : m = w := onlyW(m)[gr]
      prw [lz, mw] at encodedT
      pexact orderedPair_unique(z, w, t, v)[encodedT, encoded]
  · pintro u t v hu ht ⟨x, y, z, w, hx, hy, pairU, fx, gy, pairV⟩
    pintro ⟨s, r, l, m, hs, hr, pairT, fs, gr, pairV'⟩
    pcases orderedPair_inj(z, w, l, m, v)[pairV, pairV'] with ⟨sameLeft, sameRight⟩
    prw [← sameLeft] at fs
    prw [← sameRight] at gr
    phave sameX : x = s := fDistinct(x, s, z)[hx, hs, fx, fs]
    phave sameY : y = r := gDistinct(y, r, w)[hy, hr, gy, gr]
    prw [← sameX, ← sameY] at pairT
    pexact orderedPair_unique(x, y, u, t)[pairU, pairT]

/-!
## The canonical order of pairs of ordinals
The canonical order compares two pairs of ordinals by the larger entry, then by the first
entry, then by the second entry. `firstPair(r, y)` says that `y` is the first member of `r`
in this order.
- `firstPair_exists` and `firstPair_unique`: a nonempty set of pairs of members of an ordinal
  has exactly one first pair.
- `firstStageChoice_of_firstPair`: the first pair of `r` lies in the square of every ordinal
  whose square meets `r`.
- `exists_firstPair_selector`: the square of an ordinal has a selector that returns the first
  pair of each nonempty subset.
-/

/-- A nonempty set of pairs of members of an ordinal has a first pair. -/
fol_theorem firstPair_exists : ZF ⊢ ∀ k q r, ordinal k → cartesianProduct(k, k, q) →
    nonempty(r) ∧ subset r q → ∃ y, firstPair(r, y) := by
  pintro k q r ok product ⟨⟨c, cr⟩, sub⟩
  pcases and_left[product(c), sub(c)[cr]] with ⟨a, b, ak, bk, pair⟩
  pcases (exists_least_ordinal (fun j => ∃ s t z, s ∈ j ∧ t ∈ j ∧ orderedPair s t z ∧ z ∈ r))[
      ⟨k, ok, a, b, c, ak, bk, pair, cr⟩] with ⟨i, first⟩
  phave oi : ordinal i := and_left[first]
  pcases and_left[and_right[first]] with ⟨s, t, z, si, ti, pairZ, zr⟩
  pcases (exists_least_ordinal (fun s => s ∈ i ∧ ∃ t z, t ∈ i ∧ orderedPair s t z ∧ z ∈ r))[
      ⟨s, ordinal_of_mem(i, s)[oi, si], si, t, z, ti, pairZ, zr⟩] with ⟨u, second⟩
  pcases and_right[and_left[and_right[second]]] with ⟨m, e, mi, pairE, er⟩
  pcases (exists_least_ordinal (fun t => t ∈ i ∧ ∃ z, orderedPair u t z ∧ z ∈ r))[
      ⟨m, ordinal_of_mem(i, m)[oi, mi], mi, e, pairE, er⟩] with ⟨v, third⟩
  pcases and_right[and_left[and_right[third]]] with ⟨y, pairY, yr⟩
  pexact ⟨y, i, u, v, first, second, third, pairY, yr⟩

/-- A set has at most one first pair. -/
fol_theorem firstPair_unique : ZF ⊢ ∀ r y z, firstPair(r, y) → firstPair(r, z) → z = y := by
  pintro r y z ⟨i, u, v, fi, fu, fv, pairY, _⟩ ⟨j, s, t, fj, fs, ft, pairZ, _⟩
  phave ji : j = i := (leastOrdinal_unique
    (fun j => ∃ s t z, s ∈ j ∧ t ∈ j ∧ orderedPair s t z ∧ z ∈ r))(j, i)[fj, fi]
  prw [ji] at fs
  prw [ji] at ft
  phave su : s = u := (leastOrdinal_unique
    (fun s => s ∈ i ∧ ∃ t z, t ∈ i ∧ orderedPair s t z ∧ z ∈ r))(s, u)[fs, fu]
  prw [su] at ft
  prw [su] at pairZ
  phave tv : t = v := (leastOrdinal_unique
    (fun t => t ∈ i ∧ ∃ z, orderedPair u t z ∧ z ∈ r))(t, v)[ft, fv]
  prw [tv] at pairZ
  pexact orderedPair_unique(u, v, z, y)[pairZ, pairY]

/-- The first pair of r lies in the square of every ordinal whose square meets r. -/
fol_theorem firstStageChoice_of_firstPair : ZF ⊢ ∀ k r y, ordinal k → firstPair(r, y) →
    (firstStageChoice (fun i x => ∃ u v, u ∈ i ∧ v ∈ i ∧ orderedPair u v x))(k, r, y) := by
  pintro k r y ok ⟨i, u, v, fi, fu, fv, pair, yr⟩
  phave ui : u ∈ i := and_left[and_left[and_right[fu]]]
  phave vi : v ∈ i := and_left[and_left[and_right[fv]]]
  pconstructor
  · pexact yr
  · pintro j z hj zr ⟨s, t, sj, tj, pairZ⟩
    phave oj : ordinal j := ordinal_of_mem(k, j)[ok, hj]
    pcases ordinal_trichotomy(j, i)[oj, and_left[fi]] with lt | eq | gt
    · pexact false_elim[and_right[and_right[fi]](j)[lt, ⟨s, t, z, sj, tj, pairZ, zr⟩]]
    · prw [eq]
      pexact ⟨u, v, ui, vi, pair⟩
    · pexact ⟨u, v, mem_of_mem_of_ordinal(j, i, u)[oj, gt, ui],
          mem_of_mem_of_ordinal(j, i, v)[oj, gt, vi], pair⟩

/-- The square of an ordinal has a selector that returns the first pair of each nonempty
subset. -/
fol_theorem exists_firstPair_selector : ZF ⊢ ∀ k q, ordinal k → cartesianProduct(k, k, q) →
    ∃ f, subsetChoiceFunction(q, f) ∧
      ∀ r y, nonempty(r) ∧ subset r q → valueAt f r y → firstPair(r, y) := by
  pintro k q ok product
  pcases ZF.powerSet(q) with ⟨p, power⟩
  pcases (ZF.separate (fun d r => ∃ x, x ∈ r))(p) with ⟨d, domain⟩
  phave graph : ∃ f, functionOn f d ∧ ∀ r y, valueAt f r y ↔ firstPair(r, y) ∧ r ∈ d
  · papply (functionGraph_exists firstPair)(d)
    pintro r hr
    pcases and_left[domain(r), hr] with ⟨sub, inhabited⟩
    pcases firstPair_exists(k, q, r)[ok, product, ⟨inhabited, and_left[power(r), sub]⟩]
        with ⟨y, first⟩
    phave only : ∀ z, firstPair(r, z) → z = y
    · pintro z other
      pexact firstPair_unique(r, y, z)[first, other]
    pexact ⟨y, first, only⟩
  pcases graph with ⟨f, _, values⟩
  pexists f
  pconstructor
  · pintro r ⟨inhabited, sub⟩
    phave hr : r ∈ d := and_right[domain(r), ⟨and_right[power(r), sub], inhabited⟩]
    pcases firstPair_exists(k, q, r)[ok, product, ⟨inhabited, sub⟩] with ⟨y, first⟩
    phave member : y ∈ r
    · pcases first with ⟨_, _, _, _, _, _, _, yr⟩
      pexact yr
    phave only : ∀ z, valueAt f r z → z = y
    · pintro z value
      pexact firstPair_unique(r, y, z)[first, and_left[and_left[values(r, z), value]]]
    pexact ⟨y, and_right[values(r, y), ⟨first, hr⟩], member, only⟩
  · pintro r y _ value
    pexact and_left[and_left[values(r, y), value]]

/-!
## Ordinal covers
Let `f` be a selector on `a`, and enumerate `a` by taking at each ordinal stage the member
that `f` selects among those not yet listed.
- `injectsInto_of_enumerationCovers`: when the enumeration lists all of `a` before the ordinal
  `k`, the set `a` injects into `k`.
- `injectsInto_of_ordinal_cover`: let stages indexed by `k` cover `a`, and let the choice of
  `f` from each subset lie in every stage that meets the subset. If `k` injects into no stage,
  then `a` injects into `k`.
-/

/-- An enumeration that lists all of a before stage k gives an injection of a into k. It sends
each member to the first stage that lists it. -/
fol_theorem injectsInto_of_enumerationCovers : ZF ⊢ ∀ a f k,
    subsetChoiceFunction(a, f) → ordinal k → enumerationCovers(a, f, k) → injectsInto(a, k) := by
  pintro a f k select ok covered
  papply (injectsInto_of_relation (fun x j =>
    (leastOrdinal (fun t => t ∈ k ∧ enumerationValue(a, f, t, x)))(j)))(a, k)
  · pintro x hx
    pcases covered(x)[hx] with ⟨t, ht, value⟩
    pcases (exists_least_ordinal (fun t => t ∈ k ∧ enumerationValue(a, f, t, x)))[
        ⟨t, ordinal_of_mem(k, t)[ok, ht], ht, value⟩] with ⟨j, first⟩
    phave only : ∀ t, (leastOrdinal (fun t => t ∈ k ∧ enumerationValue(a, f, t, x)))(t) → t = j
    · pintro t other
      pexact (leastOrdinal_unique
        (fun t => t ∈ k ∧ enumerationValue(a, f, t, x)))(t, j)[other, first]
    pexact ⟨j, and_left[and_left[and_right[first]]], first, only⟩
  · pintro x y j hx hy ⟨oj, ⟨_, vx⟩, _⟩ ⟨_, ⟨_, vy⟩, _⟩
    pcases enumerationValue_exists_unique(a, f, j)[select, oj] with ⟨z, _, unique⟩
    prw [unique(x)[vx], unique(y)[vy]]

/-- Let the stages `B(i, ·)` for `i` in `k` cover `a`, and let the choice of the selector `f`
from each subset lie in every stage that meets the subset. If `k` does not inject into any set
that contains a whole stage, then `a` injects into `k`. -/
fol_theorem injectsInto_of_ordinal_cover (B : formula of 2) : ZF ⊢ ∀ k a f, ordinal k →
    subsetChoiceFunction(a, f) →
    (∀ r y, nonempty(r) ∧ subset r a → valueAt f r y → (firstStageChoice B)(k, r, y)) →
    (∀ x, x ∈ a → ∃ i, i ∈ k ∧ B(i, x)) →
    (∀ i, i ∈ k → ∃ s, (∀ x, x ∈ a → B(i, x) → x ∈ s) ∧ ¬ injectsInto(k, s)) →
    injectsInto(a, k) := by
  pintro k a f ok select earliest covers small
  papply injectsInto_of_enumerationCovers(a, f, k)[select, ok]
  pcontradiction
  pintro missing
  pcases enumerationValue_exists_unique(a, f, k)[select, ok] with ⟨z, last, _⟩
  pcases enumerationValue_of_not_covered(a, f, k, z)[select, ok, last, missing]
      with ⟨za, fresh⟩
  pcases covers(z)[za] with ⟨i, hi, zi⟩
  pcases small(i)[hi] with ⟨s, bound, narrow⟩
  phave previous : ∀ t y, t ∈ k → enumerationValue(a, f, t, y) →
      y ∈ a ∧ ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, y)
  · pintro t y ht vy
    papply enumerationValue_of_not_covered(a, f, t, y)[select, ordinal_of_mem(k, t)[ok, ht], vy]
    pintro covered
    pcases covered(z)[za] with ⟨j, hj, vj⟩
    pexact fresh(j)[mem_of_mem_of_ordinal(k, t, j)[ok, ht, hj], vj]
  papply narrow
  papply (injectsInto_of_relation (fun t y => enumerationValue(a, f, t, y)))(k, s)
  · pintro t ht
    phave ot : ordinal t := ordinal_of_mem(k, t)[ok, ht]
    pcases enumerationValue_exists_unique(a, f, t)[select, ot] with ⟨y, vy, only⟩
    phave available : ∀ j, j ∈ t → ¬ enumerationValue(a, f, j, z)
    · pintro j hj
      pexact fresh(j)[mem_of_mem_of_ordinal(k, t, j)[ok, ht, hj]]
    phave stage : B(i, y) := (enumerationValue_stage_of_available B)(k, a, f, i, z, t, y)[select,
        earliest, hi, zi, za, ot, available, vy]
    pexact ⟨y, bound(y)[and_left[previous(t, y)[ht, vy]], stage], vy, only⟩
  · pintro t u y ht hu vt vu
    phave ot : ordinal t := ordinal_of_mem(k, t)[ok, ht]
    phave ou : ordinal u := ordinal_of_mem(k, u)[ok, hu]
    pcases ordinal_trichotomy(t, u)[ot, ou] with lt | eq | gt
    · pexact false_elim[and_right[previous(u, y)[hu, vu]](t)[lt, vt]]
    · pexact eq
    · pexact false_elim[and_right[previous(t, y)[ht, vt]](u)[gt, vu]]

/-!
## The square of an infinite initial ordinal
- `smaller_square_injectsInto_below` bounds the square of a member of `k` by a member of `k`,
  given the theorem for the infinite initial ordinals below `k`.
- `infinite_cardinal_square_injectsInto` proves by transfinite induction on initial ordinals
  that `k × k` injects into `k` for every infinite initial ordinal `k`.
- `infinite_square_equinumerous_of_ordinal` carries the result to every infinite set in
  bijection with an ordinal.
-/

/-- A smaller ordinal's square injects into a single ordinal below k. -/
fol_theorem smaller_square_injectsInto_below : ZF ⊢ ∀ w i k p,
    omega(w) → cardinal(k) → w ∈ k → i ∈ k → cartesianProduct(i, i, p) →
    (∀ j, j ∈ k → cardinal(j) → infinite(j) →
      ∀ q, cartesianProduct(j, j, q) → injectsInto(q, j)) →
    ∃ j, j ∈ k ∧ injectsInto(p, j) := by
  pintro w i k p numbers ck hw hi product induction
  phave ok : ordinal k := and_left[ck]
  phave sizes : finiteOrdinal i ∨ ¬ finiteOrdinal i
  · pcontradiction
    pintro neither
    pexact and_left[neither, and_right[neither]]
  pcases sizes with finite | notFinite
  · phave iw : i ∈ w := and_right[numbers(i), finite]
    phave iInto : injectsInto(i, w)
    · papply injectsInto_of_subset(i, w)
      pintro x hx
      pexact mem_of_mem_of_ordinal(w, i, x)[ordinal_omega(w)[numbers], iw, hx]
    pcases exists_cartesianProduct(w, w) with ⟨q, square⟩
    phave pq := cartesianProduct_injectsInto(i, i, w, w, p, q)[product, square, iInto, iInto]
    phave qw := cartesianProduct_omega_injectsInto(w, q)[numbers, square]
    pexact ⟨w, hw, injectsInto_trans(p, q, w)[pq, qw]⟩
  · phave oi : ordinal i := ordinal_of_mem(k, i)[ok, hi]
    phave infinite : infinite(i)
    · pintro ⟨n, hn, ni⟩
      phave wi := injectsInto_of_subset(w, i)[
          omega_subset_of_not_finiteOrdinal(w, i)[numbers, oi, notFinite]]
      phave wn : injectsInto(w, n) := injectsInto_trans(w, i, n)[wi,
          injectsInto_of_equinumerous(i, n)[equinumerous_symm(n, i)[ni]]]
      pexact not_injectsInto_of_mem_cardinal(n, w)[cardinal_omega(w)[numbers],
          and_right[numbers(n), hn], wn]
    pcases exists_cardinal_equinumerous_of_ordinal(i)[⟨i, oi, equinumerous_refl(i)⟩]
        with ⟨j, cj, ji⟩
    phave ij : injectsInto(i, j) := injectsInto_of_equinumerous(i, j)[equinumerous_symm(j, i)[ji]]
    phave jBelow : j ∈ k
    · phave jInto : injectsInto(j, i) := injectsInto_of_equinumerous(j, i)[ji]
      phave ik : injectsInto(i, k)
      · papply injectsInto_of_subset(i, k)
        pintro x hx
        pexact mem_of_mem_of_ordinal(k, i, x)[ok, hi, hx]
      phave jk := injectsInto_trans(j, i, k)[jInto, ik]
      pcases mem_or_eq_of_cardinal_injectsInto(j, k)[cj, ck, jk] with below | eq
      · pexact below
      · prw [eq] at jInto
        pexact false_elim[not_injectsInto_of_mem_cardinal(i, k)[ck, hi, jInto]]
    phave infiniteJ : infinite(j) :=
        infinite_of_equinumerous(i, j)[infinite, equinumerous_symm(j, i)[ji]]
    pcases exists_cartesianProduct(j, j) with ⟨q, square⟩
    phave pq := cartesianProduct_injectsInto(i, i, j, j, p, q)[product, square, ij, ij]
    phave qj := induction(j)[jBelow, cj, infiniteJ](q)[square]
    pexact ⟨j, jBelow, injectsInto_trans(p, q, j)[pq, qj]⟩

/-- The square of an infinite initial ordinal injects into the ordinal itself. The canonical
order of pairs gives an enumeration of `k × k` in which the pairs listed before a given pair
lie in the square of a member of `k`. By induction that square is smaller than `k`, so the
enumeration ends before stage `k`. -/
fol_theorem infinite_cardinal_square_injectsInto : ZF ⊢ ∀ k q,
    cardinal(k) → infinite(k) → cartesianProduct(k, k, q) → injectsInto(q, k) := by
  pintro k q cardinalK infiniteK productK
  phave ordinalK : ordinal k := and_left[cardinalK]
  pcases successor_exists(k) with ⟨d, succ⟩
  pcases exists_omega with ⟨w, numbers⟩
  phave ordinalW : ordinal w := ordinal_omega(w)[numbers]
  phave through : ∀ a, a ∈ d → cardinal(a) → infinite(a) →
      ∀ b, cartesianProduct(a, a, b) → injectsInto(b, a)
  · pintro a ha
    pinduction a using ordinal_induction(d)
    · pexact ordinal_successor(k, d)[ordinalK, succ]
    · pintro a ha previous ca inf b product
      phave oa : ordinal a := and_left[ca]
      phave limit : limitOrdinal a := limitOrdinal_of_infinite_cardinal(a)[ca, inf]
      pcases ordinal_trichotomy(w, a)[ordinalW, oa] with less | equal | greater
      · pcases exists_firstPair_selector(a, b)[oa, product] with ⟨f, select, first⟩
        papply (injectsInto_of_ordinal_cover (fun i x => ∃ u v,
            u ∈ i ∧ v ∈ i ∧ orderedPair u v x))(a, b, f)[oa, select]
        · pintro r y hr value
          pexact firstStageChoice_of_firstPair(a, r, y)[oa, first(r, y)[hr, value]]
        · pintro x hx
          pcases and_left[product(x), hx] with ⟨u, v, hu, hv, pair⟩
          phave existsTop : ∃ t, t ∈ a ∧ (u ∈ t ∨ u = t) ∧ (v ∈ t ∨ v = t)
          · phave ou : ordinal u := ordinal_of_mem(a, u)[oa, hu]
            phave ov : ordinal v := ordinal_of_mem(a, v)[oa, hv]
            pcases ordinal_trichotomy(u, v)[ou, ov] with lt | eq | gt
            · pexact ⟨v, hv, or_left[lt], or_right[rfl]⟩
            · pexact ⟨v, hv, or_right[eq], or_right[rfl]⟩
            · pexact ⟨u, hu, or_right[rfl], or_left[gt]⟩
          pcases existsTop with ⟨t, ht, ut, vt⟩
          pcases successor_exists(t) with ⟨i, hi⟩
          phave ia : i ∈ a := successor_mem_of_mem_limitOrdinal(a, t, i)[limit, ht, hi]
          pexact ⟨i, ia, u, v, and_right[hi(u), ut], and_right[hi(v), vt], pair⟩
        · pintro i ia
          pcases exists_cartesianProduct(i, i) with ⟨s, slice⟩
          pexists s
          pconstructor
          · pintro x hx inSlice
            pexact and_right[slice(x), inSlice]
          · pintro contrary
            pcases smaller_square_injectsInto_below(w, i, a, s)[numbers, ca, less, ia, slice,
                previous] with ⟨j, ja, sj⟩
            pexact not_injectsInto_of_mem_cardinal(j, a)[ca, ja,
                injectsInto_trans(a, s, j)[contrary, sj]]
      · prw [← equal] at product
        prw [← equal]
        pexact cartesianProduct_omega_injectsInto(w, b)[numbers, product]
      · pexact false_elim[not_finiteOrdinal_of_infinite(a)[inf, and_left[numbers(a), greater]]]
    · pexact ha
  pexact through(k)[successor_mem_self(k, d)[succ], cardinalK, infiniteK](q)[productK]

/-- An infinite set in bijection with an ordinal is equinumerous with its square. The square
injects into the set through the initial ordinal of the set, and the diagonal gives the reverse
injection. -/
fol_theorem infinite_square_equinumerous_of_ordinal : ZF ⊢ ∀ a c,
    (∃ i, ordinal i ∧ equinumerous(i, a)) → infinite(a) → cartesianProduct(a, a, c) →
    equinumerous(c, a) := by
  pintro a c enumerated infiniteA product
  pcases exists_cardinal_equinumerous_of_ordinal(a)[enumerated] with ⟨k, card, ka⟩
  pcases exists_cartesianProduct(k, k) with ⟨q, productK⟩
  phave ak := injectsInto_of_equinumerous(a, k)[equinumerous_symm(k, a)[ka]]
  papply equinumerous_of_injectsInto(c, a)
  · phave cq := cartesianProduct_injectsInto(a, a, k, k, c, q)[product, productK, ak, ak]
    phave infiniteK := infinite_of_equinumerous(a, k)[infiniteA, equinumerous_symm(k, a)[ka]]
    phave qk := infinite_cardinal_square_injectsInto(k, q)[card, infiniteK, productK]
    phave intoA := injectsInto_of_equinumerous(k, a)[ka]
    pexact injectsInto_trans(c, q, a)[cq, injectsInto_trans(q, k, a)[qk, intoA]]
  · papply (injectsInto_of_relation (fun x p => orderedPair x x p))(a, c)
    · pintro x hx
      pcases orderedPair_exists(x, x) with ⟨p, pair⟩
      phave only : ∀ t, orderedPair x x t → t = p
      · pintro t ht
        pexact orderedPair_unique(x, x, t, p)[ht, pair]
      pexact ⟨p, and_right[product(p), ⟨x, x, hx, hx, pair⟩], pair, only⟩
    · pintro x z p hx hz px pz
      pexact and_left[orderedPair_inj(x, x, z, z, p)[px, pz]]

end ZF

end FOL

end
