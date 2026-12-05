module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Square

/-!
# Cardinal arithmetic in ZF

Sets are compared by injections: `injectsInto(a, b)` says that `a` is at most as large as `b`,
and `strictlyInjectsInto(a, b)` says that `a` is smaller than `b`. The sum of two sets is their
disjoint union, the product is the Cartesian product, and the power `b^a` is the set of
functions from `a` to `b`. No proof in this module uses the axiom of choice.

The sections treat strict comparison, sums, products, and powers in turn, and show that sums,
products, and powers preserve injections. The first section includes Cantor's theorem,
`strictlyInjectsInto_powerset`: every set is smaller than its power set. The last section uses
the fact that the square of an infinite initial ordinal `k` injects into `k`. It shows that the
sum of `k` with any set injecting into `k`, and the product of `k` with any nonempty set
injecting into `k`, are equinumerous with `k`, and that `b^k` is equinumerous with the power
set of `k` when `b` has at least two distinct members and injects into that power set.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Strict comparison
- `strictlyInjectsInto_powerset` is Cantor's theorem.
- `strictlyInjectsInto_of_mem_cardinal`: every member of a cardinal is smaller than the
  cardinal.
- `strictlyInjectsInto_of_injectsInto_left` and `strictlyInjectsInto_of_injectsInto_right`
  combine a strict comparison with an injection on either side.
-/

/-- Cantor's theorem: every set is smaller than its power set. -/
fol_theorem strictlyInjectsInto_powerset : ZF ⊢ ∀ a p, powerset a p →
    strictlyInjectsInto(a, p) := by
  pintro a p power
  phave into : injectsInto(a, p) := injectsInto_powerset(a, p)[power]
  pconstructor
  · pexact into
  · pintro back
    pexact not_equinumerous_powerset(a, p)[power, equinumerous_of_injectsInto(a, p)[into, back]]

/-- Every member of an initial ordinal is smaller than the ordinal. -/
fol_theorem strictlyInjectsInto_of_mem_cardinal : ZF ⊢ ∀ j k, cardinal(k) → j ∈ k →
    strictlyInjectsInto(j, k) := by
  pintro j k ck hj
  pconstructor
  · papply injectsInto_of_subset(j, k)
    pintro x hx
    pexact mem_of_mem_of_ordinal(k, j, x)[and_left[ck], hj, hx]
  · pexact not_injectsInto_of_mem_cardinal(j, k)[ck, hj]

/-- A set that injects into a smaller set is smaller. -/
fol_theorem strictlyInjectsInto_of_injectsInto_left : ZF ⊢ ∀ a b c, injectsInto(a, b) →
    strictlyInjectsInto(b, c) → strictlyInjectsInto(a, c) := by
  pintro a b c ab ⟨bc, notBack⟩
  pconstructor
  · pexact injectsInto_trans(a, b, c)[ab, bc]
  · pintro ca
    pexact notBack[injectsInto_trans(c, a, b)[ca, ab]]

/-- A set is smaller than every set that a larger set injects into. -/
fol_theorem strictlyInjectsInto_of_injectsInto_right : ZF ⊢ ∀ a b c, strictlyInjectsInto(a, b) →
    injectsInto(b, c) → strictlyInjectsInto(a, c) := by
  pintro a b c ⟨ab, notBack⟩ bc
  pconstructor
  · pexact injectsInto_trans(a, b, c)[ab, bc]
  · pintro ca
    pexact notBack[injectsInto_trans(b, c, a)[bc, ca]]

/-- A set is not equinumerous with a larger set. -/
fol_theorem not_equinumerous_of_strictlyInjectsInto : ZF ⊢ ∀ a b, strictlyInjectsInto(a, b) →
    ¬ equinumerous(a, b) := by
  pintro a b ⟨_, notBack⟩ same
  pexact notBack[injectsInto_of_equinumerous(b, a)[equinumerous_symm(a, b)[same]]]

/-!
## Sums
- `exists_disjointUnion` and `exists_iSum` construct the disjoint union of two sets and the
  sum of an indexed family.
- `disjointUnion_injectsInto_of_relations` builds an injection of a disjoint union from one
  injective relation on each part, when the two relations have no common value.
- `disjointUnion_injectsInto`: injections of both parts give an injection of the sums.
- `injectsInto_disjointUnion_left` and `injectsInto_disjointUnion_right`: each part injects
  into the sum.
- `disjointUnion_comm`: the sum does not depend on the order of the parts.
- `union_injectsInto_disjointUnion`: the union of two sets injects into their sum.
-/

/-- Each pair of sets has exactly one ordered pair. -/
fol_theorem orderedPair_exists_unique : ZF ⊢ ∀ x y,
    ∃ p, orderedPair x y p ∧ ∀ q, orderedPair x y q → q = p := by
  pintro x y
  pcases orderedPair_exists(x, y) with ⟨p, pair⟩
  pexists p
  pconstructor
  · pexact pair
  · pintro q other
    pexact orderedPair_unique(x, y, q, p)[other, pair]

fol_theorem exists_disjointUnion : ZF ⊢ ∀ a b, ∃ s, disjointUnion(a, b, s) := by
  pintro a b
  pcases ZF.emptySet with ⟨e, he⟩
  pcases successor_exists(e) with ⟨one, succ⟩
  pcases unorderedPair_exists(e, one) with ⟨tags, both⟩
  pcases union_exists(a, b) with ⟨u, hu⟩
  pcases exists_cartesianProduct(tags, u) with ⟨q, product⟩
  pcases (ZF.separate (fun m c =>
    (∃ x, x ∈ a ∧ orderedPair e x c) ∨ ∃ y, y ∈ b ∧ orderedPair one y c))(q) with ⟨s, hs⟩
  pexists s
  pexists e, one
  pconstructor
  · pexact he
  pconstructor
  · pexact succ
  · pintro c
    pconstructor
    · pintro hc
      pexact and_right[and_left[hs(c), hc]]
    · pintro cases
      papply hs(c)
      pconstructor
      · pcases cases with ⟨x, hx, pair⟩ | ⟨y, hy, pair⟩
        · pexact and_right[product(c), ⟨e, x, unorderedPair_mem_left(e, one, tags)[both],
              and_right[hu(x), or_left[hx]], pair⟩]
        · pexact and_right[product(c), ⟨one, y, unorderedPair_mem_right(e, one, tags)[both],
              and_right[hu(y), or_right[hy]], pair⟩]
      · pexact cases

fol_theorem exists_iSum : ZF ⊢ ∀ h d, functionOn h d → ∃ s, iSum(h, d, s) := by
  pintro h d graph
  pcases iUnion_exists(h, d)[graph] with ⟨u, hu⟩
  pcases exists_cartesianProduct(d, u) with ⟨q, product⟩
  pcases (ZF.separate (fun m c =>
    ∃ i a x, i ∈ d ∧ valueAt h i a ∧ x ∈ a ∧ orderedPair i x c))(q) with ⟨s, hs⟩
  pexists s
  pintro c
  pconstructor
  · pintro hc
    pexact and_right[and_left[hs(c), hc]]
  · pintro ⟨i, a, x, hi, value, hx, pair⟩
    papply hs(c)
    pexact ⟨and_right[product(c), ⟨i, x, hi, and_right[hu(x), ⟨i, a, hi, value, hx⟩], pair⟩],
        i, a, x, hi, value, hx, pair⟩

/-- Two injective relations on `a` and on `b` with no common value give an injection of the
disjoint union of `a` and `b`. -/
fol_theorem disjointUnion_injectsInto_of_relations (P : formula of 2) (Q : formula of 2) :
    ZF ⊢ ∀ a b s t, disjointUnion(a, b, s) →
    (∀ x, x ∈ a → ∃ v, v ∈ t ∧ P(x, v) ∧ ∀ w, P(x, w) → w = v) →
    (∀ y, y ∈ b → ∃ v, v ∈ t ∧ Q(y, v) ∧ ∀ w, Q(y, w) → w = v) →
    (∀ x z v, x ∈ a → z ∈ a → P(x, v) → P(z, v) → x = z) →
    (∀ y z v, y ∈ b → z ∈ b → Q(y, v) → Q(z, v) → y = z) →
    (∀ x y v, x ∈ a → y ∈ b → P(x, v) → ¬ Q(y, v)) → injectsInto(s, t) := by
  pintro a b s t ⟨e, one, he, succ, hs⟩ totalP totalQ injP injQ apart
  phave distinct : ¬ e = one := empty_ne_successor(e, one)[he, succ]
  papply (injectsInto_of_relation (fun u v =>
    (∃ x, x ∈ a ∧ orderedPair e x u ∧ P(x, v)) ∨
      ∃ y, y ∈ b ∧ orderedPair one y u ∧ Q(y, v)))(s, t)
  · pintro u hu
    pcases and_left[hs(u), hu] with ⟨x, hx, pair⟩ | ⟨y, hy, pair⟩
    · pcases totalP(x)[hx] with ⟨v, hv, pv, only⟩
      pexists v
      pconstructor
      · pexact hv
      pconstructor
      · pexact or_left[⟨x, hx, pair, pv⟩]
      · pintro w (⟨z, _, pairZ, pw⟩ | ⟨z, _, pairZ, _⟩)
        · prw [← and_right[orderedPair_inj(e, x, e, z, u)[pair, pairZ]]] at pw
          pexact only(w)[pw]
        · pexact false_elim[distinct[and_left[orderedPair_inj(e, x, one, z, u)[pair, pairZ]]]]
    · pcases totalQ(y)[hy] with ⟨v, hv, qv, only⟩
      pexists v
      pconstructor
      · pexact hv
      pconstructor
      · pexact or_right[⟨y, hy, pair, qv⟩]
      · pintro w (⟨z, _, pairZ, _⟩ | ⟨z, _, pairZ, qw⟩)
        · pexact false_elim[distinct[eq_symm[and_left[
              orderedPair_inj(one, y, e, z, u)[pair, pairZ]]]]]
        · prw [← and_right[orderedPair_inj(one, y, one, z, u)[pair, pairZ]]] at qw
          pexact only(w)[qw]
  · pintro u r v hu hr first second
    pcases first with ⟨x, hx, pairU, pu⟩ | ⟨y, hy, pairU, qu⟩
    · pcases second with ⟨z, hz, pairR, pr⟩ | ⟨z, hz, pairR, qr⟩
      · prw [← injP(x, z, v)[hx, hz, pu, pr]] at pairR
        pexact orderedPair_unique(e, x, u, r)[pairU, pairR]
      · pexact false_elim[apart(x, z, v)[hx, hz, pu, qr]]
    · pcases second with ⟨z, hz, pairR, pr⟩ | ⟨z, hz, pairR, qr⟩
      · pexact false_elim[apart(z, y, v)[hz, hy, pr, qu]]
      · prw [← injQ(y, z, v)[hy, hz, qu, qr]] at pairR
        pexact orderedPair_unique(one, y, u, r)[pairU, pairR]

/-- Injections of both parts give an injection of the disjoint unions. -/
fol_theorem disjointUnion_injectsInto : ZF ⊢ ∀ a b c d s t,
    disjointUnion(a, b, s) → disjointUnion(c, d, t) →
    injectsInto(a, c) → injectsInto(b, d) → injectsInto(s, t) := by
  pintro a b c d s t sum ⟨e, one, he, succ, ht⟩ ⟨f, ⟨_, fTotal⟩, fInto, fDistinct⟩
  pintro ⟨g, ⟨_, gTotal⟩, gInto, gDistinct⟩
  papply (disjointUnion_injectsInto_of_relations
    (fun x v => ∃ w, valueAt f x w ∧ orderedPair e w v)
    (fun y v => ∃ w, valueAt g y w ∧ orderedPair one w v))(a, b, s, t)[sum]
  · pintro x hx
    pcases fTotal(x)[hx] with ⟨w, fw, onlyW⟩
    pcases orderedPair_exists_unique(e, w) with ⟨v, pair, only⟩
    pexists v
    pconstructor
    · pexact and_right[ht(v), or_left[⟨w, fInto(x, w)[hx, fw], pair⟩]]
    pconstructor
    · pexact ⟨w, fw, pair⟩
    · pintro r ⟨m, fm, pairR⟩
      prw [onlyW(m)[fm]] at pairR
      pexact only(r)[pairR]
  · pintro y hy
    pcases gTotal(y)[hy] with ⟨w, gw, onlyW⟩
    pcases orderedPair_exists_unique(one, w) with ⟨v, pair, only⟩
    pexists v
    pconstructor
    · pexact and_right[ht(v), or_right[⟨w, gInto(y, w)[hy, gw], pair⟩]]
    pconstructor
    · pexact ⟨w, gw, pair⟩
    · pintro r ⟨m, gm, pairR⟩
      prw [onlyW(m)[gm]] at pairR
      pexact only(r)[pairR]
  · pintro x z v hx hz ⟨w, fw, pairW⟩ ⟨m, fm, pairM⟩
    prw [← and_right[orderedPair_inj(e, w, e, m, v)[pairW, pairM]]] at fm
    pexact fDistinct(x, z, w)[hx, hz, fw, fm]
  · pintro y z v hy hz ⟨w, gw, pairW⟩ ⟨m, gm, pairM⟩
    prw [← and_right[orderedPair_inj(one, w, one, m, v)[pairW, pairM]]] at gm
    pexact gDistinct(y, z, w)[hy, hz, gw, gm]
  · pintro x y v _ _ ⟨w, _, pairW⟩ ⟨m, _, pairM⟩
    pexact empty_ne_successor(e, one)[he, succ,
        and_left[orderedPair_inj(e, w, one, m, v)[pairW, pairM]]]

/-- The first part of a disjoint union injects into the union. -/
fol_theorem injectsInto_disjointUnion_left : ZF ⊢ ∀ a b s, disjointUnion(a, b, s) →
    injectsInto(a, s) := by
  pintro a b s ⟨e, one, _, _, hs⟩
  papply (injectsInto_of_relation (fun x v => orderedPair e x v))(a, s)
  · pintro x hx
    pcases orderedPair_exists_unique(e, x) with ⟨v, pair, only⟩
    pexact ⟨v, and_right[hs(v), or_left[⟨x, hx, pair⟩]], pair, only⟩
  · pintro x z v _ _ px pz
    pexact and_right[orderedPair_inj(e, x, e, z, v)[px, pz]]

/-- The second part of a disjoint union injects into the union. -/
fol_theorem injectsInto_disjointUnion_right : ZF ⊢ ∀ a b s, disjointUnion(a, b, s) →
    injectsInto(b, s) := by
  pintro a b s ⟨e, one, _, _, hs⟩
  papply (injectsInto_of_relation (fun y v => orderedPair one y v))(b, s)
  · pintro y hy
    pcases orderedPair_exists_unique(one, y) with ⟨v, pair, only⟩
    pexact ⟨v, and_right[hs(v), or_right[⟨y, hy, pair⟩]], pair, only⟩
  · pintro y z v _ _ py pz
    pexact and_right[orderedPair_inj(one, y, one, z, v)[py, pz]]

/-- Exchanging the two parts of a disjoint union gives an injection. -/
fol_theorem disjointUnion_swap_injectsInto : ZF ⊢ ∀ a b s t, disjointUnion(a, b, s) →
    disjointUnion(b, a, t) → injectsInto(s, t) := by
  pintro a b s t sum ⟨e, one, he, succ, ht⟩
  papply (disjointUnion_injectsInto_of_relations (fun x v => orderedPair one x v)
    (fun y v => orderedPair e y v))(a, b, s, t)[sum]
  · pintro x hx
    pcases orderedPair_exists_unique(one, x) with ⟨v, pair, only⟩
    pexact ⟨v, and_right[ht(v), or_right[⟨x, hx, pair⟩]], pair, only⟩
  · pintro y hy
    pcases orderedPair_exists_unique(e, y) with ⟨v, pair, only⟩
    pexact ⟨v, and_right[ht(v), or_left[⟨y, hy, pair⟩]], pair, only⟩
  · pintro x z v _ _ px pz
    pexact and_right[orderedPair_inj(one, x, one, z, v)[px, pz]]
  · pintro y z v _ _ py pz
    pexact and_right[orderedPair_inj(e, y, e, z, v)[py, pz]]
  · pintro x y v _ _ px py
    pexact empty_ne_successor(e, one)[he, succ,
        eq_symm[and_left[orderedPair_inj(one, x, e, y, v)[px, py]]]]

/-- The disjoint union of two sets does not depend on their order. -/
fol_theorem disjointUnion_comm : ZF ⊢ ∀ a b s t, disjointUnion(a, b, s) →
    disjointUnion(b, a, t) → equinumerous(s, t) := by
  pintro a b s t hs ht
  pexact equinumerous_of_injectsInto(s, t)[disjointUnion_swap_injectsInto(a, b, s, t)[hs, ht],
      disjointUnion_swap_injectsInto(b, a, t, s)[ht, hs]]

/-- The union of two sets injects into their disjoint union. A member of `a` goes to its copy
in the first part, and every other member goes to its copy in the second part. -/
fol_theorem union_injectsInto_disjointUnion : ZF ⊢ ∀ a b u s, union a b u →
    disjointUnion(a, b, s) → injectsInto(u, s) := by
  pintro a b u s hu ⟨e, one, he, succ, hs⟩
  phave distinct : ¬ e = one := empty_ne_successor(e, one)[he, succ]
  papply (injectsInto_of_relation (fun x v =>
    x ∈ a ∧ orderedPair e x v ∨ x ∉ a ∧ orderedPair one x v))(u, s)
  · pintro x hx
    phave cases : x ∈ a ∨ x ∉ a
    · pcontradiction
      pintro neither
      pexact and_left[neither, and_right[neither]]
    pcases cases with inside | outside
    · pcases orderedPair_exists_unique(e, x) with ⟨v, pair, only⟩
      pexists v
      pconstructor
      · pexact and_right[hs(v), or_left[⟨x, inside, pair⟩]]
      pconstructor
      · pexact or_left[⟨inside, pair⟩]
      · pintro w (⟨_, other⟩ | ⟨out, _⟩)
        · pexact only(w)[other]
        · pexact false_elim[out[inside]]
    · phave xb : x ∈ b
      · pcases and_left[hu(x), hx] with ha | hb
        · pexact false_elim[outside[ha]]
        · pexact hb
      pcases orderedPair_exists_unique(one, x) with ⟨v, pair, only⟩
      pexists v
      pconstructor
      · pexact and_right[hs(v), or_right[⟨x, xb, pair⟩]]
      pconstructor
      · pexact or_right[⟨outside, pair⟩]
      · pintro w (⟨ins, _⟩ | ⟨_, other⟩)
        · pexact false_elim[outside[ins]]
        · pexact only(w)[other]
  · pintro x z v _ _ first second
    pcases first with ⟨_, px⟩ | ⟨_, px⟩
    · pcases second with ⟨_, pz⟩ | ⟨_, pz⟩
      · pexact and_right[orderedPair_inj(e, x, e, z, v)[px, pz]]
      · pexact false_elim[distinct[and_left[orderedPair_inj(e, x, one, z, v)[px, pz]]]]
    · pcases second with ⟨_, pz⟩ | ⟨_, pz⟩
      · pexact false_elim[distinct[eq_symm[and_left[
            orderedPair_inj(one, x, e, z, v)[px, pz]]]]]
      · pexact and_right[orderedPair_inj(one, x, one, z, v)[px, pz]]

/-!
## Products
`cartesianProduct_injectsInto` shows that products respect injections.
- `cartesianProduct_comm`: the product does not depend on the order of the factors.
- `injectsInto_cartesianProduct_left`: a set injects into its product with a nonempty set.
- `disjointUnion_injectsInto_cartesianProduct`: the sum of a set with itself injects into its
  square when the set has two members.
-/

/-- Exchanging the entries of each pair gives an injection of `a × b` into `b × a`. -/
fol_theorem cartesianProduct_swap_injectsInto : ZF ⊢ ∀ a b p q, cartesianProduct(a, b, p) →
    cartesianProduct(b, a, q) → injectsInto(p, q) := by
  pintro a b p q hp hq
  papply (injectsInto_of_relation (fun u v =>
    ∃ x y, orderedPair x y u ∧ orderedPair y x v))(p, q)
  · pintro u hu
    pcases and_left[hp(u), hu] with ⟨x, y, hx, hy, pair⟩
    pcases orderedPair_exists_unique(y, x) with ⟨v, swapped, only⟩
    pexists v
    pconstructor
    · pexact and_right[hq(v), ⟨y, x, hy, hx, swapped⟩]
    pconstructor
    · pexact ⟨x, y, pair, swapped⟩
    · pintro t ⟨m, n, pairM, swappedT⟩
      pcases orderedPair_inj(x, y, m, n, u)[pair, pairM] with ⟨xm, yn⟩
      prw [← xm, ← yn] at swappedT
      pexact only(t)[swappedT]
  · pintro u r v _ _ ⟨x, y, pairU, swappedU⟩ ⟨m, n, pairR, swappedR⟩
    pcases orderedPair_inj(y, x, n, m, v)[swappedU, swappedR] with ⟨yn, xm⟩
    prw [← xm, ← yn] at pairR
    pexact orderedPair_unique(x, y, u, r)[pairU, pairR]

/-- The Cartesian product of two sets does not depend on their order. -/
fol_theorem cartesianProduct_comm : ZF ⊢ ∀ a b p q, cartesianProduct(a, b, p) →
    cartesianProduct(b, a, q) → equinumerous(p, q) := by
  pintro a b p q hp hq
  pexact equinumerous_of_injectsInto(p, q)[cartesianProduct_swap_injectsInto(a, b, p, q)[hp, hq],
      cartesianProduct_swap_injectsInto(b, a, q, p)[hq, hp]]

/-- A set injects into its product with a nonempty set. -/
fol_theorem injectsInto_cartesianProduct_left : ZF ⊢ ∀ a b p, cartesianProduct(a, b, p) →
    nonempty(b) → injectsInto(a, p) := by
  pintro a b p hp ⟨c, cb⟩
  papply (injectsInto_of_relation (fun x v => orderedPair x c v))(a, p)
  · pintro x hx
    pcases orderedPair_exists_unique(x, c) with ⟨v, pair, only⟩
    pexact ⟨v, and_right[hp(v), ⟨x, c, hx, cb, pair⟩], pair, only⟩
  · pintro x z v _ _ px pz
    pexact and_left[orderedPair_inj(x, c, z, c, v)[px, pz]]

/-- The sum of a set with itself injects into its square when the set has two members: the
two members label the two parts. -/
fol_theorem disjointUnion_injectsInto_cartesianProduct : ZF ⊢ ∀ k s q,
    disjointUnion(k, k, s) → cartesianProduct(k, k, q) →
    (∃ u v, u ∈ k ∧ v ∈ k ∧ ¬ u = v) → injectsInto(s, q) := by
  pintro k s q sum hq ⟨u, v, uk, vk, distinct⟩
  papply (disjointUnion_injectsInto_of_relations (fun x r => orderedPair u x r)
    (fun y r => orderedPair v y r))(k, k, s, q)[sum]
  · pintro x hx
    pcases orderedPair_exists_unique(u, x) with ⟨r, pair, only⟩
    pexact ⟨r, and_right[hq(r), ⟨u, x, uk, hx, pair⟩], pair, only⟩
  · pintro y hy
    pcases orderedPair_exists_unique(v, y) with ⟨r, pair, only⟩
    pexact ⟨r, and_right[hq(r), ⟨v, y, vk, hy, pair⟩], pair, only⟩
  · pintro x z r _ _ px pz
    pexact and_right[orderedPair_inj(u, x, u, z, r)[px, pz]]
  · pintro y z r _ _ py pz
    pexact and_right[orderedPair_inj(v, y, v, z, r)[py, pz]]
  · pintro x y r _ _ px py
    pexact distinct[and_left[orderedPair_inj(u, x, v, y, r)[px, py]]]

/-!
## Powers
- `exists_functionSet` constructs the set of functions from `a` to `b`.
- `functionSet_injectsInto` and `functionSet_injectsInto_of_domain`: an injection of the
  values, or of the arguments, gives an injection of the function sets.
- `injectsInto_functionSet`: the constant functions embed the set of values.
- `powerset_injectsInto_functionSet` and `functionSet_equinumerous_powerset` relate the
  subsets of `a` to the functions on `a` with two values.
- `functionSet_powerset_injectsInto`: the functions from `a` to the subsets of `b` inject
  into the subsets of `a × b`.
-/

fol_theorem exists_functionSet : ZF ⊢ ∀ a b, ∃ p, functionSet(a, b, p) := by
  pintro a b
  pcases exists_cartesianProduct(a, b) with ⟨c, product⟩
  pcases ZF.powerSet(c) with ⟨q, power⟩
  phave bound : ∀ f, functionOn f a ∧ (∀ x y, x ∈ a → valueAt f x y → y ∈ b) → f ∈ q
  · pintro f ⟨⟨pairs, _⟩, into⟩
    papply power(f)
    pintro t ht
    pcases pairs(t)[ht] with ⟨x, y, hx, pair⟩
    pexact and_right[product(t), ⟨x, y, hx,
        into(x, y)[hx, valueAt_of_orderedPair(f, x, y, t)[ht, pair]], pair⟩]
  pcases (separate_bounded_predicate (fun f =>
    functionOn f a ∧ ∀ x y, x ∈ a → valueAt f x y → y ∈ b))(q)[bound] with ⟨p, hp⟩
  pexact ⟨p, hp⟩

/-- An injection of the values gives an injection of the function sets, by composition. -/
fol_theorem functionSet_injectsInto : ZF ⊢ ∀ a b c p q, functionSet(a, b, p) →
    functionSet(a, c, q) → injectsInto(b, c) → injectsInto(p, q) := by
  pintro a b c p q hp hq ⟨g, gGraph, gInto, gDistinct⟩
  phave half : ∀ s t r, s ∈ p →
      (∀ x z, valueAt r x z ↔ (∃ y, y ∈ b ∧ valueAt s x y ∧ valueAt g y z) ∧ x ∈ a) →
      (∀ x z, valueAt r x z ↔ (∃ y, y ∈ b ∧ valueAt t x y ∧ valueAt g y z) ∧ x ∈ a) →
      ∀ i v, i ∈ a → valueAt s i v → valueAt t i v
  · pintro s t r hs specS specT i v hi value
    phave vb : v ∈ b := and_right[and_left[hp(s), hs]](i, v)[hi, value]
    pcases and_right[gGraph](v)[vb] with ⟨z, gz, _⟩
    phave atR : valueAt r i z := and_right[specS(i, z), ⟨⟨v, vb, value, gz⟩, hi⟩]
    pcases and_left[and_left[specT(i, z), atR]] with ⟨y, yb, ty, gy⟩
    prw [gDistinct(v, y, z)[vb, yb, gz, gy]]
    pexact ty
  papply (injectsInto_of_relation (fun s r => functionOn r a ∧
    ∀ x z, valueAt r x z ↔ (∃ y, y ∈ b ∧ valueAt s x y ∧ valueAt g y z) ∧ x ∈ a))(p, q)
  · pintro s hs
    pcases and_left[hp(s), hs] with ⟨sGraph, sInto⟩
    pcases functionGraph_comp(a, b, s, g)[sGraph, gGraph, sInto] with ⟨r, rGraph, spec⟩
    pexists r
    pconstructor
    · papply hq(r)
      pconstructor
      · pexact rGraph
      · pintro x z hx value
        pcases and_left[and_left[spec(x, z), value]] with ⟨y, yb, _, gy⟩
        pexact gInto(y, z)[yb, gy]
    pconstructor
    · pexact ⟨rGraph, spec⟩
    · pintro t ⟨tGraph, specT⟩
      papply graph_eq_of_agree(t, r, a)[tGraph, rGraph]
      pintro i v hi
      pconstructor
      · pintro value
        pexact and_right[spec(i, v), and_left[specT(i, v), value]]
      · pintro value
        pexact and_right[specT(i, v), and_left[spec(i, v), value]]
  · pintro s t r hs ht ⟨_, specS⟩ ⟨_, specT⟩
    papply graph_eq_of_agree(s, t, a)[and_left[and_left[hp(s), hs]],
        and_left[and_left[hp(t), ht]]]
    pintro i v hi
    pconstructor
    · pexact half(s, t, r)[hs, specS, specT](i, v)[hi]
    · pexact half(t, s, r)[ht, specT, specS](i, v)[hi]

/-- An injection of the arguments gives an injection of the function sets when the set of
values is nonempty: extend each function by a fixed value outside the image of the
injection. -/
fol_theorem functionSet_injectsInto_of_domain : ZF ⊢ ∀ a d b p q, functionSet(a, b, p) →
    functionSet(d, b, q) → injectsInto(a, d) → nonempty(b) → injectsInto(p, q) := by
  pintro a d b p q hp hq ⟨e, ⟨_, eTotal⟩, eInto, eDistinct⟩ ⟨c, cb⟩
  phave half : ∀ s t r,
      (∀ j y, valueAt r j y ↔ ((∃ x, x ∈ a ∧ valueAt e x j ∧ valueAt s x y) ∨
        (¬ ∃ x, x ∈ a ∧ valueAt e x j) ∧ y = c) ∧ j ∈ d) →
      (∀ j y, valueAt r j y ↔ ((∃ x, x ∈ a ∧ valueAt e x j ∧ valueAt t x y) ∨
        (¬ ∃ x, x ∈ a ∧ valueAt e x j) ∧ y = c) ∧ j ∈ d) →
      ∀ i v, i ∈ a → valueAt s i v → valueAt t i v
  · pintro s t r specS specT i v hi value
    pcases eTotal(i)[hi] with ⟨j, ej, _⟩
    phave jd : j ∈ d := eInto(i, j)[hi, ej]
    phave atR : valueAt r j v := and_right[specS(j, v), ⟨or_left[⟨i, hi, ej, value⟩], jd⟩]
    pcases and_left[and_left[specT(j, v), atR]] with ⟨x, hx, ex, tx⟩ | ⟨none, _⟩
    · prw [eDistinct(i, x, j)[hi, hx, ej, ex]]
      pexact tx
    · pexact false_elim[none[⟨i, hi, ej⟩]]
  papply (injectsInto_of_relation (fun s r => functionOn r d ∧
    ∀ j y, valueAt r j y ↔ ((∃ x, x ∈ a ∧ valueAt e x j ∧ valueAt s x y) ∨
      (¬ ∃ x, x ∈ a ∧ valueAt e x j) ∧ y = c) ∧ j ∈ d))(p, q)
  · pintro s hs
    pcases and_left[hp(s), hs] with ⟨⟨_, sTotal⟩, sInto⟩
    phave graph : ∃ r, functionOn r d ∧ ∀ j y, valueAt r j y ↔
        ((∃ x, x ∈ a ∧ valueAt e x j ∧ valueAt s x y) ∨
          (¬ ∃ x, x ∈ a ∧ valueAt e x j) ∧ y = c) ∧ j ∈ d
    · papply (functionGraph_exists (fun j y =>
          (∃ x, x ∈ a ∧ valueAt e x j ∧ valueAt s x y) ∨
            (¬ ∃ x, x ∈ a ∧ valueAt e x j) ∧ y = c))(d)
      pintro j hj
      phave cases : (∃ x, x ∈ a ∧ valueAt e x j) ∨ ¬ ∃ x, x ∈ a ∧ valueAt e x j
      · pcontradiction
        pintro neither
        pexact and_left[neither, and_right[neither]]
      pcases cases with ⟨x, hx, ex⟩ | none
      · pcases sTotal(x)[hx] with ⟨y, sy, onlyY⟩
        pexists y
        pconstructor
        · pexact or_left[⟨x, hx, ex, sy⟩]
        · pintro z (⟨m, hm, em, sm⟩ | ⟨none, _⟩)
          · prw [← eDistinct(x, m, j)[hx, hm, ex, em]] at sm
            pexact onlyY(z)[sm]
          · pexact false_elim[none[⟨x, hx, ex⟩]]
      · pexists c
        pconstructor
        · pexact or_right[⟨none, rfl⟩]
        · pintro z (⟨m, hm, em, _⟩ | ⟨_, eq⟩)
          · pexact false_elim[none[⟨m, hm, em⟩]]
          · pexact eq
    pcases graph with ⟨r, rGraph, spec⟩
    pexists r
    pconstructor
    · papply hq(r)
      pconstructor
      · pexact rGraph
      · pintro j y hj value
        pcases and_left[and_left[spec(j, y), value]] with ⟨x, hx, _, sx⟩ | ⟨_, eq⟩
        · pexact sInto(x, y)[hx, sx]
        · prw [eq]
          pexact cb
    pconstructor
    · pexact ⟨rGraph, spec⟩
    · pintro t ⟨tGraph, specT⟩
      papply graph_eq_of_agree(t, r, d)[tGraph, rGraph]
      pintro j y hj
      pconstructor
      · pintro value
        pexact and_right[spec(j, y), and_left[specT(j, y), value]]
      · pintro value
        pexact and_right[specT(j, y), and_left[spec(j, y), value]]
  · pintro s t r hs ht ⟨_, specS⟩ ⟨_, specT⟩
    papply graph_eq_of_agree(s, t, a)[and_left[and_left[hp(s), hs]],
        and_left[and_left[hp(t), ht]]]
    pintro i v hi
    pconstructor
    · pexact half(s, t, r)[specS, specT](i, v)[hi]
    · pexact half(t, s, r)[specT, specS](i, v)[hi]

/-- The set of values injects into the set of functions on a nonempty set: send each value to
the constant function with that value. -/
fol_theorem injectsInto_functionSet : ZF ⊢ ∀ a b p, functionSet(a, b, p) → nonempty(a) →
    injectsInto(b, p) := by
  pintro a b p hp ⟨c, ca⟩
  papply (injectsInto_of_relation (fun y s => functionOn s a ∧
    ∀ x v, valueAt s x v ↔ v = y ∧ x ∈ a))(b, p)
  · pintro y hy
    phave graph : ∃ s, functionOn s a ∧ ∀ x v, valueAt s x v ↔ v = y ∧ x ∈ a
    · papply (functionGraph_exists (fun x v => v = y))(a)
      pintro x hx
      pexists y
      pconstructor
      · prefl
      · pintro v eq
        pexact eq
    pcases graph with ⟨s, sGraph, spec⟩
    pexists s
    pconstructor
    · papply hp(s)
      pconstructor
      · pexact sGraph
      · pintro x v hx value
        prw [and_left[and_left[spec(x, v), value]]]
        pexact hy
    pconstructor
    · pexact ⟨sGraph, spec⟩
    · pintro t ⟨tGraph, specT⟩
      papply graph_eq_of_agree(t, s, a)[tGraph, sGraph]
      pintro x v hx
      pconstructor
      · pintro value
        pexact and_right[spec(x, v), and_left[specT(x, v), value]]
      · pintro value
        pexact and_right[specT(x, v), and_left[spec(x, v), value]]
  · pintro y z s hy hz ⟨_, specY⟩ ⟨_, specZ⟩
    phave value : valueAt s c y := and_right[specY(c, y), ⟨rfl, ca⟩]
    pexact and_left[and_left[specZ(c, y), value]]

/-- When the set of values has two members `u` and `v`, the subsets of `a` inject into the
functions on `a`: send a subset to the function with value `v` on the subset and `u` outside
it. -/
fol_theorem powerset_injectsInto_functionSet : ZF ⊢ ∀ a b p q, powerset a p →
    functionSet(a, b, q) → (∃ u v, u ∈ b ∧ v ∈ b ∧ ¬ u = v) → injectsInto(p, q) := by
  pintro a b p q power hq ⟨u, v, ub, vb, distinct⟩
  phave half : ∀ s t r,
      (∀ x y, valueAt r x y ↔ (x ∈ s ∧ y = v ∨ x ∉ s ∧ y = u) ∧ x ∈ a) →
      (∀ x y, valueAt r x y ↔ (x ∈ t ∧ y = v ∨ x ∉ t ∧ y = u) ∧ x ∈ a) →
      ∀ x, x ∈ a → x ∈ s → x ∈ t
  · pintro s t r specS specT x hx xs
    phave value : valueAt r x v := and_right[specS(x, v), ⟨or_left[⟨xs, rfl⟩], hx⟩]
    pcases and_left[and_left[specT(x, v), value]] with ⟨xt, _⟩ | ⟨_, eq⟩
    · pexact xt
    · pexact false_elim[distinct[eq_symm[eq]]]
  papply (injectsInto_of_relation (fun s r => functionOn r a ∧
    ∀ x y, valueAt r x y ↔ (x ∈ s ∧ y = v ∨ x ∉ s ∧ y = u) ∧ x ∈ a))(p, q)
  · pintro s hs
    phave graph : ∃ r, functionOn r a ∧
        ∀ x y, valueAt r x y ↔ (x ∈ s ∧ y = v ∨ x ∉ s ∧ y = u) ∧ x ∈ a
    · papply (functionGraph_exists (fun x y => x ∈ s ∧ y = v ∨ x ∉ s ∧ y = u))(a)
      pintro x hx
      phave cases : x ∈ s ∨ x ∉ s
      · pcontradiction
        pintro neither
        pexact and_left[neither, and_right[neither]]
      pcases cases with inside | outside
      · pexists v
        pconstructor
        · pexact or_left[⟨inside, rfl⟩]
        · pintro y (⟨_, eq⟩ | ⟨out, _⟩)
          · pexact eq
          · pexact false_elim[out[inside]]
      · pexists u
        pconstructor
        · pexact or_right[⟨outside, rfl⟩]
        · pintro y (⟨ins, _⟩ | ⟨_, eq⟩)
          · pexact false_elim[outside[ins]]
          · pexact eq
    pcases graph with ⟨r, rGraph, spec⟩
    pexists r
    pconstructor
    · papply hq(r)
      pconstructor
      · pexact rGraph
      · pintro x y hx value
        pcases and_left[and_left[spec(x, y), value]] with ⟨_, eq⟩ | ⟨_, eq⟩
        · prw [eq]
          pexact vb
        · prw [eq]
          pexact ub
    pconstructor
    · pexact ⟨rGraph, spec⟩
    · pintro t ⟨tGraph, specT⟩
      papply graph_eq_of_agree(t, r, a)[tGraph, rGraph]
      pintro x y hx
      pconstructor
      · pintro value
        pexact and_right[spec(x, y), and_left[specT(x, y), value]]
      · pintro value
        pexact and_right[specT(x, y), and_left[spec(x, y), value]]
  · pintro s t r hs ht ⟨_, specS⟩ ⟨_, specT⟩
    papply eq_of_mem_powerset(a, p, s, t)[power, hs, ht]
    pintro x hx
    pconstructor
    · pexact half(s, t, r)[specS, specT](x)[hx]
    · pexact half(t, s, r)[specT, specS](x)[hx]

/-- The functions from `a` to the ordinal two correspond to the subsets of `a`: a function is
determined by the set of arguments where its value is one. -/
fol_theorem functionSet_equinumerous_powerset : ZF ⊢ ∀ a e one two q p, empty e →
    successor e one → successor one two → functionSet(a, two, q) → powerset a p →
    equinumerous(q, p) := by
  pintro a e one two q p he succ succTwo hq power
  phave values : ∀ x, x ∈ two ↔ x = e ∨ x = one
  · pintro x
    pexact empty_successor_successor_mem(e, one, two, x)[he, succ, succTwo]
  phave distinct : ¬ e = one := empty_ne_successor(e, one)[he, succ]
  papply equinumerous_of_injectsInto(q, p)
  · phave half : ∀ s t, s ∈ q → t ∈ q →
        (∀ x, x ∈ a → valueAt s x one → valueAt t x one) →
        (∀ x, x ∈ a → valueAt t x one → valueAt s x one) →
        ∀ i v, i ∈ a → valueAt s i v → valueAt t i v
    · pintro s t hs ht forward backward i v hi value
      pcases and_left[hq(s), hs] with ⟨sGraph, sInto⟩
      pcases and_left[hq(t), ht] with ⟨⟨_, tTotal⟩, tInto⟩
      pcases and_left[values(v), sInto(i, v)[hi, value]] with ve | vo
      · pcases tTotal(i)[hi] with ⟨y, ty, _⟩
        pcases and_left[values(y), tInto(i, y)[hi, ty]] with ye | yo
        · prw [ve, ← ye]
          pexact ty
        · prw [yo] at ty
          prw [ve] at value
          pexact false_elim[distinct[valueAt_unique(s, a, i, e, one)[sGraph, hi, value,
              backward(i)[hi, ty]]]]
      · prw [vo] at value
        prw [vo]
        pexact forward(i)[hi, value]
    papply (injectsInto_powerset_of_separates (fun s x => valueAt s x one))(q, a, p)[power]
    pintro s t hs ht agree
    phave forward : ∀ x, x ∈ a → valueAt s x one → valueAt t x one
    · pintro x hx
      pexact and_left[agree(x)[hx]]
    phave backward : ∀ x, x ∈ a → valueAt t x one → valueAt s x one
    · pintro x hx
      pexact and_right[agree(x)[hx]]
    papply graph_eq_of_agree(s, t, a)[and_left[and_left[hq(s), hs]],
        and_left[and_left[hq(t), ht]]]
    pintro i v hi
    pconstructor
    · pexact half(s, t)[hs, ht, forward, backward](i, v)[hi]
    · pexact half(t, s)[ht, hs, backward, forward](i, v)[hi]
  · pexact powerset_injectsInto_functionSet(a, two, p, q)[power, hq,
        ⟨e, one, and_right[values(e), or_left[rfl]], and_right[values(one), or_right[rfl]],
          distinct⟩]

/-- A function from `a` to the subsets of `b` is determined by the set of pairs `(i, x)` with
`x` in its value at `i`, so these functions inject into the subsets of `a × b`. -/
fol_theorem functionSet_powerset_injectsInto : ZF ⊢ ∀ a b p q c r, powerset b p →
    functionSet(a, p, q) → cartesianProduct(a, b, c) → powerset c r → injectsInto(q, r) := by
  pintro a b p q c r power hq product powerC
  phave half : ∀ s t, s ∈ q → t ∈ q →
      (∀ m, m ∈ c → (∃ i x v, orderedPair i x m ∧ valueAt s i v ∧ x ∈ v) →
        ∃ i x v, orderedPair i x m ∧ valueAt t i v ∧ x ∈ v) →
      ∀ i v w x, i ∈ a → valueAt s i v → valueAt t i w → x ∈ v → x ∈ w
  · pintro s t hs ht agree i v w x hi sv tw xv
    phave vp : v ∈ p := and_right[and_left[hq(s), hs]](i, v)[hi, sv]
    phave xb : x ∈ b := and_left[power(v), vp](x)[xv]
    pcases orderedPair_exists(i, x) with ⟨m, pair⟩
    phave mc : m ∈ c := and_right[product(m), ⟨i, x, hi, xb, pair⟩]
    pcases agree(m)[mc, ⟨i, x, v, pair, sv, xv⟩] with ⟨j, y, u, pairJ, tu, yu⟩
    pcases orderedPair_inj(i, x, j, y, m)[pair, pairJ] with ⟨ij, xy⟩
    prw [← ij] at tu
    prw [← xy] at yu
    prw [valueAt_unique(t, a, i, w, u)[and_left[and_left[hq(t), ht]], hi, tw, tu]]
    pexact yu
  papply (injectsInto_powerset_of_separates (fun s m =>
    ∃ i x v, orderedPair i x m ∧ valueAt s i v ∧ x ∈ v))(q, c, r)[powerC]
  pintro s t hs ht agree
  phave forward : ∀ m, m ∈ c → (∃ i x v, orderedPair i x m ∧ valueAt s i v ∧ x ∈ v) →
      ∃ i x v, orderedPair i x m ∧ valueAt t i v ∧ x ∈ v
  · pintro m mc
    pexact and_left[agree(m)[mc]]
  phave backward : ∀ m, m ∈ c → (∃ i x v, orderedPair i x m ∧ valueAt t i v ∧ x ∈ v) →
      ∃ i x v, orderedPair i x m ∧ valueAt s i v ∧ x ∈ v
  · pintro m mc
    pexact and_right[agree(m)[mc]]
  pcases and_left[hq(s), hs] with ⟨sGraph, sInto⟩
  pcases and_left[hq(t), ht] with ⟨tGraph, tInto⟩
  phave same : ∀ i v w, i ∈ a → valueAt s i v → valueAt t i w → v = w
  · pintro i v w hi sv tw
    papply eq_of_mem_powerset(b, p, v, w)[power, sInto(i, v)[hi, sv], tInto(i, w)[hi, tw]]
    pintro x _
    pconstructor
    · pexact half(s, t)[hs, ht, forward](i, v, w, x)[hi, sv, tw]
    · pexact half(t, s)[ht, hs, backward](i, w, v, x)[hi, tw, sv]
  papply graph_eq_of_agree(s, t, a)[sGraph, tGraph]
  pintro i v hi
  pconstructor
  · pintro sv
    pcases and_right[tGraph](i)[hi] with ⟨w, tw, _⟩
    prw [same(i, v, w)[hi, sv, tw]]
    pexact tw
  · pintro tv
    pcases and_right[sGraph](i)[hi] with ⟨w, sw, _⟩
    prw [← same(i, w, v)[hi, sw, tv]]
    pexact sw

/-!
## Sums, products, and powers of an infinite cardinal
Each theorem rests on `infinite_cardinal_square_injectsInto`: the square of an infinite
initial ordinal `k` injects into `k`.
- `cartesianProduct_equinumerous_of_infinite_cardinal`: `k × a` is equinumerous with `k` for
  a nonempty set `a` that injects into `k`.
- `disjointUnion_equinumerous_of_infinite_cardinal`: `k + a` is equinumerous with `k` for a
  set `a` that injects into `k`.
- `union_injectsInto_of_infinite_cardinal`: the union of two sets that inject into `k`
  injects into `k`.
- `functionSet_equinumerous_powerset_of_infinite_cardinal`: `b^k` is equinumerous with the
  power set of `k` when `b` has two members and injects into that power set.
- `exists_infinite_cardinal_mem_of_mem`: an infinite cardinal `l` below `k` and a member `a`
  of `k` both inject into one infinite cardinal below `k`.
-/

/-- An infinite ordinal has two different members, the first two finite ordinals. -/
fol_theorem exists_ne_mem_of_infinite_ordinal : ZF ⊢ ∀ k, ordinal k → infinite(k) →
    ∃ u v, u ∈ k ∧ v ∈ k ∧ ¬ u = v := by
  pintro k ok inf
  pcases exists_omega with ⟨w, hw⟩
  phave sub : subset w k := omega_subset_of_infinite_ordinal(w, k)[hw, ok, inf]
  pcases ZF.emptySet with ⟨e, he⟩
  pcases finiteOrdinal_empty_successor_exists(e)[he] with ⟨one, succ, _, finite⟩
  pexact ⟨e, one, sub(e)[and_right[hw(e), finiteOrdinal_empty(e)[he]]],
      sub(one)[and_right[hw(one), finite]], empty_ne_successor(e, one)[he, succ]⟩

/-- The product of an infinite cardinal `k` with a nonempty set that injects into `k` is
equinumerous with `k`. -/
fol_theorem cartesianProduct_equinumerous_of_infinite_cardinal : ZF ⊢ ∀ k a p, cardinal(k) →
    infinite(k) → nonempty(a) → injectsInto(a, k) → cartesianProduct(k, a, p) →
    equinumerous(p, k) := by
  pintro k a p ck inf inhabited aInto product
  pcases exists_cartesianProduct(k, k) with ⟨q, square⟩
  phave kk : injectsInto(k, k) := injectsInto_of_equinumerous(k, k)[equinumerous_refl(k)]
  papply equinumerous_of_injectsInto(p, k)
  · pexact injectsInto_trans(p, q, k)[
        cartesianProduct_injectsInto(k, a, k, k, p, q)[product, square, kk, aInto],
        infinite_cardinal_square_injectsInto(k, q)[ck, inf, square]]
  · pexact injectsInto_cartesianProduct_left(k, a, p)[product, inhabited]

/-- The sum of an infinite cardinal with itself injects into the cardinal. -/
fol_theorem disjointUnion_self_injectsInto_of_infinite_cardinal : ZF ⊢ ∀ k t, cardinal(k) →
    infinite(k) → disjointUnion(k, k, t) → injectsInto(t, k) := by
  pintro k t ck inf double
  pcases exists_cartesianProduct(k, k) with ⟨q, square⟩
  pexact injectsInto_trans(t, q, k)[
      disjointUnion_injectsInto_cartesianProduct(k, t, q)[double, square,
        exists_ne_mem_of_infinite_ordinal(k)[and_left[ck], inf]],
      infinite_cardinal_square_injectsInto(k, q)[ck, inf, square]]

/-- The sum of an infinite cardinal `k` with a set that injects into `k` is equinumerous
with `k`. -/
fol_theorem disjointUnion_equinumerous_of_infinite_cardinal : ZF ⊢ ∀ k a s, cardinal(k) →
    infinite(k) → injectsInto(a, k) → disjointUnion(k, a, s) → equinumerous(s, k) := by
  pintro k a s ck inf aInto sum
  pcases exists_disjointUnion(k, k) with ⟨t, double⟩
  phave kk : injectsInto(k, k) := injectsInto_of_equinumerous(k, k)[equinumerous_refl(k)]
  papply equinumerous_of_injectsInto(s, k)
  · pexact injectsInto_trans(s, t, k)[
        disjointUnion_injectsInto(k, a, k, k, s, t)[sum, double, kk, aInto],
        disjointUnion_self_injectsInto_of_infinite_cardinal(k, t)[ck, inf, double]]
  · pexact injectsInto_disjointUnion_left(k, a, s)[sum]

/-- The union of two sets that inject into an infinite cardinal injects into the cardinal. -/
fol_theorem union_injectsInto_of_infinite_cardinal : ZF ⊢ ∀ k a b u, cardinal(k) →
    infinite(k) → injectsInto(a, k) → injectsInto(b, k) → union a b u → injectsInto(u, k) := by
  pintro k a b u ck inf aInto bInto hu
  pcases exists_disjointUnion(a, b) with ⟨s, sum⟩
  pcases exists_disjointUnion(k, k) with ⟨t, double⟩
  pexact injectsInto_trans(u, s, k)[union_injectsInto_disjointUnion(a, b, u, s)[hu, sum],
      injectsInto_trans(s, t, k)[
        disjointUnion_injectsInto(a, b, k, k, s, t)[sum, double, aInto, bInto],
        disjointUnion_self_injectsInto_of_infinite_cardinal(k, t)[ck, inf, double]]]

/-- For an infinite cardinal `k` with power set `p`, the functions from `k` to a set `b`
correspond to the subsets of `k` when `b` has two members and injects into `p`. The functions
from `k` to `p` inject into the subsets of `k × k`, and `k × k` is equinumerous with `k`. -/
fol_theorem functionSet_equinumerous_powerset_of_infinite_cardinal : ZF ⊢ ∀ k b p f,
    cardinal(k) → infinite(k) → powerset k p → injectsInto(b, p) →
    (∃ u v, u ∈ b ∧ v ∈ b ∧ ¬ u = v) → functionSet(k, b, f) → equinumerous(f, p) := by
  pintro k b p f ck inf power bInto two hf
  pcases exists_functionSet(k, p) with ⟨g, hg⟩
  pcases exists_cartesianProduct(k, k) with ⟨q, square⟩
  pcases ZF.powerSet(q) with ⟨r, powerQ⟩
  phave qk : equinumerous(q, k) := infinite_square_equinumerous_of_ordinal(k, q)[
      ⟨k, and_left[ck], equinumerous_refl(k)⟩, inf, square]
  papply equinumerous_of_injectsInto(f, p)
  · pexact injectsInto_trans(f, g, p)[functionSet_injectsInto(k, b, p, f, g)[hf, hg, bInto],
        injectsInto_trans(g, r, p)[
          functionSet_powerset_injectsInto(k, k, p, g, q, r)[power, hg, square, powerQ],
          injectsInto_of_equinumerous(r, p)[equinumerous_powerset(q, k, r, p)[qk, powerQ,
            power]]]]
  · pexact powerset_injectsInto_functionSet(k, b, p, f)[power, hf, two]

/-- Let `l` be an infinite cardinal below the cardinal `k`, and let `a` be a member of `k`.
Then `a` and `l` inject into one infinite cardinal `m` below `k`: the larger of `l` and the
cardinal of `a`. -/
fol_theorem exists_infinite_cardinal_mem_of_mem : ZF ⊢ ∀ k l a, cardinal(k) → cardinal(l) →
    infinite(l) → l ∈ k → a ∈ k →
    ∃ m, cardinal(m) ∧ infinite(m) ∧ m ∈ k ∧ injectsInto(a, m) ∧ injectsInto(l, m) := by
  pintro k l a ck cl infL lk ak
  phave ok : ordinal k := and_left[ck]
  phave oa : ordinal a := ordinal_of_mem(k, a)[ok, ak]
  pcases exists_cardinal_equinumerous_of_ordinal(a)[⟨a, oa, equinumerous_refl(a)⟩]
      with ⟨j, cj, ja⟩
  phave oj : ordinal j := and_left[cj]
  phave aj : injectsInto(a, j) := injectsInto_of_equinumerous(a, j)[equinumerous_symm(j, a)[ja]]
  pcases ordinal_trichotomy(l, j)[and_left[cl], oj] with lt | rest
  · phave jk : j ∈ k
    · pcases ordinal_trichotomy(j, k)[oj, ok] with below | notBelow
      · pexact below
      · pexfalso
        papply not_injectsInto_of_mem_cardinal(a, k)[ck, ak]
        papply injectsInto_trans(k, j, a)
        · pcases notBelow with eq | gt
          · prw [eq]
            pexact injectsInto_of_equinumerous(k, k)[equinumerous_refl(k)]
          · papply injectsInto_of_subset(k, j)
            pintro x hx
            pexact mem_of_mem_of_ordinal(j, k, x)[oj, gt, hx]
        · pexact injectsInto_of_equinumerous(j, a)[ja]
    pcases exists_omega with ⟨w, hw⟩
    phave infJ : infinite(j)
    · papply infinite_of_omega_subset(w, j)[hw]
      pintro n hn
      pexact mem_of_mem_of_ordinal(j, l, n)[oj, lt,
          omega_subset_of_infinite_ordinal(w, l)[hw, and_left[cl], infL](n)[hn]]
    phave lj : injectsInto(l, j)
    · papply injectsInto_of_subset(l, j)
      pintro x hx
      pexact mem_of_mem_of_ordinal(j, l, x)[oj, lt, hx]
    pexact ⟨j, cj, infJ, jk, aj, lj⟩
  · phave jl : injectsInto(j, l)
    · pcases rest with eq | gt
      · prw [eq]
        pexact injectsInto_of_equinumerous(j, j)[equinumerous_refl(j)]
      · papply injectsInto_of_subset(j, l)
        pintro x hx
        pexact mem_of_mem_of_ordinal(l, j, x)[and_left[cl], gt, hx]
    pexact ⟨l, cl, infL, lk, injectsInto_trans(a, j, l)[aj, jl],
        injectsInto_of_equinumerous(l, l)[equinumerous_refl(l)]⟩

end ZF

end FOL

end
