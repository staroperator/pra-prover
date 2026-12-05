module

public import PRAProver.Library.FOL.SetTheory.Defs.Ordinal
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Basic

/-!
# Ordinals, transfinite induction, and the first infinite ordinal

This module develops the theory of ordinals in ZF: successor operations, membership and
transfinite induction, trichotomy and least-element principles, and the construction of ω as
the least nonzero limit ordinal. The main results are the induction principles, such as
`ZF.ordinal_induction` for ordinals and `ZF.finiteOrdinal_induction` for finite ordinals, and
`ZF.exists_omega`, which gives the set ω of all finite ordinals.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## The first finite ordinals -/

fol_theorem successor_mem_self : ZF ⊢ ∀ a b, successor a b → a ∈ b := by
  pintro a b hab
  pexact and_right[hab(a), or_right[rfl]]

fol_theorem successor_exists : ZF ⊢ ∀ a, ∃ b, successor a b := by
  pintro a
  pcases ZF.pairing(a, a) with ⟨s, hs⟩
  pcases ZF.pairing(a, s) with ⟨p, hp⟩
  pcases ZF.unionSet(p) with ⟨b, hb⟩
  pexists b
  pintro x
  pconstructor
  · pintro hxb
    pcases and_left[hb(x), hxb] with ⟨q, hqp, hxq⟩
    pcases and_left[hp(q), hqp] with hqa | hqs
    · prw [hqa] at hxq
      pexact or_left[hxq]
    · prw [hqs] at hxq
      pright
      pcases and_left[hs(x), hxq] with hxa | hxa
      all_goals pexact hxa
  · pintro (hxa | hxa)
    · pexact and_right[hb(x), ⟨a, and_right[hp(a), or_left[rfl]], hxa⟩]
    · pexact and_right[hb(x), ⟨s, and_right[hp(s), or_right[rfl]], and_right[hs(x), or_left[hxa]]⟩]

fol_theorem empty_successor_mem : ZF ⊢
    ∀ e one x, empty e → successor e one → (x ∈ one ↔ x = e) := by
  pintro e one x he hone
  pconstructor
  · pintro hx
    pcases and_left[hone(x), hx] with hxe | hxe
    · pexact false_elim[he(x)[hxe]]
    · pexact hxe
  · pintro hxe
    pexact and_right[hone(x), or_right[hxe]]

fol_theorem empty_ne_successor : ZF ⊢
    ∀ e one, empty e → successor e one → ¬ e = one := by
  pintro e one he hone heq
  papply he(one)
  psubst heq
  pexact and_right[hone(one), or_right[eq_symm[heq]]]

fol_theorem empty_successor_successor_mem : ZF ⊢
    ∀ e one two x, empty e → successor e one → successor one two →
    (x ∈ two ↔ x = e ∨ x = one) := by
  pintro e one two x he hone htwo
  pconstructor
  · pintro hx
    pcases and_left[htwo(x), hx] with hx | hx
    · pexact or_left[and_left[empty_successor_mem(e, one, x)[he, hone], hx]]
    · pexact or_right[hx]
  · pintro (hx | hx)
    · pexact and_right[htwo(x), or_left[and_right[empty_successor_mem(e, one, x)[he, hone], hx]]]
    · pexact and_right[htwo(x), or_right[hx]]

fol_theorem ordinal_empty : ZF ⊢ ∀ e, empty e → ordinal e := by
  pintro e he
  pconstructor
  · pintro x y hx hy
    pexact false_elim[he(x)[hx]]
  · pintro x hx
    pexact false_elim[he(x)[hx]]

fol_theorem ordinal_successor : ZF ⊢ ∀ a b, ordinal a → successor a b → ordinal b := by
  pintro a b ⟨htrans, helems⟩ hs
  pconstructor
  · pintro x y hx hy
    pcases and_left[hs(x), hx] with hxa | hxa
    · pexact and_right[hs(y), or_left[htrans(x, y)[hxa, hy]]]
    · prw [hxa] at hy
      pexact and_right[hs(y), or_left[hy]]
  · pintro x hx
    pcases and_left[hs(x), hx] with hxa | hxa
    · pexact helems(x)[hxa]
    · psubst hxa
      pexact htrans

fol_theorem finiteOrdinal_empty : ZF ⊢ ∀ e, empty e → finiteOrdinal e := by
  pintro e he
  pconstructor
  · pexact ordinal_empty(e)[he]
  · pintro k (hk | hk)
    · pexact false_elim[he(k)[hk]]
    · psubst hk
      pexact or_left[he]

fol_theorem finiteOrdinal_successor : ZF ⊢
    ∀ a b, finiteOrdinal a → successor a b → finiteOrdinal b := by
  pintro a b ⟨ha, hfinite⟩ hs
  pconstructor
  · pexact ordinal_successor(a, b)[ha, hs]
  · pintro k (hk | hk)
    · pexact hfinite(k)[and_left[hs(k), hk]]
    · psubst hk
      pexact or_right[⟨a, hs⟩]

fol_theorem finiteOrdinal_empty_successor_exists : ZF ⊢
    ∀ e, empty e → ∃ one, successor e one ∧ e ∈ one ∧ finiteOrdinal one := by
  pintro e he
  pcases successor_exists(e) with ⟨one, hone⟩
  pexact ⟨one, hone, successor_mem_self(e, one)[hone],
      finiteOrdinal_successor(e, one)[finiteOrdinal_empty(e)[he], hone]⟩

fol_theorem empty_not_limitOrdinal : ZF ⊢ ∀ e, empty e → ¬ limitOrdinal e := by
  pintro e he ⟨_, ⟨x, hx⟩, _⟩
  pexact he(x)[hx]

fol_theorem successor_not_limitOrdinal : ZF ⊢
    ∀ a b, successor a b → ¬ limitOrdinal b := by
  pintro a b hs ⟨_, _, hn⟩
  pexact hn[⟨a, hs⟩]

fol_theorem empty_not_successor : ZF ⊢ ∀ e a, empty e → ¬ successor a e := by
  pintro e a he hs
  pexact he(a)[successor_mem_self(a, e)[hs]]

/-! ## Uniqueness of successors and predecessors -/

fol_theorem mem_asymm : ZF ⊢ ∀ a b, a ∈ b → b ∉ a := by
  pintro a b hab hba
  pcases ZF.pairing(a, b) with ⟨p, pair⟩
  phave ha : a ∈ p := and_right[pair(a), or_left[rfl]]
  phave hb : b ∈ p := and_right[pair(b), or_right[rfl]]
  pcases ZF.foundation(p)[⟨a, ha⟩] with ⟨x, hx, disjoint⟩
  pcases and_left[pair(x), hx] with eq | eq
  · prw [← eq] at hba
    pexact disjoint(b)[hba, hb]
  · prw [← eq] at hab
    pexact disjoint(a)[hab, ha]

fol_theorem not_mem_self : ZF ⊢ ∀ a, a ∉ a := by
  pintro a ha
  pexact mem_asymm(a, a)[ha, ha]

fol_theorem successor_unique : ZF ⊢ ∀ a b c, successor a b → successor a c → b = c := by
  pintro a b c hb hc
  papply ZF.extensionality(b, c)
  pintro x
  pconstructor
  · pintro hx
    pexact and_right[hc(x), and_left[hb(x), hx]]
  · pintro hx
    pexact and_right[hb(x), and_left[hc(x), hx]]

fol_theorem successor_inj : ZF ⊢ ∀ a b d, successor a d → successor b d → a = b := by
  pintro a b d ha hb
  pcases and_left[hb(a), successor_mem_self(a, d)[ha]] with hab | eq
  · pcases and_left[ha(b), successor_mem_self(b, d)[hb]] with hba | eq
    · pexact false_elim[mem_asymm(a, b)[hab, hba]]
    · pexact eq_symm[eq]
  · pexact eq

/-! ## Ordinal bounds -/

fol_theorem ordinal_sUnion : ZF ⊢ ∀ s d, (∀ t, t ∈ s → ordinal t) →
    sUnion s d → ordinal d := by
  pintro s d ord union
  pconstructor
  · pintro x y hx hy
    pcases and_left[union(x), hx] with ⟨t, ht, hxt⟩
    pcases ord(t)[ht] with ⟨trans, _⟩
    pexact and_right[union(y), ⟨t, ht, trans(x, y)[hxt, hy]⟩]
  · pintro x hx
    pcases and_left[union(x), hx] with ⟨t, ht, hxt⟩
    pcases ord(t)[ht] with ⟨_, members⟩
    pexact members(x)[hxt]

fol_theorem ordinals_common_bound : ZF ⊢ ∀ a b, ordinal a → ordinal b →
    ∃ d, ordinal d ∧ a ∈ d ∧ b ∈ d := by
  pintro a b oa ob
  pcases successor_exists(a) with ⟨f, sf⟩
  pcases successor_exists(b) with ⟨g, sg⟩
  pcases ZF.pairing(f, g) with ⟨s, pair⟩
  pcases ZF.unionSet(s) with ⟨d, union⟩
  pexists d
  pconstructor
  · papply ordinal_sUnion(s, d)
    · pintro t ht
      pcases and_left[pair(t), ht] with eq | eq
      · psubst eq
        pexact ordinal_successor(a, f)[oa, sf]
      · psubst eq
        pexact ordinal_successor(b, g)[ob, sg]
    · pexact union
  · pconstructor
    · pexact and_right[union(a), ⟨f, and_right[pair(f), or_left[rfl]], successor_mem_self(a,
          f)[sf]⟩]
    · pexact and_right[union(b), ⟨g, and_right[pair(g), or_right[rfl]], successor_mem_self(b,
          g)[sg]⟩]

end ZF

end FOL

/-!
## Membership induction in ZF
`ZF.mem_induction_on` derives induction on the members of a set from separation and foundation.
An ordinal contains every predecessor of each of its members. Thus membership induction on
the ordinal gives `ZF.ordinal_induction`, with an induction hypothesis for every earlier index.
-/

namespace FOL

/-! ## Membership induction on a set -/

/-- To prove a property of every element of `d`, prove it for each element `x` assuming it
holds for every member of `x` that also belongs to `d`. -/
fol_theorem ZF.mem_induction_on (P : formula of 1) : ZF ⊢
    ∀ d, (∀ x, x ∈ d → (∀ y, y ∈ x → y ∈ d → P(y)) → P(x)) →
      ∀ x, x ∈ d → P(x) := by
  pintro d step x hxd
  pcontradiction
  pintro notPx
  pcases (ZF.separate (fun a u => ¬ P(u)))(d) with ⟨s, hs⟩
  phave inhabited : ∃ u, u ∈ s := ⟨x, and_right[hs(x), ⟨hxd, notPx⟩]⟩
  pcases ZF.foundation(s)[inhabited] with ⟨u, hus, hu⟩
  pcases and_left[hs(u), hus] with ⟨hud, notPu⟩
  papply notPu
  papply step(u)[hud]
  pintro y hyu hyd
  pcontradiction
  pintro notPy
  pexact hu(y)[hyu, and_right[hs(y), ⟨hyd, notPy⟩]]

/-! ## Induction below an ordinal -/

namespace ZF

open SetTheory

fol_theorem mem_of_mem_of_ordinal : ZF ⊢ ∀ d i j, ordinal d → i ∈ d → j ∈ i → j ∈ d := by
  pintro d i j ⟨trans, _⟩ hi hj
  pexact trans(i, j)[hi, hj]

fol_theorem ordinal_of_mem : ZF ⊢ ∀ d i, ordinal d → i ∈ d → ordinal i := by
  pintro d i ⟨trans, members⟩ hi
  pconstructor
  · pexact members(i)[hi]
  · pintro j hj
    pexact members(j)[trans(i, j)[hi, hj]]

/-- A property follows throughout d if it follows at each member of d from all earlier cases. -/
fol_theorem ordinal_induction (P : formula of 1) : ZF ⊢ ∀ d, ordinal d →
    (∀ i, i ∈ d → (∀ j, j ∈ i → P(j)) → P(i)) → ∀ i, i ∈ d → P(i) := by
  pintro d hd step i hi
  pinduction i using mem_induction_on(d)
  · pintro i hi previous
    papply step(i)[hi]
    pintro j hj
    pexact previous(j)[hj, mem_of_mem_of_ordinal(d, i, j)[hd, hi, hj]]
  · pexact hi

end ZF

end FOL

/-!
## Induction over ordinals and finite ordinals
- `ZF.ordinal_induction_cases` gives transfinite induction with separate hypotheses for
  zero, successors, and nonzero limits.
- `ZF.finiteOrdinal_induction` gives natural number induction for a formula of set theory.
- `ZF.zero_mem_finite_successor` and `ZF.successor_mem_finite_successor` give indices
  in the successor of a finite ordinal.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Transfinite induction by cases -/

fol_theorem ordinal_induction_cases (P : formula of 1) : ZF ⊢
    (∀ e, empty e → P(e)) →
    (∀ j i, ordinal j → successor j i → P(j) → P(i)) →
    (∀ i, limitOrdinal i → (∀ j, j ∈ i → P(j)) → P(i)) → ∀ i, ordinal i → P(i) := by
  pintro zero next limit alpha oa
  pcases successor_exists(alpha) with ⟨d, succ⟩
  phave od : ordinal d := ordinal_successor(alpha, d)[oa, succ]
  phave through : ∀ i, i ∈ d → P(i)
  · pintro i hi
    pinduction i using ordinal_induction(d)
    · pexact od
    · pintro i hi before
      phave oi : ordinal i := ordinal_of_mem(d, i)[od, hi]
      pcontradiction
      pintro denied
      phave inhabited : ∃ j, j ∈ i
      · pcontradiction
        pintro none
        papply denied
        papply zero(i)
        pintro j hj
        pexact none[⟨j, hj⟩]
      phave noPred : ¬ ∃ j, successor j i
      · pintro ⟨j, step⟩
        phave hj : j ∈ i := successor_mem_self(j, i)[step]
        pexact denied[next(j, i)[ordinal_of_mem(i, j)[oi, hj], step, before(j)[hj]]]
      pexact denied[limit(i)[⟨oi, inhabited, noPred⟩, before]]
    · pexact hi
  pexact through(alpha)[successor_mem_self(alpha, d)[succ]]

/-! ## Induction on finite ordinals -/

fol_theorem finiteOrdinal_of_mem : ZF ⊢
    ∀ n i, finiteOrdinal n → i ∈ n → finiteOrdinal i := by
  pintro n i ⟨ord, finite⟩ hi
  pconstructor
  · pexact ordinal_of_mem(n, i)[ord, hi]
  · pintro k (old | eq)
    · pexact finite(k)[or_left[mem_of_mem_of_ordinal(n, i, k)[ord, hi, old]]]
    · psubst eq
      pexact finite(i)[or_left[hi]]

fol_theorem finiteOrdinal_induction (P : formula of 1) : ZF ⊢
    (∀ z, empty z → P(z)) →
    (∀ j k, finiteOrdinal j → successor j k → P(j) → P(k)) →
    ∀ n, finiteOrdinal n → P(n) := by
  pintro base step n hn
  phave along : ∀ k, ordinal k → finiteOrdinal k → P(k)
  · pintro k ok
    pinduction k using ordinal_induction_cases
    · pintro z hz unused
      pexact base(z)[hz]
    · pintro j k oj succ previous finite
      phave fj := finiteOrdinal_of_mem(k, j)[finite, successor_mem_self(j, k)[succ]]
      pexact step(j, k)[fj, succ, previous[fj]]
    · pintro k ⟨_, ⟨t, ht⟩, noPred⟩ previous ⟨_, cases⟩
      pcases cases(k)[or_right[rfl]] with empty | pred
      · pexact false_elim[empty(t)[ht]]
      · pexact false_elim[noPred[pred]]
    · pexact ok
  pexact along(n)[and_left[hn], hn]

/-! ## Members of a finite successor -/

fol_theorem zero_mem_finite_successor : ZF ⊢ ∀ m n z, finiteOrdinal m →
    successor m n → empty z → z ∈ n := by
  pintro m n z finite succ empty
  phave below : ∀ k, finiteOrdinal k → z ∈ k ∨ z = k
  · pintro k fk
    pinduction k using finiteOrdinal_induction
    · pintro k hk
      pright
      papply ZF.extensionality(z, k)
      pintro v
      pconstructor
      · pintro hv
        pexact false_elim[empty(v)[hv]]
      · pintro hv
        pexact false_elim[hk(v)[hv]]
    · pintro j k finiteJ next old
      pexact or_left[and_right[next(z), old]]
    · pexact fk
  pexact and_right[succ(z), below(m)[finite]]

fol_theorem successor_mem_finite_successor : ZF ⊢ ∀ m n j k, finiteOrdinal m →
    successor m n → j ∈ m → successor j k → k ∈ n := by
  pintro m n j k finite succ hj next
  phave below : ∀ d, finiteOrdinal d → j ∈ d → k ∈ d ∨ k = d
  · pintro d fd
    pinduction d using finiteOrdinal_induction
    · pintro z empty h
      pexact false_elim[empty(j)[h]]
    · pintro i d finiteI step ih h
      pcases and_left[step(j), h] with old | eq
      · pexact or_left[and_right[step(k), ih[old]]]
      · pright
        papply successor_unique(j, k, d)[next]
        psubst eq
        pexact step
    · pexact fd
  pexact and_right[succ(k), below(m)[finite, hj]]

end ZF

end FOL

/-!
## Ordinal comparison and least ordinals
- `ZF.ordinal_trichotomy` and `ZF.exists_least_ordinal` prove linearity of the membership order
  on ordinals and existence of a least ordinal satisfying an inhabited property.
- `ZF.exists_limitOrdinal_cofinal` constructs a limit ordinal that contains every member of a
  nonempty set of ordinals with no largest member, and in which that set is cofinal.
-/

namespace FOL

namespace ZF

open SetTheory

/-- Two ordinals are equal or one is a member of the other. -/
fol_theorem ordinal_trichotomy : ZF ⊢ ∀ a b, ordinal a → ordinal b →
    a ∈ b ∨ a = b ∨ b ∈ a := by
  pintro a b oa ob
  pcases ordinals_common_bound(a, b)[oa, ob] with ⟨d, od, ha, hb⟩
  phave compare : ∀ i, i ∈ d → ∀ j, j ∈ d → i ∈ j ∨ i = j ∨ j ∈ i
  · pintro i hi
    pinduction i using ordinal_induction(d)
    · pexact od
    · pintro i hi beforeI j hj
      pinduction j using ordinal_induction(d)
      · pexact od
      · pintro j hj beforeJ
        phave oi : ordinal i := ordinal_of_mem(d, i)[od, hi]
        phave oj : ordinal j := ordinal_of_mem(d, j)[od, hj]
        pcontradiction
        pintro denied
        papply denied
        pright
        pleft
        papply ZF.extensionality(i, j)
        pintro x
        pconstructor
        · pintro hx
          pcases beforeI(x)[hx](j)[hj] with hxj | rest
          · pexact hxj
          · pcases rest with eq | hjx
            · prw [eq] at hx
              pexact false_elim[denied[or_right[or_right[hx]]]]
            · phave hji := mem_of_mem_of_ordinal(i, x, j)[oi, hx, hjx]
              pexact false_elim[denied[or_right[or_right[hji]]]]
        · pintro hx
          pcases beforeJ(x)[hx] with hix | eq | hxi
          · pexact false_elim[denied[or_left[mem_of_mem_of_ordinal(j, x, i)[oj, hx, hix]]]]
          · prw [← eq] at hx
            pexact false_elim[denied[or_left[hx]]]
          · pexact hxi
      · pexact hj
    · pexact hi
  pexact compare(a)[ha](b)[hb]

fol_theorem ordinal_eq_or_mem_of_subset : ZF ⊢ ∀ w d, ordinal w → ordinal d →
    subset w d → w = d ∨ w ∈ d := by
  pintro w d ow od sub
  pcases ordinal_trichotomy(w, d)[ow, od] with mem | eq | mem
  · pexact or_right[mem]
  · pexact or_left[eq]
  · pexact false_elim[not_mem_self(d)[sub(d)[mem]]]

fol_theorem leastOrdinal_unique (P : formula of 1) : ZF ⊢ ∀ i j,
    (leastOrdinal P)(i) → (leastOrdinal P)(j) → i = j := by
  pintro i j ⟨oi, pi, beforeI⟩ ⟨oj, pj, beforeJ⟩
  pcases ordinal_trichotomy(i, j)[oi, oj] with lt | eq | gt
  · pexact false_elim[beforeJ(i)[lt, pi]]
  · pexact eq
  · pexact false_elim[beforeI(j)[gt, pj]]

/-- An inhabited class of ordinals defined by Q has a least member. Separation below the
successor of one witness gives a set to which Foundation applies. -/
fol_theorem exists_least_ordinal (Q : formula of 1) : ZF ⊢
    (∃ k, ordinal k ∧ Q(k)) →
    ∃ i, ordinal i ∧ Q(i) ∧ ∀ j, j ∈ i → ¬ Q(j) := by
  pintro ⟨k, ok, hk⟩
  pcases successor_exists(k) with ⟨d, hd⟩
  phave od : ordinal d := ordinal_successor(k, d)[ok, hd]
  pcases (separate (fun domain i => Q(i)))(d) with ⟨s, hs⟩
  phave inhabited : ∃ i, i ∈ s := ⟨k, and_right[hs(k), ⟨successor_mem_self(k, d)[hd], hk⟩]⟩
  pcases ZF.foundation(s)[inhabited] with ⟨i, hi, earlier⟩
  pcases and_left[hs(i), hi] with ⟨hid, qi⟩
  phave minimal : ∀ j, j ∈ i → ¬ Q(j)
  · pintro j hji qj
    phave hjd := mem_of_mem_of_ordinal(d, i, j)[od, hid, hji]
    pexact earlier(j)[hji, and_right[hs(j), ⟨hjd, qj⟩]]
  pexact ⟨i, ordinal_of_mem(d, i)[od, hid], qi, minimal⟩

/-- For each parameter admitting an ordinal witness, some witness lies below one common bound. -/
fol_theorem exists_ordinal_bounding_witnesses (P : formula of 2) : ZF ⊢ ∀ a,
    ∃ d, ordinal d ∧ ∀ x, x ∈ a → (∃ i, ordinal i ∧ P(x, i)) →
      ∃ i, i ∈ d ∧ P(x, i) := by
  pintro a
  pcases (separate (fun s x => ∃ i, ordinal i ∧ P(x, i)))(a) with ⟨s, domain⟩
  phave image : ∃ r, ∀ i, i ∈ r ↔ ∃ x, x ∈ s ∧ (leastOrdinal (fun j => P(x, j)))(i)
  · papply (ZF.replacement (fun t x i => (leastOrdinal (fun j => P(x, j)))(i)))(s)
    pintro x hx
    pcases and_left[domain(x), hx] with ⟨_, witness⟩
    pcases (exists_least_ordinal (fun j => P(x, j)))[witness] with ⟨i, hi⟩
    pexists i
    pconstructor
    · pexact hi
    · pintro j hj
      pexact (leastOrdinal_unique (fun k => P(x, k)))(j, i)[hj, hi]
  pcases image with ⟨r, hr⟩
  pcases ZF.unionSet(r) with ⟨u, union⟩
  phave ou : ordinal u
  · papply ordinal_sUnion(r, u)
    · pintro i hi
      pcases and_left[hr(i), hi] with ⟨x, _, oi, _⟩
      pexact oi
    · pexact union
  pcases successor_exists(u) with ⟨d, next⟩
  pexists d
  pconstructor
  · pexact ordinal_successor(u, d)[ou, next]
  · pintro x hx witness
    pcases (exists_least_ordinal (fun j => P(x, j)))[witness] with ⟨i, least⟩
    phave hi : i ∈ r := and_right[hr(i), ⟨x, and_right[domain(x), ⟨hx, witness⟩], least⟩]
    pcases least with ⟨oi, found, _⟩
    phave bound : i = u ∨ i ∈ u
    · papply ordinal_eq_or_mem_of_subset(i, u)[oi, ou]
      pintro j hj
      pexact and_right[union(j), ⟨i, hi, hj⟩]
    pcases bound with eq | mem
    · pexact ⟨i, and_right[next(i), or_right[eq]], found⟩
    · pexact ⟨i, and_right[next(i), or_left[mem]], found⟩

/-- A nonempty set of ordinals with no largest member is cofinal in its union. -/
fol_theorem exists_limitOrdinal_cofinal : ZF ⊢ ∀ r, (∃ i, i ∈ r) →
    (∀ i, i ∈ r → ordinal i) → (∀ i, i ∈ r → ∃ j, j ∈ r ∧ i ∈ j) →
    ∃ d, limitOrdinal d ∧ (∀ i, i ∈ r → i ∈ d) ∧
      ∀ k, k ∈ d → ∃ i, i ∈ r ∧ k ∈ i := by
  pintro r inhabited ordinals larger
  pcases ZF.unionSet(r) with ⟨d, union⟩
  phave below : ∀ i, i ∈ r → i ∈ d
  · pintro i hi
    pexact and_right[union(i), larger(i)[hi]]
  pexists d
  pconstructor
  · pconstructor
    · pexact ordinal_sUnion(r, d)[ordinals, union]
    · pconstructor
      · pcases inhabited with ⟨i, hi⟩
        pexact ⟨i, below(i)[hi]⟩
      · pintro ⟨k, succ⟩
        pcases and_left[union(k), successor_mem_self(k, d)[succ]] with ⟨i, hi, hki⟩
        pcases and_left[succ(i), below(i)[hi]] with hik | eq
        · pexact not_mem_self(i)[mem_of_mem_of_ordinal(i, k, i)[ordinals(i)[hi], hki, hik]]
        · prw [eq] at hki
          pexact not_mem_self(k)[hki]
  pconstructor
  · pexact below
  · pintro k hk
    pexact and_left[union(k), hk]

fol_theorem successor_mem_of_mem_limitOrdinal : ZF ⊢ ∀ d i j, limitOrdinal d →
    i ∈ d → successor i j → j ∈ d := by
  pintro d i j ⟨od, _, noPredecessor⟩ hi succ
  phave oj : ordinal j := ordinal_successor(i, j)[ordinal_of_mem(d, i)[od, hi], succ]
  pcases ordinal_trichotomy(j, d)[oj, od] with hj | eq | hdj
  · pexact hj
  · prw [eq] at succ
    pexact false_elim[noPredecessor[⟨i, succ⟩]]
  · pcases and_left[succ(d), hdj] with hdi | eq
    · pexact false_elim[mem_asymm(i, d)[hi, hdi]]
    · prw [eq] at hi
      pexact false_elim[not_mem_self(i)[hi]]

end ZF

end FOL

/-!
## The first infinite ordinal
- `ZF.exists_omega_limit` constructs ω as the nonzero limit ordinal whose members are the
  finite ordinals.
- `ZF.exists_omega`, `ZF.omega_unique`, and `ZF.ordinal_omega` give its existence, uniqueness,
  and ordinal property in terms of `omega(w)`.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem mem_of_finiteOrdinal_of_inductiveSet : ZF ⊢ ∀ a, inductiveSet a →
    ∀ n, finiteOrdinal n → n ∈ a := by
  pintro a ⟨⟨e, he, empty⟩, next⟩ n fn
  pinduction n using finiteOrdinal_induction
  · pintro z hz
    phave eq : z = e
    · papply ZF.extensionality(z, e)
      pintro x
      pconstructor
      · pintro hx
        pexact false_elim[hz(x)[hx]]
      · pintro hx
        pexact false_elim[empty(x)[hx]]
    psubst eq
    pexact he
  · pintro j k finiteJ step hj
    pcases next(j)[hj] with ⟨s, hs, stepS⟩
    psubst successor_unique(j, k, s)[step, stepS]
    pexact hs
  · pexact fn

fol_theorem inductiveSet_of_mem_iff_finiteOrdinal : ZF ⊢ ∀ w,
    (∀ n, n ∈ w ↔ finiteOrdinal n) → inductiveSet w := by
  pintro w finite
  pconstructor
  · pcases ZF.emptySet with ⟨e, empty⟩
    pexact ⟨e, and_right[finite(e), finiteOrdinal_empty(e)[empty]], empty⟩
  · pintro n hn
    pcases successor_exists(n) with ⟨m, succ⟩
    phave fm := finiteOrdinal_successor(n, m)[and_left[finite(n), hn], succ]
    pexact ⟨m, and_right[finite(m), fm], succ⟩

/-- The finite ordinals form a nonzero limit ordinal. -/
fol_theorem exists_omega_limit : ZF ⊢
    ∃ w, limitOrdinal w ∧ ∀ n, n ∈ w ↔ finiteOrdinal n := by
  pcases ZF.infinity with ⟨a, ha⟩
  phave finiteInA := mem_of_finiteOrdinal_of_inductiveSet(a)[ha]
  pcases ha with ⟨⟨e, _, empty⟩, _⟩
  pcases (ZF.separate (fun a n => (finiteOrdinal n)))(a) with ⟨w, hw⟩
  phave mem_iff : ∀ n, n ∈ w ↔ finiteOrdinal n
  · pintro n
    pconstructor
    · pintro hn
      pexact and_right[and_left[hw(n), hn]]
    · pintro finite
      pexact and_right[hw(n), ⟨finiteInA(n)[finite], finite⟩]
  pexists w
  pconstructor
  · pconstructor
    · pconstructor
      · pintro n m hn hm
        pexact and_right[mem_iff(m), finiteOrdinal_of_mem(n, m)[and_left[mem_iff(n), hn], hm]]
      · pintro n hn
        pexact and_left[and_left[and_left[mem_iff(n), hn]]]
    · pconstructor
      · pexact ⟨e, and_right[mem_iff(e), finiteOrdinal_empty(e)[empty]]⟩
      · pintro ⟨j, step⟩
        phave fj := and_left[mem_iff(j), successor_mem_self(j, w)[step]]
        papply not_mem_self(w)
        pexact and_right[mem_iff(w), finiteOrdinal_successor(j, w)[fj, step]]
  · pexact mem_iff

fol_theorem exists_omega : ZF ⊢ ∃ w, omega(w) := by
  pcases exists_omega_limit with ⟨w, _, hw⟩
  pexact ⟨w, hw⟩

fol_theorem omega_unique : ZF ⊢ ∀ w v, omega(w) → omega(v) → w = v := by
  pintro w v hw hv
  papply ZF.extensionality(w, v)
  pintro n
  pconstructor
  · pintro hn
    pexact and_right[hv(n), and_left[hw(n), hn]]
  · pintro hn
    pexact and_right[hw(n), and_left[hv(n), hn]]

fol_theorem limitOrdinal_omega : ZF ⊢ ∀ w, omega(w) → limitOrdinal w := by
  pintro w hw
  pcases exists_omega_limit with ⟨v, limit, hv⟩
  psubst omega_unique(w, v)[hw, hv]
  pexact limit

fol_theorem ordinal_omega : ZF ⊢ ∀ w, omega(w) → ordinal w := by
  pintro w hw
  pexact and_left[limitOrdinal_omega(w)[hw]]

end ZF

end FOL

end
