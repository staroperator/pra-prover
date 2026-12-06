module

public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Cardinal.Countable

/-!
# Dedekind-infinite sets in ZF

A set is Dedekind-infinite when it is equinumerous with a proper subset of itself, and infinite
when no finite ordinal is equinumerous with it. This module compares the two notions in `ZF`
without the axiom of choice. A set is Dedekind-infinite exactly when the set ω of finite
ordinals injects into it, so every Dedekind-infinite set is infinite. The converse holds for
sets that inject into an ordinal, and the double power set of every infinite set is
Dedekind-infinite. For arbitrary sets the converse needs a choice principle; it is proved from
countable choice together with the other consequences of countable choice.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-!
## Dedekind-infinite sets and the finite ordinals
- `dedekindInfinite_of_omega_injectsInto` shifts a copy of ω inside a set by one step.
- `omega_injectsInto_of_dedekindInfinite` iterates a bijection onto a proper subset.
- `dedekindInfinite_iff_omega_injectsInto` combines the two directions.
- `dedekindInfinite_of_injectsInto` passes from a set to every set it injects into.
-/

/-- A set `a` that contains a copy of the set `w` of finite ordinals is Dedekind-infinite. Let
`e` inject `w` into `a`, and let `b` be `a` without the point `e(0)`. Sending `e(n)` to
`e(n + 1)` and every other point to itself injects `a` into `b`. -/
fol_theorem dedekindInfinite_of_omega_injectsInto : ZF ⊢ ∀ w a, omega(w) →
    injectsInto(w, a) → dedekindInfinite(a) := by
  pintro w a hw ⟨e, eGraph, eInto, eInjective⟩
  pcases ZF.emptySet with ⟨z, hz⟩
  phave zw : z ∈ w := and_right[hw(z), finiteOrdinal_empty(z)[hz]]
  pcases and_right[eGraph](z)[zw] with ⟨x0, ez, _⟩
  phave x0a : x0 ∈ a := eInto(z, x0)[zw, ez]
  pcases (ZF.separate (fun d x => ¬ x = x0))(a) with ⟨b, hb⟩
  phave sub : subset b a
  · pintro x xb
    pexact and_left[and_left[hb(x), xb]]
  pexists b
  pconstructor
  · pexact sub
  pconstructor
  · pintro same
    phave x0b : x0 ∈ b
    · prw [same]
      pexact x0a
    pexact and_right[and_left[hb(x0), x0b]][rfl]
  papply equinumerous_of_injectsInto(a, b)
  · papply (injectsInto_of_relation (fun x y =>
      (∃ n m, valueAt e n x ∧ successor n m ∧ valueAt e m y) ∨
        (¬ ∃ n, valueAt e n x) ∧ y = x))(a, b)
    · pintro x xa
      phave cases : (∃ n, valueAt e n x) ∨ ¬ ∃ n, valueAt e n x
      · pcontradiction
        pintro neither
        pexact and_left[neither, and_right[neither]]
      pcases cases with ⟨n, en⟩ | outside
      · phave nw : n ∈ w := mem_of_valueAt(e, w, n, x)[eGraph, en]
        pcases successor_exists(n) with ⟨m, succ⟩
        phave mw : m ∈ w :=
          and_right[hw(m), finiteOrdinal_successor(n, m)[and_left[hw(n), nw], succ]]
        pcases and_right[eGraph](m)[mw] with ⟨y, em, _⟩
        pexists y
        pconstructor
        · papply hb(y)
          pconstructor
          · pexact eInto(m, y)[mw, em]
          · pintro yx0
            prw [yx0] at em
            phave mz : m = z := eInjective(m, z, x0)[mw, zw, em, ez]
            prw [mz] at succ
            pexact empty_not_successor(z, n)[hz, succ]
        pconstructor
        · pexact or_left[⟨n, m, en, succ, em⟩]
        pintro t (⟨n2, m2, en2, succ2, em2⟩ | ⟨outside, _⟩)
        · phave nn : n2 = n :=
            eInjective(n2, n, x)[mem_of_valueAt(e, w, n2, x)[eGraph, en2], nw, en2, en]
          prw [nn] at succ2
          prw [successor_unique(n, m2, m)[succ2, succ]] at em2
          pexact valueAt_unique(e, w, m, t, y)[eGraph, mw, em2, em]
        · pexact false_elim[outside[⟨n, en⟩]]
      · pexists x
        pconstructor
        · papply hb(x)
          pconstructor
          · pexact xa
          · pintro xx0
            papply outside
            pexists z
            prw [xx0]
            pexact ez
        pconstructor
        · pexact or_right[⟨outside, rfl⟩]
        pintro t (⟨n, m, en, _, _⟩ | ⟨_, tx⟩)
        · pexact false_elim[outside[⟨n, en⟩]]
        · pexact tx
    · pintro x u y xa ua rx ru
      pcases rx with ⟨n, m, en, succ, em⟩ | ⟨outsideX, yx⟩
      · pcases ru with ⟨n2, m2, en2, succ2, em2⟩ | ⟨outsideU, yu⟩
        · phave mw : m ∈ w := mem_of_valueAt(e, w, m, y)[eGraph, em]
          phave mm : m2 = m :=
            eInjective(m2, m, y)[mem_of_valueAt(e, w, m2, y)[eGraph, em2], mw, em2, em]
          prw [mm] at succ2
          phave nn : n2 = n := successor_inj(n2, n, m)[succ2, succ]
          prw [nn] at en2
          pexact valueAt_unique(e, w, n, x, u)[eGraph, mem_of_valueAt(e, w, n, x)[eGraph, en],
              en, en2]
        · pexfalso
          papply outsideU
          pexists m
          prw [← yu]
          pexact em
      · pcases ru with ⟨n2, m2, en2, succ2, em2⟩ | ⟨outsideU, yu⟩
        · pexfalso
          papply outsideX
          pexists m2
          prw [← yx]
          pexact em2
        · ptrans y
          · pexact eq_symm[yx]
          · pexact yu
  · pexact injectsInto_of_subset(b, a)[sub]

/-- The set `w` of finite ordinals injects into every Dedekind-infinite set `a`. Let `g` be a
bijection from `a` onto a proper subset `b`, and `start` a member of `a` outside `b`. Iterating
`g` from `start` gives a sequence on `w`. Its values are distinct: the first one lies outside
`b` and all later ones lie in `b`, and `g` is injective. -/
fol_theorem omega_injectsInto_of_dedekindInfinite : ZF ⊢ ∀ w a, omega(w) →
    dedekindInfinite(a) → injectsInto(w, a) := by
  pintro w a hw ⟨b, ba, proper, g, gGraph, gInto, gOnto⟩
  phave outside : ∃ x, x ∈ a ∧ x ∉ b
  · pcontradiction
    pintro covered
    papply proper
    papply ZF.extensionality(b, a)
    pintro x
    pconstructor
    · pexact ba(x)
    · pintro xa
      pcontradiction
      pintro xb
      pexact covered[⟨x, xa, xb⟩]
  pcases outside with ⟨start, startA, startB⟩
  phave iterations : ∀ c naturals, (∀ n, n ∈ naturals ↔ finiteOrdinal n) →
      ∃ h, functionOn h naturals ∧ (∀ z, empty z → valueAt h z c) ∧
        ∀ n m u v, n ∈ naturals → successor n m →
          valueAt h n u → valueAt h m v → (valueAt g u v ∨ u ∉ a ∧ v = u)
  · papply (exists_omega_iteration (fun u v => valueAt g u v ∨ u ∉ a ∧ v = u))
    pintro u
    phave cases : u ∈ a ∨ u ∉ a
    · pcontradiction
      pintro neither
      pexact and_left[neither, and_right[neither]]
    pcases cases with ua | outside
    · pcases and_right[gGraph](u)[ua] with ⟨v, gv, unique⟩
      pexists v
      pconstructor
      · pexact or_left[gv]
      pintro z (gz | ⟨outside, _⟩)
      · pexact unique(z)[gz]
      · pexact false_elim[outside[ua]]
    · pexists u
      pconstructor
      · pexact or_right[⟨outside, rfl⟩]
      pintro z (gz | ⟨_, zu⟩)
      · pexact false_elim[outside[mem_of_valueAt(g, a, u, z)[gGraph, gz]]]
      · pexact zu
  pcases iterations(start, w)[hw] with ⟨h, hGraph, initial, steps⟩
  phave inA : ∀ n, finiteOrdinal n → ∀ x, valueAt h n x → x ∈ a
  · pintro n fn
    pinduction n using finiteOrdinal_induction
    · pintro z hz x value
      phave zw : z ∈ w := and_right[hw(z), finiteOrdinal_empty(z)[hz]]
      prw [valueAt_unique(h, w, z, x, start)[hGraph, zw, value, initial(z)[hz]]]
      pexact startA
    · pintro j k fj step ih x value
      phave jw : j ∈ w := and_right[hw(j), fj]
      pcases and_right[hGraph](j)[jw] with ⟨u, hu, _⟩
      phave ua : u ∈ a := ih(u)[hu]
      pcases steps(j, k, u, x)[jw, step, hu, value] with gx | ⟨outside, _⟩
      · pexact ba(x)[gInto(u, x)[ua, gx]]
      · pexact false_elim[outside[ua]]
    · pexact fn
  phave distinct : ∀ n, finiteOrdinal n → ∀ m x, m ∈ n → valueAt h m x → ¬ valueAt h n x
  · pintro n fn
    pinduction n using finiteOrdinal_induction
    · pintro z hz m x mz
      pexact false_elim[hz(m)[mz]]
    · pintro j k fj step ih m x mk hm hk
      phave jw : j ∈ w := and_right[hw(j), fj]
      phave fk : finiteOrdinal k := finiteOrdinal_successor(j, k)[fj, step]
      phave fm : finiteOrdinal m := finiteOrdinal_of_mem(k, m)[fk, mk]
      pcases and_right[hGraph](j)[jw] with ⟨u, hu, _⟩
      phave ua : u ∈ a := inA(j)[fj](u)[hu]
      phave gx : valueAt g u x
      · pcases steps(j, k, u, x)[jw, step, hu, hk] with gx | ⟨outside, _⟩
        · pexact gx
        · pexact false_elim[outside[ua]]
      phave xb : x ∈ b := gInto(u, x)[ua, gx]
      pcases and_right[fm](m)[or_right[rfl]] with em | ⟨i, succI⟩
      · prw [valueAt_unique(h, w, m, x, start)[hGraph, and_right[hw(m), fm], hm,
            initial(m)[em]]] at xb
        pexact startB[xb]
      · phave im : i ∈ m := successor_mem_self(i, m)[succI]
        phave fi : finiteOrdinal i := finiteOrdinal_of_mem(m, i)[fm, im]
        phave iw : i ∈ w := and_right[hw(i), fi]
        pcases and_right[hGraph](i)[iw] with ⟨v, hv, _⟩
        phave va : v ∈ a := inA(i)[fi](v)[hv]
        phave gv : valueAt g v x
        · pcases steps(i, m, v, x)[iw, succI, hv, hm] with gv | ⟨outside, _⟩
          · pexact gv
          · pexact false_elim[outside[va]]
        pcases gOnto(x)[xb] with ⟨p, _, _, only⟩
        phave vu : v = u
        · prw [only(v)[va, gv], only(u)[ua, gx]]
        prw [vu] at hv
        phave ij : i ∈ j
        · pcases and_left[step(m), mk] with mj | same
          · pexact mem_of_mem_of_ordinal(j, m, i)[and_left[fj], mj, im]
          · prw [← same]
            pexact im
        pexact ih(i, u)[ij, hv, hu]
    · pexact fn
  pexists h
  pconstructor
  · pexact hGraph
  pconstructor
  · pintro n x nw value
    pexact inA(n)[and_left[hw(n), nw]](x)[value]
  · pintro n m x nw mw hn hm
    phave fn : finiteOrdinal n := and_left[hw(n), nw]
    phave fm : finiteOrdinal m := and_left[hw(m), mw]
    pcases ordinal_trichotomy(n, m)[and_left[fn], and_left[fm]] with lt | eq | gt
    · pexact false_elim[distinct(m)[fm](n, x)[lt, hn, hm]]
    · pexact eq
    · pexact false_elim[distinct(n)[fn](m, x)[gt, hm, hn]]

/-- A set is Dedekind-infinite exactly when the set of finite ordinals injects into it. -/
fol_theorem dedekindInfinite_iff_omega_injectsInto : ZF ⊢ ∀ w a, omega(w) →
    (dedekindInfinite(a) ↔ injectsInto(w, a)) := by
  pintro w a hw
  pconstructor
  · pexact omega_injectsInto_of_dedekindInfinite(w, a)[hw]
  · pexact dedekindInfinite_of_omega_injectsInto(w, a)[hw]

/-- A set that a Dedekind-infinite set injects into is Dedekind-infinite. -/
fol_theorem dedekindInfinite_of_injectsInto : ZF ⊢ ∀ a b, dedekindInfinite(a) →
    injectsInto(a, b) → dedekindInfinite(b) := by
  pintro a b infinite ab
  pcases exists_omega with ⟨w, hw⟩
  pexact dedekindInfinite_of_omega_injectsInto(w, b)[hw, injectsInto_trans(w, a, b)[
      omega_injectsInto_of_dedekindInfinite(w, a)[hw, infinite], ab]]

/-!
## Dedekind-infinite sets and infinite sets
- `infinite_of_dedekindInfinite` shows that a Dedekind-infinite set is infinite.
- `dedekindInfinite_of_injectsInto_ordinal` proves the converse for sets that inject into an
  ordinal.
- `dedekindInfinite_powerset_powerset` shows that the double power set of an infinite set is
  Dedekind-infinite.
-/

/-- Every Dedekind-infinite set is infinite, so every finite set is Dedekind-finite. -/
fol_theorem infinite_of_dedekindInfinite : ZF ⊢ ∀ a, dedekindInfinite(a) → infinite(a) := by
  pintro a infinite
  pcases exists_omega with ⟨w, hw⟩
  pexact infinite_of_omega_injectsInto(w, a)[hw,
      omega_injectsInto_of_dedekindInfinite(w, a)[hw, infinite]]

/-- An infinite set that injects into an ordinal is Dedekind-infinite. Such a set is
equinumerous with an infinite ordinal, which includes the set of finite ordinals. -/
fol_theorem dedekindInfinite_of_injectsInto_ordinal : ZF ⊢ ∀ a k, ordinal k →
    injectsInto(a, k) → infinite(a) → dedekindInfinite(a) := by
  pintro a k ok ak inf
  pcases exists_omega with ⟨w, hw⟩
  pcases exists_ordinal_equinumerous_of_injectsInto_ordinal(a, k)[ok, ak] with ⟨d, od, da⟩
  phave infD : infinite(d) := infinite_of_equinumerous(a, d)[inf, equinumerous_symm(d, a)[da]]
  papply dedekindInfinite_of_omega_injectsInto(w, a)[hw]
  pexact injectsInto_trans(w, d, a)[
      injectsInto_of_subset(w, d)[omega_subset_of_infinite_ordinal(w, d)[hw, od, infD]],
      injectsInto_of_equinumerous(d, a)[da]]

/-- The power set `q` of the power set `p` of an infinite set `a` is Dedekind-infinite. Each
finite ordinal `n` goes to the family of the subsets of `a` equinumerous with `n`. Every such
family has a member, because `n` injects into `a`, and a common member of the families of `n`
and `m` makes `n` and `m` equinumerous, hence equal. -/
fol_theorem dedekindInfinite_powerset_powerset : ZF ⊢ ∀ a p q, infinite(a) → powerset a p →
    powerset p q → dedekindInfinite(q) := by
  pintro a p q inf pa pp
  pcases exists_omega with ⟨w, hw⟩
  papply dedekindInfinite_of_omega_injectsInto(w, q)[hw]
  papply (injectsInto_of_relation (fun n t => ∀ s, s ∈ t ↔ s ∈ p ∧ equinumerous(n, s)))(w, q)
  · pintro n nw
    pcases (ZF.separate (fun d s => equinumerous(n, s)))(p) with ⟨t, ht⟩
    pexists t
    pconstructor
    · papply pp(t)
      pintro s st
      pexact and_left[and_left[ht(s), st]]
    pconstructor
    · pexact ht
    pintro u hu
    papply ZF.extensionality(u, t)
    pintro s
    pconstructor
    · pintro su
      pexact and_right[ht(s), and_left[hu(s), su]]
    · pintro st
      pexact and_right[hu(s), and_left[ht(s), st]]
  · pintro n m t nw mw hn hm
    phave fn : finiteOrdinal n := and_left[hw(n), nw]
    phave fm : finiteOrdinal m := and_left[hw(m), mw]
    pcases finiteOrdinal_injectsInto_of_infinite(a)[inf](n)[fn]
      with ⟨f, fGraph, fInto, fInjective⟩
    pcases (ZF.separate (fun d y => ∃ i, i ∈ n ∧ valueAt f i y))(a) with ⟨s, hs⟩
    phave ns : equinumerous(n, s)
    · pexists f
      pconstructor
      · pexact fGraph
      pconstructor
      · pintro i y hi fy
        pexact and_right[hs(y), ⟨fInto(i, y)[hi, fy], i, hi, fy⟩]
      · pintro y ys
        pcases and_right[and_left[hs(y), ys]] with ⟨i, hi, fy⟩
        pexists i
        pconstructor
        · pexact hi
        pconstructor
        · pexact fy
        · pintro j hj fj
          pexact fInjective(j, i, y)[hj, hi, fj, fy]
    phave sp : s ∈ p
    · papply pa(s)
      pintro y ys
      pexact and_left[and_left[hs(y), ys]]
    phave st : s ∈ t := and_right[hn(s), ⟨sp, ns⟩]
    phave ms : equinumerous(m, s) := and_right[and_left[hm(s), st]]
    pexact finiteOrdinal_eq_of_equinumerous(n, m)[fn, fm,
        equinumerous_trans(n, s, m)[ns, equinumerous_symm(m, s)[ms]]]

end ZF

end FOL

end
