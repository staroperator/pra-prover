module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.SkolemHull.Elementarity
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Mostowski

/-!
# Membership isomorphisms and successor stages of condensation

This module proves that truth sets and definable sections commute with membership isomorphisms
between set structures, and applies coded elementarity together with the restricted Mostowski
collapse isomorphism `h ∩ a ≅ π(a)` to show that the collapse sends the definable powerset of a
stage `a ∈ h` to the definable powerset of its collapsed image `π(a)`.
-/

pra

namespace FOL

/-!
## Truth sets and definable sections under membership isomorphisms
- `SetTheory.membershipIsomorphism` and `SetTheory.matchingAssignments` relate bijections that
  preserve and reflect membership to coordinatewise matching variable assignments.
- `ZF.formulaExtension_of_membershipIsomorphism` transports coded formula truth sets across a
  membership isomorphism.
- `ZF.section_iff_of_membershipIsomorphism` shows that parameter sections with matching
  parameters correspond under the isomorphism.
-/

namespace SetTheory

/-- The graph f gives a bijection from a to b that preserves and reflects membership. -/
fol_def membershipIsomorphism over SetTheory : formula of 3 := fun f a b =>
  functionOn f a ∧
    (∀ x y, valueAt f x y → y ∈ b) ∧
    (∀ y, y ∈ b → ∃ x, x ∈ a ∧ valueAt f x y) ∧
    (∀ x z y, valueAt f x y → valueAt f z y → x = z) ∧
    ∀ x z y w, valueAt f x y → valueAt f z w → (x ∈ z ↔ y ∈ w)

/-- The coordinates of the two assignments are paired by f. -/
fol_def matchingAssignments over SetTheory : formula of 3 := fun f s t =>
  ∀ i x y, valueAt s i x → valueAt t i y → valueAt f x y

end SetTheory

namespace ZF

open SetTheory

fol_theorem matchingAssignments_prepend : ZF ⊢ ∀ f p q x y s t,
    matchingAssignments(f, p, q) → valueAt f x y →
    prependAssignment p x s → prependAssignment q y t →
    matchingAssignments(f, s, t) := by
  pintro f p q x y s t matchRow maps left right i u v su tv
  pcases and_left[left(i, u), su] with ⟨iz, ux⟩ | ⟨j, jstep, pu⟩
  · pcases and_left[right(i, v), tv] with ⟨_, vy⟩ | ⟨k, kstep, _⟩
    · psubst ux
      psubst vy
      pexact maps
    · pexact false_elim[empty_not_successor(i, k)[iz, kstep]]
  · pcases and_left[right(i, v), tv] with ⟨iz, _⟩ | ⟨k, kstep, qv⟩
    · pexact false_elim[empty_not_successor(i, j)[iz, jstep]]
    · prw [successor_inj(k, j, i)[kstep, jstep]] at qv
      pexact matchRow(j, u, v)[pu, qv]

fol_theorem matchingAssignments_exists_right : ZF ⊢ ∀ f a b n s,
    membershipIsomorphism(f, a, b) → assignment a n s →
    ∃ t, assignment b n t ∧ matchingAssignments(f, s, t) := by
  pintro f a b n s iso sa
  pcases iso with ⟨fa, into, _, _, _⟩
  phave graph : ∃ t, functionOn t n ∧ ∀ i y, valueAt t i y ↔
      (∃ x, valueAt s i x ∧ valueAt f x y) ∧ i ∈ n
  · papply (functionGraph_exists
      (fun i y => ∃ x, (valueAt s i x) ∧ (valueAt f x y)))(n)
    pintro i hi
    pcases assignment_valueAt_exists(a, n, s, i)[sa, hi] with ⟨x, sx⟩
    phave xa : x ∈ a := and_right[sa](i, x)[sx]
    pcases and_right[fa](x)[xa] with ⟨y, fy, unique⟩
    pexists y
    pconstructor
    · pexact ⟨x, sx, fy⟩
    · pintro z ⟨w, sw, fw⟩
      prw [valueAt_unique(s, n, i, w, x)[and_left[sa], hi, sw, sx]] at fw
      pexact unique(z)[fw]
  pcases graph with ⟨t, tn, values⟩
  pexists t
  pconstructor
  · pconstructor
    · pexact tn
    · pintro i y ty
      pcases and_left[values(i, y), ty] with ⟨⟨x, _, fy⟩, _⟩
      pexact into(x, y)[fy]
  · pintro i x y sx ty
    pcases and_left[values(i, y), ty] with ⟨⟨z, sz, fy⟩, hi⟩
    psubst valueAt_unique(s, n, i, x, z)[and_left[sa], hi, sx, sz]
    pexact fy

fol_theorem matchingAssignments_exists_left : ZF ⊢ ∀ f a b n t,
    membershipIsomorphism(f, a, b) → assignment b n t →
    ∃ s, assignment a n s ∧ matchingAssignments(f, s, t) := by
  pintro f a b n t iso tb
  pcases iso with ⟨fa, _, onto, inj, _⟩
  phave graph : ∃ s, functionOn s n ∧ ∀ i x, valueAt s i x ↔
      (∃ y, valueAt t i y ∧ valueAt f x y) ∧ i ∈ n
  · papply (functionGraph_exists
      (fun i x => ∃ y, (valueAt t i y) ∧ (valueAt f x y)))(n)
    pintro i hi
    pcases assignment_valueAt_exists(b, n, t, i)[tb, hi] with ⟨y, ty⟩
    phave yb : y ∈ b := and_right[tb](i, y)[ty]
    pcases onto(y)[yb] with ⟨x, _, fx⟩
    pexists x
    pconstructor
    · pexact ⟨y, ty, fx⟩
    · pintro z ⟨w, tw, fz⟩
      prw [valueAt_unique(t, n, i, w, y)[and_left[tb], hi, tw, ty]] at fz
      pexact inj(z, x, y)[fz, fx]
  pcases graph with ⟨s, sn, values⟩
  pexists s
  pconstructor
  · pconstructor
    · pexact sn
    · pintro i x sx
      pcases and_left[values(i, x), sx] with ⟨⟨y, _, fx⟩, _⟩
      pexact mem_of_valueAt(f, a, x, y)[fa, fx]
  · pintro i x y sx ty
    pcases and_left[values(i, x), sx] with ⟨⟨z, tz, fx⟩, hi⟩
    psubst valueAt_unique(t, n, i, y, z)[and_left[tb], hi, ty, tz]
    pexact fx

fol_theorem matchingAssignments_equalEntries_iff : ZF ⊢ ∀ f a b n s t i j,
    membershipIsomorphism(f, a, b) → assignment a n s → assignment b n t →
    matchingAssignments(f, s, t) → i ∈ n → j ∈ n →
    (equalEntries s i j ↔ equalEntries t i j) := by
  pintro f a b n s t i j iso sa tb matchRow hi hj
  pcases iso with ⟨fa, _, _, inj, _⟩
  pconstructor
  · pintro ⟨x, sx, sx'⟩
    phave xa : x ∈ a := and_right[sa](i, x)[sx]
    pcases assignment_valueAt_exists(b, n, t, i)[tb, hi] with ⟨y, ty⟩
    pcases assignment_valueAt_exists(b, n, t, j)[tb, hj] with ⟨z, tz⟩
    phave same : z = y := valueAt_unique(f, a, x, z, y)[fa, xa,
        matchRow(j, x, z)[sx', tz], matchRow(i, x, y)[sx, ty]]
    prw [same] at tz
    pexact ⟨y, ty, tz⟩
  · pintro ⟨y, ty, ty'⟩
    pcases assignment_valueAt_exists(a, n, s, i)[sa, hi] with ⟨x, sx⟩
    pcases assignment_valueAt_exists(a, n, s, j)[sa, hj] with ⟨z, sz⟩
    phave same : z = x :=
        inj(z, x, y)[matchRow(j, z, y)[sz, ty'], matchRow(i, x, y)[sx, ty]]
    prw [same] at sz
    pexact ⟨x, sx, sz⟩

fol_theorem matchingAssignments_memberEntries_iff : ZF ⊢ ∀ f a b n s t i j,
    membershipIsomorphism(f, a, b) → assignment a n s → assignment b n t →
    matchingAssignments(f, s, t) → i ∈ n → j ∈ n →
    (memberEntries s i j ↔ memberEntries t i j) := by
  pintro f a b n s t i j iso sa tb matchRow hi hj
  pcases iso with ⟨_, _, _, _, mem⟩
  pconstructor
  · pintro ⟨x, z, sx, sz, xz⟩
    pcases assignment_valueAt_exists(b, n, t, i)[tb, hi] with ⟨y, ty⟩
    pcases assignment_valueAt_exists(b, n, t, j)[tb, hj] with ⟨w, tw⟩
    phave equiv : x ∈ z ↔ y ∈ w :=
        mem(x, z, y, w)[matchRow(i, x, y)[sx, ty], matchRow(j, z, w)[sz, tw]]
    pexact ⟨y, w, ty, tw, and_left[equiv, xz]⟩
  · pintro ⟨y, w, ty, tw, yw⟩
    pcases assignment_valueAt_exists(a, n, s, i)[sa, hi] with ⟨x, sx⟩
    pcases assignment_valueAt_exists(a, n, s, j)[sa, hj] with ⟨z, sz⟩
    phave equiv : x ∈ z ↔ y ∈ w :=
        mem(x, z, y, w)[matchRow(i, x, y)[sx, ty], matchRow(j, z, w)[sz, tw]]
    pexact ⟨x, z, sx, sz, and_right[equiv, yw]⟩

/-- A membership isomorphism takes the truth set of each formula to the truth set of the
same code on the other domain by mapping the assignment rows coordinate by coordinate. -/
fol_theorem formulaExtension_of_membershipIsomorphism : ZF ⊢
    ∀ a n e r, formulaExtension a n e r → ∀ b f, membershipIsomorphism(f, a, b) →
      ∃ v, formulaExtension b n e v ∧
        ∀ s t, assignment a n s → assignment b n t → matchingAssignments(f, s, t) →
          (s ∈ r ↔ t ∈ v) := by
  pintro a n e r evaluation
  pinduction a n e r using formulaExtension_induction
  · pintro a n e r h fn rule ih b f iso
    pcases evaluationOperations_provable(b, n, e)[fn]
        with ⟨emptyOp, topOp, equalOp, memOp, impOp, conjOp, disjOp, allOp, exOp⟩
    pcases rule with bot | top | equal | member | impl | conj | disj | all | ex
    · pcases bot with ⟨zero, empty⟩
      pexists e
      pconstructor
      · pexact emptyOp[zero]
      · pintro s t sa tb matchRow
        pconstructor
        · pintro sr
          pexact false_elim[empty(s)[sr]]
        · pintro te
          pexact false_elim[zero(t)[te]]
    · pcases topOp[and_left[top]] with ⟨v, hv, other⟩
      pexists v
      pconstructor
      · pexact hv
      · pintro s t sa tb matchRow
        pconstructor
        · pintro sr
          pexact and_right[other(t), tb]
        · pintro tv
          pexact and_right[and_right[top](s), sa]
    · pcases equal with ⟨i, j, code, hi, hj, truth⟩
      pcases equalOp(i, j)[code, hi, hj] with ⟨v, hv, other⟩
      pexists v
      pconstructor
      · pexact hv
      · pintro s t sa tb matchRow
        phave agree := matchingAssignments_equalEntries_iff(..)[iso, sa, tb, matchRow, hi, hj]
        pconstructor
        · pintro sr
          pexact and_right[other(t), ⟨tb, and_left[agree, and_right[and_left[truth(s), sr]]]⟩]
        · pintro tv
          pexact and_right[truth(s), ⟨sa, and_right[agree, and_right[and_left[other(t), tv]]]⟩]
    · pcases member with ⟨i, j, code, hi, hj, truth⟩
      pcases memOp(i, j)[code, hi, hj] with ⟨v, hv, other⟩
      pexists v
      pconstructor
      · pexact hv
      · pintro s t sa tb matchRow
        phave agree := matchingAssignments_memberEntries_iff(..)[iso, sa, tb, matchRow, hi, hj]
        pconstructor
        · pintro sr
          pexact and_right[other(t), ⟨tb, and_left[agree, and_right[and_left[truth(s), sr]]]⟩]
        · pintro tv
          pexact and_right[truth(s), ⟨sa, and_right[agree, and_right[and_left[other(t), tv]]]⟩]
    · pcases impl with ⟨p, q, u, v, code, left, right, truth⟩
      pcases impCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b, f)[iso] with ⟨j, hj, compareLeft⟩
      pcases ih(n, q, v)[right, qe](b, f)[iso] with ⟨k, hk, compareRight⟩
      pcases impOp(p, q, j, k)[code, hj, hk] with ⟨z, hz, other⟩
      pexists z
      pconstructor
      · pexact hz
      · pintro s t sa tb matchRow
        phave lj : s ∈ u ↔ t ∈ j := compareLeft(s, t)[sa, tb, matchRow]
        phave rk : s ∈ v ↔ t ∈ k := compareRight(s, t)[sa, tb, matchRow]
        pconstructor
        · pintro sr
          pcases and_left[truth(s), sr] with ⟨_, implies⟩
          papply and_right[other(t)]
          pconstructor
          · pexact tb
          · pintro tj
            pexact and_left[rk, implies[and_right[lj, tj]]]
        · pintro tz
          pcases and_left[other(t), tz] with ⟨_, implies⟩
          papply and_right[truth(s)]
          pconstructor
          · pexact sa
          · pintro su
            pexact and_right[rk, implies[and_left[lj, su]]]
    · pcases conj with ⟨p, q, u, v, code, left, right, truth⟩
      pcases conjCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b, f)[iso] with ⟨j, hj, compareLeft⟩
      pcases ih(n, q, v)[right, qe](b, f)[iso] with ⟨k, hk, compareRight⟩
      pcases conjOp(p, q, j, k)[code, hj, hk] with ⟨z, hz, other⟩
      pexists z
      pconstructor
      · pexact hz
      · pintro s t sa tb matchRow
        phave lj : s ∈ u ↔ t ∈ j := compareLeft(s, t)[sa, tb, matchRow]
        phave rk : s ∈ v ↔ t ∈ k := compareRight(s, t)[sa, tb, matchRow]
        pconstructor
        · pintro h
          phave parts := and_right[and_left[truth(s), h]]
          papply and_right[other(t)]
          pconstructor
          · pexact tb
          · pcases parts with ⟨lhs, rhs⟩
            pexact ⟨and_left[lj, lhs], and_left[rk, rhs]⟩
        · pintro h
          phave parts := and_right[and_left[other(t), h]]
          papply and_right[truth(s)]
          pconstructor
          · pexact sa
          · pcases parts with ⟨lhs, rhs⟩
            pexact ⟨and_right[lj, lhs], and_right[rk, rhs]⟩
    · pcases disj with ⟨p, q, u, v, code, left, right, truth⟩
      pcases disjCode_children_mem(p, q, e)[code] with ⟨pe, qe⟩
      pcases ih(n, p, u)[left, pe](b, f)[iso] with ⟨j, hj, compareLeft⟩
      pcases ih(n, q, v)[right, qe](b, f)[iso] with ⟨k, hk, compareRight⟩
      pcases disjOp(p, q, j, k)[code, hj, hk] with ⟨z, hz, other⟩
      pexists z
      pconstructor
      · pexact hz
      · pintro s t sa tb matchRow
        phave lj : s ∈ u ↔ t ∈ j := compareLeft(s, t)[sa, tb, matchRow]
        phave rk : s ∈ v ↔ t ∈ k := compareRight(s, t)[sa, tb, matchRow]
        pconstructor
        · pintro h
          phave parts := and_right[and_left[truth(s), h]]
          papply and_right[other(t)]
          pconstructor
          · pexact tb
          · pcases parts with lhs | rhs
            · pexact or_left[and_left[lj, lhs]]
            · pexact or_right[and_left[rk, rhs]]
        · pintro h
          phave parts := and_right[and_left[other(t), h]]
          papply and_right[truth(s)]
          pconstructor
          · pexact sa
          · pcases parts with lhs | rhs
            · pexact or_left[and_right[lj, lhs]]
            · pexact or_right[and_right[rk, rhs]]
    · pcases all with ⟨p, m, u, code, next, child, truth⟩
      pcases ih(m, p, u)[child, allCode_child_mem(p, e)[code]](b, f)[iso]
          with ⟨v, hv, compare⟩
      pcases allOp(p, m, v)[code, next, hv] with ⟨z, hz, other⟩
      pcases iso with ⟨fa, into, onto, _, _⟩
      pexists z
      pconstructor
      · pexact hz
      · pintro s t sa tb matchRow
        pconstructor
        · pintro sr
          pcases and_left[truth(s), sr] with ⟨_, allRows⟩
          papply and_right[other(t)]
          pconstructor
          · pexact tb
          · pintro y w yb tc wb
            pcases onto(y)[yb] with ⟨x, xa, fxy⟩
            pcases prependAssignment_exists(a, n, m, s, x)[fn, next, sa, xa] with ⟨l, la, sc⟩
            phave equiv : l ∈ u ↔ w ∈ v := compare(l, w)[la, wb,
                matchingAssignments_prepend(f, s, t, x, y, l, w)[matchRow, fxy, sc, tc]]
            pexact and_left[equiv, allRows(x, l)[xa, sc, la]]
        · pintro tz
          pcases and_left[other(t), tz] with ⟨_, allRows⟩
          papply and_right[truth(s)]
          pconstructor
          · pexact sa
          · pintro x l xa sc la
            pcases and_right[fa](x)[xa] with ⟨y, fxy, _⟩
            phave yb : y ∈ b := into(x, y)[fxy]
            pcases prependAssignment_exists(b, n, m, t, y)[fn, next, tb, yb] with ⟨w, wb, tc⟩
            phave equiv : l ∈ u ↔ w ∈ v := compare(l, w)[la, wb,
                matchingAssignments_prepend(f, s, t, x, y, l, w)[matchRow, fxy, sc, tc]]
            pexact and_right[equiv, allRows(y, w)[yb, tc, wb]]
    · pcases ex with ⟨p, m, u, code, next, child, truth⟩
      pcases ih(m, p, u)[child, exCode_child_mem(p, e)[code]](b, f)[iso]
          with ⟨v, hv, compare⟩
      pcases exOp(p, m, v)[code, next, hv] with ⟨z, hz, other⟩
      pcases iso with ⟨fa, into, onto, _, _⟩
      pexists z
      pconstructor
      · pexact hz
      · pintro s t sa tb matchRow
        pconstructor
        · pintro sr
          pcases and_left[truth(s), sr] with ⟨_, x, l, xa, sc, la, pos⟩
          pcases and_right[fa](x)[xa] with ⟨y, fxy, _⟩
          phave yb := into(x, y)[fxy]
          pcases prependAssignment_exists(b, n, m, t, y)[fn, next, tb, yb] with ⟨w, wb, tc⟩
          phave equiv := compare(l, w)[la, wb,
              matchingAssignments_prepend(f, s, t, x, y, l, w)[matchRow, fxy, sc, tc]]
          pexact and_right[other(t), ⟨tb, y, w, yb, tc, wb, and_left[equiv, pos]⟩]
        · pintro tz
          pcases and_left[other(t), tz] with ⟨_, y, w, yb, tc, wb, pos⟩
          pcases onto(y)[yb] with ⟨x, xa, fxy⟩
          pcases prependAssignment_exists(a, n, m, s, x)[fn, next, sa, xa] with ⟨l, la, sc⟩
          phave equiv := compare(l, w)[la, wb,
              matchingAssignments_prepend(f, s, t, x, y, l, w)[matchRow, fxy, sc, tc]]
          pexact and_right[truth(s), ⟨sa, x, l, xa, sc, la, and_right[equiv, pos]⟩]
  · pexact evaluation

/-- With matching parameters, a section and its image have the same membership test. -/
fol_theorem section_iff_of_membershipIsomorphism : ZF ⊢
    ∀ f a b m n p q e r v d c, membershipIsomorphism(f, a, b) →
    finiteOrdinal m → successor m n →
    assignment a m p → assignment b m q → matchingAssignments(f, p, q) →
    formulaExtension a n e r → formulaExtension b n e v →
    (∀ x, x ∈ d ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r) →
    (∀ y, y ∈ c ↔ y ∈ b ∧ ∃ t, prependAssignment q y t ∧ t ∈ v) →
    ∀ x y, valueAt f x y → (x ∈ d ↔ y ∈ c) := by
  pintro f a b m n p q e r v d c iso fm next pa qb matchRow hr hv dmem cmem
  pcases formulaExtension_of_membershipIsomorphism(a, n, e, r)[hr](b, f)[iso]
      with ⟨w, hw, compare⟩
  prw [formulaExtension_unique(b, n, e, w, v)[hw, hv]] at compare
  pcases iso with ⟨fa, into, _, _, _⟩
  pintro x y fxy
  phave xa : x ∈ a := mem_of_valueAt(f, a, x, y)[fa, fxy]
  phave yb : y ∈ b := into(x, y)[fxy]
  pconstructor
  · pintro xd
    pcases and_left[dmem(x), xd] with ⟨_, s, ps, sr⟩
    phave sa : assignment a n s := assignment_of_mem_formulaExtension(a, n, e, r)[hr](s)[sr]
    pcases prependAssignment_exists(b, m, n, q, y)[fm, next, qb, yb] with ⟨t, tb, qt⟩
    phave equiv : s ∈ r ↔ t ∈ v := compare(s, t)[sa, tb,
        matchingAssignments_prepend(f, p, q, x, y, s, t)[matchRow, fxy, ps, qt]]
    pexact and_right[cmem(y), ⟨yb, t, qt, and_left[equiv, sr]⟩]
  · pintro yc
    pcases and_left[cmem(y), yc] with ⟨_, t, qt, tv⟩
    phave tb : assignment b n t := assignment_of_mem_formulaExtension(b, n, e, v)[hv](t)[tv]
    pcases prependAssignment_exists(a, m, n, p, x)[fm, next, pa, xa] with ⟨s, sa, ps⟩
    phave equiv : s ∈ r ↔ t ∈ v := compare(s, t)[sa, tb,
        matchingAssignments_prepend(f, p, q, x, y, s, t)[matchRow, fxy, ps, qt]]
    pexact and_right[dmem(x), ⟨xa, s, ps, and_right[equiv, tv]⟩]

end ZF

/-!
## Collapsing definable powersets at successor stages
- `SetTheory.condensationSuccessorClosed` records the counterexample, parameter, and section
  witnesses required over each domain in the hull.
- `ZF.membershipIsomorphism_on_trace` restricts a recursive Mostowski collapse on `h` to a
  membership isomorphism between `h ∩ a` and the collapsed image of `a`.
- `ZF.collapseRecursion_definablePowerset` proves that the collapse carries the definable
  powerset of `a ∈ h` to the definable powerset of its collapsed image.
-/

namespace SetTheory

/-- The hull h has witnesses for counterexamples over each of its domains, contains suitable
parameters for definitions of its subsets, and contains the subsets given by its parameters. -/
fol_def condensationSuccessorClosed over SetTheory : formula of 1 := fun h =>
  (∀ a b, a ∈ h → (∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a) → counterexampleClosedSubset(b, a)) ∧
  (∀ a y, a ∈ h → y ∈ h → definableSubset a y →
    ∃ m p n e r, finiteOrdinal m ∧ assignment a m p ∧ assignment h m p ∧
      successor m n ∧ finiteOrdinal e ∧ formulaExtension a n e r ∧
      ∀ x, x ∈ y ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r) ∧
  ∀ a m p n e r, a ∈ h → finiteOrdinal m → assignment a m p → assignment h m p →
    successor m n → finiteOrdinal e → formulaExtension a n e r →
    ∃ y, y ∈ h ∧ ∀ x, x ∈ y ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r

end SetTheory

namespace ZF

open SetTheory

fol_theorem membershipIsomorphism_on_trace : ZF ⊢ ∀ h f a a' b,
    collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    a ∈ h → valueAt f a a' → (∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a) →
    ∃ g, membershipIsomorphism(g, b, a') ∧
      ∀ x y, valueAt g x y ↔ x ∈ b ∧ valueAt f x y := by
  pintro h f a a' b hf ext ah fa bmem
  phave injectivity : ∀ x, x ∈ h → ∀ y u, y ∈ h → valueAt f x u → valueAt f y u → x = y :=
      collapseRecursion_injective(h, f)[hf, ext]
  phave membership : ∀ x z y w, x ∈ h → z ∈ h → valueAt f x y → valueAt f z w →
      (x ∈ z ↔ y ∈ w) := collapseRecursion_mem_iff(h, f)[hf, ext]
  pcases hf with ⟨_, graph, _, rec⟩
  phave members : ∀ u, u ∈ a' ↔ ∃ x, x ∈ h ∧ x ∈ a ∧ valueAt f x u := rec(a, a')[ah, fa]
  phave bh : subset b h
  · pintro x xb
    pexact and_left[and_left[bmem(x), xb]]
  pcases functionOn_restrict(f, h, b)[graph, bh] with ⟨g, gg, values⟩
  pexists g
  pconstructor
  · pconstructor
    · pexact gg
    · pconstructor
      · pintro x y gy
        pcases and_left[values(x, y), gy] with ⟨xb, fx⟩
        pcases and_left[bmem(x), xb] with ⟨xh, xa⟩
        pexact and_right[members(y), ⟨x, xh, xa, fx⟩]
      · pconstructor
        · pintro y ya
          pcases and_left[members(y), ya] with ⟨x, xh, xa, fx⟩
          phave xb : x ∈ b := and_right[bmem(x), ⟨xh, xa⟩]
          pexact ⟨x, xb, and_right[values(x, y), ⟨xb, fx⟩]⟩
        · pconstructor
          · pintro x z y gx gz
            pcases and_left[values(x, y), gx] with ⟨xb, fx⟩
            pcases and_left[values(z, y), gz] with ⟨zb, fz⟩
            pexact injectivity(x)[bh(x)[xb]](z, y)[bh(z)[zb], fx, fz]
          · pintro x z y w gx gz
            pcases and_left[values(x, y), gx] with ⟨xb, fx⟩
            pcases and_left[values(z, w), gz] with ⟨zb, fz⟩
            pexact membership(x, z, y, w)[bh(x)[xb], bh(z)[zb], fx, fz]
  · pexact values

fol_theorem assignment_on_trace_iff : ZF ⊢ ∀ h a b n p,
    (∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a) →
    (assignment b n p ↔ assignment a n p ∧ assignment h n p) := by
  pintro h a b n p bmem
  pconstructor
  · pintro ⟨graph, range⟩
    pconstructor
    · pconstructor
      · pexact graph
      · pintro i x px
        pexact and_right[and_left[bmem(x), range(i, x)[px]]]
    · pconstructor
      · pexact graph
      · pintro i x px
        pexact and_left[and_left[bmem(x), range(i, x)[px]]]
  · pintro ⟨⟨graph, rangeA⟩, ⟨_, rangeH⟩⟩
    pconstructor
    · pexact graph
    · pintro i x px
      pexact and_right[bmem(x), ⟨rangeH(i, x)[px], rangeA(i, x)[px]⟩]

fol_theorem collapseRecursion_section_eq : ZF ⊢
    ∀ h f a b a' g y y' c m n p q e r v,
    collapseRecursion(h, h, f) → y ∈ h → valueAt f y y' →
    (∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a) → witnessClosedSubset(b, a) →
    membershipIsomorphism(g, b, a') →
    (∀ x z, valueAt g x z ↔ x ∈ b ∧ valueAt f x z) →
    finiteOrdinal m → successor m n →
    assignment b m p → assignment a' m q → matchingAssignments(g, p, q) →
    formulaExtension a n e r → formulaExtension a' n e v →
    (∀ x, x ∈ y ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r) →
    (∀ z, z ∈ c ↔ z ∈ a' ∧ ∃ t, prependAssignment q z t ∧ t ∈ v) →
    y' = c := by
  pintro h f a b a' g y y' c m n p q e r v hf yh fy bmem closed iso
  pintro values fm next pb qa matchesRow hr hv ymem cmem
  phave ba : subset b a
  · pintro x xb
    pexact and_right[and_left[bmem(x), xb]]
  pcases formulaExtension_exists_of_formulaExtension(a, n, e, r)[hr](b) with ⟨u, hu⟩
  pcases sectionExistence_provable(b, p, u) with ⟨d, dmem⟩
  phave dTrace : ∀ x, x ∈ d ↔ x ∈ b ∧ x ∈ y :=
      section_trace_of_witnessClosedSubset(..)[ba, closed, pb, hr, hu, ymem, dmem]
  phave dImage : ∀ x z, valueAt g x z → (x ∈ d ↔ z ∈ c) :=
      section_iff_of_membershipIsomorphism(..)[iso, fm, next, pb, qa, matchesRow, hu, hv,
        dmem, cmem]
  pcases hf with ⟨_, _, _, rec⟩
  phave yImage : ∀ z, z ∈ y' ↔ ∃ x, x ∈ h ∧ x ∈ y ∧ valueAt f x z := rec(y, y')[yh, fy]
  papply extensionality(y', c)
  pintro z
  pconstructor
  · pintro zy
    pcases and_left[yImage(z), zy] with ⟨x, xh, xy, fx⟩
    pcases and_left[ymem(x), xy] with ⟨xa, _⟩
    phave xb : x ∈ b := and_right[bmem(x), ⟨xh, xa⟩]
    phave equiv : x ∈ d ↔ z ∈ c := dImage(x, z)[and_right[values(x, z), ⟨xb, fx⟩]]
    pexact and_left[equiv, and_right[dTrace(x), ⟨xb, xy⟩]]
  · pintro zc
    pcases and_left[cmem(z), zc] with ⟨za, _⟩
    pcases iso with ⟨_, _, onto, _, _⟩
    pcases onto(z)[za] with ⟨x, xb, gx⟩
    phave equiv : x ∈ d ↔ z ∈ c := dImage(x, z)[gx]
    pcases and_left[dTrace(x), and_right[equiv, zc]] with ⟨_, xy⟩
    pcases and_left[bmem(x), xb] with ⟨xh, _⟩
    pcases and_left[values(x, z), gx] with ⟨_, fx⟩
    pexact and_right[yImage(z), ⟨x, xh, xy, fx⟩]

/-- If h is extensional and has the required witnesses, its collapse carries the
definable powerset of a to the definable powerset of the image of a. -/
fol_theorem collapseRecursion_definablePowerset : ZF ⊢ ∀ h f a d a' d',
    collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    condensationSuccessorClosed(h) →
    a ∈ h → d ∈ h → definablePowerset a d → valueAt f a a' → valueAt f d d' →
    definablePowerset a' d' := by
  pintro h f a d a' d' hf ext closed ah dh powers fa fd
  pcases closed with ⟨allCases, chooseDefinition, chooseSection⟩
  phave intersection : ∃ b, ∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a := (separate (fun h x => x ∈ a))(h)
  pcases intersection with ⟨b, bmem⟩
  phave wt : witnessClosedSubset(b, a) :=
      witnessClosedSubset_of_counterexampleClosedSubset(b, a)[allCases(a, b)[ah, bmem]]
  pcases membershipIsomorphism_on_trace(h, f, a, a', b)[hf, ext, ah, fa, bmem]
      with ⟨g, iso, values⟩
  pcases and_right[hf] with ⟨graph, _, rec⟩
  phave dImage : ∀ c, c ∈ d' ↔ ∃ y, y ∈ h ∧ y ∈ d ∧ valueAt f y c := rec(d, d')[dh, fd]
  pintro c
  pconstructor
  · pintro cd
    pcases and_left[dImage(c), cd] with ⟨y, yh, yd, fy⟩
    pcases chooseDefinition(a, y)[ah, yh, and_left[powers(y), yd]]
        with ⟨m, p, n, e, r, fm, pa, ph, next, fe, hr, ymem⟩
    phave pb : assignment b m p := and_right[assignment_on_trace_iff(h, a, b, m, p)[bmem], ⟨pa, ph⟩]
    pcases matchingAssignments_exists_right(g, b, a', m, p)[iso, pb] with ⟨q, qa, matchRow⟩
    pcases formulaExtension_exists_of_formulaExtension(a, n, e, r)[hr](a') with ⟨v, hv⟩
    pcases sectionExistence_provable(a', q, v) with ⟨w, wmem⟩
    phave eq : c = w := collapseRecursion_section_eq(..)[hf, yh, fy, bmem, wt, iso, values,
        fm, next, pb, qa, matchRow, hr, hv, ymem, wmem]
    psubst eq
    pexact ⟨m, q, n, e, v, fm, qa, next, fe, hv, wmem⟩
  · pintro ⟨m, q, n, e, v, fm, qa, next, fe, hv, cmem⟩
    pcases matchingAssignments_exists_left(g, b, a', m, q)[iso, qa] with ⟨p, pb, matchRow⟩
    pcases and_left[assignment_on_trace_iff(h, a, b, m, p)[bmem], pb] with ⟨pa, ph⟩
    pcases formulaExtension_exists_of_formulaExtension(a', n, e, v)[hv](a) with ⟨r, hr⟩
    pcases chooseSection(a, m, p, n, e, r)[ah, fm, pa, ph, next, fe, hr] with ⟨y, yh, ymem⟩
    pcases and_right[graph](y)[yh] with ⟨w, fy, _⟩
    phave eq : w = c := collapseRecursion_section_eq(..)[hf, yh, fy, bmem, wt, iso, values,
        fm, next, pb, qa, matchRow, hr, hv, ymem, cmem]
    prw [eq] at fy
    phave yd : y ∈ d := and_right[powers(y), ⟨m, p, n, e, r, fm, pa, next, fe, hr, ymem⟩]
    pexact and_right[dImage(c), ⟨y, yh, yd, fy⟩]

end ZF

end FOL

end
