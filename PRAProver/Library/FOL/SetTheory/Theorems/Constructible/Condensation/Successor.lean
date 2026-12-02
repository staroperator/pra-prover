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
  functionOn(f, a) ∧
    (∀ x y, valueAt(f, x, y) → y ∈ b) ∧
    (∀ y, y ∈ b → ∃ x, x ∈ a ∧ valueAt(f, x, y)) ∧
    (∀ x z y, valueAt(f, x, y) → valueAt(f, z, y) → x = z) ∧
    ∀ x z y w, valueAt(f, x, y) → valueAt(f, z, w) → (x ∈ z ↔ y ∈ w)

/-- The coordinates of the two assignments are paired by f. -/
fol_def matchingAssignments over SetTheory : formula of 3 := fun f s t =>
  ∀ i x y, valueAt(s, i, x) → valueAt(t, i, y) → valueAt(f, x, y)

end SetTheory

namespace ZF

open SetTheory

fol_theorem matchingAssignments_prepend : ZF ⊢ ∀ f p q x y s t,
    matchingAssignments(f, p, q) → valueAt(f, x, y) →
    prependAssignment(p, x, s) → prependAssignment(q, y, t) →
    matchingAssignments(f, s, t) := by
  pintro f p q x y s t matchRow maps left right i u v su tv
  phave l : prependedValue(p, x, i, u)
  · papply left[i, u]
    pexact su
  phave r : prependedValue(q, y, i, v)
  · papply right[i, v]
    pexact tv
  pcases l with ⟨iz, ux⟩ | ⟨j, jstep, pu⟩
  · pcases r with ⟨_, vy⟩ | ⟨k, kstep, _⟩
    · psubst ux
      psubst vy
      pexact maps
    · pexfalso
      papply empty_not_successor[i, k]
      · pexact iz
      · pexact kstep
  · pcases r with ⟨iz, _⟩ | ⟨k, kstep, qv⟩
    · pexfalso
      papply empty_not_successor[i, j]
      · pexact iz
      · pexact jstep
    · phave same : k = j
      · papply successor_inj[k, j, i]
        · pexact kstep
        · pexact jstep
      prw [same] at qv
      papply matchRow[j, u, v]
      · pexact pu
      · pexact qv

fol_theorem matchingAssignments_exists_right : ZF ⊢ ∀ f a b n s,
    membershipIsomorphism(f, a, b) → assignment(a, n, s) →
    ∃ t, assignment(b, n, t) ∧ matchingAssignments(f, s, t) := by
  pintro f a b n s iso sa
  pcases iso with ⟨fa, into, _, _, _⟩
  phave graph : ∃ t, functionOn(t, n) ∧ ∀ i y, valueAt(t, i, y) ↔
      (∃ x, valueAt(s, i, x) ∧ valueAt(f, x, y)) ∧ i ∈ n
  · papply (functionGraph_exists
      (fun i y => ∃ x, valueAt(s, i, x) ∧ valueAt(f, x, y)))[n]
    pintro i hi
    phave point : ∃ x, valueAt(s, i, x)
    · papply assignment_valueAt_exists[a, n, s, i]
      · pexact sa
      · pexact hi
    pcases point with ⟨x, sx⟩
    phave xa : x ∈ a
    · pcases sa with ⟨_, range⟩
      papply range[i, x]
      pexact sx
    phave value : ∃ y, valueAt(f, x, y) ∧ ∀ z, valueAt(f, x, z) → z = y
    · pcases fa with ⟨_, total⟩
      papply total[x]
      pexact xa
    pcases value with ⟨y, fy, unique⟩
    pexists y
    pconstructor
    · pexists x
      pconstructor
      · pexact sx
      · pexact fy
    · pintro z candidate
      pcases candidate with ⟨w, sw, fw⟩
      phave eq : w = x
      · papply valueAt_unique[s, n, i, w, x]
        · pcases sa with ⟨sn, _⟩
          pexact sn
        · pexact hi
        · pexact sw
        · pexact sx
      prw [eq] at fw
      papply unique[z]
      pexact fw
  pcases graph with ⟨t, tn, values⟩
  pexists t
  pconstructor
  · pconstructor
    · pexact tn
    · pintro i y ty
      phave fact : (∃ x, valueAt(s, i, x) ∧ valueAt(f, x, y)) ∧ i ∈ n
      · papply values[i, y]
        pexact ty
      pcases fact with ⟨witness, _⟩
      pcases witness with ⟨x, _, fy⟩
      papply into[x, y]
      pexact fy
  · pintro i x y sx ty
    phave fact : (∃ z, valueAt(s, i, z) ∧ valueAt(f, z, y)) ∧ i ∈ n
    · papply values[i, y]
      pexact ty
    pcases fact with ⟨witness, hi⟩
    pcases witness with ⟨z, sz, fy⟩
    phave eq : x = z
    · papply valueAt_unique[s, n, i, x, z]
      · pcases sa with ⟨sn, _⟩
        pexact sn
      · pexact hi
      · pexact sx
      · pexact sz
    psubst eq
    pexact fy

fol_theorem matchingAssignments_exists_left : ZF ⊢ ∀ f a b n t,
    membershipIsomorphism(f, a, b) → assignment(b, n, t) →
    ∃ s, assignment(a, n, s) ∧ matchingAssignments(f, s, t) := by
  pintro f a b n t iso tb
  pcases iso with ⟨fa, _, onto, inj, _⟩
  phave graph : ∃ s, functionOn(s, n) ∧ ∀ i x, valueAt(s, i, x) ↔
      (∃ y, valueAt(t, i, y) ∧ valueAt(f, x, y)) ∧ i ∈ n
  · papply (functionGraph_exists
      (fun i x => ∃ y, valueAt(t, i, y) ∧ valueAt(f, x, y)))[n]
    pintro i hi
    phave point : ∃ y, valueAt(t, i, y)
    · papply assignment_valueAt_exists[b, n, t, i]
      · pexact tb
      · pexact hi
    pcases point with ⟨y, ty⟩
    phave yb : y ∈ b
    · pcases tb with ⟨_, range⟩
      papply range[i, y]
      pexact ty
    phave preimage : ∃ x, x ∈ a ∧ valueAt(f, x, y)
    · papply onto[y]
      pexact yb
    pcases preimage with ⟨x, _, fx⟩
    pexists x
    pconstructor
    · pexists y
      pconstructor
      · pexact ty
      · pexact fx
    · pintro z candidate
      pcases candidate with ⟨w, tw, fz⟩
      phave eq : w = y
      · papply valueAt_unique[t, n, i, w, y]
        · pcases tb with ⟨tn, _⟩
          pexact tn
        · pexact hi
        · pexact tw
        · pexact ty
      prw [eq] at fz
      papply inj[z, x, y]
      · pexact fz
      · pexact fx
  pcases graph with ⟨s, sn, values⟩
  pexists s
  pconstructor
  · pconstructor
    · pexact sn
    · pintro i x sx
      phave fact : (∃ y, valueAt(t, i, y) ∧ valueAt(f, x, y)) ∧ i ∈ n
      · papply values[i, x]
        pexact sx
      pcases fact with ⟨witness, _⟩
      pcases witness with ⟨y, _, fx⟩
      papply mem_of_valueAt[f, a, x, y]
      · pexact fa
      · pexact fx
  · pintro i x y sx ty
    phave fact : (∃ z, valueAt(t, i, z) ∧ valueAt(f, x, z)) ∧ i ∈ n
    · papply values[i, x]
      pexact sx
    pcases fact with ⟨witness, hi⟩
    pcases witness with ⟨z, tz, fx⟩
    phave eq : y = z
    · papply valueAt_unique[t, n, i, y, z]
      · pcases tb with ⟨tn, _⟩
        pexact tn
      · pexact hi
      · pexact ty
      · pexact tz
    psubst eq
    pexact fx

fol_theorem matchingAssignments_equalEntries_iff : ZF ⊢ ∀ f a b n s t i j,
    membershipIsomorphism(f, a, b) → assignment(a, n, s) → assignment(b, n, t) →
    matchingAssignments(f, s, t) → i ∈ n → j ∈ n →
    (equalEntries(s, i, j) ↔ equalEntries(t, i, j)) := by
  pintro f a b n s t i j iso sa tb matchRow hi hj
  pcases iso with ⟨fa, _, _, inj, _⟩
  pconstructor
  · pintro eq
    pcases eq with ⟨x, sx, sx'⟩
    phave xa : x ∈ a
    · pcases sa with ⟨_, range⟩
      papply range[i, x]
      pexact sx
    phave atI : ∃ y, valueAt(t, i, y)
    · papply assignment_valueAt_exists[b, n, t, i]
      · pexact tb
      · pexact hi
    pcases atI with ⟨y, ty⟩
    phave atJ : ∃ z, valueAt(t, j, z)
    · papply assignment_valueAt_exists[b, n, t, j]
      · pexact tb
      · pexact hj
    pcases atJ with ⟨z, tz⟩
    phave same : z = y
    · papply valueAt_unique[f, a, x, z, y]
      · pexact fa
      · pexact xa
      · papply matchRow[j, x, z]
        · pexact sx'
        · pexact tz
      · papply matchRow[i, x, y]
        · pexact sx
        · pexact ty
    prw [same] at tz
    pexists y
    pconstructor
    · pexact ty
    · pexact tz
  · pintro eq
    pcases eq with ⟨y, ty, ty'⟩
    phave atI : ∃ x, valueAt(s, i, x)
    · papply assignment_valueAt_exists[a, n, s, i]
      · pexact sa
      · pexact hi
    pcases atI with ⟨x, sx⟩
    phave atJ : ∃ z, valueAt(s, j, z)
    · papply assignment_valueAt_exists[a, n, s, j]
      · pexact sa
      · pexact hj
    pcases atJ with ⟨z, sz⟩
    phave same : z = x
    · papply inj[z, x, y]
      · papply matchRow[j, z, y]
        · pexact sz
        · pexact ty'
      · papply matchRow[i, x, y]
        · pexact sx
        · pexact ty
    prw [same] at sz
    pexists x
    pconstructor
    · pexact sx
    · pexact sz

fol_theorem matchingAssignments_memberEntries_iff : ZF ⊢ ∀ f a b n s t i j,
    membershipIsomorphism(f, a, b) → assignment(a, n, s) → assignment(b, n, t) →
    matchingAssignments(f, s, t) → i ∈ n → j ∈ n →
    (memberEntries(s, i, j) ↔ memberEntries(t, i, j)) := by
  pintro f a b n s t i j iso sa tb matchRow hi hj
  pcases iso with ⟨_, _, _, _, mem⟩
  pconstructor
  · pintro entry
    pcases entry with ⟨x, z, sx, sz, xz⟩
    phave atI : ∃ y, valueAt(t, i, y)
    · papply assignment_valueAt_exists[b, n, t, i]
      · pexact tb
      · pexact hi
    pcases atI with ⟨y, ty⟩
    phave atJ : ∃ w, valueAt(t, j, w)
    · papply assignment_valueAt_exists[b, n, t, j]
      · pexact tb
      · pexact hj
    pcases atJ with ⟨w, tw⟩
    phave equiv : x ∈ z ↔ y ∈ w
    · papply mem[x, z, y, w]
      · papply matchRow[i, x, y]
        · pexact sx
        · pexact ty
      · papply matchRow[j, z, w]
        · pexact sz
        · pexact tw
    pexists y
    pexists w
    pconstructor
    · pexact ty
    · pconstructor
      · pexact tw
      · papply equiv
        pexact xz
  · pintro entry
    pcases entry with ⟨y, w, ty, tw, yw⟩
    phave atI : ∃ x, valueAt(s, i, x)
    · papply assignment_valueAt_exists[a, n, s, i]
      · pexact sa
      · pexact hi
    pcases atI with ⟨x, sx⟩
    phave atJ : ∃ z, valueAt(s, j, z)
    · papply assignment_valueAt_exists[a, n, s, j]
      · pexact sa
      · pexact hj
    pcases atJ with ⟨z, sz⟩
    phave equiv : x ∈ z ↔ y ∈ w
    · papply mem[x, z, y, w]
      · papply matchRow[i, x, y]
        · pexact sx
        · pexact ty
      · papply matchRow[j, z, w]
        · pexact sz
        · pexact tw
    pexists x
    pexists z
    pconstructor
    · pexact sx
    · pconstructor
      · pexact sz
      · papply equiv
        pexact yw

/-- A membership isomorphism takes the truth set of each formula to the truth set of the
same code on the other domain by mapping the assignment rows coordinate by coordinate. -/
fol_theorem formulaExtension_of_membershipIsomorphism : ZF ⊢
    ∀ a n e r, formulaExtension(a, n, e, r) → ∀ b f, membershipIsomorphism(f, a, b) →
      ∃ v, formulaExtension(b, n, e, v) ∧
        ∀ s t, assignment(a, n, s) → assignment(b, n, t) → matchingAssignments(f, s, t) →
          (s ∈ r ↔ t ∈ v) := by
  papply (formulaExtension_induction (fun a n e r =>
    ∀ b f, membershipIsomorphism(f, a, b) → ∃ v, formulaExtension(b, n, e, v) ∧
      ∀ s t, assignment(a, n, s) → assignment(b, n, t) → matchingAssignments(f, s, t) →
        (s ∈ r ↔ t ∈ v)))
  pintro a n e r h fn rule ih b f iso
  phave ops : emptyEvaluation(b, n, e) ∧ equalEvaluation(b, n, e) ∧
      memberEvaluation(b, n, e) ∧ impEvaluation(b, n, e) ∧ allEvaluation(b, n, e)
  · papply evaluationOperations_provable[b, n, e]
    pexact fn
  pcases ops with ⟨emptyOp, equalOp, memOp, impOp, allOp⟩
  pcases rule with bot | equal | member | impl | all
  · pcases bot with ⟨zero, empty⟩
    pexists e
    pconstructor
    · papply emptyOp
      pexact zero
    · pintro s t sa tb matchRow
      pconstructor
      · pintro sr
        pexfalso
        papply empty[s]
        pexact sr
      · pintro te
        pexfalso
        papply zero[t]
        pexact te
  · pcases equal with ⟨i, j, code, hi, hj, truth⟩
    phave eval : ∃ v, formulaExtension(b, n, e, v) ∧
        ∀ t, t ∈ v ↔ assignment(b, n, t) ∧ equalEntries(t, i, j)
    · papply equalOp[i, j]
      · pexact code
      · pexact hi
      · pexact hj
    pcases eval with ⟨v, hv, other⟩
    pexists v
    pconstructor
    · pexact hv
    · pintro s t sa tb matchRow
      phave agree : equalEntries(s, i, j) ↔ equalEntries(t, i, j)
      · papply matchingAssignments_equalEntries_iff[f, a, b, n, s, t, i, j]
        · pexact iso
        · pexact sa
        · pexact tb
        · pexact matchRow
        · pexact hi
        · pexact hj
      pconstructor
      · pintro sr
        phave test : assignment(a, n, s) ∧ equalEntries(s, i, j)
        · papply truth[s]
          pexact sr
        pcases test with ⟨_, holds⟩
        papply other[t]
        pconstructor
        · pexact tb
        · papply agree
          pexact holds
      · pintro tv
        phave test : assignment(b, n, t) ∧ equalEntries(t, i, j)
        · papply other[t]
          pexact tv
        pcases test with ⟨_, holds⟩
        papply truth[s]
        pconstructor
        · pexact sa
        · papply agree
          pexact holds
  · pcases member with ⟨i, j, code, hi, hj, truth⟩
    phave eval : ∃ v, formulaExtension(b, n, e, v) ∧
        ∀ t, t ∈ v ↔ assignment(b, n, t) ∧ memberEntries(t, i, j)
    · papply memOp[i, j]
      · pexact code
      · pexact hi
      · pexact hj
    pcases eval with ⟨v, hv, other⟩
    pexists v
    pconstructor
    · pexact hv
    · pintro s t sa tb matchRow
      phave agree : memberEntries(s, i, j) ↔ memberEntries(t, i, j)
      · papply matchingAssignments_memberEntries_iff[f, a, b, n, s, t, i, j]
        · pexact iso
        · pexact sa
        · pexact tb
        · pexact matchRow
        · pexact hi
        · pexact hj
      pconstructor
      · pintro sr
        phave test : assignment(a, n, s) ∧ memberEntries(s, i, j)
        · papply truth[s]
          pexact sr
        pcases test with ⟨_, holds⟩
        papply other[t]
        pconstructor
        · pexact tb
        · papply agree
          pexact holds
      · pintro tv
        phave test : assignment(b, n, t) ∧ memberEntries(t, i, j)
        · papply other[t]
          pexact tv
        pcases test with ⟨_, holds⟩
        papply truth[s]
        pconstructor
        · pexact sa
        · papply agree
          pexact holds
  · pcases impl with ⟨p, q, u, v, code, left, right, truth⟩
    phave smaller : p ∈ e ∧ q ∈ e
    · papply impCode_children_mem[p, q, e]
      pexact code
    pcases smaller with ⟨pe, qe⟩
    phave prevLeft : ∀ c g, membershipIsomorphism(g, a, c) →
        ∃ j, formulaExtension(c, n, p, j) ∧
          ∀ s t, assignment(a, n, s) → assignment(c, n, t) → matchingAssignments(g, s, t) →
            (s ∈ u ↔ t ∈ j)
    · papply ih[n, p, u]
      · pexact left
      · pexact pe
    phave prevRight : ∀ c g, membershipIsomorphism(g, a, c) →
        ∃ k, formulaExtension(c, n, q, k) ∧
          ∀ s t, assignment(a, n, s) → assignment(c, n, t) → matchingAssignments(g, s, t) →
            (s ∈ v ↔ t ∈ k)
    · papply ih[n, q, v]
      · pexact right
      · pexact qe
    phave leftEval : ∃ j, formulaExtension(b, n, p, j) ∧
        ∀ s t, assignment(a, n, s) → assignment(b, n, t) → matchingAssignments(f, s, t) →
          (s ∈ u ↔ t ∈ j)
    · papply prevLeft[b, f]
      pexact iso
    phave rightEval : ∃ k, formulaExtension(b, n, q, k) ∧
        ∀ s t, assignment(a, n, s) → assignment(b, n, t) → matchingAssignments(f, s, t) →
          (s ∈ v ↔ t ∈ k)
    · papply prevRight[b, f]
      pexact iso
    pcases leftEval with ⟨j, hj, compareLeft⟩
    pcases rightEval with ⟨k, hk, compareRight⟩
    phave eval : ∃ z, formulaExtension(b, n, e, z) ∧
        ∀ t, t ∈ z ↔ assignment(b, n, t) ∧ (t ∈ j → t ∈ k)
    · papply impOp[p, q, j, k]
      · pexact code
      · pexact hj
      · pexact hk
    pcases eval with ⟨z, hz, other⟩
    pexists z
    pconstructor
    · pexact hz
    · pintro s t sa tb matchRow
      phave lj : s ∈ u ↔ t ∈ j
      · papply compareLeft[s, t]
        · pexact sa
        · pexact tb
        · pexact matchRow
      phave rk : s ∈ v ↔ t ∈ k
      · papply compareRight[s, t]
        · pexact sa
        · pexact tb
        · pexact matchRow
      pconstructor
      · pintro sr
        phave test : assignment(a, n, s) ∧ (s ∈ u → s ∈ v)
        · papply truth[s]
          pexact sr
        pcases test with ⟨_, implies⟩
        papply other[t]
        pconstructor
        · pexact tb
        · pintro tj
          papply rk
          papply implies
          papply lj
          pexact tj
      · pintro tz
        phave test : assignment(b, n, t) ∧ (t ∈ j → t ∈ k)
        · papply other[t]
          pexact tz
        pcases test with ⟨_, implies⟩
        papply truth[s]
        pconstructor
        · pexact sa
        · pintro su
          papply rk
          papply implies
          papply lj
          pexact su
  · pcases all with ⟨p, m, u, code, next, child, truth⟩
    phave prev : ∀ c g, membershipIsomorphism(g, a, c) →
        ∃ v, formulaExtension(c, m, p, v) ∧
          ∀ s t, assignment(a, m, s) → assignment(c, m, t) → matchingAssignments(g, s, t) →
            (s ∈ u ↔ t ∈ v)
    · papply ih[m, p, u]
      · pexact child
      · papply allCode_child_mem[p, e]
        pexact code
    phave childEval : ∃ v, formulaExtension(b, m, p, v) ∧
        ∀ s t, assignment(a, m, s) → assignment(b, m, t) → matchingAssignments(f, s, t) →
          (s ∈ u ↔ t ∈ v)
    · papply prev[b, f]
      pexact iso
    pcases childEval with ⟨v, hv, compare⟩
    phave eval : ∃ z, formulaExtension(b, n, e, z) ∧
        ∀ t, t ∈ z ↔ assignment(b, n, t) ∧ (∀ y w, y ∈ b → prependAssignment(t, y, w) →
          assignment(b, m, w) → w ∈ v)
    · papply allOp[p, m, v]
      · pexact code
      · pexact next
      · pexact hv
    pcases eval with ⟨z, hz, other⟩
    pcases iso with ⟨fa, into, onto, _, _⟩
    pexists z
    pconstructor
    · pexact hz
    · pintro s t sa tb matchRow
      pconstructor
      · pintro sr
        phave test : assignment(a, n, s) ∧ (∀ x w, x ∈ a → prependAssignment(s, x, w) →
            assignment(a, m, w) → w ∈ u)
        · papply truth[s]
          pexact sr
        pcases test with ⟨_, allRows⟩
        papply other[t]
        pconstructor
        · pexact tb
        · pintro y w yb tc wb
          phave preimage : ∃ x, x ∈ a ∧ valueAt(f, x, y)
          · papply onto[y]
            pexact yb
          pcases preimage with ⟨x, xa, fxy⟩
          phave ar : ∃ l, assignment(a, m, l) ∧ prependAssignment(s, x, l)
          · papply prependAssignment_exists[a, n, m, s, x]
            · pexact fn
            · pexact next
            · pexact sa
            · pexact xa
          pcases ar with ⟨l, la, sc⟩
          phave equiv : l ∈ u ↔ w ∈ v
          · papply compare[l, w]
            · pexact la
            · pexact wb
            · papply matchingAssignments_prepend[f, s, t, x, y, l, w]
              · pexact matchRow
              · pexact fxy
              · pexact sc
              · pexact tc
          papply equiv
          papply allRows[x, l]
          · pexact xa
          · pexact sc
          · pexact la
      · pintro tz
        phave test : assignment(b, n, t) ∧ (∀ y w, y ∈ b → prependAssignment(t, y, w) →
            assignment(b, m, w) → w ∈ v)
        · papply other[t]
          pexact tz
        pcases test with ⟨_, allRows⟩
        papply truth[s]
        pconstructor
        · pexact sa
        · pintro x l xa sc la
          phave image : ∃ y, valueAt(f, x, y) ∧ ∀ z, valueAt(f, x, z) → z = y
          · pcases fa with ⟨_, total⟩
            papply total[x]
            pexact xa
          pcases image with ⟨y, fxy, _⟩
          phave yb : y ∈ b
          · papply into[x, y]
            pexact fxy
          phave br : ∃ w, assignment(b, m, w) ∧ prependAssignment(t, y, w)
          · papply prependAssignment_exists[b, n, m, t, y]
            · pexact fn
            · pexact next
            · pexact tb
            · pexact yb
          pcases br with ⟨w, wb, tc⟩
          phave equiv : l ∈ u ↔ w ∈ v
          · papply compare[l, w]
            · pexact la
            · pexact wb
            · papply matchingAssignments_prepend[f, s, t, x, y, l, w]
              · pexact matchRow
              · pexact fxy
              · pexact sc
              · pexact tc
          papply equiv
          papply allRows[y, w]
          · pexact yb
          · pexact tc
          · pexact wb

/-- With matching parameters, a section and its image have the same membership test. -/
fol_theorem section_iff_of_membershipIsomorphism : ZF ⊢
    ∀ f a b m n p q e r v d c, membershipIsomorphism(f, a, b) →
    finiteOrdinal(m) → successor(m, n) →
    assignment(a, m, p) → assignment(b, m, q) → matchingAssignments(f, p, q) →
    formulaExtension(a, n, e, r) → formulaExtension(b, n, e, v) →
    (∀ x, x ∈ d ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)) →
    (∀ y, y ∈ c ↔ y ∈ b ∧ (∃ t, prependAssignment(q, y, t) ∧ t ∈ v)) →
    ∀ x y, valueAt(f, x, y) → (x ∈ d ↔ y ∈ c) := by
  pintro f a b m n p q e r v d c iso fm next pa qb matchRow hr hv dmem cmem
  phave existsEval : ∃ w, formulaExtension(b, n, e, w) ∧
      ∀ s t, assignment(a, n, s) → assignment(b, n, t) → matchingAssignments(f, s, t) →
        (s ∈ r ↔ t ∈ w)
  · phave atB : ∀ z g, membershipIsomorphism(g, a, z) →
        ∃ w, formulaExtension(z, n, e, w) ∧
          ∀ s t, assignment(a, n, s) → assignment(z, n, t) → matchingAssignments(g, s, t) →
            (s ∈ r ↔ t ∈ w)
    · papply formulaExtension_of_membershipIsomorphism[a, n, e, r]
      pexact hr
    papply atB[b, f]
    pexact iso
  pcases existsEval with ⟨w, hw, compare⟩
  phave wv : w = v
  · papply formulaExtension_unique[b, n, e, w, v]
    · pexact hw
    · pexact hv
  prw [wv] at compare
  pcases iso with ⟨fa, into, _, _, _⟩
  pintro x y fxy
  phave xa : x ∈ a
  · papply mem_of_valueAt[f, a, x, y]
    · pexact fa
    · pexact fxy
  phave yb : y ∈ b
  · papply into[x, y]
    pexact fxy
  pconstructor
  · pintro xd
    phave row : x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)
    · papply dmem[x]
      pexact xd
    pcases row with ⟨_, s, ps, sr⟩
    phave sa : assignment(a, n, s)
    · phave every : ∀ z, z ∈ r → assignment(a, n, z)
      · papply assignment_of_mem_formulaExtension[a, n, e, r]
        pexact hr
      papply every[s]
      pexact sr
    phave other : ∃ t, assignment(b, n, t) ∧ prependAssignment(q, y, t)
    · papply prependAssignment_exists[b, m, n, q, y]
      · pexact fm
      · pexact next
      · pexact qb
      · pexact yb
    pcases other with ⟨t, tb, qt⟩
    phave equiv : s ∈ r ↔ t ∈ v
    · papply compare[s, t]
      · pexact sa
      · pexact tb
      · papply matchingAssignments_prepend[f, p, q, x, y, s, t]
        · pexact matchRow
        · pexact fxy
        · pexact ps
        · pexact qt
    papply cmem[y]
    pconstructor
    · pexact yb
    · pexists t
      pconstructor
      · pexact qt
      · papply equiv
        pexact sr
  · pintro yc
    phave row : y ∈ b ∧ (∃ t, prependAssignment(q, y, t) ∧ t ∈ v)
    · papply cmem[y]
      pexact yc
    pcases row with ⟨_, t, qt, tv⟩
    phave tb : assignment(b, n, t)
    · phave every : ∀ z, z ∈ v → assignment(b, n, z)
      · papply assignment_of_mem_formulaExtension[b, n, e, v]
        pexact hv
      papply every[t]
      pexact tv
    phave other : ∃ s, assignment(a, n, s) ∧ prependAssignment(p, x, s)
    · papply prependAssignment_exists[a, m, n, p, x]
      · pexact fm
      · pexact next
      · pexact pa
      · pexact xa
    pcases other with ⟨s, sa, ps⟩
    phave equiv : s ∈ r ↔ t ∈ v
    · papply compare[s, t]
      · pexact sa
      · pexact tb
      · papply matchingAssignments_prepend[f, p, q, x, y, s, t]
        · pexact matchRow
        · pexact fxy
        · pexact ps
        · pexact qt
    papply dmem[x]
    pconstructor
    · pexact xa
    · pexists s
      pconstructor
      · pexact ps
      · papply equiv
        pexact tv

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
  (∀ a y, a ∈ h → y ∈ h → definableSubset(a, y) →
    ∃ m p n e r, finiteOrdinal(m) ∧ assignment(a, m, p) ∧ assignment(h, m, p) ∧
      successor(m, n) ∧ finiteOrdinal(e) ∧ formulaExtension(a, n, e, r) ∧
      (∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r))) ∧
  ∀ a m p n e r, a ∈ h → finiteOrdinal(m) → assignment(a, m, p) → assignment(h, m, p) →
    successor(m, n) → finiteOrdinal(e) → formulaExtension(a, n, e, r) →
    ∃ y, y ∈ h ∧ (∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r))

end SetTheory

namespace ZF

open SetTheory

fol_theorem membershipIsomorphism_on_trace : ZF ⊢ ∀ h f a a' b,
    collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    a ∈ h → valueAt(f, a, a') → (∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a) →
    ∃ g, membershipIsomorphism(g, b, a') ∧
      ∀ x y, valueAt(g, x, y) ↔ (x ∈ b ∧ valueAt(f, x, y)) := by
  pintro h f a a' b hf ext ah fa bmem
  phave injectivity : ∀ x, x ∈ h → ∀ y u, y ∈ h → valueAt(f, x, u) → valueAt(f, y, u) → x = y
  · papply collapseRecursion_injective[h, f]
    · pexact hf
    · pexact ext
  phave membership : ∀ x z y w, x ∈ h → z ∈ h → valueAt(f, x, y) → valueAt(f, z, w) →
      (x ∈ z ↔ y ∈ w)
  · papply collapseRecursion_mem_iff[h, f]
    · pexact hf
    · pexact ext
  pcases hf with ⟨_, graph, _, rec⟩
  phave members : ∀ u, u ∈ a' ↔ ∃ x, x ∈ h ∧ x ∈ a ∧ valueAt(f, x, u)
  · papply rec[a, a']
    · pexact ah
    · pexact fa
  phave bh : subset(b, h)
  · pintro x xb
    phave both : x ∈ h ∧ x ∈ a
    · papply bmem[x]
      pexact xb
    pcases both with ⟨xh, _⟩
    pexact xh
  phave restriction : ∃ g, functionOn(g, b) ∧ ∀ x y,
      valueAt(g, x, y) ↔ (x ∈ b ∧ valueAt(f, x, y))
  · papply functionOn_restrict[f, h, b]
    · pexact graph
    · pexact bh
  pcases restriction with ⟨g, gg, values⟩
  pexists g
  pconstructor
  · pconstructor
    · pexact gg
    · pconstructor
      · pintro x y gy
        phave atG : x ∈ b ∧ valueAt(f, x, y)
        · papply values[x, y]
          pexact gy
        pcases atG with ⟨xb, fx⟩
        phave both : x ∈ h ∧ x ∈ a
        · papply bmem[x]
          pexact xb
        pcases both with ⟨xh, xa⟩
        papply members[y]
        pexists x
        pconstructor
        · pexact xh
        · pconstructor
          · pexact xa
          · pexact fx
      · pconstructor
        · pintro y ya
          phave preimage : ∃ x, x ∈ h ∧ x ∈ a ∧ valueAt(f, x, y)
          · papply members[y]
            pexact ya
          pcases preimage with ⟨x, xh, xa, fx⟩
          phave xb : x ∈ b
          · papply bmem[x]
            pconstructor
            · pexact xh
            · pexact xa
          pexists x
          pconstructor
          · pexact xb
          · papply values[x, y]
            pconstructor
            · pexact xb
            · pexact fx
        · pconstructor
          · pintro x z y gx gz
            phave atX : x ∈ b ∧ valueAt(f, x, y)
            · papply values[x, y]
              pexact gx
            phave atZ : z ∈ b ∧ valueAt(f, z, y)
            · papply values[z, y]
              pexact gz
            pcases atX with ⟨xb, fx⟩
            pcases atZ with ⟨zb, fz⟩
            phave inject : ∀ v u, v ∈ h → valueAt(f, x, u) → valueAt(f, v, u) → x = v
            · papply injectivity[x]
              papply bh[x]
              pexact xb
            papply inject[z, y]
            · papply bh[z]
              pexact zb
            · pexact fx
            · pexact fz
          · pintro x z y w gx gz
            phave atX : x ∈ b ∧ valueAt(f, x, y)
            · papply values[x, y]
              pexact gx
            phave atZ : z ∈ b ∧ valueAt(f, z, w)
            · papply values[z, w]
              pexact gz
            pcases atX with ⟨xb, fx⟩
            pcases atZ with ⟨zb, fz⟩
            papply membership[x, z, y, w]
            · papply bh[x]
              pexact xb
            · papply bh[z]
              pexact zb
            · pexact fx
            · pexact fz
  · pexact values

fol_theorem assignment_on_trace_iff : ZF ⊢ ∀ h a b n p,
    (∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a) →
    (assignment(b, n, p) ↔ assignment(a, n, p) ∧ assignment(h, n, p)) := by
  pintro h a b n p bmem
  pconstructor
  · pintro row
    pcases row with ⟨graph, range⟩
    pconstructor
    · pconstructor
      · pexact graph
      · pintro i x px
        phave both : x ∈ h ∧ x ∈ a
        · papply bmem[x]
          papply range[i, x]
          pexact px
        pcases both with ⟨_, xa⟩
        pexact xa
    · pconstructor
      · pexact graph
      · pintro i x px
        phave both : x ∈ h ∧ x ∈ a
        · papply bmem[x]
          papply range[i, x]
          pexact px
        pcases both with ⟨xh, _⟩
        pexact xh
  · pintro rows
    pcases rows with ⟨pa, ph⟩
    pcases pa with ⟨graph, rangeA⟩
    pcases ph with ⟨_, rangeH⟩
    pconstructor
    · pexact graph
    · pintro i x px
      papply bmem[x]
      pconstructor
      · papply rangeH[i, x]
        pexact px
      · papply rangeA[i, x]
        pexact px

fol_theorem collapseRecursion_section_eq : ZF ⊢
    ∀ h f a b a' g y y' c m n p q e r v,
    collapseRecursion(h, h, f) → y ∈ h → valueAt(f, y, y') →
    (∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a) → witnessClosedSubset(b, a) →
    membershipIsomorphism(g, b, a') →
    (∀ x z, valueAt(g, x, z) ↔ x ∈ b ∧ valueAt(f, x, z)) →
    finiteOrdinal(m) → successor(m, n) →
    assignment(b, m, p) → assignment(a', m, q) → matchingAssignments(g, p, q) →
    formulaExtension(a, n, e, r) → formulaExtension(a', n, e, v) →
    (∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)) →
    (∀ z, z ∈ c ↔ z ∈ a' ∧ (∃ t, prependAssignment(q, z, t) ∧ t ∈ v)) →
    y' = c := by
  pintro h f a b a' g y y' c m n p q e r v hf yh fy bmem closed iso
  pintro values fm next pb qa matchesRow hr hv ymem cmem
  phave ba : subset(b, a)
  · pintro x xb
    phave both : x ∈ h ∧ x ∈ a
    · papply bmem[x]
      pexact xb
    pcases both with ⟨_, xa⟩
    pexact xa
  phave eval : ∃ u, formulaExtension(b, n, e, u)
  · phave any : ∀ z, ∃ u, formulaExtension(z, n, e, u)
    · papply formulaExtension_exists_of_formulaExtension[a, n, e, r]
      pexact hr
    papply any[b]
  pcases eval with ⟨u, hu⟩
  pcases sectionExistence_provable[b, p, u] with ⟨d, dmem⟩
  phave dTrace : ∀ x, x ∈ d ↔ x ∈ b ∧ x ∈ y
  · papply section_trace_of_witnessClosedSubset[a, b, m, n, p, e, r, u, y, d]
    · pexact ba
    · pexact closed
    · pexact pb
    · pexact hr
    · pexact hu
    · pexact ymem
    · pexact dmem
  phave dImage : ∀ x z, valueAt(g, x, z) → (x ∈ d ↔ z ∈ c)
  · papply section_iff_of_membershipIsomorphism[g, b, a', m, n, p, q, e, u, v, d, c]
    · pexact iso
    · pexact fm
    · pexact next
    · pexact pb
    · pexact qa
    · pexact matchesRow
    · pexact hu
    · pexact hv
    · pexact dmem
    · pexact cmem
  pcases hf with ⟨_, _, _, rec⟩
  phave yImage : ∀ z, z ∈ y' ↔ ∃ x, x ∈ h ∧ x ∈ y ∧ valueAt(f, x, z)
  · papply rec[y, y']
    · pexact yh
    · pexact fy
  papply extensionality[y', c]
  pintro z
  pconstructor
  · pintro zy
    phave preimage : ∃ x, x ∈ h ∧ x ∈ y ∧ valueAt(f, x, z)
    · papply yImage[z]
      pexact zy
    pcases preimage with ⟨x, xh, xy, fx⟩
    phave data : x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)
    · papply ymem[x]
      pexact xy
    pcases data with ⟨xa, _⟩
    phave xb : x ∈ b
    · papply bmem[x]
      pconstructor
      · pexact xh
      · pexact xa
    phave equiv : x ∈ d ↔ z ∈ c
    · papply dImage[x, z]
      papply values[x, z]
      pconstructor
      · pexact xb
      · pexact fx
    papply equiv
    papply dTrace[x]
    pconstructor
    · pexact xb
    · pexact xy
  · pintro zc
    phave data : z ∈ a' ∧ (∃ t, prependAssignment(q, z, t) ∧ t ∈ v)
    · papply cmem[z]
      pexact zc
    pcases data with ⟨za, _⟩
    phave preimage : ∃ x, x ∈ b ∧ valueAt(g, x, z)
    · pcases iso with ⟨_, _, onto, _, _⟩
      papply onto[z]
      pexact za
    pcases preimage with ⟨x, xb, gx⟩
    phave equiv : x ∈ d ↔ z ∈ c
    · papply dImage[x, z]
      pexact gx
    phave xdata : x ∈ b ∧ x ∈ y
    · papply dTrace[x]
      papply equiv
      pexact zc
    pcases xdata with ⟨_, xy⟩
    phave source : x ∈ h ∧ x ∈ a
    · papply bmem[x]
      pexact xb
    pcases source with ⟨xh, _⟩
    phave value : x ∈ b ∧ valueAt(f, x, z)
    · papply values[x, z]
      pexact gx
    pcases value with ⟨_, fx⟩
    papply yImage[z]
    pexists x
    pconstructor
    · pexact xh
    · pconstructor
      · pexact xy
      · pexact fx

/-- If h is extensional and has the required witnesses, its collapse carries the
definable powerset of a to the definable powerset of the image of a. -/
fol_theorem collapseRecursion_definablePowerset : ZF ⊢ ∀ h f a d a' d',
    collapseRecursion(h, h, f) →
    (∀ x y, x ∈ h → y ∈ h → (∀ z, z ∈ h → (z ∈ x ↔ z ∈ y)) → x = y) →
    condensationSuccessorClosed(h) →
    a ∈ h → d ∈ h → definablePowerset(a, d) → valueAt(f, a, a') → valueAt(f, d, d') →
    definablePowerset(a', d') := by
  pintro h f a d a' d' hf ext closed ah dh powers fa fd
  pcases closed with ⟨allCases, chooseDefinition, chooseSection⟩
  phave intersection : ∃ b, ∀ x, x ∈ b ↔ x ∈ h ∧ x ∈ a
  · papply (separate (fun h x => x ∈ a))[h]
  pcases intersection with ⟨b, bmem⟩
  phave cw : counterexampleClosedSubset(b, a)
  · papply allCases[a, b]
    · pexact ah
    · pexact bmem
  phave wt : witnessClosedSubset(b, a)
  · papply witnessClosedSubset_of_counterexampleClosedSubset[b, a]
    pexact cw
  phave restriction : ∃ g, membershipIsomorphism(g, b, a') ∧
      ∀ x y, valueAt(g, x, y) ↔ x ∈ b ∧ valueAt(f, x, y)
  · papply membershipIsomorphism_on_trace[h, f, a, a', b]
    · pexact hf
    · pexact ext
    · pexact ah
    · pexact fa
    · pexact bmem
  pcases restriction with ⟨g, iso, values⟩
  phave graphData : collapseRecursion(h, h, f)
  · pexact hf
  pcases graphData with ⟨_, graph, _, rec⟩
  phave dImage : ∀ c, c ∈ d' ↔ ∃ y, y ∈ h ∧ y ∈ d ∧ valueAt(f, y, c)
  · papply rec[d, d']
    · pexact dh
    · pexact fd
  pintro c
  pconstructor
  · pintro cd
    phave preimage : ∃ y, y ∈ h ∧ y ∈ d ∧ valueAt(f, y, c)
    · papply dImage[c]
      pexact cd
    pcases preimage with ⟨y, yh, yd, fy⟩
    phave form : ∃ m p n e r, finiteOrdinal(m) ∧ assignment(a, m, p) ∧
        assignment(h, m, p) ∧ successor(m, n) ∧ finiteOrdinal(e) ∧
        formulaExtension(a, n, e, r) ∧
        ∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)
    · papply chooseDefinition[a, y]
      · pexact ah
      · pexact yh
      · papply powers[y]
        pexact yd
    pcases form with ⟨m, p, n, e, r, fm, pa, ph, next, fe, hr, ymem⟩
    phave traceRows : assignment(b, m, p) ↔ assignment(a, m, p) ∧ assignment(h, m, p)
    · papply assignment_on_trace_iff[h, a, b, m, p]
      pexact bmem
    phave pb : assignment(b, m, p)
    · papply traceRows
      pconstructor
      · pexact pa
      · pexact ph
    phave other : ∃ q, assignment(a', m, q) ∧ matchingAssignments(g, p, q)
    · papply matchingAssignments_exists_right[g, b, a', m, p]
      · pexact iso
      · pexact pb
    pcases other with ⟨q, qa, matchRow⟩
    phave eval : ∃ v, formulaExtension(a', n, e, v)
    · phave every : ∀ z, ∃ v, formulaExtension(z, n, e, v)
      · papply formulaExtension_exists_of_formulaExtension[a, n, e, r]
        pexact hr
      papply every[a']
    pcases eval with ⟨v, hv⟩
    pcases sectionExistence_provable[a', q, v] with ⟨w, wmem⟩
    phave eq : c = w
    · papply collapseRecursion_section_eq[h, f, a, b, a', g, y, c, w, m, n, p, q, e, r, v]
      · pexact hf
      · pexact yh
      · pexact fy
      · pexact bmem
      · pexact wt
      · pexact iso
      · pexact values
      · pexact fm
      · pexact next
      · pexact pb
      · pexact qa
      · pexact matchRow
      · pexact hr
      · pexact hv
      · pexact ymem
      · pexact wmem
    psubst eq
    pexists m
    pexists q
    pexists n
    pexists e
    pexists v
    pconstructor
    · pexact fm
    · pconstructor
      · pexact qa
      · pconstructor
        · pexact next
        · pconstructor
          · pexact fe
          · pconstructor
            · pexact hv
            · pexact wmem
  · pintro definable
    pcases definable with ⟨m, q, n, e, v, fm, qa, next, fe, hv, cmem⟩
    phave other : ∃ p, assignment(b, m, p) ∧ matchingAssignments(g, p, q)
    · papply matchingAssignments_exists_left[g, b, a', m, q]
      · pexact iso
      · pexact qa
    pcases other with ⟨p, pb, matchRow⟩
    phave assignments : assignment(a, m, p) ∧ assignment(h, m, p)
    · phave traceRows : assignment(b, m, p) ↔ assignment(a, m, p) ∧ assignment(h, m, p)
      · papply assignment_on_trace_iff[h, a, b, m, p]
        pexact bmem
      papply traceRows
      pexact pb
    pcases assignments with ⟨pa, ph⟩
    phave eval : ∃ r, formulaExtension(a, n, e, r)
    · phave every : ∀ z, ∃ r, formulaExtension(z, n, e, r)
      · papply formulaExtension_exists_of_formulaExtension[a', n, e, v]
        pexact hv
      papply every[a]
    pcases eval with ⟨r, hr⟩
    phave chosen : ∃ y, y ∈ h ∧
        ∀ x, x ∈ y ↔ x ∈ a ∧ (∃ s, prependAssignment(p, x, s) ∧ s ∈ r)
    · papply chooseSection[a, m, p, n, e, r]
      · pexact ah
      · pexact fm
      · pexact pa
      · pexact ph
      · pexact next
      · pexact fe
      · pexact hr
    pcases chosen with ⟨y, yh, ymem⟩
    phave image : ∃ w, valueAt(f, y, w) ∧ ∀ z, valueAt(f, y, z) → z = w
    · pcases graph with ⟨_, total⟩
      papply total[y]
      pexact yh
    pcases image with ⟨w, fy, _⟩
    phave eq : w = c
    · papply collapseRecursion_section_eq[h, f, a, b, a', g, y, w, c, m, n, p, q, e, r, v]
      · pexact hf
      · pexact yh
      · pexact fy
      · pexact bmem
      · pexact wt
      · pexact iso
      · pexact values
      · pexact fm
      · pexact next
      · pexact pb
      · pexact qa
      · pexact matchRow
      · pexact hr
      · pexact hv
      · pexact ymem
      · pexact cmem
    prw [eq] at fy
    papply dImage[c]
    pexists y
    pconstructor
    · pexact yh
    · pconstructor
      · papply powers[y]
        pexists m
        pexists p
        pexists n
        pexists e
        pexists r
        pconstructor
        · pexact fm
        · pconstructor
          · pexact pa
          · pconstructor
            · pexact next
            · pconstructor
              · pexact fe
              · pconstructor
                · pexact hr
                · pexact ymem
      · pexact fy

end ZF

end FOL

end
