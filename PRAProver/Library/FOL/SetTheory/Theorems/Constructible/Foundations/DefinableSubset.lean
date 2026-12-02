module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Definability

/-!
# Explicit definable subsets of transitive sets

This module constructs explicit internal formula codes witnessing that standard set-theoretic
operations over a transitive domain produce definable subsets, so those sets appear at the
next successor stage of the constructible hierarchy.

- `ZF.definableSubset_pair` and `ZF.definableSubset_successor` show that unordered pairs and
  ordinal successors of elements in a domain are definable subsets of that domain.
- `ZF.definableSubset_sUnion` shows that the union of an element of a transitive set is a
  definable subset of that set.
- `ZF.definableSubset_subsets` shows that the intersection of a transitive set with the power
  set of one of its elements is a definable subset.
- `ZF.definableSubset_ordinals` shows that the set of ordinals belonging to a transitive set
  is a definable subset, defined without extra parameters.
-/

pra

/-!
## Defining an unordered pair by a formula
`ZF.definableSubset_pair` uses the formula z = x ∨ z = y with the parameters x and y.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem equalEntries_iff_of_valueAt : ZF ⊢ ∀ t n i j u v, functionOn(t, n) →
    i ∈ n → j ∈ n → valueAt(t, i, u) → valueAt(t, j, v) →
    (equalEntries(t, i, j) ↔ u = v) := by
  pintro t n i j u v graph hi hj hu hv
  pconstructor
  · pintro witness
    pcases witness with ⟨w, hwi, hwj⟩
    phave eu : u = w
    · papply valueAt_unique[t, n, i, u, w]
      · pexact graph
      · pexact hi
      · pexact hu
      · pexact hwi
    phave ev : v = w
    · papply valueAt_unique[t, n, j, v, w]
      · pexact graph
      · pexact hj
      · pexact hv
      · pexact hwj
    psubst eu
    psubst ev
    prefl
  · pintro eq
    pexists v
    pconstructor
    · phave back : v = u
      · psymm
        pexact eq
      psubst back
      pexact hu
    · pexact hv

fol_theorem definableSubset_pair : ZF ⊢ ∀ a x y b, x ∈ a → y ∈ a →
    unorderedPair(x, y, b) → definableSubset(a, b) := by
  pintro a x y b hx hy pair
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, stepOne, stepTwo, stepThree, finite, iz, io, it⟩
  phave fz : finiteOrdinal(zero)
  · papply finiteOrdinal_empty[zero]
    pexact empty
  phave fo : finiteOrdinal(one)
  · papply finiteOrdinal_of_mem[three, one]
    · pexact finite
    · pexact io
  phave ft : finiteOrdinal(two)
  · papply finiteOrdinal_of_mem[three, two]
    · pexact finite
    · pexact it
  phave singleton : ∃ q, assignment(a, one, q) ∧ prependAssignment(zero, y, q)
  · papply prependAssignment_exists[a, zero, one, zero, y]
    · pexact fz
    · pexact stepOne
    · papply assignment_empty[a, zero]
      pexact empty
    · pexact hy
  pcases singleton with ⟨q, hq, cq⟩
  phave params : ∃ p, assignment(a, two, p) ∧ prependAssignment(q, x, p)
  · papply prependAssignment_exists[a, one, two, q, x]
    · pexact fo
    · pexact stepTwo
    · pexact hq
    · pexact hx
  pcases params with ⟨p, hp, cp⟩
  papply (definableSubset_of_relation
    (fun s => equalEntries(s, zero, one) ∨ equalEntries(s, zero, two)))[a, b, two, p, three]
  · pexact ft
  · pexact hp
  · pexact stepThree
  · papply (definesRelation_or
      (fun s => equalEntries(s, zero, one)) (fun s => equalEntries(s, zero, two)))[a, three]
    · pexact finite
    · papply definesRelation_equal[a, three, zero, one]
      · pexact finite
      · pexact iz
      · pexact io
    · papply definesRelation_equal[a, three, zero, two]
      · pexact finite
      · pexact iz
      · pexact it
  · pintro z hz
    phave cases : z = x ∨ z = y
    · papply pair[z]
      pexact hz
    pcases cases with eq | eq
    · psubst eq
      pexact hx
    · psubst eq
      pexact hy
  · pintro z s hz cons row
    pcases row with ⟨graph, _⟩
    phave head : valueAt(s, zero, z)
    · papply prependAssignment_head[p, z, s, zero]
      · pexact cons
      · pexact empty
    phave vx : valueAt(s, one, x)
    · papply prependAssignment_tail[p, z, s, zero, one, x]
      · pexact cons
      · pexact stepOne
      · papply prependAssignment_head[q, x, p, zero]
        · pexact cp
        · pexact empty
    phave vy : valueAt(s, two, y)
    · papply prependAssignment_tail[p, z, s, one, two, y]
      · pexact cons
      · pexact stepTwo
      · papply prependAssignment_tail[q, x, p, zero, one, y]
        · pexact cp
        · pexact stepOne
        · papply prependAssignment_head[zero, y, q, zero]
          · pexact cq
          · pexact empty
    phave leftEq : equalEntries(s, zero, one) ↔ z = x
    · papply equalEntries_iff_of_valueAt[s, three, zero, one, z, x]
      · pexact graph
      · pexact iz
      · pexact io
      · pexact head
      · pexact vx
    phave rightEq : equalEntries(s, zero, two) ↔ z = y
    · papply equalEntries_iff_of_valueAt[s, three, zero, two, z, y]
      · pexact graph
      · pexact iz
      · pexact it
      · pexact head
      · pexact vy
    pconstructor
    · pintro disj
      papply pair[z]
      pcases disj with lhs | rhs
      · pleft
        papply leftEq
        pexact lhs
      · pright
        papply rightEq
        pexact rhs
    · pintro hb
      phave disj : z = x ∨ z = y
      · papply pair[z]
        pexact hb
      pcases disj with lhs | rhs
      · pleft
        papply leftEq
        pexact lhs
      · pright
        papply rightEq
        pexact rhs

end ZF

end FOL

/-!
## Defining the successor of an element of a transitive set
`ZF.definableSubset_successor` defines the successor of x by the formula z ∈ x ∨ z = x
with x as a parameter.
-/

namespace FOL

namespace ZF

open SetTheory

/-- The successor of an element of a transitive set is definable over that set. -/
fol_theorem definableSubset_successor : ZF ⊢ ∀ a x y, transitive(a) → x ∈ a →
    successor(x, y) → definableSubset(a, y) := by
  pintro a x y trans hx succ
  pcases ZF.emptySet with ⟨zero, empty⟩
  pcases successor_exists[zero] with ⟨one, stepOne⟩
  pcases successor_exists[one] with ⟨two, stepTwo⟩
  phave finiteZero : finiteOrdinal(zero)
  · papply finiteOrdinal_empty[zero]
    pexact empty
  phave finiteOne : finiteOrdinal(one)
  · papply finiteOrdinal_successor[zero, one]
    · pexact finiteZero
    · pexact stepOne
  phave finiteTwo : finiteOrdinal(two)
  · papply finiteOrdinal_successor[one, two]
    · pexact finiteOne
    · pexact stepTwo
  phave zeroIndex : zero ∈ two
  · papply stepTwo[zero]
    pleft
    papply successor_mem_self[zero, one]
    pexact stepOne
  phave oneIndex : one ∈ two
  · papply successor_mem_self[one, two]
    pexact stepTwo
  phave parameter : ∃ p, assignment(a, one, p) ∧ valueAt(p, zero, x)
  · papply assignment_successor_empty[a, zero, one, x]
    · pexact empty
    · pexact stepOne
    · pexact hx
  pcases parameter with ⟨p, assignmentP, parameterValue⟩
  papply (definableSubset_of_relation
    (fun s => memberEntries(s, zero, one) ∨ equalEntries(s, zero, one)))[a, y, one, p, two]
  · pexact finiteOne
  · pexact assignmentP
  · pexact stepTwo
  · papply (definesRelation_or
      (fun s => memberEntries(s, zero, one)) (fun s => equalEntries(s, zero, one)))[a, two]
    · pexact finiteTwo
    · papply definesRelation_mem[a, two, zero, one]
      · pexact finiteTwo
      · pexact zeroIndex
      · pexact oneIndex
    · papply definesRelation_equal[a, two, zero, one]
      · pexact finiteTwo
      · pexact zeroIndex
      · pexact oneIndex
  · pintro z hz
    phave cases : z ∈ x ∨ z = x
    · papply succ[z]
      pexact hz
    pcases cases with mem | eq
    · papply trans[x, z]
      · pexact hx
      · pexact mem
    · psubst eq
      pexact hx
  · pintro z s hza prepend row
    phave headValue : valueAt(s, zero, z)
    · papply prependAssignment_head[p, z, s, zero]
      · pexact prepend
      · pexact empty
    phave tailValue : valueAt(s, one, x)
    · papply prependAssignment_tail[p, z, s, zero, one, x]
      · pexact prepend
      · pexact stepOne
      · pexact parameterValue
    pcases row with ⟨graph, _⟩
    phave memIff : memberEntries(s, zero, one) ↔ z ∈ x
    · papply memberEntries_iff_of_valueAt[s, two, zero, one, z, x]
      · pexact graph
      · pexact zeroIndex
      · pexact oneIndex
      · pexact headValue
      · pexact tailValue
    phave eqIff : equalEntries(s, zero, one) ↔ z = x
    · papply equalEntries_iff_of_valueAt[s, two, zero, one, z, x]
      · pexact graph
      · pexact zeroIndex
      · pexact oneIndex
      · pexact headValue
      · pexact tailValue
    pconstructor
    · pintro disj
      papply succ[z]
      pcases disj with mem | eq
      · pleft
        papply memIff
        pexact mem
      · pright
        papply eqIff
        pexact eq
    · pintro hz
      phave disj : z ∈ x ∨ z = x
      · papply succ[z]
        pexact hz
      pcases disj with mem | eq
      · pleft
        papply memIff
        pexact mem
      · pright
        papply eqIff
        pexact eq

end ZF

end FOL

/-! ## Defining the union of an element -/

namespace FOL

namespace ZF

open SetTheory

/-- The union of an element of a transitive set is definable over that set. -/
fol_theorem definableSubset_sUnion : ZF ⊢ ∀ a x u, transitive(a) → x ∈ a →
    sUnion(x, u) → definableSubset(a, u) := by
  pintro a x u trans hx union
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, zeroOne, oneTwo, twoThree, finiteThree, hz, ho, ht⟩
  phave finiteZero : finiteOrdinal(zero)
  · papply finiteOrdinal_empty[zero]
    pexact empty
  phave finiteOne : finiteOrdinal(one)
  · papply finiteOrdinal_successor[zero, one]
    · pexact finiteZero
    · pexact zeroOne
  phave finiteTwo : finiteOrdinal(two)
  · papply finiteOrdinal_successor[one, two]
    · pexact finiteOne
    · pexact oneTwo
  phave parameter : ∃ p, assignment(a, one, p) ∧ valueAt(p, zero, x)
  · papply assignment_successor_empty[a, zero, one, x]
    · pexact empty
    · pexact zeroOne
    · pexact hx
  pcases parameter with ⟨p, assignmentP, parameterValue⟩
  phave leftRelation : (definesRelation (fun t => memberEntries(t, one, zero)))(a, three)
  · papply definesRelation_mem[a, three, one, zero]
    · pexact finiteThree
    · pexact ho
    · pexact hz
  phave rightRelation : (definesRelation (fun t => memberEntries(t, zero, two)))(a, three)
  · papply definesRelation_mem[a, three, zero, two]
    · pexact finiteThree
    · pexact hz
    · pexact ht
  phave body : (definesRelation
      (fun t => memberEntries(t, one, zero) ∧ memberEntries(t, zero, two)))(a, three)
  · papply (definesRelation_and
      (fun t => memberEntries(t, one, zero)) (fun t => memberEntries(t, zero, two)))[a, three]
    · pexact finiteThree
    · pexact leftRelation
    · pexact rightRelation
  phave existential : (definesRelation (fun s => ∃ w t, w ∈ a ∧
      prependAssignment(s, w, t) ∧ assignment(a, three, t) ∧
      (memberEntries(t, one, zero) ∧ memberEntries(t, zero, two))))(a, two)
  · papply (definesRelation_exists
      (fun t => memberEntries(t, one, zero) ∧ memberEntries(t, zero, two)))[a, two, three]
    · pexact finiteTwo
    · pexact twoThree
    · pexact body
  papply (definableSubset_of_relation
      (fun s => ∃ w t, w ∈ a ∧ prependAssignment(s, w, t) ∧ assignment(a, three, t) ∧
        (memberEntries(t, one, zero) ∧ memberEntries(t, zero, two))))[a, u, one, p, two]
  · pexact finiteOne
  · pexact assignmentP
  · pexact oneTwo
  · pexact existential
  · pintro z hzu
    phave member : ∃ w, w ∈ x ∧ z ∈ w
    · papply union[z]
      pexact hzu
    pcases member with ⟨w, hwx, hzw⟩
    papply trans[w, z]
    · papply trans[x, w]
      · pexact hx
      · pexact hwx
    · pexact hzw
  · pintro z s hza prependS rowS
    phave sz : valueAt(s, zero, z)
    · papply prependAssignment_head[p, z, s, zero]
      · pexact prependS
      · pexact empty
    phave sx : valueAt(s, one, x)
    · papply prependAssignment_tail[p, z, s, zero, one, x]
      · pexact prependS
      · pexact zeroOne
      · pexact parameterValue
    phave tests : ∀ w t, prependAssignment(s, w, t) → assignment(a, three, t) →
        ((memberEntries(t, one, zero) ∧ memberEntries(t, zero, two)) ↔
          (z ∈ w ∧ w ∈ x))
    · pintro w t prependT rowT
      phave tw : valueAt(t, zero, w)
      · papply prependAssignment_head[s, w, t, zero]
        · pexact prependT
        · pexact empty
      phave tz : valueAt(t, one, z)
      · papply prependAssignment_tail[s, w, t, zero, one, z]
        · pexact prependT
        · pexact zeroOne
        · pexact sz
      phave tx : valueAt(t, two, x)
      · papply prependAssignment_tail[s, w, t, one, two, x]
        · pexact prependT
        · pexact oneTwo
        · pexact sx
      pcases rowT with ⟨graph, _⟩
      phave zw : memberEntries(t, one, zero) ↔ z ∈ w
      · papply memberEntries_iff_of_valueAt[t, three, one, zero, z, w]
        · pexact graph
        · pexact ho
        · pexact hz
        · pexact tz
        · pexact tw
      phave wx : memberEntries(t, zero, two) ↔ w ∈ x
      · papply memberEntries_iff_of_valueAt[t, three, zero, two, w, x]
        · pexact graph
        · pexact hz
        · pexact ht
        · pexact tw
        · pexact tx
      pconstructor
      · pintro both
        pcases both with ⟨hzMem, hwMem⟩
        pconstructor
        · papply zw
          pexact hzMem
        · papply wx
          pexact hwMem
      · pintro both
        pcases both with ⟨hzMem, hwMem⟩
        pconstructor
        · papply zw
          pexact hzMem
        · papply wx
          pexact hwMem
    pconstructor
    · pintro witness
      pcases witness with ⟨w, t, _, prependT, rowT, both⟩
      phave member : z ∈ w ∧ w ∈ x
      · papply tests[w, t]
        · pexact prependT
        · pexact rowT
        · pexact both
      pcases member with ⟨hzw, hwx⟩
      papply union[z]
      pexists w
      pconstructor
      · pexact hwx
      · pexact hzw
    · pintro hzu
      phave member : ∃ w, w ∈ x ∧ z ∈ w
      · papply union[z]
        pexact hzu
      pcases member with ⟨w, hwx, hzw⟩
      phave hwa : w ∈ a
      · papply trans[x, w]
        · pexact hx
        · pexact hwx
      phave tExists : ∃ t, assignment(a, three, t) ∧ prependAssignment(s, w, t)
      · papply prependAssignment_exists[a, two, three, s, w]
        · pexact finiteTwo
        · pexact twoThree
        · pexact rowS
        · pexact hwa
      pcases tExists with ⟨t, rowT, prependT⟩
      pexists w
      pexists t
      pconstructor
      · pexact hwa
      pconstructor
      · pexact prependT
      pconstructor
      · pexact rowT
      · papply tests[w, t]
        · pexact prependT
        · pexact rowT
        · pconstructor
          · pexact hzw
          · pexact hwx

end ZF

end FOL

/-! ## Defining the subsets of an element -/

namespace FOL

namespace ZF

open SetTheory

/-- The members of a transitive set that are subsets of one of its elements form a
definable subset. -/
fol_theorem definableSubset_subsets : ZF ⊢ ∀ b a d, transitive(b) → a ∈ b →
    (∀ x, x ∈ d ↔ (x ∈ b ∧ subset(x, a))) → definableSubset(b, d) := by
  pintro b a d trans ha subsets
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, zeroOne, oneTwo, twoThree, finiteThree, hz, ho, ht⟩
  phave finiteZero : finiteOrdinal(zero)
  · papply finiteOrdinal_empty[zero]
    pexact empty
  phave finiteOne : finiteOrdinal(one)
  · papply finiteOrdinal_successor[zero, one]
    · pexact finiteZero
    · pexact zeroOne
  phave finiteTwo : finiteOrdinal(two)
  · papply finiteOrdinal_successor[one, two]
    · pexact finiteOne
    · pexact oneTwo
  phave parameter : ∃ p, assignment(b, one, p) ∧ valueAt(p, zero, a)
  · papply assignment_successor_empty[b, zero, one, a]
    · pexact empty
    · pexact zeroOne
    · pexact ha
  pcases parameter with ⟨p, assignmentP, parameterValue⟩
  phave antecedent : (definesRelation (fun t => memberEntries(t, zero, one)))(b, three)
  · papply definesRelation_mem[b, three, zero, one]
    · pexact finiteThree
    · pexact hz
    · pexact ho
  phave consequent : (definesRelation (fun t => memberEntries(t, zero, two)))(b, three)
  · papply definesRelation_mem[b, three, zero, two]
    · pexact finiteThree
    · pexact hz
    · pexact ht
  phave implication : (definesRelation
      (fun t => memberEntries(t, zero, one) → memberEntries(t, zero, two)))(b, three)
  · papply (definesRelation_imp
      (fun t => memberEntries(t, zero, one)) (fun t => memberEntries(t, zero, two)))[b, three]
    · pexact finiteThree
    · pexact antecedent
    · pexact consequent
  phave universal : (definesRelation (fun s => ∀ z t, z ∈ b →
      prependAssignment(s, z, t) → assignment(b, three, t) →
      memberEntries(t, zero, one) → memberEntries(t, zero, two)))(b, two)
  · papply (definesRelation_all
      (fun t => memberEntries(t, zero, one) → memberEntries(t, zero, two)))[b, two, three]
    · pexact finiteTwo
    · pexact twoThree
    · pexact implication
  papply (definableSubset_of_relation
      (fun s => ∀ z t, z ∈ b → prependAssignment(s, z, t) → assignment(b, three, t) →
        memberEntries(t, zero, one) → memberEntries(t, zero, two)))[b, d, one, p, two]
  · pexact finiteOne
  · pexact assignmentP
  · pexact oneTwo
  · pexact universal
  · pintro x hxd
    phave member : x ∈ b ∧ subset(x, a)
    · papply subsets[x]
      pexact hxd
    pcases member with ⟨hxb, _⟩
    pexact hxb
  · pintro x s hxb prependS rowS
    phave sx : valueAt(s, zero, x)
    · papply prependAssignment_head[p, x, s, zero]
      · pexact prependS
      · pexact empty
    phave sa : valueAt(s, one, a)
    · papply prependAssignment_tail[p, x, s, zero, one, a]
      · pexact prependS
      · pexact zeroOne
      · pexact parameterValue
    phave tests : ∀ z t, prependAssignment(s, z, t) → assignment(b, three, t) →
        ((memberEntries(t, zero, one) → memberEntries(t, zero, two)) ↔ (z ∈ x → z ∈ a))
    · pintro z t prependT rowT
      phave tz : valueAt(t, zero, z)
      · papply prependAssignment_head[s, z, t, zero]
        · pexact prependT
        · pexact empty
      phave tx : valueAt(t, one, x)
      · papply prependAssignment_tail[s, z, t, zero, one, x]
        · pexact prependT
        · pexact zeroOne
        · pexact sx
      phave ta : valueAt(t, two, a)
      · papply prependAssignment_tail[s, z, t, one, two, a]
        · pexact prependT
        · pexact oneTwo
        · pexact sa
      pcases rowT with ⟨graph, _⟩
      phave zx : memberEntries(t, zero, one) ↔ z ∈ x
      · papply memberEntries_iff_of_valueAt[t, three, zero, one, z, x]
        · pexact graph
        · pexact hz
        · pexact ho
        · pexact tz
        · pexact tx
      phave za : memberEntries(t, zero, two) ↔ z ∈ a
      · papply memberEntries_iff_of_valueAt[t, three, zero, two, z, a]
        · pexact graph
        · pexact hz
        · pexact ht
        · pexact tz
        · pexact ta
      pconstructor
      · pintro test hzx
        papply za
        papply test
        papply zx
        pexact hzx
      · pintro sub mem
        papply za
        papply sub
        papply zx
        pexact mem
    pconstructor
    · pintro allRows
      papply subsets[x]
      pconstructor
      · pexact hxb
      · pintro z hzx
        phave hzb : z ∈ b
        · papply trans[x, z]
          · pexact hxb
          · pexact hzx
        phave extension : ∃ t, assignment(b, three, t) ∧ prependAssignment(s, z, t)
        · papply prependAssignment_exists[b, two, three, s, z]
          · pexact finiteTwo
          · pexact twoThree
          · pexact rowS
          · pexact hzb
        pcases extension with ⟨t, rowT, prependT⟩
        papply tests[z, t]
        · pexact prependT
        · pexact rowT
        · papply allRows[z, t]
          · pexact hzb
          · pexact prependT
          · pexact rowT
        · pexact hzx
    · pintro hxd z t hzb prependT rowT
      papply tests[z, t]
      · pexact prependT
      · pexact rowT
      · phave member : x ∈ b ∧ subset(x, a)
        · papply subsets[x]
          pexact hxd
        pcases member with ⟨_, sub⟩
        pexact sub[z]

end ZF

end FOL

/-! ## Defining the ordinals in a transitive set -/

namespace FOL

namespace ZF

open SetTheory

/-- The subset of a transitive set consisting of its ordinals is definable over that set. -/
fol_theorem definableSubset_ordinals : ZF ⊢ ∀ a d, transitive(a) →
    (∀ x, x ∈ d ↔ (x ∈ a ∧ ordinal(x))) → definableSubset(a, d) := by
  pintro a d trans members
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, stepOne, stepTwo, stepThree, finiteThree,
      zeroThree, oneThree, twoThree⟩
  pcases successor_exists[three] with ⟨four, stepFour⟩
  phave finiteZero : finiteOrdinal(zero)
  · papply finiteOrdinal_empty[zero]
    pexact empty
  phave finiteOne : finiteOrdinal(one)
  · papply finiteOrdinal_of_mem[three, one]
    · pexact finiteThree
    · pexact oneThree
  phave finiteTwo : finiteOrdinal(two)
  · papply finiteOrdinal_of_mem[three, two]
    · pexact finiteThree
    · pexact twoThree
  phave finiteFour : finiteOrdinal(four)
  · papply finiteOrdinal_successor[three, four]
    · pexact finiteThree
    · pexact stepFour
  phave zeroTwo : zero ∈ two
  · papply stepTwo[zero]
    pleft
    papply successor_mem_self[zero, one]
    pexact stepOne
  phave zeroFour : zero ∈ four
  · papply stepFour[zero]
    pleft
    pexact zeroThree
  phave oneFour : one ∈ four
  · papply stepFour[one]
    pleft
    pexact oneThree
  phave twoFour : two ∈ four
  · papply stepFour[two]
    pleft
    pexact twoThree
  phave threeFour : three ∈ four
  · papply successor_mem_self[three, four]
    pexact stepFour
  phave definesFour : (definesRelation (fun s =>
      ∀ x u v w, valueAt(s, three, x) →
      valueAt(s, two, u) →
      valueAt(s, one, v) →
      valueAt(s, zero, w) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, four)
  · papply (definesRelation_congr (fun s =>
      (memberEntries(s, one, three) →
        memberEntries(s, zero, one) → memberEntries(s, zero, three)) ∧
      (memberEntries(s, two, three) →
        memberEntries(s, one, two) → memberEntries(s, zero, one) →
        memberEntries(s, zero, two)))
      (fun s => ∀ x u v w, valueAt(s, three, x) →
      valueAt(s, two, u) →
      valueAt(s, one, v) →
      valueAt(s, zero, w) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))[a, four]
    · papply (definesRelation_and (fun s =>
        (memberEntries(s, one, three) →
          memberEntries(s, zero, one) → memberEntries(s, zero, three)))
        (fun s => (memberEntries(s, two, three) →
          memberEntries(s, one, two) → memberEntries(s, zero, one) →
          memberEntries(s, zero, two))))[a, four]
      · pexact finiteFour
      · papply (definesRelation_imp (fun s => memberEntries(s, one, three))
          (fun s => memberEntries(s, zero, one) →
          memberEntries(s, zero, three)))[a, four]
        · pexact finiteFour
        · papply definesRelation_mem[a, four, one, three]
          · pexact finiteFour
          · pexact oneFour
          · pexact threeFour
        · papply (definesRelation_imp (fun s => memberEntries(s, zero, one))
            (fun s => memberEntries(s, zero, three)))[a, four]
          · pexact finiteFour
          · papply definesRelation_mem[a, four, zero, one]
            · pexact finiteFour
            · pexact zeroFour
            · pexact oneFour
          · papply definesRelation_mem[a, four, zero, three]
            · pexact finiteFour
            · pexact zeroFour
            · pexact threeFour
      · papply (definesRelation_imp (fun s => memberEntries(s, two, three))
          (fun s => memberEntries(s, one, two) →
          memberEntries(s, zero, one) → memberEntries(s, zero, two)))[a, four]
        · pexact finiteFour
        · papply definesRelation_mem[a, four, two, three]
          · pexact finiteFour
          · pexact twoFour
          · pexact threeFour
        · papply (definesRelation_imp (fun s => memberEntries(s, one, two))
            (fun s => memberEntries(s, zero, one) →
            memberEntries(s, zero, two)))[a, four]
          · pexact finiteFour
          · papply definesRelation_mem[a, four, one, two]
            · pexact finiteFour
            · pexact oneFour
            · pexact twoFour
          · papply (definesRelation_imp (fun s => memberEntries(s, zero, one))
              (fun s => memberEntries(s, zero, two)))[a, four]
            · pexact finiteFour
            · papply definesRelation_mem[a, four, zero, one]
              · pexact finiteFour
              · pexact zeroFour
              · pexact oneFour
            · papply definesRelation_mem[a, four, zero, two]
              · pexact finiteFour
              · pexact zeroFour
              · pexact twoFour
    · pintro s row
      phave graph : functionOn(s, four)
      · pcases row with ⟨graph, _⟩
        pexact graph
      pconstructor
      · pintro test x u v w hx hu hv hw
        phave vx : memberEntries(s, one, three) ↔ v ∈ x
        · papply memberEntries_iff_of_valueAt[s, four, one, three, v, x]
          · pexact graph
          · pexact oneFour
          · pexact threeFour
          · pexact hv
          · pexact hx
        phave wv : memberEntries(s, zero, one) ↔ w ∈ v
        · papply memberEntries_iff_of_valueAt[s, four, zero, one, w, v]
          · pexact graph
          · pexact zeroFour
          · pexact oneFour
          · pexact hw
          · pexact hv
        phave wx : memberEntries(s, zero, three) ↔ w ∈ x
        · papply memberEntries_iff_of_valueAt[s, four, zero, three, w, x]
          · pexact graph
          · pexact zeroFour
          · pexact threeFour
          · pexact hw
          · pexact hx
        phave ux : memberEntries(s, two, three) ↔ u ∈ x
        · papply memberEntries_iff_of_valueAt[s, four, two, three, u, x]
          · pexact graph
          · pexact twoFour
          · pexact threeFour
          · pexact hu
          · pexact hx
        phave vu : memberEntries(s, one, two) ↔ v ∈ u
        · papply memberEntries_iff_of_valueAt[s, four, one, two, v, u]
          · pexact graph
          · pexact oneFour
          · pexact twoFour
          · pexact hv
          · pexact hu
        phave wu : memberEntries(s, zero, two) ↔ w ∈ u
        · papply memberEntries_iff_of_valueAt[s, four, zero, two, w, u]
          · pexact graph
          · pexact zeroFour
          · pexact twoFour
          · pexact hw
          · pexact hu
        pcases test with ⟨transX, transMembers⟩
        pconstructor
        · pintro hvx hwv
          papply wx
          papply transX
          · papply vx
            pexact hvx
          · papply wv
            pexact hwv
        · pintro hux hvu hwv
          papply wu
          papply transMembers
          · papply ux
            pexact hux
          · papply vu
            pexact hvu
          · papply wv
            pexact hwv
      · pintro test
        phave hasX : ∃ x, valueAt(s, three, x)
        · papply assignment_valueAt_exists[a, four, s, three]
          · pexact row
          · pexact threeFour
        pcases hasX with ⟨x, hx⟩
        phave hasU : ∃ u, valueAt(s, two, u)
        · papply assignment_valueAt_exists[a, four, s, two]
          · pexact row
          · pexact twoFour
        pcases hasU with ⟨u, hu⟩
        phave hasV : ∃ v, valueAt(s, one, v)
        · papply assignment_valueAt_exists[a, four, s, one]
          · pexact row
          · pexact oneFour
        pcases hasV with ⟨v, hv⟩
        phave hasW : ∃ w, valueAt(s, zero, w)
        · papply assignment_valueAt_exists[a, four, s, zero]
          · pexact row
          · pexact zeroFour
        pcases hasW with ⟨w, hw⟩
        phave vx : memberEntries(s, one, three) ↔ v ∈ x
        · papply memberEntries_iff_of_valueAt[s, four, one, three, v, x]
          · pexact graph
          · pexact oneFour
          · pexact threeFour
          · pexact hv
          · pexact hx
        phave wv : memberEntries(s, zero, one) ↔ w ∈ v
        · papply memberEntries_iff_of_valueAt[s, four, zero, one, w, v]
          · pexact graph
          · pexact zeroFour
          · pexact oneFour
          · pexact hw
          · pexact hv
        phave wx : memberEntries(s, zero, three) ↔ w ∈ x
        · papply memberEntries_iff_of_valueAt[s, four, zero, three, w, x]
          · pexact graph
          · pexact zeroFour
          · pexact threeFour
          · pexact hw
          · pexact hx
        phave ux : memberEntries(s, two, three) ↔ u ∈ x
        · papply memberEntries_iff_of_valueAt[s, four, two, three, u, x]
          · pexact graph
          · pexact twoFour
          · pexact threeFour
          · pexact hu
          · pexact hx
        phave vu : memberEntries(s, one, two) ↔ v ∈ u
        · papply memberEntries_iff_of_valueAt[s, four, one, two, v, u]
          · pexact graph
          · pexact oneFour
          · pexact twoFour
          · pexact hv
          · pexact hu
        phave wu : memberEntries(s, zero, two) ↔ w ∈ u
        · papply memberEntries_iff_of_valueAt[s, four, zero, two, w, u]
          · pexact graph
          · pexact zeroFour
          · pexact twoFour
          · pexact hw
          · pexact hu
        phave tests : (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
        · papply test[x, u, v, w]
          · pexact hx
          · pexact hu
          · pexact hv
          · pexact hw
        pcases tests with ⟨transX, transMembers⟩
        pconstructor
        · pintro hvx hwv
          papply wx
          papply transX
          · papply vx
            pexact hvx
          · papply wv
            pexact hwv
        · pintro hux hvu hwv
          papply wu
          papply transMembers
          · papply ux
            pexact hux
          · papply vu
            pexact hvu
          · papply wv
            pexact hwv
  phave tailValue : ∀ p x s i j y, prependAssignment(p, x, s) →
      successor(i, j) → valueAt(s, j, y) → valueAt(p, i, y)
  · pintro p x s i j y prepend step value
    phave lifted : prependedValue(p, x, j, y)
    · papply prepend[j, y]
      pexact value
    pcases lifted with head | tail
    · pcases head with ⟨emptyIndex, _⟩
      pexfalso
      papply empty_not_successor[j, i]
      · pexact emptyIndex
      · pexact step
    · pcases tail with ⟨k, otherStep, previous⟩
      phave eq : i = k
      · papply successor_inj[i, k, j]
        · pexact step
        · pexact otherStep
      psubst eq
      pexact previous
  phave definesThree : (definesRelation (fun s =>
      ∀ w, w ∈ a →
      ∀ x u v, valueAt(s, two, x) →
      valueAt(s, one, u) →
      valueAt(s, zero, v) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, three)
  · papply (definesRelation_boundedAll
      (fun s w => ∀ x u v, valueAt(s, two, x) → valueAt(s, one, u) → valueAt(s, zero, v) →
        (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
      (fun t => ∀ x u v w, valueAt(t, three, x) →
      valueAt(t, two, u) →
      valueAt(t, one, v) →
      valueAt(t, zero, w) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))[a, three, four]
    · pexact finiteThree
    · pexact stepFour
    · pexact definesFour
    · pintro s w t row hw prepend extended
      pconstructor
      · pintro test x u v hx hu hv
        papply test[x, u, v, w]
        · papply prependAssignment_tail[s, w, t, two, three, x]
          · pexact prepend
          · pexact stepThree
          · pexact hx
        · papply prependAssignment_tail[s, w, t, one, two, u]
          · pexact prepend
          · pexact stepTwo
          · pexact hu
        · papply prependAssignment_tail[s, w, t, zero, one, v]
          · pexact prepend
          · pexact stepOne
          · pexact hv
        · papply prependAssignment_head[s, w, t, zero]
          · pexact prepend
          · pexact empty
      · pintro test x u v newW hx hu hv newValue
        pcases extended with ⟨graph, _⟩
        phave eq : newW = w
        · papply valueAt_unique[t, four, zero, newW, w]
          · pexact graph
          · pexact zeroFour
          · pexact newValue
          · papply prependAssignment_head[s, w, t, zero]
            · pexact prepend
            · pexact empty
        psubst eq
        papply test[x, u, v]
        · papply tailValue[s, w, t, two, three, x]
          · pexact prepend
          · pexact stepThree
          · pexact hx
        · papply tailValue[s, w, t, one, two, u]
          · pexact prepend
          · pexact stepTwo
          · pexact hu
        · papply tailValue[s, w, t, zero, one, v]
          · pexact prepend
          · pexact stepOne
          · pexact hv
  phave definesTwo : (definesRelation (fun s =>
      ∀ v, v ∈ a → ∀ w, w ∈ a →
      ∀ x u, valueAt(s, one, x) →
      valueAt(s, zero, u) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, two)
  · papply (definesRelation_boundedAll
      (fun s v => ∀ w, w ∈ a →
        ∀ x u, valueAt(s, one, x) → valueAt(s, zero, u) →
        (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
      (fun t => ∀ w, w ∈ a →
      ∀ x u v, valueAt(t, two, x) →
      valueAt(t, one, u) →
      valueAt(t, zero, v) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))[a, two, three]
    · pexact finiteTwo
    · pexact stepThree
    · pexact definesThree
    · pintro s v t row hv prepend extended
      pconstructor
      · pintro test w hw x u hx hu
        phave afterBounds : ∀ x u v, valueAt(t, two, x) → valueAt(t, one, u) → valueAt(t, zero, v) →
            (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
        · papply test[w]
          pexact hw
        papply afterBounds[x, u, v]
        · papply prependAssignment_tail[s, v, t, one, two, x]
          · pexact prepend
          · pexact stepTwo
          · pexact hx
        · papply prependAssignment_tail[s, v, t, zero, one, u]
          · pexact prepend
          · pexact stepOne
          · pexact hu
        · papply prependAssignment_head[s, v, t, zero]
          · pexact prepend
          · pexact empty
      · pintro test w hw x u newV hx hu newValue
        pcases extended with ⟨graph, _⟩
        phave eq : newV = v
        · papply valueAt_unique[t, three, zero, newV, v]
          · pexact graph
          · pexact zeroThree
          · pexact newValue
          · papply prependAssignment_head[s, v, t, zero]
            · pexact prepend
            · pexact empty
        psubst eq
        phave afterBounds : ∀ x u, valueAt(s, one, x) → valueAt(s, zero, u) →
            (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
        · papply test[w]
          pexact hw
        papply afterBounds[x, u]
        · papply tailValue[s, v, t, one, two, x]
          · pexact prepend
          · pexact stepTwo
          · pexact hx
        · papply tailValue[s, v, t, zero, one, u]
          · pexact prepend
          · pexact stepOne
          · pexact hu
  phave definesOne : (definesRelation (fun s =>
      ∀ u, u ∈ a → ∀ v, v ∈ a → ∀ w, w ∈ a →
      ∀ x, valueAt(s, zero, x) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, one)
  · papply (definesRelation_boundedAll
      (fun s u => ∀ v, v ∈ a → ∀ w, w ∈ a →
        ∀ x, valueAt(s, zero, x) →
        (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
      (fun t => ∀ v, v ∈ a → ∀ w, w ∈ a →
      ∀ x u, valueAt(t, one, x) →
      valueAt(t, zero, u) →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))[a, one, two]
    · pexact finiteOne
    · pexact stepTwo
    · pexact definesTwo
    · pintro s u t row hu prepend extended
      pconstructor
      · pintro test v hv w hw x hx
        phave bounded : ∀ w, w ∈ a →
            ∀ x u,
            valueAt(t, one, x) → valueAt(t, zero, u) →
            (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
        · papply test[v]
          pexact hv
        phave afterBounds : ∀ x u,
            valueAt(t, one, x) → valueAt(t, zero, u) →
            (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
        · papply bounded[w]
          pexact hw
        papply afterBounds[x, u]
        · papply prependAssignment_tail[s, u, t, zero, one, x]
          · pexact prepend
          · pexact stepOne
          · pexact hx
        · papply prependAssignment_head[s, u, t, zero]
          · pexact prepend
          · pexact empty
      · pintro test v hv w hw x newU hx newValue
        pcases extended with ⟨graph, _⟩
        phave eq : newU = u
        · papply valueAt_unique[t, two, zero, newU, u]
          · pexact graph
          · pexact zeroTwo
          · pexact newValue
          · papply prependAssignment_head[s, u, t, zero]
            · pexact prepend
            · pexact empty
        psubst eq
        phave bounded : ∀ w, w ∈ a →
            ∀ x, valueAt(s, zero, x) →
            (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
        · papply test[v]
          pexact hv
        phave afterBounds : ∀ x, valueAt(s, zero, x) →
            (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
        · papply bounded[w]
          pexact hw
        papply afterBounds[x]
        · papply tailValue[s, u, t, zero, one, x]
          · pexact prepend
          · pexact stepOne
          · pexact hx
  papply (definableSubset_of_relation (fun s =>
    ∀ u, u ∈ a → ∀ v, v ∈ a → ∀ w, w ∈ a →
    ∀ x, valueAt(s, zero, x) →
    (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))[a, d, zero, zero, one]
  · pexact finiteZero
  · papply assignment_empty[a, zero]
    pexact empty
  · pexact stepOne
  · pexact definesOne
  · pintro x hx
    phave both : x ∈ a ∧ ordinal(x)
    · papply members[x]
      pexact hx
    pcases both with ⟨ha, _⟩
    pexact ha
  · pintro x s hx prepend row
    phave value : valueAt(s, zero, x)
    · papply prependAssignment_head[zero, x, s, zero]
      · pexact prepend
      · pexact empty
    pconstructor
    · pintro test
      phave bounded : ∀ u, u ∈ a → ∀ v, v ∈ a → ∀ w, w ∈ a →
          ((v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
      · pintro u hu v hv w hw
        phave atU : ∀ v, v ∈ a → ∀ w, w ∈ a → ∀ z, valueAt(s, zero, z) →
            ((v ∈ z → w ∈ v → w ∈ z) ∧ (u ∈ z → v ∈ u → w ∈ v → w ∈ u))
        · papply test[u]
          pexact hu
        phave atV : ∀ w, w ∈ a → ∀ z, valueAt(s, zero, z) →
            ((v ∈ z → w ∈ v → w ∈ z) ∧ (u ∈ z → v ∈ u → w ∈ v → w ∈ u))
        · papply atU[v]
          pexact hv
        phave atW : ∀ z, valueAt(s, zero, z) →
            ((v ∈ z → w ∈ v → w ∈ z) ∧ (u ∈ z → v ∈ u → w ∈ v → w ∈ u))
        · papply atV[w]
          pexact hw
        papply atW[x]
        pexact value
      papply members[x]
      pconstructor
      · pexact hx
      · pconstructor
        · pintro v w hv hw
          phave va : v ∈ a
          · papply trans[x, v]
            · pexact hx
            · pexact hv
          phave wa : w ∈ a
          · papply trans[v, w]
            · pexact va
            · pexact hw
          phave atX : ∀ v, v ∈ a → ∀ w, w ∈ a →
              ((v ∈ x → w ∈ v → w ∈ x) ∧ (x ∈ x → v ∈ x → w ∈ v → w ∈ x))
          · papply bounded[x]
            pexact hx
          phave atV : ∀ w, w ∈ a →
              ((v ∈ x → w ∈ v → w ∈ x) ∧ (x ∈ x → v ∈ x → w ∈ v → w ∈ x))
          · papply atX[v]
            pexact va
          phave tests : (v ∈ x → w ∈ v → w ∈ x) ∧ (x ∈ x → v ∈ x → w ∈ v → w ∈ x)
          · papply atV[w]
            pexact wa
          pcases tests with ⟨transX, _⟩
          papply transX
          · pexact hv
          · pexact hw
        · pintro u hu v w hv hw
          phave ua : u ∈ a
          · papply trans[x, u]
            · pexact hx
            · pexact hu
          phave va : v ∈ a
          · papply trans[u, v]
            · pexact ua
            · pexact hv
          phave wa : w ∈ a
          · papply trans[v, w]
            · pexact va
            · pexact hw
          phave atU : ∀ v, v ∈ a → ∀ w, w ∈ a →
              ((v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
          · papply bounded[u]
            pexact ua
          phave atV : ∀ w, w ∈ a →
              ((v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
          · papply atU[v]
            pexact va
          phave tests : (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
          · papply atV[w]
            pexact wa
          pcases tests with ⟨_, transMembers⟩
          phave transU : v ∈ u → w ∈ v → w ∈ u
          · papply transMembers
            pexact hu
          papply transU
          · pexact hv
          · pexact hw
    · pintro hd u hu v hv w hw z hz
      phave graph : functionOn(s, one)
      · pcases row with ⟨graph, _⟩
        pexact graph
      phave zeroIndex : zero ∈ one
      · papply successor_mem_self[zero, one]
        pexact stepOne
      phave eq : z = x
      · papply valueAt_unique[s, one, zero, z, x]
        · pexact graph
        · pexact zeroIndex
        · pexact hz
        · pexact value
      psubst eq
      phave both : x ∈ a ∧ ordinal(x)
      · papply members[x]
        pexact hd
      pcases both with ⟨_, ord⟩
      pcases ord with ⟨transX, transMembers⟩
      pconstructor
      · pexact transX[v, w]
      · pintro hux
        phave transU : transitive(u)
        · papply transMembers[u]
          pexact hux
        pexact transU[v, w]

end ZF

end FOL

end
