module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Definability

/-!
# Explicit definable subsets of transitive sets

This module constructs explicit internal formula codes witnessing that standard set-theoretic
operations over a transitive domain produce definable subsets, so those sets appear at the
next successor stage of the constructible hierarchy. Each section treats one operation:
unordered pairs, successors, unions of elements, subsets of an element, and the ordinals of a
transitive set.
-/

pra

/-!
## Defining an unordered pair by a formula
`ZF.definableSubset_pair` shows that the unordered pair of two elements of a set is a definable
subset of that set. It uses the formula z = x ∨ z = y with the parameters x and y.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem equalEntries_iff_of_valueAt : ZF ⊢ ∀ t n i j u v, functionOn t n →
    i ∈ n → j ∈ n → valueAt t i u → valueAt t j v →
    (equalEntries t i j ↔ u = v) := by
  pintro t n i j u v graph hi hj hu hv
  pconstructor
  · pintro ⟨w, hwi, hwj⟩
    psubst valueAt_unique(t, n, i, u, w)[graph, hi, hu, hwi]
    psubst valueAt_unique(t, n, j, v, w)[graph, hj, hv, hwj]
    prefl
  · pintro eq
    prw [eq] at hu
    pexact ⟨v, hu, hv⟩

fol_theorem definableSubset_pair : ZF ⊢ ∀ a x y b, x ∈ a → y ∈ a →
    unorderedPair x y b → definableSubset a b := by
  pintro a x y b hx hy pair
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, stepOne, stepTwo, stepThree, finite, iz, io, it⟩
  phave fz := finiteOrdinal_empty(zero)[empty]
  phave fo := finiteOrdinal_of_mem(three, one)[finite, io]
  phave ft := finiteOrdinal_of_mem(three, two)[finite, it]
  pcases prependAssignment_exists(a, zero, one, zero, y)[fz, stepOne,
      assignment_empty(a, zero)[empty], hy] with ⟨q, hq, cq⟩
  pcases prependAssignment_exists(a, one, two, q, x)[fo, stepTwo, hq, hx] with ⟨p, hp, cp⟩
  phave defines := (definesRelation_or
      (fun s => (equalEntries s zero one)) (fun s => (equalEntries s zero two)))(a, three)[
      finite, definesRelation_equal(a, three, zero, one)[finite, iz, io],
      definesRelation_equal(a, three, zero, two)[finite, iz, it]]
  papply (definableSubset_of_relation
    (fun s => (equalEntries s zero one) ∨ (equalEntries s zero two)))(a, b, two, p, three)[ft,
    hp, stepThree, defines]
  · pintro z hz
    pcases and_left[pair(z), hz] with eq | eq
    · psubst eq
      pexact hx
    · psubst eq
      pexact hy
  · pintro z s hz cons ⟨graph, _⟩
    phave head : valueAt s zero z := prependAssignment_head(p, z, s, zero)[cons, empty]
    phave vx : valueAt s one x := prependAssignment_tail(p, z, s, zero, one, x)[cons, stepOne,
        prependAssignment_head(q, x, p, zero)[cp, empty]]
    phave py : valueAt p one y := prependAssignment_tail(q, x, p, zero, one, y)[cp, stepOne,
        prependAssignment_head(zero, y, q, zero)[cq, empty]]
    phave vy : valueAt s two y := prependAssignment_tail(p, z, s, one, two, y)[cons, stepTwo, py]
    phave leftEq := equalEntries_iff_of_valueAt(..)[graph, iz, io, head, vx]
    phave rightEq := equalEntries_iff_of_valueAt(..)[graph, iz, it, head, vy]
    pconstructor
    · pintro (lhs | rhs)
      · pexact and_right[pair(z), or_left[and_left[leftEq, lhs]]]
      · pexact and_right[pair(z), or_right[and_left[rightEq, rhs]]]
    · pintro hb
      pcases and_left[pair(z), hb] with lhs | rhs
      · pexact or_left[and_right[leftEq, lhs]]
      · pexact or_right[and_right[rightEq, rhs]]

end ZF

end FOL

/-!
## Defining the successor of an element of a transitive set
`ZF.definableSubset_successor` shows that the successor of an element of a transitive set is a
definable subset of that set. It defines the successor of x by the formula z ∈ x ∨ z = x with
x as a parameter.
-/

namespace FOL

namespace ZF

open SetTheory

/-- The successor of an element of a transitive set is definable over that set. -/
fol_theorem definableSubset_successor : ZF ⊢ ∀ a x y, transitive a → x ∈ a →
    successor x y → definableSubset a y := by
  pintro a x y trans hx succ
  pcases ZF.emptySet with ⟨zero, empty⟩
  pcases successor_exists(zero) with ⟨one, stepOne⟩
  pcases successor_exists(one) with ⟨two, stepTwo⟩
  phave finiteZero := finiteOrdinal_empty(zero)[empty]
  phave finiteOne := finiteOrdinal_successor(zero, one)[finiteZero, stepOne]
  phave finiteTwo := finiteOrdinal_successor(one, two)[finiteOne, stepTwo]
  phave zeroIndex : zero ∈ two :=
    and_right[stepTwo(zero), or_left[successor_mem_self(zero, one)[stepOne]]]
  phave oneIndex : one ∈ two := successor_mem_self(one, two)[stepTwo]
  pcases assignment_successor_empty(a, zero, one, x)[empty, stepOne, hx]
    with ⟨p, assignmentP, parameterValue⟩
  phave defines := (definesRelation_or (fun s => (memberEntries s zero one))
      (fun s => (equalEntries s zero one)))(a, two)[finiteTwo,
      definesRelation_mem(a, two, zero, one)[finiteTwo, zeroIndex, oneIndex],
      definesRelation_equal(a, two, zero, one)[finiteTwo, zeroIndex, oneIndex]]
  papply (definableSubset_of_relation
    (fun s => (memberEntries s zero one) ∨ (equalEntries s zero one)))(a, y, one, p, two)[
    finiteOne, assignmentP, stepTwo, defines]
  · pintro z hz
    pcases and_left[succ(z), hz] with mem | eq
    · pexact trans(x, z)[hx, mem]
    · psubst eq
      pexact hx
  · pintro z s hza prepend ⟨graph, _⟩
    phave headValue := prependAssignment_head(p, z, s, zero)[prepend, empty]
    phave tailValue := prependAssignment_tail(p, z, s, zero, one, x)[prepend, stepOne,
        parameterValue]
    phave memIff := memberEntries_iff_of_valueAt(..)[graph, zeroIndex, oneIndex,
        headValue, tailValue]
    phave eqIff := equalEntries_iff_of_valueAt(..)[graph, zeroIndex, oneIndex,
        headValue, tailValue]
    pconstructor
    · pintro (mem | eq)
      · pexact and_right[succ(z), or_left[and_left[memIff, mem]]]
      · pexact and_right[succ(z), or_right[and_left[eqIff, eq]]]
    · pintro hz
      pcases and_left[succ(z), hz] with mem | eq
      · pexact or_left[and_right[memIff, mem]]
      · pexact or_right[and_right[eqIff, eq]]

end ZF

end FOL

/-!
## Defining the union of an element
`ZF.definableSubset_sUnion` shows that the union of an element of a transitive set is a
definable subset of that set.
-/

namespace FOL

namespace ZF

open SetTheory

/-- The union of an element of a transitive set is definable over that set. -/
fol_theorem definableSubset_sUnion : ZF ⊢ ∀ a x u, transitive a → x ∈ a →
    sUnion x u → definableSubset a u := by
  pintro a x u trans hx union
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, zeroOne, oneTwo, twoThree, finiteThree, hz, ho, ht⟩
  phave finiteZero := finiteOrdinal_empty(zero)[empty]
  phave finiteOne := finiteOrdinal_successor(zero, one)[finiteZero, zeroOne]
  phave finiteTwo := finiteOrdinal_successor(one, two)[finiteOne, oneTwo]
  pcases assignment_successor_empty(a, zero, one, x)[empty, zeroOne, hx]
    with ⟨p, assignmentP, parameterValue⟩
  phave leftRelation := definesRelation_mem(a, three, one, zero)[finiteThree, ho, hz]
  phave rightRelation := definesRelation_mem(a, three, zero, two)[finiteThree, hz, ht]
  phave body := (definesRelation_and
      (fun t => (memberEntries t one zero)) (fun t => (memberEntries t zero two)))(a, three)[
      finiteThree, leftRelation, rightRelation]
  phave existential := (definesRelation_exists
      (fun t => (memberEntries t one zero) ∧ (memberEntries t zero two)))(a, two, three)[
      finiteTwo, twoThree, body]
  papply (definableSubset_of_relation
      (fun s => ∃ w t, w ∈ a ∧ prependAssignment s w t ∧ assignment a three t ∧
        memberEntries t one zero ∧ memberEntries t zero two))(a, u, one, p, two)[finiteOne,
      assignmentP, oneTwo, existential]
  · pintro z hzu
    pcases and_left[union(z), hzu] with ⟨w, hwx, hzw⟩
    pexact trans(w, z)[trans(x, w)[hx, hwx], hzw]
  · pintro z s hza prependS rowS
    phave sz := prependAssignment_head(p, z, s, zero)[prependS, empty]
    phave sx := prependAssignment_tail(p, z, s, zero, one, x)[prependS, zeroOne, parameterValue]
    phave tests : ∀ w t, prependAssignment s w t → assignment a three t →
        (memberEntries t one zero ∧ memberEntries t zero two ↔
          z ∈ w ∧ w ∈ x)
    · pintro w t prependT ⟨graph, _⟩
      phave tw := prependAssignment_head(s, w, t, zero)[prependT, empty]
      phave tz := prependAssignment_tail(s, w, t, zero, one, z)[prependT, zeroOne, sz]
      phave tx := prependAssignment_tail(s, w, t, one, two, x)[prependT, oneTwo, sx]
      phave zw := memberEntries_iff_of_valueAt(..)[graph, ho, hz, tz, tw]
      phave wx := memberEntries_iff_of_valueAt(..)[graph, hz, ht, tw, tx]
      pconstructor
      · pintro ⟨hzMem, hwMem⟩
        pexact ⟨and_left[zw, hzMem], and_left[wx, hwMem]⟩
      · pintro ⟨hzMem, hwMem⟩
        pexact ⟨and_right[zw, hzMem], and_right[wx, hwMem]⟩
    pconstructor
    · pintro ⟨w, t, _, prependT, rowT, both⟩
      pcases and_left[tests(w, t)[prependT, rowT], both] with ⟨hzw, hwx⟩
      pexact and_right[union(z), ⟨w, hwx, hzw⟩]
    · pintro hzu
      pcases and_left[union(z), hzu] with ⟨w, hwx, hzw⟩
      phave hwa := trans(x, w)[hx, hwx]
      pcases prependAssignment_exists(a, two, three, s, w)[finiteTwo, twoThree, rowS, hwa]
        with ⟨t, rowT, prependT⟩
      pexact ⟨w, t, hwa, prependT, rowT, and_right[tests(w, t)[prependT, rowT], ⟨hzw, hwx⟩]⟩

end ZF

end FOL

/-!
## Defining the subsets of an element
`ZF.definableSubset_subsets` shows that the intersection of a transitive set with the power set
of one of its elements is a definable subset.
-/

namespace FOL

namespace ZF

open SetTheory

/-- The members of a transitive set that are subsets of one of its elements form a
definable subset. -/
fol_theorem definableSubset_subsets : ZF ⊢ ∀ b a d, transitive b → a ∈ b →
    (∀ x, x ∈ d ↔ x ∈ b ∧ subset x a) → definableSubset b d := by
  pintro b a d trans ha subsets
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, zeroOne, oneTwo, twoThree, finiteThree, hz, ho, ht⟩
  phave finiteZero := finiteOrdinal_empty(zero)[empty]
  phave finiteOne := finiteOrdinal_successor(zero, one)[finiteZero, zeroOne]
  phave finiteTwo := finiteOrdinal_successor(one, two)[finiteOne, oneTwo]
  pcases assignment_successor_empty(b, zero, one, a)[empty, zeroOne, ha]
    with ⟨p, assignmentP, parameterValue⟩
  phave antecedent := definesRelation_mem(b, three, zero, one)[finiteThree, hz, ho]
  phave consequent := definesRelation_mem(b, three, zero, two)[finiteThree, hz, ht]
  phave implication := (definesRelation_imp
      (fun t => (memberEntries t zero one)) (fun t => (memberEntries t zero two)))(b, three)[
      finiteThree, antecedent, consequent]
  phave universal := (definesRelation_all
      (fun t => (memberEntries t zero one) → (memberEntries t zero two)))(b, two, three)[
      finiteTwo, twoThree, implication]
  papply (definableSubset_of_relation
      (fun s => ∀ z t, z ∈ b → prependAssignment s z t → assignment b three t →
        memberEntries t zero one → memberEntries t zero two))(b, d, one, p, two)[finiteOne,
      assignmentP, oneTwo, universal]
  · pintro x hxd
    pexact and_left[and_left[subsets(x), hxd]]
  · pintro x s hxb prependS rowS
    phave sx := prependAssignment_head(p, x, s, zero)[prependS, empty]
    phave sa := prependAssignment_tail(p, x, s, zero, one, a)[prependS, zeroOne, parameterValue]
    phave tests : ∀ z t, prependAssignment s z t → assignment b three t →
        (memberEntries t zero one → memberEntries t zero two ↔ z ∈ x → z ∈ a)
    · pintro z t prependT ⟨graph, _⟩
      phave tz := prependAssignment_head(s, z, t, zero)[prependT, empty]
      phave tx := prependAssignment_tail(s, z, t, zero, one, x)[prependT, zeroOne, sx]
      phave ta := prependAssignment_tail(s, z, t, one, two, a)[prependT, oneTwo, sa]
      phave zx := memberEntries_iff_of_valueAt(..)[graph, hz, ho, tz, tx]
      phave za := memberEntries_iff_of_valueAt(..)[graph, hz, ht, tz, ta]
      pconstructor
      · pintro test hzx
        pexact and_left[za, test[and_right[zx, hzx]]]
      · pintro sub mem
        pexact and_right[za, sub[and_left[zx, mem]]]
    pconstructor
    · pintro allRows
      papply subsets(x)
      pconstructor
      · pexact hxb
      · pintro z hzx
        phave hzb := trans(x, z)[hxb, hzx]
        pcases prependAssignment_exists(b, two, three, s, z)[finiteTwo, twoThree, rowS, hzb]
          with ⟨t, rowT, prependT⟩
        pexact and_left[tests(z, t)[prependT, rowT], allRows(z, t)[hzb, prependT, rowT], hzx]
    · pintro hxd z t hzb prependT rowT
      pexact and_right[tests(z, t)[prependT, rowT], and_right[and_left[subsets(x), hxd]](z)]

end ZF

end FOL

/-!
## Defining the ordinals in a transitive set
`ZF.definableSubset_ordinals` shows that the set of ordinals belonging to a transitive set is a
definable subset, defined without extra parameters.
-/

namespace FOL

namespace ZF

open SetTheory

/-- The subset of a transitive set consisting of its ordinals is definable over that set. -/
fol_theorem definableSubset_ordinals : ZF ⊢ ∀ a d, transitive a →
    (∀ x, x ∈ d ↔ x ∈ a ∧ ordinal x) → definableSubset a d := by
  pintro a d trans members
  pcases finiteOrdinal_three_exists with
    ⟨zero, one, two, three, empty, stepOne, stepTwo, stepThree, finiteThree,
      zeroThree, oneThree, twoThree⟩
  pcases successor_exists(three) with ⟨four, stepFour⟩
  phave finiteZero := finiteOrdinal_empty(zero)[empty]
  phave finiteOne := finiteOrdinal_of_mem(three, one)[finiteThree, oneThree]
  phave finiteTwo := finiteOrdinal_of_mem(three, two)[finiteThree, twoThree]
  phave finiteFour := finiteOrdinal_successor(three, four)[finiteThree, stepFour]
  phave zeroTwo : zero ∈ two :=
    and_right[stepTwo(zero), or_left[successor_mem_self(zero, one)[stepOne]]]
  phave zeroFour : zero ∈ four := and_right[stepFour(zero), or_left[zeroThree]]
  phave oneFour : one ∈ four := and_right[stepFour(one), or_left[oneThree]]
  phave twoFour : two ∈ four := and_right[stepFour(two), or_left[twoThree]]
  phave threeFour : three ∈ four := successor_mem_self(three, four)[stepFour]
  phave definesFour : (definesRelation (fun s =>
      ∀ x u v w, valueAt s three x →
      valueAt s two u →
      valueAt s one v →
      valueAt s zero w →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, four)
  · papply (definesRelation_congr (fun s =>
      ((memberEntries s one three) →
        (memberEntries s zero one) → (memberEntries s zero three)) ∧
      ((memberEntries s two three) →
        (memberEntries s one two) → (memberEntries s zero one) →
        (memberEntries s zero two)))
      (fun s => ∀ x u v w, valueAt s three x →
      valueAt s two u →
      valueAt s one v →
      valueAt s zero w →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, four)
    · papply (definesRelation_and (fun s =>
        ((memberEntries s one three) →
          (memberEntries s zero one) → (memberEntries s zero three)))
        (fun s => ((memberEntries s two three) →
          (memberEntries s one two) → (memberEntries s zero one) →
          (memberEntries s zero two))))(a, four)[finiteFour]
      · papply (definesRelation_imp (fun s => (memberEntries s one three))
          (fun s => (memberEntries s zero one) →
          (memberEntries s zero three)))(a, four)[finiteFour,
          definesRelation_mem(a, four, one, three)[finiteFour, oneFour, threeFour]]
        pexact (definesRelation_imp (fun s => (memberEntries s zero one))
            (fun s => (memberEntries s zero three)))(a, four)[finiteFour,
            definesRelation_mem(a, four, zero, one)[finiteFour, zeroFour, oneFour],
            definesRelation_mem(a, four, zero, three)[finiteFour, zeroFour, threeFour]]
      · papply (definesRelation_imp (fun s => (memberEntries s two three))
          (fun s => (memberEntries s one two) →
          (memberEntries s zero one) → (memberEntries s zero two)))(a, four)[finiteFour,
          definesRelation_mem(a, four, two, three)[finiteFour, twoFour, threeFour]]
        papply (definesRelation_imp (fun s => (memberEntries s one two))
            (fun s => (memberEntries s zero one) →
            (memberEntries s zero two)))(a, four)[finiteFour,
            definesRelation_mem(a, four, one, two)[finiteFour, oneFour, twoFour]]
        pexact (definesRelation_imp (fun s => (memberEntries s zero one))
            (fun s => (memberEntries s zero two)))(a, four)[finiteFour,
            definesRelation_mem(a, four, zero, one)[finiteFour, zeroFour, oneFour],
            definesRelation_mem(a, four, zero, two)[finiteFour, zeroFour, twoFour]]
    · pintro s row
      phave graph : functionOn s four := and_left[row]
      pconstructor
      · pintro ⟨transX, transMembers⟩ x u v w hx hu hv hw
        phave vx := memberEntries_iff_of_valueAt(..)[graph, oneFour, threeFour, hv, hx]
        phave wv := memberEntries_iff_of_valueAt(..)[graph, zeroFour, oneFour, hw, hv]
        phave wx := memberEntries_iff_of_valueAt(..)[graph, zeroFour, threeFour, hw, hx]
        phave ux := memberEntries_iff_of_valueAt(..)[graph, twoFour, threeFour, hu, hx]
        phave vu := memberEntries_iff_of_valueAt(..)[graph, oneFour, twoFour, hv, hu]
        phave wu := memberEntries_iff_of_valueAt(..)[graph, zeroFour, twoFour, hw, hu]
        pconstructor
        · pintro hvx hwv
          pexact and_left[wx, transX[and_right[vx, hvx], and_right[wv, hwv]]]
        · pintro hux hvu hwv
          phave entries := transMembers[and_right[ux, hux], and_right[vu, hvu], and_right[wv, hwv]]
          pexact and_left[wu, entries]
      · pintro test
        pcases assignment_valueAt_exists(a, four, s, three)[row, threeFour] with ⟨x, hx⟩
        pcases assignment_valueAt_exists(a, four, s, two)[row, twoFour] with ⟨u, hu⟩
        pcases assignment_valueAt_exists(a, four, s, one)[row, oneFour] with ⟨v, hv⟩
        pcases assignment_valueAt_exists(a, four, s, zero)[row, zeroFour] with ⟨w, hw⟩
        phave vx := memberEntries_iff_of_valueAt(..)[graph, oneFour, threeFour, hv, hx]
        phave wv := memberEntries_iff_of_valueAt(..)[graph, zeroFour, oneFour, hw, hv]
        phave wx := memberEntries_iff_of_valueAt(..)[graph, zeroFour, threeFour, hw, hx]
        phave ux := memberEntries_iff_of_valueAt(..)[graph, twoFour, threeFour, hu, hx]
        phave vu := memberEntries_iff_of_valueAt(..)[graph, oneFour, twoFour, hv, hu]
        phave wu := memberEntries_iff_of_valueAt(..)[graph, zeroFour, twoFour, hw, hu]
        pcases test(x, u, v, w)[hx, hu, hv, hw] with ⟨transX, transMembers⟩
        pconstructor
        · pintro hvx hwv
          pexact and_right[wx, transX[and_left[vx, hvx], and_left[wv, hwv]]]
        · pintro hux hvu hwv
          phave member := transMembers[and_left[ux, hux], and_left[vu, hvu], and_left[wv, hwv]]
          pexact and_right[wu, member]
  phave tailValue : ∀ p x s i j y, prependAssignment p x s →
      successor i j → valueAt s j y → valueAt p i y
  · pintro p x s i j y prepend step value
    pcases and_left[prepend(j, y), value] with ⟨emptyIndex, _⟩ | ⟨k, otherStep, previous⟩
    · pexact false_elim[empty_not_successor(j, i)[emptyIndex, step]]
    · psubst successor_inj(i, k, j)[step, otherStep]
      pexact previous
  phave definesThree : (definesRelation (fun s =>
      ∀ w, w ∈ a →
      ∀ x u v, valueAt s two x →
      valueAt s one u →
      valueAt s zero v →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, three)
  · papply (definesRelation_boundedAll
      (fun s w => ∀ x u v, valueAt s two x → valueAt s one u → valueAt s zero v →
        (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
      (fun t => ∀ x u v w, valueAt t three x →
      valueAt t two u →
      valueAt t one v →
      valueAt t zero w →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, three, four)[
      finiteThree, stepFour, definesFour]
    pintro s w t row hw prepend ⟨graph, _⟩
    phave head := prependAssignment_head(s, w, t, zero)[prepend, empty]
    pconstructor
    · pintro test x u v hx hu hv
      pexact test(x, u, v, w)[prependAssignment_tail(..)[prepend, stepThree, hx],
          prependAssignment_tail(..)[prepend, stepTwo, hu],
          prependAssignment_tail(..)[prepend, stepOne, hv], head]
    · pintro test x u v newW hx hu hv newValue
      psubst valueAt_unique(..)[graph, zeroFour, newValue, head]
      pexact test(x, u, v)[tailValue(..)[prepend, stepThree, hx],
          tailValue(..)[prepend, stepTwo, hu], tailValue(..)[prepend, stepOne, hv]]
  phave definesTwo : (definesRelation (fun s =>
      ∀ v, v ∈ a → ∀ w, w ∈ a →
      ∀ x u, valueAt s one x →
      valueAt s zero u →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, two)
  · papply (definesRelation_boundedAll
      (fun s v => ∀ w, w ∈ a →
        ∀ x u, valueAt s one x → valueAt s zero u →
        (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
      (fun t => ∀ w, w ∈ a →
      ∀ x u v, valueAt t two x →
      valueAt t one u →
      valueAt t zero v →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, two, three)[
      finiteTwo, stepThree, definesThree]
    pintro s v t row hv prepend ⟨graph, _⟩
    phave head := prependAssignment_head(s, v, t, zero)[prepend, empty]
    pconstructor
    · pintro test w hw x u hx hu
      pexact test(w)[hw](x, u, v)[prependAssignment_tail(..)[prepend, stepTwo, hx],
          prependAssignment_tail(..)[prepend, stepOne, hu], head]
    · pintro test w hw x u newV hx hu newValue
      psubst valueAt_unique(..)[graph, zeroThree, newValue, head]
      pexact test(w)[hw](x, u)[tailValue(..)[prepend, stepTwo, hx],
          tailValue(..)[prepend, stepOne, hu]]
  phave definesOne : (definesRelation (fun s =>
      ∀ u, u ∈ a → ∀ v, v ∈ a → ∀ w, w ∈ a →
      ∀ x, valueAt s zero x →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, one)
  · papply (definesRelation_boundedAll
      (fun s u => ∀ v, v ∈ a → ∀ w, w ∈ a →
        ∀ x, valueAt s zero x →
        (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u))
      (fun t => ∀ v, v ∈ a → ∀ w, w ∈ a →
      ∀ x u, valueAt t one x →
      valueAt t zero u →
      (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, one, two)[
      finiteOne, stepTwo, definesTwo]
    pintro s u t row hu prepend ⟨graph, _⟩
    phave head := prependAssignment_head(s, u, t, zero)[prepend, empty]
    pconstructor
    · pintro test v hv w hw x hx
      pexact test(v)[hv](w)[hw](x, u)[prependAssignment_tail(..)[prepend, stepOne, hx], head]
    · pintro test v hv w hw x newU hx newValue
      psubst valueAt_unique(..)[graph, zeroTwo, newValue, head]
      pexact test(v)[hv](w)[hw](x)[tailValue(..)[prepend, stepOne, hx]]
  papply (definableSubset_of_relation (fun s =>
    ∀ u, u ∈ a → ∀ v, v ∈ a → ∀ w, w ∈ a →
    ∀ x, valueAt s zero x →
    (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)))(a, d, zero, zero, one)[
    finiteZero, assignment_empty(a, zero)[empty], stepOne, definesOne]
  · pintro x hx
    pexact and_left[and_left[members(x), hx]]
  · pintro x s hx prepend row
    phave value := prependAssignment_head(zero, x, s, zero)[prepend, empty]
    pconstructor
    · pintro test
      phave bounded : ∀ u, u ∈ a → ∀ v, v ∈ a → ∀ w, w ∈ a →
          (v ∈ x → w ∈ v → w ∈ x) ∧ (u ∈ x → v ∈ u → w ∈ v → w ∈ u)
      · pintro u hu v hv w hw
        pexact test(u)[hu](v)[hv](w)[hw](x)[value]
      papply members(x)
      pconstructor
      · pexact hx
      · pconstructor
        · pintro v w hv hw
          phave va := trans(x, v)[hx, hv]
          phave wa := trans(v, w)[va, hw]
          pexact and_left[bounded(x)[hx](v)[va](w)[wa], hv, hw]
        · pintro u hu v w hv hw
          phave ua := trans(x, u)[hx, hu]
          phave va := trans(u, v)[ua, hv]
          phave wa := trans(v, w)[va, hw]
          pexact and_right[bounded(u)[ua](v)[va](w)[wa], hu, hv, hw]
    · pintro hd u hu v hv w hw z hz
      phave zeroIndex := successor_mem_self(zero, one)[stepOne]
      psubst valueAt_unique(..)[and_left[row], zeroIndex, hz, value]
      pcases and_right[and_left[members(x), hd]] with ⟨transX, transMembers⟩
      pconstructor
      · pexact transX(v, w)
      · pintro hux
        pexact transMembers(u)[hux](v, w)

end ZF

end FOL

end
