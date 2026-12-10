module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Definability
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Foundations.Satisfaction
public import PRAProver.Library.FOL.SetTheory.Theorems.ZF.Function.Assignment

/-!
# Variable assignments, definable relations, and the definable powerset

This module proves that definable relations are closed under logical connectives and
quantifiers, establishes total evaluation of all internal formula codes, and builds the definable
powerset used at successor stages of the constructible hierarchy.

A predicate on assignments of a fixed length is definable (`SetTheory.definesRelation`) when
some formula code has a truth set consisting of the assignments that satisfy the predicate. The
closure theorems start with equality and membership between two entries of an assignment and
continue through the connectives and quantifiers. `ZF.exists_unique_definablePowerset` constructs
for every domain `a` the unique set of subsets of `a` definable with parameters from `a`.
-/

pra

namespace FOL

namespace ZF

open SetTheory

/-! ## The empty assignment -/

fol_theorem assignment_empty : ZF ⊢ ∀ a zero, empty zero → assignment a zero zero := by
  pintro a zero empty
  pconstructor
  · pconstructor
    · pintro p hp
      pexact false_elim[empty(p)[hp]]
    · pintro i hi
      pexact false_elim[empty(i)[hi]]
  · pintro i x ⟨p, hp, _⟩
    pexact false_elim[empty(p)[hp]]

/-! ## One-variable assignments -/

fol_theorem unaryAssignment_value_eq : ZF ⊢ ∀ n e s x i y, empty e →
    successor e n → functionOn s n → valueAt s e x → valueAt s i y → y = x := by
  pintro n e s x i y he succ graph hx hy
  phave index : i ∈ n
  · pcases hy with ⟨p, hp, pair⟩
    pcases graph with ⟨entries, _⟩
    pcases entries(p)[hp] with ⟨j, z, hj, other⟩
    pcases orderedPair_inj(i, y, j, z, p)[pair, other] with ⟨ei, _⟩
    psubst ei
    pexact hj
  phave ei : i = e := and_left[empty_successor_mem(e, n, i)[he, succ], index]
  papply valueAt_unique(s, n, i, y, x)[graph, index, hy]
  psubst ei
  pexact hx

fol_theorem unaryAssignment_unique : ZF ⊢ ∀ e n x s t, empty e → successor e n →
    functionOn s n → valueAt s e x → functionOn t n → valueAt t e x → s = t := by
  pintro e n x s t he succ hs hx ht hy
  papply ZF.extensionality(s, t)
  pintro p
  pconstructor
  · phave incl : ∀ q, q ∈ s → q ∈ t
    · papply graph_subset_of_values(s, t, n)[hs]
      pintro i a hi ha
      phave ei : i = e := and_left[empty_successor_mem(e, n, i)[he, succ], hi]
      phave ea : a = x := unaryAssignment_value_eq(n, e, s, x, i, a)[he, succ, hs, hx, ha]
      psubst ei
      psubst ea
      pexact hy
    pexact incl(p)
  · phave incl : ∀ q, q ∈ t → q ∈ s
    · papply graph_subset_of_values(t, s, n)[ht]
      pintro i a hi ha
      phave ei : i = e := and_left[empty_successor_mem(e, n, i)[he, succ], hi]
      phave ea : a = x := unaryAssignment_value_eq(n, e, t, x, i, a)[he, succ, ht, hy, ha]
      psubst ei
      psubst ea
      pexact hx
    pexact incl(p)

/-- The assignments with one variable form a set, including when the value set is empty. -/
fol_theorem unary_assignmentSet_exists : ZF ⊢ ∀ a e n, empty e → successor e n →
    ∃ rows, assignmentSet(a, n, rows) := by
  pintro a e n he succ
  phave collected : ∃ rows, ∀ s,
      s ∈ rows ↔ ∃ x, x ∈ a ∧ functionOn s n ∧ valueAt s e x
  · phave collect :
        (∀ x, x ∈ a → ∃ s, (functionOn s n ∧ valueAt s e x) ∧
          ∀ t, functionOn t n ∧ valueAt t e x → t = s) →
        ∃ rows, ∀ s, s ∈ rows ↔ ∃ x, x ∈ a ∧ functionOn s n ∧ valueAt s e x
    · pexact (ZF.replacement
        (fun domain x s => (functionOn s n) ∧ (valueAt s e x)))(a)
    papply collect
    pintro x hx
    pcases functionOn_successor_empty(e, n, x)[he, succ] with ⟨s, hs, hv⟩
    pexists s
    pconstructor
    · pexact ⟨hs, hv⟩
    · pintro t ⟨hfun, hvalue⟩
      pexact unaryAssignment_unique(e, n, x, t, s)[he, succ, hfun, hvalue, hs, hv]
  pcases collected with ⟨rows, hr⟩
  pexists rows
  pintro s
  pconstructor
  · pintro hs
    pcases and_left[hr(s), hs] with ⟨x, hx, graph, value⟩
    pconstructor
    · pexact graph
    · pintro i y hy
      phave eq : y = x :=
          unaryAssignment_value_eq(n, e, s, x, i, y)[he, succ, graph, value, hy]
      psubst eq
      pexact hx
  · pintro ⟨graph, range⟩
    pcases and_right[graph](e)[successor_mem_self(e, n)[succ]] with ⟨x, value, _⟩
    pexact and_right[hr(s), ⟨x, range(e, x)[value], graph, value⟩]

/-!
## Extending an assignment at a binder
`ZF.prependAssignment_exists` extends an assignment when crossing a quantifier.
-/

fol_theorem prependAssignment_head : ZF ⊢ ∀ p x s z, prependAssignment p x s →
    empty z → valueAt s z x := by
  pintro p x s z cons empty
  pexact and_right[cons(z, x), or_left[⟨empty, rfl⟩]]

fol_theorem prependAssignment_tail : ZF ⊢ ∀ p x s j k y, prependAssignment p x s →
    successor j k → valueAt p j y → valueAt s k y := by
  pintro p x s j k y cons succ value
  pexact and_right[cons(k, y), or_right[⟨j, succ, value⟩]]

fol_theorem prependAssignment_exists : ZF ⊢ ∀ a m n p x,
    finiteOrdinal m → successor m n → assignment a m p → x ∈ a →
    ∃ s, assignment a n s ∧ prependAssignment p x s := by
  pintro a m n p x finite succ ⟨graph, range⟩ hx
  phave entries : ∀ i, i ∈ n → ∃ y, prependedValue p x i y ∧
      ∀ v, prependedValue p x i v → v = y
  · pintro i hi
    pcases finiteOrdinal_successor(m, n)[finite, succ] with ⟨ord, cases⟩
    pcases cases(i)[or_left[hi]] with zero | ⟨j, step⟩
    · pexists x
      pconstructor
      · pexact or_left[⟨zero, rfl⟩]
      · pintro v (⟨_, eq⟩ | ⟨j, step, _⟩)
        · pexact eq
        · pexact false_elim[empty_not_successor(i, j)[zero, step]]
    · phave ji : j ∈ i := successor_mem_self(j, i)[step]
      phave jm : j ∈ m
      · pcases and_left[succ(i), hi] with im | eq
        · pexact mem_of_mem_of_ordinal(m, i, j)[and_left[finite], im, ji]
        · psubst eq_symm[eq]
          pexact ji
      pcases and_right[graph](j)[jm] with ⟨y, hy, unique⟩
      pexists y
      pconstructor
      · pexact or_right[⟨j, step, hy⟩]
      · pintro v (⟨zero, _⟩ | ⟨l, ls, value⟩)
        · pexact false_elim[zero(j)[ji]]
        · phave eq : l = j := successor_inj(l, j, i)[ls, step]
          prw [eq] at value
          pexact unique(v)[value]
  pcases (functionGraph_exists (fun i y => (prependedValue p x i y)))(n)[entries]
      with ⟨s, func, values⟩
  pexists s
  pconstructor
  · pconstructor
    · pexact func
    · pintro i y value
      pcases and_left[and_left[values(i, y), value]] with ⟨_, eq⟩ | ⟨j, _, v⟩
      · psubst eq
        pexact hx
      · pexact range(j, y)[v]
  · pintro i y
    pconstructor
    · pintro v
      pexact and_left[and_left[values(i, y), v]]
    · pintro entry
      papply and_right[values(i, y)]
      pconstructor
      · pexact entry
      · pcases entry with ⟨zero, _⟩ | ⟨j, next, v⟩
        · pexact zero_mem_finite_successor(m, n, i)[finite, succ, zero]
        · phave jm := mem_of_valueAt(p, m, j, y)[graph, v]
          pexact successor_mem_finite_successor(m, n, j, i)[finite, succ, jm, next]

end ZF

end FOL

/-!
## The definable powerset of a set
`ZF.exists_unique_definablePowerset` constructs the set of subsets of a domain definable with
parameters from that domain, and shows that it is unique.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem definableSubset_sub : ZF ⊢ ∀ a b x, definableSubset a b → x ∈ b → x ∈ a := by
  pintro a b x ⟨m, p, n, e, r, _, _, _, _, _, defines⟩ hx
  pexact and_left[and_left[defines(x), hx]]

fol_theorem exists_definablePowerset : ZF ⊢ ∀ base, ∃ d, definablePowerset base d := by
  pintro base
  pcases ZF.powerSet(base) with ⟨p, powers⟩
  papply (separate_bounded_predicate (fun x => (definableSubset base x)))(p)
  pintro b definable
  papply and_right[powers(b)]
  pintro x hx
  pexact definableSubset_sub(base, b, x)[definable, hx]

fol_theorem definablePowerset_unique : ZF ⊢ ∀ a d f,
    definablePowerset a d → definablePowerset a f → d = f := by
  pintro a d f hd hf
  papply ZF.extensionality(d, f)
  pintro b
  pconstructor
  · pintro h
    pexact and_right[hf(b), and_left[hd(b), h]]
  · pintro h
    pexact and_right[hd(b), and_left[hf(b), h]]

fol_theorem exists_unique_definablePowerset : ZF ⊢ ∀ a,
    ∃ d, definablePowerset a d ∧ ∀ f, definablePowerset a f → f = d := by
  pintro a
  pcases exists_definablePowerset(a) with ⟨d, hd⟩
  pexists d
  pconstructor
  · pexact hd
  · pintro f hf
    pexact definablePowerset_unique(a, f, d)[hf, hd]

fol_theorem definablePowerset_empty_of_definable : ZF ⊢ ∀ e one,
    empty e → successor e one → definableSubset e e → definablePowerset e one := by
  pintro e one empty succ self b
  pconstructor
  · pintro hb
    pcases and_left[succ(b), hb] with impossible | eq
    · pexact false_elim[empty(b)[impossible]]
    · psubst eq
      pexact self
  · pintro definable
    papply and_right[succ(b)]
    pright
    papply ZF.extensionality(b, e)
    pintro x
    pconstructor
    · pintro hx
      pexact definableSubset_sub(e, b, x)[definable, hx]
    · pintro hx
      pexact false_elim[empty(x)[hx]]

end ZF

end FOL

/-! ## Sets of finite assignments -/

namespace FOL

namespace ZF

open SetTheory

fol_theorem empty_successor_successor_successor_mem : ZF ⊢ ∀ e one two three i,
    empty e → successor e one → successor one two → successor two three →
    (i ∈ three ↔ i = e ∨ i = one ∨ i = two) := by
  pintro e one two three i he hone htwo hthree
  phave old : i ∈ two ↔ i = e ∨ i = one :=
      empty_successor_successor_mem(e, one, two, i)[he, hone, htwo]
  pconstructor
  · pintro hi
    pcases and_left[hthree(i), hi] with hi | eq
    · pcases and_left[old, hi] with eq | eq
      · pexact or_left[eq]
      · pexact or_right[or_left[eq]]
    · pexact or_right[or_right[eq]]
  · pintro cases
    papply and_right[hthree(i)]
    pcases cases with ei | ei | ei
    · pexact or_left[and_right[old, or_left[ei]]]
    · pexact or_left[and_right[old, or_right[ei]]]
    · pexact or_right[ei]

/-- Any three values in `a` are the coordinates of an assignment in `rows`. -/
fol_theorem assignmentSet_realize_three : ZF ⊢ ∀ a e one two three rows x y z,
    empty e → successor e one → successor one two → successor two three →
    assignmentSet(a, three, rows) → x ∈ a → y ∈ a → z ∈ a →
    ∃ s, s ∈ rows ∧ valueAt s e x ∧ valueAt s one y ∧ valueAt s two z := by
  pintro a e one two three rows x y z he hone htwo hthree hrows hx hy hz
  phave valueAt_index : ∀ s n i x,
    functionOn s n → valueAt s i x → i ∈ n
  · pintro s n i x ⟨entries, _⟩ ⟨p, hp, pair⟩
    pcases entries(p)[hp] with ⟨j, y, hj, other⟩
    pcases orderedPair_inj(i, x, j, y, p)[pair, other] with ⟨ei, _⟩
    psubst ei
    pexact hj
  pcases functionOn_successor_successor_empty(e, one, two, x, y)[he, hone, htwo]
      with ⟨h, hfun, hvalx, hvaly⟩
  pcases functionOn_append(h, two, three, z)[hfun, not_mem_self(two), hthree]
      with ⟨s, graph, old, valz⟩
  phave valx : valueAt s e x := and_right[old(e, x)[valueAt_index(h, two, e, x)[hfun, hvalx]],
      hvalx]
  phave valy : valueAt s one y := and_right[old(one, y)[successor_mem_self(one, two)[htwo]], hvaly]
  pexists s
  pconstructor
  · papply and_right[hrows(s)]
    pconstructor
    · pexact graph
    pintro i v value
    phave hi : i ∈ three := valueAt_index(s, three, i, v)[graph, value]
    pcases and_left[empty_successor_successor_successor_mem(e, one, two, three, i)[he, hone, htwo,
        hthree], hi]
        with eq | eq | eq
    · phave ev : v = x
      · papply valueAt_unique(s, three, i, v, x)[graph, hi, value]
        psubst eq
        pexact valx
      psubst ev
      pexact hx
    · phave ev : v = y
      · papply valueAt_unique(s, three, i, v, y)[graph, hi, value]
        psubst eq
        pexact valy
      psubst ev
      pexact hy
    · phave ev : v = z
      · papply valueAt_unique(s, three, i, v, z)[graph, hi, value]
        psubst eq
        pexact valz
      psubst ev
      pexact hz
  · pexact ⟨valx, valy, valz⟩

end ZF

end FOL

namespace FOL

namespace SetTheory

/-- Some numerical formula code defines the given predicate on assignments of length n. -/
fol_def definesRelation over SetTheory (P : formula of 1) : formula of 2 := fun a n =>
  ∃ e r, finiteOrdinal e ∧ formulaExtension a n e r ∧
    ∀ s, s ∈ r ↔ assignment a n s ∧ P(s)

end SetTheory

namespace ZF

open SetTheory

/-!
## Atomic definable relations
`ZF.definesRelation_equal` and `ZF.definesRelation_mem` show that equality and membership
between two entries of an assignment are definable.
-/

fol_theorem assignment_separation (P : formula of 1) : ZF ⊢ ∀ a n,
    ∃ r, ∀ s, s ∈ r ↔ assignment a n s ∧ P(s) := by
  pintro a n
  pcases assignmentSet_exists(a, n) with ⟨rows, spec⟩
  papply (separate_bounded_predicate (fun s => (assignment a n s) ∧ P(s)))(rows)
  pintro s ⟨row, _⟩
  pexact and_right[spec(s), row]

fol_theorem definesRelation_congr (P Q : formula of 1) : ZF ⊢ ∀ a n,
    (definesRelation P)(a, n) → (∀ s, assignment a n s → (P(s) ↔ Q(s))) →
    (definesRelation Q)(a, n) := by
  pintro a n ⟨e, r, finite, ext, spec⟩ equiv
  pexists e, r
  pconstructor
  · pexact finite
  pconstructor
  · pexact ext
  pintro s
  pconstructor
  · pintro hs
    pcases and_left[spec(s), hs] with ⟨row, hp⟩
    pexact ⟨row, and_left[equiv(s)[row], hp]⟩
  · pintro ⟨row, hq⟩
    pexact and_right[spec(s), ⟨row, and_right[equiv(s)[row], hq]⟩]

fol_theorem definesRelation_equal : ZF ⊢ ∀ a n i j, finiteOrdinal n → i ∈ n → j ∈ n →
    (definesRelation (fun s => (equalEntries s i j)))(a, n) := by
  pintro a n i j finite hi hj
  pcases exists_equalCode(i, j)[finiteOrdinal_of_mem(n, i)[finite, hi],
      finiteOrdinal_of_mem(n, j)[finite, hj]] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => (equalEntries s i j)))(a, n) with ⟨r, truth⟩
  pexists e, r
  pexact ⟨fe, formulaExtension_equal(a, n, e, r, i, j)[finite, he, hi, hj, truth], truth⟩

fol_theorem definesRelation_mem : ZF ⊢ ∀ a n i j, finiteOrdinal n → i ∈ n → j ∈ n →
    (definesRelation (fun s => (memberEntries s i j)))(a, n) := by
  pintro a n i j finite hi hj
  pcases exists_memCode(i, j)[finiteOrdinal_of_mem(n, i)[finite, hi],
      finiteOrdinal_of_mem(n, j)[finite, hj]] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => (memberEntries s i j)))(a, n) with ⟨r, truth⟩
  pexists e, r
  pexact ⟨fe, formulaExtension_mem(a, n, e, r, i, j)[finite, he, hi, hj, truth], truth⟩

fol_theorem definesRelation_false : ZF ⊢ ∀ a n, finiteOrdinal n →
    (definesRelation (fun s => ⊥))(a, n) := by
  pintro a n finite
  pcases ZF.emptySet with ⟨z, empty⟩
  pexists z, z
  pconstructor
  · pexact finiteOrdinal_empty(z)[empty]
  pconstructor
  · pexact formulaExtension_falsum(a, n, z, z)[finite, empty, empty]
  pintro s
  pconstructor
  · pintro hs
    pexact false_elim[empty(s)[hs]]
  · pintro ⟨_, absurd⟩
    pexact false_elim[absurd]

/-!
## Logical operations on definable relations
`ZF.definesRelation_imp` and `ZF.definesRelation_all` close definable relations under
implication and universal quantification over the domain. The section also covers negation,
disjunction, conjunction, and existential quantification.
-/

fol_theorem definesRelation_imp (P Q : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal n →
    (definesRelation P)(a, n) → (definesRelation Q)(a, n) →
    (definesRelation (fun s => P(s) → Q(s)))(a, n) := by
  pintro a n finite ⟨p, u, fp, leftExt, hu⟩ ⟨q, v, fq, rightExt, hv⟩
  pcases exists_impCode(p, q)[fp, fq] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => s ∈ u → s ∈ v))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_imp(a, n, e, r, p, q, u, v)[finite, he, leftExt, rightExt, truth]
  pintro s
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨row, fn⟩
    pconstructor
    · pexact row
    · pintro hp
      phave inV := fn[and_right[hu(s), ⟨row, hp⟩]]
      pexact and_right[and_left[hv(s), inV]]
  · pintro ⟨row, fn⟩
    papply and_right[truth(s)]
    pconstructor
    · pexact row
    · pintro hs
      pexact and_right[hv(s), ⟨row, fn[and_right[and_left[hu(s), hs]]]⟩]

fol_theorem definesRelation_not (P : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal n →
    (definesRelation P)(a, n) → (definesRelation (fun s => ¬ P(s)))(a, n) := by
  pintro a n finite hyp
  pexact (definesRelation_imp P (fun s => ⊥))(a, n)[finite, hyp,
      definesRelation_false(a, n)[finite]]

fol_theorem definesRelation_or (P Q : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal n →
    (definesRelation P)(a, n) → (definesRelation Q)(a, n) →
    (definesRelation (fun s => P(s) ∨ Q(s)))(a, n) := by
  pintro a n finite ⟨p, u, fp, leftExt, hu⟩ ⟨q, v, fq, rightExt, hv⟩
  pcases exists_disjCode(p, q)[fp, fq] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => s ∈ u ∨ s ∈ v))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_disj(a, n, e, r, p, q, u, v)[finite, he, leftExt, rightExt, truth]
  pintro s
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨row, parts⟩
    pconstructor
    · pexact row
    · pcases parts with x | y
      · pexact or_left[and_right[and_left[hu(s), x]]]
      · pexact or_right[and_right[and_left[hv(s), y]]]
  · pintro ⟨row, parts⟩
    pcases parts with x | y
    · pexact and_right[truth(s), ⟨row, or_left[and_right[hu(s), ⟨row, x⟩]]⟩]
    · pexact and_right[truth(s), ⟨row, or_right[and_right[hv(s), ⟨row, y⟩]]⟩]

fol_theorem definesRelation_and (P Q : formula of 1) : ZF ⊢ ∀ a n, finiteOrdinal n →
    (definesRelation P)(a, n) → (definesRelation Q)(a, n) →
    (definesRelation (fun s => P(s) ∧ Q(s)))(a, n) := by
  pintro a n finite ⟨p, u, fp, leftExt, hu⟩ ⟨q, v, fq, rightExt, hv⟩
  pcases exists_conjCode(p, q)[fp, fq] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => s ∈ u ∧ s ∈ v))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_conj(a, n, e, r, p, q, u, v)[finite, he, leftExt, rightExt, truth]
  pintro s
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨row, parts⟩
    pconstructor
    · pexact row
    · pcases parts with ⟨x, y⟩
      pexact ⟨and_right[and_left[hu(s), x]], and_right[and_left[hv(s), y]]⟩
  · pintro ⟨row, x, y⟩
    pexact and_right[truth(s), ⟨row, and_right[hu(s), ⟨row, x⟩], and_right[hv(s), ⟨row, y⟩]⟩]

fol_theorem definesRelation_all (P : formula of 1) : ZF ⊢ ∀ a n m, finiteOrdinal n →
    successor n m → (definesRelation P)(a, m) →
    (definesRelation (fun s => ∀ x t, x ∈ a → prependAssignment s x t →
      assignment a m t → P(t)))(a, n) := by
  pintro a n m finite succ ⟨p, u, fp, ext, hu⟩
  pcases exists_allCode(p)[fp] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => ∀ x t, x ∈ a → prependAssignment s x t →
      assignment a m t → t ∈ u))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_all(a, n, e, r, p, m, u)[finite, he, succ, ext, truth]
  pintro s
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨row, allRows⟩
    pconstructor
    · pexact row
    · pintro x t hx cons ht
      pexact and_right[and_left[hu(t), allRows(x, t)[hx, cons, ht]]]
  · pintro ⟨row, allRows⟩
    papply and_right[truth(s)]
    pconstructor
    · pexact row
    · pintro x t hx cons ht
      pexact and_right[hu(t), ⟨ht, allRows(x, t)[hx, cons, ht]⟩]

fol_theorem definesRelation_exists (P : formula of 1) : ZF ⊢ ∀ a n m, finiteOrdinal n →
    successor n m → (definesRelation P)(a, m) →
    (definesRelation (fun s => ∃ x t, x ∈ a ∧ prependAssignment s x t ∧
      assignment a m t ∧ P(t)))(a, n) := by
  pintro a n m finite succ ⟨p, u, fp, ext, hu⟩
  pcases exists_exCode(p)[fp] with ⟨e, fe, code⟩
  pcases (assignment_separation (fun s => ∃ x t, x ∈ a ∧ prependAssignment s x t ∧
      assignment a m t ∧ t ∈ u))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_ex(a, n, e, r, p, m, u)[finite, code, succ, ext, truth]
  pintro s
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨row, x, t, hx, cons, ht, child⟩
    pexact ⟨row, x, t, hx, cons, ht, and_right[and_left[hu(t), child]]⟩
  · pintro ⟨row, x, t, hx, cons, ht, child⟩
    pexact and_right[truth(s), ⟨row, x, t, hx, cons, ht, and_right[hu(t), ⟨ht, child⟩]⟩]

end ZF

end FOL

/-!
## Total evaluation operations and section existence
- `ZF.evaluationOperations_provable` proves in ZF that atomic codes have truth sets and that a
  compound code has one once its immediate subformulas do.
- `ZF.sectionExistence_provable` proves in ZF that fixing the parameters of a truth set gives a
  set.
-/

namespace FOL.SetTheory

fol_def emptyEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  empty e → formulaExtension a n e e

fol_def verumEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  verumCode e → ∃ r, formulaExtension a n e r ∧ ∀ s, s ∈ r ↔ assignment a n s

fol_def equalEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  ∀ i j, equalCode i j e → i ∈ n → j ∈ n → ∃ r, formulaExtension a n e r ∧ ∀ s, s ∈ r ↔
    assignment a n s ∧ equalEntries s i j

fol_def memberEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  ∀ i j, memCode i j e → i ∈ n → j ∈ n → ∃ r, formulaExtension a n e r ∧ ∀ s, s ∈ r ↔
    assignment a n s ∧ memberEntries s i j

fol_def impEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  ∀ p q u v, impCode p q e → formulaExtension a n p u → formulaExtension a n q v → ∃ r,
    formulaExtension a n e r ∧ ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u → s ∈ v)

fol_def conjEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  ∀ p q u v, conjCode p q e → formulaExtension a n p u → formulaExtension a n q v → ∃ r,
    formulaExtension a n e r ∧ ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∧ s ∈ v)

fol_def disjEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  ∀ p q u v, disjCode p q e → formulaExtension a n p u → formulaExtension a n q v → ∃ r,
    formulaExtension a n e r ∧ ∀ s, s ∈ r ↔ assignment a n s ∧ (s ∈ u ∨ s ∈ v)

fol_def allEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  ∀ p m u, allCode p e → successor n m → formulaExtension a m p u → ∃ r,
    formulaExtension a n e r ∧ ∀ s, s ∈ r ↔ assignment a n s ∧ ∀ x t, x ∈ a →
    prependAssignment s x t → assignment a m t → t ∈ u

fol_def exEvaluation over SetTheory : term → term → term → formula := fun a n e =>
  ∀ p m u, exCode p e → successor n m → formulaExtension a m p u → ∃ r,
    formulaExtension a n e r ∧ ∀ s, s ∈ r ↔ assignment a n s ∧ ∃ x t, x ∈ a ∧
    prependAssignment s x t ∧ assignment a m t ∧ t ∈ u

fol_def evaluationOperationsAt over SetTheory : term → formula := fun a =>
  ∀ n e, finiteOrdinal n → emptyEvaluation a n e ∧ verumEvaluation a n e ∧
    equalEvaluation a n e ∧ memberEvaluation a n e ∧ impEvaluation a n e ∧
    conjEvaluation a n e ∧ disjEvaluation a n e ∧
    allEvaluation a n e ∧ exEvaluation a n e

fol_def evaluationOperations over SetTheory : formula :=
  ∀ a, evaluationOperationsAt a

fol_def sectionExistsAt over SetTheory : term → formula := fun a =>
  ∀ p r, ∃ b, ∀ x, x ∈ b ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r

fol_def sectionExistence over SetTheory : formula :=
  ∀ a, sectionExistsAt a

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem evaluationOperations_provable : ZF ⊢ evaluationOperations := by
  pintro a n e finite
  pconstructor
  · pintro empty
    pexact formulaExtension_falsum(a, n, e, e)[finite, empty, empty]
  pconstructor
  · pintro code
    pcases assignmentSet_exists(a, n) with ⟨r, truth⟩
    pexact ⟨r, formulaExtension_verum(a, n, e, r)[finite, code, truth], truth⟩
  pconstructor
  · pintro i j code hi hj
    pcases (assignment_separation (fun s => (equalEntries s i j)))(a, n) with ⟨r, truth⟩
    pexact ⟨r, formulaExtension_equal(a, n, e, r, i, j)[finite, code, hi, hj, truth], truth⟩
  pconstructor
  · pintro i j code hi hj
    pcases (assignment_separation (fun s => (memberEntries s i j)))(a, n) with ⟨r, truth⟩
    pexact ⟨r, formulaExtension_mem(a, n, e, r, i, j)[finite, code, hi, hj, truth], truth⟩
  pconstructor
  · pintro p q u v code left right
    pcases (assignment_separation (fun s => s ∈ u → s ∈ v))(a, n) with ⟨r, truth⟩
    pexists r
    pexact ⟨formulaExtension_imp(a, n, e, r, p, q, u, v)[finite, code, left, right, truth], truth⟩
  pconstructor
  · pintro p q u v code left right
    pcases (assignment_separation (fun s => s ∈ u ∧ s ∈ v))(a, n) with ⟨r, truth⟩
    pexists r
    pexact ⟨formulaExtension_conj(a, n, e, r, p, q, u, v)[finite, code, left, right, truth], truth⟩
  pconstructor
  · pintro p q u v code left right
    pcases (assignment_separation (fun s => s ∈ u ∨ s ∈ v))(a, n) with ⟨r, truth⟩
    pexists r
    pexact ⟨formulaExtension_disj(a, n, e, r, p, q, u, v)[finite, code, left, right, truth], truth⟩
  pconstructor
  · pintro p m u code next child
    pcases (assignment_separation (fun s => ∀ x t, x ∈ a → prependAssignment s x t →
        assignment a m t → t ∈ u))(a, n) with ⟨r, truth⟩
    pexists r
    pexact ⟨formulaExtension_all(a, n, e, r, p, m, u)[finite, code, next, child, truth], truth⟩
  pintro p m u code next child
  pcases (assignment_separation (fun s => ∃ x t, x ∈ a ∧ prependAssignment s x t ∧
      assignment a m t ∧ t ∈ u))(a, n) with ⟨r, truth⟩
  pexists r
  pexact ⟨formulaExtension_ex(a, n, e, r, p, m, u)[finite, code, next, child, truth], truth⟩

fol_theorem sectionExistence_provable : ZF ⊢ sectionExistence := by
  pintro a p r
  papply (separate (fun domain x => ∃ s, prependAssignment p x s ∧ s ∈ r))(a)

end FOL.ZF

/-!
## Bounded quantification over definable relations
`ZF.definesRelation_boundedAll` shows that `∀ x ∈ a, P(s, x)` is definable on assignments `s`
of length `n` when a definable relation on assignments of length `n + 1` agrees with `P(s, x)`
at every extension of `s` by `x ∈ a`.
-/

namespace FOL.ZF

open SetTheory

/-- Every index in the domain of an assignment has a value. -/
fol_theorem assignment_valueAt_exists : ZF ⊢ ∀ a n s i, assignment a n s →
    i ∈ n → ∃ x, valueAt s i x := by
  pintro a n s i ⟨graph, _⟩ hi
  pcases and_right[graph](i)[hi] with ⟨x, hx, _⟩
  pexact ⟨x, hx⟩

/-- A formula for Q on extended assignments defines a bounded universal quantifier over P
when Q agrees with P at each extension by a member of the domain. -/
fol_theorem definesRelation_boundedAll (P : formula of 2) (Q : formula of 1) : ZF ⊢
    ∀ a n m, finiteOrdinal n → successor n m → (definesRelation Q)(a, m) →
      (∀ s x t, assignment a n s → x ∈ a → prependAssignment s x t →
        assignment a m t → (Q(t) ↔ P(s, x))) →
      (definesRelation (fun s => ∀ x, x ∈ a → P(s, x)))(a, n) := by
  pintro a n m finite succ body agrees
  papply (definesRelation_congr
    (fun s => ∀ x t, x ∈ a → prependAssignment s x t → assignment a m t → Q(t))
    (fun s => ∀ x, x ∈ a → P(s, x)))(a, n)
  · pexact (definesRelation_all Q)(a, n, m)[finite, succ, body]
  · pintro s row
    pconstructor
    · pintro allRows x hx
      pcases prependAssignment_exists(a, n, m, s, x)[finite, succ, row, hx] with ⟨t, ht, cons⟩
      pexact and_left[agrees(s, x, t)[row, hx, cons, ht], allRows(x, t)[hx, cons, ht]]
    · pintro allValues x t hx cons ht
      pexact and_right[agrees(s, x, t)[row, hx, cons, ht], allValues(x)[hx]]

end FOL.ZF

/-!
## Definable subsets from relations with parameters
- `ZF.definableSubset_of_relation` fixes the tail of an assignment and lets its first coordinate
  vary over the domain.
- `ZF.definableSubset_self` uses the equality `x = x`, whose truth set consists of all
  one-variable assignments.
- `ZF.definableSubset_empty` specializes definability of the whole domain to the empty set.
-/

namespace FOL

namespace ZF

open SetTheory

/-! ## Fixing the parameters of a definable relation -/

fol_theorem definableSubset_of_relation (P : formula of 1) : ZF ⊢ ∀ a b m p n,
    finiteOrdinal m → assignment a m p → successor m n → (definesRelation P)(a, n) →
    (∀ x, x ∈ b → x ∈ a) →
    (∀ x s, x ∈ a → prependAssignment p x s → assignment a n s → (P(s) ↔ x ∈ b)) →
    definableSubset a b := by
  pintro a b m p n finite params succ ⟨e, r, fe, ext, truth⟩ sub agree
  pexists m, p, n, e, r
  phave cells : ∀ x, x ∈ b ↔ x ∈ a ∧ ∃ s, prependAssignment p x s ∧ s ∈ r
  · pintro x
    pconstructor
    · pintro hb
      phave hx : x ∈ a := sub(x)[hb]
      pcases prependAssignment_exists(a, m, n, p, x)[finite, succ, params, hx]
          with ⟨s, hs, cons⟩
      phave hp := and_right[agree(x, s)[hx, cons, hs], hb]
      pexact ⟨hx, s, cons, and_right[truth(s), ⟨hs, hp⟩]⟩
    · pintro ⟨hx, s, cons, hr⟩
      pcases and_left[truth(s), hr] with ⟨hs, hp⟩
      pexact and_left[agree(x, s)[hx, cons, hs], hp]
  pexact ⟨finite, params, succ, fe, ext, cells⟩

/-! ## Defining the whole domain -/

/-- Every set is definable over itself using one variable and no parameters. -/
fol_theorem definableSubset_self : ZF ⊢ ∀ a, definableSubset a a := by
  pintro a
  pcases ZF.emptySet with ⟨zero, empty⟩
  pcases finiteOrdinal_empty_successor_exists(zero)[empty] with ⟨one, succ, index, finiteOne⟩
  papply (definableSubset_of_relation
    (fun s => (equalEntries s zero zero)))(a, a, zero, zero, one)
  · pexact finiteOrdinal_empty(zero)[empty]
  · pexact assignment_empty(a, zero)[empty]
  · pexact succ
  · pexact definesRelation_equal(a, one, zero, zero)[finiteOne, index, index]
  · pintro x hx
    pexact hx
  · pintro x s hx prepend row
    pconstructor
    · pintro same
      pexact hx
    · pintro ha
      phave value : valueAt s zero x := prependAssignment_head(zero, x, s, zero)[prepend, empty]
      pexact ⟨x, value, value⟩

/-! ## Defining the empty set over itself -/

/-- The empty set is definable over itself by a single atomic equality. -/
fol_theorem definableSubset_empty : ZF ⊢ ∀ e, empty e → definableSubset e e := by
  pintro e empty
  pexact ZF.definableSubset_self(e)

end ZF

end FOL

/-!
## Defining an element of a transitive set
`ZF.definableSubset_of_mem_transitive` tests membership in an element of the domain.
The coded formula tests membership of the first variable in the second variable.
The parameter assignment supplies the second variable.
-/

namespace FOL

namespace ZF

open SetTheory

fol_theorem finiteOrdinal_three_exists : ZF ⊢ ∃ zero one two three, empty zero ∧
    successor zero one ∧ successor one two ∧ successor two three ∧
    finiteOrdinal three ∧ zero ∈ three ∧ one ∈ three ∧ two ∈ three := by
  pcases ZF.emptySet with ⟨zero, empty⟩
  pcases finiteOrdinal_empty_successor_exists(zero)[empty] with ⟨one, zeroOne, hz, finiteOne⟩
  pcases successor_exists(one) with ⟨two, oneTwo⟩
  pcases successor_exists(two) with ⟨three, twoThree⟩
  phave finiteTwo := finiteOrdinal_successor(one, two)[finiteOne, oneTwo]
  phave finiteThree := finiteOrdinal_successor(two, three)[finiteTwo, twoThree]
  phave zeroIndex : zero ∈ two := and_right[oneTwo(zero), or_left[hz]]
  phave oneIndex : one ∈ two := successor_mem_self(one, two)[oneTwo]
  pexact ⟨zero, one, two, three, empty, zeroOne, oneTwo, twoThree, finiteThree,
      and_right[twoThree(zero), or_left[zeroIndex]], and_right[twoThree(one), or_left[oneIndex]],
      successor_mem_self(two, three)[twoThree]⟩

fol_theorem assignment_successor_empty : ZF ⊢ ∀ a zero one x, empty zero →
    successor zero one → x ∈ a → ∃ p, assignment a one p ∧ valueAt p zero x := by
  pintro a zero one x empty succ hx
  pcases prependAssignment_exists(a, zero, one, zero, x)[finiteOrdinal_empty(zero)[empty], succ,
      assignment_empty(a, zero)[empty], hx] with ⟨p, row, prepend⟩
  pexact ⟨p, row, prependAssignment_head(zero, x, p, zero)[prepend, empty]⟩

fol_theorem memberEntries_iff_of_valueAt : ZF ⊢ ∀ t n i j u v, functionOn t n →
    i ∈ n → j ∈ n → valueAt t i u → valueAt t j v →
    (memberEntries t i j ↔ u ∈ v) := by
  pintro t n i j u v graph hi hj hu hv
  pconstructor
  · pintro ⟨a, b, ha, hb, hab⟩
    phave ea : u = a := valueAt_unique(t, n, i, u, a)[graph, hi, hu, ha]
    phave eb : v = b := valueAt_unique(t, n, j, v, b)[graph, hj, hv, hb]
    psubst ea
    psubst eb
    pexact hab
  · pintro huv
    pexact ⟨u, v, hu, hv, huv⟩

/-- An element of a transitive set is definable over it using that element as a parameter. -/
fol_theorem definableSubset_of_mem_transitive : ZF ⊢ ∀ a x, transitive a →
    x ∈ a → definableSubset a x := by
  pintro a x trans hx
  pcases ZF.emptySet with ⟨zero, empty⟩
  pcases successor_exists(zero) with ⟨one, zeroOne⟩
  pcases successor_exists(one) with ⟨two, oneTwo⟩
  phave finiteZero : finiteOrdinal zero := finiteOrdinal_empty(zero)[empty]
  phave finiteOne : finiteOrdinal one := finiteOrdinal_successor(zero, one)[finiteZero, zeroOne]
  phave finiteTwo : finiteOrdinal two := finiteOrdinal_successor(one, two)[finiteOne, oneTwo]
  phave zeroIndex : zero ∈ two := and_right[oneTwo(zero), or_left[successor_mem_self(zero,
      one)[zeroOne]]]
  phave oneIndex : one ∈ two := successor_mem_self(one, two)[oneTwo]
  pcases assignment_successor_empty(a, zero, one, x)[empty, zeroOne, hx]
      with ⟨p, assignmentP, parameterValue⟩
  phave defined : (definesRelation (fun s => (memberEntries s zero one)))(a, two) :=
      definesRelation_mem(a, two, zero, one)[finiteTwo, zeroIndex, oneIndex]
  papply (definableSubset_of_relation (fun s => (memberEntries s zero one)))(a, x, one, p,
      two)[finiteOne, assignmentP, oneTwo, defined]
  · pintro z hz
    pexact trans(x, z)[hx, hz]
  · pintro z s hza prepend ⟨graph, _⟩
    phave headValue : valueAt s zero z := prependAssignment_head(p, z, s, zero)[prepend, empty]
    phave tailValue : valueAt s one x :=
        prependAssignment_tail(p, z, s, zero, one, x)[prepend, zeroOne, parameterValue]
    pexact memberEntries_iff_of_valueAt(s, two, zero, one, z, x)[graph, zeroIndex, oneIndex,
        headValue, tailValue]

end ZF

end FOL

end
