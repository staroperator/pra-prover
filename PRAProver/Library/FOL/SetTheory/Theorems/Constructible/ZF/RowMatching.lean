module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Reflection
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Matching finite assignment rows to packed parameter tuples

This module bridges external formulas on nested ordered-pair environments (used by Levy
reflection) and internal truth sets on finite function-graph assignments over a level `L_β`
(used by `L_{β+1}`). It defines finite ordinal numeral formulas, proves row lookup and
existence for every arity, and matches atomic truth sets on matching rows. An assignment row
matches a packed tuple when both are built by the same sequence of prepending steps, so that at
each index `i` below the row length, the row's value at `i` equals coordinate `i` of the tuple.
-/

pra

/-! ## Coordinates after prepending an assignment entry -/

namespace FOL.ZF

open SetTheory

fol_theorem prependAssignment_valueAt_zero_iff : ZF ⊢ ∀ p x s z y,
    prependAssignment p x s → empty z → (valueAt s z y ↔ y = x) := by
  pintro p x s z y cons empty
  pconstructor
  · pintro value
    pcases and_left[cons(z, y), value] with ⟨_, same⟩ | ⟨j, step, _⟩
    · pexact same
    · pexact false_elim[empty(j)[successor_mem_self(j, z)[step]]]
  · pintro same
    psubst same
    pexact prependAssignment_head(p, x, s, z)[cons, empty]

fol_theorem prependAssignment_valueAt_succ_iff : ZF ⊢ ∀ p x s j k y,
    prependAssignment p x s → successor j k → (valueAt s k y ↔ valueAt p j y) := by
  pintro p x s j k y cons step
  pconstructor
  · pintro value
    pcases and_left[cons(k, y), value] with ⟨empty, _⟩ | ⟨l, other, lookup⟩
    · pexact false_elim[empty(j)[successor_mem_self(j, k)[step]]]
    · prw [successor_inj(l, j, k)[other, step]] at lookup
      pexact lookup
  · pintro value
    pexact prependAssignment_tail(p, x, s, j, k, y)[cons, step, value]

/-- Extending the two representations by x makes them agree at the first coordinate. -/
fol_theorem packedCoordinate_agrees_at_zero : ZF ⊢ ∀ p x s e t z,
    prependAssignment p x s → orderedPair x e t → empty z →
    ∀ y, (packedCoordinate 0)(t, y) ↔ valueAt s z y := by
  pintro p x s e t z cons pair empty y
  phave left := packedCoordinate_zero_iff_of_orderedPair(x, e, t, y)[pair]
  phave right := prependAssignment_valueAt_zero_iff(p, x, s, z, y)[cons, empty]
  pconstructor
  · pintro value
    pexact and_right[right, and_left[left, value]]
  · pintro value
    pexact and_right[left, and_left[right, value]]

/-- A binder shifts matching lookups by one in the tuple and by ordinal successor in the graph. -/
fol_theorem packedTail_agrees_at_succ (P : formula of 2) : ZF ⊢ ∀ p x s e t j k,
    prependAssignment p x s → orderedPair x e t → successor j k →
    (∀ y, P(e, y) ↔ valueAt p j y) →
    ∀ y, packedTail P t y ↔ valueAt s k y := by
  pintro p x s e t j k cons pair step agree y
  phave left := (packedTail_iff_of_orderedPair P)(x, e, t, y)[pair]
  phave right := prependAssignment_valueAt_succ_iff(p, x, s, j, k, y)[cons, step]
  pconstructor
  · pintro value
    pexact and_right[right, and_left[agree(y), and_left[left, value]]]
  · pintro value
    pexact and_right[left, and_right[agree(y), and_left[right, value]]]

end FOL.ZF

/-!
## Truth sets for predicates on tuple rows
`ZF.section_of_codedTupleRelation` extracts a coded truth-set section whenever an internal
formula code defines a reflected predicate on matching assignment rows.
-/

namespace FOL.SetTheory

/-- Extend a matching graph and tuple with the same value. -/
fol_def extendedRowTuple over SetTheory (M : formula of 2) : term → term → formula := fun r t =>
  ∃ s e x, M(s, e) ∧ prependAssignment s x r ∧ orderedPair x e t

/-- A numerical formula code with a truth set on length-n assignments computes Q on the
corresponding tuples. The relation M specifies which assignments and tuples correspond. -/
fol_def codedTupleRelation over SetTheory (M Q : formula of 2) : term → term → formula := fun a n =>
  ∃ p u, finiteOrdinal p ∧ formulaExtension a n p u ∧
    ∀ s t, assignment a n s → M(s, t) → (s ∈ u ↔ Q(a, t))

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem codedTupleRelation_imp (M P Q : formula of 2) : ZF ⊢ ∀ a n,
    finiteOrdinal n → codedTupleRelation M P a n → codedTupleRelation M Q a n →
    codedTupleRelation M (packedLevelImp P Q) a n := by
  pintro a n finite ⟨p, u, fp, extP, agreeP⟩ ⟨q, v, fq, extQ, agreeQ⟩
  pcases exists_impCode(p, q)[fp, fq] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => s ∈ u → s ∈ v))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_imp(a, n, e, r, p, q, u, v)[finite, he, extP, extQ, truth]
  pintro s t row matching
  phave lhs : s ∈ u ↔ P(a, t) := agreeP(s, t)[row, matching]
  phave rhs : s ∈ v ↔ Q(a, t) := agreeQ(s, t)[row, matching]
  pconstructor
  · pintro hs hp
    pcases and_left[truth(s), hs] with ⟨_, implication⟩
    pexact and_left[rhs, implication[and_right[lhs, hp]]]
  · pintro implication
    papply truth(s)
    pconstructor
    · pexact row
    · pintro hs
      pexact and_right[rhs, implication[and_left[lhs, hs]]]

fol_theorem codedTupleRelation_conj (M P Q : formula of 2) : ZF ⊢ ∀ a n,
    finiteOrdinal n → codedTupleRelation M P a n → codedTupleRelation M Q a n →
    codedTupleRelation M (packedLevelConj P Q) a n := by
  pintro a n finite ⟨p, u, fp, extP, agreeP⟩ ⟨q, v, fq, extQ, agreeQ⟩
  pcases exists_conjCode(p, q)[fp, fq] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => s ∈ u ∧ s ∈ v))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_conj(a, n, e, r, p, q, u, v)[finite, he, extP, extQ, truth]
  pintro s t row matching
  phave lhs : s ∈ u ↔ P(a, t) := agreeP(s, t)[row, matching]
  phave rhs : s ∈ v ↔ Q(a, t) := agreeQ(s, t)[row, matching]
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨_, hu, hv⟩
    pexact ⟨and_left[lhs, hu], and_left[rhs, hv]⟩
  · pintro ⟨hp, hq⟩
    pexact and_right[truth(s), ⟨row, and_right[lhs, hp], and_right[rhs, hq]⟩]

fol_theorem codedTupleRelation_disj (M P Q : formula of 2) : ZF ⊢ ∀ a n,
    finiteOrdinal n → codedTupleRelation M P a n → codedTupleRelation M Q a n →
    codedTupleRelation M (packedLevelDisj P Q) a n := by
  pintro a n finite ⟨p, u, fp, extP, agreeP⟩ ⟨q, v, fq, extQ, agreeQ⟩
  pcases exists_disjCode(p, q)[fp, fq] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => s ∈ u ∨ s ∈ v))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_disj(a, n, e, r, p, q, u, v)[finite, he, extP, extQ, truth]
  pintro s t row matching
  phave lhs : s ∈ u ↔ P(a, t) := agreeP(s, t)[row, matching]
  phave rhs : s ∈ v ↔ Q(a, t) := agreeQ(s, t)[row, matching]
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨_, hu | hv⟩
    · pexact or_left[and_left[lhs, hu]]
    · pexact or_right[and_left[rhs, hv]]
  · pintro (hp | hq)
    · pexact and_right[truth(s), ⟨row, or_left[and_right[lhs, hp]]⟩]
    · pexact and_right[truth(s), ⟨row, or_right[and_right[rhs, hq]]⟩]

/-- Prepending x to the graph and pairing x with the tuple give the two assignments on which the
subformula of a universal quantifier is evaluated. -/
fol_theorem codedTupleRelation_all (M Q : formula of 2) : ZF ⊢ ∀ a n m,
    finiteOrdinal n → successor n m → codedTupleRelation (extendedRowTuple M) Q a m →
    codedTupleRelation M (allPackedLevel Q) a n := by
  pintro a n m finite succ ⟨p, u, fp, child, agree⟩
  pcases exists_allCode(p)[fp] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => ∀ x v, x ∈ a → prependAssignment s x v →
      assignment a m v → v ∈ u))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_all(a, n, e, r, p, m, u)[finite, he, succ, child, truth]
  pintro s t row matching
  phave extended : ∀ x v f, prependAssignment s x v → orderedPair x t f →
      assignment a m v → (v ∈ u ↔ Q(a, f))
  · pintro x v f cons pair assigned
    pexact agree(v, f)[assigned, ⟨s, t, x, matching, cons, pair⟩]
  pconstructor
  · pintro hs x hx f pair
    pcases and_left[truth(s), hs] with ⟨_, allRows⟩
    pcases prependAssignment_exists(a, n, m, s, x)[finite, succ, row, hx]
        with ⟨v, assigned, cons⟩
    pexact and_left[extended(x, v, f)[cons, pair, assigned], allRows(x, v)[hx, cons, assigned]]
  · pintro allTuples
    papply truth(s)
    pconstructor
    · pexact row
    · pintro x v hx cons assigned
      pcases orderedPair_exists(x, t) with ⟨f, pair⟩
      pexact and_right[extended(x, v, f)[cons, pair, assigned], allTuples(x)[hx](f)[pair]]

fol_theorem codedTupleRelation_ex (M Q : formula of 2) : ZF ⊢ ∀ a n m,
    finiteOrdinal n → successor n m → codedTupleRelation (extendedRowTuple M) Q a m →
    codedTupleRelation M (exPackedLevel Q) a n := by
  pintro a n m finite succ ⟨p, u, fp, child, agree⟩
  pcases exists_exCode(p)[fp] with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => ∃ x v, x ∈ a ∧ prependAssignment s x v ∧
      assignment a m v ∧ v ∈ u))(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_ex(a, n, e, r, p, m, u)[finite, he, succ, child, truth]
  pintro s t row matching
  pconstructor
  · pintro hs
    pcases and_left[truth(s), hs] with ⟨_, x, v, hx, cons, assigned, hv⟩
    pcases orderedPair_exists(x, t) with ⟨f, pair⟩
    pexact ⟨x, f, hx, pair, and_left[agree(v, f)[assigned, ⟨s, t, x, matching, cons, pair⟩], hv]⟩
  · pintro ⟨x, f, hx, pair, holds⟩
    pcases prependAssignment_exists(a, n, m, s, x)[finite, succ, row, hx] with ⟨v, assigned, cons⟩
    phave hv := and_right[agree(v, f)[assigned, ⟨s, t, x, matching, cons, pair⟩], holds]
    pexact and_right[truth(s), ⟨row, x, v, hx, cons, assigned, hv⟩]

/-- Fixing the parameter tail in a coded tuple relation gives the row test required for
Separation. The predicate on extended tuples includes membership in the domain d. -/
fol_theorem section_of_codedTupleRelation (M Q P : formula of 2) : ZF ⊢ ∀ a n p t d,
    M(p, t) → codedTupleRelation (extendedRowTuple M) Q a n →
    (∀ x f, x ∈ a → orderedPair x t f → (Q(a, f) ↔ x ∈ d ∧ P(d, x))) →
    ∃ e r, finiteOrdinal e ∧ formulaExtension a n e r ∧
      ∀ x s, x ∈ a → prependAssignment p x s → assignment a n s →
        (s ∈ r ↔ x ∈ d ∧ P(d, x)) := by
  pintro a n p t d matching ⟨e, r, finite, ext, agrees⟩ evaluate
  pexists e, r
  pconstructor
  · pexact finite
  pconstructor
  · pexact ext
  pintro x s hx cons row
  pcases orderedPair_exists(x, t) with ⟨f, pair⟩
  phave truth : s ∈ r ↔ Q(a, f) := agrees(s, f)[row, ⟨p, t, x, matching, cons, pair⟩]
  phave test : Q(a, f) ↔ x ∈ d ∧ P(d, x) := evaluate(x, f)[hx, pair]
  pconstructor
  · pintro hs
    pexact and_left[test, and_left[truth, hs]]
  · pintro holds
    pexact and_right[truth, and_right[test, holds]]

end FOL.ZF

/-! ## Atomic truth sets on finite assignments -/

namespace FOL.ZF

open SetTheory

/-- A truth set for a row predicate also computes any tuple predicate that agrees with it on
matching rows. -/
fol_theorem codedTupleRelation_of_definesRelation (M Q : formula of 2) (P : formula of 1) :
    ZF ⊢ ∀ a n, (definesRelation P)(a, n) →
      (∀ s t, assignment a n s → M(s, t) → (P(s) ↔ Q(a, t))) →
      codedTupleRelation M Q a n := by
  pintro a n ⟨p, u, finite, extension, truth⟩ agreement
  pexists p, u
  pconstructor
  · pexact finite
  pconstructor
  · pexact extension
  pintro s t row matching
  phave test : P(s) ↔ Q(a, t) := agreement(s, t)[row, matching]
  pconstructor
  · pintro member
    pexact and_left[test, and_right[and_left[truth(s), member]]]
  · pintro holds
    pexact and_right[truth(s), ⟨row, and_right[test, holds]⟩]

/-- The false tuple predicate has a coded truth set at every finite assignment length. -/
fol_theorem codedTupleRelation_false (M : formula of 2) : ZF ⊢ ∀ a n,
    finiteOrdinal n → codedTupleRelation M (fun a t => ⊥) a n := by
  pintro a n finite
  papply (codedTupleRelation_of_definesRelation M (fun a t => ⊥) (fun s => ⊥))(a, n)
  · pexact definesRelation_false(a, n)[finite]
  · pintro s t row matching
    pconstructor
    all_goals pintro absurd
    all_goals pexact absurd

fol_theorem codedTupleRelation_verum (M : formula of 2) : ZF ⊢ ∀ a n,
    finiteOrdinal n → codedTupleRelation M (fun a t => ⊤) a n := by
  pintro a n finite
  pcases (exists_natNum 1) with ⟨e, fe, code⟩
  pcases assignmentSet_exists(a, n) with ⟨r, truth⟩
  pexists e, r
  pconstructor
  · pexact fe
  pconstructor
  · pexact formulaExtension_verum(a, n, e, r)[finite, code, truth]
  pintro s t row matching
  pconstructor
  · pintro hs
    pconstructor
  · pintro h
    pexact and_right[truth(s), row]

/-- Equality of the tuple values is computed by the coded equality test at indices i and j
when the matching graph gives the same lookups. -/
fol_theorem codedTupleRelation_equal (M U V : formula of 2) : ZF ⊢ ∀ a n i j,
    finiteOrdinal n → i ∈ n → j ∈ n →
    (∀ s t x, M(s, t) → (U(t, x) ↔ valueAt s i x)) →
    (∀ s t y, M(s, t) → (V(t, y) ↔ valueAt s j y)) →
    codedTupleRelation M (packedAtomLevel (equalPackedCoordinates U V)) a n := by
  pintro a n i j finite hi hj readU readV
  papply (codedTupleRelation_of_definesRelation M
    (packedAtomLevel (equalPackedCoordinates U V)) (fun s => (equalEntries s i j)))(a, n)
  · pexact definesRelation_equal(a, n, i, j)[finite, hi, hj]
  · pintro s t row matching
    pconstructor
    · pintro ⟨x, hx, hy⟩
      pexact ⟨x, x, and_right[readU(s, t, x)[matching], hx], and_right[readV(s, t, x)[matching],
          hy], rfl⟩
    · pintro ⟨x, y, hx, hy, equal⟩
      prw [← equal] at hy
      pexact ⟨x, and_left[readU(s, t, x)[matching], hx], and_left[readV(s, t, x)[matching], hy]⟩

/-- Membership between the tuple values is computed by the coded membership test at indices i
and j when the matching graph gives the same lookups. -/
fol_theorem codedTupleRelation_mem (M U V : formula of 2) : ZF ⊢ ∀ a n i j,
    finiteOrdinal n → i ∈ n → j ∈ n →
    (∀ s t x, M(s, t) → (U(t, x) ↔ valueAt s i x)) →
    (∀ s t y, M(s, t) → (V(t, y) ↔ valueAt s j y)) →
    codedTupleRelation M (packedAtomLevel (memPackedCoordinates U V)) a n := by
  pintro a n i j finite hi hj readU readV
  papply (codedTupleRelation_of_definesRelation M
    (packedAtomLevel (memPackedCoordinates U V)) (fun s => (memberEntries s i j)))(a, n)
  · pexact definesRelation_mem(a, n, i, j)[finite, hi, hj]
  · pintro s t row matching
    pconstructor
    · pintro ⟨x, y, hx, hy, member⟩
      pexact ⟨x, y, and_right[readU(s, t, x)[matching], hx], and_right[readV(s, t, y)[matching],
          hy], member⟩
    · pintro ⟨x, y, hx, hy, member⟩
      pexact ⟨x, y, and_left[readU(s, t, x)[matching], hx], and_left[readV(s, t, y)[matching], hy],
          member⟩

end FOL.ZF

/-!
## Finite ordinal numerals and row matching
`SetTheory.finiteOrdinalNumeral` and `ZF.finiteOrdinalNumeral_exists` represent external
natural numbers as finite ordinals in ZF.
-/

namespace FOL.SetTheory

/-- A numeral successor is the successor of a set satisfying the predecessor formula. -/
fol_def finiteOrdinalNumeralStep over SetTheory (P : formula of 1) : term → formula := fun n =>
  ∃ m, P(m) ∧ successor m n

/-- The unary formula for the finite von Neumann ordinal at the given numerical index. -/
fol_def finiteOrdinalNumeral over SetTheory (k : Nat) : formula of 1 :=
  ${primrec (fol_formula[SetTheory | empty #0])
    (fun _ P => fol_formula[SetTheory | finiteOrdinalNumeralStep ${P} #0]) k}

theorem finiteOrdinalNumeral_zero :
    finiteOrdinalNumeral 0 = empty (Term.var language 0) := rfl

theorem finiteOrdinalNumeral_succ : ∀ k,
    finiteOrdinalNumeral (S k) =
      finiteOrdinalNumeralStep (finiteOrdinalNumeral k) (Term.var language 0) := by
  intro k
  rfl

/-- At length zero, the graph is empty and the tuple has an arbitrary tail. -/
fol_def emptyRowTuple over SetTheory : term → term → formula := fun s t => empty s

/-- A graph and a tuple formed by the same sequence of extensions. -/
fol_def rowTuple over SetTheory (k : Nat) : formula of 2 :=
  ${primrec (fol_formula[SetTheory | emptyRowTuple #1 #0])
    (fun _ M => fol_formula[SetTheory | extendedRowTuple ${M} #1 #0]) k}

theorem rowTuple_zero :
    rowTuple 0 = emptyRowTuple (Term.var language 1) (Term.var language 0) := rfl

theorem rowTuple_succ : ∀ k,
    rowTuple (S k) = extendedRowTuple (rowTuple k) (Term.var language 1) (Term.var language 0) := by
  intro k
  rfl

namespace OrdinalNumerals

open Formula PackedCoordinates

fol_def memberVar over SetTheory (i j : Nat) : formula :=
  ${Term.var language i} ∈ ${Term.var language j}

theorem bound_memberVar : ∀ i j k, i < k → j < k → bound language (memberVar i j) ≤ k := by
  intro i j k hi hj
  rw [memberVar, bound_rel language language.mem _ isRelation_mem, mem_arity,
    Tuple.map_two (Term.bound language), Tuple.max_two, Term.bound_var language i,
    Term.bound_var language j]
  exact max_le _ _ _ hi hj

theorem bound_successor_zero_one :
    bound language (successor (Term.var language 0) (Term.var language 1)) ≤ 2 := by
  let v := Term.var language
  let A := memberVar 0 2
  let B := memberVar 0 1
  let D := disj B (equal language (v 0) (v 1))
  have ha : bound language A ≤ 3 := bound_memberVar 0 2 3 rfl rfl
  have hb : bound language B ≤ 3 := bound_memberVar 0 1 3 rfl rfl
  have he : bound language (equal language (v 0) (v 1)) ≤ 3 := by
    rw [bound_equal language, Term.bound_var language 0, Term.bound_var language 1]
    exact max_le _ _ _ rfl rfl
  have hd : bound language D ≤ 3 := bound_disj_le _ _ _ hb he
  have hA : bound language (imp A D) ≤ 3 := by
    rw [bound_imp language]
    exact max_le _ _ _ ha hd
  have hD : bound language (imp D A) ≤ 3 := by
    rw [bound_imp language]
    exact max_le _ _ _ hd ha
  rw [successor, Term.shift_var language 1 0, Term.shift_var language 1 1]
  change bound language (all (conj (imp A D) (imp D A))) ≤ 2
  rw [bound_all language]
  have h := bound_conj_le _ _ _ hA hD
  change pred (bound language (conj (imp A D) (imp D A))) - 2 = 0
  rw [← pred_sub, ← sub_succ]
  exact h

theorem subst_consSubst_var_zero (f : Nat → Nat) : ∀ P, bound language P ≤ 1 →
    subst (consSubst (Term.var language 0) f) language P = P := by
  intro P hp
  let v := Term.var language
  let F := consSubst (v 0) f
  have h0 : F 0 = v 0 := consSubst_zero (v 0) f
  have agree : ∀ i, i < 1 → F i = v i := by
    intro i h
    have hz : i = 0 := le_zero i (and_right (succ_le_succ i 0) h)
    rw [hz, h0]
  exact eq_trans (subst_agree_below F v 1 agree P hp) (subst_id language P)

end OrdinalNumerals

open Formula OrdinalNumerals PackedCoordinates

/-- A numeral formula has only its argument free. -/
theorem bound_finiteOrdinalNumeral : ∀ k, bound language (finiteOrdinalNumeral k) ≤ 1 := by
  intro k
  induction k with k ih
  · rw [finiteOrdinalNumeral_zero, empty, Term.shift_var language 1 0]
    change bound language (all (neg (memberVar 0 1))) ≤ 1
    rw [bound_all language, bound_neg]
    change pred (bound language (memberVar 0 1)) - 1 = 0
    rw [← pred_sub, ← sub_succ]
    exact bound_memberVar 0 1 2 rfl rfl
  · rw [finiteOrdinalNumeral_succ k, finiteOrdinalNumeralStep, Term.shift_var language 1 0]
    apply bound_ex_le
    apply bound_conj_le
    · exact le_trans _ _ _ ih (le_succ_self 1)
    · exact bound_successor_zero_one

namespace RowBounds

open Formula OrdinalNumerals PackedCoordinates

def clampVars (n : Nat) : Nat → Nat :=
  fun i => ite (ltb i n) (Term.var language i) (Term.var language 0)

theorem clampVars_below : ∀ n i, i < n → clampVars n i = Term.var language i := by
  intro n i h
  rw [clampVars, and_right (ltb_eq_one i n) h, ite_succ]

theorem bound_lift_vars (f : Nat → Nat) : ∀ n,
    (∀ i d, Term.bound language (Term.shift language d (f i)) ≤ n + d) →
    ∀ d i, Term.bound language (liftSubst f language d i) ≤ n + d := by
  intro n shifted d i
  by_cases small : i < d
  · rw [liftSubst_of_lt f language d i small, Term.bound_var language i]
    exact le_trans (S i) d (n + d) small (le_add_left n d)
  · rw [liftSubst_of_le f language d i (le_of_not_lt d i small)]
    exact shifted (i - d) d

theorem bound_lift_clampVars : ∀ n, 0 < n →
    ∀ d i, Term.bound language (liftSubst (clampVars n) language d i) ≤ n + d := by
  intro n positive
  apply bound_lift_vars (clampVars n) n
  intro i d
  by_cases small : i < n
  · rw [clampVars_below n i small, Term.shift_var language d i,
      Term.bound_var language (i + d), ← succ_add i d]
    exact add_le_add_right (S i) n d small
  · rw [clampVars, ltb_eq_zero_of_ge i n (le_of_not_lt n i small), ite_zero,
      Term.shift_var language d 0, Term.bound_var language (0 + d), ← succ_add 0 d]
    exact add_le_add_right 1 n d positive

theorem bound_prependAssignmentVar : ∀ p x r n, 0 < n → p < n → x < n → r < n →
    bound language (prependAssignment (Term.var language p) (Term.var language x)
      (Term.var language r)) ≤ n := by
  intro p x r n positive hp hx hr
  let v := Term.var language
  let f := clampVars n
  let A := prependAssignment (v p) (v x) (v r)
  have fixed : subst f language A = A := by
    change subst f language (prependAssignment (v p) (v x) (v r)) = A
    rw [prependAssignment.subst f (v p) (v x) (v r), Term.subst_var f language p,
      Term.subst_var f language x, Term.subst_var f language r, clampVars_below n p hp,
      clampVars_below n x hx, clampVars_below n r hr]
  rw [← fixed]
  exact bound_subst_le f language n (bound_lift_clampVars n positive) A

theorem bound_emptyRowTuple :
    bound language (emptyRowTuple (Term.var language 1) (Term.var language 0)) ≤ 2 := by
  let v := Term.var language
  let f := clampVars 2
  let A := emptyRowTuple (v 1) (v 0)
  have fixed : subst f language A = A := by
    change subst f language (emptyRowTuple (v 1) (v 0)) = A
    rw [emptyRowTuple.subst f (v 1) (v 0), Term.subst_var f language 1,
      Term.subst_var f language 0, clampVars_below 2 1 rfl, clampVars_below 2 0 rfl]
  rw [← fixed]
  exact bound_subst_le f language 2 (bound_lift_clampVars 2 rfl) A

theorem bound_extendedRowTuple : ∀ M, bound language M ≤ 2 →
    bound language (extendedRowTuple M (Term.var language 1) (Term.var language 0)) ≤ 2 := by
  intro M hM
  let v := Term.var language
  let F := consSubst (v 1) (consSubst (v 2) (shiftSubst language 3))
  let index := fun i => primrec 1 (fun _ _ => 2) i
  let G := fun i => v (index i)
  have agree : ∀ i, i < 2 → F i = G i := eq_of_lt_two F G rfl rfl
  have hIndex : ∀ i, S (index i) ≤ 5 := by
    apply nat_cases (fun i => S (index i) ≤ 5)
    · rfl
    · intro i
      rfl
  have shifted : ∀ i d, Term.bound language (Term.shift language d (G i)) ≤ 5 + d := by
    intro i d
    change Term.bound language (Term.shift language d (v (index i))) ≤ 5 + d
    rw [Term.shift_var language d (index i), Term.bound_var language (index i + d), ← succ_add]
    exact add_le_add_right (S (index i)) 5 d (hIndex i)
  have hP : bound language (subst F language M) ≤ 5 := by
    rw [subst_agree_below F G 2 agree M hM]
    exact bound_subst_le G language 5 (bound_lift_vars G 5 shifted) M
  have hQ : bound language (prependAssignment (v 2) (v 0) (v 4)) ≤ 5 :=
    bound_prependAssignmentVar 2 0 4 5 rfl rfl rfl rfl
  have hR : bound language (orderedPair (v 0) (v 1) (v 3)) ≤ 5 :=
    bound_orderedPair_var_le 0 1 3 5 rfl rfl rfl
  rw [extendedRowTuple, Term.shift_var language 3 1, Term.shift_var language 3 0]
  apply bound_ex_le
  apply bound_ex_le
  apply bound_ex_le
  exact bound_conj_le _ _ _ hP (bound_conj_le _ _ _ hQ hR)

end RowBounds

/-- A matching-row formula has only its graph and tuple arguments free. -/
theorem bound_rowTuple : ∀ k, bound language (rowTuple k) ≤ 2 := by
  intro k
  induction k with k ih
  · rw [rowTuple_zero]
    exact RowBounds.bound_emptyRowTuple
  · rw [rowTuple_succ k]
    exact RowBounds.bound_extendedRowTuple (rowTuple k) ih

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- There is an empty set, and every empty set is a finite ordinal. -/
fol_theorem finiteOrdinalNumeral_zero_exists : ZF ⊢ ∃ n, empty n ∧ finiteOrdinal n := by
  pcases ZF.emptySet with ⟨n, empty⟩
  pexact ⟨n, empty, finiteOrdinal_empty(n)[empty]⟩

/-- A predecessor witness that is a finite ordinal gives a successor witness. -/
fol_theorem finiteOrdinalNumeralStep_exists (P : formula of 1) : ZF ⊢
    (∃ m, P(m) ∧ finiteOrdinal m) →
    ∃ n, finiteOrdinalNumeralStep P n ∧ finiteOrdinal n := by
  pintro ⟨m, hm, finite⟩
  pcases successor_exists(m) with ⟨n, succ⟩
  pexact ⟨n, ⟨m, hm, succ⟩, finiteOrdinal_successor(m, n)[finite, succ]⟩

/-- If the predecessor formula identifies a unique set, its successor formula does too. -/
fol_theorem finiteOrdinalNumeralStep_unique (P : formula of 1) : ZF ⊢
    (∀ m l, P(m) → P(l) → m = l) →
    ∀ n k, finiteOrdinalNumeralStep P n → finiteOrdinalNumeralStep P k → n = k := by
  pintro unique n k ⟨m, hm, succN⟩ ⟨l, hl, succK⟩
  prw [unique(l, m)[hl, hm]] at succK
  pexact successor_unique(m, n, k)[succN, succK]

/-- The empty graph matches every tail before the first entry is prepended. -/
fol_theorem emptyRowTuple_of_empty : ZF ⊢ ∀ s t, empty s → emptyRowTuple s t := by
  pintro s t empty
  pexact empty

/-- There is an empty assignment over every domain, and it matches any tuple tail. -/
fol_theorem emptyRowTuple_assignment : ZF ⊢ ∀ a t,
    ∃ z, empty z ∧ assignment a z z ∧ emptyRowTuple z t := by
  pintro a t
  pcases ZF.emptySet with ⟨z, empty⟩
  pexact ⟨z, empty, assignment_empty(a, z)[empty], emptyRowTuple_of_empty(z, t)[empty]⟩

/-- A new element of the domain extends a matching row and tuple with the same head. -/
fol_theorem extendedRowTuple_assignment (M : formula of 2) : ZF ⊢ ∀ a n m s t x,
    finiteOrdinal n → successor n m → assignment a n s → M(s, t) → x ∈ a →
    ∃ r u, assignment a m r ∧ extendedRowTuple M r u ∧
      prependAssignment s x r ∧ orderedPair x t u := by
  pintro a n m s t x finite next assigned matchTail member
  pcases prependAssignment_exists(a, n, m, s, x)[finite, next, assigned, member]
      with ⟨r, row, cons⟩
  pcases orderedPair_exists(x, t) with ⟨u, pair⟩
  pexact ⟨r, u, row, ⟨s, t, x, matchTail, cons, pair⟩, cons, pair⟩

/-- Extending matched rows reads the new head at an empty index in both representations. -/
fol_theorem extendedRowTuple_agrees_at_zero (M : formula of 2) : ZF ⊢ ∀ s t z,
    extendedRowTuple M s t → empty z →
    ∀ y, (packedCoordinate 0)(t, y) ↔ valueAt s z y := by
  pintro s t z ⟨p, e, x, _, cons, pair⟩ empty
  pexact packedCoordinate_agrees_at_zero(p, x, s, e, t, z)[cons, pair, empty]

/-- After prepending, the two representations agree at the successor of a matching index. -/
fol_theorem extendedRowTuple_agrees_at_succ (M P : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ s t j, M(s, t) → N(j) → ∀ y, P(t, y) ↔ valueAt s j y) →
    ∀ s t k, extendedRowTuple M s t → finiteOrdinalNumeralStep N k →
    ∀ y, packedTail P t y ↔ valueAt s k y := by
  pintro agree s t k ⟨p, e, x, previous, cons, pair⟩ ⟨j, hj, succ⟩
  papply (packedTail_agrees_at_succ P)(p, x, s, e, t, j, k)[cons, pair, succ]
  pexact agree(p, e, j)[previous, hj]

/-- The successor formula preserves the property of being a finite ordinal. -/
fol_theorem finiteOrdinalNumeralStep_finite (P : formula of 1) : ZF ⊢
    (∀ m, P(m) → finiteOrdinal m) →
    ∀ n, finiteOrdinalNumeralStep P n → finiteOrdinal n := by
  pintro predecessor n ⟨m, hm, successor⟩
  pexact finiteOrdinal_successor(m, n)[predecessor(m)[hm], successor]

namespace OrdinalNumerals

open Formula SetTheory.OrdinalNumerals

fol_def existsClaim over SetTheory (P : formula of 1) : formula :=
  ∃ n, P(n) ∧ finiteOrdinal n

def stepRule (P : Nat) : Nat :=
  let v := Term.var language;
  let pred := subst (consSubst (v 0) (shiftSubst language 2)) language P;
  fol_formula[SetTheory | ${existsClaim P} →
    ${existsClaim (finiteOrdinalNumeralStep pred (v 0))}]

theorem stepRule_provable : ∀ P, Provable language isAxiomOf (stepRule P) := by
  intro P
  exact finiteOrdinalNumeralStep_exists P

fol_def finiteClaim over SetTheory (P : formula of 1) : formula :=
  ∀ n, P(n) → finiteOrdinal n

def finiteStepRule (P : Nat) : Nat :=
  let v := Term.var language;
  let pred := subst (consSubst (v 0) (shiftSubst language 2)) language P;
  fol_formula[SetTheory | ${finiteClaim P} →
    ${finiteClaim (finiteOrdinalNumeralStep pred (v 0))}]

theorem finiteStepRule_provable : ∀ P, Provable language isAxiomOf (finiteStepRule P) := by
  intro P
  exact finiteOrdinalNumeralStep_finite P

theorem finiteStepRule_eq : ∀ k, finiteStepRule (finiteOrdinalNumeral k) =
    imp (finiteClaim (finiteOrdinalNumeral k)) (finiteClaim (finiteOrdinalNumeral (S k))) := by
  intro k
  let P := finiteOrdinalNumeral k
  have bound := bound_finiteOrdinalNumeral k
  rw [finiteStepRule, subst_consSubst_var_zero (shiftSubst language 2) P bound,
    finiteOrdinalNumeral_succ k]

extract_scoped_witness stepRule_provable finiteOrdinalNumeral_zero_exists
  finiteStepRule_provable finiteOrdinal_empty

theorem stepRule_eq : ∀ k, stepRule (finiteOrdinalNumeral k) =
    imp (existsClaim (finiteOrdinalNumeral k)) (existsClaim (finiteOrdinalNumeral (S k))) := by
  intro k
  let P := finiteOrdinalNumeral k
  have bound := bound_finiteOrdinalNumeral k
  rw [stepRule, subst_consSubst_var_zero (shiftSubst language 2) P bound,
    finiteOrdinalNumeral_succ k]

theorem existsClaim_zero : existsClaim (finiteOrdinalNumeral 0) =
    ex (conj (empty (Term.var language 0)) (finiteOrdinal (Term.var language 0))) := by
  rw [existsClaim, finiteOrdinalNumeral_zero]

end OrdinalNumerals

open OrdinalNumerals Formula

/-- Every numeral formula has a ZF derivation of a finite ordinal satisfying it. -/
theorem finiteOrdinalNumeral_exists : ∀ k,
    Provable language isAxiomOf (existsClaim (finiteOrdinalNumeral k)) := by
  obtain_witness
    rule, checkedRule from stepRule_provable
    base, checkedBase from finiteOrdinalNumeral_zero_exists
  let proof := primrec base (fun k p =>
    Proof.mp (existsClaim (finiteOrdinalNumeral (S k))) (rule (finiteOrdinalNumeral k)) p)
  have checked : ∀ k, IsProofOf language isAxiomOf
      (existsClaim (finiteOrdinalNumeral k)) (proof k) := by
    intro k
    induction k with k ih
    · rw [existsClaim_zero]
      exact checkedBase
    · have step := checkedRule (finiteOrdinalNumeral k)
      rw [stepRule_eq k] at step
      exact IsProofOf.mp language isAxiomOf (existsClaim (finiteOrdinalNumeral k))
        (existsClaim (finiteOrdinalNumeral (S k))) _ _ step ih
  intro k
  exact ⟨proof k, checked k⟩

/-- ZF proves that every set satisfying a numeral formula is a finite ordinal. -/
theorem finiteOrdinalNumeral_finite : ∀ k,
    Provable language isAxiomOf (finiteClaim (finiteOrdinalNumeral k)) := by
  obtain_witness
    rule, checkedRule from finiteStepRule_provable
    base, checkedBase from finiteOrdinal_empty
  let proof := primrec base (fun k p =>
    Proof.mp (finiteClaim (finiteOrdinalNumeral (S k))) (rule (finiteOrdinalNumeral k)) p)
  have checked : ∀ k, IsProofOf language isAxiomOf
      (finiteClaim (finiteOrdinalNumeral k)) (proof k) := by
    intro k
    induction k with k ih
    · rw [finiteClaim, finiteOrdinalNumeral_zero]
      exact checkedBase
    · have step := checkedRule (finiteOrdinalNumeral k)
      rw [finiteStepRule_eq k] at step
      exact IsProofOf.mp language isAxiomOf (finiteClaim (finiteOrdinalNumeral k))
        (finiteClaim (finiteOrdinalNumeral (S k))) _ _ step ih
  intro k
  exact ⟨proof k, checked k⟩

end FOL.ZF

/-!
## Indexed coordinate lookup on matching rows
`ZF.rowTuple_lookup` reads individual coordinates from a matching assignment row: for each `i`
below the row length, the row's value at `i` equals coordinate `i` of the tuple.
-/

namespace FOL.SetTheory

/-- Agreement between the graph and tuple lookups at position i in a matching row of length k. -/
fol_def rowLookup over SetTheory (k i : Nat) : formula :=
  ∀ s t j, (rowTuple k)(s, t) → (finiteOrdinalNumeral i)(j) →
    ∀ y, (packedCoordinate i)(t, y) ↔ valueAt s j y

namespace IndexedRows

open Formula PackedCoordinates OrdinalNumerals

def unarySlot (d P : Nat) : Nat :=
  subst (consSubst (Term.var language 0) (shiftSubst language d)) language P

def binarySlots (d i j P : Nat) : Nat :=
  subst (consSubst (Term.var language j)
    (consSubst (Term.var language i) (shiftSubst language d))) language P

fol_def lookupAgreement over SetTheory (M N : formula of 3) (P : formula of 4) : formula :=
  ∀ s t j, M(s, t, j) → N(s, t, j) → ∀ y, P(s, t, j, y) ↔ valueAt s j y

def baseRule (M : Nat) : Nat :=
  let v := Term.var language;
  lookupAgreement (extendedRowTuple (binarySlots 5 1 0 M) (v 2) (v 1))
    (empty (v 0)) (binarySlots 0 2 0 (packedCoordinate 0))

def stepRule (M P N : Nat) : Nat :=
  let v := Term.var language;
  let old := lookupAgreement (binarySlots 3 2 1 M) (unarySlot 3 N) (binarySlots 4 2 0 P);
  let new := lookupAgreement (extendedRowTuple (binarySlots 5 1 0 M) (v 2) (v 1))
    (finiteOrdinalNumeralStep (unarySlot 4 N) (v 0))
    (packedTail (binarySlots 6 1 0 P) (v 2) (v 0));
  fol_formula[SetTheory | ${old} → ${new}]

theorem subst_liftSlots (f : Nat → Nat) : ∀ n P, bound language P ≤ n →
    subst (liftSubst f language n) language P = P := by
  intro n P hP
  let v := Term.var language
  let F := liftSubst f language n
  have agree : ∀ i, i < n → F i = v i := liftSubst_of_lt f language n
  exact eq_trans (subst_agree_below F v n agree P hP) (subst_id language P)

theorem unarySlot_eq : ∀ d P, bound language P ≤ 1 → unarySlot d P = P := by
  intro d P hP
  exact subst_consSubst_var_zero (shiftSubst language d) P hP

theorem binarySlots_eq : ∀ d e i j P, bound language P ≤ 2 →
    binarySlots d i j P = binarySlots e i j P := by
  intro d e i j P hP
  exact subst_consSubst_two (shiftSubst language d) (shiftSubst language e) P
    (Term.var language i) (Term.var language j) hP

theorem binarySlots_id : ∀ d P, bound language P ≤ 2 → binarySlots d 1 0 P = P := by
  intro d P hP
  exact subst_consSubst_var_zero_one (shiftSubst language d) P hP

theorem rowTuple_at_succ : ∀ k, binarySlots 0 2 1 (rowTuple (S k)) =
    extendedRowTuple (rowTuple k) (Term.var language 2) (Term.var language 1) := by
  intro k
  let v := Term.var language
  let f := consSubst (v 1) (consSubst (v 2) (shiftSubst language 0))
  rw [rowTuple_succ k, binarySlots, extendedRowTuple.subst f (rowTuple k) (v 1) (v 0)]
  rw [subst_liftSlots f 2 (rowTuple k) (bound_rowTuple k), Term.subst_var f language 1,
    Term.subst_var f language 0]
  rfl

theorem packedCoordinate_at_succ : ∀ i, binarySlots 0 2 0 (packedCoordinate (S i)) =
    packedTail (packedCoordinate i) (Term.var language 2) (Term.var language 0) := by
  intro i
  let v := Term.var language
  let f := consSubst (v 0) (consSubst (v 2) (shiftSubst language 0))
  rw [packedCoordinate_succ i, binarySlots, packedTail.subst f (packedCoordinate i) (v 1) (v 0)]
  rw [subst_liftSlots f 2 (packedCoordinate i) (bound_packedCoordinate i),
    Term.subst_var f language 1, Term.subst_var f language 0]
  rfl

theorem rowLookup_eq : ∀ k i, rowLookup k i =
    lookupAgreement (binarySlots 0 2 1 (rowTuple k)) (finiteOrdinalNumeral i)
      (binarySlots 0 2 0 (packedCoordinate i)) := by
  intro k i
  rfl

theorem baseRule_eq : ∀ k, baseRule (rowTuple k) = rowLookup (S k) 0 := by
  intro k
  rw [rowLookup_eq, baseRule, binarySlots_id 5 (rowTuple k) (bound_rowTuple k),
    finiteOrdinalNumeral_zero, rowTuple_at_succ k]

theorem stepRule_eq : ∀ k i, stepRule (rowTuple k) (packedCoordinate i) (finiteOrdinalNumeral i) =
    imp (rowLookup k i) (rowLookup (S k) (S i)) := by
  intro k i
  let M := rowTuple k
  let P := packedCoordinate i
  let N := finiteOrdinalNumeral i
  have hm := bound_rowTuple k
  have hp := bound_packedCoordinate i
  have hn := bound_finiteOrdinalNumeral i
  rw [rowLookup_eq k i, rowLookup_eq (S k) (S i), stepRule,
    binarySlots_eq 3 0 2 1 M hm, unarySlot_eq 3 N hn, binarySlots_eq 4 0 2 0 P hp,
    binarySlots_id 5 M hm, unarySlot_eq 4 N hn, binarySlots_id 6 P hp,
    rowTuple_at_succ k, packedCoordinate_at_succ i, finiteOrdinalNumeral_succ i]

end IndexedRows

end FOL.SetTheory

namespace FOL.ZF

open SetTheory SetTheory.IndexedRows Formula

theorem indexedRowBase_provable : ∀ M, Provable language isAxiomOf (baseRule M) := by
  intro M
  exact extendedRowTuple_agrees_at_zero M

theorem indexedRowStep_provable : ∀ M P N, Provable language isAxiomOf (stepRule M P N) := by
  intro M P N
  exact extendedRowTuple_agrees_at_succ M P N

extract_scoped_witness indexedRowBase_provable indexedRowStep_provable

/-- ZF proves lookup agreement when the numerical coordinate is below the row length. -/
theorem rowTuple_lookup : ∀ k i, i < k → Provable language isAxiomOf (rowLookup k i) := by
  obtain_witness
    base, checkedBase from indexedRowBase_provable
    step, checkedStep from indexedRowStep_provable
  have offset : ∀ d i, Provable language isAxiomOf (rowLookup (S (d + i)) i) := by
    intro d
    let proof := primrec (base (rowTuple d)) (fun i p =>
      let k := S (d + i);
      Proof.mp (rowLookup (S k) (S i))
        (step (rowTuple k) (packedCoordinate i) (finiteOrdinalNumeral i)) p)
    have checked : ∀ i, IsProofOf language isAxiomOf (rowLookup (S (d + i)) i) (proof i) := by
      intro i
      induction i with i ih
      · rw [add_zero d]
        have result := checkedBase (rowTuple d)
        rw [baseRule_eq d] at result
        exact result
      · let k := S (d + i)
        have rule := checkedStep (rowTuple k) (packedCoordinate i) (finiteOrdinalNumeral i)
        rw [stepRule_eq k i] at rule
        rw [add_succ d i]
        exact IsProofOf.mp language isAxiomOf (rowLookup k i) (rowLookup (S k) (S i)) _ _ rule ih
    intro i
    exact ⟨proof i, checked i⟩
  intro k i less
  let d := k - S i
  have sum : S (d + i) = k := by
    rw [← add_succ d i]
    exact sub_add_cancel_of_le k (S i) less
  have result := offset d i
  rw [sum] at result
  exact result

end FOL.ZF

/-!
## Membership order of finite ordinal numerals
`ZF.finiteOrdinalNumeral_mem` mirrors strict numerical inequalities as ordinal membership.
-/

namespace FOL.SetTheory

/-- The formula comparing the sets that satisfy the two numeral formulas. -/
fol_def numeralMem over SetTheory (i k : Nat) : formula :=
  ∀ j n, (finiteOrdinalNumeral i)(j) → (finiteOrdinalNumeral k)(n) → j ∈ n

namespace NumeralOrder

open Formula IndexedRows OrdinalNumerals

def firstSlot (d P : Nat) : Nat :=
  subst (consSubst (Term.var language 1) (shiftSubst language d)) language P

fol_def membershipClaim over SetTheory (A B : formula of 2) : formula :=
  ∀ j n, A(j, n) → B(j, n) → j ∈ n

def baseConclusion (P : Nat) : Nat :=
  let v := Term.var language;
  membershipClaim (empty (v 1)) (finiteOrdinalNumeralStep (unarySlot 3 P) (v 0))

def stepAntecedent (P N : Nat) : Nat := membershipClaim (firstSlot 2 P) (unarySlot 2 N)

def stepConclusion (P N : Nat) : Nat :=
  let v := Term.var language;
  membershipClaim (finiteOrdinalNumeralStep (unarySlot 3 P) (v 1))
    (finiteOrdinalNumeralStep (unarySlot 3 N) (v 0))

theorem firstSlot_eq : ∀ d e P, bound language P ≤ 1 → firstSlot d P = firstSlot e P := by
  intro d e P hP
  let v := Term.var language
  let f := consSubst (v 1) (shiftSubst language d)
  let g := consSubst (v 1) (shiftSubst language e)
  have hf : f 0 = v 1 := consSubst_zero (v 1) (shiftSubst language d)
  have hg : g 0 = v 1 := consSubst_zero (v 1) (shiftSubst language e)
  have agree : ∀ i, i < 1 → f i = g i := by
    intro i hi
    have hz : i = 0 := le_zero i (and_right (succ_le_succ i 0) hi)
    rw [hz, hf, hg]
  exact subst_agree_below f g 1 agree P hP

theorem firstSlot_zero : firstSlot 0 (finiteOrdinalNumeral 0) =
    empty (Term.var language 1) := by
  let v := Term.var language
  let f := consSubst (v 1) (shiftSubst language 0)
  rw [firstSlot, finiteOrdinalNumeral_zero, empty.subst f (v 0), Term.subst_var f language 0]
  exact eq_congr (fun t => empty t) (consSubst_zero (v 1) (shiftSubst language 0))

theorem firstSlot_succ : ∀ i, firstSlot 0 (finiteOrdinalNumeral (S i)) =
    finiteOrdinalNumeralStep (finiteOrdinalNumeral i) (Term.var language 1) := by
  intro i
  let v := Term.var language
  let f := consSubst (v 1) (shiftSubst language 0)
  let P := finiteOrdinalNumeral i
  rw [firstSlot, finiteOrdinalNumeral_succ i, finiteOrdinalNumeralStep.subst f P (v 0),
    subst_liftSlots f 1 P (bound_finiteOrdinalNumeral i), Term.subst_var f language 0]
  exact eq_congr (fun t => finiteOrdinalNumeralStep P t)
    (consSubst_zero (v 1) (shiftSubst language 0))

theorem numeralMem_eq : ∀ i k, numeralMem i k =
    membershipClaim (firstSlot 0 (finiteOrdinalNumeral i)) (finiteOrdinalNumeral k) := by
  intro i k
  rfl

theorem baseConclusion_eq : ∀ k, baseConclusion (finiteOrdinalNumeral k) = numeralMem 0 (S k) :=
    by
  intro k
  rw [baseConclusion, numeralMem_eq 0 (S k), firstSlot_zero,
    unarySlot_eq 3 (finiteOrdinalNumeral k) (bound_finiteOrdinalNumeral k),
    finiteOrdinalNumeral_succ k]

theorem stepAntecedent_eq : ∀ i k,
    stepAntecedent (finiteOrdinalNumeral i) (finiteOrdinalNumeral k) = numeralMem i k := by
  intro i k
  rw [stepAntecedent, numeralMem_eq i k,
    firstSlot_eq 2 0 (finiteOrdinalNumeral i) (bound_finiteOrdinalNumeral i),
    unarySlot_eq 2 (finiteOrdinalNumeral k) (bound_finiteOrdinalNumeral k)]

theorem stepConclusion_eq : ∀ i k,
    stepConclusion (finiteOrdinalNumeral i) (finiteOrdinalNumeral k) = numeralMem (S i) (S k) := by
  intro i k
  rw [stepConclusion, numeralMem_eq (S i) (S k), firstSlot_succ i, finiteOrdinalNumeral_succ k,
    unarySlot_eq 3 (finiteOrdinalNumeral i) (bound_finiteOrdinalNumeral i),
    unarySlot_eq 3 (finiteOrdinalNumeral k) (bound_finiteOrdinalNumeral k)]

end NumeralOrder

end FOL.SetTheory

namespace FOL.ZF

open SetTheory SetTheory.NumeralOrder Formula OrdinalNumerals SetTheory.IndexedRows

fol_theorem numeralMem_base (P : formula of 1) : ZF ⊢
    (∀ m, P(m) → finiteOrdinal m) →
    ∀ j n, empty j → finiteOrdinalNumeralStep P n → j ∈ n := by
  pintro finite j n empty ⟨m, hm, next⟩
  pcases finite(m)[hm] with ⟨om, _⟩
  phave cases : j = m ∨ j ∈ m
  · papply ordinal_eq_or_mem_of_subset(j, m)[ordinal_empty(j)[empty], om]
    pintro x hx
    pexact false_elim[empty(x)[hx]]
  papply next(j)
  pcases cases with equal | member
  · pexact or_right[equal]
  · pexact or_left[member]

fol_theorem numeralMem_step (P N : formula of 1) : ZF ⊢
    (∀ m, N(m) → finiteOrdinal m) →
    (∀ j n, P(j) → N(n) → j ∈ n) →
    ∀ j n, finiteOrdinalNumeralStep P j → finiteOrdinalNumeralStep N n → j ∈ n := by
  pintro finite below j n ⟨i, hi, stepI⟩ ⟨k, hk, stepK⟩
  pcases finite(k)[hk] with ⟨ok, _⟩
  papply stepK(j)
  pexact successor_mem_or_eq_of_mem(i, k, j)[ok, stepI, below(i, k)[hi, hk]]

fol_def numeralMemBaseRule over SetTheory (N : formula of 1) : formula :=
  finiteClaim N → ${baseConclusion N}

fol_def numeralMemStepRule over SetTheory (P N : formula of 1) : formula :=
  finiteClaim N → ${stepAntecedent P N} → ${stepConclusion P N}

theorem numeralMemBaseRule_provable : ∀ N, Provable language isAxiomOf (numeralMemBaseRule N) := by
  intro N
  exact numeralMem_base N

theorem numeralMemStepRule_provable : ∀ P N,
    Provable language isAxiomOf (numeralMemStepRule P N) := by
  intro P N
  exact numeralMem_step P N

extract_scoped_witness numeralMemBaseRule_provable numeralMemStepRule_provable
  finiteOrdinalNumeral_finite

/-- ZF proves membership of the numeral for i in the numeral for k whenever i < k. -/
theorem finiteOrdinalNumeral_mem : ∀ k i,
    i < k → Provable language isAxiomOf (numeralMem i k) := by
  obtain_witness
    base, checkedBase from numeralMemBaseRule_provable
    step, checkedStep from numeralMemStepRule_provable
    finite, checkedFinite from finiteOrdinalNumeral_finite
  have offset : ∀ d i, Provable language isAxiomOf (numeralMem i (S (d + i))) := by
    intro d
    let baseProof := Proof.mp (numeralMem 0 (S d)) (base (finiteOrdinalNumeral d)) (finite d)
    let proof := primrec baseProof (fun i p =>
      let k := S (d + i);
      let A := numeralMem (S i) (S k);
      let rule := step (finiteOrdinalNumeral i) (finiteOrdinalNumeral k);
      Proof.mp A (Proof.mp (imp (numeralMem i k) A) rule (finite k)) p)
    have checked : ∀ i, IsProofOf language isAxiomOf (numeralMem i (S (d + i))) (proof i) := by
      intro i
      induction i with i ih
      · rw [add_zero d]
        have rule := checkedBase (finiteOrdinalNumeral d)
        rw [numeralMemBaseRule,
          baseConclusion_eq d] at rule
        exact IsProofOf.mp language isAxiomOf (finiteClaim (finiteOrdinalNumeral d))
          (numeralMem 0 (S d)) _ _ rule (checkedFinite d)
      · let k := S (d + i)
        let A := numeralMem (S i) (S k)
        have rule := checkedStep (finiteOrdinalNumeral i) (finiteOrdinalNumeral k)
        rw [numeralMemStepRule,
          stepAntecedent_eq i k, stepConclusion_eq i k] at rule
        have middle := IsProofOf.mp language isAxiomOf (finiteClaim (finiteOrdinalNumeral k))
          (imp (numeralMem i k) A) _ _ rule (checkedFinite k)
        rw [add_succ d i]
        exact IsProofOf.mp language isAxiomOf (numeralMem i k) A _ _ middle ih
    intro i
    exact ⟨proof i, checked i⟩
  intro k i less
  let d := k - S i
  have sum : S (d + i) = k := by
    rw [← add_succ d i]
    exact sub_add_cancel_of_le k (S i) less
  have result := offset d i
  rw [sum] at result
  exact result

end FOL.ZF

/-!
## Coded atomic predicates on indexed rows
`ZF.indexedRows_false`, `ZF.indexedRows_equal`, and `ZF.indexedRows_mem` construct internal
codes evaluating atomic coordinate tests on matching rows.
-/

namespace FOL.SetTheory

open Formula

/-- The truth-set assertion at the length specified by `N`. The first two arguments of `M`
and `Q` are the domain and length, followed by the two arguments of each relation. -/
fol_def indexedRowsClaim over SetTheory (M Q : formula of 4) (N : formula of 2) : formula :=
  ∀ a n, N(a, n) →
    codedTupleRelation (fun s t => M(a, n, s, t)) (fun x t => Q(a, n, x, t)) a n

namespace AtomicRows

open IndexedRows NumeralOrder

def lookupPremise (M I U : Nat) : Nat :=
  lookupAgreement (binarySlots 3 2 1 M) (unarySlot 3 I) (binarySlots 4 2 0 U)

theorem lookupPremise_eq : ∀ k i,
    lookupPremise (rowTuple k) (finiteOrdinalNumeral i) (packedCoordinate i) = rowLookup k i := by
  intro k i
  rw [lookupPremise, rowLookup_eq k i,
    binarySlots_eq 3 0 2 1 (rowTuple k) (bound_rowTuple k),
    unarySlot_eq 3 (finiteOrdinalNumeral i) (bound_finiteOrdinalNumeral i),
    binarySlots_eq 4 0 2 0 (packedCoordinate i) (bound_packedCoordinate i)]

def packedTest (T : Nat → Nat → Nat) (U V : Nat) : Nat :=
  packedAtomLevel (T (binarySlots 7 1 0 U) (binarySlots 7 1 0 V))
    (Term.var language 1) (Term.var language 0)

fol_def indexedAtomRule over SetTheory (T : Nat → Nat → Nat) (M U V : formula of 2)
    (N I J : formula of 1) : formula :=
  ZF.OrdinalNumerals.finiteClaim N → ZF.OrdinalNumerals.existsClaim I →
    ZF.OrdinalNumerals.existsClaim J →
    ${stepAntecedent I N} → ${stepAntecedent J N} → ${lookupPremise M I U} →
    ${lookupPremise M J V} →
    ${indexedRowsClaim (binarySlots 4 1 0 M) (packedTest T U V) (unarySlot 2 N)}

def equalTest : Nat → Nat → Nat := fun U V =>
  equalPackedCoordinates U V (Term.var language 0)

def memTest : Nat → Nat → Nat := fun U V =>
  memPackedCoordinates U V (Term.var language 0)

end AtomicRows

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem indexedRows_equal_rule (M U V : formula of 2) (N I J : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    (∃ i, I(i) ∧ finiteOrdinal i) →
    (∃ j, J(j) ∧ finiteOrdinal j) →
    (∀ i n, I(i) → N(n) → i ∈ n) →
    (∀ j n, J(j) → N(n) → j ∈ n) →
    (∀ s t i, M(s, t) → I(i) → ∀ x, U(t, x) ↔ valueAt s i x) →
    (∀ s t j, M(s, t) → J(j) → ∀ y, V(t, y) ↔ valueAt s j y) →
    ∀ a n, N(n) → codedTupleRelation M (packedAtomLevel (equalPackedCoordinates U V)) a n :=
  by
  pintro finite ⟨i, hi, _⟩ ⟨j, hj, _⟩ belowI belowJ lookupI lookupJ a n hn
  papply (codedTupleRelation_equal M U V)(a, n, i, j)[finite(n)[hn], belowI(i, n)[hi, hn],
      belowJ(j, n)[hj, hn]]
  · pintro s t x mt
    pexact lookupI(s, t, i)[mt, hi](x)
  · pintro s t y mt
    pexact lookupJ(s, t, j)[mt, hj](y)

fol_theorem indexedRows_mem_rule (M U V : formula of 2) (N I J : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    (∃ i, I(i) ∧ finiteOrdinal i) →
    (∃ j, J(j) ∧ finiteOrdinal j) →
    (∀ i n, I(i) → N(n) → i ∈ n) →
    (∀ j n, J(j) → N(n) → j ∈ n) →
    (∀ s t i, M(s, t) → I(i) → ∀ x, U(t, x) ↔ valueAt s i x) →
    (∀ s t j, M(s, t) → J(j) → ∀ y, V(t, y) ↔ valueAt s j y) →
    ∀ a n, N(n) → codedTupleRelation M (packedAtomLevel (memPackedCoordinates U V)) a n :=
  by
  pintro finite ⟨i, hi, _⟩ ⟨j, hj, _⟩ belowI belowJ lookupI lookupJ a n hn
  papply (codedTupleRelation_mem M U V)(a, n, i, j)[finite(n)[hn], belowI(i, n)[hi, hn],
      belowJ(j, n)[hj, hn]]
  · pintro s t x mt
    pexact lookupI(s, t, i)[mt, hi](x)
  · pintro s t y mt
    pexact lookupJ(s, t, j)[mt, hj](y)

fol_theorem indexedRows_false_rule (M : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal n) →
    ∀ a n, N(n) → codedTupleRelation M (fun a t => ⊥) a n := by
  pintro finite a n hn
  pexact (codedTupleRelation_false M)(a, n)[finite(n)[hn]]

open Formula SetTheory.AtomicRows SetTheory.IndexedRows SetTheory.NumeralOrder OrdinalNumerals

theorem indexedAtomRule_equal : ∀ M U V N I J,
    Provable language isAxiomOf (indexedAtomRule equalTest M U V N I J) := by
  intro M U V N I J
  exact indexedRows_equal_rule M U V N I J

theorem indexedAtomRule_mem : ∀ M U V N I J,
    Provable language isAxiomOf (indexedAtomRule memTest M U V N I J) := by
  intro M U V N I J
  exact indexedRows_mem_rule M U V N I J

def indexedAtomPremises (T : Nat → Nat → Nat) (k i j : Nat) : Nat :=
  let M := rowTuple k;
  let U := packedCoordinate i;
  let V := packedCoordinate j;
  let N := finiteOrdinalNumeral k;
  let I := finiteOrdinalNumeral i;
  let J := finiteOrdinalNumeral j;
  let Q := packedAtomLevel (T U V) (Term.var language 1) (Term.var language 0);
  fol_formula[SetTheory | ${finiteClaim N} → ${existsClaim I} → ${existsClaim J} →
    numeralMem i k → numeralMem j k → rowLookup k i → rowLookup k j → ${indexedRowsClaim M Q N}]

theorem indexedAtomRule_eq (T : Nat → Nat → Nat) : ∀ k i j,
    indexedAtomRule T (rowTuple k) (packedCoordinate i) (packedCoordinate j)
      (finiteOrdinalNumeral k) (finiteOrdinalNumeral i) (finiteOrdinalNumeral j) =
        indexedAtomPremises T k i j := by
  intro k i j
  let M := rowTuple k
  let U := packedCoordinate i
  let V := packedCoordinate j
  let N := finiteOrdinalNumeral k
  let I := finiteOrdinalNumeral i
  let J := finiteOrdinalNumeral j
  rw [indexedAtomRule, stepAntecedent_eq i k,
    stepAntecedent_eq j k, lookupPremise_eq k i, lookupPremise_eq k j,
    binarySlots_id 4 M (bound_rowTuple k), packedTest,
    binarySlots_id 7 U (bound_packedCoordinate i), binarySlots_id 7 V (bound_packedCoordinate j),
    unarySlot_eq 2 N (bound_finiteOrdinalNumeral k), indexedAtomPremises]

theorem indexedAtomRule_apply (T : Nat → Nat → Nat) : ∀ k i j, i < k → j < k →
    Provable language isAxiomOf (indexedAtomRule T (rowTuple k) (packedCoordinate i)
      (packedCoordinate j) (finiteOrdinalNumeral k) (finiteOrdinalNumeral i)
      (finiteOrdinalNumeral j)) →
    Provable language isAxiomOf (indexedRowsClaim (rowTuple k)
      (packedAtomLevel (T (packedCoordinate i) (packedCoordinate j))
        (Term.var language 1) (Term.var language 0)) (finiteOrdinalNumeral k)) := by
  intro k i j hi hj derivation
  let M := rowTuple k
  let U := packedCoordinate i
  let V := packedCoordinate j
  let N := finiteOrdinalNumeral k
  let I := finiteOrdinalNumeral i
  let J := finiteOrdinalNumeral j
  let Q := packedAtomLevel (T U V) (Term.var language 1) (Term.var language 0)
  let result := indexedRowsClaim M Q N
  let L1 := rowLookup k i
  let L2 := rowLookup k j
  let O1 := numeralMem i k
  let O2 := numeralMem j k
  let E1 := existsClaim I
  let E2 := existsClaim J
  let F := finiteClaim N
  rw [indexedAtomRule_eq T k i j, indexedAtomPremises] at derivation
  have p1 := Provable.mp language isAxiomOf F _ derivation (finiteOrdinalNumeral_finite k)
  have p2 := Provable.mp language isAxiomOf E1 _ p1 (finiteOrdinalNumeral_exists i)
  have p3 := Provable.mp language isAxiomOf E2 _ p2 (finiteOrdinalNumeral_exists j)
  have p4 := Provable.mp language isAxiomOf O1 _ p3 (finiteOrdinalNumeral_mem k i hi)
  have p5 := Provable.mp language isAxiomOf O2 _ p4 (finiteOrdinalNumeral_mem k j hj)
  have p6 := Provable.mp language isAxiomOf L1 (imp L2 result) p5 (rowTuple_lookup k i hi)
  exact Provable.mp language isAxiomOf L2 result p6 (rowTuple_lookup k j hj)

theorem indexedFalseRule : ∀ M N, Provable language isAxiomOf
    (imp (finiteClaim N)
      (indexedRowsClaim (binarySlots 4 1 0 M) falsum (unarySlot 2 N))) := by
  intro M N
  exact indexedRows_false_rule M N

/-- The false tuple predicate has a coded truth set at every indexed row length. -/
theorem indexedRows_false : ∀ k, Provable language isAxiomOf (indexedRowsClaim (rowTuple k)
    (packedAtomLevel falsum (Term.var language 1) (Term.var language 0))
    (finiteOrdinalNumeral k)) := by
  intro k
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have rule := indexedFalseRule M N
  have finite := bound_finiteOrdinalNumeral k
  rw [unarySlot_eq 2 N finite, binarySlots_id 4 M (bound_rowTuple k)]
    at rule
  rw [packedAtomLevel, subst_falsum (consSubst (Term.var language 0) (shiftSubst language 0))]
  exact Provable.mp language isAxiomOf (finiteClaim N) (indexedRowsClaim M falsum N)
    rule (finiteOrdinalNumeral_finite k)

/-- Equality of two coordinates below k has a coded truth set for matching rows of length k. -/
theorem indexedRows_equal : ∀ k i j, i < k → j < k →
    Provable language isAxiomOf (indexedRowsClaim (rowTuple k)
      (packedAtomLevel (equalPacked i j) (Term.var language 1) (Term.var language 0))
      (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [equalPacked_eq i j]
  exact indexedAtomRule_apply equalTest k i j hi hj
    (indexedAtomRule_equal (rowTuple k) (packedCoordinate i) (packedCoordinate j)
      (finiteOrdinalNumeral k) (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))

/-- Membership between coordinates below k has a coded truth set for matching rows of length k. -/
theorem indexedRows_mem : ∀ k i j, i < k → j < k →
    Provable language isAxiomOf (indexedRowsClaim (rowTuple k)
      (packedAtomLevel (memPacked i j) (Term.var language 1) (Term.var language 0))
      (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [memPacked_eq i j]
  exact indexedAtomRule_apply memTest k i j hi hj
    (indexedAtomRule_mem (rowTuple k) (packedCoordinate i) (packedCoordinate j)
      (finiteOrdinalNumeral k) (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))

end FOL.ZF

/-!
## Constructing assignment rows for packed tuples
`ZF.rowTuple_exists_zero` and `ZF.rowTuple_exists_succ` construct a matching row on `L_β` for
any packed tuple of elements of `L_β`.
-/

namespace FOL.SetTheory

/-- A tuple with its deepest required coordinate defined has a matching graph assignment. -/
fol_def rowExistence over SetTheory (k : Nat) : formula :=
  ∀ a n t, transitive a → t ∈ a → (finiteOrdinalNumeral (S k))(n) →
    (∃ x, (packedCoordinate k)(t, x)) →
    ∃ r, assignment a n r ∧ (rowTuple (S k))(r, t)

/-- The empty matching condition does not require a coordinate or a transitive domain. -/
fol_def rowExistenceZero over SetTheory : formula :=
  ∀ a n t, (finiteOrdinalNumeral 0)(n) →
    ∃ r, assignment a n r ∧ (rowTuple 0)(r, t)

namespace RowExistence

open Formula IndexedRows NumeralOrder OrdinalNumerals

fol_def assignmentResult over SetTheory (M : formula of 4) : formula of 3 :=
  fun a n t => ∃ r, assignment a n r ∧ M(a, n, t, r)

fol_def existsCode over SetTheory (M : formula of 4) (N : formula of 3)
    (P : formula of 4) : formula :=
  ∀ a n t, transitive a → t ∈ a → N(a, n, t) → (∃ x, P(a, n, t, x)) →
    ∃ r, assignment a n r ∧ M(a, n, t, r)

fol_def baseZero over SetTheory : formula :=
  ∀ a n t, empty n → ∃ r, assignment a n r ∧ emptyRowTuple r t

def baseOne : Nat :=
  let v := Term.var language;
  existsCode (extendedRowTuple (emptyRowTuple (v 1) (v 0)) (v 0) (v 1))
    (finiteOrdinalNumeralStep (empty (v 0)) (v 1)) (packedHead (v 1) (v 0))

def stepCode (M P N : Nat) : Nat :=
  let v := Term.var language;
  let previous := existsCode (binarySlots 4 0 1 M) (firstSlot 3 N) (binarySlots 4 1 0 P);
  let next := existsCode (extendedRowTuple (binarySlots 6 1 0 M) (v 0) (v 1))
    (finiteOrdinalNumeralStep (unarySlot 4 N) (v 1))
    (packedTail (binarySlots 6 1 0 P) (v 1) (v 0));
  fol_formula[SetTheory | ${ZF.OrdinalNumerals.finiteClaim N} →
    ${previous} → ${next}]

theorem rowTuple_reversed_zero : binarySlots 0 0 1 (rowTuple 0) =
    emptyRowTuple (Term.var language 0) (Term.var language 1) := by
  let v := Term.var language
  let g := consSubst (v 0) (shiftSubst language 0)
  let f := consSubst (v 1) g
  have first : f 1 = v 0 :=
    eq_trans (consSubst_succ (v 1) g 0) (consSubst_zero (v 0) (shiftSubst language 0))
  have second : f 0 = v 1 := consSubst_zero (v 1) g
  rw [rowTuple_zero, binarySlots, emptyRowTuple.subst f (v 1) (v 0),
    Term.subst_var f language 1, Term.subst_var f language 0, first, second]

theorem rowTuple_reversed_succ : ∀ k, binarySlots 0 0 1 (rowTuple (S k)) =
    extendedRowTuple (rowTuple k) (Term.var language 0) (Term.var language 1) := by
  intro k
  let v := Term.var language
  let g := consSubst (v 0) (shiftSubst language 0)
  let f := consSubst (v 1) g
  have first : f 1 = v 0 :=
    eq_trans (consSubst_succ (v 1) g 0) (consSubst_zero (v 0) (shiftSubst language 0))
  have second : f 0 = v 1 := consSubst_zero (v 1) g
  rw [rowTuple_succ k, binarySlots, extendedRowTuple.subst f (rowTuple k) (v 1) (v 0)]
  rw [subst_liftSlots f 2 (rowTuple k) (bound_rowTuple k), Term.subst_var f language 1,
    Term.subst_var f language 0, first, second]

theorem rowExistenceZero_eq : rowExistenceZero = baseZero := by
  let v := Term.var language
  change all (all (all (imp (firstSlot 0 (finiteOrdinalNumeral 0))
    (assignmentResult (binarySlots 0 0 1 (rowTuple 0)))))) = baseZero
  rw [firstSlot_zero, rowTuple_reversed_zero, baseZero]
  rfl

theorem rowExistence_eq : ∀ k, rowExistence k =
    existsCode (binarySlots 0 0 1 (rowTuple (S k))) (firstSlot 0 (finiteOrdinalNumeral (S k)))
      (packedCoordinate k) := by
  intro k
  rfl

theorem baseOne_eq : baseOne = rowExistence 0 := by
  rw [rowExistence_eq 0, rowTuple_reversed_succ 0, firstSlot_succ 0,
    rowTuple_zero, finiteOrdinalNumeral_zero, packedCoordinate_zero, baseOne]

theorem stepCode_eq : ∀ k,
    stepCode (rowTuple (S k)) (packedCoordinate k) (finiteOrdinalNumeral (S k)) =
      imp (ZF.OrdinalNumerals.finiteClaim (finiteOrdinalNumeral (S k)))
        (imp (rowExistence k) (rowExistence (S k))) := by
  intro k
  let M := rowTuple (S k)
  let P := packedCoordinate k
  let N := finiteOrdinalNumeral (S k)
  have hm := bound_rowTuple (S k)
  have hp := bound_packedCoordinate k
  have hn := bound_finiteOrdinalNumeral (S k)
  rw [stepCode, rowExistence_eq k, rowExistence_eq (S k),
    unarySlot_eq 4 N hn,
    firstSlot_eq 3 0 N hn, firstSlot_succ (S k),
    binarySlots_eq 4 0 0 1 M hm, binarySlots_id 4 P hp,
    binarySlots_id 6 M hm, binarySlots_id 6 P hp,
    rowTuple_reversed_succ (S k),
    packedCoordinate_succ k]

end RowExistence

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem rowExistence_zero_rule : ZF ⊢ ∀ a n t, empty n →
    ∃ r, assignment a n r ∧ emptyRowTuple r t := by
  pintro a n t empty
  pexact ⟨n, assignment_empty(a, n)[empty], emptyRowTuple_of_empty(n, t)[empty]⟩

/-- A transitive set containing a Kuratowski pair contains both coordinates. -/
fol_theorem orderedPair_coordinates_mem_transitive : ZF ⊢ ∀ a t x e,
    transitive a → t ∈ a → orderedPair x e t → x ∈ a ∧ e ∈ a := by
  pintro a t x e trans member pair
  phave entries : ∀ z, z = x ∨ z = e → z ∈ a
  · pintro z coord
    pcases and_right[orderedPair_mem_iff(x, e, t, z)[pair], coord] with ⟨w, wt, zw⟩
    pexact trans(w, z)[trans(t, w)[member, wt], zw]
  pexact ⟨entries(x)[or_left[rfl]], entries(e)[or_right[rfl]]⟩

fol_theorem rowExistence_one_rule : ZF ⊢ ∀ a n t, transitive a → t ∈ a →
    finiteOrdinalNumeralStep (fun m => (empty m)) n →
    (∃ x, packedHead t x) →
    ∃ r, assignment a n r ∧ extendedRowTuple emptyRowTuple r t := by
  pintro a n t trans member ⟨m, empty, next⟩ ⟨x, e, pair⟩
  pcases orderedPair_coordinates_mem_transitive(a, t, x, e)[trans, member, pair] with ⟨hx, _⟩
  phave fm := finiteOrdinal_empty(m)[empty]
  phave am := assignment_empty(a, m)[empty]
  pcases prependAssignment_exists(a, m, n, m, x)[fm, next, am, hx] with ⟨r, assigned, cons⟩
  pexact ⟨r, assigned, m, e, x, emptyRowTuple_of_empty(m, e)[empty], cons, pair⟩

fol_theorem rowExistence_step_rule (M P : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ m, N(m) → finiteOrdinal m) →
    (∀ a m e, transitive a → e ∈ a → N(m) → (∃ y, P(e, y)) →
      ∃ s, assignment a m s ∧ M(s, e)) →
    ∀ a n t, transitive a → t ∈ a → finiteOrdinalNumeralStep N n →
      (∃ y, packedTail P t y) →
      ∃ r, assignment a n r ∧ extendedRowTuple M r t := by
  pintro finite previous a n t trans member ⟨m, hm, next⟩ ⟨y, x, e, pair, lookup⟩
  pcases orderedPair_coordinates_mem_transitive(a, t, x, e)[trans, member, pair] with ⟨hx, he⟩
  pcases previous(a, m, e)[trans, he, hm, ⟨y, lookup⟩] with ⟨s, assignedTail, matching⟩
  pcases prependAssignment_exists(a, m, n, s, x)[finite(m)[hm], next, assignedTail, hx]
      with ⟨r, assigned, cons⟩
  pexact ⟨r, assigned, s, e, x, matching, cons, pair⟩

open Formula SetTheory.RowExistence OrdinalNumerals

/-- The empty graph is a matching assignment at row length zero. -/
theorem rowTuple_exists_zero : Provable language isAxiomOf rowExistenceZero := by
  rw [rowExistenceZero_eq]
  exact rowExistence_zero_rule

theorem rowExistenceBase_provable : Provable language isAxiomOf baseOne := by
  exact rowExistence_one_rule

theorem rowExistenceStep_provable : ∀ M P N,
    Provable language isAxiomOf (stepCode M P N) := by
  intro M P N
  exact rowExistence_step_rule M P N

extract_scoped_witness rowExistenceBase_provable rowExistenceStep_provable

/-- At row length `S k`, a tuple whose position k is defined has a matching assignment. -/
theorem rowTuple_exists_succ : ∀ k, Provable language isAxiomOf (rowExistence k) := by
  obtain_witness
    base, checkedBase from rowExistenceBase_provable
    step, checkedStep from rowExistenceStep_provable
    finite, checkedFinite from finiteOrdinalNumeral_finite
  let proof := primrec base (fun k p =>
    let M := rowTuple (S k);
    let N := finiteOrdinalNumeral (S k);
    let rule := step M (packedCoordinate k) N;
    Proof.mp (rowExistence (S k)) (Proof.mp (imp (rowExistence k) (rowExistence (S k)))
      rule (finite (S k))) p)
  have checked : ∀ k, IsProofOf language isAxiomOf (rowExistence k) (proof k) := by
    intro k
    induction k with k ih
    · rw [← baseOne_eq]
      exact checkedBase
    · let N := finiteOrdinalNumeral (S k)
      have rule := checkedStep (rowTuple (S k)) (packedCoordinate k) N
      rw [stepCode_eq k] at rule
      have next := IsProofOf.mp language isAxiomOf (finiteClaim N)
        (imp (rowExistence k) (rowExistence (S k))) _ _ rule (checkedFinite (S k))
      exact IsProofOf.mp language isAxiomOf (rowExistence k) (rowExistence (S k)) _ _ next ih
  intro k
  exact ⟨proof k, checked k⟩

end FOL.ZF

end
