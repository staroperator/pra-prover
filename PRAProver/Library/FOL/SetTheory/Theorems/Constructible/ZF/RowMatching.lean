module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Reflection
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Matching finite assignment rows to packed parameter tuples

This module bridges external formulas on nested ordered-pair environments (used by Levy
reflection) and internal truth sets on finite function-graph assignments over a level `L_β`
(used by `L_{β+1}`). It defines finite ordinal numeral formulas, proves row lookup and
existence for every arity, and matches atomic truth sets on matching rows.

- `ZF.section_of_codedTupleRelation` extracts a coded truth-set section whenever an internal
  formula code defines a reflected predicate on matching assignment rows.
- `SetTheory.finiteOrdinalNumeral`, `ZF.finiteOrdinalNumeral_exists`, and
  `ZF.finiteOrdinalNumeral_mem` represent external natural numbers as finite ordinals in ZF
  and mirror strict numerical inequalities as ordinal membership.
- `ZF.rowTuple_lookup`, `ZF.rowTuple_exists_zero`, and `ZF.rowTuple_exists_succ` read
  individual coordinates from a matching assignment row and construct a matching row on `L_β`
  for any packed tuple of elements of `L_β`.
- `ZF.indexedRows_false`, `ZF.indexedRows_equal`, and `ZF.indexedRows_mem` construct internal
  codes evaluating atomic coordinate tests on matching rows.
-/

pra

/-! ## Coordinates after prepending an assignment entry -/

namespace FOL.ZF

open SetTheory

fol_theorem prependAssignment_valueAt_zero_iff : ZF ⊢ ∀ p x s z y,
    prependAssignment(p, x, s) → isEmpty(z) → (valueAt(s, z, y) ↔ y = x) := by
  pintro p x s z y cons empty
  pconstructor
  · pintro value
    phave entry : prependedValue(p, x, z, y)
    · papply cons[z, y]
      pexact value
    pcases entry with ⟨_, same⟩ | ⟨j, step, _⟩
    · pexact same
    · pexfalso
      papply empty[j]
      papply successor_mem_self[j, z]
      pexact step
  · pintro same
    psubst same
    papply prependAssignment_head[p, x, s, z]
    · pexact cons
    · pexact empty

fol_theorem prependAssignment_valueAt_succ_iff : ZF ⊢ ∀ p x s j k y,
    prependAssignment(p, x, s) → successor(j, k) → (valueAt(s, k, y) ↔ valueAt(p, j, y)) := by
  pintro p x s j k y cons step
  pconstructor
  · pintro value
    phave entry : prependedValue(p, x, k, y)
    · papply cons[k, y]
      pexact value
    pcases entry with ⟨empty, _⟩ | ⟨l, other, lookup⟩
    · pexfalso
      papply empty[j]
      papply successor_mem_self[j, k]
      pexact step
    · phave same : l = j
      · papply successor_inj[l, j, k]
        · pexact other
        · pexact step
      prw [same] at lookup
      pexact lookup
  · pintro value
    papply prependAssignment_tail[p, x, s, j, k, y]
    · pexact cons
    · pexact step
    · pexact value

/-- Extending the two representations by x makes them agree at the first coordinate. -/
fol_theorem packedCoordinate_agrees_at_zero : ZF ⊢ ∀ p x s e t z,
    prependAssignment(p, x, s) → orderedPair(x, e, t) → isEmpty(z) →
    ∀ y, (packedCoordinate 0)(t, y) ↔ valueAt(s, z, y) := by
  pintro p x s e t z cons pair empty y
  phave left : (packedCoordinate 0)(t, y) ↔ y = x
  · papply packedCoordinate_zero_iff_of_orderedPair[x, e, t, y]
    pexact pair
  phave right : valueAt(s, z, y) ↔ y = x
  · papply prependAssignment_valueAt_zero_iff[p, x, s, z, y]
    · pexact cons
    · pexact empty
  pconstructor
  · pintro value
    papply right
    papply left
    pexact value
  · pintro value
    papply left
    papply right
    pexact value

/-- A binder shifts matching lookups by one in the tuple and by ordinal successor in the graph. -/
fol_theorem packedTail_agrees_at_succ (P : formula of 2) : ZF ⊢ ∀ p x s e t j k,
    prependAssignment(p, x, s) → orderedPair(x, e, t) → successor(j, k) →
    (∀ y, P(e, y) ↔ valueAt(p, j, y)) →
    ∀ y, (packedTail P)(t, y) ↔ valueAt(s, k, y) := by
  pintro p x s e t j k cons pair step agree y
  phave left : (packedTail P)(t, y) ↔ P(e, y)
  · papply (packedTail_iff_of_orderedPair P)[x, e, t, y]
    pexact pair
  phave right : valueAt(s, k, y) ↔ valueAt(p, j, y)
  · papply prependAssignment_valueAt_succ_iff[p, x, s, j, k, y]
    · pexact cons
    · pexact step
  pconstructor
  · pintro value
    papply right
    papply agree[y]
    papply left
    pexact value
  · pintro value
    papply left
    papply agree[y]
    papply right
    pexact value

end FOL.ZF

/-! ## Truth sets for predicates on tuple rows -/

namespace FOL.SetTheory

/-- Extend a matching graph and tuple with the same value. -/
fol_def extendedRowTuple over SetTheory (M : formula of 2) : formula of 2 := fun r t =>
  ∃ s e x, M(s, e) ∧ prependAssignment(s, x, r) ∧ orderedPair(x, e, t)

/-- A numerical formula code with a truth set on length-n assignments computes Q on the
corresponding tuples. The relation M specifies which assignments and tuples correspond. -/
fol_def codedTupleRelation over SetTheory (M Q : formula of 2) : formula of 2 := fun a n =>
  ∃ p u, finiteOrdinal(p) ∧ formulaExtension(a, n, p, u) ∧
    ∀ s t, assignment(a, n, s) → M(s, t) → (s ∈ u ↔ Q(a, t))

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem codedTupleRelation_imp (M P Q : formula of 2) : ZF ⊢ ∀ a n,
    finiteOrdinal(n) → (codedTupleRelation M P)(a, n) → (codedTupleRelation M Q)(a, n) →
    (codedTupleRelation M (packedLevelImp P Q))(a, n) := by
  pintro a n finite left right
  pcases left with ⟨p, u, fp, extP, agreeP⟩
  pcases right with ⟨q, v, fq, extQ, agreeQ⟩
  phave code : ∃ e, finiteOrdinal(e) ∧ impCode(p, q, e)
  · papply exists_impCode[p, q]
    · pexact fp
    · pexact fq
  pcases code with ⟨e, fe, he⟩
  pcases (assignment_separation (fun s => s ∈ u → s ∈ v))[a, n] with ⟨r, truth⟩
  pexists e
  pexists r
  pconstructor
  · pexact fe
  pconstructor
  · papply formulaExtension_imp[a, n, e, r, p, q, u, v]
    · pexact finite
    · pexact he
    · pexact extP
    · pexact extQ
    · pexact truth
  pintro s t row matching
  phave lhs : s ∈ u ↔ P(a, t)
  · papply agreeP[s, t]
    · pexact row
    · pexact matching
  phave rhs : s ∈ v ↔ Q(a, t)
  · papply agreeQ[s, t]
    · pexact row
    · pexact matching
  pconstructor
  · pintro hs hp
    phave entry : assignment(a, n, s) ∧ (s ∈ u → s ∈ v)
    · papply truth[s]
      pexact hs
    pcases entry with ⟨_, implication⟩
    papply rhs
    papply implication
    papply lhs
    pexact hp
  · pintro implication
    papply truth[s]
    pconstructor
    · pexact row
    · pintro hs
      papply rhs
      papply implication
      papply lhs
      pexact hs

/-- Prepending x to the graph and pairing x with the tuple give the two assignments on which the
subformula of a universal quantifier is evaluated. -/
fol_theorem codedTupleRelation_all (M Q : formula of 2) : ZF ⊢ ∀ a n m,
    finiteOrdinal(n) → successor(n, m) → (codedTupleRelation (extendedRowTuple M) Q)(a, m) →
    (codedTupleRelation M (allPackedLevel Q))(a, n) := by
  pintro a n m finite succ body
  pcases body with ⟨p, u, fp, child, agree⟩
  phave code : ∃ e, finiteOrdinal(e) ∧ allCode(p, e)
  · papply exists_allCode[p]
    pexact fp
  pcases code with ⟨e, fe, he⟩
  phave rows : ∃ r, ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧
      ∀ x v, x ∈ a → prependAssignment(s, x, v) → assignment(a, m, v) → v ∈ u)
  · papply (assignment_separation (fun s => ∀ x v, x ∈ a → prependAssignment(s, x, v) →
      assignment(a, m, v) → v ∈ u))[a, n]
  pcases rows with ⟨r, truth⟩
  pexists e
  pexists r
  pconstructor
  · pexact fe
  pconstructor
  · papply formulaExtension_all[a, n, e, r, p, m, u]
    · pexact finite
    · pexact he
    · pexact succ
    · pexact child
    · pexact truth
  pintro s t row matching
  phave extended : ∀ x v f, prependAssignment(s, x, v) → orderedPair(x, t, f) →
      assignment(a, m, v) → (v ∈ u ↔ Q(a, f))
  · pintro x v f cons pair assigned
    papply agree[v, f]
    · pexact assigned
    · pexists s
      pexists t
      pexists x
      pconstructor
      · pexact matching
      pconstructor
      · pexact cons
      · pexact pair
  pconstructor
  · pintro hs x hx f pair
    phave entry : assignment(a, n, s) ∧
        ∀ x v, x ∈ a → prependAssignment(s, x, v) → assignment(a, m, v) → v ∈ u
    · papply truth[s]
      pexact hs
    pcases entry with ⟨_, allRows⟩
    phave existsRow : ∃ v, assignment(a, m, v) ∧ prependAssignment(s, x, v)
    · papply prependAssignment_exists[a, n, m, s, x]
      · pexact finite
      · pexact succ
      · pexact row
      · pexact hx
    pcases existsRow with ⟨v, assigned, cons⟩
    papply extended[x, v, f]
    · pexact cons
    · pexact pair
    · pexact assigned
    · papply allRows[x, v]
      · pexact hx
      · pexact cons
      · pexact assigned
  · pintro allTuples
    papply truth[s]
    pconstructor
    · pexact row
    · pintro x v hx cons assigned
      pcases orderedPair_exists[x, t] with ⟨f, pair⟩
      papply extended[x, v, f]
      · pexact cons
      · pexact pair
      · pexact assigned
      · papply allTuples[x, f]
        · pexact hx
        · pexact pair

/-- Fixing the parameter tail in a coded tuple relation gives the row test required for
Separation. The predicate on extended tuples includes membership in the domain d. -/
fol_theorem section_of_codedTupleRelation (M Q P : formula of 2) : ZF ⊢ ∀ a n p t d,
    M(p, t) → (codedTupleRelation (extendedRowTuple M) Q)(a, n) →
    (∀ x f, x ∈ a → orderedPair(x, t, f) → (Q(a, f) ↔ (x ∈ d ∧ P(d, x)))) →
    ∃ e r, finiteOrdinal(e) ∧ formulaExtension(a, n, e, r) ∧
      ∀ x s, x ∈ a → prependAssignment(p, x, s) → assignment(a, n, s) →
        (s ∈ r ↔ (x ∈ d ∧ P(d, x))) := by
  pintro a n p t d matching coded evaluate
  pcases coded with ⟨e, r, finite, ext, agrees⟩
  pexists e
  pexists r
  pconstructor
  · pexact finite
  pconstructor
  · pexact ext
  pintro x s hx cons row
  pcases orderedPair_exists[x, t] with ⟨f, pair⟩
  phave truth : s ∈ r ↔ Q(a, f)
  · papply agrees[s, f]
    · pexact row
    · pexists p
      pexists t
      pexists x
      pconstructor
      · pexact matching
      pconstructor
      · pexact cons
      · pexact pair
  phave test : Q(a, f) ↔ (x ∈ d ∧ P(d, x))
  · papply evaluate[x, f]
    · pexact hx
    · pexact pair
  pconstructor
  · pintro hs
    papply test
    papply truth
    pexact hs
  · pintro holds
    papply truth
    papply test
    pexact holds

end FOL.ZF

/-! ## Atomic truth sets on finite assignments -/

namespace FOL.ZF

open SetTheory

/-- A truth set for a row predicate also computes any tuple predicate that agrees with it on
matching rows. -/
fol_theorem codedTupleRelation_of_definesRelation (M Q : formula of 2) (P : formula of 1) :
    ZF ⊢ ∀ a n, (definesRelation P)(a, n) →
      (∀ s t, assignment(a, n, s) → M(s, t) → (P(s) ↔ Q(a, t))) →
      (codedTupleRelation M Q)(a, n) := by
  pintro a n coded agreement
  pcases coded with ⟨p, u, finite, extension, truth⟩
  pexists p
  pexists u
  pconstructor
  · pexact finite
  pconstructor
  · pexact extension
  pintro s t row matching
  phave test : P(s) ↔ Q(a, t)
  · papply agreement[s, t]
    · pexact row
    · pexact matching
  pconstructor
  · pintro member
    phave entry : assignment(a, n, s) ∧ P(s)
    · papply truth[s]
      pexact member
    pcases entry with ⟨_, holds⟩
    papply test
    pexact holds
  · pintro holds
    papply truth[s]
    pconstructor
    · pexact row
    · papply test
      pexact holds

/-- The false tuple predicate has a coded truth set at every finite assignment length. -/
fol_theorem codedTupleRelation_false (M : formula of 2) : ZF ⊢ ∀ a n,
    finiteOrdinal(n) → (codedTupleRelation M (fun a t => ⊥))(a, n) := by
  pintro a n finite
  papply (codedTupleRelation_of_definesRelation M (fun a t => ⊥) (fun s => ⊥))[a, n]
  · papply definesRelation_false[a, n]
    pexact finite
  · pintro s t row matching
    pconstructor
    · pintro absurd
      pexact absurd
    · pintro absurd
      pexact absurd

/-- Equality of the tuple values is computed by the coded equality test at indices i and j
when the matching graph gives the same lookups. -/
fol_theorem codedTupleRelation_equal (M U V : formula of 2) : ZF ⊢ ∀ a n i j,
    finiteOrdinal(n) → i ∈ n → j ∈ n →
    (∀ s t x, M(s, t) → (U(t, x) ↔ valueAt(s, i, x))) →
    (∀ s t y, M(s, t) → (V(t, y) ↔ valueAt(s, j, y))) →
    (codedTupleRelation M (packedAtomLevel (equalPackedCoordinates U V)))(a, n) := by
  pintro a n i j finite hi hj readU readV
  papply (codedTupleRelation_of_definesRelation M
    (packedAtomLevel (equalPackedCoordinates U V)) (fun s => equalEntries(s, i, j)))[a, n]
  · papply definesRelation_equal[a, n, i, j]
    · pexact finite
    · pexact hi
    · pexact hj
  · pintro s t row matching
    phave left : ∀ x, U(t, x) ↔ valueAt(s, i, x)
    · pintro x
      papply readU[s, t, x]
      pexact matching
    phave right : ∀ y, V(t, y) ↔ valueAt(s, j, y)
    · pintro y
      papply readV[s, t, y]
      pexact matching
    pconstructor
    · pintro entries
      pcases entries with ⟨x, hx, hy⟩
      pexists x
      pexists x
      pconstructor
      · papply left[x]
        pexact hx
      pconstructor
      · papply right[x]
        pexact hy
      · prefl
    · pintro test
      pcases test with ⟨x, y, hx, hy, equal⟩
      prw [← equal] at hy
      pexists x
      pconstructor
      · papply left[x]
        pexact hx
      · papply right[x]
        pexact hy

/-- Membership between the tuple values is computed by the coded membership test at indices i
and j when the matching graph gives the same lookups. -/
fol_theorem codedTupleRelation_mem (M U V : formula of 2) : ZF ⊢ ∀ a n i j,
    finiteOrdinal(n) → i ∈ n → j ∈ n →
    (∀ s t x, M(s, t) → (U(t, x) ↔ valueAt(s, i, x))) →
    (∀ s t y, M(s, t) → (V(t, y) ↔ valueAt(s, j, y))) →
    (codedTupleRelation M (packedAtomLevel (memPackedCoordinates U V)))(a, n) := by
  pintro a n i j finite hi hj readU readV
  papply (codedTupleRelation_of_definesRelation M
    (packedAtomLevel (memPackedCoordinates U V)) (fun s => memberEntries(s, i, j)))[a, n]
  · papply definesRelation_mem[a, n, i, j]
    · pexact finite
    · pexact hi
    · pexact hj
  · pintro s t row matching
    phave left : ∀ x, U(t, x) ↔ valueAt(s, i, x)
    · pintro x
      papply readU[s, t, x]
      pexact matching
    phave right : ∀ y, V(t, y) ↔ valueAt(s, j, y)
    · pintro y
      papply readV[s, t, y]
      pexact matching
    pconstructor
    · pintro entries
      pcases entries with ⟨x, y, hx, hy, member⟩
      pexists x
      pexists y
      pconstructor
      · papply left[x]
        pexact hx
      pconstructor
      · papply right[y]
        pexact hy
      · pexact member
    · pintro test
      pcases test with ⟨x, y, hx, hy, member⟩
      pexists x
      pexists y
      pconstructor
      · papply left[x]
        pexact hx
      pconstructor
      · papply right[y]
        pexact hy
      · pexact member

end FOL.ZF

/-! ## Finite ordinal numerals and row matching -/

namespace FOL.SetTheory

/-- A numeral successor is the successor of a set satisfying the predecessor formula. -/
fol_def finiteOrdinalNumeralStep over SetTheory (P : formula of 1) : formula of 1 := fun n =>
  ∃ m, P(m) ∧ successor(m, n)

/-- The unary formula for the finite von Neumann ordinal at the given numerical index. -/
fol_def finiteOrdinalNumeral over SetTheory (k : Nat) : formula of 1 :=
  ${primrec (isEmpty (Term.var language 0))
    (fun _ P => finiteOrdinalNumeralStep P (Term.var language 0)) k}

theorem finiteOrdinalNumeral_zero :
    finiteOrdinalNumeral 0 = isEmpty (Term.var language 0) := rfl

theorem finiteOrdinalNumeral_succ : ∀ k,
    finiteOrdinalNumeral (S k) =
      finiteOrdinalNumeralStep (finiteOrdinalNumeral k) (Term.var language 0) := by
  intro k
  rfl

/-- At length zero, the graph is empty and the tuple has an arbitrary tail. -/
fol_def emptyRowTuple over SetTheory : formula of 2 := fun s t => isEmpty(s)

/-- A graph and a tuple formed by the same sequence of extensions. -/
fol_def rowTuple over SetTheory (k : Nat) : formula of 2 :=
  ${primrec (emptyRowTuple (Term.var language 1) (Term.var language 0))
    (fun _ M => extendedRowTuple M (Term.var language 1) (Term.var language 0)) k}

theorem rowTuple_zero :
    rowTuple 0 = emptyRowTuple (Term.var language 1) (Term.var language 0) := rfl

theorem rowTuple_succ : ∀ k,
    rowTuple (S k) = extendedRowTuple (rowTuple k) (Term.var language 1) (Term.var language 0) := by
  intro k
  rfl

namespace OrdinalNumerals

open Formula PackedCoordinates

def memberVar (i j : Nat) : Nat := rel language 0 (pair (Term.var language i) (Term.var language j))

theorem bound_memberVar : ∀ i j k, i < k → j < k → bound language (memberVar i j) ≤ k := by
  intro i j k hi hj
  rw [memberVar, bound_rel language 0 _ isRelation_mem, mem_arity,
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
  induction k with
  | zero =>
    rw [finiteOrdinalNumeral_zero, isEmpty, Term.shift_var language 1 0]
    change bound language (all (neg (memberVar 0 1))) ≤ 1
    rw [bound_all language, bound_neg]
    change pred (bound language (memberVar 0 1)) - 1 = 0
    rw [← pred_sub, ← sub_succ]
    exact bound_memberVar 0 1 2 rfl rfl
  | succ k ih =>
    rw [finiteOrdinalNumeral_succ k, finiteOrdinalNumeralStep, Term.shift_var language 1 0]
    rw [subst_consSubst_var_zero (shiftSubst language 1) (finiteOrdinalNumeral k) ih]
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
  induction k with
  | zero =>
    rw [rowTuple_zero]
    exact RowBounds.bound_emptyRowTuple
  | succ k ih =>
    rw [rowTuple_succ k]
    exact RowBounds.bound_extendedRowTuple (rowTuple k) ih

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

/-- There is an empty set, and every empty set is a finite ordinal. -/
fol_theorem finiteOrdinalNumeral_zero_exists : ZF ⊢ ∃ n, isEmpty(n) ∧ finiteOrdinal(n) := by
  pcases ZF.emptySet with ⟨n, empty⟩
  pexists n
  pconstructor
  · pexact empty
  · papply finiteOrdinal_empty[n]
    pexact empty

/-- A predecessor witness that is a finite ordinal gives a successor witness. -/
fol_theorem finiteOrdinalNumeralStep_exists (P : formula of 1) : ZF ⊢
    (∃ m, P(m) ∧ finiteOrdinal(m)) →
    ∃ n, (finiteOrdinalNumeralStep P)(n) ∧ finiteOrdinal(n) := by
  pintro previous
  pcases previous with ⟨m, hm, finite⟩
  pcases successor_exists[m] with ⟨n, succ⟩
  pexists n
  pconstructor
  · pexists m
    pconstructor
    · pexact hm
    · pexact succ
  · papply finiteOrdinal_successor[m, n]
    · pexact finite
    · pexact succ

/-- If the predecessor formula identifies a unique set, its successor formula does too. -/
fol_theorem finiteOrdinalNumeralStep_unique (P : formula of 1) : ZF ⊢
    (∀ m l, P(m) → P(l) → m = l) →
    ∀ n k, (finiteOrdinalNumeralStep P)(n) → (finiteOrdinalNumeralStep P)(k) → n = k := by
  pintro unique n k left right
  pcases left with ⟨m, hm, succN⟩
  pcases right with ⟨l, hl, succK⟩
  phave same : l = m
  · papply unique[l, m]
    · pexact hl
    · pexact hm
  prw [same] at succK
  papply successor_unique[m, n, k]
  · pexact succN
  · pexact succK

/-- The empty graph matches every tail before the first entry is prepended. -/
fol_theorem emptyRowTuple_of_empty : ZF ⊢ ∀ s t, isEmpty(s) → emptyRowTuple(s, t) := by
  pintro s t empty
  pexact empty

/-- There is an empty assignment over every domain, and it matches any tuple tail. -/
fol_theorem emptyRowTuple_assignment : ZF ⊢ ∀ a t,
    ∃ z, isEmpty(z) ∧ assignment(a, z, z) ∧ emptyRowTuple(z, t) := by
  pintro a t
  pcases ZF.emptySet with ⟨z, empty⟩
  pexists z
  pconstructor
  · pexact empty
  pconstructor
  · papply assignment_empty[a, z]
    pexact empty
  · papply emptyRowTuple_of_empty[z, t]
    pexact empty

/-- A new element of the domain extends a matching row and tuple with the same head. -/
fol_theorem extendedRowTuple_assignment (M : formula of 2) : ZF ⊢ ∀ a n m s t x,
    finiteOrdinal(n) → successor(n, m) → assignment(a, n, s) → M(s, t) → x ∈ a →
    ∃ r u, assignment(a, m, r) ∧ (extendedRowTuple M)(r, u) ∧
      prependAssignment(s, x, r) ∧ orderedPair(x, t, u) := by
  pintro a n m s t x finite next assigned matchTail member
  phave graph : ∃ r, assignment(a, m, r) ∧ prependAssignment(s, x, r)
  · papply prependAssignment_exists[a, n, m, s, x]
    · pexact finite
    · pexact next
    · pexact assigned
    · pexact member
  pcases graph with ⟨r, row, cons⟩
  pcases orderedPair_exists[x, t] with ⟨u, pair⟩
  pexists r
  pexists u
  pconstructor
  · pexact row
  pconstructor
  · pexists s
    pexists t
    pexists x
    pconstructor
    · pexact matchTail
    pconstructor
    · pexact cons
    · pexact pair
  pconstructor
  · pexact cons
  · pexact pair

/-- Extending matched rows reads the new head at an empty index in both representations. -/
fol_theorem extendedRowTuple_agrees_at_zero (M : formula of 2) : ZF ⊢ ∀ s t z,
    (extendedRowTuple M)(s, t) → isEmpty(z) →
    ∀ y, (packedCoordinate 0)(t, y) ↔ valueAt(s, z, y) := by
  pintro s t z matched empty
  pcases matched with ⟨p, e, x, _, cons, pair⟩
  papply packedCoordinate_agrees_at_zero[p, x, s, e, t, z]
  · pexact cons
  · pexact pair
  · pexact empty

/-- After prepending, the two representations agree at the successor of a matching index. -/
fol_theorem extendedRowTuple_agrees_at_succ (M P : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ s t j, M(s, t) → N(j) → ∀ y, P(t, y) ↔ valueAt(s, j, y)) →
    ∀ s t k, (extendedRowTuple M)(s, t) → (finiteOrdinalNumeralStep N)(k) →
    ∀ y, (packedTail P)(t, y) ↔ valueAt(s, k, y) := by
  pintro agree s t k matched numeral
  pcases matched with ⟨p, e, x, previous, cons, pair⟩
  pcases numeral with ⟨j, hj, succ⟩
  papply (packedTail_agrees_at_succ P)[p, x, s, e, t, j, k]
  · pexact cons
  · pexact pair
  · pexact succ
  · papply agree[p, e, j]
    · pexact previous
    · pexact hj

/-- The successor formula preserves the property of being a finite ordinal. -/
fol_theorem finiteOrdinalNumeralStep_finite (P : formula of 1) : ZF ⊢
    (∀ m, P(m) → finiteOrdinal(m)) →
    ∀ n, (finiteOrdinalNumeralStep P)(n) → finiteOrdinal(n) := by
  pintro predecessor n hn
  pcases hn with ⟨m, hm, successor⟩
  papply finiteOrdinal_successor[m, n]
  · papply predecessor[m]
    pexact hm
  · pexact successor

namespace OrdinalNumerals

open Formula SetTheory.OrdinalNumerals

def existsClaim (P : Nat) : Nat := ex (conj P (finiteOrdinal (Term.var language 0)))

def stepRule (P : Nat) : Nat :=
  let v := Term.var language;
  let left := subst (consSubst (v 0) (shiftSubst language 1)) language P;
  let pred := subst (consSubst (v 0) (shiftSubst language 2)) language P;
  imp (existsClaim left) (existsClaim (finiteOrdinalNumeralStep pred (v 0)))

theorem stepRule_provable : ∀ P, Provable language isAxiom (stepRule P) := by
  intro P
  exact finiteOrdinalNumeralStep_exists P

def finiteClaim (P : Nat) : Nat := all (imp P (finiteOrdinal (Term.var language 0)))

def finiteStepRule (P : Nat) : Nat :=
  let v := Term.var language;
  let left := subst (consSubst (v 0) (shiftSubst language 1)) language P;
  let pred := subst (consSubst (v 0) (shiftSubst language 2)) language P;
  imp (finiteClaim left) (finiteClaim (finiteOrdinalNumeralStep pred (v 0)))

theorem finiteStepRule_provable : ∀ P, Provable language isAxiom (finiteStepRule P) := by
  intro P
  exact finiteOrdinalNumeralStep_finite P

theorem finiteStepRule_eq : ∀ k, finiteStepRule (finiteOrdinalNumeral k) =
    imp (finiteClaim (finiteOrdinalNumeral k)) (finiteClaim (finiteOrdinalNumeral (S k))) := by
  intro k
  let P := finiteOrdinalNumeral k
  have bound := bound_finiteOrdinalNumeral k
  rw [finiteStepRule, subst_consSubst_var_zero (shiftSubst language 1) P bound,
    subst_consSubst_var_zero (shiftSubst language 2) P bound, finiteOrdinalNumeral_succ k]

extract_scoped_witness stepRule_provable finiteOrdinalNumeral_zero_exists
  finiteStepRule_provable finiteOrdinal_empty

theorem stepRule_eq : ∀ k, stepRule (finiteOrdinalNumeral k) =
    imp (existsClaim (finiteOrdinalNumeral k)) (existsClaim (finiteOrdinalNumeral (S k))) := by
  intro k
  let P := finiteOrdinalNumeral k
  have bound := bound_finiteOrdinalNumeral k
  rw [stepRule, subst_consSubst_var_zero (shiftSubst language 1) P bound,
    subst_consSubst_var_zero (shiftSubst language 2) P bound, finiteOrdinalNumeral_succ k]

theorem existsClaim_zero : existsClaim (finiteOrdinalNumeral 0) =
    ex (conj (isEmpty (Term.var language 0)) (finiteOrdinal (Term.var language 0))) := by
  rw [existsClaim, finiteOrdinalNumeral_zero]

end OrdinalNumerals

open OrdinalNumerals Formula

/-- Every numeral formula has a ZF derivation of a finite ordinal satisfying it. -/
theorem finiteOrdinalNumeral_exists : ∀ k,
    Provable language isAxiom (existsClaim (finiteOrdinalNumeral k)) := by
  obtain_witness
    rule, checkedRule from stepRule_provable
    base, checkedBase from finiteOrdinalNumeral_zero_exists
  let proof := primrec base (fun k p =>
    Proof.mp (existsClaim (finiteOrdinalNumeral (S k))) (rule (finiteOrdinalNumeral k)) p)
  have checked : ∀ k, IsProofOf language isAxiom
      (existsClaim (finiteOrdinalNumeral k)) (proof k) := by
    intro k
    induction k with
    | zero =>
      rw [existsClaim_zero]
      exact checkedBase
    | succ k ih =>
      have step := checkedRule (finiteOrdinalNumeral k)
      rw [stepRule_eq k] at step
      exact IsProofOf.mp language isAxiom (existsClaim (finiteOrdinalNumeral k))
        (existsClaim (finiteOrdinalNumeral (S k))) _ _ step ih
  intro k
  exact (proof k, checked k)

/-- ZF proves that every set satisfying a numeral formula is a finite ordinal. -/
theorem finiteOrdinalNumeral_finite : ∀ k,
    Provable language isAxiom (finiteClaim (finiteOrdinalNumeral k)) := by
  obtain_witness
    rule, checkedRule from finiteStepRule_provable
    base, checkedBase from finiteOrdinal_empty
  let proof := primrec base (fun k p =>
    Proof.mp (finiteClaim (finiteOrdinalNumeral (S k))) (rule (finiteOrdinalNumeral k)) p)
  have checked : ∀ k, IsProofOf language isAxiom
      (finiteClaim (finiteOrdinalNumeral k)) (proof k) := by
    intro k
    induction k with
    | zero =>
      rw [finiteClaim, finiteOrdinalNumeral_zero]
      exact checkedBase
    | succ k ih =>
      have step := checkedRule (finiteOrdinalNumeral k)
      rw [finiteStepRule_eq k] at step
      exact IsProofOf.mp language isAxiom (finiteClaim (finiteOrdinalNumeral k))
        (finiteClaim (finiteOrdinalNumeral (S k))) _ _ step ih
  intro k
  exact (proof k, checked k)

end FOL.ZF

/-! ## Indexed coordinate lookup on matching rows -/

namespace FOL.SetTheory

/-- Agreement between the graph and tuple lookups at position i in a matching row of length k. -/
fol_def rowLookup over SetTheory (k i : Nat) : formula :=
  ∀ s t j, (rowTuple k)(s, t) → (finiteOrdinalNumeral i)(j) →
    ∀ y, (packedCoordinate i)(t, y) ↔ valueAt(s, j, y)

namespace IndexedRows

open Formula PackedCoordinates OrdinalNumerals

def unarySlot (d P : Nat) : Nat :=
  subst (consSubst (Term.var language 0) (shiftSubst language d)) language P

def binarySlots (d i j P : Nat) : Nat :=
  subst (consSubst (Term.var language j)
    (consSubst (Term.var language i) (shiftSubst language d))) language P

def lookupAgreement (M N P : Nat) : Nat :=
  let v := Term.var language;
  let V := valueAt (v 3) (v 1) (v 0);
  all (all (all (imp M (imp N (all (conj (imp P V) (imp V P)))))))

def baseRule (M : Nat) : Nat :=
  let v := Term.var language;
  lookupAgreement (extendedRowTuple (binarySlots 5 1 0 M) (v 2) (v 1))
    (isEmpty (v 0)) (binarySlots 0 2 0 (packedCoordinate 0))

def stepRule (M P N : Nat) : Nat :=
  let v := Term.var language;
  let old := lookupAgreement (binarySlots 3 2 1 M) (unarySlot 3 N) (binarySlots 4 2 0 P);
  let new := lookupAgreement (extendedRowTuple (binarySlots 5 1 0 M) (v 2) (v 1))
    (finiteOrdinalNumeralStep (unarySlot 4 N) (v 0))
    (packedTail (binarySlots 6 1 0 P) (v 2) (v 0));
  imp old new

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

theorem indexedRowBase_provable : ∀ M, Provable language isAxiom (baseRule M) := by
  intro M
  exact extendedRowTuple_agrees_at_zero M

theorem indexedRowStep_provable : ∀ M P N, Provable language isAxiom (stepRule M P N) := by
  intro M P N
  exact extendedRowTuple_agrees_at_succ M P N

extract_scoped_witness indexedRowBase_provable indexedRowStep_provable

/-- ZF proves lookup agreement when the numerical coordinate is below the row length. -/
theorem rowTuple_lookup : ∀ k i, i < k → Provable language isAxiom (rowLookup k i) := by
  obtain_witness
    base, checkedBase from indexedRowBase_provable
    step, checkedStep from indexedRowStep_provable
  have offset : ∀ d i, Provable language isAxiom (rowLookup (S (d + i)) i) := by
    intro d
    let proof := primrec (base (rowTuple d)) (fun i p =>
      let k := S (d + i);
      Proof.mp (rowLookup (S k) (S i))
        (step (rowTuple k) (packedCoordinate i) (finiteOrdinalNumeral i)) p)
    have checked : ∀ i, IsProofOf language isAxiom (rowLookup (S (d + i)) i) (proof i) := by
      intro i
      induction i with
      | zero =>
        rw [add_zero d]
        have result := checkedBase (rowTuple d)
        rw [baseRule_eq d] at result
        exact result
      | succ i ih =>
        let k := S (d + i)
        have rule := checkedStep (rowTuple k) (packedCoordinate i) (finiteOrdinalNumeral i)
        rw [stepRule_eq k i] at rule
        rw [add_succ d i]
        exact IsProofOf.mp language isAxiom (rowLookup k i) (rowLookup (S k) (S i)) _ _ rule ih
    intro i
    exact (proof i, checked i)
  intro k i less
  let d := k - S i
  have sum : S (d + i) = k := by
    rw [← add_succ d i]
    exact sub_add_cancel_of_le k (S i) less
  have result := offset d i
  rw [sum] at result
  exact result

end FOL.ZF

/-! ## Membership order of finite ordinal numerals -/

namespace FOL.SetTheory

/-- The formula comparing the sets that satisfy the two numeral formulas. -/
fol_def numeralMem over SetTheory (i k : Nat) : formula :=
  ∀ j n, (finiteOrdinalNumeral i)(j) → (finiteOrdinalNumeral k)(n) → j ∈ n

namespace NumeralOrder

open Formula IndexedRows OrdinalNumerals

def firstSlot (d P : Nat) : Nat :=
  subst (consSubst (Term.var language 1) (shiftSubst language d)) language P

def membershipClaim (A B : Nat) : Nat :=
  all (all (imp A (imp B (memberVar 1 0))))

def baseConclusion (P : Nat) : Nat :=
  let v := Term.var language;
  membershipClaim (isEmpty (v 1)) (finiteOrdinalNumeralStep (unarySlot 3 P) (v 0))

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
    isEmpty (Term.var language 1) := by
  let v := Term.var language
  let f := consSubst (v 1) (shiftSubst language 0)
  rw [firstSlot, finiteOrdinalNumeral_zero, isEmpty.subst f (v 0), Term.subst_var f language 0]
  exact eq_congr (fun t => isEmpty t) (consSubst_zero (v 1) (shiftSubst language 0))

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
    (∀ m, P(m) → finiteOrdinal(m)) →
    ∀ j n, isEmpty(j) → (finiteOrdinalNumeralStep P)(n) → j ∈ n := by
  pintro finite j n empty larger
  pcases larger with ⟨m, hm, next⟩
  phave fm : finiteOrdinal(m)
  · papply finite[m]
    pexact hm
  pcases fm with ⟨om, _⟩
  phave cases : j = m ∨ j ∈ m
  · papply ordinal_eq_or_mem_of_subset[j, m]
    · papply ordinal_empty[j]
      pexact empty
    · pexact om
    · pintro x hx
      pexfalso
      papply empty[x]
      pexact hx
  papply next[j]
  pcases cases with equal | member
  · pright
    pexact equal
  · pleft
    pexact member

fol_theorem numeralMem_step (P N : formula of 1) : ZF ⊢
    (∀ m, N(m) → finiteOrdinal(m)) →
    (∀ j n, P(j) → N(n) → j ∈ n) →
    ∀ j n, (finiteOrdinalNumeralStep P)(j) → (finiteOrdinalNumeralStep N)(n) → j ∈ n := by
  pintro finite below j n smaller larger
  pcases smaller with ⟨i, hi, stepI⟩
  pcases larger with ⟨k, hk, stepK⟩
  phave fk : finiteOrdinal(k)
  · papply finite[k]
    pexact hk
  pcases fk with ⟨ok, _⟩
  papply stepK[j]
  papply successor_mem_or_eq_of_mem[i, k, j]
  · pexact ok
  · pexact stepI
  · papply below[i, k]
    · pexact hi
    · pexact hk

def numeralMemBaseRule (N : Nat) : Nat :=
  imp (finiteClaim (unarySlot 1 N)) (baseConclusion N)

def numeralMemStepRule (P N : Nat) : Nat :=
  imp (finiteClaim (unarySlot 1 N)) (imp (stepAntecedent P N) (stepConclusion P N))

theorem numeralMemBaseRule_provable : ∀ N, Provable language isAxiom (numeralMemBaseRule N) := by
  intro N
  exact numeralMem_base N

theorem numeralMemStepRule_provable : ∀ P N,
    Provable language isAxiom (numeralMemStepRule P N) := by
  intro P N
  exact numeralMem_step P N

extract_scoped_witness numeralMemBaseRule_provable numeralMemStepRule_provable
  finiteOrdinalNumeral_finite

/-- ZF proves membership of the numeral for i in the numeral for k whenever i < k. -/
theorem finiteOrdinalNumeral_mem : ∀ k i,
    i < k → Provable language isAxiom (numeralMem i k) := by
  obtain_witness
    base, checkedBase from numeralMemBaseRule_provable
    step, checkedStep from numeralMemStepRule_provable
    finite, checkedFinite from finiteOrdinalNumeral_finite
  have offset : ∀ d i, Provable language isAxiom (numeralMem i (S (d + i))) := by
    intro d
    let baseProof := Proof.mp (numeralMem 0 (S d)) (base (finiteOrdinalNumeral d)) (finite d)
    let proof := primrec baseProof (fun i p =>
      let k := S (d + i);
      let A := numeralMem (S i) (S k);
      let rule := step (finiteOrdinalNumeral i) (finiteOrdinalNumeral k);
      Proof.mp A (Proof.mp (imp (numeralMem i k) A) rule (finite k)) p)
    have checked : ∀ i, IsProofOf language isAxiom (numeralMem i (S (d + i))) (proof i) := by
      intro i
      induction i with
      | zero =>
        rw [add_zero d]
        have rule := checkedBase (finiteOrdinalNumeral d)
        rw [numeralMemBaseRule,
          unarySlot_eq 1 (finiteOrdinalNumeral d) (bound_finiteOrdinalNumeral d),
          baseConclusion_eq d] at rule
        exact IsProofOf.mp language isAxiom (finiteClaim (finiteOrdinalNumeral d))
          (numeralMem 0 (S d)) _ _ rule (checkedFinite d)
      | succ i ih =>
        let k := S (d + i)
        let A := numeralMem (S i) (S k)
        have rule := checkedStep (finiteOrdinalNumeral i) (finiteOrdinalNumeral k)
        rw [numeralMemStepRule,
          unarySlot_eq 1 (finiteOrdinalNumeral k) (bound_finiteOrdinalNumeral k),
          stepAntecedent_eq i k, stepConclusion_eq i k] at rule
        have middle := IsProofOf.mp language isAxiom (finiteClaim (finiteOrdinalNumeral k))
          (imp (numeralMem i k) A) _ _ rule (checkedFinite k)
        rw [add_succ d i]
        exact IsProofOf.mp language isAxiom (numeralMem i k) A _ _ middle ih
    intro i
    exact (proof i, checked i)
  intro k i less
  let d := k - S i
  have sum : S (d + i) = k := by
    rw [← add_succ d i]
    exact sub_add_cancel_of_le k (S i) less
  have result := offset d i
  rw [sum] at result
  exact result

end FOL.ZF

/-! ## Coded atomic predicates on indexed rows -/

namespace FOL.SetTheory

open Formula

/-- The truth-set assertion at the length specified by the numeral formula N. -/
def indexedRowsClaim (M Q N : Nat) : Nat :=
  all (all (imp N (codedTupleRelation M Q (Term.var language 1) (Term.var language 0))))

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

def indexedAtomRule (T : Nat → Nat → Nat) (M U V N I J : Nat) : Nat :=
  imp (ZF.OrdinalNumerals.finiteClaim (unarySlot 1 N))
    (imp (ZF.OrdinalNumerals.existsClaim (unarySlot 1 I))
      (imp (ZF.OrdinalNumerals.existsClaim (unarySlot 1 J))
        (imp (stepAntecedent I N)
          (imp (stepAntecedent J N)
            (imp (lookupPremise M I U)
              (imp (lookupPremise M J V)
                (indexedRowsClaim (binarySlots 4 1 0 M) (packedTest T U V)
                  (unarySlot 2 N))))))))

def equalTest : Nat → Nat → Nat := fun U V =>
  equalPackedCoordinates U V (Term.var language 0)

def memTest : Nat → Nat → Nat := fun U V =>
  memPackedCoordinates U V (Term.var language 0)

end AtomicRows

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem indexedRows_equal_rule (M U V : formula of 2) (N I J : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal(n)) →
    (∃ i, I(i) ∧ finiteOrdinal(i)) →
    (∃ j, J(j) ∧ finiteOrdinal(j)) →
    (∀ i n, I(i) → N(n) → i ∈ n) →
    (∀ j n, J(j) → N(n) → j ∈ n) →
    (∀ s t i, M(s, t) → I(i) → ∀ x, U(t, x) ↔ valueAt(s, i, x)) →
    (∀ s t j, M(s, t) → J(j) → ∀ y, V(t, y) ↔ valueAt(s, j, y)) →
    ∀ a n, N(n) → (codedTupleRelation M (packedAtomLevel (equalPackedCoordinates U V)))(a, n) :=
  by
  pintro finite existsI existsJ belowI belowJ lookupI lookupJ a n hn
  pcases existsI with ⟨i, hi, _⟩
  pcases existsJ with ⟨j, hj, _⟩
  papply (codedTupleRelation_equal M U V)[a, n, i, j]
  · papply finite[n]
    pexact hn
  · papply belowI[i, n]
    · pexact hi
    · pexact hn
  · papply belowJ[j, n]
    · pexact hj
    · pexact hn
  · pintro s t x mt
    phave atI : ∀ y, U(t, y) ↔ valueAt(s, i, y)
    · papply lookupI[s, t, i]
      · pexact mt
      · pexact hi
    pexact atI[x]
  · pintro s t y mt
    phave atJ : ∀ x, V(t, x) ↔ valueAt(s, j, x)
    · papply lookupJ[s, t, j]
      · pexact mt
      · pexact hj
    pexact atJ[y]

fol_theorem indexedRows_mem_rule (M U V : formula of 2) (N I J : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal(n)) →
    (∃ i, I(i) ∧ finiteOrdinal(i)) →
    (∃ j, J(j) ∧ finiteOrdinal(j)) →
    (∀ i n, I(i) → N(n) → i ∈ n) →
    (∀ j n, J(j) → N(n) → j ∈ n) →
    (∀ s t i, M(s, t) → I(i) → ∀ x, U(t, x) ↔ valueAt(s, i, x)) →
    (∀ s t j, M(s, t) → J(j) → ∀ y, V(t, y) ↔ valueAt(s, j, y)) →
    ∀ a n, N(n) → (codedTupleRelation M (packedAtomLevel (memPackedCoordinates U V)))(a, n) :=
  by
  pintro finite existsI existsJ belowI belowJ lookupI lookupJ a n hn
  pcases existsI with ⟨i, hi, _⟩
  pcases existsJ with ⟨j, hj, _⟩
  papply (codedTupleRelation_mem M U V)[a, n, i, j]
  · papply finite[n]
    pexact hn
  · papply belowI[i, n]
    · pexact hi
    · pexact hn
  · papply belowJ[j, n]
    · pexact hj
    · pexact hn
  · pintro s t x mt
    phave atI : ∀ y, U(t, y) ↔ valueAt(s, i, y)
    · papply lookupI[s, t, i]
      · pexact mt
      · pexact hi
    pexact atI[x]
  · pintro s t y mt
    phave atJ : ∀ x, V(t, x) ↔ valueAt(s, j, x)
    · papply lookupJ[s, t, j]
      · pexact mt
      · pexact hj
    pexact atJ[y]

fol_theorem indexedRows_false_rule (M : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ n, N(n) → finiteOrdinal(n)) →
    ∀ a n, N(n) → (codedTupleRelation M (fun a t => ⊥))(a, n) := by
  pintro finite a n hn
  papply (codedTupleRelation_false M)[a, n]
  papply finite[n]
  pexact hn

open Formula SetTheory.AtomicRows SetTheory.IndexedRows SetTheory.NumeralOrder OrdinalNumerals

theorem indexedAtomRule_equal : ∀ M U V N I J,
    Provable language isAxiom (indexedAtomRule equalTest M U V N I J) := by
  intro M U V N I J
  exact indexedRows_equal_rule M U V N I J

theorem indexedAtomRule_mem : ∀ M U V N I J,
    Provable language isAxiom (indexedAtomRule memTest M U V N I J) := by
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
  imp (finiteClaim N) (imp (existsClaim I) (imp (existsClaim J)
    (imp (numeralMem i k) (imp (numeralMem j k)
      (imp (rowLookup k i) (imp (rowLookup k j) (indexedRowsClaim M Q N)))))))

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
  rw [indexedAtomRule, unarySlot_eq 1 N (bound_finiteOrdinalNumeral k),
    unarySlot_eq 1 I (bound_finiteOrdinalNumeral i),
    unarySlot_eq 1 J (bound_finiteOrdinalNumeral j), stepAntecedent_eq i k,
    stepAntecedent_eq j k, lookupPremise_eq k i, lookupPremise_eq k j,
    binarySlots_id 4 M (bound_rowTuple k), packedTest,
    binarySlots_id 7 U (bound_packedCoordinate i), binarySlots_id 7 V (bound_packedCoordinate j),
    unarySlot_eq 2 N (bound_finiteOrdinalNumeral k), indexedAtomPremises]

theorem indexedAtomRule_apply (T : Nat → Nat → Nat) : ∀ k i j, i < k → j < k →
    Provable language isAxiom (indexedAtomRule T (rowTuple k) (packedCoordinate i)
      (packedCoordinate j) (finiteOrdinalNumeral k) (finiteOrdinalNumeral i)
      (finiteOrdinalNumeral j)) →
    Provable language isAxiom (indexedRowsClaim (rowTuple k)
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
  have p1 := Provable.mp language isAxiom F _ derivation (finiteOrdinalNumeral_finite k)
  have p2 := Provable.mp language isAxiom E1 _ p1 (finiteOrdinalNumeral_exists i)
  have p3 := Provable.mp language isAxiom E2 _ p2 (finiteOrdinalNumeral_exists j)
  have p4 := Provable.mp language isAxiom O1 _ p3 (finiteOrdinalNumeral_mem k i hi)
  have p5 := Provable.mp language isAxiom O2 _ p4 (finiteOrdinalNumeral_mem k j hj)
  have p6 := Provable.mp language isAxiom L1 (imp L2 result) p5 (rowTuple_lookup k i hi)
  exact Provable.mp language isAxiom L2 result p6 (rowTuple_lookup k j hj)

theorem indexedFalseRule : ∀ M N, Provable language isAxiom
    (imp (finiteClaim (unarySlot 1 N))
      (indexedRowsClaim (binarySlots 4 1 0 M) falsum (unarySlot 2 N))) := by
  intro M N
  exact indexedRows_false_rule M N

/-- The false tuple predicate has a coded truth set at every indexed row length. -/
theorem indexedRows_false : ∀ k, Provable language isAxiom (indexedRowsClaim (rowTuple k)
    (packedAtomLevel falsum (Term.var language 1) (Term.var language 0))
    (finiteOrdinalNumeral k)) := by
  intro k
  let M := rowTuple k
  let N := finiteOrdinalNumeral k
  have rule := indexedFalseRule M N
  have finite := bound_finiteOrdinalNumeral k
  rw [unarySlot_eq 1 N finite, unarySlot_eq 2 N finite, binarySlots_id 4 M (bound_rowTuple k)]
    at rule
  rw [packedAtomLevel, subst_falsum (consSubst (Term.var language 0) (shiftSubst language 0))]
  exact Provable.mp language isAxiom (finiteClaim N) (indexedRowsClaim M falsum N)
    rule (finiteOrdinalNumeral_finite k)

/-- Equality of two coordinates below k has a coded truth set for matching rows of length k. -/
theorem indexedRows_equal : ∀ k i j, i < k → j < k →
    Provable language isAxiom (indexedRowsClaim (rowTuple k)
      (packedAtomLevel (equalPacked i j) (Term.var language 1) (Term.var language 0))
      (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [equalPacked_eq i j]
  exact indexedAtomRule_apply equalTest k i j hi hj
    (indexedAtomRule_equal (rowTuple k) (packedCoordinate i) (packedCoordinate j)
      (finiteOrdinalNumeral k) (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))

/-- Membership between coordinates below k has a coded truth set for matching rows of length k. -/
theorem indexedRows_mem : ∀ k i j, i < k → j < k →
    Provable language isAxiom (indexedRowsClaim (rowTuple k)
      (packedAtomLevel (memPacked i j) (Term.var language 1) (Term.var language 0))
      (finiteOrdinalNumeral k)) := by
  intro k i j hi hj
  rw [memPacked_eq i j]
  exact indexedAtomRule_apply memTest k i j hi hj
    (indexedAtomRule_mem (rowTuple k) (packedCoordinate i) (packedCoordinate j)
      (finiteOrdinalNumeral k) (finiteOrdinalNumeral i) (finiteOrdinalNumeral j))

end FOL.ZF

/-! ## Constructing assignment rows for packed tuples -/

namespace FOL.SetTheory

/-- A tuple with its deepest required coordinate defined has a matching graph assignment. -/
fol_def rowExistence over SetTheory (k : Nat) : formula :=
  ∀ a n t, transitive(a) → t ∈ a → (finiteOrdinalNumeral (S k))(n) →
    (∃ x, (packedCoordinate k)(t, x)) →
    ∃ r, assignment(a, n, r) ∧ (rowTuple (S k))(r, t)

/-- The empty matching condition does not require a coordinate or a transitive domain. -/
fol_def rowExistenceZero over SetTheory : formula :=
  ∀ a n t, (finiteOrdinalNumeral 0)(n) →
    ∃ r, assignment(a, n, r) ∧ (rowTuple 0)(r, t)

namespace RowExistence

open Formula IndexedRows NumeralOrder OrdinalNumerals

def assignmentResult (M : Nat) : Nat :=
  let v := Term.var language;
  ex (conj (assignment (v 3) (v 2) (v 0)) M)

def existsCode (M N P : Nat) : Nat :=
  let v := Term.var language;
  all (all (all (imp (transitive (v 2)) (imp (memberVar 0 2)
    (imp N (imp (ex P) (assignmentResult M)))))))

def baseZero : Nat :=
  let v := Term.var language;
  all (all (all (imp (isEmpty (v 1)) (assignmentResult (emptyRowTuple (v 0) (v 1))))))

def baseOne : Nat :=
  let v := Term.var language;
  existsCode (extendedRowTuple (emptyRowTuple (v 1) (v 0)) (v 0) (v 1))
    (finiteOrdinalNumeralStep (isEmpty (v 0)) (v 1)) (packedHead (v 1) (v 0))

def stepCode (M P N : Nat) : Nat :=
  let v := Term.var language;
  let previous := existsCode (binarySlots 4 0 1 M) (firstSlot 3 N) (binarySlots 4 1 0 P);
  let next := existsCode (extendedRowTuple (binarySlots 6 1 0 M) (v 0) (v 1))
    (finiteOrdinalNumeralStep (unarySlot 4 N) (v 1))
    (packedTail (binarySlots 6 1 0 P) (v 1) (v 0));
  imp (ZF.OrdinalNumerals.finiteClaim (unarySlot 1 N)) (imp previous next)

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
    unarySlot_eq 1 N hn, unarySlot_eq 4 N hn,
    firstSlot_eq 3 0 N hn, firstSlot_succ (S k),
    binarySlots_eq 4 0 0 1 M hm, binarySlots_id 4 P hp,
    binarySlots_id 6 M hm, binarySlots_id 6 P hp,
    rowTuple_reversed_succ (S k),
    packedCoordinate_succ k]

end RowExistence

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem rowExistence_zero_rule : ZF ⊢ ∀ a n t, isEmpty(n) →
    ∃ r, assignment(a, n, r) ∧ emptyRowTuple(r, t) := by
  pintro a n t empty
  pexists n
  pconstructor
  · papply assignment_empty[a, n]
    pexact empty
  · papply emptyRowTuple_of_empty[n, t]
    pexact empty

/-- A transitive set containing a Kuratowski pair contains both coordinates. -/
fol_theorem orderedPair_coordinates_mem_transitive : ZF ⊢ ∀ a t x e,
    transitive(a) → t ∈ a → orderedPair(x, e, t) → x ∈ a ∧ e ∈ a := by
  pintro a t x e trans member pair
  phave entries : ∀ z, (z = x ∨ z = e) → z ∈ a
  · pintro z coord
    phave chain : ∃ w, w ∈ t ∧ z ∈ w
    · papply orderedPair_mem_iff[x, e, t, z]
      · pexact pair
      · pexact coord
    pcases chain with ⟨w, wt, zw⟩
    papply trans[w, z]
    · papply trans[t, w]
      · pexact member
      · pexact wt
    · pexact zw
  pconstructor
  · papply entries[x]
    pleft
    prefl
  · papply entries[e]
    pright
    prefl

fol_theorem rowExistence_one_rule : ZF ⊢ ∀ a n t, transitive(a) → t ∈ a →
    (finiteOrdinalNumeralStep (fun m => isEmpty(m)))(n) →
    (∃ x, packedHead(t, x)) →
    ∃ r, assignment(a, n, r) ∧ (extendedRowTuple emptyRowTuple)(r, t) := by
  pintro a n t trans member numeral defined
  pcases numeral with ⟨m, empty, next⟩
  pcases defined with ⟨x, e, pair⟩
  phave entries : x ∈ a ∧ e ∈ a
  · papply orderedPair_coordinates_mem_transitive[a, t, x, e]
    · pexact trans
    · pexact member
    · pexact pair
  pcases entries with ⟨hx, _⟩
  phave fm : finiteOrdinal(m)
  · papply finiteOrdinal_empty[m]
    pexact empty
  phave am : assignment(a, m, m)
  · papply assignment_empty[a, m]
    pexact empty
  phave graph : ∃ r, assignment(a, n, r) ∧ prependAssignment(m, x, r)
  · papply prependAssignment_exists[a, m, n, m, x]
    · pexact fm
    · pexact next
    · pexact am
    · pexact hx
  pcases graph with ⟨r, assigned, cons⟩
  pexists r
  pconstructor
  · pexact assigned
  · pexists m
    pexists e
    pexists x
    pconstructor
    · papply emptyRowTuple_of_empty[m, e]
      pexact empty
    pconstructor
    · pexact cons
    · pexact pair

fol_theorem rowExistence_step_rule (M P : formula of 2) (N : formula of 1) : ZF ⊢
    (∀ m, N(m) → finiteOrdinal(m)) →
    (∀ a m e, transitive(a) → e ∈ a → N(m) → (∃ y, P(e, y)) →
      ∃ s, assignment(a, m, s) ∧ M(s, e)) →
    ∀ a n t, transitive(a) → t ∈ a → (finiteOrdinalNumeralStep N)(n) →
      (∃ y, (packedTail P)(t, y)) →
      ∃ r, assignment(a, n, r) ∧ (extendedRowTuple M)(r, t) := by
  pintro finite previous a n t trans member numeral defined
  pcases numeral with ⟨m, hm, next⟩
  pcases defined with ⟨y, x, e, pair, lookup⟩
  phave entries : x ∈ a ∧ e ∈ a
  · papply orderedPair_coordinates_mem_transitive[a, t, x, e]
    · pexact trans
    · pexact member
    · pexact pair
  pcases entries with ⟨hx, he⟩
  phave tailRow : ∃ s, assignment(a, m, s) ∧ M(s, e)
  · papply previous[a, m, e]
    · pexact trans
    · pexact he
    · pexact hm
    · pexists y
      pexact lookup
  pcases tailRow with ⟨s, assignedTail, matching⟩
  phave graph : ∃ r, assignment(a, n, r) ∧ prependAssignment(s, x, r)
  · papply prependAssignment_exists[a, m, n, s, x]
    · papply finite[m]
      pexact hm
    · pexact next
    · pexact assignedTail
    · pexact hx
  pcases graph with ⟨r, assigned, cons⟩
  pexists r
  pconstructor
  · pexact assigned
  · pexists s
    pexists e
    pexists x
    pconstructor
    · pexact matching
    pconstructor
    · pexact cons
    · pexact pair

open Formula SetTheory.RowExistence OrdinalNumerals

/-- The empty graph is a matching assignment at row length zero. -/
theorem rowTuple_exists_zero : Provable language isAxiom rowExistenceZero := by
  rw [rowExistenceZero_eq]
  exact rowExistence_zero_rule

theorem rowExistenceBase_provable : Provable language isAxiom baseOne := by
  exact rowExistence_one_rule

theorem rowExistenceStep_provable : ∀ M P N,
    Provable language isAxiom (stepCode M P N) := by
  intro M P N
  exact rowExistence_step_rule M P N

extract_scoped_witness rowExistenceBase_provable rowExistenceStep_provable

/-- At row length `S k`, a tuple whose position k is defined has a matching assignment. -/
theorem rowTuple_exists_succ : ∀ k, Provable language isAxiom (rowExistence k) := by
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
  have checked : ∀ k, IsProofOf language isAxiom (rowExistence k) (proof k) := by
    intro k
    induction k with
    | zero =>
      rw [← baseOne_eq]
      exact checkedBase
    | succ k ih =>
      let N := finiteOrdinalNumeral (S k)
      have rule := checkedStep (rowTuple (S k)) (packedCoordinate k) N
      rw [stepCode_eq k] at rule
      have next := IsProofOf.mp language isAxiom (finiteClaim N)
        (imp (rowExistence k) (rowExistence (S k))) _ _ rule (checkedFinite (S k))
      exact IsProofOf.mp language isAxiom (rowExistence k) (rowExistence (S k)) _ _ next ih
  intro k
  exact (proof k, checked k)

end FOL.ZF

end
