module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Axioms
public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.ZF.Separation
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Class adequacy and parameter packing for reflected formulas

This module builds primitive recursive functions that construct ZF proofs for two steps of the
reflection argument. First, `classAdequacy_provable` shows by structural recursion on any formula
code `A` that the packed-tuple description `inL (formulaDescription A)` used by Levy reflection
is equivalent in ZF to the syntactic relativization `A^L` whenever the coordinates of the tuple
match the free variables of `A`. Second, `tuplePackingProof_correct` combines proofs for the
empty tuple and for each prepending step into ZF proofs that any `k` constructible parameters can
be packed into one constructible nested ordered pair.
-/

pra

/-! ## Coordinate guards and packed class descriptions -/

namespace FOL.SetTheory

/-- The coordinate with index `i` in the environment `t` has exactly the value `x`. -/
fol_def coordinateValue over SetTheory (i : Nat) : term → term → formula := fun t x =>
  ∀ u, (packedCoordinate i)(t, u) ↔ u = x

end FOL.SetTheory

namespace FOL.SetTheory.Reflection

open Formula

/-- The formula saying that coordinate `i` is the value of slot `i + 1`, with the tuple in
slot `t`. Slot zero is available for the tuple when the other slots name the free variables. -/
fol_def coordinateAt over SetTheory (t i : Nat) : formula :=
  coordinateValue i ${Term.var language t} ${Term.var language (S i)}

/-- Successive conjuncts fix the first `n` entries of a tuple to the given terms. -/
fol_def coordinateGuardAt over SetTheory (t : term) (values : Nat → Nat) : Nat → formula :=
  fun n => ${primrec (fol_formula[SetTheory | ⊥ → ⊥])
    (fun i g => fol_formula[SetTheory | coordinateValue i ${t} ${values i} ∧ ${g}]) n}

/-- The guard with position `i + 1` for the value at coordinate `i`. -/
fol_def coordinateGuard over SetTheory (t n : Nat) : formula :=
  coordinateGuardAt ${Term.var language t} (fun i => Term.var language (S i)) n

theorem coordinateGuard_zero : ∀ t, coordinateGuard t 0 = imp falsum falsum :=
  fun t => rfl

theorem coordinateGuard_succ : ∀ t n,
    coordinateGuard t (S n) = conj (coordinateAt t n) (coordinateGuard t n) :=
  fun t n => rfl

/-- A tuple with fixed coordinates also has its initial coordinates fixed. -/
theorem coordinateGuard_prefix : ∀ t m k, Provable language ZF.isAxiomOf
    (imp (coordinateGuard t (m + k)) (coordinateGuard t m)) := by
  intro t m k
  sigma_induction k with k ih
  · rw [add_zero]
    exact Provable.imp_refl language ZF.isAxiomOf (coordinateGuard t m)
  · rw [add_succ, coordinateGuard_succ]
    exact Provable.imp_trans_of_provable language ZF.isAxiomOf
      (Provable.conj_right language ZF.isAxiomOf (coordinateAt t (m + k))
        (coordinateGuard t (m + k))) ih

theorem coordinateGuard_of_le : ∀ t m n, m ≤ n → Provable language ZF.isAxiomOf
    (imp (coordinateGuard t n) (coordinateGuard t m)) := by
  intro t m n h
  have included := coordinateGuard_prefix t m (n - m)
  rw [add_comm m (n - m), sub_add_cancel_of_le n m h] at included
  exact included

/-- The guard supplies the value at each index below its length. -/
theorem coordinateAt_of_lt : ∀ t i n, i < n → Provable language ZF.isAxiomOf
    (imp (coordinateGuard t n) (coordinateAt t i)) := by
  intro t i n h
  have included := coordinateGuard_of_le t (S i) n h
  rw [coordinateGuard_succ t i] at included
  exact Provable.imp_trans_of_provable language ZF.isAxiomOf included
    (Provable.conj_left language ZF.isAxiomOf (coordinateAt t i) (coordinateGuard t i))

/-- Under agreement of the coordinates, the two formulas have the same truth value. The
relativized formula's free slots are shifted one place to make room for the tuple. -/
fol_def classAdequacy over SetTheory (A : Nat) : formula :=
  coordinateGuard 0 (bound language A) →
    (${inL (formulaDescription A)} ↔ ${shift language (relativize L A)})

end FOL.SetTheory.Reflection

namespace FOL.ZF

open SetTheory

/-- Placing `x` in front of `e` sets coordinate zero to `x`. -/
fol_theorem coordinateValue_zero_of_orderedPair : ZF ⊢ ∀ x e t, orderedPair x e t →
    coordinateValue 0 t x := by
  pintro x e t pair u
  pexact packedCoordinate_zero_iff_of_orderedPair(x, e, t, u)[pair]

fol_theorem coordinateValue_zero_under_pair : ZF ⊢ free t x e |
    orderedPair x e t → coordinateValue 0 t x := by
  papply coordinateValue_zero_of_orderedPair(x, e, t)

/-- Prepending an element shifts each specified value one coordinate higher. -/
fol_theorem packedTail_value_of_orderedPair (P : formula of 2) : ZF ⊢
    ∀ x e t y, orderedPair x e t → (∀ u, P(e, u) ↔ u = y) →
      ∀ u, packedTail P t u ↔ u = y := by
  pintro x e t y pair old u
  phave step : packedTail P t u ↔ P(e, u) := (packedTail_iff_of_orderedPair P)(x, e, t, u)[pair]
  pconstructor
  · pintro read
    pexact and_left[old(u), and_left[step, read]]
  · pintro equal
    pexact and_right[step, and_right[old(u), equal]]

fol_theorem packedTail_value_under_pair (P : formula of 2) : ZF ⊢ free t x e y |
    orderedPair x e t → (∀ u, P(e, u) ↔ u = y) →
      ∀ u, packedTail P t u ↔ u = y := by
  papply (packedTail_value_of_orderedPair P)(x, e, t, y)

fol_theorem packed_imp_iff (G : formula) (P Q R S : formula) : ZF ⊢
    (G → (P ↔ Q)) → (G → (R ↔ S)) → G → (P → R ↔ Q → S) := by
  pintro pq rs guard
  phave left : P ↔ Q := pq[guard]
  phave right : R ↔ S := rs[guard]
  pconstructor
  · pintro pr q
    pexact and_left[right, pr[and_right[left, q]]]
  · pintro qs p
    pexact and_right[right, qs[and_left[left, p]]]

/-- A fixed premise may supply the body agreement needed to compare the quantifiers. -/
fol_theorem packed_all_iff (G : formula) (P R : formula of 1) : ZF ⊢ free t |
    (G → ∀ x f, L(x) → orderedPair x t f → (P(f) ↔ R(x))) →
    G → (allPackedL P t ↔ ∀ x, L(x) → R(x)) := by
  pintro body guard
  pexact (allPackedL_iff_of_orderedPair P R)(t)[body[guard]]

/-- A packed witness agrees with class-relativized existence when the extended tuple reads
the body correctly. The class relativization uses the negated universal on the right. -/
fol_theorem packed_ex_iff (G : formula) (P R : formula of 1) : ZF ⊢ free t |
    (G → ∀ x f, L(x) → orderedPair x t f → (P(f) ↔ R(x))) →
    G → (exPackedL P t ↔ ¬ ∀ x, L(x) → ¬ R(x)) := by
  pintro body guard
  pconstructor
  · pintro ⟨x, f, lx, pair, holds⟩ none
    pexact none(x)[lx, and_left[body[guard](x, f)[lx, pair], holds]]
  · pintro existsR
    pcontradiction
    pintro missing
    papply existsR
    pintro x lx holds
    pcases orderedPair_exists(x, t) with ⟨f, pair⟩
    pexact missing[⟨x, f, lx, pair, and_right[body[guard](x, f)[lx, pair], holds]⟩]

end FOL.ZF

namespace FOL.SetTheory.Reflection

open Formula

theorem subst_coordinateValue (f : Nat → Nat) : ∀ i t x,
    subst f language (coordinateValue i t x) =
      coordinateValue i (Term.subst f language t) (Term.subst f language x) := by
  intro i t x
  let v := Term.var language
  let lift := liftSubst f language 1
  let read := fun s => subst (consSubst (v 0)
    (consSubst (Term.shift language 1 s) (shiftSubst language 0))) language (packedCoordinate i)
  let value := fun u => equal language (v 0) (Term.shift language 1 u)
  let T := Term.subst f language t
  let X := Term.subst f language x
  have atZero : Term.subst lift language (v 0) = v 0 := by
    rw [Term.subst_var lift language 0, liftSubst_of_lt f language 1 0 rfl]
  have readEq : subst lift language (read t) = read T := by
    have eq := PackedCoordinates.subst_packedCoordinateSlots lift (shiftSubst language 0)
      (packedCoordinate i) (v 0) (Term.shift language 1 t) (bound_packedCoordinate i)
    rw [atZero, Term.subst_liftSubst_shift f language 1 t] at eq
    exact eq
  have valueEq : subst lift language (value x) = value X := by
    change subst lift language (equal language (v 0) (Term.shift language 1 x)) = _
    rw [subst_equal lift, atZero, Term.subst_liftSubst_shift f language 1 x]
  change subst f language (all (conj (imp (read t) (value x)) (imp (value x) (read t)))) =
    all (conj (imp (read T) (value X)) (imp (value X) (read T)))
  let a := imp (read t) (value x)
  let b := imp (value x) (read t)
  have left := eq_trans (subst_imp lift language (read t) (value x))
    (eq_congr₂ imp readEq valueEq)
  have right := eq_trans (subst_imp lift language (value x) (read t))
    (eq_congr₂ imp valueEq readEq)
  exact eq_trans (subst_all f language (conj a b))
    (eq_congr all (eq_trans (PackedCoordinates.subst_conj lift a b)
      (eq_congr₂ conj left right)))

theorem subst_coordinateGuardAt (f values : Nat → Nat) : ∀ t n,
    subst f language (coordinateGuardAt t values n) =
      coordinateGuardAt (Term.subst f language t) (fun i => Term.subst f language (values i)) n
    := by
  intro t n
  induction n with i ih
  · change subst f language (imp falsum falsum) = imp falsum falsum
    rw [subst_imp f language falsum falsum, subst_falsum f language]
  · let old := coordinateGuardAt t values i
    let test := coordinateValue i t (values i)
    change subst f language (conj test old) =
      conj (coordinateValue i (Term.subst f language t) (Term.subst f language (values i)))
        (coordinateGuardAt (Term.subst f language t)
          (fun j => Term.subst f language (values j)) i)
    exact eq_trans (PackedCoordinates.subst_conj f test old)
      (eq_congr₂ conj (subst_coordinateValue f i t (values i)) ih)

theorem subst_coordinateValue_var (f : Nat → Nat) : ∀ i t x,
    subst f language (coordinateValue i (Term.var language t) (Term.var language x)) =
      coordinateValue i (f t) (f x) := by
  intro i t x
  exact eq_trans (subst_coordinateValue f i (Term.var language t) (Term.var language x))
    (eq_congr₂ (fun t x => coordinateValue i t x)
      (Term.subst_var f language t) (Term.subst_var f language x))

theorem coordinateGuardAt_congr (f g : Nat → Nat) : ∀ t,
    (∀ i, f i = g i) → ∀ n, coordinateGuardAt t f n = coordinateGuardAt t g n := by
  intro t same n
  induction n with i ih
  · rfl
  · exact eq_congr₂ conj (eq_congr (fun x => coordinateValue i t x) (same i)) ih

theorem subst_iffCode (f : Nat → Nat) : ∀ A B,
    subst f language (ZF.separation.iffCode A B) =
      ZF.separation.iffCode (subst f language A) (subst f language B) := by
  intro A B
  rw [ZF.separation.iffCode, PackedCoordinates.subst_conj f (imp A B) (imp B A),
    subst_imp f language A B, subst_imp f language B A]
  rfl

theorem inL_atomDescription : ∀ p, inL (atomDescription p) = p := by
  intro p
  rw [inL, atomDescription, description, unpairRight_pair, unpairLeft_pair]

theorem classAdequacy_falsum : Provable language ZF.isAxiomOf (classAdequacy falsum) := by
  rw [classAdequacy, bound_falsum, formulaDescription_falsum, inL_atomDescription,
    relativize_falsum, shift_falsum]
  have identity := Provable.imp_refl language ZF.isAxiomOf falsum
  exact Provable.imp_of_provable language ZF.isAxiomOf
    (Provable.conj' language ZF.isAxiomOf _ _ identity identity)

theorem classAdequacy_verum : Provable language ZF.isAxiomOf (classAdequacy verum) := by
  rw [classAdequacy, bound_verum, formulaDescription_verum, inL_atomDescription,
    relativize_verum, shift_verum]
  have identity := Provable.imp_refl language ZF.isAxiomOf verum
  exact Provable.imp_of_provable language ZF.isAxiomOf
    (Provable.conj' language ZF.isAxiomOf _ _ identity identity)

theorem shiftSubst_one : ∀ i, shiftSubst language 1 i = Term.var language (S i) := by
  intro i
  rw [shiftSubst, add_succ i 0, add_zero i]

theorem subst_member (f : Nat → Nat) : ∀ i j,
    subst f language (ZF.separation.member i j) = rel language language.mem (pair (f i) (f j)) := by
  intro i j
  change substWithDepth (liftSubst f language) language
    (rel language language.mem (pair (Term.var language i) (Term.var language j))) 0 = _
  rw [substWithDepth_rel (liftSubst f language) language language.mem _ 0 isRelation_mem, mem_arity,
    Tuple.map_two (Term.subst (liftSubst f language 0) language),
    Term.subst_var (liftSubst f language 0), Term.subst_var (liftSubst f language 0),
    liftSubst_zero f language i, liftSubst_zero f language j]

theorem subst_underOne_one : ∀ P,
    subst (consSubst (Term.var language 0) (shiftSubst language 0)) language (underOne 1 P) =
      P := by
  intro P
  let v := Term.var language
  let f := consSubst (v 0) (shiftSubst language 0)
  let g := consSubst (v 0) (shiftSubst language 2)
  have same : ∀ i, Term.subst f language (g i) = v i := by
    apply nat_cases (fun i => Term.subst f language (g i) = v i)
    · exact Term.subst_var f language 0
    · intro i
      change Term.subst f language (shiftSubst language 2 i) = v (S i)
      rw [Term.subst_shiftSubst f language 2 i, add_succ i 1,
        consSubst_succ (v 0) (shiftSubst language 0),
        shiftSubst_zero, add_succ i 0, add_zero i]
  change subst f language (subst g language P) = P
  exact eq_trans (subst_comp f g language P)
    (eq_trans (subst_congr (fun i => Term.subst f language (g i)) v language same P)
      (subst_id language P))

theorem impInL_eq : ∀ P Q, impInL P Q = imp P Q := by
  intro P Q
  let f := consSubst (Term.var language 0) (shiftSubst language 0)
  change imp (subst f language (underOne 1 P)) (subst f language (underOne 1 Q)) = _
  rw [subst_underOne_one P, subst_underOne_one Q]

theorem conjInL_eq : ∀ P Q, conjInL P Q = conj P Q := by
  intro P Q
  let f := consSubst (Term.var language 0) (shiftSubst language 0)
  change conj (subst f language (underOne 1 P)) (subst f language (underOne 1 Q)) = _
  rw [subst_underOne_one P, subst_underOne_one Q]

theorem disjInL_eq : ∀ P Q, disjInL P Q = disj P Q := by
  intro P Q
  let f := consSubst (Term.var language 0) (shiftSubst language 0)
  change disj (subst f language (underOne 1 P)) (subst f language (underOne 1 Q)) = _
  rw [subst_underOne_one P, subst_underOne_one Q]

theorem inL_description : ∀ w p q, inL (description w p q) = p := by
  intro w p q
  rw [inL, description, unpairRight_pair, unpairLeft_pair]

theorem inL_impDescription : ∀ A B, inL (impDescription A B) = imp (inL A) (inL B) := by
  intro A B
  rw [impDescription, inL_description, impInL_eq]

theorem inL_conjDescription : ∀ A B, inL (conjDescription A B) = conj (inL A) (inL B) := by
  intro A B
  rw [conjDescription, inL_description, conjInL_eq]

theorem inL_disjDescription : ∀ A B, inL (disjDescription A B) = disj (inL A) (inL B) := by
  intro A B
  rw [disjDescription, inL_description, disjInL_eq]

theorem inL_allDescription : ∀ A, inL (allDescription A) = allInL (inL A) := by
  intro A
  rw [allDescription, inL_description]

theorem inL_exDescription : ∀ A, inL (exDescription A) = exInL (inL A) := by
  intro A
  rw [exDescription, inL_description]

theorem classAdequacy_binary (op : Nat → Nat → Nat) : ∀ A B,
    bound language (op A B) = max (bound language A) (bound language B) →
    inL (formulaDescription (op A B)) = op (inL (formulaDescription A))
      (inL (formulaDescription B)) →
    shift language (relativize L (op A B)) =
      op (shift language (relativize L A)) (shift language (relativize L B)) →
    (∀ g p q r s, Provable language ZF.isAxiomOf
      (imp (imp g (ZF.separation.iffCode p q)) (imp (imp g (ZF.separation.iffCode r s))
        (imp g (ZF.separation.iffCode (op p r) (op q s)))))) →
    Provable language ZF.isAxiomOf (classAdequacy A) →
    Provable language ZF.isAxiomOf (classAdequacy B) →
    Provable language ZF.isAxiomOf (classAdequacy (op A B)) := by
  intro A B bounds packed shifted congr left right
  let C := L
  let m := bound language A
  let n := bound language B
  let g := coordinateGuard 0 (max m n)
  let p := inL (formulaDescription A)
  let q := shift language (relativize C A)
  let r := inL (formulaDescription B)
  let s := shift language (relativize C B)
  have leftAtMax : Provable language ZF.isAxiomOf (imp g (ZF.separation.iffCode p q)) :=
    Provable.imp_trans_of_provable language ZF.isAxiomOf
      (coordinateGuard_of_le 0 m (max m n) (le_max_left m n)) left
  have rightAtMax : Provable language ZF.isAxiomOf (imp g (ZF.separation.iffCode r s)) :=
    Provable.imp_trans_of_provable language ZF.isAxiomOf
      (coordinateGuard_of_le 0 n (max m n) (le_max_right m n)) right
  rw [classAdequacy, bounds, packed, shifted]
  exact Provable.mp language ZF.isAxiomOf _ _
    (Provable.mp language ZF.isAxiomOf _ _ (congr g p q r s) leftAtMax) rightAtMax

theorem classAdequacy_imp : ∀ A B, Provable language ZF.isAxiomOf (classAdequacy A) →
    Provable language ZF.isAxiomOf (classAdequacy B) →
    Provable language ZF.isAxiomOf (classAdequacy (imp A B)) := by
  intro A B left right
  have packed : inL (formulaDescription (imp A B)) =
      imp (inL (formulaDescription A)) (inL (formulaDescription B)) := by
    rw [formulaDescription_imp A B,
      inL_impDescription (formulaDescription A) (formulaDescription B)]
  have shifted : shift language (relativize L (imp A B)) =
      imp (shift language (relativize L A)) (shift language (relativize L B)) := by
    rw [relativize_imp L A B, shift_imp language]
  exact classAdequacy_binary imp A B (bound_imp language A B) packed shifted
    (fun g p q r s => Provable.imp_congr_under language ZF.isAxiomOf g p r q s) left right

theorem classAdequacy_conj : ∀ A B, Provable language ZF.isAxiomOf (classAdequacy A) →
    Provable language ZF.isAxiomOf (classAdequacy B) →
    Provable language ZF.isAxiomOf (classAdequacy (conj A B)) := by
  intro A B left right
  have packed : inL (formulaDescription (conj A B)) =
      conj (inL (formulaDescription A)) (inL (formulaDescription B)) := by
    rw [formulaDescription_conj A B,
      inL_conjDescription (formulaDescription A) (formulaDescription B)]
  have shifted : shift language (relativize L (conj A B)) =
      conj (shift language (relativize L A)) (shift language (relativize L B)) := by
    rw [relativize_conj L A B, shift_conj language]
  exact classAdequacy_binary conj A B (bound_conj language A B) packed shifted
    (fun g p q r s => Provable.conj_congr_under language ZF.isAxiomOf g p r q s) left right

theorem classAdequacy_disj : ∀ A B, Provable language ZF.isAxiomOf (classAdequacy A) →
    Provable language ZF.isAxiomOf (classAdequacy B) →
    Provable language ZF.isAxiomOf (classAdequacy (disj A B)) := by
  intro A B left right
  have packed : inL (formulaDescription (disj A B)) =
      disj (inL (formulaDescription A)) (inL (formulaDescription B)) := by
    rw [formulaDescription_disj A B,
      inL_disjDescription (formulaDescription A) (formulaDescription B)]
  have shifted : shift language (relativize L (disj A B)) =
      disj (shift language (relativize L A)) (shift language (relativize L B)) := by
    rw [relativize_disj L A B, shift_disj language]
  exact classAdequacy_binary disj A B (bound_disj language A B) packed shifted
    (fun g p q r s => Provable.disj_congr_under language ZF.isAxiomOf g p r q s) left right

theorem provable_all_under : ∀ G B, Provable language ZF.isAxiomOf (imp (shift language G) B) →
    Provable language ZF.isAxiomOf (imp G (all B)) := by
  intro G B h
  exact Provable.mp language ZF.isAxiomOf _ _ (Provable.quantifierImplication language ZF.isAxiomOf
    G B)
    (Provable.gen language ZF.isAxiomOf (imp (shift language G) B) h)

end FOL.SetTheory.Reflection

/-! ## Free-variable bounds for packed class descriptions -/

namespace FOL.SetTheory.Reflection

open Formula

theorem allInL_of_bound : ∀ P, bound language P ≤ 1 →
    allInL P = allPackedL P (Term.var language 0) := by
  intro P hp
  rw [allInL, underOne, OrdinalNumerals.subst_consSubst_var_zero (shiftSubst language 2) P hp]

theorem exInL_of_bound : ∀ P, bound language P ≤ 1 →
    exInL P = exPackedL P (Term.var language 0) := by
  intro P hp
  rw [exInL, underOne, OrdinalNumerals.subst_consSubst_var_zero (shiftSubst language 2) P hp]

theorem bound_allInL : ∀ P, bound language P ≤ 1 → bound language (allInL P) ≤ 1 := by
  intro P hp
  let v := Term.var language
  let f := RowBounds.clampVars 1
  let A := allPackedL P (v 0)
  rw [allInL_of_bound P hp]
  have fixed : subst f language A = A := by
    change subst f language (allPackedL P (v 0)) = A
    rw [allPackedL.subst f P (v 0), IndexedRows.subst_liftSlots f 1 P hp,
      Term.subst_var f language 0, RowBounds.clampVars_below 1 0 rfl]
  change bound language A ≤ 1
  rw [← fixed]
  exact bound_subst_le f language 1 (RowBounds.bound_lift_clampVars 1 rfl) A

theorem bound_exInL : ∀ P, bound language P ≤ 1 → bound language (exInL P) ≤ 1 := by
  intro P hp
  let v := Term.var language
  let f := RowBounds.clampVars 1
  let A := exPackedL P (v 0)
  rw [exInL_of_bound P hp]
  have fixed : subst f language A = A := by
    change subst f language (exPackedL P (v 0)) = A
    rw [exPackedL.subst f P (v 0), IndexedRows.subst_liftSlots f 1 P hp,
      Term.subst_var f language 0, RowBounds.clampVars_below 1 0 rfl]
  change bound language A ≤ 1
  rw [← fixed]
  exact bound_subst_le f language 1 (RowBounds.bound_lift_clampVars 1 rfl) A

/-- The class interpretation of a packed formula has only its environment slot free. -/
theorem bound_inL_formulaDescription : ∀ A,
    bound language (inL (formulaDescription A)) ≤ 1 := by
  let B := fun A => bound language (inL (formulaDescription A))
  intro A
  induction A using Formula.induction_of_bool _ language (by decide)
  · rw [formulaDescription_falsum, inL_atomDescription, bound_falsum language]
    exact zero_le 1
  · rw [formulaDescription_verum, inL_atomDescription, bound_verum language]
    exact zero_le 1
  · intro t u
    rw [formulaDescription, Formula.rec_equal _ _ _ _ _ _ _ language _ _ t u, equalDescription,
      inL_atomDescription]
    exact bound_equalPacked (Term.arg language t) (Term.arg language u)
  · intro j xs hj
    rw [formulaDescription, Formula.rec_rel _ _ _ _ _ _ _ language _ _ j xs hj, memDescription,
      inL_atomDescription]
    exact bound_memPacked (Term.arg language (unpairLeft xs))
      (Term.arg language (unpairRight xs))
  · intro A D hA hD
    rw [formulaDescription_imp A D, inL_impDescription, bound_imp]
    exact max_le _ _ _ hA hD
  · intro A D hA hD
    rw [formulaDescription_conj A D, inL_conjDescription, bound_conj]
    exact max_le _ _ _ hA hD
  · intro A D hA hD
    rw [formulaDescription_disj A D, inL_disjDescription, bound_disj]
    exact max_le _ _ _ hA hD
  · intro A hA
    rw [formulaDescription_all A, inL_allDescription]
    exact bound_allInL _ hA
  · intro A hA
    rw [formulaDescription_ex A, inL_exDescription]
    exact bound_exInL _ hA

end FOL.SetTheory.Reflection

/-! ## Class adequacy for atomic coordinate tests -/

namespace FOL.SetTheory.Reflection

open Formula

theorem provable_subst_of_all_three : ∀ A t x y, Provable language ZF.isAxiomOf (all (all (all
    A))) →
    Provable language ZF.isAxiomOf
      (subst (consSubst y (consSubst x (consSubst t (shiftSubst language 0)))) language A) := by
  intro A t x y proof
  let ft := consSubst t (shiftSubst language 0)
  let fx := consSubst x ft
  let first := subst (liftSubst ft language 1) language (all A)
  let second := subst (liftSubst fx language 1) language A
  have p : Provable language ZF.isAxiomOf (all first) := by
    have h := Provable.mp language ZF.isAxiomOf _ _
      (Provable.instantiate language ZF.isAxiomOf (all (all A)) t) proof
    rw [instantiate_eq_subst, subst_all ft] at h
    exact h
  have q : Provable language ZF.isAxiomOf (all second) := by
    have h := Provable.mp language ZF.isAxiomOf _ _
      (Provable.instantiate language ZF.isAxiomOf first x) p
    rw [instantiate_subst_liftSubst ft language (all A) x, subst_all fx] at h
    exact h
  have r := Provable.mp language ZF.isAxiomOf _ _
    (Provable.instantiate language ZF.isAxiomOf second y) q
  rw [instantiate_subst_liftSubst fx language A y] at r
  exact r

theorem subst_coordinateTestCode_to_zero (f : Nat → Nat) : ∀ i j R,
    f 0 = Term.var language 0 → bound language R ≤ 2 →
    subst f language (PackedCoordinates.coordinateTestCode (packedCoordinate i)
      (packedCoordinate j) R (Term.var language 2)) =
    PackedCoordinates.coordinateTestCode (packedCoordinate i) (packedCoordinate j) R
      (Term.var language 2) := by
  intro i j R atZero hR
  rw [PackedCoordinates.subst_coordinateTestCode f (packedCoordinate i) (packedCoordinate j) R
    (bound_packedCoordinate i) (bound_packedCoordinate j) hR, atZero, Term.shift_var]
  rfl

theorem subst_consSubst_coordinateTestCode (f : Nat → Nat) : ∀ i j R,
    f 2 = Term.var language 0 → bound language R ≤ 2 →
    subst f language (subst (consSubst (Term.var language 2) (shiftSubst language 0)) language
      (PackedCoordinates.coordinateTestCode (packedCoordinate i)
        (packedCoordinate j) R (Term.var language 2))) =
    PackedCoordinates.coordinateTestCode (packedCoordinate i) (packedCoordinate j) R
      (Term.var language 2) := by
  intro i j R atTwo hR
  let g := consSubst (Term.var language 2) (shiftSubst language 0)
  let F := fun k => Term.subst f language (g k)
  let P := PackedCoordinates.coordinateTestCode (packedCoordinate i) (packedCoordinate j) R
    (Term.var language 2)
  have atZero : F 0 = Term.var language 0 :=
    eq_trans (Term.subst_var f language 2) atTwo
  exact eq_trans (subst_comp f g language P) (subst_coordinateTestCode_to_zero F i j R atZero hR)

fol_def coordinateRule over SetTheory (i j : Nat) (P : formula of 1) (R : formula) : formula :=
  coordinateValue i #2 #1 → coordinateValue j #2 #0 → (P(#2) ↔ R)

theorem coordinateValue_var_eq : ∀ i t x,
    coordinateValue i (Term.var language t) (Term.var language x) =
    all (ZF.separation.iffCode
      (subst (consSubst (Term.var language 0)
        (consSubst (Term.var language (S t)) (shiftSubst language 0))) language
          (packedCoordinate i))
      (equal language (Term.var language 0) (Term.var language (S x)))) := by
  intro i t x
  rw [coordinateValue, Term.shift_var language 1 t, Term.shift_var language 1 x,
    add_succ t 0, add_succ x 0, add_zero t, add_zero x]
  rfl

theorem coordinateRule_equal : ∀ i j,
    all (all (all (coordinateRule i j (equalPacked i j)
      (equal language (Term.var language 1) (Term.var language 0))))) =
      PackedCoordinates.equalPackedIndexedAgreement i j := by
  intro i j
  rw [coordinateRule, coordinateValue_var_eq i 2 1, coordinateValue_var_eq j 2 0]
  rfl

theorem coordinateRule_mem : ∀ i j,
    all (all (all (coordinateRule i j (memPacked i j) (ZF.separation.member 1 0)))) =
      PackedCoordinates.memPackedIndexedAgreement i j := by
  intro i j
  rw [coordinateRule, coordinateValue_var_eq i 2 1, coordinateValue_var_eq j 2 0]
  rfl

def coordinateSubst (i j : Nat) : Nat → Nat :=
  let v := Term.var language;
  consSubst (v (S j)) (consSubst (v (S i)) (consSubst (v 0) (shiftSubst language 0)))

theorem coordinateSubst_zero : ∀ i j, coordinateSubst i j 0 = Term.var language (S j) := by
  intro i j
  let v := Term.var language
  exact consSubst_zero (v (S j)) (consSubst (v (S i)) (consSubst (v 0) (shiftSubst language 0)))

theorem coordinateSubst_one : ∀ i j, coordinateSubst i j 1 = Term.var language (S i) := by
  intro i j
  let v := Term.var language
  let first := consSubst (v 0) (shiftSubst language 0)
  let second := consSubst (v (S i)) first
  exact eq_trans (consSubst_succ (v (S j)) second 0) (consSubst_zero (v (S i)) first)

theorem coordinateSubst_two : ∀ i j, coordinateSubst i j 2 = Term.var language 0 := by
  intro i j
  let v := Term.var language
  let first := consSubst (v 0) (shiftSubst language 0)
  let second := consSubst (v (S i)) first
  exact eq_trans (consSubst_succ (v (S j)) second 1)
    (eq_trans (consSubst_succ (v (S i)) first 0) (consSubst_zero (v 0) (shiftSubst language 0)))

theorem coordinateRule_provable : ∀ i j n R, i < n → j < n → bound language R ≤ 2 →
    let P := PackedCoordinates.coordinateTestCode (packedCoordinate i) (packedCoordinate j) R
      (Term.var language 2);
    Provable language ZF.isAxiomOf (all (all (all (coordinateRule i j P R)))) →
    Provable language ZF.isAxiomOf
      (imp (coordinateGuard 0 n) (ZF.separation.iffCode P (subst (coordinateSubst i j) language R)))
    := by
  intro i j n R hi hj hR proof
  let v := Term.var language
  let P := PackedCoordinates.coordinateTestCode (packedCoordinate i) (packedCoordinate j) R (v 2)
  let f := coordinateSubst i j
  let left := coordinateValue i (v 2) (v 1)
  let right := coordinateValue j (v 2) (v 0)
  let packed := subst (consSubst (v 2) (shiftSubst language 0)) language P
  let tail := ZF.separation.iffCode packed R
  have withSlots : Provable language ZF.isAxiomOf (subst f language (imp left (imp right tail))) :=
    provable_subst_of_all_three (coordinateRule i j P R) (v 0) (v (S i)) (v (S j)) proof
  have atTuple : f 2 = v 0 := coordinateSubst_two i j
  have atLeft : f 1 = v (S i) := coordinateSubst_one i j
  have atRight : f 0 = v (S j) := coordinateSubst_zero i j
  have pl : subst f language left = coordinateAt 0 i :=
    eq_trans (subst_coordinateValue_var f i 2 1)
      (eq_congr₂ (fun t x => coordinateValue i t x) atTuple atLeft)
  have pr : subst f language right = coordinateAt 0 j :=
    eq_trans (subst_coordinateValue_var f j 2 0)
      (eq_congr₂ (fun t x => coordinateValue j t x) atTuple atRight)
  have tailEq : subst f language tail = ZF.separation.iffCode P (subst f language R) :=
    eq_trans (subst_iffCode f packed R)
      (eq_congr (fun p => ZF.separation.iffCode p (subst f language R))
        (subst_consSubst_coordinateTestCode f i j R atTuple hR))
  have restEq := eq_trans (subst_imp f language right tail) (eq_congr₂ imp pr tailEq)
  have same := eq_trans (subst_imp f language left (imp right tail)) (eq_congr₂ imp pl restEq)
  have step : Provable language ZF.isAxiomOf (imp (coordinateAt 0 i) (imp (coordinateAt 0 j)
      (ZF.separation.iffCode P (subst f language R)))) :=
    eq_subst (fun A => Provable language ZF.isAxiomOf A) same withSlots
  let T := ZF.isAxiomOf
  let G := coordinateGuard 0 n
  let conclusion := ZF.separation.iffCode P (subst f language R)
  have lifted : Provable language T (imp G
      (imp (coordinateAt 0 i) (imp (coordinateAt 0 j) conclusion))) :=
    Provable.imp_of_provable language T step
  have applied : Provable language T (imp G (imp (coordinateAt 0 j) conclusion)) :=
    Provable.mp_under language T lifted (coordinateAt_of_lt 0 i n hi)
  exact Provable.mp_under language T applied (coordinateAt_of_lt 0 j n hj)

theorem classAdequacy_equal : ∀ i j,
    Provable language ZF.isAxiomOf (classAdequacy (equal language (Term.var language i)
      (Term.var language j))) := by
  intro i j
  let v := Term.var language
  let C := L
  let R := equal language (v 1) (v 0)
  let n := max (S i) (S j)
  let f := coordinateSubst i j
  let g := shiftSubst language 1
  let P := PackedCoordinates.coordinateTestCode (packedCoordinate i) (packedCoordinate j) R
    (v 2)
  have sameP : equalPacked i j = P := by
    rw [equalPacked_eq i j, PackedCoordinates.coordinateTestCode_eq
      (packedCoordinate i) (packedCoordinate j) 0]
    rfl
  have rule : Provable language ZF.isAxiomOf (all (all (all (coordinateRule i j P R)))) := by
    have ax : Provable language ZF.isAxiomOf (all (all (all
        (coordinateRule i j (equalPacked i j) R)))) := by
      rw [coordinateRule_equal i j]
      exact ZF.equalPacked_iff i j
    rw [sameP] at ax
    exact ax
  have translated := coordinateRule_provable i j n R (le_max_left (S i) (S j))
    (le_max_right (S i) (S j)) PackedCoordinates.bound_eq_atom rule
  have rhs : subst f language R = equal language (v (S i)) (v (S j)) :=
    eq_trans (subst_equal f language (v 1) (v 0))
      (eq_congr₂ (equal language)
        (eq_trans (Term.subst_var f language 1) (coordinateSubst_one i j))
        (eq_trans (Term.subst_var f language 0) (coordinateSubst_zero i j)))
  rw [rhs] at translated
  rw [classAdequacy, bound_equal language, Term.bound_var language i, Term.bound_var language j,
    formulaDescription_equal i j, inL_atomDescription, sameP, relativize_equal C,
    shift_eq_subst, subst_equal g, Term.subst_var g, Term.subst_var g, shiftSubst_one i,
    shiftSubst_one j]
  exact translated

theorem classAdequacy_mem : ∀ i j,
    Provable language ZF.isAxiomOf (classAdequacy (ZF.separation.member i j)) := by
  intro i j
  let v := Term.var language
  let C := L
  let R := ZF.separation.member 1 0
  let n := max (S i) (S j)
  let f := coordinateSubst i j
  let g := shiftSubst language 1
  let P := PackedCoordinates.coordinateTestCode (packedCoordinate i) (packedCoordinate j) R
    (v 2)
  have sameP : memPacked i j = P := by
    rw [memPacked_eq i j, PackedCoordinates.coordinateTestCode_mem
      (packedCoordinate i) (packedCoordinate j) 0]
    rfl
  have rule : Provable language ZF.isAxiomOf (all (all (all (coordinateRule i j P R)))) := by
    have ax : Provable language ZF.isAxiomOf (all (all (all
        (coordinateRule i j (memPacked i j) R)))) := by
      rw [coordinateRule_mem i j]
      exact ZF.memPacked_iff i j
    rw [sameP] at ax
    exact ax
  have translated := coordinateRule_provable i j n R (le_max_left (S i) (S j))
    (le_max_right (S i) (S j)) PackedCoordinates.bound_mem_atom rule
  have rhs : subst f language R = ZF.separation.member (S i) (S j) :=
    eq_trans (subst_member f 1 0)
      (eq_congr (rel language language.mem)
        (eq_congr₂ pair (coordinateSubst_one i j) (coordinateSubst_zero i j)))
  rw [rhs] at translated
  have scope : bound language (ZF.separation.member i j) = n := by
    change bound language (rel language language.mem (pair (v i) (v j))) = n
    rw [bound_rel language language.mem _ isRelation_mem, mem_arity,
      Tuple.map_two (Term.bound language), Tuple.max_two, Term.bound_var language i,
      Term.bound_var language j]
  rw [classAdequacy, scope, formulaDescription_mem i j, inL_atomDescription, sameP,
    ZF.separation.relativize_member C i j, shift_eq_subst, subst_member g i j,
    shiftSubst_one i, shiftSubst_one j]
  exact translated

end FOL.SetTheory.Reflection

/-! ## Updating coordinate guards after prepending

`prependCoordinate_provable` updates coordinate-lookup assumptions when a new element is
prepended to a packed parameter tuple.
-/

namespace FOL.SetTheory.Reflection

open Formula

/-- Inside the quantifier proof, slots zero, one and two name the new tuple, the bound
value and the old tuple. The old free values start at slot three. -/
fol_def prependPair over SetTheory : formula of 3 := fun old x new =>
  orderedPair x old new

def prependOldValues : Nat → Nat := fun i => Term.var language (S (S (S i)))

def prependNewValues : Nat → Nat :=
  primrec (Term.var language 1) (fun i _ => prependOldValues i)

fol_def prependGuard over SetTheory (n : Nat) : formula :=
  ${prependPair} ∧ coordinateGuardAt #2 prependOldValues n

def prependConclusion (n : Nat) : Nat :=
  coordinateGuardAt (Term.var language 0) prependNewValues (S n)

theorem prependGuard_succ : ∀ i,
    prependGuard (S i) = conj prependPair (conj
      (coordinateValue i (Term.var language 2) (prependOldValues i))
      (coordinateGuardAt (Term.var language 2) prependOldValues i)) :=
  fun i => rfl

theorem prependConclusion_succ : ∀ i,
    prependConclusion (S i) = conj (coordinateValue (S i) (Term.var language 0)
      (prependOldValues i)) (prependConclusion i) :=
  fun i => rfl

theorem prependConclusion_zero :
    prependConclusion 0 = conj (coordinateValue 0 (Term.var language 0) (Term.var language 1))
      (imp falsum falsum) := rfl

fol_def prependCoordinateRule over SetTheory (i : Nat) : formula :=
  ${prependPair} → coordinateValue i #2 ${prependOldValues i} →
    coordinateValue (S i) #0 ${prependOldValues i}

/-- Make room for the old tuple while keeping the new tuple and the bound value in place. -/
def insertAtTwo : Nat → Nat :=
  let v := Term.var language;
  consSubst (v 0) (consSubst (v 1) (shiftSubst language 3))

theorem subst_insertAtTwo_coordinateGuard : ∀ n,
    subst insertAtTwo language (coordinateGuard 0 (S n)) = prependConclusion n := by
  intro n
  let v := Term.var language
  let f := insertAtTwo
  let values := fun i => v (S i)
  have entry : ∀ i, Term.subst f language (values i) = prependNewValues i := by
    apply nat_cases (fun i => Term.subst f language (values i) = prependNewValues i)
    · exact Term.subst_var f language 1
    · intro i
      have shifted : shiftSubst language 3 i = prependOldValues i := by
        rw [shiftSubst, prependOldValues, add_succ i 2, add_succ i 1, add_succ i 0, add_zero i]
      exact eq_trans (Term.subst_var f language (S (S i))) shifted
  change subst f language (coordinateGuardAt (v 0) values (S n)) =
    coordinateGuardAt (v 0) prependNewValues (S n)
  rw [subst_coordinateGuardAt f values (v 0) (S n), Term.subst_var f language 0]
  exact coordinateGuardAt_congr (fun i => Term.subst f language (values i))
    prependNewValues (v 0) entry (S n)

theorem shift_twice : ∀ A,
    shift language (shift language A) = subst (shiftSubst language 2) language A := by
  intro A
  let f := shiftSubst language 1
  rw [shift_eq_subst language (shift language A), shift_eq_subst language A,
    subst_comp f f language A]
  exact subst_congr (fun i => Term.subst f language (f i)) (shiftSubst language 2) language
    (Term.subst_shiftSubst_shiftSubst language 1 1) A

theorem shift_twice_coordinateGuard : ∀ n,
    shift language (shift language (coordinateGuard 0 n)) =
      coordinateGuardAt (Term.var language 2) prependOldValues n := by
  intro n
  let v := Term.var language
  let values := fun i => v (S i)
  let f := shiftSubst language 2
  have entry : ∀ i, Term.subst f language (values i) = prependOldValues i := by
    intro i
    rw [Term.subst_var f language (S i), shiftSubst, add_succ (S i) 1,
      add_succ (S i) 0, add_zero (S i)]
    rfl
  rw [shift_twice, coordinateGuard, subst_coordinateGuardAt f values (v 0) n,
    Term.subst_var f language 0]
  exact coordinateGuardAt_congr (fun i => Term.subst f language (values i)) prependOldValues
    (v 2) entry n

end FOL.SetTheory.Reflection

namespace FOL.ZF

open SetTheory

fol_theorem prepend_guard_base (A D : formula) : ZF ⊢
    (A → D) → A ∧ (⊥ → ⊥) → D ∧ (⊥ → ⊥) := by
  pintro head ⟨pair, truth⟩
  pexact ⟨head[pair], truth⟩

fol_theorem prepend_guard_step (A B C D E : formula) : ZF ⊢
    (A → C → D) → (A ∧ B → E) → A ∧ C ∧ B → D ∧ E := by
  pintro transfer prior ⟨pair, top, below⟩
  pexact ⟨transfer[pair, top], prior[⟨pair, below⟩]⟩

extract_witness prepend_guard_base prepend_guard_step

end FOL.ZF

namespace FOL.SetTheory.Reflection

open Formula

def prependGuardProof (tailProof : Nat → Nat) (headProof : Nat) : Nat → Nat :=
  let P := prependPair;
  let head := coordinateValue 0 (Term.var language 0) (Term.var language 1);
  let old := coordinateGuardAt (Term.var language 2) prependOldValues;
  let base := Proof.mp (imp (prependGuard 0) (prependConclusion 0))
    (ZF.prepend_guard_base.witness P head) headProof;
  primrec base (fun i ih =>
    let A := coordinateValue i (Term.var language 2) (prependOldValues i);
    let B := coordinateValue (S i) (Term.var language 0) (prependOldValues i);
    let R := imp (prependGuard (S i)) (prependConclusion (S i));
    let I := imp (prependGuard i) (prependConclusion i);
    let step := ZF.prepend_guard_step.witness P (old i) A B (prependConclusion i);
    Proof.mp R (Proof.mp (imp I R) step (tailProof i)) ih)

theorem prependGuardProof_succ (tailProof : Nat → Nat) (headProof : Nat) : ∀ i,
    let v := Term.var language;
    let A := coordinateValue i (v 2) (prependOldValues i);
    let B := coordinateValue (S i) (v 0) (prependOldValues i);
    let old := coordinateGuardAt (v 2) prependOldValues i;
    let R := imp (prependGuard (S i)) (prependConclusion (S i));
    let I := imp (prependGuard i) (prependConclusion i);
    let step := ZF.prepend_guard_step.witness prependPair old A B (prependConclusion i);
    prependGuardProof tailProof headProof (S i) =
      Proof.mp R (Proof.mp (imp I R) step (tailProof i))
        (prependGuardProof tailProof headProof i) :=
  fun i => rfl

theorem prependGuardProof_correct (tailProof : Nat → Nat) (headProof : Nat) :
    IsProofOf language ZF.isAxiomOf
      (imp prependPair (coordinateValue 0 (Term.var language 0) (Term.var language 1))) headProof →
    (∀ i, IsProofOf language ZF.isAxiomOf (prependCoordinateRule i) (tailProof i)) →
    ∀ n, IsProofOf language ZF.isAxiomOf (imp (prependGuard n) (prependConclusion n))
      (prependGuardProof tailProof headProof n) := by
  intro headCorrect tailCorrect n
  let T := ZF.isAxiomOf
  let P := prependPair
  let v := Term.var language
  let head := coordinateValue 0 (v 0) (v 1)
  let old := coordinateGuardAt (v 2) prependOldValues
  induction n with i ih
  · have rule := ZF.prepend_guard_base.witness_correct P head
    have base : prependGuard 0 = conj P (imp falsum falsum) := rfl
    have exactRule : IsProofOf language T
        (imp (imp P head) (imp (prependGuard 0) (prependConclusion 0)))
        (ZF.prepend_guard_base.witness P head) := by
      rw [base, prependConclusion_zero]
      exact rule
    exact IsProofOf.mp language T (imp P head) (imp (prependGuard 0) (prependConclusion 0))
      (ZF.prepend_guard_base.witness P head) headProof exactRule headCorrect
  · let A := coordinateValue i (v 2) (prependOldValues i)
    let B := coordinateValue (S i) (v 0) (prependOldValues i)
    let R := imp (prependGuard (S i)) (prependConclusion (S i))
    let I := imp (prependGuard i) (prependConclusion i)
    let step := ZF.prepend_guard_step.witness P (old i) A B (prependConclusion i)
    have syntaxEq : R = imp (conj P (conj A (old i))) (conj B (prependConclusion i)) :=
      eq_congr₂ imp (prependGuard_succ i) (prependConclusion_succ i)
    have spec := ZF.prepend_guard_step.witness_correct P (old i) A B (prependConclusion i)
    have rule : IsProofOf language T (imp (prependCoordinateRule i) (imp I R)) step :=
      eq_subst (fun F => IsProofOf language T (imp (prependCoordinateRule i) (imp I F)) step)
        (eq_symm syntaxEq) spec
    let half := Proof.mp (imp I R) step (tailProof i)
    have applied : IsProofOf language T (imp I R) half :=
      IsProofOf.mp language T (prependCoordinateRule i) (imp I R)
        step (tailProof i) rule (tailCorrect i)
    have output : IsProofOf language T R (Proof.mp R half (prependGuardProof tailProof headProof i))
      := IsProofOf.mp language T I R half (prependGuardProof tailProof headProof i) applied ih
    exact eq_subst (fun q => IsProofOf language T R q)
      (eq_symm (prependGuardProof_succ tailProof headProof i)) output

/-- Proofs that prepend preserves the individual coordinates give the new coordinate guard. -/
theorem prependGuard_provable (tailProof : Nat → Nat) :
    (∀ i, IsProofOf language ZF.isAxiomOf (prependCoordinateRule i) (tailProof i)) →
    ∀ n, Provable language ZF.isAxiomOf (imp (prependGuard n) (prependConclusion n)) := by
  intro tailCorrect n
  have head : Provable language ZF.isAxiomOf
      (imp prependPair (coordinateValue 0 (Term.var language 0) (Term.var language 1))) :=
    ZF.coordinateValue_zero_under_pair
  rcases head with ⟨headProof, headCorrect⟩
  exact ⟨prependGuardProof tailProof headProof n,
    prependGuardProof_correct tailProof headProof headCorrect tailCorrect n⟩

theorem prependCoordinate_provable : ∀ i,
    Provable language ZF.isAxiomOf (prependCoordinateRule i) := by
  intro i
  let v := Term.var language
  let T := ZF.isAxiomOf
  let P := packedCoordinate i
  let Q := packedCoordinate (S i)
  let t := Term.shift language 1 (v 0)
  let e := Term.shift language 1 (v 2)
  let y := Term.shift language 1 (v 3)
  let E := equal language (v 0) y
  let old := subst (consSubst (v 0) (consSubst e (shiftSubst language 1))) language P
  let oldBase := subst (consSubst (v 0) (consSubst e (shiftSubst language 0))) language P
  let P' := subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 3))) language P
  let Q' := subst (consSubst (v 0) (consSubst t (shiftSubst language 0))) language Q
  let agreement := fun B => all (ZF.separation.iffCode B E)
  let rule := fun A B => imp prependPair (imp (agreement A) (agreement B))
  have spec : Provable language T (rule old (packedTail P' t (v 0)))
    := ZF.packedTail_value_under_pair P
  have oldEq : old = oldBase :=
    subst_consSubst_two (shiftSubst language 1) (shiftSubst language 0) P e (v 0)
      (bound_packedCoordinate i)
  have newEq : packedTail P' t (v 0) = Q' := by
    have pFixed : P' = P := subst_consSubst_var_zero_one (shiftSubst language 3) P
      (bound_packedCoordinate i)
    have tOne : t = v 1 := Term.shift_var language 1 0
    have qFixed : Q' = Q := by
      change subst (consSubst (v 0) (consSubst t (shiftSubst language 0))) language Q = Q
      rw [tOne]
      exact subst_consSubst_var_zero_one (shiftSubst language 0) Q
        (bound_packedCoordinate (S i))
    exact eq_trans (eq_congr₂ (fun A a => packedTail A a (v 0)) pFixed tOne)
      (eq_trans (eq_symm (packedCoordinate_succ i)) (eq_symm qFixed))
  have normalized : Provable language T (imp prependPair
      (imp (coordinateValue i (v 2) (v 3)) (coordinateValue (S i) (v 0) (v 3)))) :=
    eq_subst (fun A => Provable language T A) (eq_congr₂ rule oldEq newEq) spec
  let value := prependOldValues i
  let third := consSubst value (shiftSubst language 4)
  let second := consSubst (v 2) third
  let first := consSubst (v 1) second
  let f := consSubst (v 0) first
  have atZero : f 0 = v 0 := consSubst_zero (v 0) first
  have atOne : f 1 = v 1 :=
    eq_trans (consSubst_succ (v 0) first 0) (consSubst_zero (v 1) second)
  have atTwo : f 2 = v 2 :=
    eq_trans (consSubst_succ (v 0) first 1)
      (eq_trans (consSubst_succ (v 1) second 0) (consSubst_zero (v 2) third))
  have atThree : f 3 = value :=
    eq_trans (consSubst_succ (v 0) first 2) (eq_trans (consSubst_succ (v 1) second 1)
      (eq_trans (consSubst_succ (v 2) third 0)
        (consSubst_zero value (shiftSubst language 4))))
  have pair : subst f language prependPair = prependPair := by
    change subst f language (orderedPair (v 1) (v 2) (v 0)) = prependPair
    rw [orderedPair.subst f (v 1) (v 2) (v 0), Term.subst_var f language 1,
      Term.subst_var f language 2,
      Term.subst_var f language 0, atOne, atTwo, atZero]
    rfl
  let A := coordinateValue i (v 2) (v 3)
  let B := coordinateValue (S i) (v 0) (v 3)
  have firstEq : subst f language A = coordinateValue i (v 2) value :=
    eq_trans (subst_coordinateValue_var f i 2 3)
      (eq_congr₂ (fun t x => coordinateValue i t x) atTwo atThree)
  have secondEq : subst f language B = coordinateValue (S i) (v 0) value :=
    eq_trans (subst_coordinateValue_var f (S i) 0 3)
      (eq_congr₂ (fun t x => coordinateValue (S i) t x) atZero atThree)
  have same : subst f language (imp prependPair (imp A B)) = prependCoordinateRule i :=
    eq_trans (subst_imp f language prependPair (imp A B))
      (eq_congr₂ imp pair (eq_trans (subst_imp f language A B) (eq_congr₂ imp firstEq secondEq)))
  exact eq_subst (fun F => Provable language T F) same
    (provable_subst T f (imp prependPair (imp A B)) normalized)

theorem lift_shift_one : ∀ i,
    liftSubst (shiftSubst language 1) language 1 i =
      consSubst (Term.var language 0) (shiftSubst language 2) i := by
  let v := Term.var language
  let f := shiftSubst language 1
  let g := consSubst (v 0) (shiftSubst language 2)
  apply nat_cases (fun i => liftSubst f language 1 i = g i)
  · exact liftSubst_of_lt f language 1 0 rfl
  · intro i
    have atSucc : liftSubst f language 1 (S i) = Term.shift language 1 (f i) :=
      liftSubst_add f language 1 i
    rw [atSucc, shiftSubst, Term.shift_var, add_assoc i 1 1]
    rfl

extract_scoped_witness prependCoordinate_provable

end FOL.SetTheory.Reflection

/-! ## Parameter witnesses for reflected Separation

`sectionParameterWitness_of_packing` combines `sectionTest` with `sectionPacking`: for every
constructible domain `d`, it gives a constructible parameter tuple whose section picks out the
elements of `d` satisfying the predicate.
-/

namespace FOL.SetTheory

fol_def sectionPacking over SetTheory (G : formula of 2) : formula :=
  ∀ d, L(d) → ∃ t, L(t) ∧ G(d, t)

fol_def sectionTest over SetTheory (G : formula of 2) (H D : formula of 1)
    (P : formula of 2) : formula :=
  ∀ d t, G(d, t) → D(t) ∧
    ∀ x f, orderedPair x t f → (H(f) ↔ x ∈ d ∧ P(d, x))

fol_def sectionParameterWitness over SetTheory (H D : formula of 1) (P : formula of 2) :
    formula :=
  ∀ d, L(d) → ∃ t, L(t) ∧ D(t) ∧
    ∀ x f, orderedPair x t f → (H(f) ↔ x ∈ d ∧ P(d, x))

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem sectionParameterWitness_of_packing (G : formula of 2) (H D : formula of 1)
    (P : formula of 2) : ZF ⊢ sectionTest G H D P → sectionPacking G →
    sectionParameterWitness H D P := by
  pintro test packed d ld
  pcases packed(d)[ld] with ⟨t, lt, coordinates⟩
  pexact ⟨t, lt, test(d, t)[coordinates]⟩

end FOL.ZF

/-! ## Packing constructible parameters into a tuple -/

namespace FOL.ZF

open SetTheory

fol_theorem packTuple_empty : ZF ⊢ ∃ t, L(t) ∧ (⊥ → ⊥) := by
  pcases exists_constructible_empty with ⟨t, _, lt⟩
  pexists t
  pconstructor
  · pexact lt
  · pintro h
    pexact h

fol_theorem packTuple_of_prepend (P Q : formula of 1) : ZF ⊢ free x |
    (∀ e t, orderedPair x e t → P(e) → Q(t)) →
    (∃ e, L(e) ∧ P(e)) → L(x) → ∃ t, L(t) ∧ Q(t) := by
  pintro transfer ⟨e, le, pe⟩ lx
  pcases orderedPair_exists(x, e) with ⟨t, pair⟩
  pexact ⟨t, orderedPair_constructible(x, e, t)[lx, le, pair], transfer(e, t)[pair, pe]⟩

end FOL.ZF

namespace FOL.SetTheory.Reflection

open Formula

fol_def tupleExists over SetTheory (k : Nat) : formula :=
  ∃ t, L(t) ∧ coordinateGuard 0 k

/-- Start the class premises at position one, leaving position zero for the prepended value. -/
fol_def tailClassGuards over SetTheory : Nat → Nat → formula → formula := fun C n A =>
  ${primrec A (fun i r => fol_formula[SetTheory | ${classAt C (S i)} → ${r}]) n}

theorem guardOpen_succ_eq_tailClassGuards : ∀ C A n,
    guardOpen C (S n) A = tailClassGuards C n (imp (classAt C 0) A) := by
  intro C A n
  induction n with i ih
  · rfl
  · exact eq_congr (imp (classAt C (S i))) ih

theorem shift_guardOpen_eq_tailClassGuards : ∀ C A, bound language C ≤ 1 → ∀ n,
    shift language (guardOpen C n A) = tailClassGuards C n (shift language A) := by
  intro C A h n
  induction n with i ih
  · rfl
  · rw [guardOpen_succ C i A, shift_imp, shift_classAt C i h, ih]
    rfl

fol_def tailClassDistribution over SetTheory (C n : Nat) (A B : formula) : formula :=
  tailClassGuards C n (A → B) → tailClassGuards C n A → tailClassGuards C n B

def tailClassDistributionProof (T : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat :=
  fun C n A B =>
    primrec (Provable.imp_refl.witness language T (imp A B))
      (fun i p => Proof.mp (tailClassDistribution C (S i) A B)
        (Provable.imp_distrib.witness language T (tailClassGuards C i (imp A B))
          (tailClassGuards C i A) (tailClassGuards C i B) (classAt C (S i))) p) n

theorem tailClassDistributionProof_correct (T : Nat → Nat → Nat) : ∀ C n A B,
    IsProofOf language T (tailClassDistribution C n A B)
      (tailClassDistributionProof T C n A B) := by
  intro C n A B
  induction n with i ih
  · exact Provable.imp_refl.witness_correct language T (imp A B)
  · let U := tailClassGuards C i (imp A B)
    let V := tailClassGuards C i A
    let W := tailClassGuards C i B
    let X := classAt C (S i)
    let p := Provable.imp_distrib.witness language T U V W X
    exact IsProofOf.mp language T (tailClassDistribution C i A B)
      (tailClassDistribution C (S i) A B) p (tailClassDistributionProof T C i A B)
      (Provable.imp_distrib.witness_correct language T U V W X) ih

def tailClassLift (T : Nat → Nat → Nat) : Nat → Nat → Nat → Nat → Nat := fun C n A p =>
  primrec p (fun i q =>
    let B := tailClassGuards C i A;
    let D := imp (classAt C (S i)) B;
    Proof.mp D (Provable.implication.witness language T B (classAt C (S i))) q) n

theorem tailClassLift_correct (T : Nat → Nat → Nat) : ∀ C A p,
    IsProofOf language T A p → ∀ n,
    IsProofOf language T (tailClassGuards C n A) (tailClassLift T C n A p) := by
  intro C A p hp n
  induction n with i ih
  · exact hp
  · let B := tailClassGuards C i A
    let X := classAt C (S i)
    let D := imp X B
    exact IsProofOf.mp language T B D (Provable.implication.witness language T B X)
      (tailClassLift T C i A p) (Provable.implication.witness_correct language T B X) ih

def tuplePacking (k : Nat) : Nat :=
  guardOpen L k (tupleExists k)

fol_def tuplePackingStep over SetTheory (k : Nat) : formula :=
  ${shift language (tupleExists k)} → ${L} → tupleExists (S k)

/-- Build tuples by repeatedly inserting one more class assumption and one more coordinate. -/
def tuplePackingProof (stepProof : Nat → Nat) (emptyProof : Nat) : Nat → Nat :=
  primrec emptyProof (fun i p =>
    let T := ZF.isAxiomOf;
    let C := L;
    let A := shift language (tupleExists i);
    let B := imp C (tupleExists (S i));
    let before := tailClassGuards C i A;
    let after := tailClassGuards C i B;
    let source := tuplePacking i;
    let old := substProof (shiftSubst language 1) (bound language source) source p;
    let step := tailClassLift T C i (tuplePackingStep i) (stepProof i);
    let dist := tailClassDistributionProof T C i A B;
    Proof.mp after (Proof.mp (imp before after) dist step) old)

theorem tuplePackingProof_correct (stepProof : Nat → Nat) (emptyProof : Nat) :
    IsProofOf language ZF.isAxiomOf (tupleExists 0) emptyProof →
    (∀ i, IsProofOf language ZF.isAxiomOf (tuplePackingStep i) (stepProof i)) →
    ∀ k, IsProofOf language ZF.isAxiomOf (tuplePacking k) (tuplePackingProof stepProof emptyProof k)
    := by
  intro base steps k
  induction k with i ih
  · exact base
  · let T := ZF.isAxiomOf
    let C := L
    let A := shift language (tupleExists i)
    let B := imp C (tupleExists (S i))
    let before := tailClassGuards C i A
    let after := tailClassGuards C i B
    let source := tuplePacking i
    let rec := tuplePackingProof stepProof emptyProof i
    let old := substProof (shiftSubst language 1) (bound language source) source rec
    let step := tailClassLift T C i (tuplePackingStep i) (stepProof i)
    let dist := tailClassDistributionProof T C i A B
    have certified : IsProofOf language T before old := by
      have h := substProof_correct T (shiftSubst language 1) (bound language source) source rec
        (le_refl (bound language source)) ih
      rw [← shift_eq_subst language source, tuplePacking,
        shift_guardOpen_eq_tailClassGuards C (tupleExists i) bound_L i] at h
      exact h
    have rules : IsProofOf language T (tailClassGuards C i (imp A B)) step :=
      tailClassLift_correct T C (tuplePackingStep i) (stepProof i) (steps i) i
    have implication : IsProofOf language T (imp before after) (Proof.mp (imp before after)
        dist step) :=
      IsProofOf.mp language T _ _ dist step (tailClassDistributionProof_correct T C i A B) rules
    have result := IsProofOf.mp language T before after (Proof.mp (imp before after) dist step)
      old implication certified
    rw [tuplePacking, guardOpen_succ_eq_tailClassGuards C (tupleExists (S i)) i,
      classAt_zero C bound_L]
    exact result

/-- The initial value names the Separation domain. Keep its class guard inside the
quantifier and leave only the other parameter guards outside. -/
theorem sectionPacking_of_tuplePacking : ∀ n,
    Provable language ZF.isAxiomOf (tuplePacking (S n)) →
    Provable language ZF.isAxiomOf (guardOpen L n
      (sectionPacking (coordinateGuard 0 (S n)))) := by
  intro n packed
  let C := L
  exact provable_guardOpenAll ZF.isAxiomOf C (tupleExists (S n)) (classAt_zero C bound_L)
    (fun i => eq_symm (shift_classAt C i bound_L)) n packed

end FOL.SetTheory.Reflection

/-! ## Class adequacy under universal quantification -/

namespace FOL.SetTheory.Reflection

open Formula

theorem subst_insertAtTwo_shift : ∀ A,
    subst insertAtTwo language (shift language A) =
      subst (consSubst (Term.var language 1) (shiftSubst language 2)) language (underOne 1 A)
    := by
  intro A
  let v := Term.var language
  let f := shiftSubst language 1
  let g := consSubst (v 1) (shiftSubst language 2)
  let h := consSubst (v 0) (shiftSubst language 2)
  have same : ∀ j, Term.subst insertAtTwo language (f j) = Term.subst g language (h j) := by
    apply nat_cases (fun j => Term.subst insertAtTwo language (f j) =
      Term.subst g language (h j))
    · exact eq_trans (Term.subst_var insertAtTwo language 1)
        (eq_symm (Term.subst_var g language 0))
    · intro j
      have first : Term.subst insertAtTwo language (f (S j)) = shiftSubst language 3 j := by
        rw [shiftSubst_one (S j), Term.subst_var insertAtTwo language (S (S j))]
        rfl
      have second : Term.subst g language (h (S j)) = shiftSubst language 3 j := by
        change Term.subst g language (shiftSubst language 2 j) = _
        rw [Term.subst_shiftSubst g language 2 j, add_succ j 1,
          consSubst_succ (v 1) (shiftSubst language 2), shiftSubst_tail language 2 1 j]
        rfl
      exact eq_trans first (eq_symm second)
  rw [shift_eq_subst, underOne, subst_comp insertAtTwo f language A, subst_comp g h language A]
  exact subst_congr (fun i => Term.subst insertAtTwo language (f i))
    (fun i => Term.subst g language (h i)) language same A

/-- Body agreement under the coordinate guard, with the new value and the extended tuple
bound in that order. -/
def binderAgreement (G P Q : Nat) : Nat :=
  let v := Term.var language;
  let f := consSubst (v 1) (shiftSubst language 0);
  let pair := orderedPair (v 1) (Term.shift language 2 (v 0)) (v 0);
  let body := ZF.separation.iffCode (underOne 1 P) (subst (consSubst (v 1) (shiftSubst language 2))
    language Q);
  imp G (all (all (imp (subst f language L) (imp pair body))))

theorem classAdequacy_binder (tailProof : Nat → Nat) :
    (∀ i, IsProofOf language ZF.isAxiomOf (prependCoordinateRule i) (tailProof i)) →
    ∀ A, Provable language ZF.isAxiomOf (classAdequacy A) →
      Provable language ZF.isAxiomOf (binderAgreement (coordinateGuard 0 (pred (bound language A)))
        (inL (formulaDescription A)) (underOne 1 (relativize L A))) := by
  intro tailCorrect A child
  let v := Term.var language
  let T := ZF.isAxiomOf
  let C := L
  let m := bound language A
  let n := pred m
  let G := coordinateGuard 0 n
  let P := inL (formulaDescription A)
  let R := relativize C A
  let Q := underOne 1 R
  let f := insertAtTwo
  let g := consSubst (v 1) (shiftSubst language 2)
  let body := ZF.separation.iffCode P (subst g language Q)
  let pointwise := imp (Formula.subst (consSubst (v 1) (shiftSubst language 0)) language L) (imp prependPair body)
  have hp := bound_inL_formulaDescription A
  have hbound : m ≤ S n := by
    rcases zero_or_succ_pred m with hz | hs
    · exact eq_subst (fun k => k ≤ S n) (eq_symm hz) (zero_le (S n))
    · exact eq_subst (fun k => k ≤ S n) (eq_symm hs) (le_refl (S n))
  have extended : Provable language T (imp (coordinateGuard 0 (S n))
      (ZF.separation.iffCode P (shift language R))) :=
    Provable.imp_trans_of_provable language T (coordinateGuard_of_le 0 m (S n) hbound) child
  have packedFixed : subst f language P = P := by
    change subst (consSubst (v 0) (consSubst (v 1) (shiftSubst language 3))) language P = P
    exact OrdinalNumerals.subst_consSubst_var_zero (consSubst (v 1) (shiftSubst language 3)) P hp
  let original := ZF.separation.iffCode P (shift language R)
  have sameBody : subst f language original = body :=
    eq_trans (subst_iffCode f P (shift language R))
      (eq_congr₂ (fun X Y => ZF.separation.iffCode X Y) packedFixed (subst_insertAtTwo_shift R))
  have sameGuard : subst f language (imp (coordinateGuard 0 (S n)) original) =
      imp (prependConclusion n) body :=
    eq_trans (subst_imp f language (coordinateGuard 0 (S n)) original)
      (eq_congr₂ imp (subst_insertAtTwo_coordinateGuard n) sameBody)
  have transported : Provable language T (imp (prependConclusion n) body) :=
    eq_subst (fun F => Provable language T F) sameGuard
      (provable_subst T f (imp (coordinateGuard 0 (S n)) original) extended)
  have prepended : Provable language T (imp (prependGuard n) body) :=
    Provable.imp_trans_of_provable language T (prependGuard_provable tailProof tailCorrect n)
      transported
  have curried : Provable language T (imp prependPair (imp (shift language (shift language G))
      body)) := by
    have premised : Provable language T (imp (conj prependPair (shift language (shift language G)))
        body) := by
      rw [shift_twice_coordinateGuard n]
      exact prepended
    exact Provable.mp language T _ _ (Provable.imp_curry language T prependPair
      (shift language (shift language G)) body) premised
  have under : Provable language T (imp (shift language (shift language G)) pointwise) :=
    Provable.mp language T _ _
      (Provable.imp_imp_right language T (shift language (shift language G))
        (imp prependPair body) (Formula.subst (consSubst (v 1) (shiftSubst language 0)) language L)) (Provable.imp_swap language T curried)
  have lifted : Provable language T (imp G (all (all pointwise))) :=
    provable_all_under G (all pointwise)
      (provable_all_under (shift language G) pointwise under)
  have sameP : underOne 1 P = P :=
    OrdinalNumerals.subst_consSubst_var_zero (shiftSubst language 2) P hp
  rw [binderAgreement, Term.shift_var language 2 0, sameP]
  exact lifted

theorem shift_allInClass : ∀ R, shift language (all (imp L R)) = all (imp L (underOne 1 R)) := by
  intro R
  let v := Term.var language
  let F := liftSubst (shiftSubst language 1) language 1
  let H := consSubst (v 0) (shiftSubst language 2)
  rw [shift_eq_subst, subst_all (shiftSubst language 1), subst_imp F,
    IndexedRows.subst_liftSlots (shiftSubst language 1) 1 L bound_L,
    subst_congr F H language lift_shift_one R]
  rfl

theorem classAdequacy_all (tailProof : Nat → Nat) :
    (∀ i, IsProofOf language ZF.isAxiomOf (prependCoordinateRule i) (tailProof i)) →
    ∀ A, Provable language ZF.isAxiomOf (classAdequacy A) →
      Provable language ZF.isAxiomOf (classAdequacy (all A)) := by
  intro tailCorrect A child
  let G := coordinateGuard 0 (pred (bound language A))
  let P := inL (formulaDescription A)
  let R := relativize L A
  let Q := underOne 1 R
  let conclusion := imp G (ZF.separation.iffCode (allPackedL P (Term.var language 0))
    (all (imp L Q)))
  have rule : Provable language ZF.isAxiomOf (imp (binderAgreement G P Q) conclusion) :=
    ZF.packed_all_iff G P Q
  have body := classAdequacy_binder tailProof tailCorrect A child
  rw [classAdequacy, bound_all, formulaDescription_all A, inL_allDescription,
    allInL_of_bound P (bound_inL_formulaDescription A), relativize_all L A, shift_allInClass]
  exact Provable.mp language ZF.isAxiomOf (binderAgreement G P Q) conclusion rule body

theorem underOne_neg : ∀ R, underOne 1 (neg R) = neg (underOne 1 R) := by
  intro R
  let f := consSubst (Term.var language 0) (shiftSubst language 2)
  change subst f language (imp R falsum) = imp (subst f language R) falsum
  rw [subst_imp f, subst_falsum f]

theorem classAdequacy_ex_of_prepend (tailProof : Nat → Nat) :
    (∀ i, IsProofOf language ZF.isAxiomOf (prependCoordinateRule i) (tailProof i)) →
    ∀ A, Provable language ZF.isAxiomOf (classAdequacy A) →
      Provable language ZF.isAxiomOf (classAdequacy (ex A)) := by
  intro tailCorrect A child
  let G := coordinateGuard 0 (pred (bound language A))
  let P := inL (formulaDescription A)
  let R := relativize L A
  let Q := underOne 1 R
  let conclusion := imp G (ZF.separation.iffCode (exPackedL P (Term.var language 0))
    (neg (all (imp L (neg Q)))))
  have rule : Provable language ZF.isAxiomOf (imp (binderAgreement G P Q) conclusion) :=
    ZF.packed_ex_iff G P Q
  have body := classAdequacy_binder tailProof tailCorrect A child
  rw [classAdequacy, bound_ex, formulaDescription_ex A, inL_exDescription,
    exInL_of_bound P (bound_inL_formulaDescription A), relativize_ex_eq_neg L A, shift_neg,
    shift_allInClass, underOne_neg]
  exact Provable.mp language ZF.isAxiomOf (binderAgreement G P Q) conclusion rule body

end FOL.SetTheory.Reflection

/-! ## Compiling class adequacy proofs by recursion on formulas -/

namespace FOL.SetTheory.Reflection

open Formula

theorem classAdequacy_all_provable : ∀ A, Provable language ZF.isAxiomOf (classAdequacy A) →
    Provable language ZF.isAxiomOf (classAdequacy (all A)) := by
  obtain_witness
    tailRule, tailCorrect from prependCoordinate_provable
  exact classAdequacy_all tailRule tailCorrect

theorem classAdequacy_ex : ∀ A, Provable language ZF.isAxiomOf (classAdequacy A) →
    Provable language ZF.isAxiomOf (classAdequacy (ex A)) := by
  obtain_witness
    tailRule, tailCorrect from prependCoordinate_provable
  exact classAdequacy_ex_of_prepend tailRule tailCorrect

def classProofEqual (proof : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun t s => pair (equal language t s) (proof t s)

def classProofMem (proof : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun j ts => pair (rel language j ts) (proof (unpairLeft ts) (unpairRight ts))

def classProofBinary (op : Nat → Nat → Nat) (proof : Nat → Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat := fun p q =>
  let A := unpairLeft p;
  let B := unpairLeft q;
  pair (op A B) (proof A B (unpairRight p) (unpairRight q))

def classProofUnary (op : Nat → Nat) (proof : Nat → Nat → Nat) : Nat → Nat := fun p =>
  pair (op (unpairLeft p)) (proof (unpairLeft p) (unpairRight p))

def classAdequacyRec (zeroProof truthProof : Nat) (eqProof memProof : Nat → Nat → Nat)
    (impProof conjProof disjProof : Nat → Nat → Nat → Nat → Nat)
    (allProof exProof : Nat → Nat → Nat) : Nat → Nat :=
  Formula.rec (classProofEqual eqProof) (classProofMem memProof)
    (classProofBinary imp impProof) (classProofBinary conj conjProof)
    (classProofBinary disj disjProof)
    (classProofUnary all allProof) (classProofUnary ex exProof)
    language (pair falsum zeroProof) (pair verum truthProof)

theorem classAdequacyRec_source (zeroProof truthProof : Nat) (eqProof memProof : Nat → Nat → Nat)
    (impProof conjProof disjProof : Nat → Nat → Nat → Nat → Nat)
    (allProof exProof : Nat → Nat → Nat) :
    ∀ A, unpairLeft (classAdequacyRec zeroProof truthProof eqProof memProof
      impProof conjProof disjProof allProof exProof A) = A := by
  let rec := classAdequacyRec zeroProof truthProof eqProof memProof
      impProof conjProof disjProof allProof exProof
  have recId : ∀ A d, unpairLeft (rec A) = A := by
    apply Formula.induction_eq (fun A d => unpairLeft (rec A)) (fun A d => A) language
    · intro d
      rw [classAdequacyRec, Formula.rec_falsum _ _ _ _ _ _ _ language _ _, unpairLeft_pair]
    · intro d
      rw [classAdequacyRec, Formula.rec_verum _ _ _ _ _ _ _ language _ _, unpairLeft_pair]
    · intro t s d
      rw [classAdequacyRec, Formula.rec_equal _ _ _ _ _ _ _ language _ _ t s, classProofEqual,
        unpairLeft_pair]
    · intro j ts d hj
      rw [classAdequacyRec, Formula.rec_rel _ _ _ _ _ _ _ language _ _ j ts hj, classProofMem,
        unpairLeft_pair]
    · intro A B d hA hB
      rw [classAdequacyRec, Formula.rec_imp _ _ _ _ _ _ _ language _ _ A B,
        classProofBinary, unpairLeft_pair]
      exact eq_congr₂ imp hA hB
    · intro A B d hA hB
      rw [classAdequacyRec, Formula.rec_conj _ _ _ _ _ _ _ language _ _ A B,
        classProofBinary, unpairLeft_pair]
      exact eq_congr₂ conj hA hB
    · intro A B d hA hB
      rw [classAdequacyRec, Formula.rec_disj _ _ _ _ _ _ _ language _ _ A B,
        classProofBinary, unpairLeft_pair]
      exact eq_congr₂ disj hA hB
    · intro A d hA
      rw [classAdequacyRec, Formula.rec_all _ _ _ _ _ _ _ language _ _ A,
        classProofUnary, unpairLeft_pair]
      exact eq_congr all hA
    · intro A d hA
      rw [classAdequacyRec, Formula.rec_ex _ _ _ _ _ _ _ language _ _ A,
        classProofUnary, unpairLeft_pair]
      exact eq_congr ex hA
  intro A
  exact recId A 0

theorem classAdequacyRec_correct (zeroProof truthProof : Nat) (eqProof memProof : Nat → Nat → Nat)
    (impProof conjProof disjProof : Nat → Nat → Nat → Nat → Nat)
    (allProof exProof : Nat → Nat → Nat) :
    IsProofOf language ZF.isAxiomOf (classAdequacy falsum) zeroProof →
    IsProofOf language ZF.isAxiomOf (classAdequacy verum) truthProof →
    (∀ i j, IsProofOf language ZF.isAxiomOf (classAdequacy (equal language
      (Term.var language i) (Term.var language j))) (eqProof i j)) →
    (∀ i j, IsProofOf language ZF.isAxiomOf (classAdequacy (ZF.separation.member i j))
      (memProof i j)) →
    (∀ A B p, IsProofOf language ZF.isAxiomOf (classAdequacy A) p →
      ∀ q, IsProofOf language ZF.isAxiomOf (classAdequacy B) q →
      IsProofOf language ZF.isAxiomOf (classAdequacy (imp A B)) (impProof A B p q)) →
    (∀ A B p, IsProofOf language ZF.isAxiomOf (classAdequacy A) p →
      ∀ q, IsProofOf language ZF.isAxiomOf (classAdequacy B) q →
      IsProofOf language ZF.isAxiomOf (classAdequacy (conj A B)) (conjProof A B p q)) →
    (∀ A B p, IsProofOf language ZF.isAxiomOf (classAdequacy A) p →
      ∀ q, IsProofOf language ZF.isAxiomOf (classAdequacy B) q →
      IsProofOf language ZF.isAxiomOf (classAdequacy (disj A B)) (disjProof A B p q)) →
    (∀ A p, IsProofOf language ZF.isAxiomOf (classAdequacy A) p →
      IsProofOf language ZF.isAxiomOf (classAdequacy (all A)) (allProof A p)) →
    (∀ A p, IsProofOf language ZF.isAxiomOf (classAdequacy A) p →
      IsProofOf language ZF.isAxiomOf (classAdequacy (ex A)) (exProof A p)) →
    ∀ A, IsProofOf language ZF.isAxiomOf (classAdequacy A)
      (unpairRight (classAdequacyRec zeroProof truthProof eqProof memProof
      impProof conjProof disjProof allProof exProof A)) := by
  intro zeroCorrect truthCorrect eqCorrect memCorrect impCorrect conjCorrect disjCorrect
    allCorrect exCorrect
  let rec := classAdequacyRec zeroProof truthProof eqProof memProof
      impProof conjProof disjProof allProof exProof
  let T := ZF.isAxiomOf
  have code := classAdequacyRec_source zeroProof truthProof eqProof memProof
      impProof conjProof disjProof allProof exProof
  intro A
  induction A using Formula.induction_of_bool _ language (by decide)
  · rw [classAdequacyRec, Formula.rec_falsum _ _ _ _ _ _ _ language _ _, unpairRight_pair]
    exact zeroCorrect
  · rw [classAdequacyRec, Formula.rec_verum _ _ _ _ _ _ _ language _ _, unpairRight_pair]
    exact truthCorrect
  · intro t s
    rw [classAdequacyRec, Formula.rec_equal _ _ _ _ _ _ _ language _ _ t s, classProofEqual,
      unpairRight_pair]
    have typed := eqCorrect t s
    rw [var_eq_index t, var_eq_index s] at typed
    exact typed
  · intro j ts hj
    rw [classAdequacyRec, Formula.rec_rel _ _ _ _ _ _ _ language _ _ j ts hj, classProofMem,
      unpairRight_pair]
    have typed := memCorrect (unpairLeft ts) (unpairRight ts)
    rw [ZF.separation.member, var_eq_index (unpairLeft ts), var_eq_index (unpairRight ts),
      pair_unpair ts] at typed
    rw [eq_mem_of_isRelation j hj]
    exact typed
  · intro A B hA hB
    rw [classAdequacyRec, Formula.rec_imp _ _ _ _ _ _ _ language _ _ A B, classProofBinary,
      unpairRight_pair]
    change IsProofOf language T (classAdequacy (imp A B))
      (impProof (unpairLeft (rec A)) (unpairLeft (rec B)) (unpairRight (rec A))
        (unpairRight (rec B)))
    rw [code A, code B]
    exact impCorrect A B (unpairRight (rec A)) hA (unpairRight (rec B)) hB
  · intro A B hA hB
    rw [classAdequacyRec, Formula.rec_conj _ _ _ _ _ _ _ language _ _ A B,
      classProofBinary, unpairRight_pair]
    change IsProofOf language T (classAdequacy (conj A B))
      (conjProof (unpairLeft (rec A)) (unpairLeft (rec B))
        (unpairRight (rec A)) (unpairRight (rec B)))
    rw [code A, code B]
    exact conjCorrect A B (unpairRight (rec A)) hA (unpairRight (rec B)) hB
  · intro A B hA hB
    rw [classAdequacyRec, Formula.rec_disj _ _ _ _ _ _ _ language _ _ A B,
      classProofBinary, unpairRight_pair]
    change IsProofOf language T (classAdequacy (disj A B))
      (disjProof (unpairLeft (rec A)) (unpairLeft (rec B))
        (unpairRight (rec A)) (unpairRight (rec B)))
    rw [code A, code B]
    exact disjCorrect A B (unpairRight (rec A)) hA (unpairRight (rec B)) hB
  · intro A hA
    rw [classAdequacyRec, Formula.rec_all _ _ _ _ _ _ _ language _ _ A, classProofUnary,
      unpairRight_pair]
    change IsProofOf language T (classAdequacy (all A))
      (allProof (unpairLeft (rec A)) (unpairRight (rec A)))
    rw [code A]
    exact allCorrect A (unpairRight (rec A)) hA
  · intro A hA
    rw [classAdequacyRec, Formula.rec_ex _ _ _ _ _ _ _ language _ _ A,
      classProofUnary, unpairRight_pair]
    change IsProofOf language T (classAdequacy (ex A))
      (exProof (unpairLeft (rec A)) (unpairRight (rec A)))
    rw [code A]
    exact exCorrect A (unpairRight (rec A)) hA

extract_scoped_witness classAdequacy_falsum classAdequacy_equal classAdequacy_mem
  classAdequacy_imp classAdequacy_all_provable classAdequacy_conj
  classAdequacy_disj classAdequacy_ex

/-- For every formula code, ZF proves class agreement under the coordinate premises. -/
theorem classAdequacy_provable : ∀ A, Provable language ZF.isAxiomOf (classAdequacy A) := by
  obtain_witness
    zeroProof, zeroCorrect from classAdequacy_falsum
    eqProof, eqCorrect from classAdequacy_equal
    memProof, memCorrect from classAdequacy_mem
    impProof, impCorrect from classAdequacy_imp
    allProof, allCorrect from classAdequacy_all_provable
    conjProof, conjCorrect from classAdequacy_conj
    disjProof, disjCorrect from classAdequacy_disj
    exProof, exCorrect from classAdequacy_ex
  rcases classAdequacy_verum with ⟨truthProof, truthCorrect⟩
  intro A
  let p := unpairRight (classAdequacyRec zeroProof truthProof eqProof memProof
      impProof conjProof disjProof allProof exProof A)
  exact ⟨p, classAdequacyRec_correct zeroProof truthProof eqProof memProof
      impProof conjProof disjProof allProof exProof
    zeroCorrect truthCorrect eqCorrect memCorrect impCorrect conjCorrect disjCorrect
    allCorrect exCorrect A⟩

end FOL.SetTheory.Reflection

end
