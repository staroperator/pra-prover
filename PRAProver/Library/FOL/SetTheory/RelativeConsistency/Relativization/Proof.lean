module

public import PRAProver.Library.FOL.Common.Subtheory
public import PRAProver.Library.FOL.SetTheory.Defs.Language

/-!
# Syntactic class relativization of first-order proofs

This module implements constructive proof translation in PRA for relativizing derivations in
the membership language to a unary class formula `C`. Given any proof tree `p` of a formula
`A`, it translates every node of `p` into a proof of `A^C` guarded by class-membership
premises `C(x_i)` for the free variables of `A`.

`FOL.SetTheory.relativize` translates formulas by restricting every quantifier to `C`. The
middle sections construct proofs that add, reorder, and discharge class-membership premises,
substitute terms simultaneously, and prove the guarded relativization of every logical and
equality axiom. The main result is `translateProof_correct`: given guarded proofs of the theory
axioms and a proof that `C` has a member, `translateProof` turns any proof tree into a guarded
relativized proof tree.
-/

@[expose] public section

pra

/-! ## Class relativization in the membership language -/

namespace FOL.SetTheory

/-- `relativize C A` translates the formula code `A` using the class formula code `C`.
For a class predicate, `C` may use only free variable `0` (`Formula.bound language C ≤ 1`).
Each copy of `C` sits in the body of the quantifier it guards, where that quantifier binds
its free variable `0`. Quantifiers already inside `C` stay as written. -/
def relativize : Nat → Nat → Nat := fun C =>
  Formula.rec (Formula.equal language) (Formula.rel language) Formula.imp
    (fun A => Formula.all (Formula.imp C A)) language Formula.falsum

theorem relativize_falsum : ∀ C, relativize C Formula.falsum = Formula.falsum :=
  fun C => Formula.rec_falsum (Formula.equal language) (Formula.rel language) Formula.imp
    (fun A => Formula.all (Formula.imp C A)) language Formula.falsum

theorem relativize_equal : ∀ C t u,
    relativize C (Formula.equal language t u) = Formula.equal language t u :=
  fun C => Formula.rec_equal (Formula.equal language) (Formula.rel language) Formula.imp
    (fun A => Formula.all (Formula.imp C A)) language Formula.falsum

theorem relativize_rel_of_isRelation : ∀ C j xs, Language.IsRelation language j →
    relativize C (Formula.rel language j xs) = Formula.rel language j xs :=
  fun C => Formula.rec_rel (Formula.equal language) (Formula.rel language) Formula.imp
    (fun A => Formula.all (Formula.imp C A)) language Formula.falsum

theorem relativize_rel : ∀ C j xs, j < Language.relationCount language →
    relativize C (Formula.rel language j xs) = Formula.rel language j xs :=
  fun C j xs hj => relativize_rel_of_isRelation C j xs (Language.isRelation_of_lt language j hj)

theorem relativize_imp : ∀ C A B,
    relativize C (Formula.imp A B) = Formula.imp (relativize C A) (relativize C B) :=
  fun C => Formula.rec_imp (Formula.equal language) (Formula.rel language) Formula.imp
    (fun A => Formula.all (Formula.imp C A)) language Formula.falsum

theorem relativize_all : ∀ C A,
    relativize C (Formula.all A) = Formula.all (Formula.imp C (relativize C A)) :=
  fun C => Formula.rec_all (Formula.equal language) (Formula.rel language) Formula.imp
    (fun A => Formula.all (Formula.imp C A)) language Formula.falsum

open Formula

theorem relativize_neg : ∀ C A, relativize C (neg A) = neg (relativize C A) := by
  intro C A
  change relativize C (imp A falsum) = imp (relativize C A) falsum
  rw [relativize_imp C A falsum, relativize_falsum C]

/-- Existence under a class guard, expressed using the universal quantifier. -/
def existsInClass : Nat → Nat → Nat := fun C A => neg (all (imp C (neg A)))

theorem relativize_ex : ∀ C A, relativize C (ex A) = existsInClass C (relativize C A) := by
  intro C A
  rw [ex, relativize_neg C, relativize_all C, relativize_neg C]
  rfl

theorem relativize_conj : ∀ C A B,
    relativize C (conj A B) = conj (relativize C A) (relativize C B) := by
  intro C A B
  rw [conj, relativize_neg C, relativize_imp C, relativize_neg C]
  rfl

theorem relativize_all_all : ∀ C A,
    relativize C (Formula.all (Formula.all A)) =
      Formula.all (Formula.imp C (Formula.all (Formula.imp C (relativize C A)))) := by
  intro C A
  rw [relativize_all C (Formula.all A), relativize_all C A]

/-- A capture-avoiding substitution commutes with relativization if it fixes the guard beneath
each positive number of enclosing binders. -/
theorem relativize_subst (f : Nat → Nat) : ∀ C,
    (∀ d, Formula.subst (liftSubst f language (S d)) language C = C) →
    ∀ A, relativize C (Formula.subst f language A) =
      Formula.subst f language (relativize C A) := by
  intro C hC A
  let g := liftSubst f language
  have commute : ∀ B d, relativize C (Formula.substWithDepth g language B d) =
      Formula.substWithDepth g language (relativize C B) d := by
    apply Formula.induction_eq (fun A d => relativize C (Formula.substWithDepth g language A d))
      (fun A d => Formula.substWithDepth g language (relativize C A) d) language
    · intro d
      rw [Formula.substWithDepth_falsum g, relativize_falsum C, Formula.substWithDepth_falsum g]
    · intro t u d
      rw [Formula.substWithDepth_equal g, relativize_equal C, relativize_equal C,
        Formula.substWithDepth_equal g]
    · intro j xs d hj
      rw [Formula.substWithDepth_rel g language j xs d hj, relativize_rel_of_isRelation C j _ hj,
        relativize_rel_of_isRelation C j xs hj, Formula.substWithDepth_rel g language j xs d hj]
    · intro A B d hA hB
      rw [Formula.substWithDepth_imp g, relativize_imp C, relativize_imp C,
        Formula.substWithDepth_imp g, hA, hB]
    · intro A d hA
      rw [Formula.substWithDepth_all g, relativize_all C, relativize_all C,
        Formula.substWithDepth_all g, Formula.substWithDepth_imp g,
        Formula.substWithDepth_liftSubst f language C (S d), hC d, hA]
  exact commute A 0

/-- Capture-avoiding substitution commutes with relativization by a class predicate whose
only allowed free variable is the one tested by the guard. -/
theorem relativize_subst_of_bound_le_one (f : Nat → Nat) : ∀ C,
    Formula.bound language C ≤ 1 → ∀ A,
    relativize C (Formula.subst f language A) =
      Formula.subst f language (relativize C A) := by
  intro C hC
  let g := liftSubst f language
  have fixedTerm : ∀ t d, Term.bound language t ≤ d →
      Term.subst (g d) language t = t := by
    apply Term.cases (fun t => ∀ d, Term.bound language t ≤ d →
      Term.subst (g d) language t = t) language
    · intro j hj
      exact false_elim (not_isConstant j hj)
    · intro i d hi
      rw [Term.bound_var language i] at hi
      rw [Term.subst_var (g d), liftSubst_of_lt f language d i hi]
    · intro j xs hj
      exact false_elim (not_isFunction j hj)
  have fixed : ∀ B d, Formula.bound language B ≤ d →
      Formula.substWithDepth g language B d = B := by
    let test := fun B d => ite (leb (Formula.bound language B) d)
      (eqb (Formula.substWithDepth g language B d) B) 1
    apply Formula.inductionWithDepth_of_bool (fun B d => Formula.bound language B ≤ d →
      Formula.substWithDepth g language B d = B) test language
    · intro B d
      change (¬ ite (leb (Formula.bound language B) d)
        (eqb (Formula.substWithDepth g language B d) B) 1 = 0) ↔
        (Formula.bound language B ≤ d → Formula.substWithDepth g language B d = B)
      by_cases h : Formula.bound language B ≤ d
      · rw [and_right (leb_eq_one (Formula.bound language B) d) h, ite_succ]
        constructor
        · intro hEq _
          by_contra hn
          exact hEq (and_right (eqb_eq_zero _ _) hn)
        · intro hEq hn
          exact and_left (eqb_eq_zero _ _) hn (hEq h)
      · rw [and_right (leb_eq_zero (Formula.bound language B) d) h, ite_zero]
        constructor
        · intro _ hb
          exact false_elim (h hb)
        · intro _
          exact succ_ne_zero 0
    · intro d _
      exact Formula.substWithDepth_falsum g language d
    · intro t u d h
      rw [Formula.bound_equal language] at h
      rw [Formula.substWithDepth_equal g,
        fixedTerm t d (le_trans _ _ _ (le_max_left _ _) h),
        fixedTerm u d (le_trans _ _ _ (le_max_right _ _) h)]
    · intro j xs d hj h
      have hj0 := eq_mem_of_isRelation j hj
      rw [hj0, ← pair_unpair xs] at h
      rw [Formula.bound_rel language language.mem _ isRelation_mem, mem_arity,
        Tuple.map_two (Term.bound language), Tuple.max_two] at h
      rw [hj0, ← pair_unpair xs,
        Formula.substWithDepth_rel g language language.mem _ d isRelation_mem,
        mem_arity, Tuple.map_two (Term.subst (g d) language),
        fixedTerm (unpairLeft xs) d (le_trans _ _ _ (le_max_left _ _) h),
        fixedTerm (unpairRight xs) d (le_trans _ _ _ (le_max_right _ _) h)]
    · intro B D d hB hD h
      rw [Formula.bound_imp language] at h
      rw [Formula.substWithDepth_imp g,
        hB d (le_refl d) (le_trans _ _ _ (le_max_left _ _) h),
        hD d (le_refl d) (le_trans _ _ _ (le_max_right _ _) h)]
    · intro B d hB h
      rw [Formula.bound_all language] at h
      have hb : Formula.bound language B ≤ S d := by
        rcases zero_or_succ_pred (Formula.bound language B) with hz | hs
        · rw [hz]
          exact zero_le (S d)
        · rw [hs]
          exact and_right (succ_le_succ _ _) h
      rw [Formula.substWithDepth_all g, hB (S d) (le_refl (S d)) hb]
  apply relativize_subst f C
  intro d
  rw [← Formula.substWithDepth_liftSubst f language C (S d)]
  exact fixed C (S d) (le_trans _ _ _ hC (and_right (succ_le_succ 0 d) (zero_le d)))

end FOL.SetTheory

/-! ## Free variables of a relativized formula

`bound_relativize`: relativizing to a class that uses only free variable `0` preserves the
free-variable bound of a formula.
-/

namespace FOL.SetTheory

open Formula

theorem bound_relativize : ∀ C, bound language C ≤ 1 →
    ∀ A, bound language (relativize C A) = bound language A := by
  intro C hc
  have underBinder : ∀ b, pred (max (bound language C) b) = pred b := by
    intro b
    rcases zero_or_succ_pred b with zero | succ
    · rw [zero, max_of_ge _ _ (zero_le _)]
      rcases lt_or_eq_of_le _ 1 hc with lt | eq
      · rw [le_zero _ (and_left (lt_succ _ 0) lt)]
      · rw [eq]
        rfl
    · have one : 1 ≤ S (pred b) := and_right (succ_le_succ 0 (pred b)) (zero_le _)
      rw [succ, max_of_le _ _ (le_trans _ _ _ hc one)]
  have same : ∀ A d, bound language (relativize C A) = bound language A := by
    apply Formula.induction_eq (fun A d => bound language (relativize C A))
      (fun A d => bound language A) language
    · intro d
      rw [relativize_falsum C]
    · intro t u d
      rw [relativize_equal C]
    · intro j xs d hj
      rw [relativize_rel_of_isRelation C j xs hj]
    · intro A B d hA hB
      rw [relativize_imp C, bound_imp, bound_imp language A B, hA, hB]
    · intro A d hA
      rw [relativize_all C, bound_all, bound_imp, bound_all language A, hA, underBinder]
  exact fun A => same A 0

end FOL.SetTheory

/-! ## Relativizing formulas to a set variable

`relativizeToSet` restricts every quantifier of a formula to the members of the set in the new
free variable `0`.
-/

namespace FOL.SetTheory

open Formula

/-- Exchange variables 0 and 1 and leave the other free variables in their original slots. -/
def swap01 : Nat → Nat :=
  consSubst (Term.var language 1) (consSubst (Term.var language 0) (shiftSubst language 2))

/-- The guard for a bound variable in slot 0 and the domain in slot 1. -/
def setGuard : Nat :=
  rel language language.mem (pair (Term.var language 0) (Term.var language 1))

def shiftEquality : Nat → Nat → Nat := fun t u =>
  equal language (Term.shift language 1 t) (Term.shift language 1 u)

def shiftRelation : Nat → Nat → Nat := fun j xs =>
  rel language j (Tuple.map (Term.shift language 1) (Language.relationSymbolArity language j) xs)

def allInSet : Nat → Nat := fun A => all (imp setGuard (subst swap01 language A))

/-- Relativize a formula to the set in the new free variable slot 0. -/
def relativizeToSet : Nat → Nat :=
  Formula.rec shiftEquality shiftRelation imp allInSet language falsum

theorem relativizeToSet_falsum : relativizeToSet falsum = falsum :=
  Formula.rec_falsum shiftEquality shiftRelation imp allInSet language falsum

theorem relativizeToSet_equal : ∀ t u, relativizeToSet (equal language t u) =
    equal language (Term.shift language 1 t) (Term.shift language 1 u) :=
  Formula.rec_equal shiftEquality shiftRelation imp allInSet language falsum

theorem relativizeToSet_rel_of_isRelation : ∀ j xs, Language.IsRelation language j →
    relativizeToSet (rel language j xs) = rel language j
      (Tuple.map (Term.shift language 1) (Language.relationSymbolArity language j) xs) :=
  Formula.rec_rel shiftEquality shiftRelation imp allInSet language falsum

theorem relativizeToSet_imp : ∀ A B, relativizeToSet (imp A B) =
    imp (relativizeToSet A) (relativizeToSet B) :=
  Formula.rec_imp shiftEquality shiftRelation imp allInSet language falsum

theorem relativizeToSet_all : ∀ A, relativizeToSet (all A) =
    all (imp setGuard (subst swap01 language (relativizeToSet A))) :=
  Formula.rec_all shiftEquality shiftRelation imp allInSet language falsum

theorem swap01_zero : swap01 0 = Term.var language 1 :=
  consSubst_zero (Term.var language 1) (consSubst (Term.var language 0) (shiftSubst language 2))

theorem swap01_one : swap01 1 = Term.var language 0 :=
  eq_trans (consSubst_succ (Term.var language 1)
      (consSubst (Term.var language 0) (shiftSubst language 2)) 0)
    (consSubst_zero (Term.var language 0) (shiftSubst language 2))

theorem swap01_succ_succ : ∀ i, swap01 (S (S i)) = Term.var language (S (S i)) := by
  intro i
  exact eq_trans
    (consSubst_succ (Term.var language 1)
      (consSubst (Term.var language 0) (shiftSubst language 2)) (S i))
    (eq_trans (consSubst_succ (Term.var language 0) (shiftSubst language 2) i)
      (eq_congr (Term.var language)
        (eq_trans (add_succ i 1)
          (eq_congr S (eq_trans (add_succ i 0) (eq_congr S (add_zero i)))))))

/-- In a quantified equality the bound variable stays in slot 0. The old free variable
moves to slot `i + 2` in the body so that the domain can occupy slot 1. -/
theorem relativizeToSet_all_equal_var : ∀ i,
    relativizeToSet (all (equal language (Term.var language 0) (Term.var language (S i)))) =
      all (imp setGuard (equal language (Term.var language 0) (Term.var language (S (S i))))) := by
  intro i
  rw [relativizeToSet_all (equal language (Term.var language 0) (Term.var language (S i))),
    relativizeToSet_equal (Term.var language 0) (Term.var language (S i)),
    Term.shift_var language 1 0, Term.shift_var language 1 (S i),
    zero_add 1, add_succ (S i) 0, add_zero (S i),
    subst_equal swap01 language (Term.var language 1) (Term.var language (S (S i))),
    Term.subst_var swap01 language 1, Term.subst_var swap01 language (S (S i)),
    swap01_one, swap01_succ_succ i]

end FOL.SetTheory

/-! ## Rotating free-variable class guards

`guardRotateProof` moves free position `m` of a derivation to position zero by generalizing and
instantiating the first `m + 1` positions.
-/

namespace FOL.SetTheory

open Formula

namespace GuardRotation

/-- The first argument is a variable at position zero. Each subsequent argument is
the next variable in descending order. -/
def argument : Nat → Nat → Nat := fun m i =>
  Term.var language (ite i (S (m - i)) 0)

/-- After `n` instantiations, a position below `n` receives its argument in reverse order.
A higher position moves down by `n`. -/
def substitution : Nat → Nat → Nat → Nat := fun m n j =>
  ite (ltb j n) (argument m (n - S j)) (Term.var language (j - n))

theorem substitution_zero : ∀ m j, substitution m 0 j = Term.var language j := by
  intro m j
  rw [substitution, ltb_eq_zero_of_ge j 0 (zero_le j), ite_zero, sub_zero]

theorem substitution_succ : ∀ m n j,
    substitution m (S n) j = consSubst (argument m n) (substitution m n) j := by
  intro m n j
  rcases zero_or_succ_pred j with hz | hs
  · rw [hz, consSubst_zero (argument m n) (substitution m n), substitution]
    have h := and_right (ltb_eq_one 0 (S n)) (and_right (lt_succ 0 n) (zero_le n))
    rw [h, ite_succ, succ_sub_succ, sub_zero]
  · rw [hs, consSubst_succ (argument m n) (substitution m n)]
    let i := pred j
    have comparison : ltb (S i) (S n) = ltb i n :=
      eq_congr isZero (succ_sub_succ (S i) n)
    change ite (ltb (S i) (S n)) (argument m (S n - S (S i)))
      (Term.var language (S i - S n)) = substitution m n i
    rw [comparison, succ_sub_succ, succ_sub_succ]
    rfl

def generalize : Nat → Nat → Nat → Nat := fun n A p =>
  primrec p (fun i q => Proof.gen (allN i A) q) n

theorem generalize_correct (T : Nat → Nat) : ∀ A p,
    IsProofOf language T A p → ∀ n,
    IsProofOf language T (allN n A) (generalize n A p) := by
  intro A p hp n
  induction n with
  | zero => exact hp
  | succ i ih => exact IsProofOf.gen language T (allN i A) (generalize i A p) ih

def instantiateOne : Nat → Nat → Nat → Nat := fun A t p =>
  let B := instantiate language A t;
  Proof.mp B (Proof.axiom (imp (all A) B)) p

theorem instantiateOne_correct (T : Nat → Nat) : ∀ A t p,
    IsProofOf language T (all A) p →
    IsProofOf language T (instantiate language A t) (instantiateOne A t p) := by
  intro A t p hp
  let B := instantiate language A t
  let I := imp (all A) B
  have ax : IsProofOf language T I (Proof.axiom I) :=
    ⟨isProof_axiom language T I (isLogicalAxiom_of_instantiate language A t),
      Proof.conclusion_axiom I⟩
  exact IsProofOf.mp language T (all A) B (Proof.axiom I) p ax hp

def applyArguments : Nat → Nat → Nat → Nat → Nat := fun m A p n =>
  primrec p (fun i q =>
    let B := allN (S m - S i) A;
    let D := subst (liftSubst (substitution m i) language 1) language B;
    instantiateOne D (argument m i) q) n

theorem applyArguments_correct (T : Nat → Nat) : ∀ m A p,
    IsProofOf language T (allN (S m) A) p → ∀ n, n ≤ S m →
    IsProofOf language T (subst (substitution m n) language (allN (S m - n) A))
      (applyArguments m A p n) := by
  intro m A p hp n
  induction n with
  | zero =>
    intro _
    rw [sub_zero,
      subst_congr (substitution m 0) (Term.var language) language (substitution_zero m), subst_id]
    exact hp
  | succ i ih =>
    intro hi
    let B := allN (S m - S i) A
    let D := subst (liftSubst (substitution m i) language 1) language B
    let pᵢ := applyArguments m A p i
    have proofBefore := ih (le_trans i (S i) (S m) (le_succ_self i) hi)
    have body : all B = allN (S m - i) A :=
      eq_congr (fun j => allN j A) (succ_sub_succ_eq_sub (S m) i hi)
    rw [← body, subst_all (substitution m i) language B] at proofBefore
    have proofAfter := instantiateOne_correct T D (argument m i) pᵢ proofBefore
    rw [instantiate_subst_liftSubst (substitution m i) language B (argument m i)] at proofAfter
    rw [subst_congr (substitution m (S i)) (consSubst (argument m i) (substitution m i))
      language (substitution_succ m i) B]
    exact proofAfter

end GuardRotation

/-- Move variable position `m` to zero and increment all preceding indices. Positions
above `m` move down by `m + 1`. -/
def guardRotate : Nat → Nat → Nat := fun m => GuardRotation.substitution m (S m)

theorem guardRotate_last : ∀ m, guardRotate m m = Term.var language 0 := by
  intro m
  rw [guardRotate, GuardRotation.substitution, and_right (ltb_eq_one m (S m)) (lt_succ_self m),
    ite_succ, succ_sub_succ, sub_self m]
  rfl

theorem guardRotate_below : ∀ m i, i < m → guardRotate m i = Term.var language (S i) := by
  intro m i hi
  have hlt := lt_of_lt_of_le i m (S m) hi (le_succ_self m)
  have hle := le_of_lt i m hi
  have hne : ¬ m - i = 0 := by
    intro hz
    have he := sub_add_cancel_of_le m i hle
    rw [hz, zero_add] at he
    rw [he] at hi
    exact not_lt_self m hi
  rw [guardRotate, GuardRotation.substitution, and_right (ltb_eq_one i (S m)) hlt, ite_succ,
    succ_sub_succ, GuardRotation.argument, ite_of_ne_zero _ _ _ hne, sub_sub_cancel m i hle]

/-- Rotate the first `m + 1` free positions of a proof by generalizing and instantiating them. -/
def guardRotateProof : Nat → Nat → Nat → Nat := fun m A p =>
  GuardRotation.applyArguments m A (GuardRotation.generalize (S m) A p) (S m)

theorem guardRotateProof_correct (T : Nat → Nat) : ∀ m A p,
    IsProofOf language T A p →
    IsProofOf language T (subst (guardRotate m) language A) (guardRotateProof m A p) := by
  intro m A p hp
  have h := GuardRotation.applyArguments_correct T m A (GuardRotation.generalize (S m) A p)
    (GuardRotation.generalize_correct T A p hp (S m)) (S m) (le_refl (S m))
  rw [sub_self, allN_zero] at h
  exact h

end FOL.SetTheory

/-! ## Relativization with assumptions on free variables

`guardOpen C n A` puts the class-membership premises for the first `n` free positions around
`A`, and `guarded C n A` puts them around `A^C`.
-/

namespace FOL.SetTheory

open Formula

/-- The class formula at free variable position `i`. -/
def classAt : Nat → Nat → Nat :=
  fun C i => instantiate language C (Term.var language i)

/-- Put the class premises for positions zero through `n - 1` around `A`, starting with
position zero and putting each successive premise outside the previous ones. -/
def guardOpen : Nat → Nat → Nat → Nat :=
  fun C n A => primrec A (fun i r => imp (classAt C i) r) n

theorem guardOpen_zero : ∀ C A, guardOpen C 0 A = A :=
  fun C A => rfl

theorem guardOpen_succ : ∀ C n A,
    guardOpen C (S n) A = imp (classAt C n) (guardOpen C n A) :=
  fun C n A => rfl

/-- Translate the quantifiers of `A`, and add class premises for the first `n` free positions. -/
def guarded : Nat → Nat → Nat → Nat :=
  fun C n A => guardOpen C n (relativize C A)

theorem guarded_zero : ∀ C A, guarded C 0 A = relativize C A :=
  fun C A => rfl

theorem guarded_falsum_zero : ∀ C, guarded C 0 falsum = falsum := by
  intro C
  rw [guarded_zero, relativize_falsum]

/-- Add `k` class premises starting at variable position `m` to a proof with the first
`m` class premises. -/
def guardOpenExtend : Nat → Nat → Nat → Nat → Nat → Nat := fun C m k A p =>
  primrec p (fun j q =>
    let i := m + j;
    let B := guardOpen C i A;
    let D := imp (classAt C i) B;
    Proof.mp D (Proof.axiom (imp B D)) q) k

theorem guardOpenExtend_correct (T : Nat → Nat) : ∀ C m k A p,
    IsProofOf language T (guardOpen C m A) p →
    IsProofOf language T (guardOpen C (m + k) A) (guardOpenExtend C m k A p) := by
  intro C m k A p proof
  induction k with
  | zero => exact proof
  | succ j ih =>
    let i := m + j
    let B := guardOpen C i A
    let D := imp (classAt C i) B
    have ax : IsProofOf language T (imp B D) (Proof.axiom (imp B D)) :=
      ⟨isProof_axiom language T (imp B D) (isLogicalAxiom_of_implication language B (classAt C i)),
        Proof.conclusion_axiom (imp B D)⟩
    exact IsProofOf.mp language T B D (Proof.axiom (imp B D)) (guardOpenExtend C m j A p) ax ih

/-- Add all the class premises to a proof of `A`. -/
def guardOpenLift : Nat → Nat → Nat → Nat → Nat := fun C n A p =>
  guardOpenExtend C 0 n A p

theorem guardOpenLift_correct (T : Nat → Nat) : ∀ C n A p,
    IsProofOf language T A p →
    IsProofOf language T (guardOpen C n A) (guardOpenLift C n A p) := by
  intro C n A p hp
  have lifted := guardOpenExtend_correct T C 0 n A p hp
  rw [zero_add] at lifted
  exact lifted

/-- Increase the number of class premises from `m` to `n` when `m ≤ n`. -/
def guardOpenWeaken : Nat → Nat → Nat → Nat → Nat → Nat := fun C m n A p =>
  guardOpenExtend C m (n - m) A p

theorem guardOpenWeaken_correct (T : Nat → Nat) : ∀ C m n A p,
    m ≤ n → IsProofOf language T (guardOpen C m A) p →
    IsProofOf language T (guardOpen C n A) (guardOpenWeaken C m n A p) := by
  intro C m n A p hmn hp
  have weakened := guardOpenExtend_correct T C m (n - m) A p hp
  rw [add_comm m (n - m), sub_add_cancel_of_le n m hmn] at weakened
  exact weakened

/-- The distribution formula for modus ponens with all class premises shared. -/
def guardOpenDistribution : Nat → Nat → Nat → Nat → Nat := fun C n A B =>
  imp (guardOpen C n (imp A B)) (imp (guardOpen C n A) (guardOpen C n B))

/-- Build a proof of the distribution formula by adding one class premise at a time. -/
def guardOpenDistributionProof (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat :=
  fun C n A B =>
    primrec (Provable.imp_refl.witness language T (imp A B))
      (fun i p => Proof.mp (guardOpenDistribution C (S i) A B)
        (Provable.imp_distrib.witness language T (guardOpen C i (imp A B)) (guardOpen C i A)
          (guardOpen C i B) (classAt C i)) p) n

theorem guardOpenDistributionProof_correct (T : Nat → Nat) : ∀ C n A B,
    IsProofOf language T (guardOpenDistribution C n A B)
      (guardOpenDistributionProof T C n A B) := by
  intro C n A B
  induction n with
  | zero => exact Provable.imp_refl.witness_correct language T (imp A B)
  | succ i ih =>
    let U := guardOpen C i (imp A B)
    let V := guardOpen C i A
    let W := guardOpen C i B
    let X := classAt C i
    let p := Provable.imp_distrib.witness language T U V W X
    exact IsProofOf.mp language T (guardOpenDistribution C i A B)
      (guardOpenDistribution C (S i) A B) p (guardOpenDistributionProof T C i A B)
      (Provable.imp_distrib.witness_correct language T U V W X) ih

/-- Apply modus ponens to relativized proofs with a common list of class premises. -/
def guardedMp (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun C n A B p q =>
    Proof.mp (guarded C n B)
      (Proof.mp (imp (guarded C n A) (guarded C n B))
        (guardOpenDistributionProof T C n (relativize C A) (relativize C B)) p) q

theorem guardedMp_correct (T : Nat → Nat) : ∀ C n A B p q,
    IsProofOf language T (guarded C n (imp A B)) p →
    IsProofOf language T (guarded C n A) q →
    IsProofOf language T (guarded C n B) (guardedMp T C n A B p q) := by
  intro C n A B p q hp hq
  rw [guarded, relativize_imp] at hp
  let U := guardOpen C n (imp (relativize C A) (relativize C B))
  let V := guarded C n A
  let W := guarded C n B
  let d := guardOpenDistributionProof T C n (relativize C A) (relativize C B)
  have dist : IsProofOf language T (imp U (imp V W)) d :=
    guardOpenDistributionProof_correct T C n (relativize C A) (relativize C B)
  exact IsProofOf.mp language T V W (Proof.mp (imp V W) d p) q
    (IsProofOf.mp language T U (imp V W) d p dist hp) hq

end FOL.SetTheory

/-! ## Generalization under free-variable guards -/

namespace FOL.SetTheory

open Formula

/-- Prove that a universal quantifier outside the whole guarded premise can move past
the first `n` surrounding variables. The resulting bound variable has guard `C`. -/
def guardAllProof (T : Nat → Nat) : Nat → Nat → Nat → Nat := fun C n A =>
  primrec (Provable.imp_refl.witness language T (relativize C (all A))) (fun i p =>
    let G := classAt C i;
    let body := guarded C (S i) A;
    let U := all (guarded C (S (S i)) A);
    let B := guarded C i (all A);
    let move := Provable.quantifierImplication.witness language T G body;
    let compose := Provable.imp_trans_under.witness language T U G (all body) B;
    Proof.mp (imp U (imp G B))
      (Proof.mp (imp (imp (all body) B) (imp U (imp G B))) compose move) p) n

theorem guardAllProof_correct (T : Nat → Nat) : ∀ C A, classAt C 0 = C →
    (∀ i, classAt C (S i) = shift language (classAt C i)) →
    ∀ n, IsProofOf language T (imp (all (guarded C (S n) A)) (guarded C n (all A)))
      (guardAllProof T C n A) := by
  intro C A zero next n
  induction n with
  | zero =>
    have body : guarded C 1 A = imp C (relativize C A) := by
      change guardOpen C 1 (relativize C A) = imp C (relativize C A)
      rw [guardOpen_succ, zero, guardOpen_zero]
    rw [body, guarded_zero, ← relativize_all C A]
    exact Provable.imp_refl.witness_correct language T (relativize C (all A))
  | succ i ih =>
    let G := classAt C i
    let body := guarded C (S i) A
    let U := all (guarded C (S (S i)) A)
    let B := guarded C i (all A)
    let moved := imp U (imp G (all body))
    let goal := imp U (imp G B)
    let move := Provable.quantifierImplication.witness language T G body
    let compose := Provable.imp_trans_under.witness language T U G (all body) B
    have hmove : IsProofOf language T moved move := by
      have step : guarded C (S (S i)) A = imp (shift language G) body :=
        eq_congr (fun H => imp H body) (next i)
      change IsProofOf language T (imp (all (guarded C (S (S i)) A)) (imp G (all body))) move
      rw [step]
      exact Provable.quantifierImplication.witness_correct language T G body
    let previous := imp (all body) B
    exact IsProofOf.mp language T previous goal
      (Proof.mp (imp previous goal) compose move) (guardAllProof T C i A)
      (IsProofOf.mp language T moved (imp previous goal) compose move
        (Provable.imp_trans_under.witness_correct language T U G (all body) B) hmove) ih

/-- Generalize a guarded proof at its own free-variable bound. If the premise is closed,
weakening first introduces the unused variable's guard. -/
def guardedGen (T : Nat → Nat) : Nat → Nat → Nat → Nat := fun C A p =>
  let m := bound language A;
  let n := pred m;
  let premise := guarded C (S n) A;
  let widened := guardOpenWeaken C m (S n) (relativize C A) p;
  Proof.mp (guarded C n (all A)) (guardAllProof T C n A) (Proof.gen premise widened)

theorem guardedGen_correct (T : Nat → Nat) : ∀ C, classAt C 0 = C →
    (∀ i, classAt C (S i) = shift language (classAt C i)) →
    ∀ A p, IsProofOf language T (guarded C (bound language A) A) p →
    IsProofOf language T (guarded C (bound language (all A)) (all A)) (guardedGen T C A p) := by
  intro C zero next A p hp
  let m := bound language A
  let n := pred m
  let premise := guarded C (S n) A
  let widened := guardOpenWeaken C m (S n) (relativize C A) p
  have hm : m ≤ S (pred m) := by
    rcases zero_or_succ_pred m with hz | hs
    · rw [hz]
      exact zero_le _
    · exact eq_subst (fun k => m ≤ k) hs (le_refl m)
  have checked := guardOpenWeaken_correct T C m (S n) (relativize C A) p hm hp
  rw [bound_all language A]
  exact IsProofOf.mp language T (all premise) (guarded C n (all A))
    (guardAllProof T C n A) (Proof.gen premise widened) (guardAllProof_correct T C A zero next n)
    (IsProofOf.gen language T premise widened checked)

end FOL.SetTheory

/-! ## Moving universal quantifiers past surrounding guards

`guardOpenAllProof` moves a universal quantifier through the surrounding class-membership
premises.
-/

namespace FOL.SetTheory

open Formula

/-- Move the quantifier through `n` surrounding class premises in an already interpreted
formula. -/
def guardOpenAllProof (T : Nat → Nat) : Nat → Nat → Nat → Nat := fun C n A =>
  primrec (Provable.imp_refl.witness language T (all (imp C A))) (fun i p =>
    let G := classAt C i;
    let B := guardOpen C (S i) A;
    let U := all (guardOpen C (S (S i)) A);
    let D := guardOpen C i (all (imp C A));
    let move := Provable.quantifierImplication.witness language T G B;
    let compose := Provable.imp_trans_under.witness language T U G (all B) D;
    Proof.mp (imp U (imp G D))
      (Proof.mp (imp (imp (all B) D) (imp U (imp G D))) compose move) p) n

theorem guardOpenAllProof_correct (T : Nat → Nat) : ∀ C A, classAt C 0 = C →
    (∀ i, classAt C (S i) = shift language (classAt C i)) →
    ∀ n, IsProofOf language T
      (imp (all (guardOpen C (S n) A)) (guardOpen C n (all (imp C A))))
      (guardOpenAllProof T C n A) := by
  intro C A atZero next n
  induction n with
  | zero =>
    rw [guardOpen_succ C 0 A, atZero, guardOpen_zero C A, guardOpen_zero C (all (imp C A))]
    exact Provable.imp_refl.witness_correct language T (all (imp C A))
  | succ i ih =>
    let G := classAt C i
    let B := guardOpen C (S i) A
    let U := all (guardOpen C (S (S i)) A)
    let D := guardOpen C i (all (imp C A))
    let move := Provable.quantifierImplication.witness language T G B
    let compose := Provable.imp_trans_under.witness language T U G (all B) D
    let moved := imp U (imp G (all B))
    let goal := imp U (imp G D)
    have hmove : IsProofOf language T moved move := by
      change IsProofOf language T (imp (all (guardOpen C (S (S i)) A)) (imp G (all B))) move
      rw [guardOpen_succ C (S i) A, next i]
      exact Provable.quantifierImplication.witness_correct language T G B
    let previous := imp (all B) D
    exact IsProofOf.mp language T previous goal
      (Proof.mp (imp previous goal) compose move) (guardOpenAllProof T C i A)
      (IsProofOf.mp language T moved (imp previous goal) compose move
        (Provable.imp_trans_under.witness_correct language T U G (all B) D) hmove) ih

theorem provable_guardOpenAll (T : Nat → Nat) : ∀ C A, classAt C 0 = C →
    (∀ i, classAt C (S i) = shift language (classAt C i)) → ∀ n,
    Provable language T (guardOpen C (S n) A) →
    Provable language T (guardOpen C n (all (imp C A))) := by
  intro C A atZero next n proof
  let B := guardOpen C (S n) A
  let D := guardOpen C n (all (imp C A))
  have rule : Provable language T (imp (all B) D) :=
    ⟨guardOpenAllProof T C n A, guardOpenAllProof_correct T C A atZero next n⟩
  exact Provable.mp language T (all B) D rule (Provable.gen language T B proof)

end FOL.SetTheory

/-! ## Discharging unused class premises

`guardOpenContract` uses a proof that `C` has a member to discharge class-membership premises
for variables that do not appear free in the conclusion.
-/

namespace FOL.SetTheory

open Formula

theorem classAt_zero : ∀ C, bound language C ≤ 1 → classAt C 0 = C := by
  intro C hC
  rw [classAt, instantiate_eq_subst]
  have agree : ∀ i, i < 1 →
      consSubst (Term.var language 0) (shiftSubst language 0) i = Term.var language i := by
    intro i hi
    have hz := le_zero i (and_left (lt_succ i 0) hi)
    rw [hz, consSubst_zero _ _]
  rw [subst_agree_below (consSubst (Term.var language 0) (shiftSubst language 0))
    (Term.var language) 1 agree C hC, subst_id]

theorem classAt_eq_subst_const : ∀ C i, bound language C ≤ 1 →
    classAt C i = subst (fun _ => Term.var language i) language C := by
  intro C i hC
  rw [classAt, instantiate_eq_subst]
  have agree : ∀ x, x < 1 →
      consSubst (Term.var language i) (shiftSubst language 0) x = Term.var language i := by
    intro x hx
    have hz := le_zero x (and_left (lt_succ x 0) hx)
    rw [hz, consSubst_zero _ _]
  exact subst_agree_below (consSubst (Term.var language i) (shiftSubst language 0))
    (fun _ => Term.var language i) 1 agree C hC

theorem subst_classAt_var (f : Nat → Nat) : ∀ C i j,
    bound language C ≤ 1 → f i = Term.var language j →
    subst f language (classAt C i) = classAt C j := by
  intro C i j hC hf
  rw [classAt_eq_subst_const C i hC, classAt_eq_subst_const C j hC]
  have termEq : Term.subst f language (Term.var language i) =
      Term.subst (Term.var language) language (Term.var language j) := by
    rw [Term.subst_var f, Term.subst_id, hf]
  have same := Formula.subst_subst_of_eq f (fun _ => Term.var language i) (Term.var language)
    (fun _ => Term.var language j) language (fun _ => termEq) C
  rw [subst_id language (subst (fun _ => Term.var language j) language C)] at same
  exact same

theorem shift_classAt : ∀ C i, bound language C ≤ 1 →
    shift language (classAt C i) = classAt C (S i) := by
  intro C i hc
  rw [shift_eq_subst]
  have atSucc : shiftSubst language 1 i = Term.var language (S i) := rfl
  exact subst_classAt_var (shiftSubst language 1) C i (S i) hc atSucc

theorem subst_guardOpen_shift (f : Nat → Nat) : ∀ C m A,
    bound language C ≤ 1 → bound language A ≤ m →
    (∀ i, i < m → f i = Term.var language (S i)) → ∀ n, n ≤ m →
    subst f language (guardOpen C n A) = shift language (guardOpen C n A) := by
  intro C m A hC hA agrees n
  have base : subst f language A = shift language A := by
    have agreesShift : ∀ i, i < m → f i = shiftSubst language 1 i := by
      intro i hi
      rw [shiftSubst, add_one]
      exact agrees i hi
    have h := subst_agree_below f (shiftSubst language 1) m agreesShift A hA
    exact eq_trans h (eq_symm (shift_eq_subst language A))
  induction n with
  | zero =>
    intro _
    exact base
  | succ i ih =>
    intro hi
    have hlt : i < m := hi
    rw [guardOpen_succ C, subst_imp f, shift_imp,
      subst_classAt_var f C i (S i) hC (agrees i hlt), shift_classAt C i hC,
      ih (le_of_lt i m hlt)]

/-- Use an inhabitance proof and an implication from the class predicate to the shifted
conclusion to prove the conclusion. The premise about the shifted conclusion has one
additional variable, at position zero. -/
def guardDischarge (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat :=
  fun C A inhabited branch =>
    Sequent.ex_elim.witness language T Sequence.nil C A inhabited branch

theorem guardDischarge_correct (T : Nat → Nat) : ∀ C A inhabited branch,
    IsProofOf language T (ex C) inhabited →
    IsProofOf language T (imp C (shift language A)) branch →
    IsProofOf language T A (guardDischarge T C A inhabited branch) := by
  intro C A inhabited branch hInhabited hBranch
  let push := fun r B => imp B r
  have premise : IsProofOf language T
      (Sequence.fold push (Sequence.cons C (Sequence.map (shift language) Sequence.nil))
        (shift language A)) branch := by
    rw [Sequence.map_nil (shift language), Sequence.fold_cons push, Sequence.fold_nil push]
    exact hBranch
  exact Sequent.ex_elim.witness_correct language T Sequence.nil C A inhabited
    hInhabited branch premise

/-- Remove the premise for position `m` using a proof that the class is inhabited. -/
def guardOpenDischarge (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat :=
  fun C m A inhabited p =>
    guardDischarge T C (guardOpen C m A) inhabited
      (guardRotateProof m (guardOpen C (S m) A) p)

theorem guardOpenDischarge_correct (T : Nat → Nat) : ∀ C m A inhabited p,
    bound language C ≤ 1 → bound language A ≤ m →
    IsProofOf language T (ex C) inhabited →
    IsProofOf language T (guardOpen C (S m) A) p →
    IsProofOf language T (guardOpen C m A) (guardOpenDischarge T C m A inhabited p) := by
  intro C m A inhabited p hC hA hInhabited hp
  let F := guardRotate m
  let D := guardOpen C m A
  let branch := guardRotateProof m (guardOpen C (S m) A) p
  have inst : IsProofOf language T (subst F language (guardOpen C (S m) A)) branch :=
    guardRotateProof_correct T m (guardOpen C (S m) A) p hp
  rw [guardOpen_succ C m A, subst_imp F,
    subst_classAt_var F C m 0 hC (guardRotate_last m), classAt_zero C hC,
    subst_guardOpen_shift F C m A hC hA (guardRotate_below m) m (le_refl m)] at inst
  exact guardDischarge_correct T C D inhabited branch hInhabited inst

namespace GuardDischarge

def contractSteps (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun C m k A inhabited p count =>
    primrec p (fun i q => guardOpenDischarge T C (m + (k - S i)) A inhabited q) count

theorem contractSteps_correct (T : Nat → Nat) : ∀ C m k A inhabited p,
    bound language C ≤ 1 → bound language A ≤ m →
    IsProofOf language T (ex C) inhabited →
    IsProofOf language T (guardOpen C (m + k) A) p →
    ∀ count, count ≤ k →
    IsProofOf language T (guardOpen C (m + (k - count)) A)
      (contractSteps T C m k A inhabited p count) := by
  intro C m k A inhabited p hC hA hInhabited hp count
  induction count with
  | zero =>
    intro _
    exact hp
  | succ i ih =>
    intro hi
    let j := m + (k - S i)
    have hlt : i < k := hi
    have old := ih (le_of_lt i k hlt)
    have previous : S j = m + (k - i) := by
      change m + S (k - S i) = m + (k - i)
      rw [succ_sub_succ_eq_sub k i hlt]
    rw [← previous] at old
    have hj := le_trans (bound language A) m j hA (le_add_right m (k - S i))
    exact guardOpenDischarge_correct T C j A inhabited (contractSteps T C m k A inhabited p i)
      hC hj hInhabited old

end GuardDischarge

/-- Reduce the class premises from `n` to `m` when the conclusion uses only positions below
`m` and the class is inhabited. -/
def guardOpenContract (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun C m n A inhabited p => GuardDischarge.contractSteps T C m (n - m) A inhabited p (n - m)

theorem guardOpenContract_correct (T : Nat → Nat) : ∀ C m n A inhabited p,
    bound language C ≤ 1 → bound language A ≤ m → m ≤ n →
    IsProofOf language T (ex C) inhabited →
    IsProofOf language T (guardOpen C n A) p →
    IsProofOf language T (guardOpen C m A) (guardOpenContract T C m n A inhabited p) := by
  intro C m n A inhabited p hC hA hmn hInhabited hp
  have start : m + (n - m) = n :=
    eq_trans (add_comm m (n - m)) (sub_add_cancel_of_le n m hmn)
  have pStart : IsProofOf language T (guardOpen C (m + (n - m)) A) p := by
    rw [start]
    exact hp
  have finish := GuardDischarge.contractSteps_correct T C m (n - m) A inhabited p hC hA hInhabited
    pStart (n - m) (le_refl (n - m))
  rw [sub_self, add_zero] at finish
  exact finish

end FOL.SetTheory

/-! ## Simultaneous term substitution in derivations

`substProof` substitutes terms simultaneously for the first free variables of a derivation.
-/

namespace FOL.SetTheory

open Formula

namespace ProofSubstitution

/-- The substitution after consuming `n` of the terms, starting from the outer quantifier. -/
def substitution (terms : Nat → Nat) : Nat → Nat → Nat := fun n j =>
  ite (ltb j n) (terms (n - S j)) (Term.var language (j - n))

theorem substitution_zero (terms : Nat → Nat) : ∀ j,
    substitution terms 0 j = Term.var language j := by
  intro j
  rw [substitution, ltb_eq_zero_of_ge j 0 (zero_le j), ite_zero, sub_zero]

theorem substitution_succ (terms : Nat → Nat) : ∀ n j,
    substitution terms (S n) j = consSubst (terms n) (substitution terms n) j := by
  intro n j
  rcases zero_or_succ_pred j with hz | hs
  · rw [hz, consSubst_zero (terms n) (substitution terms n), substitution]
    have h := and_right (ltb_eq_one 0 (S n)) (and_right (lt_succ 0 n) (zero_le n))
    rw [h, ite_succ, succ_sub_succ, sub_zero]
  · rw [hs, consSubst_succ (terms n) (substitution terms n)]
    let i := pred j
    have comparison : ltb (S i) (S n) = ltb i n :=
      eq_congr isZero (succ_sub_succ (S i) n)
    change ite (ltb (S i) (S n)) (terms (S n - S (S i)))
      (Term.var language (S i - S n)) = substitution terms n i
    rw [comparison, succ_sub_succ, succ_sub_succ]
    rfl

/-- Instantiate `n` of the `m` leading quantifiers, in order from the outside. -/
def applyArguments (terms : Nat → Nat) : Nat → Nat → Nat → Nat → Nat := fun m A p n =>
  primrec p (fun i q =>
    let B := allN (m - S i) A;
    let D := subst (liftSubst (substitution terms i) language 1) language B;
    GuardRotation.instantiateOne D (terms i) q) n

theorem applyArguments_correct (T terms : Nat → Nat) : ∀ m A p,
    IsProofOf language T (allN m A) p → ∀ n, n ≤ m →
    IsProofOf language T (subst (substitution terms n) language (allN (m - n) A))
      (applyArguments terms m A p n) := by
  intro m A p hp n
  induction n with
  | zero =>
    intro _
    rw [sub_zero, subst_congr (substitution terms 0) (Term.var language) language
      (substitution_zero terms), subst_id]
    exact hp
  | succ i ih =>
    intro hi
    let B := allN (m - S i) A
    let D := subst (liftSubst (substitution terms i) language 1) language B
    let pᵢ := applyArguments terms m A p i
    have proofBefore := ih (le_trans i (S i) m (le_succ_self i) hi)
    have body : all B = allN (m - i) A :=
      eq_congr (fun j => allN j A) (succ_sub_succ_eq_sub m i hi)
    rw [← body, subst_all (substitution terms i) language B] at proofBefore
    have proofAfter := GuardRotation.instantiateOne_correct T D (terms i) pᵢ proofBefore
    rw [instantiate_subst_liftSubst (substitution terms i) language B (terms i)] at proofAfter
    rw [subst_congr (substitution terms (S i)) (consSubst (terms i) (substitution terms i))
      language (substitution_succ terms i) B]
    exact proofAfter

theorem reverseArguments (f : Nat → Nat) : ∀ n j, j < n →
    substitution (fun i => f (n - S i)) n j = f j := by
  intro n j h
  rw [substitution, and_right (ltb_eq_one j n) h, ite_succ, sub_succ_sub_succ_cancel n j h]

end ProofSubstitution

/-- Simultaneously substitute terms for the first `n` free slots of a derivation. -/
def substProof (f : Nat → Nat) : Nat → Nat → Nat → Nat := fun n A p =>
  ProofSubstitution.applyArguments (fun i => f (n - S i)) n A
    (GuardRotation.generalize n A p) n

theorem substProof_correct (T f : Nat → Nat) : ∀ n A p,
    bound language A ≤ n → IsProofOf language T A p →
    IsProofOf language T (subst f language A) (substProof f n A p) := by
  intro n A p within hp
  let terms := fun i => f (n - S i)
  have h := ProofSubstitution.applyArguments_correct T terms n A
    (GuardRotation.generalize n A p) (GuardRotation.generalize_correct T A p hp n) n
    (le_refl n)
  rw [sub_self n, allN_zero, subst_agree_below (ProofSubstitution.substitution terms n) f n
    (ProofSubstitution.reverseArguments f n) A within] at h
  exact h

theorem provable_subst (T f : Nat → Nat) : ∀ A, Provable language T A →
    Provable language T (subst f language A) := by
  intro A proof
  rcases proof with ⟨p, hp⟩
  let n := bound language A
  exact ⟨substProof f n A p, substProof_correct T f n A p (le_refl n) hp⟩

end FOL.SetTheory

/-! ## Quantifiers under class relativization -/

namespace FOL.SetTheory

open Formula

theorem relativize_instantiate : ∀ C A t, bound language C ≤ 1 →
    relativize C (instantiate language A t) = instantiate language (relativize C A) t := by
  intro C A t hC
  rw [instantiate_eq_subst language A t, instantiate_eq_subst language (relativize C A) t]
  exact relativize_subst_of_bound_le_one (consSubst t (shiftSubst language 0)) C hC A

theorem relativize_all_instantiate : ∀ C A t, bound language C ≤ 1 →
    instantiate language (imp C (relativize C A)) t =
      imp (instantiate language C t) (relativize C (instantiate language A t)) := by
  intro C A t hC
  let f := consSubst t (shiftSubst language 0)
  rw [instantiate_eq_subst language (imp C (relativize C A)) t, subst_imp f,
    ← instantiate_eq_subst language C t, ← instantiate_eq_subst language (relativize C A) t,
    ← relativize_instantiate C A t hC]

/-- Build the logical axiom that instantiates the guarded universal formula
`relativize C (Formula.all A)` at the term `t`. Its consequent is an implication from
the guard at `t` to the relativization of the instance of `A`. -/
def guardedInstantiation : Nat → Nat → Nat → Nat := fun C A t =>
  let body := imp C (relativize C A);
  Proof.axiom (imp (all body) (instantiate language body t))

theorem guardedInstantiation_correct (T : Nat → Nat) : ∀ C A t, bound language C ≤ 1 →
    IsProofOf language T
      (imp (relativize C (all A))
        (imp (instantiate language C t) (relativize C (instantiate language A t))))
      (guardedInstantiation C A t) := by
  intro C A t hC
  let body := imp C (relativize C A)
  let axiomFormula := imp (all body) (instantiate language body t)
  have checked : IsProofOf language T axiomFormula (guardedInstantiation C A t) :=
    ⟨isProof_axiom language T axiomFormula (isLogicalAxiom_of_instantiate language body t),
      Proof.conclusion_axiom axiomFormula⟩
  rw [relativize_all C A, ← relativize_all_instantiate C A t hC]
  exact checked

/-- Apply guarded instantiation using a proof `p` of the guarded universal formula and
a proof `q` that the term `t` satisfies the guard. -/
def guardedInstantiate : Nat → Nat → Nat → Nat → Nat → Nat := fun C A t p q =>
  let instanceFormula := relativize C (instantiate language A t);
  Proof.mp instanceFormula
    (Proof.mp (imp (instantiate language C t) instanceFormula) (guardedInstantiation C A t) p) q

theorem guardedInstantiate_correct (T : Nat → Nat) : ∀ C A t p q, bound language C ≤ 1 →
    IsProofOf language T (relativize C (all A)) p →
    IsProofOf language T (instantiate language C t) q →
    IsProofOf language T (relativize C (instantiate language A t))
      (guardedInstantiate C A t p q) := by
  intro C A t p q hC hp hq
  let instanceFormula := relativize C (instantiate language A t)
  let guard := instantiate language C t
  let universal := relativize C (all A)
  let rule := guardedInstantiation C A t
  let conditional := Proof.mp (imp guard instanceFormula) rule p
  exact IsProofOf.mp language T guard instanceFormula conditional q
    (IsProofOf.mp language T universal (imp guard instanceFormula) rule p
      (guardedInstantiation_correct T C A t hC) hp) hq

/-- Bind variable zero in a proof of `C → relativize C A` to obtain the guarded universal
formula. The premise already expresses the guard as an implication. -/
def guardedGeneralize : Nat → Nat → Nat → Nat := fun C A p =>
  Proof.gen (imp C (relativize C A)) p

theorem guardedGeneralize_correct (T : Nat → Nat) : ∀ C A p,
    IsProofOf language T (imp C (relativize C A)) p →
    IsProofOf language T (relativize C (all A)) (guardedGeneralize C A p) := by
  intro C A p hp
  rw [relativize_all C A]
  exact IsProofOf.gen language T (imp C (relativize C A)) p hp

/-- Relativization preserves the axiom that moves a universal quantifier across an implication
when the bound variable is fresh for its antecedent. -/
theorem relativize_quantifierImplication (T : Nat → Nat) : ∀ C A B, bound language C ≤ 1 →
    Provable language T
      (relativize C (imp (all (imp (shift language A) B)) (imp A (all B)))) := by
  intro C A B hC
  let L := language
  let a := relativize C A
  let b := relativize C B
  let s := shift L a
  let body := imp C (imp s b)
  let premise := all body
  have shiftRel : relativize C (shift L A) = s := by
    rw [shift_eq_subst L A, shift_eq_subst L a]
    exact relativize_subst_of_bound_le_one (shiftSubst L 1) C hC A
  let lifted := subst (liftSubst (shiftSubst L 1) L 1) L body
  have unpack : Provable L T (imp (shift L premise) body) := by
    have h := Provable.instantiate L T lifted (Term.var L 0)
    rw [instantiate_lifted L body, ← shift_all L body] at h
    exact h
  have swap : Provable L T (imp body (imp s (imp C b))) :=
    Provable.imp_trans_under_of_provable L T
      (Provable.imp_of_provable L T (Provable.implication L T s C))
      (Provable.mp_under L T (Provable.imp_distrib L T C s b C)
        (Provable.imp_of_provable L T (Provable.imp_refl L T C)))
  have inside : Provable L T (imp (shift L premise) (imp s (imp C b))) :=
    Provable.imp_trans_of_provable L T unpack swap
  have outside : Provable L T (imp premise (all (imp s (imp C b)))) :=
    Provable.mp L T (all (imp (shift L premise) (imp s (imp C b)))) _
      (Provable.quantifierImplication L T premise (imp s (imp C b)))
      (Provable.gen L T (imp (shift L premise) (imp s (imp C b))) inside)
  have discharged : Provable L T (imp premise (imp a (all (imp C b)))) :=
    Provable.imp_trans_of_provable L T outside
      (Provable.quantifierImplication L T a (imp C b))
  rw [relativize_imp C (all (imp (shift L A) B)) (imp A (all B)),
    relativize_imp C A (all B), relativize_all C (imp (shift L A) B), relativize_all C B,
    relativize_imp C (shift L A) B, shiftRel]
  exact discharged

def guardUnderPremises (T : Nat → Nat) : Nat → Nat → Nat → Nat := fun C A n =>
  primrec (Provable.imp_refl.witness language T A)
    (fun i p =>
      let B := guardOpen C i A;
      let D := imp A (guardOpen C (S i) A);
      Proof.mp D (Provable.imp_imp_right.witness language T A B (classAt C i)) p) n

theorem guardUnderPremises_correct (T : Nat → Nat) : ∀ C A n,
    IsProofOf language T (imp A (guardOpen C n A)) (guardUnderPremises T C A n) := by
  intro C A n
  induction n with
  | zero => exact Provable.imp_refl.witness_correct language T A
  | succ i ih =>
    let B := guardOpen C i A
    let D := imp A (guardOpen C (S i) A)
    let p := Provable.imp_imp_right.witness language T A B (classAt C i)
    exact IsProofOf.mp language T (imp A B) D p (guardUnderPremises T C A i)
      (Provable.imp_imp_right.witness_correct language T A B (classAt C i)) ih

def guardProjection (T : Nat → Nat) : Nat → Nat → Nat → Nat := fun C n i =>
  let A := classAt C i;
  guardOpenWeaken C (S i) n A (guardUnderPremises T C A i)

theorem guardProjection_correct (T : Nat → Nat) : ∀ C n i, i < n →
    IsProofOf language T (guardOpen C n (classAt C i)) (guardProjection T C n i) := by
  intro C n i hi
  exact guardOpenWeaken_correct T C (S i) n (classAt C i)
    (guardUnderPremises T C (classAt C i) i) hi (guardUnderPremises_correct T C (classAt C i) i)

theorem guardedInstantiation_swap (T : Nat → Nat) : ∀ C A i, bound language C ≤ 1 →
    Provable language T (imp (classAt C i)
      (imp (relativize C (all A)) (relativize C (instantiate language A (Term.var language i))))) :=
  fun C A i hC => Provable.imp_swap language T
    (IsProofOf.provable language T _ (guardedInstantiation C A (Term.var language i))
      (guardedInstantiation_correct T C A (Term.var language i) hC))

extract_witness guardedInstantiation_swap

/-- Build a proof of the relativized instantiation axiom with the first `n` free-variable
guards. The guard for variable `i` supplies the premise needed to instantiate at that variable. -/
def guardedInstantiationAt (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat := fun C n A i =>
  let B := classAt C i;
  let D := imp (relativize C (all A)) (relativize C (instantiate language A (Term.var language i)));
  let p := guardOpenLift C n (imp B D) (guardedInstantiation_swap.witness T C A i);
  Proof.mp (guardOpen C n D)
    (Proof.mp (imp (guardOpen C n B) (guardOpen C n D))
      (guardOpenDistributionProof T C n B D) p) (guardProjection T C n i)

theorem guardedInstantiationAt_correct (T : Nat → Nat) : ∀ C n A i,
    bound language C ≤ 1 → i < n →
    IsProofOf language T
      (guarded C n (imp (all A) (instantiate language A (Term.var language i))))
      (guardedInstantiationAt T C n A i) := by
  intro C n A i hC hi
  rw [guarded, relativize_imp C]
  let B := classAt C i
  let D := imp (relativize C (all A)) (relativize C (instantiate language A (Term.var language i)))
  let p := guardOpenLift C n (imp B D) (guardedInstantiation_swap.witness T C A i)
  have hp : IsProofOf language T (guardOpen C n (imp B D)) p :=
    guardOpenLift_correct T C n (imp B D) _
      (guardedInstantiation_swap.witness_correct T C A i hC)
  let d := guardOpenDistributionProof T C n B D
  let q := Proof.mp (imp (guardOpen C n B) (guardOpen C n D)) d p
  have hq : IsProofOf language T (imp (guardOpen C n B) (guardOpen C n D)) q :=
    IsProofOf.mp language T (guardOpen C n (imp B D)) _ d p
      (guardOpenDistributionProof_correct T C n B D) hp
  exact IsProofOf.mp language T (guardOpen C n B) (guardOpen C n D) q (guardProjection T C n i)
    hq (guardProjection_correct T C n i hi)

end FOL.SetTheory

extract_witness FOL.SetTheory.relativize_quantifierImplication

/-! ## Propositional and equality axioms under class relativization

`guardedLogicalAxiom` proves the guarded relativization of every Hilbert logical and equality
axiom.
-/

namespace FOL.SetTheory

open Formula LogicalAxiom

theorem isFunctionCongruence_eq_zero : ∀ F, isFunctionCongruence language F = 0 := by
  intro F
  rcases isFunctionCongruence_bool language F with hz | ho
  · exact hz
  · rcases and_left (isFunctionCongruence_iff language F) ho with ⟨j, xs, ys, hj, e⟩
    exact false_elim (not_isFunction j hj)

theorem relativize_relationCongruence : ∀ C j xs ys, Language.IsRelation language j →
    relativize C (equalPremises language (Language.relationSymbolArity language j) xs ys
      (imp (rel language j xs) (rel language j ys))) =
    equalPremises language (Language.relationSymbolArity language j) xs ys
      (imp (rel language j xs) (rel language j ys)) := by
  intro C j xs ys hj
  have arity : Language.relationSymbolArity language j = 2 := by
    rw [eq_mem_of_isRelation j hj, mem_arity]
  rw [arity, ← pair_unpair xs, ← pair_unpair ys, equalPremises_two]
  let x := unpairLeft xs
  let y := unpairRight xs
  let u := unpairLeft ys
  let v := unpairRight ys
  let r := rel language j (pair x y)
  let s := rel language j (pair u v)
  let e := equal language x u
  let f := equal language y v
  rw [relativize_imp C e (imp f (imp r s)), relativize_imp C f (imp r s),
    relativize_imp C r s, relativize_equal C x u, relativize_equal C y v,
    relativize_rel_of_isRelation C j (pair x y) hj, relativize_rel_of_isRelation C j (pair u v) hj]

/-- An accepted logical axiom whose two quantified schema tests return zero
relativizes to an accepted logical axiom. -/
theorem isLogicalAxiom_relativize : ∀ C F,
    isLogicalAxiom language F = 1 →
    isInstantiation language F = 0 → isQuantifierImplication language F = 0 →
    isLogicalAxiom language (relativize C F) = 1 := by
  intro C F h hi hq
  let L := language
  rcases and_left (isLogicalAxiom_iff L F) h with
    hImp | hDist | hContra | hInst | hQuant | hRefl | hSymm | hTrans | hFun | hRel
  · rcases hImp with ⟨A, B, e⟩
    rw [e, relativize_imp C A (imp B A), relativize_imp C B A]
    exact isLogicalAxiom_of_implication L (relativize C A) (relativize C B)
  · rcases hDist with ⟨A, B, D, e⟩
    rw [e, relativize_imp C (imp A (imp B D)) (imp (imp A B) (imp A D)),
      relativize_imp C A (imp B D), relativize_imp C B D, relativize_imp C (imp A B) (imp A D),
      relativize_imp C A B, relativize_imp C A D]
    exact isLogicalAxiom_of_implicationDistribution L
      (relativize C A) (relativize C B) (relativize C D)
  · rcases hContra with ⟨A, B, e⟩
    rw [e, relativize_imp C (imp (neg A) (neg B)) (imp B A),
      relativize_imp C (neg A) (neg B), relativize_imp C B A, relativize_neg C A,
      relativize_neg C B]
    exact isLogicalAxiom_of_contraposition L (relativize C A) (relativize C B)
  · have bad := and_right (isInstantiation_iff L F) hInst
    rw [hi] at bad
    exact false_elim (zero_ne_succ 0 bad)
  · have bad := and_right (isQuantifierImplication_iff L F) hQuant
    rw [hq] at bad
    exact false_elim (zero_ne_succ 0 bad)
  · rcases hRefl with ⟨t, e⟩
    rw [e, relativize_equal C]
    exact isLogicalAxiom_of_reflexivity L t
  · rcases hSymm with ⟨s, t, e⟩
    rw [e, relativize_imp C, relativize_equal C, relativize_equal C]
    exact isLogicalAxiom_of_symmetry L s t
  · rcases hTrans with ⟨s, t, u, e⟩
    rw [e, relativize_imp C, relativize_imp C, relativize_equal C, relativize_equal C,
      relativize_equal C]
    exact isLogicalAxiom_of_transitivity L s t u
  · have bad := and_right (isFunctionCongruence_iff L F) hFun
    rw [isFunctionCongruence_eq_zero F] at bad
    exact false_elim (zero_ne_succ 0 bad)
  · rcases hRel with ⟨j, xs, ys, hj, e⟩
    rw [e, relativize_relationCongruence C j xs ys hj]
    exact isLogicalAxiom_of_relationCongruence L j xs ys hj

theorem isProofOf_relativize_logicalAxiom (T : Nat → Nat) : ∀ C F,
    isLogicalAxiom language F = 1 →
    isInstantiation language F = 0 → isQuantifierImplication language F = 0 →
    IsProofOf language T (relativize C F) (Proof.axiom (relativize C F)) := by
  intro C F h hi hq
  exact ⟨isProof_axiom language T (relativize C F) (isLogicalAxiom_relativize C F h hi hq),
    Proof.conclusion_axiom (relativize C F)⟩

/-- Read the quantified body in the antecedent of an instantiation axiom. -/
def instantiationBody : Nat → Nat :=
  fun F => arg language (unpairLeft (arg language F))

/-- Test whether variable `i` gives the instance in a logical axiom code `F`. -/
def instantiatesAt : Nat → Nat → Nat := fun F i =>
  let A := instantiationBody F;
  eqb F (imp (all A) (instantiate language A (Term.var language i)))

/-- Build a translated logical axiom proof under the first `n` class premises. The
instantiation case searches these premises for a variable whose instance matches the axiom. -/
def guardedLogicalAxiom (T : Nat → Nat) : Nat → Nat → Nat → Nat := fun C n F =>
  let translated := relativize C F;
  let consequent := arg language (unpairRight (arg language F));
  let A := unpairLeft consequent;
  let B := arg language (unpairRight consequent);
  ite (isQuantifierImplication language F)
    (guardOpenLift C n translated (relativize_quantifierImplication.witness T C A B))
    (ite (isInstantiation language F)
      (guardedInstantiationAt T C n (instantiationBody F) (findBelow (instantiatesAt F) n))
      (guardOpenLift C n translated (Proof.axiom translated)))

theorem guardedLogicalAxiom_correct (T : Nat → Nat) : ∀ C n F, bound language C ≤ 1 →
    isLogicalAxiom language F = 1 →
    (isInstantiation language F = 1 → ∃ i, i < n ∧ instantiatesAt F i = 1) →
    IsProofOf language T (guarded C n F) (guardedLogicalAxiom T C n F) := by
  intro C n F hC hF hasInstance
  let consequent := arg language (unpairRight (arg language F))
  let A := unpairLeft consequent
  let B := arg language (unpairRight consequent)
  let quantifier := imp (all (imp (shift language A) B)) (imp A (all B))
  rw [guardedLogicalAxiom]
  rcases isQuantifierImplication_bool language F with hq | hq
  · rw [hq, ite_zero]
    rcases isInstantiation_bool language F with hi | hi
    · rw [hi, ite_zero]
      exact guardOpenLift_correct T C n (relativize C F) (Proof.axiom (relativize C F))
        (isProofOf_relativize_logicalAxiom T C F hF hi hq)
    · rw [hi, ite_succ]
      let f := instantiatesAt F
      let i := findBelow f n
      rcases hasInstance hi with ⟨j, hj, e⟩
      have hiLt : i < n := and_right (findBelow_lt_iff f n)
        ⟨j, hj, fun hz => zero_ne_succ 0 (eq_trans (eq_symm hz) e)⟩
      have matchAt : F = imp (all (instantiationBody F))
          (instantiate language (instantiationBody F) (Term.var language i)) :=
        and_left (eqb_ne_zero _ _) (findBelow_spec f n hiLt)
      have proofAt := guardedInstantiationAt_correct T C n (instantiationBody F) i hC hiLt
      rw [← matchAt] at proofAt
      exact proofAt
  · rw [hq, ite_succ]
    have matchFormula : F = quantifier := and_left (eqb_eq_one F quantifier) hq
    have proofAt := relativize_quantifierImplication.witness_correct T C A B hC
    rw [← matchFormula] at proofAt
    exact guardOpenLift_correct T C n (relativize C F)
      (relativize_quantifierImplication.witness T C A B) proofAt

/-- Testing all variable indices up through the source formula code finds an instantiation
whenever the logical axiom checker accepts the formula as an instance. -/
theorem instantiatesAt_exists : ∀ F, isInstantiation language F = 1 →
    ∃ i, i ≤ F ∧ instantiatesAt F i = 1 := by
  intro F hi
  rcases and_left (isInstantiation_iff language F) hi with ⟨A, t, ht, e⟩
  have body : instantiationBody F = A := by
    rw [e, instantiationBody, arg_imp, unpairLeft_pair, arg_all]
  have matchAt : instantiatesAt F t = 1 := by
    rw [instantiatesAt, body, var_eq_index t]
    exact and_right (eqb_eq_one _ _) e
  exact ⟨t, ht, matchAt⟩

/-- A prefix wider than the source formula code always covers a witness for
an accepted instantiation axiom. -/
theorem guardedLogicalAxiom_correct_of_lt (T : Nat → Nat) : ∀ C n F, bound language C ≤ 1 →
    F < n → isLogicalAxiom language F = 1 →
    IsProofOf language T (guarded C n F) (guardedLogicalAxiom T C n F) := by
  intro C n F hC hn hF
  apply guardedLogicalAxiom_correct T C n F hC hF
  intro hi
  rcases instantiatesAt_exists F hi with ⟨i, hiF, e⟩
  exact ⟨i, lt_of_le_of_lt i F n hiF hn, e⟩

end FOL.SetTheory

/-! ## Translating first-order proof trees -/

namespace FOL

/-- If each builder proves the image of its node's conclusion from the translated premises,
then the recursion proves the image of the conclusion of every accepted source proof. -/
theorem isProofOf_rec_map (L M : Nat) (T U map onAxiom onHypothesis : Nat → Nat)
    (onMp : Nat → Nat → Nat → Nat → Nat → Nat) (onGen : Nat → Nat → Nat → Nat) :
    (∀ A, isLogicalAxiom L A = 1 → IsProofOf M U (map A) (onAxiom A)) →
    (∀ A, T A = 1 → IsProofOf M U (map A) (onHypothesis A)) →
    (∀ A q r x y, isProof L T q = 1 → isProof L T r = 1 →
      Proof.conclusion q = Formula.imp (Proof.conclusion r) A →
      IsProofOf M U (map (Proof.conclusion q)) x →
      IsProofOf M U (map (Proof.conclusion r)) y →
      IsProofOf M U (map A) (onMp A q r x y)) →
    (∀ q x, isProof L T q = 1 → IsProofOf M U (map (Proof.conclusion q)) x →
      IsProofOf M U (map (Formula.all (Proof.conclusion q)))
        (onGen (Formula.all (Proof.conclusion q)) q x)) →
    ∀ p, isProof L T p = 1 →
      IsProofOf M U (map (Proof.conclusion p)) (Proof.rec onAxiom onHypothesis onMp onGen p) := by
  intro axiomCase hypothesisCase mpCase genCase
  have accepted : ∀ p, isProof L T p = 1 →
      (∃ A, p = Proof.axiom A ∧ isLogicalAxiom L A = 1) ∨
      (∃ A, p = Proof.hypothesis A ∧ T A = 1) ∨
      (∃ A q r, p = Proof.mp A q r ∧ isProof L T q = 1 ∧ isProof L T r = 1 ∧
        Proof.conclusion q = Formula.imp (Proof.conclusion r) A) ∨
      (∃ q, p = Proof.gen (Proof.conclusion q) q ∧ isProof L T q = 1) := by
    intro p hp
    have hz : ¬ p = 0 := by
      intro h0
      rw [h0, isProof_zero L T] at hp
      exact zero_ne_succ 0 hp
    have reconstruct :
        S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) = p := by
      rw [Proof.rule, Proof.conclusion, Proof.premises, pair_unpair, pair_unpair]
      exact succ_pred p hz
    have node := isProof_node_eq L T (Proof.rule p) (Proof.conclusion p) (Proof.premises p)
    rw [reconstruct] at node
    rw [node] at hp
    by_cases h0 : Proof.rule p = 0
    · rw [and_right (eqb_eq_one (Proof.rule p) 0) h0, ite_succ] at hp
      have hp : ite (eqb (Proof.premises p) 0) (isLogicalAxiom L (Proof.conclusion p)) 0 = 1 := hp
      by_cases hc : Proof.premises p = 0
      · rw [and_right (eqb_eq_one (Proof.premises p) 0) hc, ite_succ] at hp
        have hax : isLogicalAxiom L (Proof.conclusion p) = 1 := hp
        left
        exists Proof.conclusion p
        constructor
        · have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
              Proof.axiom (Proof.conclusion p) := by
            rw [h0, hc]
            rfl
          exact eq_trans (eq_symm reconstruct) form
        · exact hax
      · rw [and_right (eqb_eq_zero (Proof.premises p) 0) hc, ite_zero] at hp
        exact false_elim (zero_ne_succ 0 hp)
    rw [and_right (eqb_eq_zero (Proof.rule p) 0) h0, ite_zero] at hp
    by_cases h1 : Proof.rule p = 1
    · rw [and_right (eqb_eq_one (Proof.rule p) 1) h1, ite_succ] at hp
      have hp : ite (eqb (Proof.premises p) 0) (eqb (T (Proof.conclusion p)) 1) 0 = 1 := hp
      by_cases hc : Proof.premises p = 0
      · rw [and_right (eqb_eq_one (Proof.premises p) 0) hc, ite_succ] at hp
        have ht : eqb (T (Proof.conclusion p)) 1 = 1 := hp
        right
        left
        exists Proof.conclusion p
        constructor
        · have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
              Proof.hypothesis (Proof.conclusion p) := by
            rw [h1, hc]
            rfl
          exact eq_trans (eq_symm reconstruct) form
        · exact and_left (eqb_eq_one _ _) ht
      · rw [and_right (eqb_eq_zero (Proof.premises p) 0) hc, ite_zero] at hp
        exact false_elim (zero_ne_succ 0 hp)
    rw [and_right (eqb_eq_zero (Proof.rule p) 1) h1, ite_zero] at hp
    by_cases h2 : Proof.rule p = 2
    · rw [and_right (eqb_eq_one (Proof.rule p) 2) h2, ite_succ] at hp
      let q := unpairLeft (Proof.premises p)
      let r := unpairRight (Proof.premises p)
      have hp : band (band (isProof L T q) (isProof L T r))
          (eqb (Proof.conclusion q) (Formula.imp (Proof.conclusion r) (Proof.conclusion p))) = 1 :=
        hp
      have parts := and_left (band_eq_one _ _) hp
      have both := and_left (band_eq_one _ _)
        (and_right (bool_eq_one _ (band_bool _ _)) (and_left parts))
      right
      right
      left
      exists Proof.conclusion p
      exists q
      exists r
      have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
          Proof.mp (Proof.conclusion p) q r := by
        rw [h2, Proof.mp, pair_unpair]
      exact ⟨eq_trans (eq_symm reconstruct) form,
        and_right (bool_eq_one _ (isProof_bool L T q)) (and_left both),
        and_right (bool_eq_one _ (isProof_bool L T r)) (and_right both),
        and_left (eqb_ne_zero _ _) (and_right parts)⟩
    rw [and_right (eqb_eq_zero (Proof.rule p) 2) h2, ite_zero] at hp
    by_cases h3 : Proof.rule p = 3
    · rw [and_right (eqb_eq_one (Proof.rule p) 3) h3, ite_succ] at hp
      let q := Proof.premises p
      have hp : band (isProof L T q)
          (eqb (Proof.conclusion p) (Formula.all (Proof.conclusion q))) = 1 := hp
      have parts := and_left (band_eq_one _ _) hp
      have he := and_left (eqb_ne_zero _ _) (and_right parts)
      right
      right
      right
      exists q
      have form : S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) =
          Proof.gen (Proof.conclusion q) q := by
        rw [h3, he]
        rfl
      exact ⟨eq_trans (eq_symm reconstruct) form,
        and_right (bool_eq_one _ (isProof_bool L T q)) (and_left parts)⟩
    rw [and_right (eqb_eq_zero (Proof.rule p) 3) h3, ite_zero] at hp
    exact false_elim (zero_ne_succ 0 hp)
  let translate := Proof.rec onAxiom onHypothesis onMp onGen
  let expected := fun p => pair 1 (map (Proof.conclusion p))
  let actual := fun p => ite (isProof L T p)
    (pair (isProof M U (translate p)) (Proof.conclusion (translate p))) (expected p)
  have invariant : ∀ p, actual p = expected p := by
    apply strong_induction_eq actual expected
    intro p ih
    have earlier : ∀ q, q < p → isProof L T q = 1 →
        IsProofOf M U (map (Proof.conclusion q)) (translate q) := by
      intro q hq valid
      have h : ite (isProof L T q)
          (pair (isProof M U (translate q)) (Proof.conclusion (translate q)))
          (pair 1 (map (Proof.conclusion q))) = pair 1 (map (Proof.conclusion q)) := ih q hq
      rw [valid] at h
      exact pair_injective _ _ _ _ h
    change ite (isProof L T p)
        (pair (isProof M U (translate p)) (Proof.conclusion (translate p)))
        (expected p) = expected p
    by_cases hv : isProof L T p = 0
    · rw [hv]
      rfl
    have valid := and_right (bool_eq_one _ (isProof_bool L T p)) hv
    have mapped : IsProofOf M U (map (Proof.conclusion p)) (translate p) := by
      change IsProofOf M U (map (Proof.conclusion p)) (Proof.rec onAxiom onHypothesis onMp onGen p)
      rcases accepted p valid with ha | hh | hm | hg
      · rcases ha with ⟨A, hp, hax⟩
        rw [hp, Proof.rec_axiom onAxiom onHypothesis onMp onGen, Proof.conclusion_axiom A]
        exact axiomCase A hax
      · rcases hh with ⟨A, hp, ht⟩
        rw [hp, Proof.rec_hypothesis onAxiom onHypothesis onMp onGen, Proof.conclusion_hypothesis A]
        exact hypothesisCase A ht
      · rcases hm with ⟨A, q, r, hp, hq, hr, hc⟩
        have hql : q < p := by
          rw [hp]
          exact Proof.left_lt_mp A q r
        have hrl : r < p := by
          rw [hp]
          exact Proof.right_lt_mp A q r
        rw [hp, Proof.rec_mp onAxiom onHypothesis onMp onGen, Proof.conclusion_mp A q r]
        exact mpCase A q r (translate q) (translate r) hq hr hc
          (earlier q hql hq) (earlier r hrl hr)
      · rcases hg with ⟨q, hp, hq⟩
        have hql : q < p := by
          rw [hp]
          exact Proof.premise_lt_gen (Proof.conclusion q) q
        rw [hp, Proof.rec_gen onAxiom onHypothesis onMp onGen,
          Proof.conclusion_gen (Proof.conclusion q) q]
        exact genCase q (translate q) hq (earlier q hql hq)
    rw [ite_of_ne_zero _ _ _ hv, and_left mapped, and_right mapped]
  intro p valid
  have h : ite (isProof L T p)
      (pair (isProof M U (translate p)) (Proof.conclusion (translate p)))
      (pair 1 (map (Proof.conclusion p))) = pair 1 (map (Proof.conclusion p)) := invariant p
  rw [valid] at h
  exact pair_injective _ _ _ _ h

end FOL

/-! ## Interpreting proofs in an inhabited class -/

namespace FOL.SetTheory

open Formula

/-- Guard exactly the free-variable positions counted by the source formula's bound. -/
def guardedFormula : Nat → Nat → Nat := fun C A => guarded C (bound language A) A

def guardedAxiom (U : Nat → Nat) : Nat → Nat → Nat → Nat := fun C inhabited A =>
  let m := bound language A;
  let n := max m (S A);
  guardOpenContract U C m n (relativize C A) inhabited (guardedLogicalAxiom U C n A)

theorem guardedAxiom_correct (U : Nat → Nat) : ∀ C inhabited A, bound language C ≤ 1 →
    IsProofOf language U (ex C) inhabited → isLogicalAxiom language A = 1 →
    IsProofOf language U (guardedFormula C A) (guardedAxiom U C inhabited A) := by
  intro C inhabited A hc hi ha
  let m := bound language A
  let n := max m (S A)
  have within : bound language (relativize C A) ≤ m := by
    rw [bound_relativize C hc A]
    exact le_refl m
  exact guardOpenContract_correct U C m n (relativize C A) inhabited (guardedLogicalAxiom U C n A)
    hc within (le_max_left m (S A)) hi
    (guardedLogicalAxiom_correct_of_lt U C n A hc (le_max_right m (S A)) ha)

def guardedModusPonens (U : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun C inhabited A B p q =>
    let a := bound language A;
    let b := bound language B;
    let n := max a b;
    let q' := guardOpenWeaken C a n (relativize C A) q;
    guardOpenContract U C b n (relativize C B) inhabited (guardedMp U C n A B p q')

theorem guardedModusPonens_correct (U : Nat → Nat) : ∀ C inhabited A B p q,
    bound language C ≤ 1 → IsProofOf language U (ex C) inhabited →
    IsProofOf language U (guardedFormula C (imp A B)) p →
    IsProofOf language U (guardedFormula C A) q →
    IsProofOf language U (guardedFormula C B) (guardedModusPonens U C inhabited A B p q) := by
  intro C inhabited A B p q hc hi hp hq
  let a := bound language A
  let b := bound language B
  let n := max a b
  let q' := guardOpenWeaken C a n (relativize C A) q
  have implication : IsProofOf language U (guarded C n (imp A B)) p := by
    rw [guardedFormula, bound_imp] at hp
    exact hp
  have second := guardOpenWeaken_correct U C a n (relativize C A) q (le_max_left a b) hq
  have within : bound language (relativize C B) ≤ b := by
    rw [bound_relativize C hc B]
    exact le_refl b
  exact guardOpenContract_correct U C b n (relativize C B) inhabited (guardedMp U C n A B p q')
    hc within (le_max_right a b) hi (guardedMp_correct U C n A B p q' implication second)

/-- Recursively translate the logical and theory axiom leaves, modus ponens, and generalization.
`hyp A` supplies the proof for a source theory axiom `A`. -/
def translateProof (U hyp : Nat → Nat) : Nat → Nat → Nat → Nat := fun C inhabited =>
  Proof.rec (guardedAxiom U C inhabited) hyp
    (fun B _ r x y => guardedModusPonens U C inhabited (Proof.conclusion r) B x y)
    (fun _ q x => guardedGen U C (Proof.conclusion q) x)

theorem translateProof_correct (T U hyp : Nat → Nat) : ∀ C inhabited, bound language C ≤ 1 →
    IsProofOf language U (ex C) inhabited →
    (∀ A, T A = 1 → IsProofOf language U (guardedFormula C A) (hyp A)) →
    ∀ A p, IsProofOf language T A p →
      IsProofOf language U (guardedFormula C A) (translateProof U hyp C inhabited p) := by
  intro C inhabited hc hi axioms A p hp
  let mp := fun B q r x y => guardedModusPonens U C inhabited (Proof.conclusion r) B x y
  let gen := fun A q x => guardedGen U C (Proof.conclusion q) x
  have check := isProofOf_rec_map language language T U (guardedFormula C)
    (guardedAxiom U C inhabited) hyp mp gen
    (fun B h => guardedAxiom_correct U C inhabited B hc hi h)
    axioms
    (by
      intro B q r x y hq hr eq px py
      rw [eq] at px
      exact guardedModusPonens_correct U C inhabited (Proof.conclusion r) B x y hc hi px py)
    (fun q x hq px => guardedGen_correct U C (classAt_zero C hc)
      (fun i => eq_symm (shift_classAt C i hc)) (Proof.conclusion q) x px) p (and_left hp)
  rw [and_right hp] at check
  exact check

end FOL.SetTheory

/-! ## Lifting implications to guarded open formulas

`guardedConsequence` combines a proof of `A^C → B^C` with a guarded proof of `A` to produce a
guarded proof of `B`.
-/

namespace FOL.SetTheory

open Formula

/-- Apply a proved implication to a proof of its premise under n free-variable guards. -/
def guardOpenConsequence (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun C n A B rule premise =>
    let first := Proof.mp (imp (guardOpen C n A) (guardOpen C n B))
      (guardOpenDistributionProof T C n A B) (guardOpenLift C n (imp A B) rule);
    Proof.mp (guardOpen C n B) first premise

theorem guardOpenConsequence_correct (T : Nat → Nat) : ∀ C n A B rule premise,
    IsProofOf language T (imp A B) rule → IsProofOf language T (guardOpen C n A) premise →
    IsProofOf language T (guardOpen C n B) (guardOpenConsequence T C n A B rule premise) := by
  intro C n A B rule premise hr hp
  let U := guardOpen C n (imp A B)
  let V := guardOpen C n A
  let W := guardOpen C n B
  let dist := guardOpenDistributionProof T C n A B
  let lifted := guardOpenLift C n (imp A B) rule
  have first := IsProofOf.mp language T U (imp V W) dist lifted
    (guardOpenDistributionProof_correct T C n A B) (guardOpenLift_correct T C n (imp A B) rule hr)
  exact IsProofOf.mp language T V W (Proof.mp (imp V W) dist lifted) premise first hp

/-- Apply a relativized implication to a guarded premise. Give both proofs a common list of
class premises for modus ponens, then discharge the guards for variables absent from the result. -/
def guardedConsequence (T : Nat → Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun C inhabited A B p q =>
    let a := bound language A;
    let b := bound language B;
    let n := max a b;
    let hp := guardOpenLift C n (imp (relativize C A) (relativize C B)) p;
    let hq := guardOpenWeaken C a n (relativize C A) q;
    guardOpenContract T C b n (relativize C B) inhabited (guardedMp T C n A B hp hq)

theorem guardedConsequence_correct (T : Nat → Nat) : ∀ C inhabited A B p q,
    bound language C ≤ 1 → IsProofOf language T (ex C) inhabited →
    IsProofOf language T (imp (relativize C A) (relativize C B)) p →
    IsProofOf language T (guardedFormula C A) q →
    IsProofOf language T (guardedFormula C B) (guardedConsequence T C inhabited A B p q) := by
  intro C inhabited A B p q hc hi hp hq
  let a := bound language A
  let b := bound language B
  let n := max a b
  let I := imp (relativize C A) (relativize C B)
  let p' := guardOpenLift C n I p
  let q' := guardOpenWeaken C a n (relativize C A) q
  have implication : IsProofOf language T (guarded C n (imp A B)) p' := by
    rw [guarded, relativize_imp]
    exact guardOpenLift_correct T C n I p hp
  have premise := guardOpenWeaken_correct T C a n (relativize C A) q (le_max_left a b) hq
  have within : bound language (relativize C B) ≤ b := by
    rw [bound_relativize C hc B]
    exact le_refl b
  exact guardOpenContract_correct T C b n (relativize C B) inhabited (guardedMp T C n A B p' q')
    hc within (le_max_right a b) hi (guardedMp_correct T C n A B p' q' implication premise)

end FOL.SetTheory

end
