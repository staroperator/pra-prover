module

public import PRAProver.Library.FOL.Arithmetic.Defs

/-!
# The arithmetical hierarchy

- `Arithmetic.hasHierarchy_imp`, `Arithmetic.hasHierarchy_all`, and `Arithmetic.hasHierarchy_ex`
  describe how to check implications and quantified formulas.
- `Arithmetic.hasHierarchy_subst` proves that substituting terms for free variables preserves
  the result of the check at every level. `Arithmetic.isSigma₁_subst` gives the Σ₁ case.
- `classify_sigma₁` proves `Arithmetic.isSigma₁ A = 1`. It can use Σ₁ hypotheses about the
  formula parameters in `A`.
- `proveSigma₁` registers this procedure for `Arithmetic.hasHierarchy`, so `pinduction` can
  check that the induction formula is Σ₁ when it applies `ISigma₁.sigma₁_induction`.
-/

namespace FOL

set_option pra.maxDepth 8192

pra

namespace Arithmetic

/-! ## Recursion on arithmetic terms -/

theorem rec_zero (v c : Nat → Nat) (app : Nat → Nat → Nat) :
    Term.rec v c app language (fol_term[Arithmetic | 0]) = c language.zero :=
  Term.rec_const v c app language language.zero isConstant_zero

theorem rec_succ (v c : Nat → Nat) (app : Nat → Nat → Nat) : ∀ t,
    Term.rec v c app language (Term.app language language.succ t) =
      app language.succ (Term.rec v c app language t) :=
  fun t => Term.rec_app_one v c app language language.succ t isFunction_succ succ_arity

theorem rec_add (v c : Nat → Nat) (app : Nat → Nat → Nat) : ∀ t u,
    Term.rec v c app language (Term.app language language.add (pair t u)) =
      app language.add (pair (Term.rec v c app language t) (Term.rec v c app language u)) := by
  intro t u
  exact Term.rec_app_two v c app language language.add t u isFunction_add add_arity

theorem rec_mul (v c : Nat → Nat) (app : Nat → Nat → Nat) : ∀ t u,
    Term.rec v c app language (Term.app language language.mul (pair t u)) =
      app language.mul (pair (Term.rec v c app language t) (Term.rec v c app language u)) := by
  intro t u
  exact Term.rec_app_two v c app language language.mul t u isFunction_mul mul_arity

/-- The test for equality with `#0` returns `1` for the variable of index zero and `0` for every
other term. -/
theorem eqb_var_zero : ∀ t, eqb t (Term.var language 0) =
    Term.rec isZero (fun _ => 0) (fun _ _ => 0) language t := by
  let test := Term.rec isZero (fun _ => 0) (fun _ _ => 0) language
  apply Term.cases (fun t => eqb t (Term.var language 0) = test t) language
  · intro j hj
    rw [Term.rec_const _ _ _ language j hj]
    apply and_right (eqb_eq_zero _ _)
    intro h
    have clash := eq_congr test h
    rw [Term.rec_const _ _ _ language j hj, Term.rec_var _ _ _] at clash
    exact zero_ne_succ 0 clash
  · intro i
    rw [Term.rec_var _ _ _]
    by_cases h : i = 0
    · rw [h, eqb_self]
      rfl
    · rw [and_right (isZero_eq_zero i) h]
      apply and_right (eqb_eq_zero _ _)
      intro he
      have indices := eq_congr (Term.arg language) he
      rw [Term.arg_var, Term.arg_var] at indices
      exact h indices
  · intro j xs hj
    rw [Term.rec_app _ _ _ language j xs hj]
    apply and_right (eqb_eq_zero _ _)
    intro h
    have clash := eq_congr test h
    rw [Term.rec_app _ _ _ language j xs hj, Term.rec_var _ _ _] at clash
    exact zero_ne_succ 0 clash

theorem rec_subst_of_var_eq (v g : Nat → Nat) (op : Nat → Nat → Nat) (f : Nat → Nat) :
    (∀ i, Term.rec v (fun _ => 0) op language (f i) = g i) → ∀ t,
    Term.rec v (fun _ => 0) op language (Term.subst f language t) =
      Term.rec g (fun _ => 0) op language t := by
  intro vars
  apply Term.induction_eq _ _ language
  · intro j hj
    rw [Term.subst_const f language j hj, Term.rec_const v _ op language j hj,
      Term.rec_const g _ op language j hj]
  · intro i
    rw [Term.subst_var f, Term.rec_var g _ op]
    exact vars i
  · intro j xs hj ih
    rw [Term.subst_app f language j xs hj, Term.rec_app v _ op language j _ hj,
      Tuple.map_map (Term.rec v (fun _ => 0) op language) (Term.subst f language),
      Term.rec_app g _ op language j xs hj]
    exact eq_congr (op j) (Tuple.map_congr_of_get_eq _ _ _ xs ih)

theorem rec_const_zero (op : Nat → Nat → Nat) : (∀ j, op j 0 = 0) → ∀ t,
    Term.rec (fun _ => 0) (fun _ => 0) op language t = 0 := by
  intro zero
  apply Term.induction_eq _ _ language
  · intro j hj
    exact Term.rec_const (fun _ => 0) (fun _ => 0) op language j hj
  · intro i
    exact Term.rec_var (fun _ => 0) (fun _ => 0) op language i
  · intro j xs hj ih
    rw [Term.rec_app (fun _ => 0) (fun _ => 0) op language j xs hj,
      Tuple.map_congr_of_get_eq (Term.rec (fun _ => 0) (fun _ => 0) op language)
        (fun _ => 0) (Language.functionSymbolArity language j) xs ih, Tuple.map_const_zero]
    exact zero j

theorem rec_liftSubst (v : Nat → Nat) (op : Nat → Nat → Nat) (f : Nat → Nat)
    (k d : Nat) : (∀ j, op j 0 = 0) → (∀ i, k ≤ i → v i = 0) → k ≤ d → ∀ t,
    Term.rec v (fun _ => 0) op language (Term.subst (liftSubst f language d) language t) =
      Term.rec v (fun _ => 0) op language t := by
  intro zero vars hd
  apply rec_subst_of_var_eq v v op (liftSubst f language d)
  intro i
  by_cases hi : i < d
  · rw [liftSubst_of_lt f language d i hi, Term.rec_var v _ op]
  · have hdi := le_of_not_lt d i hi
    rw [liftSubst_of_le f language d i hdi, vars i (le_trans k d i hd hdi)]
    have shift := rec_subst_of_var_eq v (fun _ => 0) op (fun j => Term.var language (j + d))
      (fun j => eq_trans (Term.rec_var v _ op language (j + d))
        (vars (j + d) (le_trans k d (j + d) hd (le_add_left j d))))
    exact eq_trans (shift (f (i - d))) (rec_const_zero op zero (f (i - d)))

theorem eq_lt_of_isRelation : ∀ j, Language.IsRelation language j → j = language.lt := by
  intro j h
  by_cases small : j < 1
  · exact eq_zero_of_lt_one j small
  · have large := le_of_not_lt 1 j small
    rw [Language.IsRelation, relationCount_language, relationFamilyCount_language,
      ltb_eq_zero_of_ge j 1 large, ite_zero, add_zero] at h
    exact false_elim (not_lt_self 1 (lt_of_le_of_lt 1 _ 1 (le_add_right 1 _) h))

end Arithmetic

namespace Arithmetic.Hierarchy

/-! ## Hierarchy level bounds and constructor equations -/

theorem dual_le_succ : ∀ l, dual l ≤ S l := by
  intro l
  apply ite_le _ _ _ _
  · apply ite_le _ _ _ _
    · exact le_refl (S l)
    · exact le_succ_of_le _ _ (sub_le l 1)
  · exact zero_le _

theorem allBodyLevelCode_le : ∀ l, allBodyLevelCode l ≤ l :=
  fun l => ite_le (isSigma l) (pred l) l l (sub_le l 1) (le_refl l)

theorem exBodyLevelCode_le : ∀ l, exBodyLevelCode l ≤ l :=
  fun l => ite_le (isSigma l) l (l - 3) l (le_refl l) (sub_le l 3)

end Arithmetic.Hierarchy

namespace Arithmetic

open Hierarchy

theorem head_falsum : Formula.head language Formula.falsum = 0 := Formula.head_verum language

theorem head_lt : ∀ xs, Formula.head language (Formula.rel language language.lt xs) = 6 :=
  fun xs => Formula.head_rel language language.lt xs isRelation_lt

theorem arg_lt : ∀ xs, Formula.arg language (Formula.rel language language.lt xs) = xs :=
  fun xs => Formula.arg_rel language language.lt xs isRelation_lt

theorem hasHierarchy_falsum : ∀ l, hasHierarchy Formula.falsum l = 1 := by
  intro l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair, head_falsum]
  rfl

theorem hasHierarchy_verum : ∀ l, hasHierarchy Formula.verum l = 1 := by
  intro l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair, Formula.head_verum]
  rfl

theorem hasHierarchy_equal : ∀ t u l, hasHierarchy (Formula.equal language t u) l = 1 := by
  intro t u l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair, Formula.head_equal]
  rfl

theorem hasHierarchy_lt : ∀ args l,
    hasHierarchy (Formula.rel language language.lt args) l = 1 := by
  intro args l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair,
    Formula.head_rel language language.lt args isRelation_lt]
  rfl

theorem hasHierarchy_imp : ∀ A B l, hasHierarchy (Formula.imp A B) l =
    band (hasHierarchy A (dual l)) (hasHierarchy B l) := by
  intro A B l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair,
    Formula.head_imp, Formula.arg_imp, unpairLeft_pair, unpairRight_pair]
  change band (Sequence.rget _ (pair A (dual l))) (Sequence.rget _ (pair B l)) = _
  rw [Sequence.rget_generate _ _ _ (pair_lt_of_lt_of_le_succ _ _ _ _
      (Formula.left_lt_imp A B) (dual_le_succ l)),
    Sequence.rget_generate _ _ _ (pair_lt_left _ _ _ _ (Formula.right_lt_imp A B) (le_refl l))]
  rfl

theorem hasHierarchy_conj : ∀ A B l, hasHierarchy (Formula.conj A B) l =
    band (hasHierarchy A l) (hasHierarchy B l) := by
  intro A B l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair,
    Formula.head_conj, Formula.arg_conj, unpairLeft_pair, unpairRight_pair]
  change band (Sequence.rget _ (pair A l)) (Sequence.rget _ (pair B l)) = _
  rw [Sequence.rget_generate _ _ _ (pair_lt_of_lt_of_le_succ _ _ _ _
      (Formula.left_lt_conj A B) (le_succ_self l)),
    Sequence.rget_generate _ _ _ (pair_lt_left _ _ _ _ (Formula.right_lt_conj A B) (le_refl l))]
  rfl

theorem hasHierarchy_disj : ∀ A B l, hasHierarchy (Formula.disj A B) l =
    band (hasHierarchy A l) (hasHierarchy B l) := by
  intro A B l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair,
    Formula.head_disj, Formula.arg_disj, unpairLeft_pair, unpairRight_pair]
  change band (Sequence.rget _ (pair A l)) (Sequence.rget _ (pair B l)) = _
  rw [Sequence.rget_generate _ _ _ (pair_lt_of_lt_of_le_succ _ _ _ _
      (Formula.left_lt_disj A B) (le_succ_self l)),
    Sequence.rget_generate _ _ _ (pair_lt_left _ _ _ _ (Formula.right_lt_disj A B) (le_refl l))]
  rfl

theorem hasHierarchy_all : ∀ A l, hasHierarchy (Formula.all A) l =
    ite (isBoundedAll A) (hasHierarchy A l)
      (band (allBodyLevelCode l) (hasHierarchy A (allBodyLevelCode l))) := by
  intro A l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair,
    Formula.head_all, Formula.arg_all]
  change ite _ (Sequence.rget _ (pair A l)) (band _ (Sequence.rget _ (pair A _))) = _
  rw [Sequence.rget_generate _ _ _ (pair_lt_left _ _ _ _ (Formula.body_lt_all A) (le_refl l)),
    Sequence.rget_generate _ _ _ (pair_lt_left _ _ _ _ (Formula.body_lt_all A)
      (allBodyLevelCode_le l))]
  rfl

theorem hasHierarchy_ex : ∀ A l, hasHierarchy (Formula.ex A) l =
    ite (isBoundedEx A) (hasHierarchy A l)
      (band (exBodyLevelCode l) (hasHierarchy A (exBodyLevelCode l))) := by
  intro A l
  rw [hasHierarchy, covrec, unpairLeft_pair, unpairRight_pair,
    Formula.head_ex, Formula.arg_ex]
  change ite _ (Sequence.rget _ (pair A l)) (band _ (Sequence.rget _ (pair A _))) = _
  rw [Sequence.rget_generate _ _ _ (pair_lt_left _ _ _ _ (Formula.body_lt_ex A) (le_refl l)),
    Sequence.rget_generate _ _ _ (pair_lt_left _ _ _ _ (Formula.body_lt_ex A)
      (exBodyLevelCode_le l))]
  rfl

end Arithmetic

namespace Arithmetic.Hierarchy

/-! ## Substitution under quantifiers -/

theorem isBound_lt_liftSubst (f : Nat → Nat) (d : Nat) : 1 ≤ d → ∀ x y,
    isBound (lt (Term.subst (liftSubst f language d) language x)
      (Term.subst (liftSubst f language d) language y)) = isBound (lt x y) := by
  let occursZero := Term.rec isZero (fun _ => 0) (fun j xs =>
    ite (eqb j language.succ) xs (bor (unpairLeft xs) (unpairRight xs))) language
  intro hd x y
  have occurs : ∀ t, occursZero (Term.subst (liftSubst f language d) language t) =
      occursZero t := by
    apply rec_liftSubst isZero (fun j args => ite (eqb j language.succ) args
      (bor (unpairLeft args) (unpairRight args))) f 1 d
    · intro j
      exact ite_self (eqb j language.succ) 0
    · exact fun i hi => isZero_of_one_le i hi
    · exact hd
  have var := rec_liftSubst isZero (fun _ _ => 0) f 1 d
    (fun _ => rfl) (fun i hi => isZero_of_one_le i hi) hd x
  rw [lt, lt, isBound, isBound, head_lt, head_lt, arg_lt, arg_lt]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  rw [eqb_var_zero, eqb_var_zero, var, occurs y]

theorem isBound_substWithDepth (f : Nat → Nat) (d : Nat) : 1 ≤ d → ∀ A,
    isBound (Formula.substWithDepth (liftSubst f language) language A d) = isBound A := by
  intro hd
  apply Formula.cases (fun A => isBound
    (Formula.substWithDepth (liftSubst f language) language A d) = isBound A) language
  · rw [Formula.substWithDepth_falsum (liftSubst f language)]
  · rw [Formula.substWithDepth_verum (liftSubst f language)]
  · intro t u
    rw [Formula.substWithDepth_equal (liftSubst f language)]
    rw [isBound, isBound, Formula.head_equal, Formula.head_equal]
    exact band_zero_congr _ _ _ rfl
  · intro j xs hj
    rw [eq_lt_of_isRelation j hj, ← pair_unpair xs,
      Formula.substWithDepth_rel _ language language.lt _ d isRelation_lt, lt_arity,
      Tuple.map_two (Term.subst (liftSubst f language d) language)]
    exact isBound_lt_liftSubst f d hd _ _
  · intro A B
    rw [Formula.substWithDepth_imp (liftSubst f language)]
    rw [isBound, isBound, Formula.head_imp, Formula.head_imp]
    exact band_zero_congr _ _ _ rfl
  · intro A B
    rw [Formula.substWithDepth_conj (liftSubst f language)]
    rw [isBound, isBound, Formula.head_conj, Formula.head_conj]
    exact band_zero_congr _ _ _ rfl
  · intro A B
    rw [Formula.substWithDepth_disj (liftSubst f language)]
    rw [isBound, isBound, Formula.head_disj, Formula.head_disj]
    exact band_zero_congr _ _ _ rfl
  · intro A
    rw [Formula.substWithDepth_all (liftSubst f language)]
    rw [isBound, isBound, Formula.head_all, Formula.head_all]
    exact band_zero_congr _ _ _ rfl
  · intro A
    rw [Formula.substWithDepth_ex (liftSubst f language)]
    rw [isBound, isBound, Formula.head_ex, Formula.head_ex]
    exact band_zero_congr _ _ _ rfl

theorem isBoundedAll_and_isBoundedEx_substWithDepth (f : Nat → Nat) (d : Nat) : 1 ≤ d → ∀ A,
    isBoundedAll (Formula.substWithDepth (liftSubst f language) language A d) = isBoundedAll A ∧
    isBoundedEx (Formula.substWithDepth (liftSubst f language) language A d) = isBoundedEx A := by
  intro hd
  have preserves := isBound_substWithDepth f d hd
  apply Formula.cases (fun A =>
    let B := Formula.substWithDepth (liftSubst f language) language A d;
    isBoundedAll B = isBoundedAll A ∧ isBoundedEx B = isBoundedEx A) language
  · rw [Formula.substWithDepth_falsum (liftSubst f language)]
    exact ⟨rfl, rfl⟩
  · rw [Formula.substWithDepth_verum (liftSubst f language)]
    exact ⟨rfl, rfl⟩
  · intro t u
    rw [Formula.substWithDepth_equal (liftSubst f language)]
    repeat first | rw [isBoundedAll] | rw [isBoundedEx]
    repeat rw [Formula.head_equal]
    exact ⟨band_zero_congr _ _ _ rfl, band_zero_congr _ _ _ rfl⟩
  · intro j xs hj
    rw [Formula.substWithDepth_rel (liftSubst f language) language j xs d hj]
    repeat first | rw [isBoundedAll] | rw [isBoundedEx]
    repeat rw [Formula.head_rel language j _ hj]
    exact ⟨band_zero_congr _ _ _ rfl, band_zero_congr _ _ _ rfl⟩
  · intro A B
    rw [Formula.substWithDepth_imp (liftSubst f language)]
    repeat first | rw [isBoundedAll] | rw [isBoundedEx]
    repeat rw [Formula.head_imp]
    repeat first | rw [Formula.arg_imp] | rw [unpairLeft_pair] | rw [unpairRight_pair]
    repeat rw [preserves]
    exact ⟨rfl, rfl⟩
  · intro A B
    rw [Formula.substWithDepth_conj (liftSubst f language)]
    repeat first | rw [isBoundedAll] | rw [isBoundedEx]
    repeat rw [Formula.head_conj]
    repeat first | rw [Formula.arg_conj] | rw [unpairLeft_pair] | rw [unpairRight_pair]
    repeat rw [preserves]
    exact ⟨rfl, rfl⟩
  · intro A B
    rw [Formula.substWithDepth_disj (liftSubst f language)]
    repeat first | rw [isBoundedAll] | rw [isBoundedEx]
    repeat rw [Formula.head_disj]
    exact ⟨band_zero_congr _ _ _ rfl, band_zero_congr _ _ _ rfl⟩
  · intro A
    rw [Formula.substWithDepth_all (liftSubst f language)]
    repeat first | rw [isBoundedAll] | rw [isBoundedEx]
    repeat rw [Formula.head_all]
    exact ⟨band_zero_congr _ _ _ rfl, band_zero_congr _ _ _ rfl⟩
  · intro A
    rw [Formula.substWithDepth_ex (liftSubst f language)]
    repeat first | rw [isBoundedAll] | rw [isBoundedEx]
    repeat rw [Formula.head_ex]
    exact ⟨band_zero_congr _ _ _ rfl, band_zero_congr _ _ _ rfl⟩

/-- Capture-avoiding term substitution beneath `d` binders preserves `hasHierarchy` at every level
`l`. -/
theorem hasHierarchy_substWithDepth (f : Nat → Nat) : ∀ A d l,
    hasHierarchy (Formula.substWithDepth (liftSubst f language) language A d) l =
      hasHierarchy A l := by
  let subst := fun A d => Formula.substWithDepth (liftSubst f language) language A d
  let rank := fun A d l => pair (pair A d) l
  have step : ∀ A d l, (∀ B e k, rank B e k < rank A d l →
      hasHierarchy (subst B e) k = hasHierarchy B k) →
      hasHierarchy (subst A d) l = hasHierarchy A l := by
    apply Formula.cases (fun A => ∀ d l, (∀ B e k, rank B e k < rank A d l →
      hasHierarchy (subst B e) k = hasHierarchy B k) →
      hasHierarchy (subst A d) l = hasHierarchy A l) language
    · intro d l ih
      rw [Formula.substWithDepth_falsum (liftSubst f language)]
    · intro d l ih
      rw [Formula.substWithDepth_verum (liftSubst f language)]
    · intro t u d l ih
      rw [Formula.substWithDepth_equal (liftSubst f language), hasHierarchy_equal,
        hasHierarchy_equal]
    · intro j xs hj d l ih
      rw [eq_lt_of_isRelation j hj, Formula.substWithDepth_rel _ language language.lt _ d
        isRelation_lt, hasHierarchy_lt, hasHierarchy_lt]
    · intro A B d l ih
      rw [Formula.substWithDepth_imp (liftSubst f language), hasHierarchy_imp, hasHierarchy_imp]
      rw [ih A d (dual l) (pair_lt_of_lt_of_le_succ _ _ _ _
        (pair_lt_left _ _ _ _ (Formula.left_lt_imp A B) (le_refl d)) (dual_le_succ l)),
        ih B d l (pair_lt_left _ _ _ _
          (pair_lt_left _ _ _ _ (Formula.right_lt_imp A B) (le_refl d)) (le_refl l))]
    · intro A B d l ih
      rw [Formula.substWithDepth_conj (liftSubst f language), hasHierarchy_conj, hasHierarchy_conj]
      rw [ih A d l (pair_lt_of_lt_of_le_succ _ _ _ _
        (pair_lt_left _ _ _ _ (Formula.left_lt_conj A B) (le_refl d)) (le_succ_self l)),
        ih B d l (pair_lt_left _ _ _ _
          (pair_lt_left _ _ _ _ (Formula.right_lt_conj A B) (le_refl d)) (le_refl l))]
    · intro A B d l ih
      rw [Formula.substWithDepth_disj (liftSubst f language), hasHierarchy_disj, hasHierarchy_disj]
      rw [ih A d l (pair_lt_of_lt_of_le_succ _ _ _ _
        (pair_lt_left _ _ _ _ (Formula.left_lt_disj A B) (le_refl d)) (le_succ_self l)),
        ih B d l (pair_lt_left _ _ _ _
          (pair_lt_left _ _ _ _ (Formula.right_lt_disj A B) (le_refl d)) (le_refl l))]
    · intro A d l ih
      have child := Formula.binder_rank_lt A d
      have guard := and_left (isBoundedAll_and_isBoundedEx_substWithDepth f (S d)
        (and_right (succ_le_succ 0 d) (zero_le d)) A)
      rw [Formula.substWithDepth_all (liftSubst f language), hasHierarchy_all, hasHierarchy_all,
        guard]
      rw [ih A (S d) l (pair_lt_left _ _ _ _ child (le_refl l)),
        ih A (S d) (allBodyLevelCode l) (pair_lt_left _ _ _ _ child (allBodyLevelCode_le l))]
    · intro A d l ih
      have child := Formula.ex_rank_lt A d
      have guard := and_right (isBoundedAll_and_isBoundedEx_substWithDepth f (S d)
        (and_right (succ_le_succ 0 d) (zero_le d)) A)
      rw [Formula.substWithDepth_ex (liftSubst f language), hasHierarchy_ex, hasHierarchy_ex,
        guard]
      rw [ih A (S d) l (pair_lt_left _ _ _ _ child (le_refl l)),
        ih A (S d) (exBodyLevelCode l) (pair_lt_left _ _ _ _ child (exBodyLevelCode_le l))]
  let getFormula := fun i => unpairLeft (unpairLeft i)
  let depth := fun i => unpairRight (unpairLeft i)
  have total : ∀ i, hasHierarchy (subst (getFormula i) (depth i)) (unpairRight i) =
      hasHierarchy (getFormula i) (unpairRight i) := by
    apply strong_induction_eq
      (fun i => hasHierarchy (subst (getFormula i) (depth i)) (unpairRight i))
      (fun i => hasHierarchy (getFormula i) (unpairRight i))
    intro i ih
    apply step (getFormula i) (depth i) (unpairRight i)
    intro B e k h
    have id : rank (getFormula i) (depth i) (unpairRight i) = i := by
      change pair (pair (unpairLeft (unpairLeft i)) (unpairRight (unpairLeft i)))
        (unpairRight i) = i
      rw [pair_unpair, pair_unpair]
    rw [id] at h
    have hb := ih (pair (pair B e) k) h
    repeat first | rw [unpairLeft_pair] at hb | rw [unpairRight_pair] at hb
    exact hb
  intro A d l
  have h := total (pair (pair A d) l)
  repeat first | rw [unpairLeft_pair] at h | rw [unpairRight_pair] at h
  exact h

end Arithmetic.Hierarchy

namespace Arithmetic

open Hierarchy

theorem hasHierarchy_subst (f : Nat → Nat) : ∀ A l,
    hasHierarchy (Formula.subst f language A) l = hasHierarchy A l :=
  fun A l => hasHierarchy_substWithDepth f A 0 l

/-- Simultaneous term substitution preserves Σ₁ membership. -/
theorem isSigma₁_subst (f : Nat → Nat) : ∀ A,
    isSigma₁ (Formula.subst f language A) = isSigma₁ A :=
  fun A => hasHierarchy_subst f A 1

theorem isSigma₁_ex : ∀ A, isSigma₁ A = 1 → isSigma₁ (Formula.ex A) = 1 := by
  intro A h
  rw [isSigma₁, hasHierarchy_ex]
  change ite _ (isSigma₁ A) (band 1 (isSigma₁ A)) = 1
  rw [h]
  exact ite_self _ 1

theorem isSigma₁_imp : ∀ A B,
    hasHierarchy A 2 = 1 → isSigma₁ B = 1 → isSigma₁ (Formula.imp A B) = 1 := by
  intro A B ha hb
  rw [isSigma₁, hasHierarchy_imp]
  exact band_eq_one_of_eq_one _ _ ha hb

theorem isSigma₁_conj : ∀ A B,
    isSigma₁ A = 1 → isSigma₁ B = 1 → isSigma₁ (Formula.conj A B) = 1 := by
  intro A B ha hb
  rw [isSigma₁, hasHierarchy_conj]
  exact band_eq_one_of_eq_one _ _ ha hb

theorem isSigma₁_disj : ∀ A B,
    isSigma₁ A = 1 → isSigma₁ B = 1 → isSigma₁ (Formula.disj A B) = 1 := by
  intro A B ha hb
  rw [isSigma₁, hasHierarchy_disj]
  exact band_eq_one_of_eq_one _ _ ha hb

theorem isSigma₁_all_imp : ∀ A B,
    isSigma₁ (Formula.all (Formula.imp A Formula.verum)) = 1 →
    isSigma₁ B = 1 → isSigma₁ (Formula.all (Formula.imp A B)) = 1 := by
  intro A B hg hb
  rw [isSigma₁, hasHierarchy_all, isBoundedAll, Formula.head_imp, Formula.arg_imp,
    unpairLeft_pair] at hg
  rw [hasHierarchy_imp, hasHierarchy_verum] at hg
  rw [isSigma₁, hasHierarchy_all, isBoundedAll, Formula.head_imp, Formula.arg_imp, unpairLeft_pair]
  change ite _ (hasHierarchy (Formula.imp A B) 1) 0 = 1
  rw [isSigma₁] at hb
  rw [hasHierarchy_imp, hb]
  exact hg

/-! ## Δ₁ formulas in IΣ₁

A Δ₁ formula admits induction in IΣ₁ through its Σ₁ equivalent. In `ISigma₁.Delta₁By A w`,
the witness `w` encodes a Σ₁ formula, a Π₁ formula, and an IΣ₁ proof that both are equivalent
to `A`. The two forms give closure under the propositional connectives.

- `ISigma₁.delta₁By_imp` uses the Π₁ form of the premise for the Σ₁ implication and the Σ₁
  form of the premise for the Π₁ implication.
- `ISigma₁.delta₁By_conj` and `ISigma₁.delta₁By_disj` combine equivalents of the same class.
- `ISigma₁.induction_of_iff` transfers induction from a formula `P` to an equivalent formula `A`,
  rewriting the base and successor instances along proved equivalences.
-/

fol_def iffBoth over Arithmetic (A B C : formula) : formula := (A ↔ B) ∧ (A ↔ C)

end Arithmetic

namespace ISigma₁

open Arithmetic Formula

fol_theorem iffBoth_refl (A : formula) : ISigma₁ ⊢ iffBoth A A A := by
  pconstructor
  all_goals (pconstructor; all_goals (pintro h; pexact h))

fol_theorem iffBoth_imp (A B P Q R S : formula) : ISigma₁ ⊢
    iffBoth A P R → iffBoth B Q S → iffBoth (A → B) (R → Q) (P → S) := by
  pintro ⟨hp, hr⟩ ⟨hq, hs⟩
  pconstructor
  · prw [← hr, ← hq]
    pconstructor
    all_goals (pintro h; pexact h)
  · prw [← hp, ← hs]
    pconstructor
    all_goals (pintro h; pexact h)

fol_theorem iffBoth_conj (A B P Q R S : formula) : ISigma₁ ⊢
    iffBoth A P R → iffBoth B Q S → iffBoth (A ∧ B) (P ∧ Q) (R ∧ S) := by
  pintro ⟨hp, hr⟩ ⟨hq, hs⟩
  pconstructor
  · prw [← hp, ← hq]
    pconstructor
    all_goals (pintro h; pexact h)
  · prw [← hr, ← hs]
    pconstructor
    all_goals (pintro h; pexact h)

fol_theorem iffBoth_disj (A B P Q R S : formula) : ISigma₁ ⊢
    iffBoth A P R → iffBoth B Q S → iffBoth (A ∨ B) (P ∨ Q) (R ∨ S) := by
  pintro ⟨hp, hr⟩ ⟨hq, hs⟩
  pconstructor
  · prw [← hp, ← hq]
    pconstructor
    all_goals (pintro h; pexact h)
  · prw [← hr, ← hs]
    pconstructor
    all_goals (pintro h; pexact h)

/-- `Delta₁By A w` states that `w = pair p (pair q r)` where `p` is Σ₁, `q` is Π₁, and `r` is an
IΣ₁ proof of `(A ↔ p) ∧ (A ↔ q)`. -/
def Delta₁By (A w : Nat) : QFProp :=
  let p := unpairLeft w;
  let q := unpairLeft (unpairRight w);
  isSigma₁ p = 1 ∧ hasHierarchy q 2 = 1 ∧
    IsProofOf language isAxiomOf (iffBoth A p q) (unpairRight (unpairRight w))

theorem exists_delta₁By (A p q : Nat) : isSigma₁ p = 1 → hasHierarchy q 2 = 1 →
    (ISigma₁ ⊢ iffBoth ${A} ${p} ${q}) → ∃ w, Delta₁By A w := by
  rintro hp hq ⟨r, hr⟩
  exists pair p (pair q r)
  rw [Delta₁By, unpairLeft_pair, unpairRight_pair, unpairLeft_pair, unpairRight_pair]
  exact ⟨hp, hq, hr⟩

theorem iffBoth_of_delta₁By (A w : Nat) : Delta₁By A w →
    (ISigma₁ ⊢ iffBoth ${A} ${unpairLeft w} ${unpairLeft (unpairRight w)}) :=
  fun h => ⟨unpairRight (unpairRight w), and_right (and_right h)⟩

theorem delta₁By_imp (A B a b : Nat) :
    Delta₁By A a → Delta₁By B b → ∃ w, Delta₁By (imp A B) w := by
  intro ha hb
  apply exists_delta₁By _ (imp (unpairLeft (unpairRight a)) (unpairLeft b))
    (imp (unpairLeft a) (unpairLeft (unpairRight b)))
  · rw [isSigma₁, hasHierarchy_imp]
    exact band_eq_one_of_eq_one _ _ (and_left (and_right ha)) (and_left hb)
  · rw [hasHierarchy_imp]
    exact band_eq_one_of_eq_one _ _ (and_left ha) (and_left (and_right hb))
  · have f := iffBoth_of_delta₁By A a ha
    have g := iffBoth_of_delta₁By B b hb
    pexact (iffBoth_imp ${A} ${B} ${unpairLeft a} ${unpairLeft b}
      ${unpairLeft (unpairRight a)} ${unpairLeft (unpairRight b)})[f, g]

theorem delta₁By_conj (A B a b : Nat) :
    Delta₁By A a → Delta₁By B b → ∃ w, Delta₁By (conj A B) w := by
  intro ha hb
  apply exists_delta₁By _ (conj (unpairLeft a) (unpairLeft b))
    (conj (unpairLeft (unpairRight a)) (unpairLeft (unpairRight b)))
  · rw [isSigma₁, hasHierarchy_conj]
    exact band_eq_one_of_eq_one _ _ (and_left ha) (and_left hb)
  · rw [hasHierarchy_conj]
    exact band_eq_one_of_eq_one _ _ (and_left (and_right ha)) (and_left (and_right hb))
  · have f := iffBoth_of_delta₁By A a ha
    have g := iffBoth_of_delta₁By B b hb
    pexact (iffBoth_conj ${A} ${B} ${unpairLeft a} ${unpairLeft b}
      ${unpairLeft (unpairRight a)} ${unpairLeft (unpairRight b)})[f, g]

theorem delta₁By_disj (A B a b : Nat) :
    Delta₁By A a → Delta₁By B b → ∃ w, Delta₁By (disj A B) w := by
  intro ha hb
  apply exists_delta₁By _ (disj (unpairLeft a) (unpairLeft b))
    (disj (unpairLeft (unpairRight a)) (unpairLeft (unpairRight b)))
  · rw [isSigma₁, hasHierarchy_disj]
    exact band_eq_one_of_eq_one _ _ (and_left ha) (and_left hb)
  · rw [hasHierarchy_disj]
    exact band_eq_one_of_eq_one _ _ (and_left (and_right ha)) (and_left (and_right hb))
  · have f := iffBoth_of_delta₁By A a ha
    have g := iffBoth_of_delta₁By B b hb
    pexact (iffBoth_disj ${A} ${B} ${unpairLeft a} ${unpairLeft b}
      ${unpairLeft (unpairRight a)} ${unpairLeft (unpairRight b)})[f, g]

extract_witness delta₁By_imp delta₁By_conj delta₁By_disj

fol_theorem induction_of_iff (A P : formula of 1) (B : formula) (C : formula of 1) :
    ISigma₁ ⊢ (P(0) → (∀ x, P(x) → P(succ(x))) → ∀ x, P(x)) →
    (∀ x, A(x) ↔ P(x)) → (B ↔ A(0)) → (∀ x, C(x) ↔ A(succ(x))) →
    B → (∀ x, A(x) → C(x)) → ∀ x, A(x) := by
  pintro hi he hz hs hb h x
  papply and_right[he(x)]
  phave step : ∀ y, P(y) → P(succ(y))
  · pintro y hy
    pexact and_left[he(succ(y)), and_left[hs(y), h(y)[and_right[he(y), hy]]]]
  pexact hi[and_left[he(0), and_left[hz, hb]], step](x)

end ISigma₁

end

open PRAProver.Library.FOL.DSL in
run_cmd do
  registerCalculationUnfold `FOL.Arithmetic.isSigma₁
  for name in [`FOL.Arithmetic.Hierarchy.isSigma, `FOL.Arithmetic.Hierarchy.dual,
      `FOL.Arithmetic.Hierarchy.allBodyLevelCode, `FOL.Arithmetic.Hierarchy.exBodyLevelCode,
      `FOL.Arithmetic.Hierarchy.isBound, `FOL.Arithmetic.Hierarchy.isBoundedAll,
      `FOL.Arithmetic.Hierarchy.isBoundedEx] do
    registerCalculationUnfold name
  for name in [`FOL.Arithmetic.rec_zero, `FOL.Arithmetic.rec_succ,
      `FOL.Arithmetic.rec_add, `FOL.Arithmetic.rec_mul,
      `FOL.Term.rec_var, `FOL.Arithmetic.eqb_var_zero] do
    registerCalculation name
  for rule in [`FOL.Arithmetic.hasHierarchy_falsum, `FOL.Arithmetic.hasHierarchy_verum,
      `FOL.Arithmetic.hasHierarchy_equal, `FOL.Arithmetic.hasHierarchy_lt,
      `FOL.Arithmetic.hasHierarchy_imp, `FOL.Arithmetic.hasHierarchy_conj,
      `FOL.Arithmetic.hasHierarchy_disj, `FOL.Arithmetic.hasHierarchy_all,
      `FOL.Arithmetic.hasHierarchy_ex, `FOL.Arithmetic.head_lt, `FOL.Arithmetic.arg_lt,
      `FOL.Formula.head_verum, `FOL.Arithmetic.head_falsum,
      `FOL.Formula.head_equal, `FOL.Formula.head_imp, `FOL.Formula.head_conj,
      `FOL.Formula.head_disj, `FOL.Formula.head_all, `FOL.Formula.head_ex,
      `FOL.Formula.arg_imp, `FOL.Formula.arg_conj] do
    registerCalculation rule

end FOL

public meta section

namespace PRAProver.Library.FOL.ArithmeticTactic

open Lean Elab Command PRAProver.Core PRAProver.Surface PRAProver.Surface.Tactic
open PRAProver.Library.Tactic.Construction PRAProver.Library.FOL.DSL

/-- Prove `FOL.Arithmetic.hasHierarchy a 1 = 1` from Σ₁ closure rules, local Σ₁ hypotheses, and
symbolic calculation. -/
private partial def sigmaProof (hyps : List Predicate) (a : Core.Term) : CommandElabM Proof := do
  let one := numeral 1
  let test := fun a => applyDefinition `FOL.Arithmetic.hasHierarchy [a, one]
  let shortTest := applyDefinition `FOL.Arithmetic.isSigma₁ [a]
  if let some (_, i) := hyps.zipIdx.find? (fun (h, _) =>
      h == .equal (test a) one || h == .equal shortTest one) then
    return .hyp i
  match getAppFnArgs a with
  | (.definition `FOL.Formula.subst [f], [_, b]) =>
    return mkEqTrans (test a) (test b) one
      (applyTheorem `FOL.Arithmetic.isSigma₁_subst [b] [f]) (← sigmaProof hyps b)
  | (.definition `FOL.Formula.ex [], [b]) =>
    return applyTheorem `FOL.Arithmetic.isSigma₁_ex [b] [] [← sigmaProof hyps b]
  | (.definition n [], [b, c]) =>
    if n == `FOL.Formula.conj || n == `FOL.Formula.disj then
      let rule := if n == `FOL.Formula.conj then `FOL.Arithmetic.isSigma₁_conj
        else `FOL.Arithmetic.isSigma₁_disj
      return applyTheorem rule [b, c] [] [← sigmaProof hyps b, ← sigmaProof hyps c]
    if n == `FOL.Formula.imp then
      let antecedent := applyDefinition `FOL.Arithmetic.hasHierarchy [b, numeral 2]
      let h ← calculateClosedEquality antecedent one
      return applyTheorem `FOL.Arithmetic.isSigma₁_imp [b, c] [] [h, ← sigmaProof hyps c]
  | (.definition `FOL.Formula.all [], [b]) =>
    if let (.definition `FOL.Formula.imp [], [bound, body]) := getAppFnArgs b then
      let guard := applyDefinition `FOL.Formula.imp [bound, applyDefinition `FOL.Formula.verum []]
      let h ← calculateClosedEquality (test (applyDefinition `FOL.Formula.all [guard])) one
      return applyTheorem `FOL.Arithmetic.isSigma₁_all_imp [bound, body] []
        [h, ← sigmaProof hyps body]
  | _ => pure ()
  if let some opened ← openHead a then
    if opened.value != a then
      return mkEqTrans (test a) (test opened.value) one
        (mkEqCongr (.lam `p (test (.bvar 0))) a opened.value opened.proof)
        (← sigmaProof hyps opened.value)
  calculateClosedEquality (test a) one

/-- Discharge `FOL.Arithmetic.hasHierarchy a 1 = 1` for `ISigma₁.sigma₁_induction`. -/
@[fol_schema_test FOL.Arithmetic.hasHierarchy]
def proveSigma₁ : TacticSupport.SchemaTestProver := fun hyps args => do
  let [a, level] := args | throwError "expected a formula and a hierarchy class"
  unless level == numeral 1 do throwError "expected the Σ₁ class"
  sigmaProof hyps a

/-- Prove `Arithmetic.isSigma₁ a = 1`, using local Σ₁ hypotheses for formula parameters. -/
syntax (name := classifySigmaTac) "classify_sigma₁" : praTactic

@[pra_tactic classifySigmaTac]
def evalClassifySigma : Tactic := fun stx => do
  let g ← getGoal
  let reduce := Core.betaReducePredicate g.maxDepth
  let .equal lhs rhs := reduce (g.projection.encodePredicate g.target) |
    throwErrorAt stx "expected a Σ₁ membership test"
  unless rhs == numeral 1 do throwErrorAt stx "expected a Σ₁ membership test"
  let a ← match getAppFnArgs lhs with
    | (.definition `FOL.Arithmetic.isSigma₁ [], [a]) => pure a
    | (.definition `FOL.Arithmetic.hasHierarchy [], [a, l]) =>
      unless l == numeral 1 do throwErrorAt stx "expected the Σ₁ level"
      pure a
    | _ => throwErrorAt stx "expected a Σ₁ membership test"
  let hyps := (g.projection.encodeContext g.context).proofs.map reduce
  close (g.projection.decodeProof (← sigmaProof hyps a))

end PRAProver.Library.FOL.ArithmeticTactic
end
