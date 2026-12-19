module

public import PRAProver.Library.FOL.PRA.Provability.D3
meta import PRAProver.Library.FOL.DSL.Tactic
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# Transitivity of provability in first-order PRA

Every extension `U` of the first-order theory of PRA in `FOL.PRA.language` proves the defining
equations used by each primitive recursive computation. For a fixed program code, finitely many
child equations cover every input. Proving their finite conjunction in PRA, transferring that
proof to `U` once, and projecting individual equations by primitive recursion keeps the induction
on program codes quantifier-free.

- `FOL.PRA.equation_complete_of_subtheory` proves in PRA that if `(eval f)(x) = y`, then `U`
  proves the evaluation equation on the numerals for `x` and `y`.
- `FOL.PRA.pr_pr_of_subtheory` and `FOL.PRA.pr_pr_num_of_subtheory` prove in PRA that provability
  in an arbitrary theory `(L, T)` implies provability of that provability assertion in `U` (the
  second Hilbert–Bernays–Löb provability condition with outer theory `U`).
- `FOL.PRA.equation_complete`, `FOL.PRA.pr_pr`, and `FOL.PRA.pr_pr_num` specialize these results
  to the first-order theory of PRA itself.
-/

namespace FOL.PRA

pra

/-! ## Syntactic operations -/

/-! ### Encoding `num` -/

theorem const_zero_language : Term.const language 0 = 0 := by
  apply Term.const_of_lt
  rw [FOL.PRA.constants_language]
  exact lt_succ_self 0

theorem eval_num_zero : (PRA ⊢ (eval num.code)(0) = 0) := by
  have hv := eval_num_of_evaluates num.code 0 (num 0) (num.trace 0) (num.computedBy 0)
  have hn : num 0 = 0 := eq_trans num_zero const_zero_language
  have h := eq_subst
    (fun y => (PRA ⊢ (eval num.code)(${num 0}) = ${num y})) hn hv
  rw [num_zero] at h
  exact h

/-! ### Compiled proof witnesses and universal instantiation -/

extract_witness FOL.Provable.mp FOL.Provable.gen

extract_witness FOL.PRA.Evaluation.refl FOL.PRA.Evaluation.symm

extract_witness FOL.PRA.Evaluation.congr_eval FOL.PRA.Evaluation.congr_pair

theorem isProofOf_instantiate (L : Nat) (T : Nat → Nat → Nat) : ∀ A t p,
    IsProofOf L T (Formula.all A) p →
      IsProofOf L T (Formula.instantiate L A t)
        (Proof.mp (Formula.instantiate L A t)
          (Proof.axiom (Formula.imp (Formula.all A) (Formula.instantiate L A t))
            (LogicalAxiom.instantiation A t)) p) := by
  intro A t p h
  let F := Formula.imp (Formula.all A) (Formula.instantiate L A t)
  have accepted := isLogicalAxiomOf_instantiation L A t
  exact IsProofOf.mp L T (Formula.all A) (Formula.instantiate L A t) (Proof.axiom F
    (LogicalAxiom.instantiation A t)) p
    ⟨isProof_axiom L T F _ accepted, Proof.conclusion_axiom F _⟩ h

/-! ### Instantiation of unary equations -/

theorem isProofOf_equal_app_of_instantiate (L : Nat) (T : Nat → Nat → Nat) : ∀ A j t z p,
    Formula.instantiate L A t = Formula.equal L (Term.app L j t) z →
    IsProofOf L T (Formula.all A) p →
    IsProofOf L T (Formula.equal L (Term.app L j t) z)
      (Proof.mp (Formula.equal L (Term.app L j t) z)
        (Proof.axiom (Formula.imp (Formula.all A) (Formula.equal L (Term.app L j t) z))
          (LogicalAxiom.instantiation A t)) p) := by
  intro A j t z p instanceEq accepted
  let U := Formula.all A
  let B := Formula.equal L (Term.app L j t) z
  have used := isProofOf_instantiate L T A t p accepted
  exact eq_subst (fun b => IsProofOf L T b (Proof.mp b (Proof.axiom (Formula.imp U b)
    (LogicalAxiom.instantiation A t)) p))
    instanceEq used

derive_fol_pra isProofOf_instantiate

derive_fol_pra (public := true) isProofOf_equal_app_of_instantiate
  as praProofOf_equal_app_of_instantiate

/-! ### Syntax calculations used in substitution -/

theorem eval_pair_num_of_evaluates (e a b y t : Nat) :
    Primrec.Computation.Evaluates e (pair a b) y t →
    (PRA ⊢ (eval e)(pair(${num a}, ${num b})) = ${num y}) := by
  intro h
  exact Evaluation.trans _ _ _ (eval_pair_num e a b) (eval_num_of_evaluates e _ y t h)

theorem functionFamilyMember_zero_language :
    Language.functionFamilyMember language 0 Primrec.Code.zero = 2 := by
  have symbol : ∀ L,
      Language.functionFamilyMember L 0 Primrec.Code.zero = Language.functionCount L :=
    fun L => rfl
  exact eq_trans (symbol language) FOL.PRA.functionCount_language

theorem var_zero_language : Term.var language 0 = 1 := by
  have variableCode : ∀ L, Term.var L 0 = Language.constants L := fun L => rfl
  exact eq_trans (variableCode language) FOL.PRA.constants_language

theorem var_one_language : Term.var language 1 = 5 := by
  rw [Term.var, mul_one, FOL.PRA.constants_language, FOL.PRA.functionCount_language,
    FOL.PRA.functionFamilyCount_language, language, Language.constantFamilyCount_make]
  rfl

theorem num_eq_of_eq (a b : Nat) : a = b → (PRA ⊢ ${num a} = ${num b}) :=
  fun h => eq_subst (fun n => (PRA ⊢ ${num a} = ${num n})) h (Evaluation.refl (num a))

theorem num_succ_eq : ∀ n, (PRA ⊢ ${num (S n)} = succ(${num n})) :=
  fun n => eq_subst (fun y => (PRA ⊢ ${num (S n)} = y)) (num_succ n)
    (Evaluation.refl (num (S n)))

theorem num_one : (PRA ⊢ ${num 1} = 1) := by
  have h := num_succ_eq 0
  rw [num_zero] at h
  exact h

theorem num_two : (PRA ⊢ ${num 2} = 2) := by
  prw [num_succ_eq 1, num_one]

theorem num_three : (PRA ⊢ ${num 3} = 3) := by
  prw [num_succ_eq 2, num_two]

theorem num_five : (PRA ⊢ ${num 5} = 5) := by
  prw [num_succ_eq 4, num_succ_eq 3, num_succ_eq 2,
      num_succ_eq 1, num_one]

/-! ### Substitution into proof formulas -/

theorem eval_language_code :
    (PRA ⊢ (eval language.code)(0) = ${num language}) := by
  have h := eval_num_of_evaluates language.code 0 language (language.trace 0)
    (language.computedBy 0)
  rw [num_zero] at h
  exact h

theorem eval_language_succ_code :
    (PRA ⊢ (eval language.succ.code)(0) = num language.succ) := by
  have h := eval_num_of_evaluates language.succ.code 0 language.succ (language.succ.trace 0)
    (language.succ.computedBy 0)
  rw [num_zero] at h
  exact h

theorem eval_functionCount_language :
    (PRA ⊢ (eval Language.functionCount.code)(${num language}) = 2) := by
  have h := eval_num_of_evaluates Language.functionCount.code language _
    (Language.functionCount.trace language) (Language.functionCount.computedBy language)
  rw [FOL.PRA.functionCount_language, num_succ 1, num_succ 0, num_zero] at h
  exact h

theorem eval_functionFamilyCount_language :
    (PRA ⊢ (eval Language.functionFamilyCount.code)(${num language}) = 1) := by
  have h := eval_num_of_evaluates Language.functionFamilyCount.code language _
    (Language.functionFamilyCount.trace language) (Language.functionFamilyCount.computedBy language)
  rw [FOL.PRA.functionFamilyCount_language, num_succ 0, num_zero] at h
  exact h

namespace Substitution

theorem subst_var : ∀ t d i,
    Term.subst (Term.instantiateAt language 0 t d) language (Term.var language i) =
      Term.instantiateAt language 0 t d i :=
  fun t d i => Term.subst_var (Term.instantiateAt language 0 t d) language i

theorem subst_eval : ∀ t d e x,
    Term.subst (Term.instantiateAt language 0 t d) language (Term.app language
      (Language.functionFamilyMember language 0 e) x) =
      Term.app language (Language.functionFamilyMember language 0 e) (Term.subst (Term.instantiateAt
        language 0 t d) language x) := by
  intro t d e x
  exact Term.subst_app_one (Term.instantiateAt language 0 t d) language
    (Language.functionFamilyMember language 0 e) x (FOL.PRA.isFunction_eval e)
    (FOL.PRA.eval_arity e)

theorem subst_succ : ∀ t d x,
    Term.subst (Term.instantiateAt language 0 t d) language (Term.app language 0 x) = Term.app
      language 0 (Term.subst (Term.instantiateAt language 0 t d) language x) :=
  fun t d x => Term.subst_app_one (Term.instantiateAt language 0 t d) language 0 x
    FOL.PRA.isFunction_succ FOL.PRA.succ_arity

theorem subst_pair : ∀ t d a b,
    Term.subst (Term.instantiateAt language 0 t d) language (Term.app language 1 (pair a b)) =
      Term.app language 1 (pair (Term.subst (Term.instantiateAt language 0 t d) language a)
        (Term.subst (Term.instantiateAt language 0 t d) language b)) :=
  fun t d a b => Term.subst_app_two (Term.instantiateAt language 0 t d) language 1 a b
    FOL.PRA.isFunction_pair FOL.PRA.pair_arity

theorem subst_num : ∀ t d n, Term.subst (Term.instantiateAt language 0 t d) language (num n) = num
  n := by
  intro t d n
  exact FOL.PRA.subst_num (Term.instantiateAt language 0 t d) n

theorem zero_lt_constants_language : 0 < Language.constants language := by
  rw [FOL.PRA.constants_language]
  exact lt_succ_self 0

theorem subst_const_zero : ∀ t d, Term.subst (Term.instantiateAt language 0 t d) language
    (Term.const language 0) = Term.const language 0 := by
  intro t d
  exact Term.subst_const (Term.instantiateAt language 0 t d) language 0 (Language.isConstant_of_lt
    language 0 zero_lt_constants_language)

theorem substWithDepth_equal : ∀ t d x y,
    Formula.substWithDepth (Term.instantiateAt language 0 t) language (Formula.equal language x y) d
      =
      Formula.equal language (Term.subst (Term.instantiateAt language 0 t d) language x) (Term.subst
        (Term.instantiateAt language 0 t d) language y) :=
  fun t d x y => Formula.substWithDepth_equal (Term.instantiateAt language 0 t) language x y d

theorem substWithDepth_imp : ∀ t d A B,
    Formula.substWithDepth (Term.instantiateAt language 0 t) language (Formula.imp A B) d =
      Formula.imp (Formula.substWithDepth (Term.instantiateAt language 0 t) language A d)
      (Formula.substWithDepth (Term.instantiateAt language 0 t) language B d) :=
  fun t d A B => Formula.substWithDepth_imp (Term.instantiateAt language 0 t) language A B d

theorem substWithDepth_conj : ∀ t d A B,
    Formula.substWithDepth (Term.instantiateAt language 0 t) language (Formula.conj A B) d =
      Formula.conj (Formula.substWithDepth (Term.instantiateAt language 0 t) language A d)
      (Formula.substWithDepth (Term.instantiateAt language 0 t) language B d) :=
  fun t d A B => Formula.substWithDepth_conj (Term.instantiateAt language 0 t) language A B d

theorem substWithDepth_all : ∀ t d A,
    Formula.substWithDepth (Term.instantiateAt language 0 t) language (Formula.all A) d =
      Formula.all (Formula.substWithDepth (Term.instantiateAt language 0 t) language A (S d)) :=
  fun t d A => Formula.substWithDepth_all (Term.instantiateAt language 0 t) language A d

theorem substWithDepth_falsum : ∀ t d, Formula.substWithDepth (Term.instantiateAt language 0 t)
    language Formula.falsum d = Formula.falsum :=
  fun t d => Formula.substWithDepth_falsum (Term.instantiateAt language 0 t) language d

theorem instantiate_eq_substWithDepth : ∀ A t,
    Formula.instantiate language A t = Formula.substWithDepth (Term.instantiateAt language 0 t)
      language A 0 := fun A t => rfl

theorem subst_var_self : ∀ t d,
    Term.subst (Term.instantiateAt language 0 t d) language (Term.var language d) = Term.shift
      language d t := by
  intro t d
  rw [subst_var, Term.instantiateAt, ltb_eq_zero_of_ge d d (le_refl d), ite_zero, sub_self,
    eqb_self, ite_succ]

theorem subst_var_of_lt : ∀ t d i, i < d →
    Term.subst (Term.instantiateAt language 0 t d) language (Term.var language i) = Term.var
      language i := by
  intro t d i bound
  rw [subst_var]
  exact Term.instantiateAt_below language t d i bound

theorem shift_num : ∀ d n, Term.shift language d (num n) = num n := by
  intro d n
  exact eq_trans (Term.shift_eq_subst_shiftSubst language d (num n))
    (FOL.PRA.subst_num (FOL.shiftSubst language d) n)

theorem subst_var_zero_at_zero : ∀ t, Term.subst (Term.instantiateAt language 0 t 0) language 1 =
  Term.shift language 0 t :=
  fun t => eq_trans (eq_congr (Term.subst (Term.instantiateAt language 0 t 0) language) (eq_symm
    var_zero_language)) (subst_var_self t 0)

theorem subst_var_one_at_one : ∀ t, Term.subst (Term.instantiateAt language 0 t 1) language 5 =
  Term.shift language 1 t :=
  fun t => eq_trans (eq_congr (Term.subst (Term.instantiateAt language 0 t 1) language) (eq_symm
    var_one_language)) (subst_var_self t 1)

theorem subst_var_zero_at_one : ∀ t, Term.subst (Term.instantiateAt language 0 t 1) language 1 =
    1 :=
  fun t => eq_trans (eq_congr (Term.subst (Term.instantiateAt language 0 t 1) language) (eq_symm
    var_zero_language))
    (eq_trans (subst_var_of_lt t 1 0 (lt_succ_self 0)) var_zero_language)

theorem subst_zero : ∀ t d, Term.subst (Term.instantiateAt language 0 t d) language 0 = 0 := by
  intro t d
  exact eq_trans (eq_congr (Term.subst (Term.instantiateAt language 0 t d) language)
    (eq_symm const_zero_language)) (eq_trans (subst_const_zero t d) const_zero_language)

theorem instantiate_succ_equation : ∀ L e t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 e) 1)
      (Term.app L 0 1)) t =
      (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 e) (Term.shift L 0 t))
        (Term.app L 0 (Term.shift L 0 t))) := by
  intro L e t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_eval,
    subst_var_zero_at_zero, subst_succ, subst_var_zero_at_zero]

theorem instantiate_comp_equation : ∀ L c f g t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c) 1)
      (Term.app L (Language.functionFamilyMember L 0 f) (Term.app L (Language.functionFamilyMember L
      0 g) 1))) t =
      (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c) (Term.shift L 0 t))
        (Term.app L (Language.functionFamilyMember L 0 f) (Term.app L (Language.functionFamilyMember
        L 0 g) (Term.shift L 0 t)))) := by
  intro L c f g t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_eval,
    subst_var_zero_at_zero, subst_eval, subst_eval, subst_var_zero_at_zero]

theorem instantiate_pair_zero_succ : ∀ L t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L 1 (pair 0 (Term.app L 0 1))) (Term.app L 0
      (Term.app L 1 (pair 1 0)))) t =
      (Formula.equal L (Term.app L 1 (pair 0 (Term.app L 0 (Term.shift L 0 t)))) (Term.app L 0
        (Term.app L 1 (pair (Term.shift L 0 t) 0)))) := by
  intro L t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_pair, subst_zero,
    subst_succ, subst_var_zero_at_zero, subst_succ, subst_pair, subst_var_zero_at_zero, subst_zero]

theorem instantiate_rec_zero_equation : ∀ L c f t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c)
      (Term.app L 1 (pair 1 0))) (Term.app L (Language.functionFamilyMember L 0 f) 1)) t =
      (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c) (Term.app L 1 (pair
        (Term.shift L 0 t) 0))) (Term.app L (Language.functionFamilyMember L 0 f) (Term.shift L 0
        t))) := by
  intro L c f t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_eval, subst_pair,
    subst_var_zero_at_zero, subst_zero, subst_eval, subst_var_zero_at_zero]

theorem instantiate_pair_equation : ∀ L c f g t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c) 1)
      (Term.app L 1 (pair (Term.app L (Language.functionFamilyMember L 0 f) 1) (Term.app L
      (Language.functionFamilyMember L 0 g) 1)))) t =
      (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c) (Term.shift L 0 t))
        (Term.app L 1 (pair (Term.app L (Language.functionFamilyMember L 0 f) (Term.shift L 0 t))
        (Term.app L (Language.functionFamilyMember L 0 g) (Term.shift L 0 t))))) := by
  intro L c f g t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_eval,
    subst_var_zero_at_zero, subst_pair, subst_eval, subst_var_zero_at_zero, subst_eval,
    subst_var_zero_at_zero]

theorem instantiate_pair_succ_first : ∀ L t, L = language →
    Formula.instantiate L (Formula.all (Formula.equal L (Term.app L 1 (pair (Term.app L 0 5) 1))
      (Term.app L 0 (Term.app L 1 (pair 5 (Term.app L 0 1)))))) t =
      (Formula.all (Formula.equal L (Term.app L 1 (pair (Term.app L 0 (Term.shift L 1 t)) 1))
        (Term.app L 0 (Term.app L 1 (pair (Term.shift L 1 t) (Term.app L 0 1)))))) := by
  intro L t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_all, substWithDepth_equal,
    subst_pair, subst_succ, subst_var_one_at_one, subst_var_zero_at_one, subst_succ, subst_pair,
    subst_var_one_at_one, subst_succ, subst_var_zero_at_one]

theorem instantiate_pair_succ_second : ∀ L a t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L 1 (pair (Term.app L 0 (num a)) 1)) (Term.app
      L 0 (Term.app L 1 (pair (num a) (Term.app L 0 1))))) t =
      (Formula.equal L (Term.app L 1 (pair (Term.app L 0 (num a)) (Term.shift L 0 t))) (Term.app L 0
        (Term.app L 1 (pair (num a) (Term.app L 0 (Term.shift L 0 t)))))) := by
  intro L a t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_pair, subst_succ,
    subst_num, subst_var_zero_at_zero, subst_succ, subst_pair, subst_num, subst_succ,
    subst_var_zero_at_zero]

theorem instantiate_left_first : ∀ L t, L = language →
    Formula.instantiate L (Formula.all (Formula.equal L (Term.app L (Language.functionFamilyMember L
      0 2) (Term.app L 1 (pair 5 1))) 5)) t =
      (Formula.all (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 2) (Term.app L 1
        (pair (Term.shift L 1 t) 1))) (Term.shift L 1 t))) := by
  intro L t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_all, substWithDepth_equal,
    subst_eval, subst_pair, subst_var_one_at_one, subst_var_zero_at_one]

theorem instantiate_left_second : ∀ L a t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 2)
      (Term.app L 1 (pair (num a) 1))) (num a)) t =
      (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 2) (Term.app L 1 (pair (num a)
        (Term.shift L 0 t)))) (num a)) := by
  intro L a t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_eval, subst_pair,
    subst_num, subst_var_zero_at_zero]

theorem instantiate_right_first : ∀ L t, L = language →
    Formula.instantiate L (Formula.all (Formula.equal L (Term.app L (Language.functionFamilyMember L
      0 3) (Term.app L 1 (pair 5 1))) 1)) t =
      (Formula.all (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 3) (Term.app L 1
        (pair (Term.shift L 1 t) 1))) 1)) := by
  intro L t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_all, substWithDepth_equal,
    subst_eval, subst_pair, subst_var_one_at_one, subst_var_zero_at_one]

theorem instantiate_right_second : ∀ L a t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 3)
      (Term.app L 1 (pair (num a) 1))) 1) t =
      (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 3) (Term.app L 1 (pair (num a)
        (Term.shift L 0 t)))) (Term.shift L 0 t)) := by
  intro L a t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_eval, subst_pair,
    subst_num, subst_var_zero_at_zero]

theorem instantiate_rec_succ_first : ∀ L c g t, L = language →
    Formula.instantiate L (Formula.all (Formula.equal L (Term.app L (Language.functionFamilyMember L
      0 c) (Term.app L 1 (pair 5 (Term.app L 0 1)))) (Term.app L (Language.functionFamilyMember L 0
      g) (Term.app L 1 (pair 5 (Term.app L 1 (pair 1 (Term.app L (Language.functionFamilyMember L 0
      c) (Term.app L 1 (pair 5 1)))))))))) t =
      (Formula.all (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c) (Term.app L 1
        (pair (Term.shift L 1 t) (Term.app L 0 1)))) (Term.app L (Language.functionFamilyMember L 0
        g) (Term.app L 1 (pair (Term.shift L 1 t) (Term.app L 1 (pair 1 (Term.app L
        (Language.functionFamilyMember L 0 c) (Term.app L 1 (pair (Term.shift L 1 t) 1)))))))))) :=
          by
  intro L c g t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_all, substWithDepth_equal,
    subst_eval, subst_pair, subst_var_one_at_one, subst_succ, subst_var_zero_at_one, subst_eval,
    subst_pair, subst_var_one_at_one, subst_pair, subst_var_zero_at_one, subst_eval, subst_pair,
    subst_var_one_at_one, subst_var_zero_at_one]

theorem instantiate_rec_succ_second : ∀ L c g a t, L = language →
    Formula.instantiate L (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c)
      (Term.app L 1 (pair (num a) (Term.app L 0 1)))) (Term.app L (Language.functionFamilyMember L 0
      g) (Term.app L 1 (pair (num a) (Term.app L 1 (pair 1 (Term.app L
      (Language.functionFamilyMember L 0 c) (Term.app L 1 (pair (num a) 1))))))))) t =
      (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 c) (Term.app L 1 (pair (num a)
        (Term.app L 0 (Term.shift L 0 t))))) (Term.app L (Language.functionFamilyMember L 0 g)
        (Term.app L 1 (pair (num a) (Term.app L 1 (pair (Term.shift L 0 t) (Term.app L
        (Language.functionFamilyMember L 0 c) (Term.app L 1 (pair (num a) (Term.shift L 0
        t)))))))))) := by
  intro L c g a t languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_equal, subst_eval, subst_pair,
    subst_num, subst_succ, subst_var_zero_at_zero, subst_eval, subst_pair, subst_num, subst_pair,
    subst_var_zero_at_zero, subst_eval, subst_pair, subst_num, subst_var_zero_at_zero]

derive_fol_pra num_zero isConstant_zero num_succ

derive_fol_pra isFunction_succ

derive_fol_pra succ_arity FOL.PRA.subst_num

derive_fol_pra shift_num as shift_num_inner

derive_fol_pra instantiate_eq_substWithDepth as instantiate_eq_substWithDepth_inner

derive_fol_pra substWithDepth_equal as substWithDepth_equal_inner

derive_fol_pra substWithDepth_all as substWithDepth_all_inner

derive_fol_pra substWithDepth_imp as substWithDepth_imp_inner

derive_fol_pra substWithDepth_conj as substWithDepth_conj_inner

derive_fol_pra substWithDepth_falsum as substWithDepth_falsum_inner

derive_fol_pra isFunction_eval eval_arity

derive_fol_pra subst_eval as subst_eval_inner

derive_fol_pra subst_succ as subst_succ_inner

derive_fol_pra isFunction_pair pair_arity

derive_fol_pra subst_pair as subst_pair_inner

derive_fol_pra subst_num as subst_num_inner

derive_fol_pra constants_language var_zero_language Substitution.subst_var
  Substitution.subst_var_self

derive_fol_pra subst_var_zero_at_zero as subst_var_zero_at_zero_inner

derive_fol_pra functionCount_language functionFamilyCount_language var_one_language

derive_fol_pra subst_var_one_at_one as subst_var_one_at_one_inner

derive_fol_pra Substitution.subst_var_of_lt

derive_fol_pra subst_var_zero_at_one as subst_var_zero_at_one_inner

derive_fol_pra const_zero_language Substitution.zero_lt_constants_language
  Substitution.subst_const_zero

derive_fol_pra subst_zero as subst_zero_inner

derive_fol_pra instantiate_succ_equation as instantiate_succ_equation_inner

derive_fol_pra instantiate_comp_equation as instantiate_comp_equation_inner

derive_fol_pra instantiate_pair_zero_succ as instantiate_pair_zero_succ_inner

derive_fol_pra instantiate_rec_zero_equation as instantiate_rec_zero_equation_inner

derive_fol_pra instantiate_pair_equation as instantiate_pair_equation_inner

derive_fol_pra instantiate_pair_succ_first as instantiate_pair_succ_first_inner

derive_fol_pra instantiate_pair_succ_second as instantiate_pair_succ_second_inner

derive_fol_pra instantiate_left_first as instantiate_left_first_inner

derive_fol_pra instantiate_left_second as instantiate_left_second_inner

derive_fol_pra instantiate_right_first as instantiate_right_first_inner

derive_fol_pra instantiate_right_second as instantiate_right_second_inner

derive_fol_pra instantiate_rec_succ_first as instantiate_rec_succ_first_inner

derive_fol_pra instantiate_rec_succ_second as instantiate_rec_succ_second_inner

end Substitution

/-! ### Shifting `num` at cutoffs zero and one -/

namespace NumShift

fol_def numCode over PRA : term → term := fun n =>
  (eval num.code)(n)

fol_def succCode over PRA : term → term := fun t =>
  (eval Term.app.code)(pair(num language, pair(num language.succ, t)))

fol_def shiftZeroCode over PRA : term → term := fun t =>
  (eval Term.shift.code)(pair(${num language}, pair(0, t)))

fol_theorem num_succ_code : PRA ⊢ ∀ n,
    (eval num.code)(succ(n)) =
      (eval Term.app.code)(pair(num language, pair(num language.succ, (eval num.code)(n)))) := by
  pintro n
  ptrans (eval Term.app.code)(pair((eval language.code)(0),
    pair((eval language.succ.code)(0), (eval num.code)(n))))
  · pexact Derived.FOL.PRA.num_succ(n)
  · prw [eval_language_code, eval_language_succ_code]

fol_theorem shift_num : PRA ⊢ ∀ n, shiftZeroCode (numCode n) = numCode n := by
  pintro n
  ptrans (eval Term.shift.code)(pair((eval language.code)(0),
    pair(0, numCode n)))
  · prw [eval_language_code]
  · pexact Substitution.shift_num_inner(0, n)

fol_def shiftOneCode over PRA : term → term := fun t =>
  (eval Term.shift.code)(pair(${num language}, pair(${num 1}, t)))

fol_theorem shift_one_num : PRA ⊢ ∀ n, shiftOneCode (numCode n) = numCode n := by
  pintro n
  ptrans (eval Term.shift.code)(pair((eval language.code)(0),
    pair(1, numCode n)))
  · prw [eval_language_code, num_one]
  · pexact Substitution.shift_num_inner(1, n)

end NumShift

/-! ### Substitution in indexed applications -/

theorem indexed_application_fields : ∀ L e t,
    Language.functionFamilyCount L = 1 → Language.functionFamilyArity L 0 = 1 →
    Term.head L (Term.app L (Language.functionFamilyMember L 0 e) t) =
        S (Language.functionFamilyMember L 0 e) ∧
      Term.arg L (Term.app L (Language.functionFamilyMember L 0 e) t) = t ∧
      Language.functionSymbolArity L (Language.functionFamilyMember L 0 e) = 1 := by
  intro L e t count arity
  have h : 0 < Language.functionFamilyCount L := by
    rw [count]
    exact lt_succ_self 0
  have valid := Language.isFunction_familyMember L 0 e h
  exact ⟨Term.head_app L _ t valid, Term.arg_app L _ t valid,
    eq_trans (Language.functionSymbolArity_familyMember L 0 e h) arity⟩

derive_fol_pra indexed_application_fields as indexed_application_fields_inner

theorem functionFamilyArity_language : Language.functionFamilyArity language 0 = 1 := by
  have bound : 0 < Language.functionFamilyCount language := by
    rw [FOL.PRA.functionFamilyCount_language]
    exact lt_succ_self 0
  exact eq_trans (eq_symm (Language.functionSymbolArity_familyMember language 0 0 bound))
    (FOL.PRA.eval_arity 0)

theorem eval_functionFamilyArity_language :
    (PRA ⊢ (eval Language.functionFamilyArity.code)(pair(${num language}, 0)) = 1) := by
  let e := Language.functionFamilyArity.code
  let x := pair language 0
  have tree := Language.functionFamilyArity.computedBy x
  have h := Evaluation.trans _ _ _ (eval_pair_num e language 0)
    (eval_num_of_evaluates e x _ (Language.functionFamilyArity.trace x) tree)
  have read := eq_trans (eq_congr₂ Language.functionFamilyArity (unpairLeft_pair language 0)
    (unpairRight_pair language 0)) functionFamilyArity_language
  rw [read, num_succ 0, num_zero] at h
  exact h

fol_def evalSymbol over PRA : term → term := fun e =>
  (eval Language.functionFamilyMember.code)(pair(${num language}, pair(0, e)))

fol_def evalApplication over PRA : term → term → term := fun e t =>
  (eval Term.app.code)(pair(${num language}, pair(evalSymbol e, t)))

fol_theorem eval_application_fields : PRA ⊢ ∀ e t,
    (eval Term.head.code)(pair(${num language}, evalApplication e t)) = succ(evalSymbol e) ∧
    (eval Term.arg.code)(pair(${num language}, evalApplication e t)) = t ∧
    (eval Language.functionSymbolArity.code)(pair(${num language}, evalSymbol e)) =
      1 := by
  pintro e t
  pexact indexed_application_fields_inner(${num language}, e, t)[
    eval_functionFamilyCount_language, eval_functionFamilyArity_language]

fol_def evalEquation over PRA : term → term → term → term := fun e t v =>
  (eval Formula.equal.code)(pair(${num language}, pair(evalApplication e t, v)))

fol_def succEquation over PRA : term → term → term := fun e t =>
  evalEquation e t (NumShift.succCode t)

fol_theorem instantiate_succEquation : PRA ⊢ ∀ e x,
    (eval Formula.instantiate.code)(pair(${num language},
      pair(succEquation e ${num 1}, x))) =
      succEquation e (NumShift.shiftZeroCode x) := by
  pintro e x
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(succEquation e (1), x)))
  · prw [num_one]
  · papply Substitution.instantiate_succ_equation_inner(${num language}, e, x)
    pexact Evaluation.symm _ _ eval_language_code

fol_theorem instantiate_succEquation_numCode : PRA ⊢ ∀ e n,
    (eval Formula.instantiate.code)(pair(${num language},
      pair(succEquation e ${num 1}, NumShift.numCode n))) =
      succEquation e (NumShift.numCode n) := by
  pintro e n
  ptrans succEquation e (NumShift.shiftZeroCode (NumShift.numCode n))
  · pexact instantiate_succEquation(e, NumShift.numCode n)
  · prw [NumShift.shift_num(n)]

/-! ### Constant language input -/

theorem eval_const_language :
    (PRA ⊢ (eval (Primrec.Code.const language))(0) = ${num language}) :=
  Evaluation.constant_value language fol_term[PRA | 0]

/-! ## Equation completeness -/

namespace EquationCompleteness

/-! ### Finite families of equations

Given PRA proofs `q i` of the formulas `A i`, PRA proves their conjunction `equations A (S n)`
for indices zero through `n`. A single application of `Subtheory` gives a proof `p` of this
conjunction in `U`. For each `i ≤ n`, `equationProof U A n p i` extracts a proof of `A i`
by repeated conjunction elimination.
-/

def equations (A : Nat → Nat) : Nat → Nat :=
  primrec Formula.verum (fun i B => Formula.conj (A i) B)

theorem equations_succ (A : Nat → Nat) : ∀ i,
    equations A (S i) = Formula.conj (A i) (equations A i) := fun i => rfl

def equationsProof (A q : Nat → Nat) : Nat → Nat :=
  primrec (Provable.verum_intro.witness language isAxiomOf) (fun i p =>
    Proof.mp (equations A (S i)) (Proof.mp (Formula.imp (equations A i) (equations A (S i)))
      (Provable.conj_intro.witness language isAxiomOf (A i) (equations A i)) (q i)) p)

theorem equations_provable (A q : Nat → Nat) :
    (∀ i, IsProofOf language isAxiomOf (A i) (q i)) →
    ∀ n, Provable language isAxiomOf (equations A n) := by
  intro h n
  refine ⟨equationsProof A q n, ?_⟩
  induction n with i ih
  · exact Provable.verum_intro.witness_correct language isAxiomOf
  · exact IsProofOf.mp language isAxiomOf (equations A i) (equations A (S i)) _ _
      (IsProofOf.mp language isAxiomOf (A i) _ _ _
        (Provable.conj_intro.witness_correct language isAxiomOf (A i) (equations A i)) (h i)) ih

def dropProof (U : Nat → Nat → Nat) (A : Nat → Nat) (n p : Nat) : Nat → Nat :=
  primrec p (fun j q =>
    let i := n - S j;
    Proof.mp (equations A i) (Provable.conj_right.witness language U (A i) (equations A i)) q)

theorem dropProof_correct (U : Nat → Nat → Nat) (A : Nat → Nat) (n p : Nat) :
    IsProofOf language U (equations A n) p →
    ∀ j, j ≤ n → IsProofOf language U (equations A (n - j)) (dropProof U A n p j) := by
  intro h j
  induction j with k ih
  · intro _
    exact h
  · intro hk
    have prev := ih (le_of_lt k n hk)
    rw [← succ_sub_succ_eq_sub n k hk, equations_succ A] at prev
    exact IsProofOf.mp language U _ _ _ _
      (Provable.conj_right.witness_correct language U (A (n - S k)) (equations A (n - S k))) prev

def equationProof (U : Nat → Nat → Nat) (A : Nat → Nat) (n p : Nat) : Nat → Nat := fun i =>
  Proof.mp (A i) (Provable.conj_left.witness language U (A i) (equations A i))
    (dropProof U A (S n) p (n - i))

theorem equationProof_correct (U : Nat → Nat → Nat) (A : Nat → Nat) (n p : Nat) :
    IsProofOf language U (equations A (S n)) p →
    ∀ i, i ≤ n → IsProofOf language U (A i) (equationProof U A n p i) := by
  intro h i hi
  have bound := sub_le n i
  have prev := dropProof_correct U A (S n) p h (n - i) (le_succ_of_le _ _ bound)
  rw [succ_sub_of_le n (n - i) bound, sub_sub_cancel n i hi, equations_succ A] at prev
  exact IsProofOf.mp language U _ _ _ _
    (Provable.conj_left.witness_correct language U (A i) (equations A i)) prev

def binaryEquation (A : Nat → Nat → Nat) : Nat → Nat := fun i =>
  A (unpairLeft i) (unpairRight i)

def binaryProof (U : Nat → Nat → Nat) (A : Nat → Nat → Nat) (n p : Nat) : Nat → Nat → Nat :=
  fun f g => equationProof U (binaryEquation A) (pair n n) p (pair f g)

theorem binaryProof_exists (U : Nat → Nat → Nat) (A q : Nat → Nat → Nat) (n : Nat) :
    Subtheory language isAxiomOf U →
    (∀ f g, IsProofOf language isAxiomOf (A f g) (q f g)) →
    ∃ p, ∀ f g, f ≤ n → g ≤ n → IsProofOf language U (A f g) (binaryProof U A n p f g) := by
  intro inclusion h
  have all := equations_provable (binaryEquation A) (binaryEquation q)
    (fun i => h (unpairLeft i) (unpairRight i)) (S (pair n n))
  rcases inclusion _ all with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  intro f g hf hg
  have result := equationProof_correct U (binaryEquation A) (pair n n) p hp (pair f g)
    (pair_mono f g n n hf hg)
  have inst : IsProofOf language U (A (unpairLeft (pair f g)) (unpairRight (pair f g)))
      (binaryProof U A n p f g) := result
  rw [unpairLeft_pair, unpairRight_pair] at inst
  exact inst

end EquationCompleteness

/-! ### Definitions and shared rules

For a program `e`, a proof program `q` takes an input and returns a proof code. The formula
`provesEval τ e q` states in first-order PRA that for every input `x`, `(eval q)(x)` proves the
evaluation equation for `e` at `x` on numerals in the theory with axiom-checker code `τ`. An
`EquationProofPair` pairs `q` with a PRA proof of `provesEval τ e q`.
-/

fol_def syntaxLanguage over PRA : term := (eval (Primrec.Code.const language))(0)

fol_def evalSymbolAtLanguage over PRA : term → term := fun e =>
  (eval Language.functionFamilyMember.code)(pair(syntaxLanguage(), pair(0, e)))

fol_def evalEquationNum over PRA : term → term → term → term := fun e x y =>
  (eval Formula.equal.code)(pair(syntaxLanguage(), pair(
    (eval Term.app.code)(pair(syntaxLanguage(), pair(evalSymbolAtLanguage e,
      NumShift.numCode x))),
    NumShift.numCode y)))

/-- In `CheckedProof τ A w r`, the tree `r` verifies that the proof checker for the theory with
axiom checker `τ` accepts `w`. The conclusion of `w` is `A`. -/
def CheckedProof (τ A w r : Nat) : QFProp :=
  Primrec.Computation.Evaluates (FOL.isProof.code language τ) w 1 r ∧ Proof.conclusion w = A

theorem proofOf_num (τ A w r : Nat) : CheckedProof τ A w r →
    (PRA ⊢ proofOf language τ ${num A} ${num w}) := by
  intro h
  have verified := eval_num_of_evaluates (FOL.isProof.code language τ) w 1 r (and_left h)
  have conclusion := eval_num_of_evaluates Proof.conclusion.code w (Proof.conclusion w)
    (Proof.conclusion.trace w) (Proof.conclusion.computedBy w)
  rw [num_succ 0, num_zero] at verified
  rw [and_right h] at conclusion
  exact Provable.conj' language isAxiomOf _ _ verified conclusion

theorem proofOf_all (τ A w r : Nat) : CheckedProof τ (Formula.all A) w r →
    (PRA ⊢ proofOf language τ (eval Formula.all.code)(num A) (num w)) := by
  intro h
  have quantified := eval_num_of_evaluates Formula.all.code A (Formula.all A)
    (Formula.all.trace A) (Formula.all.computedBy A)
  prw [quantified]
  pexact proofOf_num τ (Formula.all A) w r h

fol_def proofTest over PRA (τ : Nat) : term → term := fun p =>
  (eval (FOL.isProof.code language τ))(p)

theorem checkedProof_of_isProofOf (U : Nat → Nat → Nat) (τ : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ U τ tr →
    ∀ A w, IsProofOf language U A w →
      CheckedProof τ A w (FOL.isProof.trace language τ U tr w) := by
  intro computes A w h
  have verified := FOL.isProof.computedBy language τ U tr computes w
  rw [and_left h] at verified
  exact ⟨verified, and_right h⟩

theorem checkedProof_of_subtheory (U : Nat → Nat → Nat) (τ : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ U τ tr →
    Subtheory language isAxiomOf U →
    ∀ A, Provable language isAxiomOf A → ∃ w, ∃ r, CheckedProof τ A w r := by
  intro computes inclusion A h
  rcases inclusion A h with ⟨w, hw⟩
  exact ⟨w, _, checkedProof_of_isProofOf U τ tr computes A w hw⟩

namespace EquationCompleteness

fol_def equationProofOf over PRA (τ e : Nat) : term → term → term → formula := fun x y p =>
  proofOf language τ ((evalEquationNum ${num e} x y)) p

fol_def provesEval over PRA (τ e q : Nat) : formula :=
  ∀ x, equationProofOf τ e x (eval e)(x) (eval q)(x)

fol_theorem equationProofOf_of_eq (τ e : Nat) : PRA ⊢ ∀ x y p u v r,
    x = u → y = v → p = r →
    equationProofOf τ e u v r → equationProofOf τ e x y p := by
  pintro x y p u v r hx hy hp h
  psubst hx
  psubst hy
  psubst hp
  passumption

fol_theorem pr_evalEquationNum_of_provesEval (τ e q : Nat) : PRA ⊢ provesEval τ e q →
    ∀ x y, (eval e)(x) = y →
      pr language τ ((evalEquationNum ${num e} x y)) := by
  pintro hq x y value
  psubst eq_symm[value]
  pexact (pr_of_proofOf language τ)(
    evalEquationNum ${num e} x ((eval e)(x)), (eval q)(x))[hq(x)]

fol_theorem provesEval_rec_of_rules (τ f g qf qg base step : Nat) : PRA ⊢
    provesEval τ f qf →
    provesEval τ g qg →
    (∀ x, equationProofOf τ f x (eval f)(x) (eval qf)(x) →
      equationProofOf τ (Primrec.Code.rec f g) pair(x, 0) (eval f)(x) (eval base)(x)) →
    (∀ x n p, (equationProofOf τ (Primrec.Code.rec f g) pair(x, n)
        (eval (Primrec.Code.rec f g))(pair(x, n)) p) →
      equationProofOf τ g pair(x, pair(n, (eval (Primrec.Code.rec f g))(pair(x, n))))
        (eval g)(pair(x, pair(n, (eval (Primrec.Code.rec f g))(pair(x, n)))))
        (eval qg)(pair(x, pair(n, (eval (Primrec.Code.rec f g))(pair(x, n))))) →
      equationProofOf τ (Primrec.Code.rec f g) pair(x, succ(n))
        (eval g)(pair(x, pair(n, (eval (Primrec.Code.rec f g))(pair(x, n)))))
        (eval step)(pair(x, pair(n, p)))) →
    provesEval τ (Primrec.Code.rec f g) (Primrec.Code.rec base step) := by
  pintro fProves gProves baseRule stepRule
  phave atPair : ∀ x n, (equationProofOf τ (Primrec.Code.rec f g) pair(x, n)
      (eval (Primrec.Code.rec f g))(pair(x, n)) (eval (Primrec.Code.rec base step))(pair(x, n)))
  · pintro x n
    pinduction n
    · papply (equationProofOf_of_eq τ (Primrec.Code.rec f g))(pair(x, 0),
        (eval (Primrec.Code.rec f g))(pair(x, 0)),
        (eval (Primrec.Code.rec base step))(pair(x, 0)),
        pair(x, 0), (eval f)(x), (eval base)(x))[rfl, (PRA.eval_rec_zero f g)(x),
        (PRA.eval_rec_zero base step)(x)]
      pexact baseRule(x)[fProves(x)]
    · pintro i prev
      papply (equationProofOf_of_eq τ (Primrec.Code.rec f g))(pair(x, succ(i)),
        (eval (Primrec.Code.rec f g))(pair(x, succ(i))),
        (eval (Primrec.Code.rec base step))(pair(x, succ(i))), pair(x, succ(i)),
        (eval g)(pair(x, pair(i, (eval (Primrec.Code.rec f g))(pair(x, i))))),
        (eval step)(pair(x, pair(i, (eval (Primrec.Code.rec base step))(pair(x, i))))))[rfl,
        (PRA.eval_rec_succ f g)(x, i), (PRA.eval_rec_succ base step)(x, i)]
      pexact stepRule(x, i, (eval (Primrec.Code.rec base step))(pair(x, i)))[prev,
        gProves(pair(x, pair(i, (eval (Primrec.Code.rec f g))(pair(x, i)))))]
  pintro v
  papply (equationProofOf_of_eq τ (Primrec.Code.rec f g))(v, (eval (Primrec.Code.rec f g))(v),
    (eval (Primrec.Code.rec base step))(v), pair((eval Primrec.Code.left)(v),
      (eval Primrec.Code.right)(v)),
    (eval (Primrec.Code.rec f g))(pair((eval Primrec.Code.left)(v), (eval Primrec.Code.right)(v))),
    (eval (Primrec.Code.rec base step))(pair((eval Primrec.Code.left)(v),
      (eval Primrec.Code.right)(v))))[eq_symm[PRA.pair_eval_left_right(v)]]
  · prw [PRA.pair_eval_left_right(v)]
  · prw [PRA.pair_eval_left_right(v)]
  · pexact atPair((eval Primrec.Code.left)(v), (eval Primrec.Code.right)(v))

/-- `EquationProofPair τ e c` states that `c` pairs a proof-building program `q` with a PRA proof
`p` of `provesEval τ e q` (so `q` produces proofs in the theory with axiom-checker code `τ` of the
evaluation equation for `e` on numerals). Checking `p` and its conclusion gives a quantifier-free
induction predicate on `e`. -/
def EquationProofPair (τ : Nat) : Nat → Nat → QFProp := fun e c =>
  IsProofOf language isAxiomOf (provesEval τ e (unpairLeft c)) (unpairRight c)

theorem equationProofPair_pair (τ e q p : Nat) :
    IsProofOf language isAxiomOf (provesEval τ e q) p → EquationProofPair τ e (pair q p) := by
  intro h
  rw [EquationProofPair, unpairLeft_pair, unpairRight_pair]
  exact h

theorem pr_evalEquationNum_of_pair (τ e c : Nat) : EquationProofPair τ e c →
    (PRA ⊢ ∀ x y, (eval e)(x) = y →
      pr language τ ((evalEquationNum ${num e} x y))) := by
  intro h
  exact Provable.mp language isAxiomOf _ _ (pr_evalEquationNum_of_provesEval τ e (unpairLeft c))
    ⟨unpairRight c, h⟩

fol_theorem constant_value (n : Nat) : PRA ⊢ ∀ x, (eval (Primrec.Code.const n))(x) = ${num n} := by
  repeat rw [Substitution.shift_num]
  exact FOL.Provable.gen language isAxiomOf
    (Formula.equal language fol_term[PRA | (eval (Primrec.Code.const n))(${Term.var language 0})]
      (num n)) (Evaluation.constant_value n (Term.var language 0))

def syntaxLanguageProgram : Nat :=
  Primrec.Code.comp (Primrec.Code.const language) Primrec.Code.zero

def numAtProgram (e : Nat) : Nat := Primrec.Code.comp num.code e

fol_theorem num_at_program_value (e : Nat) : PRA ⊢ ∀ x,
    (eval (numAtProgram e))(x) = NumShift.numCode ((eval e)(x)) := by
  rw [numAtProgram]
  pexact (PRA.eval_comp num.code e)

def applicationProgram (symbol arg : Nat) : Nat :=
  Primrec.Code.comp Term.app.code
    (Primrec.Code.pair syntaxLanguageProgram (Primrec.Code.pair symbol arg))

def equationProgram (lhs rhs : Nat) : Nat :=
  Primrec.Code.comp Formula.equal.code
    (Primrec.Code.pair syntaxLanguageProgram (Primrec.Code.pair lhs rhs))

fol_theorem eval_comp_pair (f g h : Nat) : PRA ⊢ ∀ x,
    (eval (Primrec.Code.comp f (Primrec.Code.pair g h)))(x) =
      (eval f)(pair((eval g)(x), (eval h)(x))) := by
  pintro x
  ptrans (eval f)((eval (Primrec.Code.pair g h))(x))
  · pexact (PRA.eval_comp f (Primrec.Code.pair g h))(x)
  · pcongr
    pexact (PRA.eval_pair g h)(x)

fol_theorem language_program_value : PRA ⊢ ∀ x,
    (eval syntaxLanguageProgram)(x) = syntaxLanguage() := by
  rw [syntaxLanguageProgram]
  pintro x
  ptrans (eval (Primrec.Code.const language))((eval Primrec.Code.zero)(x))
  · pexact (PRA.eval_comp (Primrec.Code.const language) Primrec.Code.zero)(x)
  · prw [PRA.eval_zero]

fol_theorem application_program_value (symbol arg : Nat) : PRA ⊢ ∀ x,
    (eval (applicationProgram symbol arg))(x) =
      (eval Term.app.code)(pair(syntaxLanguage(), pair((eval symbol)(x), (eval arg)(x)))) := by
  rw [applicationProgram]
  pintro x
  ptrans (eval Term.app.code)(pair((eval syntaxLanguageProgram)(x),
    (eval (Primrec.Code.pair symbol arg))(x)))
  · pexact (eval_comp_pair Term.app.code syntaxLanguageProgram (Primrec.Code.pair symbol arg))(x)
  · prw [language_program_value, PRA.eval_pair symbol arg]

fol_theorem equation_program_value (lhs rhs : Nat) : PRA ⊢ ∀ x,
    (eval (equationProgram lhs rhs))(x) =
      (eval Formula.equal.code)(pair(syntaxLanguage(), pair((eval lhs)(x), (eval rhs)(x)))) := by
  rw [equationProgram]
  pintro x
  ptrans (eval Formula.equal.code)(pair((eval syntaxLanguageProgram)(x),
    (eval (Primrec.Code.pair lhs rhs))(x)))
  · pexact (eval_comp_pair Formula.equal.code syntaxLanguageProgram (Primrec.Code.pair lhs rhs))(x)
  · prw [language_program_value, PRA.eval_pair lhs rhs]

def binaryProgram (f a b : Nat) : Nat :=
  Primrec.Code.comp f (Primrec.Code.pair a b)

def ternaryProgram (f a b c : Nat) : Nat :=
  binaryProgram f a (Primrec.Code.pair b c)

fol_theorem binary_program_value (f a b : Nat) : PRA ⊢ ∀ x,
    (eval (binaryProgram f a b))(x) = (eval f)(pair((eval a)(x), (eval b)(x))) := by
  rw [binaryProgram]
  pexact eval_comp_pair f a b

fol_theorem ternary_program_value (f a b c : Nat) : PRA ⊢ ∀ x,
    (eval (ternaryProgram f a b c))(x) =
      (eval f)(pair((eval a)(x), pair((eval b)(x), (eval c)(x)))) := by
  rw [ternaryProgram]
  pintro x
  prw [binary_program_value f a (Primrec.Code.pair b c), PRA.eval_pair b c]

def instanceUniversalProgram (allBody : Nat) : Nat :=
  Primrec.Code.comp Formula.all.code (Primrec.Code.const allBody)

def instanceImplicationProgram (result allBody : Nat) : Nat :=
  Primrec.Code.comp Formula.imp.code
    (Primrec.Code.pair (instanceUniversalProgram allBody) result)

def instanceAxiomProgram (t result allBody : Nat) : Nat :=
  binaryProgram Proof.axiom.code (instanceImplicationProgram result allBody)
    (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const allBody) t)

def instanceProofProgram (t result allBody p : Nat) : Nat :=
  ternaryProgram Proof.mp.code result (instanceAxiomProgram t result allBody) (Primrec.Code.const p)

fol_theorem instance_universal_value (allBody : Nat) : PRA ⊢ ∀ x,
    (eval (instanceUniversalProgram allBody))(x) = (eval Formula.all.code)(${num allBody}) := by
  rw [instanceUniversalProgram]
  pintro x
  ptrans (eval Formula.all.code)((eval (Primrec.Code.const allBody))(x))
  · pexact (PRA.eval_comp Formula.all.code (Primrec.Code.const allBody))(x)
  · prw [constant_value allBody]

fol_theorem instance_implication_value (result allBody : Nat) : PRA ⊢ ∀ x,
    (eval (instanceImplicationProgram result allBody))(x) =
      (eval Formula.imp.code)(pair((eval Formula.all.code)(${num allBody}), (eval result)(x))) := by
  rw [instanceImplicationProgram]
  pintro x
  ptrans (eval Formula.imp.code)(pair((eval (instanceUniversalProgram allBody))(x),
    (eval result)(x)))
  · pexact (eval_comp_pair Formula.imp.code (instanceUniversalProgram allBody) result)(x)
  · prw [instance_universal_value allBody]

fol_theorem instance_axiom_value (t result allBody : Nat) : PRA ⊢ ∀ x,
    (eval (instanceAxiomProgram t result allBody))(x) = (eval Proof.axiom.code)(pair(
      (eval Formula.imp.code)(pair((eval Formula.all.code)(${num allBody}), (eval result)(x))),
      (eval LogicalAxiom.instantiation.code)(pair(${num allBody}, (eval t)(x))))) := by
  rw [instanceAxiomProgram]
  pintro x
  prw [binary_program_value Proof.axiom.code (instanceImplicationProgram result allBody)
      (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const allBody) t),
    instance_implication_value result allBody,
    binary_program_value LogicalAxiom.instantiation.code (Primrec.Code.const allBody) t,
    constant_value allBody]

fol_def instanceProofAt over PRA (allBody p : Nat) : term → term → term := fun t result =>
  (eval Proof.mp.code)(pair(result, pair((eval Proof.axiom.code)(pair(
    (eval Formula.imp.code)(pair((eval Formula.all.code)(${num allBody}), result)),
    (eval LogicalAxiom.instantiation.code)(pair(${num allBody}, t)))), ${num p})))

fol_theorem instance_program (t result allBody p : Nat) : PRA ⊢ ∀ x,
    (eval (instanceProofProgram t result allBody p))(x) =
      instanceProofAt allBody p ((eval t)(x)) ((eval result)(x)) := by
  rw [instanceProofProgram]
  pintro x
  prw [ternary_program_value Proof.mp.code result (instanceAxiomProgram t result allBody)
      (Primrec.Code.const p), instance_axiom_value t result allBody, constant_value p]

def symbolProgram (e : Nat) : Nat :=
  Primrec.Code.comp Language.functionFamilyMember.code
    (Primrec.Code.pair syntaxLanguageProgram
      (Primrec.Code.pair Primrec.Code.zero (Primrec.Code.const e)))

fol_theorem symbol_program_value (e : Nat) : PRA ⊢ ∀ x,
    (eval (symbolProgram e))(x) = evalSymbolAtLanguage ${num e} := by
  rw [symbolProgram]
  pintro x
  ptrans (eval Language.functionFamilyMember.code)(pair((eval syntaxLanguageProgram)(x),
    (eval (Primrec.Code.pair Primrec.Code.zero (Primrec.Code.const e)))(x)))
  · pexact (eval_comp_pair Language.functionFamilyMember.code syntaxLanguageProgram
      (Primrec.Code.pair Primrec.Code.zero (Primrec.Code.const e)))(x)
  · prw [language_program_value,
      PRA.eval_pair Primrec.Code.zero (Primrec.Code.const e),
      PRA.eval_zero, constant_value e]

theorem ternary_value (program l u v y trace : Nat) :
    Primrec.Computation.Evaluates program (pair l (pair u v)) y trace →
    (PRA ⊢ (eval program)(pair(${num l}, pair(${num u}, ${num v}))) = ${num y}) := by
  intro evals
  have h := Evaluation.congr_eval program _ _
    (Evaluation.congr_pair _ _ _ _ (Evaluation.refl (num l)) (pair_num u v))
  exact Evaluation.trans _ _ _ h
    (eval_pair_num_of_evaluates program l (pair u v) y trace evals)

theorem app_value (j v : Nat) :
    (PRA ⊢ (eval Term.app.code)(pair(${num language}, pair(${num j}, ${num v}))) =
      ${num (Term.app language j v)}) := by
  let x := pair language (pair j v)
  have h := Term.app.computedBy x
  rw [unpairLeft_pair, unpairRight_pair, unpairLeft_pair, unpairRight_pair] at h
  exact ternary_value Term.app.code language j v _ (Term.app.trace x) h

theorem symbol_value (e : Nat) :
    (PRA ⊢ evalSymbol ${num e} = ${num (Language.functionFamilyMember language 0 e)}) := by
  let x := pair language (pair 0 e)
  have h := Language.functionFamilyMember.computedBy x
  rw [unpairLeft_pair, unpairRight_pair, unpairLeft_pair, unpairRight_pair] at h
  have result := ternary_value Language.functionFamilyMember.code language 0 e _
    (Language.functionFamilyMember.trace x) h
  rw [num_zero] at result
  exact result

theorem equal_value (u v : Nat) :
    (PRA ⊢ (eval Formula.equal.code)(pair(${num language}, pair(${num u}, ${num v}))) =
      ${num (Formula.equal language u v)}) := by
  let x := pair language (pair u v)
  have h := Formula.equal.computedBy x
  rw [unpairLeft_pair, unpairRight_pair, unpairLeft_pair, unpairRight_pair] at h
  exact ternary_value Formula.equal.code language u v _ (Formula.equal.trace x) h

end EquationCompleteness

/-! #### Equality rules inside the proof predicate -/

namespace EqualityRules

def applyOne : Nat → Nat → Nat → Nat → Nat := fun w A B p =>
  Proof.mp B (Proof.axiom (Formula.imp A B) w) p

def applyTwo : Nat → Nat → Nat → Nat → Nat → Nat → Nat := fun w A B C p q =>
  Proof.mp C (applyOne w A (Formula.imp B C) p) q

derive_primrec applyOne applyTwo

theorem isProofOf_applyOne (L : Nat) (T : Nat → Nat → Nat) : ∀ w A B p,
    isLogicalAxiomOf L (Formula.imp A B) w = 1 →
    IsProofOf L T A p → IsProofOf L T B (applyOne w A B p) := by
  intro w A B p h hp
  have leaf : IsProofOf L T (Formula.imp A B) (Proof.axiom (Formula.imp A B) w) :=
    ⟨isProof_axiom L T _ w h, Proof.conclusion_axiom _ w⟩
  exact IsProofOf.mp L T A B _ p leaf hp

derive_fol_pra (public := true) isProofOf_applyOne as applyOne_accepted

theorem isProofOf_applyTwo (L : Nat) (T : Nat → Nat → Nat) : ∀ w A B C p q,
    isLogicalAxiomOf L (Formula.imp A (Formula.imp B C)) w = 1 →
    IsProofOf L T A p → IsProofOf L T B q → IsProofOf L T C (applyTwo w A B C p q) := by
  intro w A B C p q h hp hq
  exact IsProofOf.mp L T B C _ q (isProofOf_applyOne L T w A (Formula.imp B C) p h hp) hq

derive_fol_pra (public := true) isProofOf_applyTwo as applyTwo_accepted

theorem isProofOf_transitivity (L : Nat) (T : Nat → Nat → Nat) : ∀ a b c p q,
    IsProofOf L T (Formula.equal L a b) p → IsProofOf L T (Formula.equal L b c) q →
    IsProofOf L T (Formula.equal L a c) (applyTwo (LogicalAxiom.transitivity a b c) (Formula.equal L
      a b) (Formula.equal L b c)
      (Formula.equal L a c) p q) := by
  intro a b c p q hp hq
  exact isProofOf_applyTwo L T _ _ _ _ p q (isLogicalAxiomOf_transitivity L a b c) hp hq

derive_fol_pra (public := true) isProofOf_transitivity as transitivity_accepted

theorem isProofOf_symmetry (L : Nat) (T : Nat → Nat → Nat) : ∀ a b p,
    IsProofOf L T (Formula.equal L a b) p →
    IsProofOf L T (Formula.equal L b a) (applyOne (LogicalAxiom.symmetry a b) (Formula.equal L a b)
      (Formula.equal L b a) p) :=
  fun a b p h => isProofOf_applyOne L T _ _ _ p (isLogicalAxiomOf_symmetry L a b) h

derive_fol_pra (public := true) isProofOf_symmetry as symmetry_accepted

theorem congruence_unary : ∀ L j x y,
    Language.IsFunction L j →
    Language.functionSymbolArity L j = 1 →
    isLogicalAxiomOf L (Formula.imp (Formula.equal L x y)
      (Formula.equal L (Term.app L j x) (Term.app L j y))) (LogicalAxiom.functionCongruence j x y) =
        1 := by
  intro L j x y hj arity
  have accepted := isLogicalAxiomOf_functionCongruence L j x y hj
  rw [arity, Formula.equalPremises_one] at accepted
  exact accepted

theorem congruence_binary : ∀ L j x y u v,
    Language.IsFunction L j →
    Language.functionSymbolArity L j = 2 →
    isLogicalAxiomOf L (Formula.imp (Formula.equal L x u) (Formula.imp (Formula.equal L y v)
      (Formula.equal L (Term.app L j (pair x y)) (Term.app L j (pair u v)))))
      (LogicalAxiom.functionCongruence j (pair x y) (pair u v)) = 1 := by
  intro L j x y u v hj arity
  have accepted := isLogicalAxiomOf_functionCongruence L j (pair x y) (pair u v) hj
  rw [arity, Formula.equalPremises_two] at accepted
  exact accepted

theorem program_symbol_of_count : ∀ L e, Language.functionFamilyCount L = 1 →
    Language.IsFunction L (Language.functionFamilyMember L 0 e) := by
  intro L e indexed
  apply Language.isFunction_familyMember
  rw [indexed]
  exact lt_succ_self 0

theorem successor_symbol_of_count : ∀ L, Language.functionCount L = 2 →
    Language.IsFunction L 0 := by
  intro L ordinary
  apply Language.isFunction_of_lt
  rw [ordinary]
  rfl

theorem pair_symbol_of_count : ∀ L, Language.functionCount L = 2 →
    Language.IsFunction L 1 := by
  intro L ordinary
  apply Language.isFunction_of_lt
  rw [ordinary]
  rfl

derive_fol_pra pair_symbol_of_count as pair_symbol_of_count_inner

derive_fol_pra program_symbol_of_count as program_symbol_of_count_inner

derive_fol_pra congruence_unary as congruence_unary_inner

derive_fol_pra congruence_binary as congruence_binary_inner

fol_def equalityCode over PRA : term → term → term → term := fun L a b =>
  (eval Formula.equal.code)(pair(L, pair(a, b)))

fol_def applicationCode over PRA : term → term → term → term := fun L j a =>
  (eval Term.app.code)(pair(L, pair(j, a)))

fol_def unaryAxiomCode over PRA : term → term → term → term → term := fun L j a b =>
  (eval Formula.imp.code)(pair(equalityCode L a b,
    equalityCode L (applicationCode L j a) (applicationCode L j b)))

fol_def binaryAxiomCode over PRA : term → term → term → term → term → term → term :=
  fun L j a b c d =>
  (eval Formula.imp.code)(pair(equalityCode L a c,
    (eval Formula.imp.code)(pair(equalityCode L b d, (equalityCode L (applicationCode L j
        ((eval pair.code)(pair(a, b)))) (applicationCode L j ((eval pair.code)(pair(c, d)))))))))

fol_theorem pair_slot_arity : PRA ⊢
    (eval Language.functionSymbolArity.code)(pair(syntaxLanguage(), 1)) =
      2 := by
  ptrans (eval Language.functionSymbolArity.code)(pair(${num language}, 1))
  · prw [eval_const_language]
  · let x := pair language 1
    have calculation := Language.functionSymbolArity.computedBy x
    have arity : Language.functionSymbolArity language 1 = 2 := FOL.PRA.pair_arity
    rw [unpairLeft_pair, unpairRight_pair, arity] at calculation
    have h := eval_pair_num_of_evaluates Language.functionSymbolArity.code language 1 2
      (Language.functionSymbolArity.trace x) calculation
    rw [num_succ 1, num_succ 0, num_zero] at h
    exact h

fol_theorem program_congruence_axiom : PRA ⊢ ∀ e a b,
    (eval FOL.isLogicalAxiomOf.code)(pair(syntaxLanguage(), pair(
      unaryAxiomCode (syntaxLanguage()) (evalSymbolAtLanguage e) a b,
      (eval LogicalAxiom.functionCongruence.code)(pair(evalSymbolAtLanguage e, pair(a, b)))))) =
      1 := by
  pintro e a b
  papply congruence_unary_inner(syntaxLanguage(), evalSymbolAtLanguage e, a, b)
  · papply program_symbol_of_count_inner(syntaxLanguage(), e)
    ptrans (eval Language.functionFamilyCount.code)(${num language})
    · prw [eval_const_language]
    · pexact eval_functionFamilyCount_language
  · ptrans (eval Language.functionSymbolArity.code)(pair(${num language}, evalSymbol e))
    · prw [eval_const_language]
    · pexact and_right[and_right[eval_application_fields(e, a)]]

fol_theorem pair_congruence_axiom : PRA ⊢ ∀ a b c d,
    (eval FOL.isLogicalAxiomOf.code)(pair(syntaxLanguage(), pair((binaryAxiomCode (syntaxLanguage())
        (1) a b c d),
      (eval LogicalAxiom.functionCongruence.code)(pair(1, pair((eval pair.code)(pair(a, b)),
        (eval pair.code)(pair(c, d)))))))) = 1 := by
  pintro a b c d
  papply congruence_binary_inner(syntaxLanguage(), 1, a, b, c, d)
  · papply pair_symbol_of_count_inner(syntaxLanguage())
    ptrans (eval Language.functionCount.code)(${num language})
    · prw [eval_const_language]
    · pexact eval_functionCount_language
  · pexact pair_slot_arity

derive_fol_pra successor_symbol_of_count as successor_symbol_of_count_inner

fol_theorem successor_symbol_arity : PRA ⊢
    (eval Language.functionSymbolArity.code)(pair(syntaxLanguage(), 0)) = 1 := by
  ptrans (eval Language.functionSymbolArity.code)(pair(${num language}, 0))
  · prw [eval_const_language]
  · let x := pair language 0
    have calculation := Language.functionSymbolArity.computedBy x
    have arity : Language.functionSymbolArity language 0 = 1 := FOL.PRA.succ_arity
    rw [unpairLeft_pair, unpairRight_pair, arity] at calculation
    have h := eval_pair_num_of_evaluates Language.functionSymbolArity.code language 0 1
      (Language.functionSymbolArity.trace x) calculation
    rw [num_succ 0, num_zero] at h
    exact h

fol_theorem successor_congruence_axiom : PRA ⊢ ∀ a b,
    (eval FOL.isLogicalAxiomOf.code)(pair(syntaxLanguage(), pair(
      unaryAxiomCode (syntaxLanguage()) 0 a b,
      (eval LogicalAxiom.functionCongruence.code)(pair(0, pair(a, b)))))) = 1 := by
  pintro a b
  papply congruence_unary_inner(syntaxLanguage(), 0, a, b)
  · papply successor_symbol_of_count_inner(syntaxLanguage())
    ptrans (eval Language.functionCount.code)(${num language})
    · prw [eval_const_language]
    · pexact eval_functionCount_language
  · pexact successor_symbol_arity

end EqualityRules

/-! ### Zero -/

namespace EquationCompleteness.Zero

theorem zero_symbol :
    (PRA ⊢ evalSymbol (num Primrec.Code.zero) = num (language.eval Primrec.Code.zero)) :=
  symbol_value Primrec.Code.zero

fol_def evaluationEquation over PRA : term → formula := fun t =>
  (eval Primrec.Code.zero)(t) = 0

fol_def body over PRA : formula of 1 := fun x => evaluationEquation x

derive_primrec evaluationEquation body

theorem body_instantiates : ∀ t, Formula.instantiate language body t =
    Formula.equal language (Term.app language 2 (Term.shift language 0 t)) 0 := by
  intro t
  rw [body, evaluationEquation, language.eval, language.zero,
    Substitution.instantiate_eq_substWithDepth,
    Substitution.substWithDepth_equal, Substitution.subst_eval, Substitution.subst_var_self,
    Substitution.subst_const_zero, const_zero_language, functionFamilyMember_zero_language]

derive_fol_pra functionFamilyMember_zero_language

derive_fol_pra body_instantiates as body_instantiates_inner

fol_theorem universal : PRA ⊢ ∀ x, (eval Primrec.Code.zero)(x) = 0 := by
  pexact PRA.eval_zero

fol_theorem body_instantiate : PRA ⊢ ∀ t,
    (eval Formula.instantiate.code)(pair(${num language}, pair(${num body}, t))) =
      (eval Formula.equal.code)(pair(${num language},
        pair((eval Term.app.code)(pair(${num language}, pair(num (language.eval Primrec.Code.zero),
          (eval Term.shift.code)(pair(${num language}, pair(0, t)))))), 0))) := by
  have symbol : language.eval Primrec.Code.zero = 2 := functionFamilyMember_zero_language
  rw [symbol]
  have bodyEq := eval_num_of_evaluates body.code 0 body (body.trace 0) (body.computedBy 0)
  rw [num_zero] at bodyEq
  pintro t
  ptrans (eval Formula.equal.code)(pair((eval language.code)(0),
    pair((eval Term.app.code)(pair((eval language.code)(0),
      pair(2, (eval Term.shift.code)(pair((eval language.code)(0),
        pair(0, t)))))), 0)))
  · ptrans (eval Formula.instantiate.code)(pair((eval language.code)(0),
      pair((eval body.code)(0), t)))
    · prw [eval_language_code, bodyEq]
    · pexact body_instantiates_inner(t)
  · prw [eval_language_code, num_succ_eq 1, num_one]

fol_def zeroEquationAt over PRA : term → term := fun x =>
  (eval Formula.equal.code)(pair(num language,
    pair((eval Term.app.code)(pair(num language, pair(num (language.eval Primrec.Code.zero), x))),
      0)))

fol_theorem substitution_at_num : PRA ⊢ ∀ n,
    (eval Formula.instantiate.code)(pair(${num language},
      pair(${num body}, NumShift.numCode n))) =
        zeroEquationAt (NumShift.numCode n) := by
  pintro n
  ptrans zeroEquationAt (NumShift.shiftZeroCode (NumShift.numCode n))
  · pexact body_instantiate(NumShift.numCode n)
  · prw [NumShift.shift_num(n)]

fol_def zeroEquationIn over PRA : term → term → term := fun l x =>
  (eval Formula.equal.code)(pair(l,
    pair((eval Term.app.code)(pair(l, pair(num (language.eval Primrec.Code.zero), x))), 0)))

fol_def instantiatedEquation over PRA : term → term := fun n =>
  zeroEquationIn ((eval (Primrec.Code.const language))(0)) (NumShift.numCode n)

theorem instance_accepted (τ w₀ r₀ : Nat) :
    CheckedProof τ (Formula.all body) w₀ r₀ →
    (PRA ⊢ ∀ n,
      proofTest τ (instanceProofAt body w₀ (NumShift.numCode n)
        (instantiatedEquation n)) = 1 ∧
      (eval Proof.conclusion.code)(
        instanceProofAt body w₀ (NumShift.numCode n) (instantiatedEquation n)) =
        zeroEquationAt (NumShift.numCode n)) := by
  intro h₀
  pintro n
  let p := fol_term[PRA |
    instanceProofAt body w₀ (NumShift.numCode ${n}) (instantiatedEquation ${n})]
  phave accepted : proofTest τ p = 1 ∧
    (eval Proof.conclusion.code)(p) = instantiatedEquation n
  · papply (praProofOf_equal_app_of_instantiate language τ)(${num body},
      num (language.eval Primrec.Code.zero), NumShift.numCode n, 0, ${num w₀})
    · prw [eval_const_language, substitution_at_num(n)]
    · pexact proofOf_all τ body w₀ r₀ h₀
  pconstructor
  · pexact and_left[accepted]
  · prw [and_right[accepted], eval_const_language]

def zeroResultProgram : Nat :=
  equationProgram (applicationProgram (Primrec.Code.const (language.eval Primrec.Code.zero))
    num.code) Primrec.Code.zero

fol_theorem zero_result_program_value : PRA ⊢ ∀ x,
    (eval zeroResultProgram)(x) = instantiatedEquation x := by
  rw [zeroResultProgram]
  pintro x
  ptrans (eval Formula.equal.code)(pair(syntaxLanguage(),
    pair((eval (applicationProgram (Primrec.Code.const (language.eval Primrec.Code.zero))
      num.code))(x),
      (eval Primrec.Code.zero)(x))))
  · pexact (equation_program_value
      (applicationProgram (Primrec.Code.const (language.eval Primrec.Code.zero)) num.code)
      Primrec.Code.zero)(x)
  · prw [application_program_value (Primrec.Code.const (language.eval Primrec.Code.zero))
      num.code, constant_value (language.eval Primrec.Code.zero), PRA.eval_zero]

def zeroProofProgram (w₀ : Nat) : Nat :=
  instanceProofProgram num.code zeroResultProgram body w₀

theorem provesEval_zero (τ w₀ r₀ : Nat) :
    CheckedProof τ (Formula.all body) w₀ r₀ →
    (PRA ⊢ provesEval τ Primrec.Code.zero (zeroProofProgram w₀)) := by
  intro h₀
  rw [zeroProofProgram]
  pintro x
  papply (equationProofOf_of_eq τ Primrec.Code.zero)(x, (eval Primrec.Code.zero)(x),
    (eval (instanceProofProgram num.code zeroResultProgram body w₀))(x),
    x, 0, instanceProofAt body w₀ (NumShift.numCode x) (instantiatedEquation x))[rfl,
    PRA.eval_zero(x)]
  · ptrans instanceProofAt body w₀ (NumShift.numCode x) ((eval zeroResultProgram)(x))
    · pexact (instance_program num.code zeroResultProgram body w₀)(x)
    · prw [zero_result_program_value]
  · pconstructor
    · pexact and_left[(instance_accepted τ w₀ r₀ h₀)(x)]
    · prw [and_right[(instance_accepted τ w₀ r₀ h₀)(x)], eval_const_language, zero_symbol,
      eval_num_zero]

end EquationCompleteness.Zero

namespace EquationCompleteness

theorem zero_pair_exists (τ w r : Nat) :
    CheckedProof τ (Formula.all Zero.body) w r →
    ∃ c, EquationProofPair τ Primrec.Code.zero c := by
  intro h
  rcases Zero.provesEval_zero τ w r h with ⟨p, hp⟩
  exact ⟨pair (Zero.zeroProofProgram w) p, equationProofPair_pair τ Primrec.Code.zero _ p hp⟩

end EquationCompleteness

/-! ### Successor -/

namespace EquationCompleteness.Successor

fol_def body over PRA : formula of 1 := fun x => (eval Primrec.Code.succ)(x) = succ(x)

fol_theorem universal : PRA ⊢ ∀ x, (eval Primrec.Code.succ)(x) = succ(x) := by
  pexact PRA.eval_succ

theorem body_value :
    (PRA ⊢ succEquation ${num Primrec.Code.succ} ${num 1} = ${num body}) := by
  let v := Term.var language 0
  let j := Language.functionFamilyMember language 0 Primrec.Code.succ
  have varEq : (PRA ⊢ ${num 1} = ${num v}) :=
    Evaluation.symm _ _ (num_eq_of_eq v 1 var_zero_language)
  have leftEq : (PRA ⊢ evalApplication ${num Primrec.Code.succ} ${num 1} =
      ${num (Term.app language j v)}) := by
    ptrans (eval Term.app.code)(pair(${num language}, pair(${num j}, ${num v})))
    · prw [symbol_value Primrec.Code.succ, varEq]
    · pexact app_value j v
  have rightEq : (PRA ⊢ NumShift.succCode ${num 1} = ${num
    (Term.app language language.succ v)}) := by
    ptrans (eval Term.app.code)(pair(num language, pair(num language.succ, num v)))
    · prw [varEq]
    · pexact app_value language.succ v
  let a := Term.app language j v
  let b := Term.app language language.succ v
  have terms := Evaluation.congr_pair _ _ _ _ leftEq rightEq
  have inputs := Evaluation.congr_pair _ _ _ _ (Evaluation.refl (num language)) terms
  have computed := Evaluation.congr_eval Formula.equal.code _ _ inputs
  have code : Formula.equal language a b = body := rfl
  have result := Evaluation.trans _ _ _ computed (equal_value a b)
  exact eq_subst (fun q => (PRA ⊢ succEquation ${num Primrec.Code.succ} ${num 1} = num q))
    code result

fol_theorem substitution_at_num : PRA ⊢ ∀ n,
    (eval Formula.instantiate.code)(pair(${num language},
      pair(${num body}, NumShift.numCode n))) =
      succEquation ${num Primrec.Code.succ} (NumShift.numCode n) := by
  pintro n
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(succEquation ${num Primrec.Code.succ} ${num 1},
      NumShift.numCode n)))
  · prw [body_value]
  · pexact instantiate_succEquation_numCode(${num Primrec.Code.succ}, n)

fol_theorem successor_num_program_value : PRA ⊢ ∀ x,
    (eval (Primrec.Code.comp num.code Primrec.Code.succ))(x) =
      NumShift.numCode (succ(x)) := by
  pintro x
  ptrans (eval num.code)((eval Primrec.Code.succ)(x))
  · pexact (PRA.eval_comp num.code Primrec.Code.succ)(x)
  · prw [PRA.eval_succ]

def successorResultProgram : Nat :=
  equationProgram (applicationProgram (symbolProgram Primrec.Code.succ) num.code)
    (Primrec.Code.comp num.code Primrec.Code.succ)

fol_theorem successor_result_program_value : PRA ⊢ ∀ x,
    (eval successorResultProgram)(x) = evalEquationNum ${num Primrec.Code.succ} x (succ(x)) := by
  rw [successorResultProgram]
  pintro x
  ptrans (eval Formula.equal.code)(pair(syntaxLanguage(),
    pair((eval (applicationProgram (symbolProgram Primrec.Code.succ) num.code))(x),
      (eval (Primrec.Code.comp num.code Primrec.Code.succ))(x))))
  · pexact (equation_program_value (applicationProgram (symbolProgram Primrec.Code.succ) num.code)
      (Primrec.Code.comp num.code Primrec.Code.succ))(x)
  · prw [application_program_value (symbolProgram Primrec.Code.succ) num.code,
      symbol_program_value Primrec.Code.succ,
      successor_num_program_value]

theorem instance_accepted (τ w₀ r₀ : Nat) :
    CheckedProof τ (Formula.all body) w₀ r₀ →
    (PRA ⊢ ∀ x,
      equationProofOf τ Primrec.Code.succ x succ(x)
        (instanceProofAt body w₀ (NumShift.numCode x) (evalEquationNum ${num
          Primrec.Code.succ} x
            (succ(x))))) := by
  intro h₀
  pintro x
  papply (praProofOf_equal_app_of_instantiate language τ)(${num body},
    evalSymbolAtLanguage ${num Primrec.Code.succ}, NumShift.numCode x,
    NumShift.numCode (succ(x)), ${num w₀})
  · prw [eval_const_language, substitution_at_num(x), NumShift.num_succ_code]
  · pexact proofOf_all τ body w₀ r₀ h₀

def succProofProgram (w₀ : Nat) : Nat :=
  instanceProofProgram num.code successorResultProgram body w₀

theorem provesEval_succ (τ w₀ r₀ : Nat) :
    CheckedProof τ (Formula.all body) w₀ r₀ →
    (PRA ⊢ provesEval τ Primrec.Code.succ (succProofProgram w₀)) := by
  intro h₀
  rw [succProofProgram]
  pintro x
  papply (equationProofOf_of_eq τ Primrec.Code.succ)(x, (eval Primrec.Code.succ)(x),
    (eval (instanceProofProgram num.code successorResultProgram body w₀))(x), x,
      succ(x),
    instanceProofAt body w₀ (NumShift.numCode x) (evalEquationNum ${num
      Primrec.Code.succ} x (succ(x))))[
    rfl, PRA.eval_succ(x)]
  · ptrans instanceProofAt body w₀ (NumShift.numCode x) ((eval
    successorResultProgram)(x))
    · pexact (instance_program num.code successorResultProgram body w₀)(x)
    · prw [successor_result_program_value]
  · pexact (instance_accepted τ w₀ r₀ h₀)(x)

end EquationCompleteness.Successor

namespace EquationCompleteness

theorem succ_pair_exists (τ w r : Nat) :
    CheckedProof τ (Formula.all Successor.body) w r →
    ∃ c, EquationProofPair τ Primrec.Code.succ c := by
  intro h
  rcases Successor.provesEval_succ τ w r h with ⟨p, hp⟩
  exact ⟨pair (Successor.succProofProgram w) p, equationProofPair_pair τ Primrec.Code.succ _ p hp⟩

end EquationCompleteness

/-! ### Composition -/

namespace EquationCompleteness.Composition

open NumShift

fol_def applicationCode over PRA : term → term → term := fun e t =>
  (eval Term.app.code)(pair(syntaxLanguage(), pair(evalSymbolAtLanguage e, t)))

fol_def equalityCode over PRA : term → term → term := fun u v =>
  (eval Formula.equal.code)(pair(syntaxLanguage(), pair(u, v)))

fol_def compositionEquation over PRA : term → term → term → term → term := fun c f g t =>
  equalityCode (applicationCode c t) (applicationCode f (applicationCode g t))

fol_def compositionEquationAt over PRA : term → term → term → term → term := fun c f g t =>
  evalEquation c t (evalApplication f (evalApplication g t))

fol_theorem code_at_eq_code : PRA ⊢ ∀ c f g t,
    compositionEquationAt c f g t = compositionEquation c f g t := by
  pintro c f g t
  prw [eval_const_language]

fol_theorem instantiate_composition_shifted : PRA ⊢ ∀ c f g t,
    (eval Formula.instantiate.code)(pair(${num language},
      pair(compositionEquationAt c f g ${num 1}, t))) =
    compositionEquationAt c f g (shiftZeroCode t) := by
  pintro c f g t
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(compositionEquationAt c f g (1), t)))
  · prw [num_one]
  · papply Substitution.instantiate_comp_equation_inner(${num language}, c, f, g, t)
    pexact Evaluation.symm _ _ eval_language_code

fol_def body over PRA (f g : Nat) : formula of 1 := fun x =>
  (eval (Primrec.Code.comp f g))(x) = (eval f)((eval g)(x))

theorem ternary_value (program l a b y trace : Nat) :
    Primrec.Computation.Evaluates program (pair l (pair a b)) y trace →
    (PRA ⊢ (eval program)(pair(${num l}, pair(${num a}, ${num b}))) = ${num y}) := by
  exact EquationCompleteness.ternary_value program l a b y trace

theorem application_value (e t : Nat) :
    (PRA ⊢ evalApplication ${num e} ${num t} =
      ${num (Term.app language (Language.functionFamilyMember language 0 e) t)}) := by
  let j := Language.functionFamilyMember language 0 e
  ptrans (eval Term.app.code)(pair(${num language}, pair(${num j}, ${num t})))
  · prw [symbol_value e]
  · exact app_value j t

theorem equality_value (u v : Nat) :
    (PRA ⊢ (eval Formula.equal.code)(pair(${num language}, pair(${num u}, ${num v}))) =
      ${num (Formula.equal language u v)}) := by
  exact equal_value u v

theorem evalApplication_congr : ∀ e a b, (PRA ⊢ ${a} = ${b}) →
    (PRA ⊢ evalApplication (num e) ${a} = evalApplication (num e) ${b}) := by
  intro e a b h
  prw [evalApplication]
  pcongr
  pcongr
  · prefl
  · pcongr
    · prefl
    · pexact h

theorem body_value (f g : Nat) :
    (PRA ⊢ compositionEquationAt ${num (Primrec.Code.comp f g)} ${num f} ${num g} ${num 1} =
        ${num (body f g)}) := by
  let v := Term.var language 0
  let app := fun e t => Term.app language (Language.functionFamilyMember language 0 e) t
  let l := app (Primrec.Code.comp f g) v
  let r := app f (app g v)
  have varEq : (PRA ⊢ ${num 1} = ${num v}) :=
    Evaluation.symm _ _ (num_eq_of_eq v 1 var_zero_language)
  have left := Evaluation.trans _ _ _
    (evalApplication_congr (Primrec.Code.comp f g) (num 1) (num v) varEq)
    (application_value (Primrec.Code.comp f g) v)
  have inner := Evaluation.trans _ _ _ (evalApplication_congr g (num 1) (num v) varEq)
    (application_value g v)
  have right := Evaluation.trans _ _ _ (evalApplication_congr f _ _ inner)
    (application_value f (app g v))
  have terms := Evaluation.congr_pair _ _ _ _ left right
  have inputs := Evaluation.congr_pair _ _ _ _ (Evaluation.refl (num language)) terms
  have computed := Evaluation.congr_eval Formula.equal.code _ _ inputs
  have code : Formula.equal language l r = body f g := rfl
  have result := Evaluation.trans _ _ _ computed (equality_value l r)
  let source := compositionEquationAt (num (Primrec.Code.comp f g)) (num f) (num g) (num 1)
  exact eq_subst (fun q => (PRA ⊢ ${source} = num q)) code result

fol_theorem substitution_at_num (f g : Nat) : PRA ⊢ ∀ x,
    (eval Formula.instantiate.code)(pair(${num language},
      pair(${num (body f g)}, numCode x))) =
    compositionEquation ${num (Primrec.Code.comp f g)} ${num f} ${num g} (numCode x) := by
  pintro x
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
    compositionEquationAt ${num (Primrec.Code.comp f g)} ${num f} ${num g} ${num 1}, (numCode
        x))))
  · prw [body_value f g]
  · ptrans compositionEquationAt ${num (Primrec.Code.comp f g)} ${num f} ${num g} (shiftZeroCode
      (numCode x))
    · pexact instantiate_composition_shifted(
        ${num (Primrec.Code.comp f g)}, ${num f}, ${num g}, numCode x)
    · prw [shift_num(x), code_at_eq_code]

fol_theorem universal (f g : Nat) : PRA ⊢ ∀ x,
    (eval (Primrec.Code.comp f g))(x) = (eval f)((eval g)(x)) := by
  pexact PRA.eval_comp f g

theorem all_body_value (f g : Nat) :
    (PRA ⊢ (eval Formula.all.code)(${num (body f g)}) = ${num (Formula.all (body f g))}) :=
  eval_num_of_evaluates Formula.all.code (body f g) (Formula.all (body f g))
    (Formula.all.trace (body f g)) (Formula.all.computedBy (body f g))

fol_def recognizesCongruence over PRA (f : Nat) : formula :=
  ∀ a b, (eval FOL.isLogicalAxiomOf.code)(pair(syntaxLanguage(),
    pair((eval Formula.imp.code)(pair(equalityCode a b,
      equalityCode (applicationCode ${num f} a) (applicationCode ${num f} b))),
      (eval LogicalAxiom.functionCongruence.code)(pair(evalSymbolAtLanguage ${num f}, pair(a,
        b)))))) = 1

def appProgram (e t : Nat) : Nat := applicationProgram (symbolProgram e) t

fol_theorem app_program_value (e t : Nat) : PRA ⊢ ∀ x,
    (eval (appProgram e t))(x) = applicationCode ${num e} ((eval t)(x)) := by
  rw [appProgram]
  pintro x
  ptrans (eval Term.app.code)(pair(syntaxLanguage(), pair((eval (symbolProgram e))(x),
    (eval t)(x))))
  · pexact (application_program_value (symbolProgram e) t)(x)
  · prw [symbol_program_value e]

def oneProgram (w a b p : Nat) : Nat :=
  binaryProgram EqualityRules.applyOne.code w (Primrec.Code.pair a (Primrec.Code.pair b p))

def twoProgram (w a b c p q : Nat) : Nat :=
  binaryProgram EqualityRules.applyTwo.code w
    (Primrec.Code.pair a (Primrec.Code.pair b (Primrec.Code.pair c (Primrec.Code.pair p q))))

fol_theorem one_program_value (w a b p : Nat) : PRA ⊢ ∀ x,
    (eval (oneProgram w a b p))(x) = (eval EqualityRules.applyOne.code)(pair((eval w)(x),
      pair((eval a)(x), pair((eval b)(x), (eval p)(x))))) := by
  rw [oneProgram]
  pintro x
  prw [binary_program_value EqualityRules.applyOne.code w (Primrec.Code.pair a (Primrec.Code.pair b
    p)),
    PRA.eval_pair a (Primrec.Code.pair b p), PRA.eval_pair b p]

fol_theorem two_program_value (w a b c p q : Nat) : PRA ⊢ ∀ x,
    (eval (twoProgram w a b c p q))(x) = (eval EqualityRules.applyTwo.code)(pair((eval w)(x),
      pair((eval a)(x), pair((eval b)(x), pair((eval c)(x), pair((eval p)(x),
        (eval q)(x))))))) := by
  rw [twoProgram]
  pintro x
  prw [binary_program_value EqualityRules.applyTwo.code w
      (Primrec.Code.pair a (Primrec.Code.pair b (Primrec.Code.pair c (Primrec.Code.pair p q)))),
    PRA.eval_pair a (Primrec.Code.pair b (Primrec.Code.pair c (Primrec.Code.pair p q))),
    PRA.eval_pair b (Primrec.Code.pair c (Primrec.Code.pair p q)),
    PRA.eval_pair c (Primrec.Code.pair p q), PRA.eval_pair p q]

fol_def congruenceProof over PRA (e : Nat) : term → term → term → term := fun a b p =>
  (eval EqualityRules.applyOne.code)(pair((eval
    LogicalAxiom.functionCongruence.code)(pair(evalSymbolAtLanguage ${num e}, pair(a, b))),
      pair(equalityCode a b,
    pair(equalityCode (applicationCode ${num e} a) (applicationCode ${num e} b), p))))

fol_def transitivityProof over PRA : term → term → term → term → term → term := fun a b c p q =>
  (eval EqualityRules.applyTwo.code)(pair((eval LogicalAxiom.transitivity.code)(pair(a, pair(b,
    c))),
      pair(equalityCode a b,
    pair(equalityCode b c, pair(equalityCode a c, pair(p, q))))))

def congruenceProgram (e a b p : Nat) : Nat :=
  oneProgram (ternaryProgram LogicalAxiom.functionCongruence.code (symbolProgram e) a b)
    (equationProgram a b) (equationProgram (appProgram e a) (appProgram e b)) p

def transitivityProgram (a b c p q : Nat) : Nat :=
  twoProgram (ternaryProgram LogicalAxiom.transitivity.code a b c) (equationProgram a b)
    (equationProgram b c) (equationProgram a c) p q

fol_theorem congruence_program_value (e a b p : Nat) : PRA ⊢ ∀ x,
    (eval (congruenceProgram e a b p))(x) =
      congruenceProof e ((eval a)(x)) ((eval b)(x)) ((eval p)(x)) := by
  rw [congruenceProgram]
  pintro x
  prw [one_program_value (ternaryProgram LogicalAxiom.functionCongruence.code (symbolProgram e) a b)
    (equationProgram a b)
      (equationProgram (appProgram e a) (appProgram e b)) p,
    ternary_program_value LogicalAxiom.functionCongruence.code (symbolProgram e) a b,
      symbol_program_value e,
    equation_program_value a b,
      equation_program_value (appProgram e a) (appProgram e b),
      app_program_value e a, app_program_value e b]

fol_theorem transitivity_program_value (a b c p q : Nat) : PRA ⊢ ∀ x,
    (eval (transitivityProgram a b c p q))(x) =
      transitivityProof ((eval a)(x)) ((eval b)(x)) ((eval c)(x)) ((eval p)(x))
          ((eval q)(x)) := by
  rw [transitivityProgram]
  pintro x
  prw [two_program_value (ternaryProgram LogicalAxiom.transitivity.code a b c) (equationProgram a b)
    (equationProgram b c)
      (equationProgram a c) p q,
    ternary_program_value LogicalAxiom.transitivity.code a b c,
    equation_program_value a b, equation_program_value b c, equation_program_value a c]

fol_theorem congruence_accepted (τ e : Nat) : PRA ⊢ recognizesCongruence e → ∀ a b p,
    proofOf language τ (equalityCode a b) p →
    proofOf language τ (equalityCode (applicationCode ${num e} a) (applicationCode ${num e} b))
      (congruenceProof e a b p) := by
  pintro recognize a b p hp
  pexact (EqualityRules.applyOne_accepted language τ)((eval
    LogicalAxiom.functionCongruence.code)(pair(evalSymbolAtLanguage ${num e}, pair(a, b))),
    equalityCode a b,
    equalityCode (applicationCode ${num e} a) (applicationCode ${num e} b), p)[recognize(a, b), hp]

fol_theorem transitivity_rule (τ : Nat) : PRA ⊢ ∀ a b c p q,
    proofOf language τ (equalityCode a b) p → proofOf language τ (equalityCode b c) q →
    proofOf language τ (equalityCode a c) (transitivityProof a b c p q) := by
  pexact EqualityRules.transitivity_accepted language τ

fol_def leftTermAt over PRA (f g : Nat) : term → term := fun x =>
  applicationCode ${num (Primrec.Code.comp f g)} (numCode x)

fol_def innerTermAt over PRA (g : Nat) : term → term := fun x =>
  applicationCode ${num g} (numCode x)

fol_def rightTermAt over PRA (f g : Nat) : term → term := fun x =>
  applicationCode ${num f} (innerTermAt g x)

fol_def middleTermAt over PRA (f g : Nat) : term → term := fun x =>
  applicationCode ${num f} (numCode ((eval g)(x)))

fol_def outputTermAt over PRA (f g : Nat) : term → term := fun x =>
  numCode ((eval f)((eval g)(x)))

def leftTermProgram (f g : Nat) : Nat := appProgram (Primrec.Code.comp f g) num.code

def innerTermProgram (g : Nat) : Nat := appProgram g num.code

def rightTermProgram (f g : Nat) : Nat := appProgram f (innerTermProgram g)

def innerNumProgram (g : Nat) : Nat := Primrec.Code.comp num.code g

def middleTermProgram (f g : Nat) : Nat := appProgram f (innerNumProgram g)

def outputTermProgram (f g : Nat) : Nat := Primrec.Code.comp (innerNumProgram f) g

fol_theorem left_term_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (leftTermProgram f g))(x) = leftTermAt f g x := by
  rw [leftTermProgram]
  pintro x
  prw [app_program_value (Primrec.Code.comp f g) num.code]

fol_theorem inner_term_value (g : Nat) : PRA ⊢ ∀ x,
    (eval (innerTermProgram g))(x) = innerTermAt g x := by
  rw [innerTermProgram]
  pintro x
  prw [app_program_value g num.code]

fol_theorem right_term_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (rightTermProgram f g))(x) = rightTermAt f g x := by
  rw [rightTermProgram]
  pintro x
  prw [app_program_value f (innerTermProgram g), inner_term_value g]

fol_theorem inner_num_value (g : Nat) : PRA ⊢ ∀ x,
    (eval (innerNumProgram g))(x) = numCode ((eval g)(x)) := by
  rw [innerNumProgram]
  pintro x
  prw [PRA.eval_comp num.code g]

fol_theorem middle_term_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (middleTermProgram f g))(x) = middleTermAt f g x := by
  rw [middleTermProgram]
  pintro x
  prw [app_program_value f (innerNumProgram g), inner_num_value g]

fol_theorem output_term_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (outputTermProgram f g))(x) = outputTermAt f g x := by
  rw [outputTermProgram]
  pintro x
  prw [PRA.eval_comp (innerNumProgram f) g, inner_num_value f]

fol_def instanceAt over PRA (w₀ f g : Nat) : term → term := fun x =>
  instanceProofAt (Composition.body f g) w₀ (NumShift.numCode x)
    (compositionEquation
      ${num (Primrec.Code.comp f g)} ${num f} ${num g} (numCode x))

def instanceProgram (w₀ f g : Nat) : Nat :=
  instanceProofProgram num.code (equationProgram (leftTermProgram f g) (rightTermProgram f g))
    (Composition.body f g) w₀

fol_theorem instance_program_value (w₀ f g : Nat) : PRA ⊢ ∀ x,
    (eval (instanceProgram w₀ f g))(x) = instanceAt w₀ f g x := by
  rw [instanceProgram]
  pintro x
  prw [instance_program num.code (equationProgram (leftTermProgram f g) (rightTermProgram f g))
      (Composition.body f g) w₀, equation_program_value
      (leftTermProgram f g) (rightTermProgram f g), left_term_value f g, right_term_value f g]

theorem instance_accepted (τ w₀ r₀ f g : Nat) :
    CheckedProof τ (Formula.all (Composition.body f g)) w₀ r₀ →
    (PRA ⊢ ∀ x,
      proofOf language τ (equalityCode (leftTermAt f g x) (rightTermAt f g x))
        (instanceAt w₀ f g x)) := by
  intro h₀
  pintro x
  papply (praProofOf_equal_app_of_instantiate language τ)(
    ${num (Composition.body f g)}, evalSymbolAtLanguage ${num (Primrec.Code.comp f g)},
    numCode x, rightTermAt f g x,
    ${num w₀})
  · ptrans (eval Formula.instantiate.code)(pair(${num language},
      pair(${num (Composition.body f g)}, numCode x)))
    · prw [eval_const_language]
    · pexact (Composition.substitution_at_num f g)(x)
  · pexact proofOf_all τ (Composition.body f g) w₀ r₀ h₀

def liftedProofProgram (f g qg : Nat) : Nat :=
  congruenceProgram f (innerTermProgram g) (innerNumProgram g) qg

def tailProofProgram (f g qf qg : Nat) : Nat :=
  transitivityProgram (rightTermProgram f g) (middleTermProgram f g) (outputTermProgram f g)
    (liftedProofProgram f g qg) (Primrec.Code.comp qf g)

def compProofProgram (w₀ f g qf qg : Nat) : Nat :=
  transitivityProgram (leftTermProgram f g) (rightTermProgram f g) (outputTermProgram f g)
    (instanceProgram w₀ f g) (tailProofProgram f g qf qg)

fol_def liftedProofAt over PRA (f g qg : Nat) : term → term := fun x =>
  congruenceProof f (innerTermAt g x) (numCode ((eval g)(x))) ((eval qg)(x))

fol_def tailProofAt over PRA (f g qf qg : Nat) : term → term := fun x =>
  transitivityProof (rightTermAt f g x) (middleTermAt f g x) (outputTermAt f g x) (liftedProofAt f
      g qg x) ((eval qf)((eval g)(x)))

fol_def compProofAt over PRA (w₀ f g qf qg : Nat) : term → term := fun x =>
  transitivityProof (leftTermAt f g x) (rightTermAt f g x) (outputTermAt f g x)
    (instanceAt w₀ f g x)
      (tailProofAt f g qf qg x)

fol_theorem lifted_proof_value (f g qg : Nat) : PRA ⊢ ∀ x,
    (eval (liftedProofProgram f g qg))(x) = liftedProofAt f g qg x := by
  rw [liftedProofProgram]
  pintro x
  prw [congruence_program_value f (innerTermProgram g) (innerNumProgram g) qg,
    inner_term_value g, inner_num_value g]

fol_theorem tail_proof_value (f g qf qg : Nat) : PRA ⊢ ∀ x,
    (eval (tailProofProgram f g qf qg))(x) =
      tailProofAt f g qf qg x := by
  rw [tailProofProgram]
  pintro x
  prw [transitivity_program_value (rightTermProgram f g) (middleTermProgram f g)
      (outputTermProgram f g) (liftedProofProgram f g qg)
      (Primrec.Code.comp qf g), right_term_value f g, middle_term_value f g, output_term_value
      f g, lifted_proof_value f g qg, PRA.eval_comp qf g]

fol_theorem comp_proof_program_value (w₀ f g qf qg : Nat) : PRA ⊢ ∀ x,
    (eval (compProofProgram w₀ f g qf qg))(x) =
      compProofAt w₀ f g qf qg x := by
  rw [compProofProgram]
  pintro x
  prw [transitivity_program_value (leftTermProgram f g) (rightTermProgram f g)
      (outputTermProgram f g) (instanceProgram w₀ f g)
      (tailProofProgram f g qf qg), left_term_value f g, right_term_value f
      g, output_term_value f g, instance_program_value w₀ f g, tail_proof_value f g qf qg]

/-- A recognized unary congruence axiom and the child proof programs give the composition proof
program. -/
theorem provesEval_comp (τ w₀ r₀ f g qf qg : Nat) :
    CheckedProof τ (Formula.all (Composition.body f g)) w₀ r₀ →
    (PRA ⊢ recognizesCongruence f →
      provesEval τ f qf → provesEval τ g qg →
      provesEval τ (Primrec.Code.comp f g) (compProofProgram w₀ f g qf qg)) := by
  intro h₀
  pintro recognize hf hg x
  papply (equationProofOf_of_eq τ (Primrec.Code.comp f g))(x, (eval (Primrec.Code.comp f g))(x),
    (eval (compProofProgram w₀ f g qf qg))(x), x, (eval f)((eval g)(x)),
    compProofAt w₀ f g qf qg x)[rfl, (PRA.eval_comp f g)(x),
    (comp_proof_program_value w₀ f g qf qg)(x)]
  papply (transitivity_rule τ)(leftTermAt f g x, rightTermAt f g x, outputTermAt f g x,
    instanceAt w₀ f g x, tailProofAt f g qf qg x)[(instance_accepted τ w₀ r₀ f g h₀)(x)]
  phave lifted := (congruence_accepted τ f)[recognize](innerTermAt g x, numCode ((eval g)(x)),
    (eval qg)(x))[hg(x)]
  pexact (transitivity_rule τ)(rightTermAt f g x, middleTermAt f g x, outputTermAt f g x,
    liftedProofAt f g qg x, (eval qf)((eval g)(x)))[lifted, hf((eval g)(x))]

theorem provesEval_comp_of (τ w₀ r₀ f g qf qg : Nat) :
    CheckedProof τ (Formula.all (Composition.body f g)) w₀ r₀ →
    (PRA ⊢ recognizesCongruence f) →
    (PRA ⊢ provesEval τ f qf) →
    (PRA ⊢ provesEval τ g qg) →
    (PRA ⊢ provesEval τ (Primrec.Code.comp f g) (compProofProgram w₀ f g qf qg)) := by
  intro h₀ recognize hf hg
  pexact (provesEval_comp τ w₀ r₀ f g qf qg h₀)[recognize, hf, hg]

end EquationCompleteness.Composition

namespace EquationCompleteness

fol_theorem comp_congruence (f : Nat) : PRA ⊢ Composition.recognizesCongruence f := by
  pexact EqualityRules.program_congruence_axiom(${num f})

theorem provesEval_comp_of_children (τ w₀ r₀ f g qf qg : Nat) :
    CheckedProof τ (Formula.all (Composition.body f g)) w₀ r₀ →
    (PRA ⊢ provesEval τ f qf) →
    (PRA ⊢ provesEval τ g qg) →
    (PRA ⊢ provesEval τ (Primrec.Code.comp f g) (Composition.compProofProgram w₀ f g qf qg)) := by
  intro h₀
  exact Composition.provesEval_comp_of τ w₀ r₀ f g qf qg h₀ (comp_congruence f)

theorem comp_pair_exists (τ : Nat) : ∀ w r f g a b,
    CheckedProof τ (Formula.all (Composition.body f g)) w r →
    EquationProofPair τ f a → EquationProofPair τ g b →
    ∃ c, EquationProofPair τ (Primrec.Code.comp f g) c := by
  intro w r f g a b check ha hb
  let q := Composition.compProofProgram w f g (unpairLeft a) (unpairLeft b)
  have proof := provesEval_comp_of_children τ w r f g (unpairLeft a) (unpairLeft b) check
    ⟨unpairRight a, ha⟩ ⟨unpairRight b, hb⟩
  rcases proof with ⟨p, hp⟩
  exact ⟨pair q p, equationProofPair_pair τ (Primrec.Code.comp f g) q p hp⟩

end EquationCompleteness

/-! ### Pairing on `num` -/

namespace Pair

open NumShift EqualityRules EquationCompleteness.Composition

fol_def pairTermCode over PRA : term → term → term := fun a b =>
  EqualityRules.applicationCode (syntaxLanguage()) (num language.pair)
    ((eval pair.code)(pair(a, b)))

fol_def successorTermCode over PRA : term → term := fun a =>
  EqualityRules.applicationCode (syntaxLanguage()) (num language.succ) a

fol_def pairEquationNum over PRA : term → term → term := fun a b =>
  EqualityRules.equalityCode (syntaxLanguage()) (pairTermCode (numCode a) (numCode b)) (numCode
      (pair(a, b)))

fol_def successorProof over PRA : term → term → term → term := fun a b p =>
  (eval applyOne.code)(pair((eval LogicalAxiom.functionCongruence.code)(pair(0, pair(a, b))),
      pair(EqualityRules.equalityCode (syntaxLanguage()) a b,
    pair(EqualityRules.equalityCode (syntaxLanguage()) (successorTermCode a) (successorTermCode
        b), p))))

fol_def advanceProof over PRA : term → term → term → term → term → term := fun a b c p q =>
  (eval applyTwo.code)(pair((eval LogicalAxiom.transitivity.code)(pair(a, pair(successorTermCode b,
    successorTermCode c))),
      pair(EqualityRules.equalityCode (syntaxLanguage()) a (successorTermCode b),
    pair(EqualityRules.equalityCode (syntaxLanguage()) (successorTermCode b) (successorTermCode
        c),
      pair(EqualityRules.equalityCode (syntaxLanguage()) a (successorTermCode c),
        pair(q, successorProof b c p))))))

fol_theorem successor_proof_accepted (τ : Nat) : PRA ⊢ ∀ a b p,
    proofOf language τ (EqualityRules.equalityCode (syntaxLanguage()) a b) p →
    proofOf language τ (EqualityRules.equalityCode (syntaxLanguage()) (successorTermCode a)
        (successorTermCode b)) (successorProof a b p) := by
  pintro a b p previous
  pexact (applyOne_accepted language τ)((eval
    LogicalAxiom.functionCongruence.code)(pair(0, pair(a, b))),
    EqualityRules.equalityCode (syntaxLanguage()) a b,
    EqualityRules.equalityCode (syntaxLanguage()) (successorTermCode a) (successorTermCode b),
    p)[successor_congruence_axiom(a, b), previous]

fol_theorem advance_proof_accepted (τ : Nat) : PRA ⊢ ∀ a b c p q,
    proofOf language τ (EqualityRules.equalityCode (syntaxLanguage()) b c) p →
    proofOf language τ (EqualityRules.equalityCode (syntaxLanguage()) a (successorTermCode b)) q →
    proofOf language τ (EqualityRules.equalityCode (syntaxLanguage()) a (successorTermCode c))
      (advanceProof a b c p q) := by
  pintro a b c p q previous instanceProof
  pexact (transitivity_accepted language τ)(a, successorTermCode b,
    successorTermCode c, q, successorProof b c p)[instanceProof,
    (successor_proof_accepted τ)(b, c, p)[previous]]

fol_theorem proofOf_of_eq (τ : Nat) : PRA ⊢ ∀ A B p q,
    A = B → p = q → proofOf language τ B q → proofOf language τ A p := by
  pintro A B p q formulas proofs h
  psubst formulas
  psubst proofs
  pexact h

fol_theorem successor_num_term : PRA ⊢ ∀ a,
    successorTermCode (numCode a) = numCode (succ(a)) := by
  pintro a
  ptrans (eval Term.app.code)(pair(num language, pair(num language.succ, numCode a)))
  · prw [eval_const_language]
  · pexact eq_symm[num_succ_code(a)]

fol_def zeroSuccTerm over PRA : term → term := fun a =>
  pairTermCode (numCode 0) (successorTermCode (numCode a))

fol_def zeroSuccPrevious over PRA : term → term := fun a =>
  pairTermCode (numCode a) (numCode 0)

fol_def zeroSuccAxiomAt over PRA : term → term := fun a =>
  EqualityRules.equalityCode (syntaxLanguage()) (zeroSuccTerm a) (successorTermCode
      (zeroSuccPrevious a))

fol_def zeroSuccAdvance over PRA : term → term → term → term := fun a p q =>
  advanceProof (zeroSuccTerm a) (zeroSuccPrevious a) (numCode (pair(a, 0))) p q

fol_theorem zeroSucc_advance_accepted (τ : Nat) : PRA ⊢ ∀ a p q,
    proofOf language τ (pairEquationNum a 0) p → proofOf language τ (zeroSuccAxiomAt a) q →
    proofOf language τ (pairEquationNum 0 (succ(a))) (zeroSuccAdvance a p q) := by
  pintro a p q previous instanceProof
  papply (proofOf_of_eq τ)(pairEquationNum 0 (succ(a)),
    EqualityRules.equalityCode (syntaxLanguage()) (zeroSuccTerm a) (successorTermCode (numCode
        (pair(a, 0)))),
    zeroSuccAdvance a p q, zeroSuccAdvance a p q)
  · prw [successor_num_term, PRA.pair_zero_succ]
  · prefl
  · pexact (advance_proof_accepted τ)(zeroSuccTerm a, zeroSuccPrevious a,
      numCode (pair(a, 0)), p, q)[previous, instanceProof]

fol_def succLeftTerm over PRA : term → term → term := fun a b =>
  pairTermCode (successorTermCode (numCode a)) (numCode b)

fol_def succLeftPrevious over PRA : term → term → term := fun a b =>
  pairTermCode (numCode a) (successorTermCode (numCode b))

fol_def succLeftAxiomAt over PRA : term → term → term := fun a b =>
  EqualityRules.equalityCode (syntaxLanguage()) (succLeftTerm a b) (successorTermCode
      (succLeftPrevious a b))

fol_def succLeftAdvance over PRA : term → term → term → term → term := fun a b p q =>
  advanceProof (succLeftTerm a b) (succLeftPrevious a b) (numCode (pair(a, succ(b)))) p q

fol_theorem succLeft_advance_accepted (τ : Nat) : PRA ⊢ ∀ a b p q,
    proofOf language τ (pairEquationNum a (succ(b))) p →
    proofOf language τ (succLeftAxiomAt a b) q →
    proofOf language τ (pairEquationNum (succ(a)) b) (succLeftAdvance a b p q) := by
  pintro a b p q previous instanceProof
  papply (proofOf_of_eq τ)(pairEquationNum (succ(a)) b,
    EqualityRules.equalityCode (syntaxLanguage()) (succLeftTerm a b) (successorTermCode (numCode
        (pair(a, succ(b))))),
    succLeftAdvance a b p q, succLeftAdvance a b p q)
  · prw [successor_num_term, PRA.pair_succ]
  · prefl
  · papply (advance_proof_accepted τ)(succLeftTerm a b, succLeftPrevious a b,
      numCode (pair(a, succ(b))), p, q)
    · papply (proofOf_of_eq τ)((EqualityRules.equalityCode (syntaxLanguage()) (succLeftPrevious a b)
        (numCode (pair(a, succ(b))))), pairEquationNum a (succ(b)), p, p)
      · prw [successor_num_term]
      · prefl
      · pexact previous
    · pexact instanceProof

fol_def equation over PRA : Nat → Nat → formula := fun a b =>
  pair(num a, num b) = num (pair a b)

-- Each branch program takes the components needed for its axiom instance and the previous proof.
def advance (D E : Nat → Nat) : Nat → Nat → Nat := fun i p =>
  let a := unpairLeft i;
  let b := unpairRight i;
  ite (eqb b 0) (D (pair a p)) (E (pair a (pair (pred b) p)))

def proofAt (base : Nat) (D E : Nat → Nat) : Nat → Nat :=
  primrec base (advance D E)

def PairProofOf (V F : Nat → Nat) : Nat → Nat → Nat → QFProp := fun a b p =>
  V p = 1 ∧ FOL.Proof.conclusion p = F (pair a b)

derive_primrec advance

derive_primrec proofAt

theorem advance_at_zero (D E : Nat → Nat) : ∀ i p, unpairRight i = 0 →
    advance D E i p = D (pair (unpairLeft i) p) := by
  intro i p hb
  rw [advance, hb, eqb_self, ite_succ]

theorem advance_at_succ (D E : Nat → Nat) : ∀ i b p, unpairRight i = S b →
    advance D E i p = E (pair (unpairLeft i) (pair b p)) := by
  intro i b p hb
  rw [advance, hb, and_right (eqb_eq_zero (S b) 0) (_root_.succ_ne_zero b), pred_succ,
    ite_zero]

theorem advance_accepted (V F D E : Nat → Nat) :
    (∀ a p, PairProofOf V F a 0 p → PairProofOf V F 0 (S a) (D (pair a p))) →
    (∀ a b p, PairProofOf V F a (S b) p → PairProofOf V F (S a) b (E (pair a (pair b p)))) →
    ∀ i p, PairProofOf V F (unpairLeft i) (unpairRight i) p →
      PairProofOf V F (unpairLeft (S i)) (unpairRight (S i)) (advance D E i p) := by
  intro zeroSucc succLeft i p h
  let a := unpairLeft i
  let b := unpairRight i
  have code : pair a b = i := pair_unpair i
  rcases zero_or_succ_pred b with hb | hb
  · rw [hb] at h
    rw [hb] at code
    have next : pair 0 (S a) = S i := by rw [pair_zero_succ_eq, code]
    rw [advance_at_zero D E i p hb, ← next, unpairLeft_pair, unpairRight_pair]
    exact zeroSucc a p h
  · let j := pred b
    rw [hb] at h
    rw [hb] at code
    have next : pair (S a) j = S i := by rw [pair_succ_eq, code]
    rw [advance_at_succ D E i j p hb, ← next, unpairLeft_pair, unpairRight_pair]
    exact succLeft a j p h

theorem proofAt_accepted (base : Nat) (V F D E : Nat → Nat) : ∀ a b,
    PairProofOf V F 0 0 base →
    (∀ a p, PairProofOf V F a 0 p → PairProofOf V F 0 (S a) (D (pair a p))) →
    (∀ a b p, PairProofOf V F a (S b) p → PairProofOf V F (S a) b (E (pair a (pair b p)))) →
    PairProofOf V F a b (proofAt base D E (pair a b)) := by
  intro a b baseValid zeroSucc succLeft
  have allIndices : ∀ i, PairProofOf V F (unpairLeft i) (unpairRight i) (proofAt base D E i) := by
    intro i
    induction i with i ih
    · change PairProofOf V F 0 0 base
      exact baseValid
    · change PairProofOf V F (unpairLeft (S i)) (unpairRight (S i))
        (advance D E i (proofAt base D E i))
      exact advance_accepted V F D E zeroSucc succLeft i (proofAt base D E i) ih
  have h := allIndices (pair a b)
  rw [unpairLeft_pair, unpairRight_pair] at h
  exact h

derive_fol_pra Pair.advance_at_zero Pair.advance_at_succ Pair.advance_accepted

derive_fol_pra (public := true) proofAt_accepted as proofAt_accepted_inner

open EquationCompleteness

-- These programs construct the two term codes used in the object-language pairing equations.
def successorTermProgram (a : Nat) : Nat := applicationProgram Primrec.Code.zero a

def pairTermProgram (a b : Nat) : Nat := applicationProgram
  (Primrec.Code.comp Primrec.Code.succ Primrec.Code.zero) (Primrec.Code.pair a b)

def successorProofProgram (a b p : Nat) : Nat :=
  oneProgram (ternaryProgram LogicalAxiom.functionCongruence.code Primrec.Code.zero a b)
    (equationProgram a b)
    (equationProgram (successorTermProgram a) (successorTermProgram b)) p

def advanceProofProgram (a b c p q : Nat) : Nat :=
  twoProgram (ternaryProgram LogicalAxiom.transitivity.code a (successorTermProgram b)
    (successorTermProgram c)) (equationProgram a (successorTermProgram b))
    (equationProgram (successorTermProgram b) (successorTermProgram c))
    (equationProgram a (successorTermProgram c)) q (successorProofProgram b c p)

fol_theorem successor_term_program_value (a : Nat) : PRA ⊢ ∀ x,
    (eval (successorTermProgram a))(x) = successorTermCode ((eval a)(x)) := by
  rw [successorTermProgram]
  pintro x
  ptrans (eval Term.app.code)(pair(syntaxLanguage(), pair((eval Primrec.Code.zero)(x),
    (eval a)(x))))
  · pexact (application_program_value Primrec.Code.zero a)(x)
  · prw [PRA.eval_zero]

fol_theorem one_index_value : PRA ⊢ ∀ x,
    (eval (Primrec.Code.comp Primrec.Code.succ Primrec.Code.zero))(x) = 1 := by
  pintro x
  ptrans (eval Primrec.Code.succ)((eval Primrec.Code.zero)(x))
  · pexact (PRA.eval_comp Primrec.Code.succ Primrec.Code.zero)(x)
  · prw [PRA.eval_zero, PRA.eval_succ]

fol_theorem pair_term_program_value (a b : Nat) : PRA ⊢ ∀ x,
    (eval (pairTermProgram a b))(x) = pairTermCode ((eval a)(x)) ((eval b)(x)) := by
  have indexNum : (PRA ⊢ 1 = num language.pair) := by
    have code : language.pair = 1 := rfl
    rw [code]
    pexact eq_symm[num_one]
  rw [pairTermProgram]
  pintro x
  ptrans (eval Term.app.code)(pair(syntaxLanguage(), pair(
    (eval (Primrec.Code.comp Primrec.Code.succ Primrec.Code.zero))(x),
    (eval (Primrec.Code.pair a b))(x))))
  · pexact (application_program_value (Primrec.Code.comp Primrec.Code.succ Primrec.Code.zero)
      (Primrec.Code.pair a b))(x)
  · phave index : (eval (Primrec.Code.comp Primrec.Code.succ Primrec.Code.zero))(x) =
      num language.pair
    · ptrans 1
      · pexact one_index_value(x)
      · pexact indexNum
    prw [FOL.PRA.pair_value, index, PRA.eval_pair a b]

fol_theorem successor_proof_program_value (a b p : Nat) : PRA ⊢ ∀ x,
    (eval (successorProofProgram a b p))(x) =
      successorProof ((eval a)(x)) ((eval b)(x)) ((eval p)(x)) := by
  rw [successorProofProgram]
  pintro x
  prw [one_program_value (ternaryProgram LogicalAxiom.functionCongruence.code Primrec.Code.zero a b)
    (equationProgram a b)
      (equationProgram (successorTermProgram a) (successorTermProgram b)) p,
    ternary_program_value LogicalAxiom.functionCongruence.code Primrec.Code.zero a b, PRA.eval_zero,
    equation_program_value a b,
      equation_program_value (successorTermProgram a) (successorTermProgram b),
      successor_term_program_value a, successor_term_program_value b]

fol_theorem advance_proof_program_value (a b c p q : Nat) : PRA ⊢ ∀ x,
    (eval (advanceProofProgram a b c p q))(x) =
      advanceProof ((eval a)(x)) ((eval b)(x)) ((eval c)(x)) ((eval p)(x)) ((eval q)(x)) := by
  rw [advanceProofProgram]
  pintro x
  prw [two_program_value (ternaryProgram LogicalAxiom.transitivity.code a (successorTermProgram b)
    (successorTermProgram c)) (equationProgram a (successorTermProgram b))
      (equationProgram (successorTermProgram b) (successorTermProgram c))
      (equationProgram a (successorTermProgram c)) q (successorProofProgram b c p),
    ternary_program_value LogicalAxiom.transitivity.code a (successorTermProgram b)
      (successorTermProgram c), successor_term_program_value b, successor_term_program_value c,
    equation_program_value a (successorTermProgram b),
      equation_program_value (successorTermProgram b) (successorTermProgram c),
      equation_program_value a (successorTermProgram c),
      successor_term_program_value b, successor_term_program_value c,
      successor_proof_program_value b c p]

def zeroSuccProgram (D : Nat) : Nat :=
  let a := Primrec.Code.left;
  let n := numAtProgram a;
  let z := numAtProgram Primrec.Code.zero;
  advanceProofProgram (pairTermProgram z (successorTermProgram n)) (pairTermProgram n z)
    (numAtProgram (Primrec.Code.pair a Primrec.Code.zero)) Primrec.Code.right
    (Primrec.Code.comp D a)

def succLeftProgram (E : Nat) : Nat :=
  let a := Primrec.Code.left;
  let b := Primrec.Code.comp Primrec.Code.left Primrec.Code.right;
  let p := Primrec.Code.comp Primrec.Code.right Primrec.Code.right;
  let n := numAtProgram a;
  let m := numAtProgram b;
  advanceProofProgram (pairTermProgram (successorTermProgram n) m)
    (pairTermProgram n (successorTermProgram m))
    (numAtProgram (Primrec.Code.pair a (Primrec.Code.comp Primrec.Code.succ b))) p
    (Primrec.Code.comp E (Primrec.Code.pair a b))

fol_theorem zeroSucc_program_value (D : Nat) : PRA ⊢ ∀ a p,
    (eval (zeroSuccProgram D))(pair(a, p)) = zeroSuccAdvance a p ((eval D)(a)) := by
  let n := numAtProgram Primrec.Code.left
  let z := numAtProgram Primrec.Code.zero
  let l := pairTermProgram z (successorTermProgram n)
  let u := pairTermProgram n z
  let r := numAtProgram (Primrec.Code.pair Primrec.Code.left Primrec.Code.zero)
  let q := Primrec.Code.comp D Primrec.Code.left
  rw [zeroSuccProgram]
  pintro a p
  ptrans (advanceProof ((eval l)(pair(a, p))) ((eval u)(pair(a, p))) ((eval r)(pair(a, p)))
      ((eval Primrec.Code.right)(pair(a, p))) ((eval q)(pair(a, p))))
  · pexact (advance_proof_program_value l u r Primrec.Code.right q)(pair(a, p))
  · prw [pair_term_program_value z (successorTermProgram n), pair_term_program_value n z,
      successor_term_program_value n, num_at_program_value Primrec.Code.left,
      num_at_program_value Primrec.Code.zero,
      num_at_program_value (Primrec.Code.pair Primrec.Code.left Primrec.Code.zero),
      PRA.eval_pair Primrec.Code.left Primrec.Code.zero,
      PRA.eval_comp D Primrec.Code.left, PRA.eval_left, PRA.eval_right, PRA.eval_zero]

fol_theorem succLeft_program_value (E : Nat) : PRA ⊢ ∀ a b p,
    (eval (succLeftProgram E))(pair(a, pair(b, p))) =
      succLeftAdvance a b p ((eval E)(pair(a, b))) := by
  let firstProjection := Primrec.Code.left
  let secondProjection := Primrec.Code.right
  let index := Primrec.Code.comp firstProjection secondProjection
  let previous := Primrec.Code.comp secondProjection secondProjection
  let n := numAtProgram firstProjection
  let m := numAtProgram index
  let l := pairTermProgram (successorTermProgram n) m
  let u := pairTermProgram n (successorTermProgram m)
  let next := Primrec.Code.comp Primrec.Code.succ index
  let r := numAtProgram (Primrec.Code.pair firstProjection next)
  let args := Primrec.Code.pair firstProjection index
  let q := Primrec.Code.comp E args
  rw [succLeftProgram]
  pintro a b p
  ptrans (advanceProof ((eval l)(pair(a, pair(b, p)))) ((eval u)(pair(a, pair(b, p))))
      ((eval r)(pair(a, pair(b, p)))) ((eval previous)(pair(a, pair(b, p)))) ((eval q)(pair(a,
      pair(b, p)))))
  · pexact (advance_proof_program_value l u r previous q)(pair(a, pair(b, p)))
  · prw [pair_term_program_value (successorTermProgram n) m,
      pair_term_program_value n (successorTermProgram m), successor_term_program_value n,
      successor_term_program_value m, num_at_program_value firstProjection,
      num_at_program_value index,
      num_at_program_value (Primrec.Code.pair firstProjection next),
      PRA.eval_pair firstProjection next,
      PRA.eval_comp Primrec.Code.succ index,
      PRA.eval_comp E args, PRA.eval_pair firstProjection index,
      PRA.eval_comp firstProjection secondProjection,
      PRA.eval_comp secondProjection secondProjection,
      PRA.eval_left, PRA.eval_right, PRA.eval_succ]

def pairingEquationProgram : Nat :=
  equationProgram (pairTermProgram (numAtProgram Primrec.Code.left)
    (numAtProgram Primrec.Code.right))
    (numAtProgram (Primrec.Code.pair Primrec.Code.left Primrec.Code.right))

fol_theorem equation_code : PRA ⊢ ∀ a b,
    (eval pairingEquationProgram)(pair(a, b)) = pairEquationNum a b := by
  let l := numAtProgram Primrec.Code.left
  let r := numAtProgram Primrec.Code.right
  let v := numAtProgram (Primrec.Code.pair Primrec.Code.left Primrec.Code.right)
  rw [pairingEquationProgram]
  pintro a b
  ptrans (EqualityRules.equalityCode (syntaxLanguage()) ((eval (pairTermProgram l r))(pair(a, b)))
      ((eval v)(pair(a, b))))
  · pexact (equation_program_value (pairTermProgram l r) v)(pair(a, b))
  · prw [pair_term_program_value l r, num_at_program_value Primrec.Code.left,
      num_at_program_value Primrec.Code.right,
      num_at_program_value (Primrec.Code.pair Primrec.Code.left Primrec.Code.right),
      PRA.eval_pair Primrec.Code.left Primrec.Code.right, PRA.eval_left, PRA.eval_right]

theorem pairing_base_accepted (τ w₀ r₀ : Nat) :
    CheckedProof τ (equation 0 0) w₀ r₀ →
    (PRA ⊢
    (proofOf language τ (eval pairingEquationProgram)(pair(0, 0))
    (eval (Primrec.Code.const w₀))(0))) := by
  intro h₀
  papply (proofOf_of_eq τ)((eval pairingEquationProgram)(pair(0, 0)),
    ${num (equation 0 0)},
    (eval (Primrec.Code.const w₀))(0), ${num w₀})
  · ptrans pairEquationNum 0 0
    · pexact equation_code(0, 0)
    · have termValue : (PRA ⊢ pairTermCode 0 0 =
          ${num (Term.app language 1 0)}) := by
        ptrans (eval Term.app.code)(pair(${num language}, pair(${num 1}, 0)))
        · prw [FOL.PRA.pair_value, eval_const_language, PRA.pair_zero_zero, num_one]
        · have h := EquationCompleteness.app_value 1 0
          rw [num_zero] at h
          exact h
      ptrans (eval Formula.equal.code)(pair(${num language},
        pair(${num (Term.app language 1 0)}, 0)))
      · prw [termValue, eval_num_zero, PRA.pair_zero_zero, eval_const_language]
      · ptrans ${num (Formula.equal language (Term.app language 1 0) 0)}
        · ptrans (eval Formula.equal.code)(pair(${num language},
            pair(${num (Term.app language 1 0)}, ${num 0})))
          · have zeroNumber : (PRA ⊢ ${num 0} = 0) := by
              rw [num_zero]
              prefl
            prw [zeroNumber]
          · pexact EquationCompleteness.equal_value (Term.app language 1 0) 0
        · have result : Formula.equal language (Term.app language 1 0) 0 = equation 0 0 := by
            have packedZero : pair 0 0 = 0 := rfl
            have numZero : num 0 = 0 := eq_trans num_zero const_zero_language
            have inputs : pair (num 0) (num 0) = 0 :=
              eq_trans (eq_congr₂ pair numZero numZero) packedZero
            have pairZero : num (pair 0 0) = 0 := numZero
            change Formula.equal language (Term.app language 1 0) 0 =
              Formula.equal language (Term.app language 1 (pair (num 0) (num 0))) (num (pair 0 0))
            exact eq_symm (eq_congr₂ (Formula.equal language)
              (eq_congr (Term.app language 1) inputs) pairZero)
          pexact num_eq_of_eq (Formula.equal language (Term.app language 1 0) 0)
              (equation 0 0) result
  · pexact (constant_value w₀)(0)
  · pexact proofOf_num τ (equation 0 0) w₀ r₀ h₀

/-- Proofs of the two axiom instances suffice to prove the pairing equations. -/
theorem provesPair_of_rules (τ w₀ r₀ D E : Nat) :
    CheckedProof τ (equation 0 0) w₀ r₀ →
    (PRA ⊢
    (∀ a, proofOf language τ (zeroSuccAxiomAt a) (eval D)(a)) →
    (∀ a b, proofOf language τ (succLeftAxiomAt a b) (eval E)(pair(a, b))) →
    ∀ a b, (proofOf language τ (pairEquationNum a b)
      (eval (proofAt.code w₀
        (zeroSuccProgram D) (succLeftProgram E)))(pair(a, b)))) := by
  intro h₀
  pintro zeroSucc succLeft a b
  papply (proofOf_of_eq τ)(pairEquationNum a b,
    (eval pairingEquationProgram)((eval pair.code)(pair(a, b))),
    (eval (proofAt.code w₀
      (zeroSuccProgram D) (succLeftProgram E)))(pair(a, b)),
    (eval (proofAt.code w₀
      (zeroSuccProgram D) (succLeftProgram E)))((eval pair.code)(pair(a, b))))
  · prw [FOL.PRA.pair_value, equation_code]
  · prw [FOL.PRA.pair_value]
  · papply (proofAt_accepted_inner w₀
      (FOL.isProof.code language τ) pairingEquationProgram (zeroSuccProgram D)
      (succLeftProgram E))(a, b)
    · prw [FOL.PRA.pair_value]
      pexact pairing_base_accepted τ w₀ r₀ h₀
    · pintro x p previous
      prw [FOL.PRA.pair_value, equation_code] at previous
      papply (proofOf_of_eq τ)(
        (eval pairingEquationProgram)((eval pair.code)(pair(0, succ(x)))),
        pairEquationNum 0 (succ(x)),
        (eval (zeroSuccProgram D))((eval pair.code)(pair(x, p))), (zeroSuccAdvance x p
            ((eval D)(x))))
      · prw [FOL.PRA.pair_value, equation_code]
      · prw [FOL.PRA.pair_value, zeroSucc_program_value D]
      · pexact (zeroSucc_advance_accepted τ)(x, p, (eval D)(x))[previous, zeroSucc(x)]
    · pintro x y p previous
      prw [FOL.PRA.pair_value, equation_code] at previous
      papply (proofOf_of_eq τ)(
        (eval pairingEquationProgram)((eval pair.code)(pair(succ(x), y))),
        pairEquationNum (succ(x)) y,
        (eval (succLeftProgram E))((eval pair.code)(pair(x, (eval pair.code)(pair(y, p))))),
        succLeftAdvance x y p ((eval E)(pair(x, y))))
      · prw [FOL.PRA.pair_value, equation_code]
      · prw [FOL.PRA.pair_value, succLeft_program_value E]
      · pexact (succLeft_advance_accepted τ)(x, y, p, (eval E)(pair(x, y)))[previous,
          succLeft(x, y)]

open FOL

fol_def pairCode over PRA : term → term → term := fun t u =>
  (eval Term.app.code)(pair(num language, pair(num language.pair, (eval pair.code)(pair(t, u)))))

fol_def equalCode over PRA : term → term → term := fun t u =>
  (eval Formula.equal.code)(pair(${num language}, pair(t, u)))

fol_def zeroSuccCode over PRA : term → term := fun t =>
  equalCode (pairCode 0 (succCode t)) (succCode (pairCode t 0))

fol_def succLeftCode over PRA : term → term → term := fun t u =>
  equalCode (pairCode (succCode t) u) (succCode (pairCode t (succCode u)))

fol_def zeroSuccBody over PRA : formula of 1 := fun x =>
  pair(0, succ(x)) = succ(pair(x, 0))

fol_def succLeftBody over PRA : formula of 2 := fun x y =>
  pair(succ(x), y) = succ(pair(x, succ(y)))

theorem app_value (j a : Nat) :
    (PRA ⊢ (eval Term.app.code)(pair(${num language}, pair(${num j}, ${num a}))) =
      ${num (Term.app language j a)}) := by
  exact EquationCompleteness.app_value j a

theorem equal_value (u v : Nat) :
    (PRA ⊢ equalCode ${num u} ${num v} = ${num (Formula.equal language u v)}) := by
  exact EquationCompleteness.equal_value u v

theorem successor_value (t : Nat) :
    (PRA ⊢ succCode ${num t} = ${num (Term.app language 0 t)}) :=
  app_value language.succ t

theorem pair_value (t u : Nat) :
    (PRA ⊢ pairCode ${num t} ${num u} = ${num (Term.app language 1 (pair t u))}) := by
  ptrans (eval Term.app.code)(pair(num language, pair(num language.pair, num (pair t u))))
  · prw [FOL.PRA.pair_value, pair_num t u]
  · exact app_value language.pair (pair t u)

theorem all_value (A : Nat) :
    (PRA ⊢ (eval Formula.all.code)(${num A}) = ${num (Formula.all A)}) :=
  eval_num_of_evaluates Formula.all.code A _ (Formula.all.trace A) (Formula.all.computedBy A)

theorem zeroSucc_value (t : Nat) :
    (PRA ⊢ zeroSuccCode ${num t} =
      ${num (Formula.equal language (Term.app language 1 (pair 0 (Term.app language 0 t)))
        (Term.app language 0 (Term.app language 1 (pair t 0))))}) := by
  let a := Term.app language 0 t
  let b := Term.app language 1 (pair t 0)
  let u := Term.app language 1 (pair 0 a)
  let v := Term.app language 0 b
  have l : (PRA ⊢ pairCode 0 (succCode ${num t}) = ${num u}) := by
    have h := pair_value 0 a
    rw [num_zero] at h
    ptrans pairCode 0 ${num a}
    · prw [successor_value t]
    · exact h
  have r : (PRA ⊢ succCode (pairCode ${num t} 0) = ${num v}) := by
    have h := pair_value t 0
    rw [num_zero] at h
    ptrans succCode ${num b}
    · prw [h]
    · exact successor_value b
  ptrans equalCode ${num u} ${num v}
  · prw [l, r]
  · exact equal_value u v

fol_theorem zeroSucc_body_value : PRA ⊢ zeroSuccCode ${num 1} = ${num zeroSuccBody} := by
  have bodyCode : zeroSuccBody = Formula.equal language
      (Term.app language language.pair
        (pair 0 (Term.app language language.succ (Term.var language 0))))
      (Term.app language language.succ
        (Term.app language language.pair (pair (Term.var language 0) 0))) := by
    have zero : Term.const language language.zero = 0 := const_zero_language
    rw [zeroSuccBody, zero]
  rw [bodyCode, var_zero_language]
  exact zeroSucc_value 1

fol_theorem zeroSucc_substitution : PRA ⊢ ∀ n,
    (eval Formula.instantiate.code)(pair(${num language},
      pair(${num zeroSuccBody}, numCode n))) = zeroSuccCode (numCode n) := by
  pintro n
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(zeroSuccCode ${num 1}, numCode n)))
  · prw [zeroSucc_body_value]
  · ptrans zeroSuccCode (shiftZeroCode (numCode n))
    · ptrans (eval Formula.instantiate.code)(pair(${num language},
        pair(zeroSuccCode (1), numCode n)))
      · prw [num_one]
      · papply Substitution.instantiate_pair_zero_succ_inner(${num language}, numCode n)
        pexact Evaluation.symm _ _ eval_language_code
    · prw [shift_num(n)]

theorem instantiation_membership (L : Nat) : ∀ A t B,
    Formula.instantiate L A t = B →
    isLogicalAxiomOf L (Formula.imp (Formula.all A) B) (LogicalAxiom.instantiation A t) = 1 := by
  intro A t B hi
  rw [← hi]
  exact isLogicalAxiomOf_instantiation L A t

derive_fol_pra (public := true) instantiation_membership as instantiation_membership_inner

theorem language_value :
    (PRA ⊢ (eval (Primrec.Code.const language))(0) = ${num language}) :=
  Evaluation.constant_value language fol_term[PRA | 0]

fol_theorem zeroSucc_substitution_at_constant_language : PRA ⊢ ∀ n,
    (eval Formula.instantiate.code)(pair((eval (Primrec.Code.const language))(0),
      pair(${num zeroSuccBody}, numCode n))) = zeroSuccCode (numCode n) := by
  pintro n
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(${num zeroSuccBody}, numCode n)))
  · prw [language_value]
  · pexact zeroSucc_substitution(n)

fol_theorem zeroSucc_instantiation : PRA ⊢ ∀ n,
    (eval isLogicalAxiomOf.code)(pair(${num language}, pair((eval Formula.imp.code)(pair(
      (eval Formula.all.code)(${num zeroSuccBody}), zeroSuccCode (numCode n))),
      (eval LogicalAxiom.instantiation.code)(pair(${num zeroSuccBody}, numCode n))))) =
      1 := by
  pintro n
  ptrans (eval isLogicalAxiomOf.code)(pair((eval (Primrec.Code.const language))(0),
    pair((eval Formula.imp.code)(pair((eval Formula.all.code)(${num zeroSuccBody}),
      zeroSuccCode (numCode n))),
      (eval LogicalAxiom.instantiation.code)(pair(${num zeroSuccBody}, numCode n)))))
  · prw [language_value]
  · pexact (instantiation_membership_inner language)(${num zeroSuccBody},
      numCode n, zeroSuccCode (numCode n))[zeroSucc_substitution_at_constant_language(n)]

fol_theorem zeroSucc_universal : PRA ⊢ ∀ y, pair(0, succ(y)) = succ(pair(y, 0)) := by
  pexact PRA.pair_zero_succ()

fol_def shiftedOne over PRA : term → term := fun t =>
  (eval Term.shift.code)(pair(${num language}, pair(1, t)))

fol_theorem shift_one_num : PRA ⊢ ∀ n, shiftedOne (numCode n) = numCode n := by
  pintro n
  ptrans NumShift.shiftOneCode (numCode n)
  · prw [num_one]
  · pexact NumShift.shift_one_num(n)

theorem succLeft_value (t u : Nat) :
    (PRA ⊢ succLeftCode ${num t} ${num u} =
      ${num (Formula.equal language (Term.app language 1 (pair (Term.app language 0 t) u))
        (Term.app language 0 (Term.app language 1 (pair t (Term.app language 0 u)))))}) := by
  let a := Term.app language 0 t
  let b := Term.app language 0 u
  let l := Term.app language 1 (pair a u)
  let m := Term.app language 1 (pair t b)
  let r := Term.app language 0 m
  have hl : (PRA ⊢ pairCode (succCode ${num t}) ${num u} = ${num l}) := by
    ptrans pairCode ${num a} ${num u}
    · prw [successor_value t]
    · exact pair_value a u
  have hm : (PRA ⊢ pairCode ${num t} (succCode ${num u}) = ${num m}) := by
    ptrans pairCode ${num t} ${num b}
    · prw [successor_value u]
    · exact pair_value t b
  have hr : (PRA ⊢ succCode (pairCode ${num t} (succCode ${num u})) = ${num r}) := by
    ptrans succCode ${num m}
    · prw [hm]
    · exact successor_value m
  ptrans equalCode ${num l} ${num r}
  · prw [hl, hr]
  · exact equal_value l r

fol_theorem succLeft_body_value : PRA ⊢ succLeftCode ${num 5} ${num 1} = ${num succLeftBody} := by
  have bodyCode : succLeftBody = Formula.equal language
      (Term.app language 1 (pair (Term.app language 0 (Term.var language 1)) (Term.var language 0)))
      (Term.app language 0 (Term.app language 1
        (pair (Term.var language 1) (Term.app language 0 (Term.var language 0))))) := rfl
  rw [bodyCode, var_one_language, var_zero_language]
  exact succLeft_value 5 1

fol_def succLeftOpen over PRA : term → term := fun a => succLeftCode (numCode a) ${num 1}

fol_def succLeftHalf over PRA : term → term := fun a => (eval Formula.all.code)(succLeftOpen a)

theorem quantified_body_value :
    (PRA ⊢ (eval Formula.all.code)(succLeftCode ${num 5} ${num 1}) =
      ${num (Formula.all succLeftBody)}) :=
  Evaluation.trans _ _ _ (Evaluation.congr_eval Formula.all.code _ _ succLeft_body_value)
    (all_value succLeftBody)

fol_theorem succLeft_first_substitution : PRA ⊢ ∀ a,
    (eval Formula.instantiate.code)(pair(${num language}, pair(${num (Formula.all succLeftBody)},
      numCode a))) = succLeftHalf a := by
  pintro a
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
    (eval Formula.all.code)(succLeftCode ${num 5} ${num 1}), numCode a)))
  · prw [quantified_body_value]
  · ptrans (eval Formula.all.code)(succLeftCode (shiftedOne (numCode a)) ${num 1})
    · ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
          (eval Formula.all.code)(succLeftCode (5) (1)),
          numCode a)))
      · prw [num_five, num_one]
      · ptrans (eval Formula.all.code)(succLeftCode (shiftedOne (numCode a)) (1))
        · pexact Substitution.instantiate_pair_succ_first_inner(${num language}, numCode a)[
            eq_symm[eval_language_code]]
        · prw [num_one]
    · prw [shift_one_num(a)]

fol_theorem succLeft_second_substitution : PRA ⊢ ∀ a b,
    (eval Formula.instantiate.code)(pair(${num language}, pair(succLeftOpen a, numCode b))) =
      succLeftCode (numCode a) (numCode b) := by
  pintro a b
  ptrans succLeftCode (numCode a) (shiftZeroCode (numCode b))
  · ptrans (eval Formula.instantiate.code)(pair(${num language},
        pair(succLeftCode (numCode a) (1), numCode b)))
    · prw [num_one]
    · pexact Substitution.instantiate_pair_succ_second_inner(${num language}, a, numCode b)[
        eq_symm[eval_language_code]]
  · prw [shift_num(b)]

fol_theorem succLeft_first_substitution_at_constant_language : PRA ⊢ ∀ a,
    (eval Formula.instantiate.code)(pair((eval (Primrec.Code.const language))(0),
      pair(${num (Formula.all succLeftBody)}, numCode a))) = succLeftHalf a := by
  pintro a
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(${num (Formula.all succLeftBody)}, numCode a)))
  · prw [language_value]
  · pexact succLeft_first_substitution(a)

fol_theorem succLeft_second_substitution_at_constant_language : PRA ⊢ ∀ a b,
    (eval Formula.instantiate.code)(pair((eval (Primrec.Code.const language))(0),
      pair(succLeftOpen a, numCode b))) = succLeftCode (numCode a) (numCode b) := by
  pintro a b
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(succLeftOpen a, numCode b)))
  · prw [language_value]
  · pexact succLeft_second_substitution(a, b)

fol_theorem succLeft_first_instantiation : PRA ⊢ ∀ a,
    (eval isLogicalAxiomOf.code)(pair(${num language}, pair((eval Formula.imp.code)(pair(
      (eval Formula.all.code)(${num (Formula.all succLeftBody)}),
      succLeftHalf a)),
      (eval LogicalAxiom.instantiation.code)(pair(${num (Formula.all succLeftBody)},
        numCode a))))) = 1 := by
  pintro a
  ptrans (eval isLogicalAxiomOf.code)(pair((eval (Primrec.Code.const language))(0),
    pair((eval Formula.imp.code)(pair((eval Formula.all.code)(${num (Formula.all succLeftBody)}),
      succLeftHalf a)),
      (eval LogicalAxiom.instantiation.code)(pair(${num (Formula.all succLeftBody)}, numCode a)))))
  · prw [language_value]
  · pexact (instantiation_membership_inner language)(${num (Formula.all succLeftBody)},
      numCode a, succLeftHalf a)[succLeft_first_substitution_at_constant_language(a)]

fol_theorem succLeft_second_instantiation : PRA ⊢ ∀ a b,
    (eval isLogicalAxiomOf.code)(pair(${num language}, pair((eval Formula.imp.code)(pair(
      succLeftHalf a, succLeftCode (numCode a) (numCode b))),
      (eval LogicalAxiom.instantiation.code)(pair(succLeftOpen a, numCode b))))) = 1 := by
  pintro a b
  ptrans (eval isLogicalAxiomOf.code)(pair((eval (Primrec.Code.const language))(0),
    pair((eval Formula.imp.code)(pair(succLeftHalf a, succLeftCode (numCode a) (numCode b))),
      (eval LogicalAxiom.instantiation.code)(pair(succLeftOpen a, numCode b)))))
  · prw [language_value]
  · pexact (instantiation_membership_inner language)(succLeftOpen a, numCode b,
      succLeftCode (numCode a) (numCode b))[
      succLeft_second_substitution_at_constant_language(a, b)]

fol_theorem succLeft_universal : PRA ⊢ ∀ x y, pair(succ(x), y) = succ(pair(x, succ(y))) := by
  pexact PRA.pair_succ()

def zeroSuccResultProgram : Nat :=
  let x := num.code;
  let z := numAtProgram Primrec.Code.zero;
  equationProgram (pairTermProgram z (successorTermProgram x))
    (successorTermProgram (pairTermProgram x z))

def succLeftResultProgram (a b : Nat) : Nat :=
  equationProgram (pairTermProgram (successorTermProgram a) b)
    (successorTermProgram (pairTermProgram a (successorTermProgram b)))

def succLeftOpenResultProgram : Nat :=
  succLeftResultProgram num.code
    (Primrec.Code.comp Primrec.Code.succ Primrec.Code.zero)

def succLeftHalfResultProgram : Nat := Primrec.Code.comp Formula.all.code succLeftOpenResultProgram

def succLeftFullResultProgram : Nat :=
  succLeftResultProgram (numAtProgram Primrec.Code.left) (numAtProgram Primrec.Code.right)

def zeroSuccInstanceProofProgram (w₁ : Nat) : Nat :=
  oneProgram (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const zeroSuccBody)
    num.code) (instanceUniversalProgram zeroSuccBody) zeroSuccResultProgram
    (Primrec.Code.const w₁)

def succLeftFirstProofProgram (w₂ : Nat) : Nat :=
  oneProgram (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const (Formula.all
    succLeftBody)) num.code) (instanceUniversalProgram (Formula.all succLeftBody))
    succLeftHalfResultProgram
    (Primrec.Code.const w₂)

def succLeftInstanceProofProgram (w₂ : Nat) : Nat :=
  oneProgram (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.comp
    succLeftOpenResultProgram Primrec.Code.left) (numAtProgram Primrec.Code.right))
    (Primrec.Code.comp succLeftHalfResultProgram Primrec.Code.left)
    succLeftFullResultProgram (Primrec.Code.comp (succLeftFirstProofProgram w₂) Primrec.Code.left)

fol_theorem zeroSucc_result_program_value : PRA ⊢ ∀ a,
    (eval zeroSuccResultProgram)(a) = zeroSuccAxiomAt a := by
  let x := num.code
  let z := numAtProgram Primrec.Code.zero
  let l := pairTermProgram z (successorTermProgram x)
  let r := successorTermProgram (pairTermProgram x z)
  rw [zeroSuccResultProgram]
  pintro a
  ptrans EqualityRules.equalityCode (syntaxLanguage()) ((eval l)(a)) ((eval r)(a))
  · pexact (equation_program_value l r)(a)
  · prw [pair_term_program_value z (successorTermProgram x),
      successor_term_program_value x, successor_term_program_value (pairTermProgram x z),
      pair_term_program_value x z, num_at_program_value Primrec.Code.zero, PRA.eval_zero]

fol_theorem zeroSucc_axiom_code : PRA ⊢ ∀ a,
    zeroSuccAxiomAt a = zeroSuccCode (numCode a) := by
  pintro a
  prw [eval_const_language, eval_num_zero]

fol_theorem succLeft_axiom_code : PRA ⊢ ∀ a b,
    succLeftAxiomAt a b = succLeftCode (numCode a) (numCode b) := by
  pintro a b
  prw [eval_const_language]

fol_theorem succLeft_result_program_value (a b : Nat) : PRA ⊢ ∀ x,
    (eval (succLeftResultProgram a b))(x) = (EqualityRules.equalityCode (syntaxLanguage())
        (pairTermCode (successorTermCode ((eval a)(x))) ((eval b)(x))) (successorTermCode
        (pairTermCode ((eval a)(x)) (successorTermCode ((eval b)(x)))))) := by
  let l := pairTermProgram (successorTermProgram a) b
  let r := successorTermProgram (pairTermProgram a (successorTermProgram b))
  rw [succLeftResultProgram]
  pintro x
  ptrans EqualityRules.equalityCode (syntaxLanguage()) ((eval l)(x)) ((eval r)(x))
  · pexact (equation_program_value l r)(x)
  · prw [pair_term_program_value (successorTermProgram a) b,
      successor_term_program_value a,
      successor_term_program_value (pairTermProgram a (successorTermProgram b)),
      pair_term_program_value a (successorTermProgram b), successor_term_program_value b]

fol_theorem succLeft_open_result_value : PRA ⊢ ∀ a,
    (eval succLeftOpenResultProgram)(a) = succLeftOpen a := by
  let x := num.code
  let c := Primrec.Code.comp Primrec.Code.succ Primrec.Code.zero
  rw [succLeftOpenResultProgram]
  pintro a
  ptrans EqualityRules.equalityCode (syntaxLanguage()) (pairTermCode (successorTermCode (numCode
      a)) ((eval c)(a))) (successorTermCode (pairTermCode (numCode a) (successorTermCode
      ((eval c)(a)))))
  · pexact (succLeft_result_program_value x c)(a)
  · prw [eval_const_language, one_index_value, num_one]

fol_theorem succLeft_half_result_value : PRA ⊢ ∀ a,
    (eval succLeftHalfResultProgram)(a) = succLeftHalf a := by
  rw [succLeftHalfResultProgram]
  pintro a
  ptrans (eval Formula.all.code)((eval succLeftOpenResultProgram)(a))
  · pexact (PRA.eval_comp Formula.all.code succLeftOpenResultProgram)(a)
  · prw [succLeft_open_result_value]

fol_theorem succLeft_full_result_value : PRA ⊢ ∀ a b,
    (eval succLeftFullResultProgram)(pair(a, b)) = succLeftAxiomAt a b := by
  let l := numAtProgram Primrec.Code.left
  let r := numAtProgram Primrec.Code.right
  rw [succLeftFullResultProgram]
  pintro a b
  ptrans EqualityRules.equalityCode (syntaxLanguage()) (pairTermCode (successorTermCode
      ((eval l)(pair(a, b)))) ((eval r)(pair(a, b)))) (successorTermCode (pairTermCode
      ((eval l)(pair(a, b))) (successorTermCode ((eval r)(pair(a, b))))))
  · pexact (succLeft_result_program_value l r)(pair(a, b))
  · prw [num_at_program_value Primrec.Code.left, num_at_program_value Primrec.Code.right,
      PRA.eval_left, PRA.eval_right]

fol_theorem zeroSucc_instance_program_value (w₁ : Nat) : PRA ⊢ ∀ a,
    (eval (zeroSuccInstanceProofProgram w₁))(a) =
      (eval applyOne.code)(pair((eval LogicalAxiom.instantiation.code)(pair(${num zeroSuccBody},
        numCode a)),
      pair((eval Formula.all.code)(${num zeroSuccBody}),
        pair(zeroSuccCode (numCode a), ${num w₁})))) := by
  let u := instanceUniversalProgram zeroSuccBody
  let p := Primrec.Code.const w₁
  rw [zeroSuccInstanceProofProgram]
  pintro a
  prw [one_program_value (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const
    zeroSuccBody) num.code) u zeroSuccResultProgram p,
    binary_program_value LogicalAxiom.instantiation.code (Primrec.Code.const zeroSuccBody) num.code,
      constant_value zeroSuccBody,
    instance_universal_value zeroSuccBody, zeroSucc_result_program_value,
      zeroSucc_axiom_code, constant_value w₁]

fol_theorem succLeft_first_program_value (w₂ : Nat) : PRA ⊢ ∀ a,
    (eval (succLeftFirstProofProgram w₂))(a) =
      (eval applyOne.code)(pair((eval LogicalAxiom.instantiation.code)(pair(${num (Formula.all
        succLeftBody)}, numCode a)),
      pair((eval Formula.all.code)(${num (Formula.all succLeftBody)}),
        pair(succLeftHalf a, ${num w₂})))) := by
  let u := instanceUniversalProgram (Formula.all succLeftBody)
  let p := Primrec.Code.const w₂
  rw [succLeftFirstProofProgram]
  pintro a
  prw [one_program_value (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const
    (Formula.all succLeftBody)) num.code) u succLeftHalfResultProgram p,
    binary_program_value LogicalAxiom.instantiation.code (Primrec.Code.const (Formula.all
      succLeftBody)) num.code, constant_value (Formula.all succLeftBody),
    instance_universal_value (Formula.all succLeftBody), succLeft_half_result_value,
      constant_value w₂]

fol_theorem succLeft_instance_program_value (w₂ : Nat) : PRA ⊢ ∀ a b,
    (eval (succLeftInstanceProofProgram w₂))(pair(a, b)) =
      (eval applyOne.code)(pair((eval LogicalAxiom.instantiation.code)(pair(succLeftOpen a,
        numCode b)),
      pair(succLeftHalf a,
        pair(succLeftCode (numCode a) (numCode b),
          (eval (succLeftFirstProofProgram w₂))(a))))) := by
  let u := Primrec.Code.comp succLeftHalfResultProgram Primrec.Code.left
  let p := Primrec.Code.comp (succLeftFirstProofProgram w₂) Primrec.Code.left
  rw [succLeftInstanceProofProgram]
  pintro a b
  prw [one_program_value (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.comp
    succLeftOpenResultProgram Primrec.Code.left) (numAtProgram Primrec.Code.right)) u
    succLeftFullResultProgram p,
    binary_program_value LogicalAxiom.instantiation.code (Primrec.Code.comp
      succLeftOpenResultProgram Primrec.Code.left) (numAtProgram Primrec.Code.right),
      PRA.eval_comp succLeftOpenResultProgram Primrec.Code.left, PRA.eval_left,
      succLeft_open_result_value, num_at_program_value Primrec.Code.right, PRA.eval_right,
    PRA.eval_comp succLeftHalfResultProgram Primrec.Code.left,
      PRA.eval_comp (succLeftFirstProofProgram w₂) Primrec.Code.left, PRA.eval_left,
      succLeft_half_result_value, succLeft_full_result_value, succLeft_axiom_code]

theorem zeroSucc_instance_accepted (τ w₁ r₁ : Nat) :
    CheckedProof τ (Formula.all zeroSuccBody) w₁ r₁ →
    (PRA ⊢ ∀ a,
      proofOf language τ (zeroSuccAxiomAt a) (eval (zeroSuccInstanceProofProgram w₁))(a)) := by
  intro h₁
  pintro a
  papply (proofOf_of_eq τ)(zeroSuccAxiomAt a, zeroSuccCode (numCode a),
    (eval (zeroSuccInstanceProofProgram w₁))(a),
    (eval applyOne.code)(pair((eval LogicalAxiom.instantiation.code)(pair(${num zeroSuccBody},
      numCode a)),
      pair((eval Formula.all.code)(${num zeroSuccBody}),
      pair(zeroSuccCode (numCode a), ${num w₁})))))[
    zeroSucc_axiom_code(a), (zeroSucc_instance_program_value w₁)(a)]
  papply (applyOne_accepted language τ)((eval
    LogicalAxiom.instantiation.code)(pair(${num zeroSuccBody}, numCode a)),
    (eval Formula.all.code)(${num zeroSuccBody}),
    zeroSuccCode (numCode a), ${num w₁})
  · prw [eval_const_language, zeroSucc_instantiation(a)]
  · pexact proofOf_all τ zeroSuccBody w₁ r₁ h₁

theorem succLeft_first_accepted (τ w₂ r₂ : Nat) :
    CheckedProof τ (Formula.all (Formula.all succLeftBody)) w₂ r₂ →
    (PRA ⊢ ∀ a,
      proofOf language τ (succLeftHalf a) (eval (succLeftFirstProofProgram w₂))(a)) := by
  intro h₂
  pintro a
  papply (proofOf_of_eq τ)(succLeftHalf a, succLeftHalf a, (eval (succLeftFirstProofProgram w₂))(a),
    (eval applyOne.code)(pair((eval LogicalAxiom.instantiation.code)(pair(${num (Formula.all
      succLeftBody)}, numCode a)),
      pair((eval Formula.all.code)(${num (Formula.all succLeftBody)}),
      pair(succLeftHalf a, ${num w₂})))))[rfl,
    (succLeft_first_program_value w₂)(a)]
  papply (applyOne_accepted language τ)((eval
    LogicalAxiom.instantiation.code)(pair(${num (Formula.all succLeftBody)}, numCode a)),
    (eval Formula.all.code)(${num (Formula.all succLeftBody)}), succLeftHalf a,
    ${num w₂})
  · prw [eval_const_language, succLeft_first_instantiation(a)]
  · pexact proofOf_all τ (Formula.all succLeftBody) w₂ r₂ h₂

theorem succLeft_instance_accepted (τ w₂ r₂ : Nat) :
    CheckedProof τ (Formula.all (Formula.all succLeftBody)) w₂ r₂ →
    (PRA ⊢ ∀ a b,
      proofOf language τ (succLeftAxiomAt a b)
          (eval (succLeftInstanceProofProgram w₂))(pair(a, b))) := by
  intro h₂
  pintro a b
  papply (proofOf_of_eq τ)(succLeftAxiomAt a b, succLeftCode (numCode a) (numCode b),
    (eval (succLeftInstanceProofProgram w₂))(pair(a, b)), (eval applyOne.code)(pair((eval
      LogicalAxiom.instantiation.code)(pair(succLeftOpen a, numCode b)),
      pair(succLeftHalf a,
      pair(succLeftCode (numCode a) (numCode b),
          (eval (succLeftFirstProofProgram w₂))(a))))))[
    succLeft_axiom_code(a, b), (succLeft_instance_program_value w₂)(a, b)]
  papply (applyOne_accepted language τ)((eval
    LogicalAxiom.instantiation.code)(pair(succLeftOpen a, numCode b)),
    succLeftHalf a,
    succLeftCode (numCode a) (numCode b), (eval (succLeftFirstProofProgram w₂))(a))
  · prw [eval_const_language, succLeft_second_instantiation(a, b)]
  · pexact (succLeft_first_accepted τ w₂ r₂ h₂)(a)

/-- The program that constructs the pairing proof at the packed input `pair a b`. -/
def pairProofProgram (w₀ w₁ w₂ : Nat) : Nat :=
  proofAt.code w₀
    (zeroSuccProgram (zeroSuccInstanceProofProgram w₁))
    (succLeftProgram (succLeftInstanceProofProgram w₂))

theorem provesPair_at (τ w₀ w₁ w₂ r₀ r₁ r₂ : Nat) :
    CheckedProof τ (equation 0 0) w₀ r₀ →
    CheckedProof τ (Formula.all zeroSuccBody) w₁ r₁ →
    CheckedProof τ (Formula.all (Formula.all succLeftBody)) w₂ r₂ →
    (PRA ⊢ ∀ a b,
      proofOf language τ (pairEquationNum a b) (eval (pairProofProgram w₀ w₁ w₂))(pair(a, b))) := by
  intro h₀ h₁ h₂
  rw [pairProofProgram]
  pexact (provesPair_of_rules τ w₀ r₀ (zeroSuccInstanceProofProgram w₁)
    (succLeftInstanceProofProgram w₂) h₀)[
    zeroSucc_instance_accepted τ w₁ r₁ h₁, succLeft_instance_accepted τ w₂ r₂ h₂]

end Pair

namespace EquationCompleteness

open NumShift Composition

fol_def pairTermNumAt over PRA : term → term → term := fun a b =>
  Pair.pairTermCode (numCode a) (numCode b)

fol_def provesPair over PRA (τ p : Nat) : formula :=
  ∀ a b, (proofOf language τ (equalityCode (pairTermNumAt a b) (numCode (pair(a, b))))
    (eval p)(pair(a, b)))

end EquationCompleteness

/-! ### Projections -/

namespace EquationCompleteness.Projection

open NumShift Composition

fol_def projectionAt over PRA (e : Nat) : term → term → term → term := fun a b y =>
  equalityCode (applicationCode ${num e} (Pair.pairTermCode a b)) y

fol_def provesProjection over PRA (τ e ax : Nat) : formula :=
  ∀ a b, (proofOf language τ (projectionAt e (numCode a) (numCode b)
      (numCode ((eval e)(pair(a, b)))))
      (eval ax)(pair(a, b)))

def pairTermProgram (a b : Nat) : Nat :=
  applicationProgram (Primrec.Code.const 1) (Primrec.Code.pair a b)

fol_theorem pair_term_program_value (a b : Nat) : PRA ⊢ ∀ x,
    (eval (pairTermProgram a b))(x) = Pair.pairTermCode ((eval a)(x)) ((eval b)(x)) := by
  rw [pairTermProgram]
  pintro x
  prw [application_program_value (Primrec.Code.const 1) (Primrec.Code.pair a b),
    constant_value 1, num_one, PRA.eval_pair a b, FOL.PRA.pair_value]

def pairTermNumProgram : Nat :=
  pairTermProgram (numAtProgram Primrec.Code.left) (numAtProgram Primrec.Code.right)

fol_theorem pair_term_num_value : PRA ⊢ ∀ a b,
    (eval pairTermNumProgram)(pair(a, b)) = pairTermNumAt a b := by
  rw [pairTermNumProgram]
  pintro a b
  prw [pair_term_program_value (numAtProgram Primrec.Code.left) (numAtProgram Primrec.Code.right),
    num_at_program_value Primrec.Code.left, num_at_program_value Primrec.Code.right,
    PRA.eval_left, PRA.eval_right]

def reverseProgram (a b p : Nat) : Nat := oneProgram (binaryProgram LogicalAxiom.symmetry.code a b)
    (equationProgram a b) (equationProgram b a) p

fol_def reverseProof over PRA : term → term → term → term := fun a b p =>
  (eval EqualityRules.applyOne.code)(pair((eval LogicalAxiom.symmetry.code)(pair(a, b)),
      pair(equalityCode a b, pair(equalityCode b a, p))))

fol_theorem reverse_program_value (a b p : Nat) : PRA ⊢ ∀ x,
    (eval (reverseProgram a b p))(x) = (reverseProof ((eval a)(x)) ((eval b)(x))
        ((eval p)(x))) := by
  rw [reverseProgram]
  pintro x
  prw [one_program_value (binaryProgram LogicalAxiom.symmetry.code a b) (equationProgram a b)
    (equationProgram b a) p,
    equation_program_value a b, equation_program_value b a,
    binary_program_value LogicalAxiom.symmetry.code a b]

fol_theorem reverse_accepted (τ : Nat) : PRA ⊢ ∀ a b p,
    proofOf language τ (equalityCode a b) p →
    proofOf language τ (equalityCode b a) (reverseProof a b p) := by
  pexact EqualityRules.symmetry_accepted language τ

def liftedPairProgram (e p : Nat) : Nat :=
  congruenceProgram e num.code pairTermNumProgram (reverseProgram pairTermNumProgram num.code p)

def projectionProofProgram (e ax p : Nat) : Nat :=
  transitivityProgram (appProgram e num.code) (appProgram e pairTermNumProgram) (numAtProgram e)
    (liftedPairProgram e p) ax

fol_def reversePairAt over PRA (p : Nat) : term → term → term := fun a b =>
  reverseProof (pairTermNumAt a b) (numCode (pair(a, b))) ((eval p)(pair(a, b)))

fol_def liftedPairAt over PRA (e p : Nat) : term → term → term := fun a b =>
  congruenceProof e (numCode (pair(a, b))) (pairTermNumAt a b) (reversePairAt p a b)

fol_def projectionProofAt over PRA (e ax p : Nat) : term → term → term := fun a b =>
  transitivityProof (applicationCode ${num e} (numCode (pair(a, b)))) (applicationCode ${num e}
      (pairTermNumAt a b)) (numCode ((eval e)(pair(a, b)))) (liftedPairAt e p a
      b) ((eval ax)(pair(a, b)))

fol_theorem lifted_pair_value (e p : Nat) : PRA ⊢ ∀ a b,
    (eval (liftedPairProgram e p))(pair(a, b)) = liftedPairAt e p a b := by
  rw [liftedPairProgram]
  pintro a b
  prw [congruence_program_value e num.code pairTermNumProgram
      (reverseProgram pairTermNumProgram num.code p),
    reverse_program_value pairTermNumProgram num.code p, pair_term_num_value]

fol_theorem projection_proof_program_value (e ax p : Nat) : PRA ⊢ ∀ a b,
    (eval (projectionProofProgram e ax p))(pair(a, b)) =
      projectionProofAt e ax p a b := by
  rw [projectionProofProgram]
  pintro a b
  prw [transitivity_program_value (appProgram e num.code) (appProgram e pairTermNumProgram)
      (numAtProgram e)
      (liftedPairProgram e p) ax, app_program_value e num.code, app_program_value e
      pairTermNumProgram, num_at_program_value e, pair_term_num_value, lifted_pair_value e p]

fol_theorem provesEval_of_paired (τ e q : Nat) : PRA ⊢
    (∀ x y, equationProofOf τ e pair(x, y) (eval e)(pair(x, y)) (eval q)(pair(x, y))) →
    provesEval τ e q := by
  pintro paired x
  papply (equationProofOf_of_eq τ e)(x, (eval e)(x), (eval q)(x), pair((eval Primrec.Code.left)(x),
    (eval Primrec.Code.right)(x)),
    (eval e)(pair((eval Primrec.Code.left)(x), (eval Primrec.Code.right)(x))),
    (eval q)(pair((eval Primrec.Code.left)(x), (eval Primrec.Code.right)(x))))[
    eq_symm[PRA.pair_eval_left_right(x)]]
  · prw [PRA.pair_eval_left_right(x)]
  · prw [PRA.pair_eval_left_right(x)]
  · pexact paired((eval Primrec.Code.left)(x), (eval Primrec.Code.right)(x))

fol_theorem provesEval_projection (τ e ax p : Nat) : PRA ⊢ recognizesCongruence e →
    provesProjection τ e ax → provesPair τ p →
    provesEval τ e (projectionProofProgram e ax p) := by
  pintro recognize projection paired
  papply provesEval_of_paired τ e (projectionProofProgram e ax p)
  pintro a b
  papply (equationProofOf_of_eq τ e)(pair(a, b), (eval e)(pair(a, b)),
    (eval (projectionProofProgram e ax p))(pair(a, b)), pair(a, b), (eval e)(pair(a, b)),
    projectionProofAt e ax p a b)[rfl, rfl, (projection_proof_program_value e ax p)(a, b)]
  papply (transitivity_rule τ)(applicationCode ${num e} (numCode (pair(a, b))),
    applicationCode ${num e} (pairTermNumAt a b), numCode ((eval e)(pair(a, b))),
    liftedPairAt e p a b, (eval ax)(pair(a, b)))
  · pexact (congruence_accepted τ e)[recognize](numCode (pair(a, b)), pairTermNumAt a b,
      reversePairAt p a b)[(reverse_accepted τ)(..)[paired(a, b)]]
  · pexact projection(a, b)

fol_def projectionBody over PRA (e v : Nat) : formula of 2 :=
  ${fol_formula[PRA | (eval e)(pair(#1, #0)) = ${Term.var language v}]}

fol_def firstBodyAt over PRA (e : Nat) : term → term := fun a =>
  projectionAt e (numCode a) ${num 1} ((eval e)(pair(numCode a, ${num 1})))

fol_def firstResultAt over PRA (e : Nat) : term → term := fun a =>
  (eval Formula.all.code)(firstBodyAt e a)

fol_def finalResultAt over PRA (e : Nat) : term → term → term := fun a b =>
  projectionAt e (numCode a) (numCode b) (numCode ((eval e)(pair(a, b))))

fol_def projectionSubstitutions over PRA (e body : Nat) : formula :=
  (∀ a, (eval Formula.instantiate.code)(pair(syntaxLanguage(),
    pair(${num (Formula.all body)}, numCode a))) = firstResultAt e a) ∧
  ∀ a b, (eval Formula.instantiate.code)(pair(syntaxLanguage(),
    pair(firstBodyAt e a, numCode b))) = finalResultAt e a b

def firstArgumentsProgram : Nat :=
  Primrec.Code.pair (numAtProgram Primrec.Code.left) (Primrec.Code.const 1)

def firstPairTermProgram : Nat :=
  pairTermProgram (numAtProgram Primrec.Code.left) (Primrec.Code.const 1)

def firstBodyProgram (e : Nat) : Nat :=
  equationProgram (appProgram e firstPairTermProgram) (Primrec.Code.comp e firstArgumentsProgram)

def firstResultProgram (e : Nat) : Nat := Primrec.Code.comp Formula.all.code (firstBodyProgram e)

def finalResultProgram (e : Nat) : Nat :=
  equationProgram (appProgram e pairTermNumProgram) (numAtProgram e)

fol_theorem first_arguments_value : PRA ⊢ ∀ a b,
    (eval firstArgumentsProgram)(pair(a, b)) = pair(numCode a, ${num 1}) := by
  rw [firstArgumentsProgram]
  pintro a b
  prw [PRA.eval_pair (numAtProgram Primrec.Code.left) (Primrec.Code.const 1),
    num_at_program_value Primrec.Code.left, PRA.eval_left, constant_value 1]

fol_theorem first_pair_term_value : PRA ⊢ ∀ a b,
    (eval firstPairTermProgram)(pair(a, b)) = Pair.pairTermCode (numCode a) ${num 1} := by
  rw [firstPairTermProgram]
  pintro a b
  prw [pair_term_program_value (numAtProgram Primrec.Code.left) (Primrec.Code.const 1),
    num_at_program_value Primrec.Code.left, PRA.eval_left, constant_value 1]

fol_theorem first_body_program_value (e : Nat) : PRA ⊢ ∀ a b,
    (eval (firstBodyProgram e))(pair(a, b)) = firstBodyAt e a := by
  rw [firstBodyProgram]
  pintro a b
  prw [equation_program_value (appProgram e firstPairTermProgram)
      (Primrec.Code.comp e firstArgumentsProgram), app_program_value e
      firstPairTermProgram, PRA.eval_comp e
      firstArgumentsProgram, first_pair_term_value, first_arguments_value]

fol_theorem first_result_program_value (e : Nat) : PRA ⊢ ∀ a b,
    (eval (firstResultProgram e))(pair(a, b)) = firstResultAt e a := by
  rw [firstResultProgram]
  pintro a b
  prw [PRA.eval_comp Formula.all.code (firstBodyProgram e), first_body_program_value e]

fol_theorem final_result_program_value (e : Nat) : PRA ⊢ ∀ a b,
    (eval (finalResultProgram e))(pair(a, b)) = finalResultAt e a b := by
  rw [finalResultProgram]
  pintro a b
  prw [equation_program_value (appProgram e pairTermNumProgram) (numAtProgram e),
    app_program_value e pairTermNumProgram, pair_term_num_value, num_at_program_value e]

def firstProofProgram (e body p : Nat) : Nat :=
  oneProgram (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const (Formula.all body))
    (numAtProgram Primrec.Code.left)) (instanceUniversalProgram (Formula.all body))
    (firstResultProgram e) (Primrec.Code.const p)

def axiomProgram (e body p : Nat) : Nat :=
  oneProgram (binaryProgram LogicalAxiom.instantiation.code (firstBodyProgram e) (numAtProgram
    Primrec.Code.right)) (firstResultProgram e) (finalResultProgram e) (firstProofProgram e body p)

fol_def firstProofAt over PRA (e body p : Nat) : term → term := fun a =>
  (eval EqualityRules.applyOne.code)(pair((eval LogicalAxiom.instantiation.code)(pair(${num
    (Formula.all body)}, numCode a)),
      pair((eval Formula.all.code)(${num (Formula.all body)}),
    pair(firstResultAt e a, ${num p}))))

fol_def axiomProofAt over PRA (e body p : Nat) : term → term → term := fun a b =>
  (eval EqualityRules.applyOne.code)(pair(
    (eval LogicalAxiom.instantiation.code)(pair(firstBodyAt e a, numCode b)),
    pair(firstResultAt e a, pair(finalResultAt e a b, firstProofAt e body p a))))

fol_theorem first_proof_program_value (e body p : Nat) : PRA ⊢ ∀ a b,
    (eval (firstProofProgram e body p))(pair(a, b)) =
      firstProofAt e body p a := by
  rw [firstProofProgram]
  pintro a b
  prw [one_program_value (binaryProgram LogicalAxiom.instantiation.code (Primrec.Code.const
    (Formula.all body)) (numAtProgram Primrec.Code.left)) (instanceUniversalProgram (Formula.all
    body)) (firstResultProgram e)
      (Primrec.Code.const p), instance_universal_value
      (Formula.all body), first_result_program_value e, constant_value p,
    binary_program_value LogicalAxiom.instantiation.code (Primrec.Code.const (Formula.all body))
      (numAtProgram Primrec.Code.left), constant_value (Formula.all body),
      num_at_program_value Primrec.Code.left, PRA.eval_left]

fol_theorem axiom_program_value (e body p : Nat) : PRA ⊢ ∀ a b,
    (eval (axiomProgram e body p))(pair(a, b)) =
      axiomProofAt e body p a b := by
  rw [axiomProgram]
  pintro a b
  prw [one_program_value (binaryProgram LogicalAxiom.instantiation.code (firstBodyProgram e)
    (numAtProgram Primrec.Code.right)) (firstResultProgram e) (finalResultProgram e)
      (firstProofProgram e body p), first_result_program_value e, final_result_program_value
      e, first_proof_program_value e body p,
    binary_program_value LogicalAxiom.instantiation.code (firstBodyProgram e) (numAtProgram
      Primrec.Code.right), first_body_program_value e, num_at_program_value Primrec.Code.right,
      PRA.eval_right]

fol_theorem isProofOf_projection_axiom (τ e body p : Nat) : PRA ⊢
    projectionSubstitutions e body →
    proofOf language τ (eval Formula.all.code)(${num (Formula.all body)}) ${num p} →
    provesProjection τ e (axiomProgram e body p) := by
  pintro ⟨firstSubstitution, secondSubstitution⟩ universal a b
  phave firstInstance := (Pair.instantiation_membership_inner language)(
    ${num (Formula.all body)}, numCode a, firstResultAt e a)[firstSubstitution(a)]
  phave firstProof : proofOf language τ (firstResultAt e a) (firstProofAt e body p a) :=
    (EqualityRules.applyOne_accepted language τ)((eval
      LogicalAxiom.instantiation.code)(pair(${num (Formula.all body)}, numCode a)),
      (eval Formula.all.code)(${num (Formula.all body)}), firstResultAt e a, ${num p})[
      firstInstance, universal]
  phave secondInstance := (Pair.instantiation_membership_inner language)(firstBodyAt e a,
    numCode b, finalResultAt e a b)[secondSubstitution(a, b)]
  prw [(axiom_program_value e body p)(a, b)]
  pexact (EqualityRules.applyOne_accepted language τ)((eval
    LogicalAxiom.instantiation.code)(pair(firstBodyAt e a, numCode b)),
    firstResultAt e a,
    finalResultAt e a b, firstProofAt e body p a)[secondInstance, firstProof]

fol_def quotedPairCode over PRA : term → term → term := fun a b =>
  (eval Term.app.code)(pair(num language, pair(num language.pair, (eval pair.code)(pair(a, b)))))

fol_def quotedProjection over PRA (e : Nat) : term → term → term → term := fun a b y =>
  Pair.equalCode (FOL.PRA.evalApplication ${num e} (quotedPairCode a b)) y

fol_def projectionEquation over PRA : term → term → term → term → term := fun e a b y =>
  Pair.equalCode (FOL.PRA.evalApplication e (Pair.pairCode a b)) y

theorem quoted_body_value (e v : Nat) :
    (PRA ⊢ quotedProjection e ${num 5} ${num 1} ${num (Term.var language v)} =
      ${num (projectionBody e v)}) := by
  let a := Term.var language 1
  let b := Term.var language 0
  let ab := Term.app language 1 (pair a b)
  let lhs := Term.app language (Language.functionFamilyMember language 0 e) ab
  have leftVariable : (PRA ⊢ ${num 5} = ${num a}) :=
    Evaluation.symm _ _ (num_eq_of_eq a 5 var_one_language)
  have rightVariable : (PRA ⊢ ${num 1} = ${num b}) :=
    Evaluation.symm _ _ (num_eq_of_eq b 1 var_zero_language)
  have argument : (PRA ⊢ quotedPairCode ${num 5} ${num 1} = ${num ab}) := by
    ptrans Pair.pairCode ${num a} ${num b}
    · prw [leftVariable, rightVariable, num_one]
    · pexact Pair.pair_value a b
  ptrans Pair.equalCode ${num lhs} ${num (Term.var language v)}
  · prw [argument, Composition.application_value e ab]
  · have code : projectionBody e v = Formula.equal language lhs (Term.var language v) := rfl
    rw [code]
    pexact Pair.equal_value lhs (Term.var language v)

theorem quoted_forall_body_value (e v : Nat) :
    (PRA ⊢ (eval Formula.all.code)((quotedProjection e ${num 5} ${num 1} ${num (Term.var language
        v)})) = ${num (Formula.all (projectionBody e v))}) := by
  ptrans (eval Formula.all.code)(${num (projectionBody e v)})
  · prw [quoted_body_value e v]
  · pexact Pair.all_value (projectionBody e v)

fol_theorem left_universal : PRA ⊢ ∀ a b, (eval Primrec.Code.left)(pair(a, b)) = a := by
  pexact PRA.eval_left

fol_theorem right_universal : PRA ⊢ ∀ a b, (eval Primrec.Code.right)(pair(a, b)) = b := by
  pexact PRA.eval_right

fol_theorem left_first_shifted : PRA ⊢ ∀ t,
    (eval Formula.instantiate.code)(pair(${num language}, pair((eval Formula.all.code)(
      quotedProjection Primrec.Code.left ${num 5} ${num 1} ${num 5}), t))) =
    (eval Formula.all.code)((quotedProjection Primrec.Code.left (NumShift.shiftOneCode t) ${num 1}
        (NumShift.shiftOneCode t))) := by
  have code : Primrec.Code.left = 2 := rfl
  rw [code]
  pintro t
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair((eval Formula.all.code)((projectionEquation (2)
        (5) (1)
        (5))), t)))
  · prw [num_two, num_five, num_one]
  · ptrans (eval Formula.all.code)((projectionEquation (2) (Pair.shiftedOne t)
      (1) (Pair.shiftedOne t)))
    · papply Substitution.instantiate_left_first_inner(${num language}, t)
      pexact Evaluation.symm _ _ eval_language_code
    · prw [num_two, num_one]

fol_theorem right_first_shifted : PRA ⊢ ∀ t,
    (eval Formula.instantiate.code)(pair(${num language}, pair((eval Formula.all.code)(
      quotedProjection Primrec.Code.right ${num 5} ${num 1} ${num 1}), t))) =
    (eval Formula.all.code)((quotedProjection Primrec.Code.right (NumShift.shiftOneCode t) ${num 1}
        ${num 1})) := by
  have code : Primrec.Code.right = 3 := rfl
  rw [code]
  pintro t
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair((eval Formula.all.code)((projectionEquation (3)
        (5) (1) (1))), t)))
  · prw [num_three, num_five, num_one]
  · ptrans (eval Formula.all.code)((projectionEquation (3) (Pair.shiftedOne t)
      (1) (1)))
    · papply Substitution.instantiate_right_first_inner(${num language}, t)
      pexact Evaluation.symm _ _ eval_language_code
    · prw [num_three, num_one]

fol_theorem left_second_shifted : PRA ⊢ ∀ a t,
    (eval Formula.instantiate.code)(pair(${num language}, pair(
      quotedProjection Primrec.Code.left (numCode a) ${num 1} (numCode a), t))) =
    quotedProjection Primrec.Code.left (numCode a) (shiftZeroCode t) (numCode a) := by
  have code : Primrec.Code.left = 2 := rfl
  rw [code]
  pintro a t
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(projectionEquation (2) (numCode a) (1) (numCode a), t)))
  · prw [num_two, num_one]
  · ptrans projectionEquation (2) (numCode a) (shiftZeroCode t) (numCode a)
    · papply Substitution.instantiate_left_second_inner(${num language}, a, t)
      pexact Evaluation.symm _ _ eval_language_code
    · prw [num_two, num_one]

fol_theorem right_second_shifted : PRA ⊢ ∀ a t,
    (eval Formula.instantiate.code)(pair(${num language}, pair(
      quotedProjection Primrec.Code.right (numCode a) ${num 1} ${num 1}, t))) =
    quotedProjection Primrec.Code.right (numCode a) (shiftZeroCode t) (shiftZeroCode t) := by
  have code : Primrec.Code.right = 3 := rfl
  rw [code]
  pintro a t
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(projectionEquation (3) (numCode a) (1) (1), t)))
  · prw [num_three, num_one]
  · ptrans projectionEquation (3) (numCode a) (shiftZeroCode t) (shiftZeroCode
      t)
    · papply Substitution.instantiate_right_second_inner(${num language}, a, t)
      pexact Evaluation.symm _ _ eval_language_code
    · prw [num_three, num_one]

fol_theorem left_substitutions : PRA ⊢
    projectionSubstitutions Primrec.Code.left (projectionBody Primrec.Code.left 1) := by
  pconstructor
  · pintro a
    have formulaCode := quoted_forall_body_value Primrec.Code.left 1
    rw [var_one_language] at formulaCode
    ptrans (eval Formula.instantiate.code)(pair(${num language}, pair((eval Formula.all.code)(
      quotedProjection Primrec.Code.left ${num 5} ${num 1} ${num 5}), numCode a)))
    · prw [eval_const_language, formulaCode]
    · ptrans (eval Formula.all.code)((quotedProjection Primrec.Code.left (NumShift.shiftOneCode
        (numCode a)) ${num 1} (NumShift.shiftOneCode (numCode a))))
      · pexact left_first_shifted(numCode a)
      · prw [NumShift.shift_one_num(a), eval_const_language, num_one, PRA.eval_left]
  · pintro a b
    ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
      quotedProjection Primrec.Code.left (numCode a) ${num 1} (numCode a),
      numCode b)))
    · prw [eval_const_language, num_one, PRA.eval_left]
    · ptrans quotedProjection Primrec.Code.left (numCode a) (shiftZeroCode (numCode b)) (numCode
        a)
      · pexact left_second_shifted(a, numCode b)
      · prw [shift_num(b), eval_const_language, num_one, PRA.eval_left]

def leftProofProgram (w₀ p : Nat) : Nat :=
  projectionProofProgram Primrec.Code.left
    (axiomProgram Primrec.Code.left (projectionBody Primrec.Code.left 1)
      w₀) p

theorem provesEval_left (τ w₀ r₀ p : Nat) :
    CheckedProof τ (Formula.all (Formula.all (projectionBody Primrec.Code.left 1))) w₀ r₀ →
    (PRA ⊢ recognizesCongruence Primrec.Code.left →
      provesPair τ p → provesEval τ Primrec.Code.left (leftProofProgram w₀ p)) := by
  intro h₀
  rw [leftProofProgram]
  pintro recognized paired
  papply (provesEval_projection τ Primrec.Code.left (axiomProgram Primrec.Code.left
    (projectionBody Primrec.Code.left 1) w₀) p)[recognized]
  · papply (isProofOf_projection_axiom τ Primrec.Code.left (projectionBody Primrec.Code.left 1)
      w₀)[left_substitutions]
    pexact proofOf_all τ (Formula.all (projectionBody Primrec.Code.left 1)) w₀ r₀ h₀
  · pexact paired

fol_theorem right_substitutions : PRA ⊢
    projectionSubstitutions Primrec.Code.right (projectionBody Primrec.Code.right 0) := by
  pconstructor
  · pintro a
    have formulaCode := quoted_forall_body_value Primrec.Code.right 0
    rw [var_zero_language] at formulaCode
    ptrans (eval Formula.instantiate.code)(pair(${num language}, pair((eval Formula.all.code)(
      quotedProjection Primrec.Code.right ${num 5} ${num 1} ${num 1}), numCode a)))
    · prw [eval_const_language, formulaCode]
    · ptrans (eval Formula.all.code)((quotedProjection Primrec.Code.right (NumShift.shiftOneCode
        (numCode a)) ${num 1} ${num 1}))
      · pexact right_first_shifted(numCode a)
      · prw [NumShift.shift_one_num(a), eval_const_language, num_one, PRA.eval_right]
  · pintro a b
    ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
      quotedProjection Primrec.Code.right (numCode a) ${num 1} ${num 1},
      numCode b)))
    · prw [eval_const_language, num_one, PRA.eval_right]
    · ptrans (quotedProjection Primrec.Code.right (numCode a) (shiftZeroCode (numCode b))
        (shiftZeroCode (numCode b)))
      · pexact right_second_shifted(a, numCode b)
      · prw [shift_num(b), eval_const_language, num_one, PRA.eval_right]

def rightProofProgram (w₁ p : Nat) : Nat :=
  projectionProofProgram Primrec.Code.right
    (axiomProgram Primrec.Code.right (projectionBody Primrec.Code.right 0)
      w₁) p

theorem provesEval_right (τ w₁ r₁ p : Nat) :
    CheckedProof τ (Formula.all (Formula.all (projectionBody Primrec.Code.right 0))) w₁ r₁ →
    (PRA ⊢ recognizesCongruence Primrec.Code.right →
      provesPair τ p → provesEval τ Primrec.Code.right (rightProofProgram w₁ p)) := by
  intro h₁
  rw [rightProofProgram]
  pintro recognized paired
  papply (provesEval_projection τ Primrec.Code.right (axiomProgram Primrec.Code.right
    (projectionBody Primrec.Code.right 0) w₁) p)[recognized]
  · papply (isProofOf_projection_axiom τ Primrec.Code.right (projectionBody Primrec.Code.right 0)
      w₁)[right_substitutions]
    pexact proofOf_all τ (Formula.all (projectionBody Primrec.Code.right 0)) w₁ r₁ h₁
  · pexact paired

fol_theorem projection_congruence (e : Nat) : PRA ⊢ recognizesCongruence e := by
  pexact EqualityRules.program_congruence_axiom(${num e})

theorem provesEval_left_from_pair (τ w₀ r₀ p : Nat) :
    CheckedProof τ (Formula.all (Formula.all (projectionBody Primrec.Code.left 1))) w₀ r₀ →
    (PRA ⊢ provesPair τ p →
      provesEval τ Primrec.Code.left (leftProofProgram w₀ p)) := by
  intro h₀
  pexact (provesEval_left τ w₀ r₀ p h₀)[(projection_congruence Primrec.Code.left)]

theorem provesEval_right_from_pair (τ w₁ r₁ p : Nat) :
    CheckedProof τ (Formula.all (Formula.all (projectionBody Primrec.Code.right 0))) w₁ r₁ →
    (PRA ⊢ provesPair τ p →
      provesEval τ Primrec.Code.right (rightProofProgram w₁ p)) := by
  intro h₁
  pexact (provesEval_right τ w₁ r₁ p h₁)[(projection_congruence Primrec.Code.right)]

end EquationCompleteness.Projection

namespace EquationCompleteness

theorem left_pair_exists (τ w r p : Nat) :
    CheckedProof τ
      (Formula.all (Formula.all (Projection.projectionBody Primrec.Code.left 1))) w r →
    (PRA ⊢ provesPair τ p) → ∃ c, EquationProofPair τ Primrec.Code.left c := by
  intro check paired
  have proof := Provable.mp language isAxiomOf _ _
    (Projection.provesEval_left_from_pair τ w r p check) paired
  rcases proof with ⟨q, valid⟩
  exact ⟨pair (Projection.leftProofProgram w p) q,
    equationProofPair_pair τ Primrec.Code.left _ q valid⟩

theorem right_pair_exists (τ w r p : Nat) :
    CheckedProof τ
      (Formula.all (Formula.all (Projection.projectionBody Primrec.Code.right 0))) w r →
    (PRA ⊢ provesPair τ p) → ∃ c, EquationProofPair τ Primrec.Code.right c := by
  intro check paired
  have proof := Provable.mp language isAxiomOf _ _
    (Projection.provesEval_right_from_pair τ w r p check) paired
  rcases proof with ⟨q, valid⟩
  exact ⟨pair (Projection.rightProofProgram w p) q,
    equationProofPair_pair τ Primrec.Code.right _ q valid⟩

end EquationCompleteness

/-! ### Pairing two programs -/

namespace EquationCompleteness.Pairing

open NumShift Composition Projection

fol_def pairEquation over PRA : term → term → term → term → term := fun e f g t =>
  equalityCode (applicationCode e t) (Pair.pairTermCode (applicationCode f t) (applicationCode g
      t))

fol_def quotedEquation over PRA : term → term → term → term → term := fun e f g t =>
  Pair.equalCode (FOL.PRA.evalApplication e t) (quotedPairCode (FOL.PRA.evalApplication f t)
      (FOL.PRA.evalApplication g t))

fol_def pairEquationAt over PRA : term → term → term → term → term := fun e f g t =>
  Pair.equalCode (FOL.PRA.evalApplication e t) (Pair.pairCode (FOL.PRA.evalApplication f t)
      (FOL.PRA.evalApplication g t))

fol_def body over PRA (f g : Nat) : formula of 1 := fun x =>
  (eval (Primrec.Code.pair f g))(x) = pair((eval f)(x), (eval g)(x))

fol_theorem pair_universal (f g : Nat) : PRA ⊢ ∀ x,
    (eval (Primrec.Code.pair f g))(x) = pair((eval f)(x), (eval g)(x)) := by
  pexact PRA.eval_pair f g

theorem quoted_body_value (f g : Nat) :
    (PRA ⊢ quotedEquation ${num (Primrec.Code.pair f g)} ${num f} ${num g} ${num 1} =
      ${num (body f g)}) := by
  let t := Term.var language 0
  let c := Primrec.Code.pair f g
  let u := Term.app language (Language.functionFamilyMember language 0 c) t
  let l := Term.app language (Language.functionFamilyMember language 0 f) t
  let r := Term.app language (Language.functionFamilyMember language 0 g) t
  let v := Term.app language 1 (pair l r)
  have variableCode : (PRA ⊢ ${num 1} = ${num t}) :=
    Evaluation.symm _ _ (num_eq_of_eq t 1 var_zero_language)
  have rightValue : (PRA ⊢ (quotedPairCode (FOL.PRA.evalApplication ${num f} ${num t})
      (FOL.PRA.evalApplication ${num g} ${num t})) = ${num v}) := by
    ptrans Pair.pairCode ${num l} ${num r}
    · prw [num_one, Composition.application_value f t, Composition.application_value g t]
    · pexact Pair.pair_value l r
  ptrans Pair.equalCode ${num u} ${num v}
  · prw [variableCode, Composition.application_value c t, rightValue]
  · have code : body f g = Formula.equal language u v := rfl
    rw [code]
    pexact Pair.equal_value u v

fol_theorem quoted_substitution : PRA ⊢ ∀ c f g t,
    (eval Formula.instantiate.code)(pair(${num language}, pair(quotedEquation c f g ${num 1},
      t))) = quotedEquation c f g (shiftZeroCode t) := by
  pintro c f g t
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(pairEquationAt c f g (1), t)))
  · prw [num_one]
  · ptrans pairEquationAt c f g (shiftZeroCode t)
    · papply Substitution.instantiate_pair_equation_inner(${num language}, c, f, g, t)
      pexact Evaluation.symm _ _ eval_language_code
    · prw [num_one]

fol_theorem pair_substitution_at_num (f g : Nat) : PRA ⊢ ∀ x,
    (eval Formula.instantiate.code)(pair(syntaxLanguage(),
      pair(${num (body f g)}, numCode x))) =
    pairEquation ${num (Primrec.Code.pair f g)} ${num f} ${num g} (numCode x) := by
  pintro x
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
    quotedEquation ${num (Primrec.Code.pair f g)} ${num f} ${num g} ${num 1}, numCode x)))
  · prw [eval_const_language, quoted_body_value f g]
  · ptrans quotedEquation ${num (Primrec.Code.pair f g)} ${num f} ${num g} (shiftZeroCode (numCode
      x))
    · pexact quoted_substitution(
        ${num (Primrec.Code.pair f g)}, ${num f}, ${num g}, numCode x)
    · prw [shift_num(x), eval_const_language, num_one]

def axiomLeftProgram (f g : Nat) : Nat := appProgram (Primrec.Code.pair f g) num.code

def axiomRightProgram (f g : Nat) : Nat :=
  pairTermProgram (appProgram f num.code) (appProgram g num.code)

def axiomInstanceProgram (w₀ f g : Nat) : Nat :=
  instanceProofProgram num.code (equationProgram (axiomLeftProgram f g) (axiomRightProgram f g))
    (body f g) w₀

fol_def leftAt over PRA (f g : Nat) : term → term := fun x =>
  applicationCode ${num (Primrec.Code.pair f g)} (numCode x)

fol_def middleAt over PRA (f g : Nat) : term → term := fun x =>
  Pair.pairTermCode (applicationCode ${num f} (numCode x)) (applicationCode ${num g} (numCode x))

fol_def pairAt over PRA (f g : Nat) : term → term := fun x =>
  Pair.pairTermCode (numCode ((eval f)(x))) (numCode ((eval g)(x)))

fol_def outputAt over PRA (f g : Nat) : term → term := fun x =>
  numCode (pair((eval f)(x), (eval g)(x)))

fol_def axiomInstanceAt over PRA (w₀ f g : Nat) : term → term := fun x =>
  instanceProofAt (body f g) w₀ (NumShift.numCode x) (pairEquation ${num
    (Primrec.Code.pair f
      g)} ${num f} ${num g} (numCode x))

fol_theorem axiom_left_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (axiomLeftProgram f g))(x) = leftAt f g x := by
  rw [axiomLeftProgram]
  pintro x
  prw [app_program_value (Primrec.Code.pair f g) num.code]

fol_theorem axiom_right_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (axiomRightProgram f g))(x) = middleAt f g x := by
  rw [axiomRightProgram]
  pintro x
  prw [pair_term_program_value (appProgram f num.code) (appProgram g num.code),
    app_program_value f num.code, app_program_value g num.code]

fol_theorem axiom_instance_value (w₀ f g : Nat) : PRA ⊢ ∀ x,
    (eval (axiomInstanceProgram w₀ f g))(x) = axiomInstanceAt w₀ f g x := by
  rw [axiomInstanceProgram]
  pintro x
  prw [instance_program num.code (equationProgram (axiomLeftProgram f g) (axiomRightProgram f g))
    (body f g)
      w₀, equation_program_value (axiomLeftProgram f g)
      (axiomRightProgram f g), axiom_left_value f g, axiom_right_value f g]

theorem axiom_instance_accepted (τ w₀ r₀ f g : Nat) :
    CheckedProof τ (Formula.all (body f g)) w₀ r₀ →
    (PRA ⊢ ∀ x,
      proofOf language τ (equalityCode (leftAt f g x) (middleAt f g x))
        (axiomInstanceAt w₀ f g x)) := by
  intro h₀
  pintro x
  papply (praProofOf_equal_app_of_instantiate language τ)(${num (body f g)},
    evalSymbolAtLanguage ${num (Primrec.Code.pair f g)}, numCode x,
    middleAt f g x, ${num w₀})[(pair_substitution_at_num f g)(x),
    (proofOf_all τ (body f g) w₀ r₀ h₀)]

fol_def pairCongruenceProof over PRA : term → term → term → term → term → term → term :=
  fun a b c d p q =>
  (eval EqualityRules.applyTwo.code)(pair((eval LogicalAxiom.functionCongruence.code)(pair(1,
    pair((eval pair.code)(pair(a, b)), (eval pair.code)(pair(c, d))))),
      pair(equalityCode a c,
    pair(equalityCode b d,
      pair(equalityCode (Pair.pairTermCode a b) (Pair.pairTermCode c d), pair(p, q))))))

fol_theorem pair_congruence_accepted (τ : Nat) : PRA ⊢ ∀ a b c d p q,
    proofOf language τ (equalityCode a c) p → proofOf language τ (equalityCode b d) q →
    proofOf language τ (equalityCode (Pair.pairTermCode a b) (Pair.pairTermCode c d))
      (pairCongruenceProof a b c d p q) := by
  pintro a b c d p q lhs rhs
  papply (EqualityRules.applyTwo_accepted language τ)((eval
    LogicalAxiom.functionCongruence.code)(pair(1, pair((eval pair.code)(pair(a, b)),
    (eval pair.code)(pair(c, d))))),
    equalityCode a c,
    equalityCode b d,
    equalityCode (Pair.pairTermCode a b) (Pair.pairTermCode c d), p, q)[
    EqualityRules.pair_congruence_axiom(a, b, c, d), lhs, rhs]

def pairCongruenceProgram (a b c d p q : Nat) : Nat :=
  twoProgram (ternaryProgram LogicalAxiom.functionCongruence.code (Primrec.Code.const 1)
    (binaryProgram pair.code a b) (binaryProgram pair.code c d)) (equationProgram a c)
    (equationProgram b d)
    (equationProgram (pairTermProgram a b) (pairTermProgram c d)) p q

fol_theorem pair_congruence_program_value (a b c d p q : Nat) : PRA ⊢ ∀ x,
    (eval (pairCongruenceProgram a b c d p q))(x) =
      pairCongruenceProof ((eval a)(x)) ((eval b)(x)) ((eval c)(x)) ((eval d)(x)) ((eval p)(x))
          ((eval q)(x)) := by
  rw [pairCongruenceProgram]
  pintro x
  prw [two_program_value (ternaryProgram LogicalAxiom.functionCongruence.code (Primrec.Code.const 1)
    (binaryProgram pair.code a b) (binaryProgram pair.code c d)) (equationProgram a c)
    (equationProgram b d)
      (equationProgram (pairTermProgram a b) (pairTermProgram c d)) p q,
    equation_program_value a c, equation_program_value b d,
    equation_program_value (pairTermProgram a b) (pairTermProgram c d),
    pair_term_program_value a b, pair_term_program_value c d,
    ternary_program_value LogicalAxiom.functionCongruence.code (Primrec.Code.const 1) (binaryProgram
      pair.code a b) (binaryProgram pair.code c d), constant_value 1, num_one,
      binary_program_value pair.code a b, binary_program_value pair.code c d]

def childPairProgram (f g : Nat) : Nat := pairTermProgram (numAtProgram f) (numAtProgram g)

def outputProgram (f g : Nat) : Nat := numAtProgram (Primrec.Code.pair f g)

def childCongruenceProgram (f g qf qg : Nat) : Nat :=
  pairCongruenceProgram (appProgram f num.code) (appProgram g num.code)
    (numAtProgram f) (numAtProgram g) qf qg

def pairWitnessProgram (f g p : Nat) : Nat := Primrec.Code.comp p (Primrec.Code.pair f g)

def tailProgram (f g qf qg p : Nat) : Nat :=
  transitivityProgram (axiomRightProgram f g) (childPairProgram f g) (outputProgram f g)
    (childCongruenceProgram f g qf qg) (pairWitnessProgram f g p)

def pairProofProgram (w₀ f g qf qg p : Nat) : Nat :=
  transitivityProgram (axiomLeftProgram f g) (axiomRightProgram f g) (outputProgram f g)
    (axiomInstanceProgram w₀ f g) (tailProgram f g qf qg p)

fol_def childProofAt over PRA (f g qf qg : Nat) : term → term := fun x =>
  pairCongruenceProof (applicationCode ${num f} (numCode x)) (applicationCode ${num g} (numCode x))
      (numCode ((eval f)(x))) (numCode ((eval g)(x))) ((eval qf)(x)) ((eval qg)(x))

fol_def tailAt over PRA (f g qf qg p : Nat) : term → term := fun x =>
  transitivityProof (middleAt f g x) (pairAt f g x) (outputAt f g x) (childProofAt f g qf qg x)
      ((eval p)(pair((eval f)(x), (eval g)(x))))

fol_def pairProofAt over PRA (w₀ f g qf qg p : Nat) : term → term := fun x =>
  transitivityProof (leftAt f g x) (middleAt f g x) (outputAt f g x) (axiomInstanceAt w₀ f g x)
      (tailAt f g qf qg p x)

fol_theorem child_pair_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (childPairProgram f g))(x) = pairAt f g x := by
  rw [childPairProgram]
  pintro x
  prw [pair_term_program_value (numAtProgram f) (numAtProgram g),
    num_at_program_value f, num_at_program_value g]

fol_theorem output_value (f g : Nat) : PRA ⊢ ∀ x,
    (eval (outputProgram f g))(x) = outputAt f g x := by
  rw [outputProgram]
  pintro x
  prw [num_at_program_value (Primrec.Code.pair f g), PRA.eval_pair f g]

fol_theorem child_congruence_value (f g qf qg : Nat) : PRA ⊢ ∀ x,
    (eval (childCongruenceProgram f g qf qg))(x) =
      childProofAt f g qf qg x := by
  rw [childCongruenceProgram]
  pintro x
  prw [pair_congruence_program_value (appProgram f num.code) (appProgram g num.code)
      (numAtProgram f)
      (numAtProgram g) qf qg, app_program_value f num.code, app_program_value g
      num.code, num_at_program_value f, num_at_program_value g]

fol_theorem pair_witness_value (f g p : Nat) : PRA ⊢ ∀ x,
    (eval (pairWitnessProgram f g p))(x) = (eval p)(pair((eval f)(x), (eval g)(x))) := by
  rw [pairWitnessProgram]
  pexact eval_comp_pair p f g

fol_theorem tail_value (f g qf qg p : Nat) : PRA ⊢ ∀ x,
    (eval (tailProgram f g qf qg p))(x) =
      tailAt f g qf qg p x := by
  rw [tailProgram]
  pintro x
  prw [transitivity_program_value (axiomRightProgram f g) (childPairProgram f g)
      (outputProgram f g) (childCongruenceProgram f g qf qg)
      (pairWitnessProgram f g p), axiom_right_value f g, child_pair_value f g, output_value f
      g, child_congruence_value f g qf qg, pair_witness_value f g p]

fol_theorem pair_proof_program_value (w₀ f g qf qg p : Nat) : PRA ⊢ ∀ x,
    (eval (pairProofProgram w₀ f g qf qg p))(x) =
      pairProofAt w₀ f g qf qg p x := by
  rw [pairProofProgram]
  pintro x
  prw [transitivity_program_value (axiomLeftProgram f g) (axiomRightProgram f g)
      (outputProgram f g) (axiomInstanceProgram w₀ f g)
      (tailProgram f g qf qg p), axiom_left_value f g, axiom_right_value f g, output_value f
      g, axiom_instance_value w₀ f g, tail_value f g qf qg p]

theorem provesEval_pair (τ w₀ r₀ p f g qf qg : Nat) :
    CheckedProof τ (Formula.all (body f g)) w₀ r₀ →
    (PRA ⊢ provesPair τ p →
      provesEval τ f qf → provesEval τ g qg →
      provesEval τ (Primrec.Code.pair f g) (pairProofProgram w₀ f g qf qg p)) := by
  intro h₀
  pintro paired hf hg x
  papply (equationProofOf_of_eq τ (Primrec.Code.pair f g))(x, (eval (Primrec.Code.pair f g))(x),
    (eval (pairProofProgram w₀ f g qf qg p))(x), x, pair((eval f)(x), (eval g)(x)),
    pairProofAt w₀ f g qf qg p x)[rfl, (PRA.eval_pair f g)(x),
    (pair_proof_program_value w₀ f g qf qg p)(x)]
  papply (transitivity_rule τ)(leftAt f g x, middleAt f g x, outputAt f g x,
    axiomInstanceAt w₀ f g x,
    tailAt f g qf qg p x)[(axiom_instance_accepted τ w₀ r₀ f g h₀)(x)]
  papply (transitivity_rule τ)(middleAt f g x, pairAt f g x, outputAt f g x,
    childProofAt f g qf qg x, (eval p)(pair((eval f)(x), (eval g)(x))))
  · pexact (pair_congruence_accepted τ)(applicationCode ${num f} (numCode x),
      applicationCode ${num g} (numCode x), numCode ((eval f)(x)),
      numCode ((eval g)(x)), (eval qf)(x), (eval qg)(x))[hf(x), hg(x)]
  · pexact paired((eval f)(x), (eval g)(x))

end EquationCompleteness.Pairing

namespace EquationCompleteness

theorem pair_pair_exists (τ : Nat) : ∀ p d w r f g a b,
    IsProofOf language isAxiomOf (provesPair τ p) d →
    CheckedProof τ (Formula.all (Pairing.body f g)) w r →
    EquationProofPair τ f a → EquationProofPair τ g b →
    ∃ c, EquationProofPair τ (Primrec.Code.pair f g) c := by
  intro p d w r f g a b paired check ha hb
  let k := Pairing.pairProofProgram w f g (unpairLeft a) (unpairLeft b) p
  have branch := Pairing.provesEval_pair τ w r p f g (unpairLeft a) (unpairLeft b) check
  have withPair := Provable.mp language isAxiomOf _ _ branch ⟨d, paired⟩
  have withLeft := Provable.mp language isAxiomOf _ _ withPair ⟨unpairRight a, ha⟩
  rcases Provable.mp language isAxiomOf _ _ withLeft ⟨unpairRight b, hb⟩ with ⟨q, hq⟩
  exact ⟨_root_.pair k q, equationProofPair_pair τ (Primrec.Code.pair f g) k q hq⟩

end EquationCompleteness

/-! ### Primitive recursion

The proof program uses induction on the recursion counter.
-/

namespace EquationCompleteness.Recursion

open NumShift Composition Projection

def baseProofProgram (f qf make : Nat) : Nat :=
  Primrec.Code.comp make (Primrec.Code.pair Primrec.Code.id (Primrec.Code.pair f qf))

def stepIndexProgram : Nat := Primrec.Code.comp Primrec.Code.left Primrec.Code.right

def stepPreviousProofProgram : Nat := Primrec.Code.comp Primrec.Code.right Primrec.Code.right

def stepValueProgram (f g : Nat) : Nat :=
  Primrec.Code.comp (Primrec.Code.rec f g) (Primrec.Code.pair Primrec.Code.left stepIndexProgram)

def stepChildInputProgram (f g : Nat) : Nat :=
  Primrec.Code.pair Primrec.Code.left (Primrec.Code.pair stepIndexProgram (stepValueProgram f g))

def stepResultsProgram (f g qg : Nat) : Nat :=
  Primrec.Code.pair (Primrec.Code.comp g (stepChildInputProgram f g))
    (Primrec.Code.pair stepPreviousProofProgram (Primrec.Code.comp qg (stepChildInputProgram f g)))

def stepProofProgram (f g qg make : Nat) : Nat :=
  Primrec.Code.comp make (Primrec.Code.pair Primrec.Code.left (Primrec.Code.pair stepIndexProgram
    (Primrec.Code.pair (stepValueProgram f g) (stepResultsProgram f g qg))))

fol_def previousValue over PRA (f g : Nat) : term → term → term := fun x n =>
  (eval (Primrec.Code.rec f g))(pair(x, n))

fol_def stepArgument over PRA (f g : Nat) : term → term → term := fun x n =>
  pair(x, pair(n, previousValue f g x n))

fol_theorem base_proof_program_value (f qf make : Nat) : PRA ⊢ ∀ x,
    (eval (baseProofProgram f qf make))(x) =
      (eval make)(pair(x, pair((eval f)(x), (eval qf)(x)))) := by
  rw [baseProofProgram]
  pintro x
  prw [eval_comp_pair make Primrec.Code.id (Primrec.Code.pair f qf),
    FOL.PRA.eval_id, PRA.eval_pair f qf]

fol_theorem step_tail_value (e : Nat) : PRA ⊢ ∀ x n p,
    (eval (Primrec.Code.comp e Primrec.Code.right))(pair(x, pair(n, p))) =
      (eval e)(pair(n, p)) := by
  pintro x n p
  ptrans (eval e)((eval Primrec.Code.right)(pair(x, pair(n, p))))
  · pexact (PRA.eval_comp e Primrec.Code.right)(pair(x, pair(n, p)))
  · pcongr
    pexact PRA.eval_right(x, pair(n, p))

fol_theorem step_index_value : PRA ⊢ ∀ x n p, (eval stepIndexProgram)(pair(x, pair(n, p))) = n := by
  rw [stepIndexProgram]
  pintro x n p
  ptrans (eval Primrec.Code.left)(pair(n, p))
  · pexact (step_tail_value Primrec.Code.left)(x, n, p)
  · pexact PRA.eval_left(n, p)

fol_theorem step_previous_proof_value : PRA ⊢ ∀ x n p,
    (eval stepPreviousProofProgram)(pair(x, pair(n, p))) = p := by
  rw [stepPreviousProofProgram]
  pintro x n p
  ptrans (eval Primrec.Code.right)(pair(n, p))
  · pexact (step_tail_value Primrec.Code.right)(x, n, p)
  · pexact PRA.eval_right(n, p)

fol_theorem step_value (f g : Nat) : PRA ⊢ ∀ x n p,
    (eval (stepValueProgram f g))(pair(x, pair(n, p))) = previousValue f g x n := by
  rw [stepValueProgram]
  pintro x n p
  prw [eval_comp_pair (Primrec.Code.rec f g) Primrec.Code.left stepIndexProgram,
    PRA.eval_left, step_index_value]

fol_theorem step_child_input_value (f g : Nat) : PRA ⊢ ∀ x n p,
    (eval (stepChildInputProgram f g))(pair(x, pair(n, p))) =
      stepArgument f g x n := by
  rw [stepChildInputProgram]
  pintro x n p
  prw [PRA.eval_pair Primrec.Code.left (Primrec.Code.pair stepIndexProgram (stepValueProgram f g)),
    PRA.eval_pair stepIndexProgram (stepValueProgram f g), PRA.eval_left, step_index_value,
    step_value f g]

fol_theorem step_child_value (f g e : Nat) : PRA ⊢ ∀ x n p,
    (eval (Primrec.Code.comp e (stepChildInputProgram f g)))(pair(x, pair(n, p))) =
      (eval e)(stepArgument f g x n) := by
  pintro x n p
  ptrans (eval e)((eval (stepChildInputProgram f g))(pair(x, pair(n, p))))
  · pexact (PRA.eval_comp e (stepChildInputProgram f g))(pair(x, pair(n, p)))
  · pcongr
    pexact (step_child_input_value f g)(x, n, p)

fol_theorem step_results_value (f g qg : Nat) : PRA ⊢ ∀ x n p,
    (eval (stepResultsProgram f g qg))(pair(x, pair(n, p))) =
      pair((eval g)(stepArgument f g x n),
        pair(p, (eval qg)(stepArgument f g x n))) := by
  let gv := Primrec.Code.comp g (stepChildInputProgram f g)
  let bp := Primrec.Code.comp qg (stepChildInputProgram f g)
  rw [stepResultsProgram]
  pintro x n p
  prw [PRA.eval_pair gv (Primrec.Code.pair stepPreviousProofProgram bp),
    PRA.eval_pair stepPreviousProofProgram bp, step_child_value f g g, step_child_value f g qg,
    step_previous_proof_value]

fol_theorem step_proof_program_value (f g qg make : Nat) : PRA ⊢ ∀ x n p,
    (eval (stepProofProgram f g qg make))(pair(x, pair(n, p))) =
      (eval make)(pair(x, pair(n, pair(previousValue f g x n,
        pair((eval g)(stepArgument f g x n),
          pair(p, (eval qg)(stepArgument f g x n))))))) := by
  let rest := Primrec.Code.pair (stepValueProgram f g) (stepResultsProgram f g qg)
  have code : stepProofProgram f g qg make =
    Primrec.Code.comp make (Primrec.Code.pair Primrec.Code.left
      (Primrec.Code.pair stepIndexProgram rest)) :=
    rfl
  rw [code]
  pintro x n p
  prw [eval_comp_pair make Primrec.Code.left (Primrec.Code.pair stepIndexProgram rest),
    PRA.eval_pair stepIndexProgram rest,
    PRA.eval_pair (stepValueProgram f g) (stepResultsProgram f g qg),
    PRA.eval_left, step_index_value, step_value f g, step_results_value f g qg]

fol_theorem provesEval_recursion (τ f g qf qg zeroProof succProof : Nat) : PRA ⊢
    provesEval τ f qf →
    provesEval τ g qg →
    (∀ x y a, equationProofOf τ f x y a →
      equationProofOf τ (Primrec.Code.rec f g) pair(x, 0) y
        (eval zeroProof)(pair(x, pair(y, a)))) →
    (∀ x n u y a b, equationProofOf τ (Primrec.Code.rec f g) pair(x, n) u a →
      equationProofOf τ g pair(x, pair(n, u)) y b →
      equationProofOf τ (Primrec.Code.rec f g) pair(x, succ(n)) y
        (eval succProof)(pair(x, pair(n, pair(u, pair(y, pair(a, b))))))) →
    (provesEval τ ${Primrec.Code.rec f g} ${Primrec.Code.rec (baseProofProgram f qf zeroProof)
    (stepProofProgram f g qg succProof)}) := by
  pintro qfCorrect qgCorrect onZero onSucc
  papply (provesEval_rec_of_rules τ f g qf qg (baseProofProgram f qf zeroProof)
      (stepProofProgram f g qg succProof))[qfCorrect, qgCorrect]
  · pintro x child
    papply (equationProofOf_of_eq τ (Primrec.Code.rec f g))(pair(x, 0), (eval f)(x),
      (eval (baseProofProgram f qf zeroProof))(x), pair(x, 0), (eval f)(x),
      (eval zeroProof)(pair(x, pair((eval f)(x), (eval qf)(x)))))[rfl, rfl,
      (base_proof_program_value f qf zeroProof)(x)]
    pexact onZero(x, (eval f)(x), (eval qf)(x))[child]
  · pintro x n p prev child
    papply (equationProofOf_of_eq τ (Primrec.Code.rec f g))(pair(x, succ(n)),
      (eval g)(stepArgument f g x n),
      (eval (stepProofProgram f g qg succProof))(pair(x, pair(n, p))), pair(x, succ(n)),
      (eval g)(stepArgument f g x n),
      (eval succProof)(pair(x, pair(n, pair(previousValue f g x n,
        pair((eval g)(stepArgument f g x n),
          pair(p, (eval qg)(stepArgument f g x n))))))))[rfl, rfl,
      (step_proof_program_value f g qg succProof)(x, n, p)]
    pexact onSucc(x, n, previousValue f g x n, (eval g)(stepArgument f g x n), p,
      (eval qg)(stepArgument f g x n))[prev, child]

/-! #### The base case -/

fol_def zeroBody over PRA (f g : Nat) : formula of 1 := fun x =>
  (eval (Primrec.Code.rec f g))(pair(x, 0)) = (eval f)(x)

fol_def baseEquationCode over PRA : term → term → term → term := fun c f t =>
  Pair.equalCode (evalApplication c (Pair.pairCode t 0)) (evalApplication f t)

fol_def zeroEquation over PRA : term → term → term → term := fun c f t =>
 equalityCode (applicationCode c (Pair.pairCode t 0)) (applicationCode f t)

theorem pair_code_value (t u : Nat) :
    (PRA ⊢ Pair.pairCode ${num t} ${num u} =
      ${num (Term.app language 1 (pair t u))}) :=
  Pair.pair_value t u

theorem zero_body_value (f g : Nat) :
    (PRA ⊢ baseEquationCode ${num (Primrec.Code.rec f g)} ${num f} ${num 1} =
      ${num (zeroBody f g)}) := by
  let v := Term.var language 0
  let paired := Term.app language 1 (pair v (Term.const language 0))
  let lhs := Term.app language (Language.functionFamilyMember language 0
    (Primrec.Code.rec f g)) paired
  let rhs := Term.app language (Language.functionFamilyMember language 0 f) v
  have varEq : (PRA ⊢ ${num 1} = ${num v}) :=
    Evaluation.symm _ _ (num_eq_of_eq v 1 var_zero_language)
  have inputEq := pair_code_value v (Term.const language 0)
  have zeroCode : num (Term.const language 0) = num 0 := eq_congr
    (fun n => num n) const_zero_language
  rw [zeroCode, num_zero] at inputEq
  have pairCongr : (PRA ⊢ Pair.pairCode (num 1) 0 = Pair.pairCode (num v) 0) := by
    prw [varEq]
  have pairEq := Evaluation.trans _ _ _ pairCongr inputEq
  let c := Primrec.Code.rec f g
  have left := Evaluation.trans _ _ _ (evalApplication_congr c _ _ pairEq)
    (application_value c paired)
  have right := Evaluation.trans _ _ _ (evalApplication_congr f _ _ varEq) (application_value f v)
  have terms := Evaluation.congr_pair _ _ _ _ left right
  have inputs := Evaluation.congr_pair _ _ _ _ (Evaluation.refl (num language)) terms
  have computed := Evaluation.congr_eval Formula.equal.code _ _ inputs
  have code : Formula.equal language lhs rhs = zeroBody f g := by
    have zero : Term.const language 0 = Term.const language language.zero := rfl
    rw [zero]
    rfl
  have result := Evaluation.trans _ _ _ computed (equality_value lhs rhs)
  let source := baseEquationCode (num c) (num f) (num 1)
  exact eq_subst (fun q => (PRA ⊢ ${source} = num q)) code result

fol_theorem zero_substitution_at_num (f g : Nat) : PRA ⊢ ∀ x,
    (eval Formula.instantiate.code)(pair(syntaxLanguage(),
      pair(${num (zeroBody f g)}, numCode x))) =
    zeroEquation ${num (Primrec.Code.rec f g)} ${num f} (numCode x) := by
  pintro x
  ptrans (eval Formula.instantiate.code)(pair(${num language},
    pair(baseEquationCode ${num (Primrec.Code.rec f g)} ${num f} ${num 1},
      numCode x)))
  · prw [eval_const_language, zero_body_value f g]
  · ptrans baseEquationCode ${num (Primrec.Code.rec f g)} ${num f} (shiftZeroCode (numCode x))
    · ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
          baseEquationCode ${num (Primrec.Code.rec f g)} ${num f} (1), numCode x)))
      · prw [num_one]
      · pexact Substitution.instantiate_rec_zero_equation_inner(${num language},
          ${num (Primrec.Code.rec f g)}, ${num f}, numCode x)[eq_symm[eval_language_code]]
    · prw [shift_num(x), eval_const_language]

theorem instance_proof_accepted (L : Nat) (T : Nat → Nat → Nat) : ∀ A t B p,
    Formula.instantiate L A t = B →
    IsProofOf L T (Formula.all A) p →
    IsProofOf L T B (Proof.mp B (Proof.axiom (Formula.imp (Formula.all A) B)
      (LogicalAxiom.instantiation A t)) p) := by
  intro A t B p step universal
  rw [← step]
  exact isProofOf_instantiate L T A t p universal

derive_fol_pra (public := true) instance_proof_accepted as isProofOf_instance

fol_theorem zero_universal (f g : Nat) : PRA ⊢ ∀ x,
    (eval (Primrec.Code.rec f g))(pair(x, 0)) = (eval f)(x) := by
  pexact PRA.eval_rec_zero f g

fol_def zeroInstanceProof over PRA (w₀ f g : Nat) : term → term := fun x =>
  EquationCompleteness.instanceProofAt (zeroBody f g) w₀ (NumShift.numCode
    x) (zeroEquation
      ${num (Primrec.Code.rec f g)} ${num f} (numCode x))

theorem zero_instance_accepted (τ w₀ r₀ f g : Nat) :
    CheckedProof τ (Formula.all (zeroBody f g)) w₀ r₀ →
    (PRA ⊢ ∀ x,
      (proofOf language τ (zeroEquation ${num (Primrec.Code.rec f g)} ${num f} (numCode x))
      (zeroInstanceProof w₀ f g x))) := by
  intro h₀
  pintro x
  papply (isProofOf_instance language τ)(${num (zeroBody f g)}, numCode x,
    zeroEquation ${num (Primrec.Code.rec f g)} ${num f} (numCode x),
    ${num w₀})
  · pexact (zero_substitution_at_num f g)(x)
  · pexact proofOf_all τ (zeroBody f g) w₀ r₀ h₀

fol_theorem equationProofOf_conclusion_eq (τ : Nat) : PRA ⊢
    ∀ A B p, A = B → proofOf language τ B p → proofOf language τ A p := by
  pintro A B p same h
  psubst same
  pexact h

theorem lifted_input_accepted (τ e p : Nat) :
    (PRA ⊢ ∀ x n, provesPair τ p →
      proofOf language τ (equalityCode (applicationCode ${num e} (numCode (pair(x, n))))
        (applicationCode ${num e} (pairTermNumAt x n)))
        (liftedPairAt e p x n)) := by
  pintro x n pairing
  pexact (congruence_accepted τ e)[Projection.projection_congruence e](numCode (pair(x, n)),
    pairTermNumAt x n, reversePairAt p x n)[(reverse_accepted τ)(..)[pairing(x, n)]]

def basePairProgram : Nat := Primrec.Code.pair Primrec.Code.left Primrec.Code.zero

def baseArgumentProgram : Nat := pairTermProgram (numAtProgram Primrec.Code.left) Primrec.Code.zero

def zeroLeftProgram (f g : Nat) : Nat := appProgram (Primrec.Code.rec f g) baseArgumentProgram

def zeroRightProgram (f : Nat) : Nat := appProgram f (numAtProgram Primrec.Code.left)

def zeroAxiomProgram (w₀ f g : Nat) : Nat :=
  instanceProofProgram (numAtProgram Primrec.Code.left) (equationProgram (zeroLeftProgram f g)
    (zeroRightProgram f))
    (zeroBody f g) w₀

def zeroInputProgram (f g : Nat) : Nat :=
  appProgram (Primrec.Code.rec f g) (numAtProgram basePairProgram)

def zeroNormalizeProgram (f g p : Nat) : Nat :=
  Primrec.Code.comp (liftedPairProgram (Primrec.Code.rec f g) p) basePairProgram

def zeroTailProgram (w₀ f g : Nat) : Nat :=
  transitivityProgram (zeroLeftProgram f g) (zeroRightProgram f) (numAtProgram stepIndexProgram)
    (zeroAxiomProgram w₀ f g) stepPreviousProofProgram

/-- Produce the base proof from `pair x (pair y a)`, where `a` proves the base program's value. -/
def makeZeroProgram (w₀ f g p : Nat) : Nat :=
  transitivityProgram (zeroInputProgram f g) (zeroLeftProgram f g) (numAtProgram stepIndexProgram)
    (zeroNormalizeProgram f g p) (zeroTailProgram w₀ f g)

fol_def numericInput over PRA (e : Nat) : term → term → term := fun x n =>
  applicationCode ${num e} (numCode (pair(x, n)))

fol_def baseLeftAt over PRA (f g : Nat) : term → term := fun x =>
  applicationCode ${num (Primrec.Code.rec f g)} (Pair.pairTermCode (numCode x) 0)

fol_def baseRightAt over PRA (f : Nat) : term → term := fun x =>
  applicationCode ${num f} (numCode x)

fol_def zeroTailAt over PRA (w₀ f g : Nat) : term → term → term → term := fun x y a =>
  transitivityProof (baseLeftAt f g x) (baseRightAt f x) (numCode y) (zeroInstanceProof w₀ f g x) a

fol_def makeZeroAt over PRA (w₀ f g p : Nat) : term → term → term → term := fun x y a =>
  transitivityProof (numericInput (Primrec.Code.rec f g) x 0) (baseLeftAt f g x) (numCode y)
      (liftedPairAt (Primrec.Code.rec f g) p x 0) (zeroTailAt w₀ f g x y a)

fol_theorem base_pair_value : PRA ⊢ ∀ x y a,
    (eval basePairProgram)(pair(x, pair(y, a))) = pair(x, 0) := by
  rw [basePairProgram]
  pintro x y a
  prw [PRA.eval_pair Primrec.Code.left Primrec.Code.zero, PRA.eval_left, PRA.eval_zero]

fol_theorem base_argument_value : PRA ⊢ ∀ x y a,
    (eval baseArgumentProgram)(pair(x, pair(y, a))) = Pair.pairTermCode (numCode x) 0 := by
  rw [baseArgumentProgram]
  pintro x y a
  prw [pair_term_program_value (numAtProgram Primrec.Code.left) Primrec.Code.zero,
    num_at_program_value Primrec.Code.left, PRA.eval_left, PRA.eval_zero]

fol_theorem zero_left_value (f g : Nat) : PRA ⊢ ∀ x y a,
    (eval (zeroLeftProgram f g))(pair(x, pair(y, a))) = baseLeftAt f g x := by
  rw [zeroLeftProgram]
  pintro x y a
  prw [app_program_value (Primrec.Code.rec f g) baseArgumentProgram, base_argument_value]

fol_theorem zero_right_value (f : Nat) : PRA ⊢ ∀ x y a,
    (eval (zeroRightProgram f))(pair(x, pair(y, a))) = baseRightAt f x := by
  rw [zeroRightProgram]
  pintro x y a
  prw [app_program_value f (numAtProgram Primrec.Code.left),
    num_at_program_value Primrec.Code.left, PRA.eval_left]

fol_theorem zero_axiom_value (w₀ f g : Nat) : PRA ⊢ ∀ x y a,
    (eval (zeroAxiomProgram w₀ f g))(pair(x, pair(y, a))) = zeroInstanceProof w₀ f g x := by
  rw [zeroAxiomProgram]
  pintro x y a
  prw [instance_program (numAtProgram Primrec.Code.left) (equationProgram (zeroLeftProgram f g)
    (zeroRightProgram f)) (zeroBody f g)
      w₀, equation_program_value (zeroLeftProgram f g)
      (zeroRightProgram f), zero_left_value f g, zero_right_value f, eval_const_language,
        num_at_program_value Primrec.Code.left, PRA.eval_left]

fol_theorem zero_input_value (f g : Nat) : PRA ⊢ ∀ x y a,
    (eval (zeroInputProgram f g))(pair(x, pair(y, a))) =
      numericInput (Primrec.Code.rec f g) x 0 := by
  rw [zeroInputProgram]
  pintro x y a
  prw [app_program_value (Primrec.Code.rec f g) (numAtProgram basePairProgram),
    num_at_program_value basePairProgram, base_pair_value]

fol_theorem zero_normalize_value (f g p : Nat) : PRA ⊢ ∀ x y a,
    (eval (zeroNormalizeProgram f g p))(pair(x, pair(y, a))) =
      liftedPairAt (Primrec.Code.rec f g) p x 0 := by
  rw [zeroNormalizeProgram]
  pintro x y a
  ptrans (eval (liftedPairProgram (Primrec.Code.rec f g) p))(pair(x, 0))
  · prw [PRA.eval_comp (liftedPairProgram (Primrec.Code.rec f g) p) basePairProgram,
      base_pair_value]
  · pexact (lifted_pair_value (Primrec.Code.rec f g) p)(x, 0)

fol_theorem zero_tail_value (w₀ f g : Nat) : PRA ⊢ ∀ x y a,
    (eval (zeroTailProgram w₀ f g))(pair(x, pair(y, a))) = zeroTailAt w₀ f g x y a := by
  rw [zeroTailProgram]
  pintro x y a
  prw [transitivity_program_value (zeroLeftProgram f g) (zeroRightProgram f)
      (numAtProgram stepIndexProgram)
      (zeroAxiomProgram w₀ f g) stepPreviousProofProgram, zero_left_value f g, zero_right_value
      f, num_at_program_value stepIndexProgram, step_index_value, zero_axiom_value w₀ f
      g, step_previous_proof_value]

fol_theorem make_zero_value (w₀ f g p : Nat) : PRA ⊢ ∀ x y a,
    (eval (makeZeroProgram w₀ f g p))(pair(x, pair(y, a))) =
      makeZeroAt w₀ f g p x y a := by
  rw [makeZeroProgram]
  pintro x y a
  prw [transitivity_program_value (zeroInputProgram f g) (zeroLeftProgram f g)
      (numAtProgram stepIndexProgram) (zeroNormalizeProgram f g p)
      (zeroTailProgram w₀ f g), zero_input_value f g, zero_left_value f g, num_at_program_value
      stepIndexProgram, step_index_value, zero_normalize_value f g p, zero_tail_value w₀ f g]

theorem zero_tail_accepted (τ w₀ r₀ f g : Nat) :
    CheckedProof τ (Formula.all (zeroBody f g)) w₀ r₀ →
    (PRA ⊢ ∀ x y a,
      equationProofOf τ f x y a →
      proofOf language τ (equalityCode (baseLeftAt f g x) (numCode y))
        (zeroTailAt w₀ f g x y a)) := by
  intro h₀
  pintro x y a child
  papply (transitivity_rule τ)(baseLeftAt f g x, baseRightAt f x,
    numCode y, zeroInstanceProof w₀ f g x, a)
  · papply (equationProofOf_conclusion_eq τ)(equalityCode (baseLeftAt f g x) (baseRightAt f x),
      zeroEquation ${num (Primrec.Code.rec f g)} ${num f} (numCode x),
      zeroInstanceProof w₀ f g x)
    · prw [eval_const_language]
    · pexact (zero_instance_accepted τ w₀ r₀ f g h₀)(x)
  · pexact child

theorem make_zero_accepted (τ w₀ r₀ f g p : Nat) :
    CheckedProof τ (Formula.all (zeroBody f g)) w₀ r₀ →
    (PRA ⊢ provesPair τ p →
      ∀ x y a, equationProofOf τ f x y a →
        equationProofOf τ (Primrec.Code.rec f g) pair(x, 0) y
          (eval (makeZeroProgram w₀ f g p))(pair(x, pair(y, a)))) := by
  intro h₀
  pintro pairing x y a child
  papply (equationProofOf_of_eq τ (Primrec.Code.rec f g))(pair(x, 0), y,
    (eval (makeZeroProgram w₀ f g p))(pair(x, pair(y, a))), pair(x, 0), y,
    makeZeroAt w₀ f g p x y a)[rfl, rfl, (make_zero_value w₀ f g p)(x, y, a)]
  papply (transitivity_rule τ)(numericInput (Primrec.Code.rec f g) x 0, baseLeftAt f g x, numCode y,
    liftedPairAt (Primrec.Code.rec f g) p x 0, zeroTailAt w₀ f g x y a)
  · papply (equationProofOf_conclusion_eq τ)((equalityCode (numericInput (Primrec.Code.rec f g) x
      0) (baseLeftAt f g x)), (equalityCode (numericInput (Primrec.Code.rec f g) x 0)
      (applicationCode ${num (Primrec.Code.rec f g)} (pairTermNumAt x 0))),
      liftedPairAt (Primrec.Code.rec f g) p x 0)
    · prw [eval_num_zero]
    · pexact (lifted_input_accepted τ (Primrec.Code.rec f g) p)(x, 0)[pairing]
  · pexact (zero_tail_accepted τ w₀ r₀ f g h₀)(x, y, a)[child]

/-! #### The recursion step on `num` -/

fol_def succBody over PRA (f g : Nat) : formula of 2 := fun x n =>
  (eval (Primrec.Code.rec f g))(pair(x, succ(n))) =
    (eval g)(pair(x, pair(n, (eval (Primrec.Code.rec f g))(pair(x, n)))))

fol_def succLeft over PRA : term → term → term → term := fun c t n =>
  evalApplication c (Pair.pairCode t (succCode n))

fol_def succRight over PRA : term → term → term → term → term := fun c g t n =>
  evalApplication g (Pair.pairCode t (Pair.pairCode n (evalApplication c (Pair.pairCode t n))))

fol_def stepEquationCode over PRA : term → term → term → term → term := fun c g t n =>
  Pair.equalCode (succLeft c t n) (succRight c g t n)

theorem succ_body_value (f g : Nat) :
    (PRA ⊢ stepEquationCode ${num (Primrec.Code.rec f g)} ${num g} ${num 5} ${num 1} =
      ${num (succBody f g)}) := by
  let v := Term.var language 1
  let w := Term.var language 0
  let c := Primrec.Code.rec f g
  let app := fun e t => Term.app language (Language.functionFamilyMember language 0 e) t
  let next := Term.app language 0 w
  let input := Term.app language 1 (pair v next)
  let prevInput := Term.app language 1 (pair v w)
  let prev := app c prevInput
  let inner := Term.app language 1 (pair w prev)
  let outer := Term.app language 1 (pair v inner)
  have hv := num_eq_of_eq 5 v (eq_symm var_one_language)
  have hw := num_eq_of_eq 1 w (eq_symm var_zero_language)
  have nextEq := Pair.successor_value w
  have inputEq := pair_code_value v next
  have prevInputEq := pair_code_value v w
  have innerEq := pair_code_value w prev
  have outerEq := pair_code_value v inner
  have leq := application_value c input
  have prevEq := application_value c prevInput
  have req := application_value g outer
  ptrans Pair.equalCode ${num (app c input)} ${num (app g outer)}
  · prw [stepEquationCode, Pair.equalCode]
    pcongr
    pcongr
    · prefl
    · pcongr
      · prw [succLeft, hv, hw, nextEq, inputEq, leq]
      · prw [succRight, hv, hw, prevInputEq, prevEq, innerEq, outerEq, req]
  · prw [Pair.equalCode]
    exact equality_value (app c input) (app g outer)

fol_def succOpen over PRA (f g : Nat) : term → term := fun x =>
  stepEquationCode ${num (Primrec.Code.rec f g)} ${num g} (numCode x) ${num 1}

fol_def succHalf over PRA (f g : Nat) : term → term := fun x =>
  (eval Formula.all.code)(succOpen f g x)

fol_def succInstance over PRA (f g : Nat) : term → term → term := fun x n =>
  stepEquationCode ${num (Primrec.Code.rec f g)} ${num g} (numCode x) (numCode n)

theorem succ_quantified_body_value (f g : Nat) :
    (PRA ⊢ (eval Formula.all.code)(
        stepEquationCode ${num (Primrec.Code.rec f g)} ${num g} ${num 5} ${num 1}) =
      ${num (Formula.all (succBody f g))}) :=
  Evaluation.trans _ _ _ (Evaluation.congr_eval Formula.all.code _ _ (succ_body_value f g))
    (Pair.all_value (succBody f g))

fol_theorem succ_first_substitution (f g : Nat) : PRA ⊢ ∀ x,
    (eval Formula.instantiate.code)(pair(syntaxLanguage(),
      pair(${num (Formula.all (succBody f g))}, numCode x))) =
    succHalf f g x := by
  pintro x
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair((eval Formula.all.code)(
    stepEquationCode ${num (Primrec.Code.rec f g)} ${num g} ${num 5} ${num 1}),
    numCode x)))
  · prw [eval_const_language, succ_quantified_body_value f g]
  · ptrans (eval Formula.instantiate.code)(pair(${num language}, pair((eval Formula.all.code)(
        stepEquationCode ${num (Primrec.Code.rec f g)} ${num g}
            (5) (1)), numCode x)))
    · prw [num_five, num_one]
    · ptrans (eval Formula.all.code)((stepEquationCode ${num (Primrec.Code.rec f g)} ${num g}
        (Pair.shiftedOne (numCode x)) (1)))
      · pexact Substitution.instantiate_rec_succ_first_inner(${num language},
          ${num (Primrec.Code.rec f g)}, ${num g}, numCode x)[eq_symm[eval_language_code]]
      · prw [Pair.shift_one_num(x), num_one]

fol_theorem succ_second_substitution (f g : Nat) : PRA ⊢ ∀ x n,
    (eval Formula.instantiate.code)(pair(syntaxLanguage(),
      pair(succOpen f g x, numCode n))) =
    succInstance f g x n := by
  pintro x n
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
    stepEquationCode ${num (Primrec.Code.rec f g)} ${num g} (numCode x) (1),
    numCode n)))
  · prw [eval_const_language, num_one]
  · ptrans stepEquationCode ${num (Primrec.Code.rec f g)} ${num g} (numCode x) (shiftZeroCode
      (numCode n))
    · pexact Substitution.instantiate_rec_succ_second_inner(${num language},
        ${num (Primrec.Code.rec f g)}, ${num g}, x, numCode n)[eq_symm[eval_language_code]]
    · prw [shift_num]

fol_theorem succ_universal (f g : Nat) : PRA ⊢ ∀ x n,
    (eval (Primrec.Code.rec f g))(pair(x, succ(n))) =
      (eval g)(pair(x, pair(n, (eval (Primrec.Code.rec f g))(pair(x, n))))) := by
  pexact PRA.eval_rec_succ f g

fol_def mpInstance over PRA : term → term → term → term → term := fun A t B p =>
  (eval Proof.mp.code)(pair(B, pair((eval Proof.axiom.code)(pair(
    (eval Formula.imp.code)(pair((eval Formula.all.code)(A), B)),
    (eval LogicalAxiom.instantiation.code)(pair(A, t)))), p)))

fol_def succFirstProof over PRA (w₁ f g : Nat) : term → term := fun x =>
  mpInstance ${num (Formula.all (succBody f g))} (numCode x) (succHalf f g x)
    ${num w₁}

fol_def succInstanceProof over PRA (w₁ f g : Nat) : term → term → term := fun x n =>
  mpInstance (succOpen f g x) (numCode n) (succInstance f g x n) (succFirstProof w₁ f g x)

theorem succ_first_accepted (τ w₁ r₁ f g : Nat) :
    CheckedProof τ (Formula.all (Formula.all (succBody f g))) w₁ r₁ →
    (PRA ⊢ ∀ x,
      proofOf language τ (succHalf f g x) (succFirstProof w₁ f g x)) := by
  intro h₁
  pintro x
  papply (isProofOf_instance language τ)(${num (Formula.all (succBody f g))},
    numCode x, succHalf f g x, ${num w₁})
  · pexact (succ_first_substitution f g)(x)
  · pexact proofOf_all τ (Formula.all (succBody f g)) w₁ r₁ h₁

theorem succ_instance_accepted (τ w₁ r₁ f g : Nat) :
    CheckedProof τ (Formula.all (Formula.all (succBody f g))) w₁ r₁ →
    (PRA ⊢ ∀ x n,
      proofOf language τ (succInstance f g x n)
        (succInstanceProof w₁ f g x n)) := by
  intro h₁
  pintro x n
  pexact (isProofOf_instance language τ)(succOpen f g x,
    numCode n, succInstance f g x n, succFirstProof w₁ f g x)[(succ_second_substitution f g)(x, n),
    (succ_first_accepted τ w₁ r₁ f g h₁)(x)]

fol_def reflProof over PRA : term → term := fun a =>
  (eval Proof.axiom.code)(pair(equalityCode a a, (eval LogicalAxiom.reflexivity.code)(a)))

fol_def priorAt over PRA (c : Nat) : term → term → term := fun x n =>
  applicationCode ${num c} (pairTermNumAt x n)

fol_def priorCongruence over PRA (c p : Nat) : term → term → term := fun x n =>
  congruenceProof c (pairTermNumAt x n) (numCode (pair(x, n))) ((eval p)(pair(x, n)))

fol_def priorProof over PRA (c p : Nat) : term → term → term → term → term := fun x n u a =>
  transitivityProof (priorAt c x n) (numericInput c x n) (numCode u) (priorCongruence c p x n) a

fol_def innerAt over PRA (c : Nat) : term → term → term := fun x n =>
  Pair.pairTermCode (numCode n) (priorAt c x n)

fol_def innerProof over PRA (c p : Nat) : term → term → term → term → term := fun x n u a =>
  transitivityProof (innerAt c x n) (pairTermNumAt n u) (numCode (pair(n, u)))
      (Pairing.pairCongruenceProof (numCode n) (priorAt c x n) (numCode n) (numCode u) (reflProof
      (numCode n)) (priorProof c p x n u a)) ((eval p)(pair(n, u)))

fol_def outerAt over PRA (c : Nat) : term → term → term := fun x n =>
  Pair.pairTermCode (numCode x) (innerAt c x n)

fol_def outerProof over PRA (c p : Nat) : term → term → term → term → term := fun x n u a =>
  transitivityProof (outerAt c x n) (pairTermNumAt x (pair(n, u))) (numCode (pair(x, pair(n, u))))
      (Pairing.pairCongruenceProof (numCode x) (innerAt c x n) (numCode x) (numCode (pair(n, u)))
      (reflProof (numCode x)) (innerProof c p x n u a)) ((eval p)(pair(x, pair(n, u))))

fol_def stepLeftAt over PRA (c : Nat) : term → term → term := fun x n =>
  applicationCode ${num c} (Pair.pairTermCode (numCode x) (Pair.successorTermCode (numCode n)))

fol_def stepRightAt over PRA (c g : Nat) : term → term → term := fun x n =>
  applicationCode ${num g} (outerAt c x n)

fol_def stepTailAt over PRA (c g p : Nat) : term → term → term → term → term → term → term :=
  fun x n u y a b =>
  transitivityProof (stepRightAt c g x n) (applicationCode ${num g} (numCode (pair(x, pair(n,
      u))))) (numCode y) (congruenceProof g (outerAt c x n) (numCode (pair(x, pair(n, u))))
      (outerProof c p x n u a)) b

fol_def stepViaAxiom over PRA (w₁ f g p : Nat) : term → term → term → term → term → term → term :=
  fun x n u y a b =>
  transitivityProof (stepLeftAt (Primrec.Code.rec f g) x n) (stepRightAt (Primrec.Code.rec f g) g x
      n) (numCode y) (succInstanceProof w₁ f g x n) (stepTailAt (Primrec.Code.rec f g) g p x n u y a
      b)

fol_def makeSuccAt over PRA (w₁ f g p : Nat) : term → term → term → term → term → term → term :=
  fun x n u y a b =>
  transitivityProof (numericInput (Primrec.Code.rec f g) x (succ(n))) (stepLeftAt (Primrec.Code.rec
      f g) x n) (numCode y) (liftedPairAt (Primrec.Code.rec f g) p x (succ(n)))
      (stepViaAxiom w₁ f g p x n u y a b)

theorem isProofOf_equal_refl (L : Nat) (T : Nat → Nat → Nat) : ∀ t,
    IsProofOf L T (Formula.equal L t t) (Proof.axiom (Formula.equal L t t) (LogicalAxiom.reflexivity
      t)) := by
  intro t
  exact ⟨isProof_axiom L T _ _ (isLogicalAxiomOf_reflexivity L t), Proof.conclusion_axiom _ _⟩

derive_fol_pra (public := true) isProofOf_equal_refl as reflexivity_proof_accepted

fol_theorem refl_proof_accepted (τ : Nat) : PRA ⊢ ∀ a,
    proofOf language τ (equalityCode a a) (reflProof a) := by
  pexact reflexivity_proof_accepted language τ

fol_theorem step_congruence_accepted (τ e : Nat) : PRA ⊢ ∀ a b h,
    proofOf language τ (equalityCode a b) h →
    proofOf language τ (equalityCode (applicationCode ${num e} a) (applicationCode ${num e} b))
      (congruenceProof e a b h) := by
  pexact (congruence_accepted τ e)[(projection_congruence e)]

fol_theorem prior_accepted (τ c p : Nat) : PRA ⊢ ∀ x n u a,
    provesPair τ p → equationProofOf τ c pair(x, n) u a →
    proofOf language τ (equalityCode (priorAt c x n) (numCode u))
      (priorProof c p x n u a) := by
  pintro x n u a pairing previous
  pexact (transitivity_rule τ)(priorAt c x n, numericInput c x n, numCode u,
    priorCongruence c p x n, a)[(step_congruence_accepted τ c)(..)[pairing(x, n)], previous]

fol_theorem inner_accepted (τ c p : Nat) : PRA ⊢ ∀ x n u a,
    provesPair τ p → equationProofOf τ c pair(x, n) u a →
    proofOf language τ (equalityCode (innerAt c x n) (numCode (pair(n, u))))
      (innerProof c p x n u a) := by
  pintro x n u a pairing previous
  papply (transitivity_rule τ)(innerAt c x n, pairTermNumAt n u, numCode (pair(n, u)),
    Pairing.pairCongruenceProof (numCode n) (priorAt c x n) (numCode n) (numCode u) (reflProof
        (numCode n)) (priorProof c p x n u a),
    (eval p)(pair(n, u)))
  · pexact (Pairing.pair_congruence_accepted τ)(numCode n, priorAt c x n, numCode n, numCode u,
      reflProof (numCode n), priorProof c p x n u a)[(refl_proof_accepted τ)(numCode n),
      (prior_accepted τ c p)(x, n, u, a)[pairing, previous]]
  · pexact pairing(n, u)

fol_theorem outer_accepted (τ c p : Nat) : PRA ⊢ ∀ x n u a,
    provesPair τ p → equationProofOf τ c pair(x, n) u a →
    proofOf language τ (equalityCode (outerAt c x n) (numCode (pair(x, pair(n, u)))))
      (outerProof c p x n u a) := by
  pintro x n u a pairing previous
  papply (transitivity_rule τ)(outerAt c x n, pairTermNumAt x (pair(n, u)),
    numCode (pair(x, pair(n, u))),
    Pairing.pairCongruenceProof (numCode x) (innerAt c x n) (numCode x) (numCode (pair(n, u)))
        (reflProof (numCode x)) (innerProof c p x n u a),
    (eval p)(pair(x, pair(n, u))))
  · pexact (Pairing.pair_congruence_accepted τ)(numCode x, innerAt c x n, numCode x,
      numCode (pair(n, u)), reflProof (numCode x), innerProof c p x n u a)[
      (refl_proof_accepted τ)(numCode x), (inner_accepted τ c p)(x, n, u, a)[pairing, previous]]
  · pexact pairing(x, pair(n, u))

fol_theorem step_tail_accepted (τ c g p : Nat) : PRA ⊢ ∀ x n u y a b,
    provesPair τ p → equationProofOf τ c pair(x, n) u a →
    equationProofOf τ g pair(x, pair(n, u)) y b →
    proofOf language τ (equalityCode (stepRightAt c g x n) (numCode y))
      (stepTailAt c g p x n u y a b) := by
  pintro x n u y a b pairing previous child
  papply (transitivity_rule τ)(stepRightAt c g x n,
    applicationCode ${num g} (numCode (pair(x, pair(n, u)))), numCode y,
    congruenceProof g (outerAt c x n) (numCode (pair(x, pair(n, u)))) (outerProof c p x n u a), b)
  · pexact (step_congruence_accepted τ g)(outerAt c x n, numCode (pair(x, pair(n, u))),
      outerProof c p x n u a)[(outer_accepted τ c p)(x, n, u, a)[pairing, previous]]
  · pexact child

theorem step_via_axiom_accepted (τ w₁ r₁ f g p : Nat) :
    CheckedProof τ (Formula.all (Formula.all (succBody f g))) w₁ r₁ →
    (PRA ⊢ ∀ x n u y a b,
      provesPair τ p → equationProofOf τ (Primrec.Code.rec f g) pair(x, n) u a →
      equationProofOf τ g pair(x, pair(n, u)) y b →
      proofOf language τ (equalityCode (stepLeftAt (Primrec.Code.rec f g) x n) (numCode y))
        (stepViaAxiom w₁ f g p x n u y a b)) := by
  intro h₁
  let c := Primrec.Code.rec f g
  pintro x n u y a b pairing previous child
  papply (transitivity_rule τ)(stepLeftAt c x n, stepRightAt c g x n,
    numCode y, succInstanceProof w₁ f g x n,
    stepTailAt c g p x n u y a b)
  · papply (equationProofOf_conclusion_eq τ)(equalityCode (stepLeftAt c x n) (stepRightAt c g x n),
      succInstance f g x n,
      succInstanceProof w₁ f g x n)
    · prw [eval_const_language]
    · pexact (succ_instance_accepted τ w₁ r₁ f g h₁)(x, n)
  · pexact (step_tail_accepted τ c g p)(x, n, u, y, a, b)[pairing, previous, child]

fol_theorem step_successor_num : PRA ⊢ ∀ n,
    Pair.successorTermCode (numCode n) = numCode (succ(n)) := by
  pexact Pair.successor_num_term

fol_theorem step_input_accepted (τ c p : Nat) : PRA ⊢ ∀ x n,
    provesPair τ p →
    proofOf language τ (equalityCode (numericInput c x (succ(n))) (stepLeftAt c x n))
      (liftedPairAt c p x (succ(n))) := by
  pintro x n pairing
  papply (equationProofOf_conclusion_eq τ)(equalityCode (numericInput c x (succ(n))) (stepLeftAt c x
      n), equalityCode (numericInput c x (succ(n))) (applicationCode ${num c} (pairTermNumAt x
      (succ(n)))),
    liftedPairAt c p x (succ(n)))
  · prw [step_successor_num]
  · pexact (lifted_input_accepted τ c p)(x, succ(n))[pairing]

fol_def acceptedStepInput over PRA (τ c p : Nat) : term → term → formula := fun x n =>
  proofOf language τ (equalityCode (numericInput c x (succ(n))) (stepLeftAt c x n))
    (liftedPairAt c p x (succ(n)))

fol_def acceptedStepAxiom over PRA (τ w₁ f g p : Nat) :
    term → term → term → term → term → term → formula :=
  fun x n u y a b =>
  proofOf language τ (equalityCode (stepLeftAt (Primrec.Code.rec f g) x n) (numCode y))
    (stepViaAxiom w₁ f g p x n u y a b)

fol_def acceptedStepResult over PRA (τ w₁ f g p : Nat) :
    term → term → term → term → term → term → formula :=
  fun x n u y a b =>
  equationProofOf τ (Primrec.Code.rec f g) pair(x, succ(n)) y
    (makeSuccAt w₁ f g p x n u y a b)

fol_theorem open_step_input (τ f g p : Nat) : PRA ⊢ free b a y u n x |
    provesPair τ p →
    acceptedStepInput τ (Primrec.Code.rec f g) p x n := by
  pexact (step_input_accepted τ (Primrec.Code.rec f g) p)(x, n)

fol_theorem open_step_axiom (τ w₁ f g p : Nat) : PRA ⊢ free b a y u n x |
    (∀ i j k l m r, provesPair τ p →
      equationProofOf τ (Primrec.Code.rec f g) pair(i, j) k m →
      equationProofOf τ g pair(i, pair(j, k)) l r →
      acceptedStepAxiom τ w₁ f g p i j k l m r) →
    provesPair τ p →
    equationProofOf τ (Primrec.Code.rec f g) pair(x, n) u a →
    equationProofOf τ g pair(x, pair(n, u)) y b →
    acceptedStepAxiom τ w₁ f g p x n u y a b := by
  pintro h
  pexact h(x, n, u, y, a, b)

fol_theorem open_step_trans (τ w₁ f g p : Nat) : PRA ⊢ free b a y u n x |
    acceptedStepInput τ (Primrec.Code.rec f g) p x n →
    acceptedStepAxiom τ w₁ f g p x n u y a b →
    acceptedStepResult τ w₁ f g p x n u y a b := by
  let c := Primrec.Code.rec f g
  pexact (transitivity_rule τ)(numericInput c x (succ(n)), stepLeftAt c x n,
    numCode y, liftedPairAt c p x (succ(n)),
    stepViaAxiom w₁ f g p x n u y a b)

fol_theorem combine_implications (H P Q U V C : Nat) : PRA ⊢
    (${H} → ${U}) → (${H} → ${P} → ${Q} → ${V}) → (${U} → ${V} → ${C}) →
    ${H} → ${P} → ${Q} → ${C} := by
  pintro toU toV toC h p q
  pexact toC[toU[h], toV[h, p, q]]

theorem combine_accepted (H P Q U V C : Nat) :
    Provable language isAxiomOf (Formula.imp H U) →
    Provable language isAxiomOf (Formula.imp H (Formula.imp P (Formula.imp Q V))) →
    Provable language isAxiomOf (Formula.imp U (Formula.imp V C)) →
    Provable language isAxiomOf (Formula.imp H (Formula.imp P (Formula.imp Q C))) := by
  intro toU toV toC
  have h₁ := Provable.mp language isAxiomOf _ _ (combine_implications H P Q U V C) toU
  have h₂ := Provable.mp language isAxiomOf _ _ h₁ toV
  exact Provable.mp language isAxiomOf _ _ h₂ toC

theorem close_step_formula (A : Nat) : Provable language isAxiomOf A →
    Provable language isAxiomOf
      (Formula.all (Formula.all (Formula.all (Formula.all (Formula.all (Formula.all A)))))) := by
  intro h
  exact Provable.gen language isAxiomOf _ (Provable.gen language isAxiomOf _
    (Provable.gen language isAxiomOf _ (Provable.gen language isAxiomOf _
      (Provable.gen language isAxiomOf _ (Provable.gen language isAxiomOf _ h)))))

/-! #### Correctness of the recursion step -/

fol_def packedStep over PRA : term → term → term → term → term → term → term := fun x n u y a b =>
  pair(x, pair(n, pair(u, pair(y, pair(a, b)))))

def afterIndexProgram : Nat := Primrec.Code.comp Primrec.Code.right Primrec.Code.right

fol_theorem after_index_value : PRA ⊢ ∀ x n u y a b,
    (eval afterIndexProgram)(packedStep x n u y a b) = pair(u, pair(y, pair(a, b))) := by
  rw [afterIndexProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.right Primrec.Code.right, PRA.eval_right]

def afterPreviousProgram : Nat := Primrec.Code.comp Primrec.Code.right afterIndexProgram

fol_theorem after_previous_value : PRA ⊢ ∀ x n u y a b,
    (eval afterPreviousProgram)(packedStep x n u y a b) = pair(y, pair(a, b)) := by
  rw [afterPreviousProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.right afterIndexProgram, after_index_value, PRA.eval_right]

def afterOutputProgram : Nat := Primrec.Code.comp Primrec.Code.right afterPreviousProgram

fol_theorem after_output_value : PRA ⊢ ∀ x n u y a b,
    (eval afterOutputProgram)(packedStep x n u y a b) = pair(a, b) := by
  rw [afterOutputProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.right afterPreviousProgram, after_previous_value, PRA.eval_right]

def previousResultFieldProgram : Nat := Primrec.Code.comp Primrec.Code.left afterIndexProgram

fol_theorem previous_result_field_value : PRA ⊢ ∀ x n u y a b,
    (eval previousResultFieldProgram)(packedStep x n u y a b) = u := by
  rw [previousResultFieldProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.left afterIndexProgram, after_index_value, PRA.eval_left]

def outputFieldProgram : Nat := Primrec.Code.comp Primrec.Code.left afterPreviousProgram

fol_theorem output_field_value : PRA ⊢ ∀ x n u y a b,
    (eval outputFieldProgram)(packedStep x n u y a b) = y := by
  rw [outputFieldProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.left afterPreviousProgram, after_previous_value, PRA.eval_left]

def previousProofFieldProgram : Nat := Primrec.Code.comp Primrec.Code.left afterOutputProgram

fol_theorem previous_proof_field_value : PRA ⊢ ∀ x n u y a b,
    (eval previousProofFieldProgram)(packedStep x n u y a b) = a := by
  rw [previousProofFieldProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.left afterOutputProgram, after_output_value, PRA.eval_left]

def childProofFieldProgram : Nat := Primrec.Code.comp Primrec.Code.right afterOutputProgram

fol_theorem child_proof_field_value : PRA ⊢ ∀ x n u y a b,
    (eval childProofFieldProgram)(packedStep x n u y a b) = b := by
  rw [childProofFieldProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.right afterOutputProgram, after_output_value, PRA.eval_right]

def parameterNumProgram : Nat := numAtProgram Primrec.Code.left

fol_theorem parameter_num_value : PRA ⊢ ∀ x n u y a b,
    (eval parameterNumProgram)(packedStep x n u y a b) = numCode x := by
  rw [parameterNumProgram]
  pintro x n u y a b
  prw [num_at_program_value Primrec.Code.left, PRA.eval_left]

def indexNumProgram : Nat := numAtProgram stepIndexProgram

fol_theorem index_num_value : PRA ⊢ ∀ x n u y a b,
    (eval indexNumProgram)(packedStep x n u y a b) = numCode n := by
  rw [indexNumProgram]
  pintro x n u y a b
  prw [num_at_program_value stepIndexProgram, step_index_value]

def previousNumProgram : Nat := numAtProgram previousResultFieldProgram

fol_theorem previous_num_value : PRA ⊢ ∀ x n u y a b,
    (eval previousNumProgram)(packedStep x n u y a b) = numCode u := by
  rw [previousNumProgram]
  pintro x n u y a b
  prw [num_at_program_value previousResultFieldProgram, previous_result_field_value]

def outputNumProgram : Nat := numAtProgram outputFieldProgram

fol_theorem output_num_value : PRA ⊢ ∀ x n u y a b,
    (eval outputNumProgram)(packedStep x n u y a b) = numCode y := by
  rw [outputNumProgram]
  pintro x n u y a b
  prw [num_at_program_value outputFieldProgram, output_field_value]

def nextIndexProgram : Nat := Primrec.Code.comp Primrec.Code.succ stepIndexProgram

fol_theorem next_index_value : PRA ⊢ ∀ x n u y a b,
    (eval nextIndexProgram)(packedStep x n u y a b) = succ(n) := by
  rw [nextIndexProgram]
  pintro x n u y a b
  prw [PRA.eval_comp Primrec.Code.succ stepIndexProgram, step_index_value, PRA.eval_succ]

def previousPairInputProgram : Nat := Primrec.Code.pair Primrec.Code.left stepIndexProgram

fol_theorem previous_pair_input_value : PRA ⊢ ∀ x n u y a b,
    (eval previousPairInputProgram)(packedStep x n u y a b) = pair(x, n) := by
  rw [previousPairInputProgram]
  pintro x n u y a b
  prw [PRA.eval_pair Primrec.Code.left stepIndexProgram, PRA.eval_left, step_index_value]

def nextPairInputProgram : Nat := Primrec.Code.pair Primrec.Code.left nextIndexProgram

fol_theorem next_pair_input_value : PRA ⊢ ∀ x n u y a b,
    (eval nextPairInputProgram)(packedStep x n u y a b) = pair(x, succ(n)) := by
  rw [nextPairInputProgram]
  pintro x n u y a b
  prw [PRA.eval_pair Primrec.Code.left nextIndexProgram, PRA.eval_left, next_index_value]

def innerPairInputProgram : Nat := Primrec.Code.pair stepIndexProgram previousResultFieldProgram

fol_theorem inner_pair_input_value : PRA ⊢ ∀ x n u y a b,
    (eval innerPairInputProgram)(packedStep x n u y a b) = pair(n, u) := by
  rw [innerPairInputProgram]
  pintro x n u y a b
  prw [PRA.eval_pair stepIndexProgram previousResultFieldProgram, step_index_value,
    previous_result_field_value]

def outerPairInputProgram : Nat := Primrec.Code.pair Primrec.Code.left innerPairInputProgram

fol_theorem outer_pair_input_value : PRA ⊢ ∀ x n u y a b,
    (eval outerPairInputProgram)(packedStep x n u y a b) = pair(x, pair(n, u)) := by
  rw [outerPairInputProgram]
  pintro x n u y a b
  prw [PRA.eval_pair Primrec.Code.left innerPairInputProgram, PRA.eval_left,
    inner_pair_input_value]

def priorPairProgram : Nat := pairTermProgram parameterNumProgram indexNumProgram

fol_theorem prior_pair_value : PRA ⊢ ∀ x n u y a b,
    (eval priorPairProgram)(packedStep x n u y a b) = pairTermNumAt x n := by
  rw [priorPairProgram]
  pintro x n u y a b
  prw [pair_term_program_value parameterNumProgram indexNumProgram, parameter_num_value,
    index_num_value]

def priorNumberProgram : Nat := numAtProgram previousPairInputProgram

fol_theorem prior_number_value : PRA ⊢ ∀ x n u y a b,
    (eval priorNumberProgram)(packedStep x n u y a b) = numCode (pair(x, n)) := by
  rw [priorNumberProgram]
  pintro x n u y a b
  prw [num_at_program_value previousPairInputProgram, previous_pair_input_value]

def nextNumberProgram : Nat := numAtProgram nextPairInputProgram

fol_theorem next_number_value : PRA ⊢ ∀ x n u y a b,
    (eval nextNumberProgram)(packedStep x n u y a b) = numCode (pair(x, succ(n))) := by
  rw [nextNumberProgram]
  pintro x n u y a b
  prw [num_at_program_value nextPairInputProgram, next_pair_input_value]

def innerNumberProgram : Nat := numAtProgram innerPairInputProgram

fol_theorem inner_number_program_value : PRA ⊢ ∀ x n u y a b,
    (eval innerNumberProgram)(packedStep x n u y a b) = numCode (pair(n, u)) := by
  rw [innerNumberProgram]
  pintro x n u y a b
  prw [num_at_program_value innerPairInputProgram, inner_pair_input_value]

def outerNumberProgram : Nat := numAtProgram outerPairInputProgram

fol_theorem outer_number_program_value : PRA ⊢ ∀ x n u y a b,
    (eval outerNumberProgram)(packedStep x n u y a b) = numCode (pair(x, pair(n, u))) := by
  rw [outerNumberProgram]
  pintro x n u y a b
  prw [num_at_program_value outerPairInputProgram, outer_pair_input_value]

def previousApplicationProgram (e t n : Nat) : Nat := appProgram e (pairTermProgram t n)

def successorApplicationProgram (e t n : Nat) : Nat :=
  appProgram e (pairTermProgram t (Pair.successorTermProgram n))

def innerArgumentProgram (e t n : Nat) : Nat := pairTermProgram n (previousApplicationProgram e t n)

def outerArgumentProgram (e t n : Nat) : Nat := pairTermProgram t (innerArgumentProgram e t n)

def stepApplicationProgram (e g t n : Nat) : Nat := appProgram g (outerArgumentProgram e t n)

def stepEquationProgram (e g t n : Nat) : Nat :=
  equationProgram (successorApplicationProgram e t n) (stepApplicationProgram e g t n)

fol_theorem previous_application_value (e t n : Nat) : PRA ⊢ ∀ x,
    (eval (previousApplicationProgram e t n))(x) = applicationCode ${num e} (Pair.pairTermCode
        ((eval t)(x)) ((eval n)(x))) := by
  rw [previousApplicationProgram]
  pintro x
  prw [app_program_value e (pairTermProgram t n), pair_term_program_value t n]

fol_theorem successor_application_value (e t n : Nat) : PRA ⊢ ∀ x,
    (eval (successorApplicationProgram e t n))(x) = applicationCode ${num e} (Pair.pairTermCode
        ((eval t)(x)) (Pair.successorTermCode ((eval n)(x)))) := by
  rw [successorApplicationProgram]
  pintro x
  prw [app_program_value e (pairTermProgram t (Pair.successorTermProgram n)),
    pair_term_program_value t (Pair.successorTermProgram n),
    Pair.successor_term_program_value n]

fol_theorem inner_argument_value (e t n : Nat) : PRA ⊢ ∀ x,
    (eval (innerArgumentProgram e t n))(x) = (Pair.pairTermCode ((eval n)(x)) (applicationCode
        ${num e} (Pair.pairTermCode ((eval t)(x)) ((eval n)(x))))) := by
  rw [innerArgumentProgram]
  pintro x
  prw [pair_term_program_value n (previousApplicationProgram e t n),
    previous_application_value e t n]

fol_theorem outer_argument_value (e t n : Nat) : PRA ⊢ ∀ x,
    (eval (outerArgumentProgram e t n))(x) = Pair.pairTermCode ((eval t)(x)) (Pair.pairTermCode
        ((eval n)(x)) (applicationCode ${num e} (Pair.pairTermCode ((eval t)(x))
        ((eval n)(x))))) := by
  rw [outerArgumentProgram]
  pintro x
  prw [pair_term_program_value t (innerArgumentProgram e t n), inner_argument_value e t n]

fol_theorem step_application_value (e g t n : Nat) : PRA ⊢ ∀ x,
    (eval (stepApplicationProgram e g t n))(x) = applicationCode ${num g} (Pair.pairTermCode
        ((eval t)(x)) (Pair.pairTermCode ((eval n)(x)) (applicationCode ${num e} (Pair.pairTermCode
        ((eval t)(x)) ((eval n)(x)))))) := by
  rw [stepApplicationProgram]
  pintro x
  prw [app_program_value g (outerArgumentProgram e t n), outer_argument_value e t n]

fol_theorem step_equation_program_value (e g t n : Nat) : PRA ⊢ ∀ x,
    (eval (stepEquationProgram e g t n))(x) =
      stepEquationCode ${num e} ${num g} ((eval t)(x)) ((eval n)(x)) := by
  rw [stepEquationProgram]
  pintro x
  prw [equation_program_value (successorApplicationProgram e t n)
      (stepApplicationProgram e g t n), successor_application_value e t
      n, step_application_value e g t n, eval_const_language]

def openAxiomProgram (f g : Nat) : Nat :=
  stepEquationProgram (Primrec.Code.rec f g) g parameterNumProgram (Primrec.Code.const 1)

def fullAxiomProgram (f g : Nat) : Nat :=
  stepEquationProgram (Primrec.Code.rec f g) g parameterNumProgram indexNumProgram

fol_theorem open_axiom_program_value (f g : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (openAxiomProgram f g))(packedStep x n u y a b) =
      succOpen f g x := by
  rw [openAxiomProgram]
  pintro x n u y a b
  prw [step_equation_program_value (Primrec.Code.rec f g) g parameterNumProgram
      (Primrec.Code.const 1),
    parameter_num_value, constant_value 1]

fol_theorem full_axiom_program_value (f g : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (fullAxiomProgram f g))(packedStep x n u y a b) =
      succInstance f g x n := by
  rw [fullAxiomProgram]
  pintro x n u y a b
  prw [step_equation_program_value (Primrec.Code.rec f g) g parameterNumProgram indexNumProgram,
    parameter_num_value, index_num_value]

def firstAxiomProgram (w₁ f g : Nat) : Nat :=
  instanceProofProgram parameterNumProgram (Primrec.Code.comp Formula.all.code (openAxiomProgram f
    g))
    (Formula.all (succBody f g)) w₁

fol_theorem first_axiom_program_value (w₁ f g : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (firstAxiomProgram w₁ f g))(packedStep x n u y a b) =
      succFirstProof w₁ f g x := by
  rw [firstAxiomProgram]
  pintro x n u y a b
  prw [instance_program parameterNumProgram (Primrec.Code.comp Formula.all.code (openAxiomProgram f
    g))
      (Formula.all (succBody f g)) w₁, PRA.eval_comp Formula.all.code
      (openAxiomProgram f g), open_axiom_program_value f g, parameter_num_value]

def dynamicAxiomLeafProgram (a t b : Nat) : Nat :=
  binaryProgram Proof.axiom.code
    (binaryProgram Formula.imp.code (Primrec.Code.comp Formula.all.code a) b)
    (binaryProgram LogicalAxiom.instantiation.code a t)

fol_theorem dynamic_axiom_leaf_value (a t b : Nat) : PRA ⊢ ∀ x,
    (eval (dynamicAxiomLeafProgram a t b))(x) = (eval Proof.axiom.code)(pair(
      (eval Formula.imp.code)(pair((eval Formula.all.code)((eval a)(x)), (eval b)(x))),
      (eval LogicalAxiom.instantiation.code)(pair((eval a)(x), (eval t)(x))))) := by
  rw [dynamicAxiomLeafProgram]
  pintro x
  prw [binary_program_value Proof.axiom.code
      (binaryProgram Formula.imp.code (Primrec.Code.comp Formula.all.code a) b)
      (binaryProgram LogicalAxiom.instantiation.code a t),
    binary_program_value Formula.imp.code (Primrec.Code.comp Formula.all.code a) b,
    PRA.eval_comp Formula.all.code a, binary_program_value LogicalAxiom.instantiation.code a t]

def dynamicInstanceProgram (a t b p : Nat) : Nat :=
  ternaryProgram Proof.mp.code b (dynamicAxiomLeafProgram a t b) p

fol_theorem dynamic_instance_value (a t b p : Nat) : PRA ⊢ ∀ x,
    (eval (dynamicInstanceProgram a t b p))(x) =
      mpInstance ((eval a)(x)) ((eval t)(x)) ((eval b)(x)) ((eval p)(x)) := by
  rw [dynamicInstanceProgram]
  pintro x
  prw [ternary_program_value Proof.mp.code b (dynamicAxiomLeafProgram a t b) p,
    dynamic_axiom_leaf_value a t b]

def successorAxiomProgram (w₁ f g : Nat) : Nat :=
  dynamicInstanceProgram (openAxiomProgram f g) indexNumProgram (fullAxiomProgram f g)
    (firstAxiomProgram w₁ f g)

fol_theorem successor_axiom_program_value (w₁ f g : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (successorAxiomProgram w₁ f g))(packedStep x n u y a b) =
      succInstanceProof w₁ f g x n := by
  rw [successorAxiomProgram]
  pintro x n u y a b
  prw [dynamic_instance_value (openAxiomProgram f g) indexNumProgram (fullAxiomProgram f g)
      (firstAxiomProgram w₁ f g), open_axiom_program_value f g, full_axiom_program_value f g,
    first_axiom_program_value w₁ f g, index_num_value]

def reflexivityProgram (a : Nat) : Nat :=
  binaryProgram Proof.axiom.code (equationProgram a a) (Primrec.Code.comp
    LogicalAxiom.reflexivity.code a)

fol_theorem reflexivity_program_value (a : Nat) : PRA ⊢ ∀ x,
    (eval (reflexivityProgram a))(x) = reflProof ((eval a)(x)) := by
  rw [reflexivityProgram]
  pintro x
  prw [binary_program_value Proof.axiom.code (equationProgram a a)
      (Primrec.Code.comp LogicalAxiom.reflexivity.code a), equation_program_value a a,
    PRA.eval_comp LogicalAxiom.reflexivity.code a]

def priorExpressionProgram (c : Nat) : Nat :=
  previousApplicationProgram c parameterNumProgram indexNumProgram

fol_theorem prior_expression_value (c : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (priorExpressionProgram c))(packedStep x n u y a b) =
      priorAt c x n := by
  rw [priorExpressionProgram]
  pintro x n u y a b
  prw [previous_application_value c parameterNumProgram indexNumProgram, parameter_num_value,
    index_num_value]

def priorNumericApplicationProgram (c : Nat) : Nat :=
  appProgram c priorNumberProgram

fol_theorem prior_numeric_application_value (c : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (priorNumericApplicationProgram c))(packedStep x n u y a b) =
      numericInput c x n := by
  rw [priorNumericApplicationProgram]
  pintro x n u y a b
  prw [app_program_value c priorNumberProgram, prior_number_value]

def priorCongruenceProgram (c p : Nat) : Nat :=
  congruenceProgram c priorPairProgram priorNumberProgram
    (Primrec.Code.comp p previousPairInputProgram)

fol_theorem prior_congruence_program_value (c p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (priorCongruenceProgram c p))(packedStep x n u y a b) =
      priorCongruence c p x n := by
  rw [priorCongruenceProgram]
  pintro x n u y a b
  prw [congruence_program_value c priorPairProgram priorNumberProgram
      (Primrec.Code.comp p previousPairInputProgram),
    prior_pair_value, prior_number_value, PRA.eval_comp p previousPairInputProgram,
    previous_pair_input_value]

def priorProofProgram (c p : Nat) : Nat :=
  transitivityProgram (priorExpressionProgram c) (priorNumericApplicationProgram c)
    previousNumProgram (priorCongruenceProgram c p) previousProofFieldProgram

fol_theorem prior_proof_program_value (c p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (priorProofProgram c p))(packedStep x n u y a b) =
      priorProof c p x n u a := by
  rw [priorProofProgram]
  pintro x n u y a b
  prw [transitivity_program_value (priorExpressionProgram c)
      (priorNumericApplicationProgram c) previousNumProgram
      (priorCongruenceProgram c p) previousProofFieldProgram, prior_expression_value
      c, prior_numeric_application_value c, previous_num_value, prior_congruence_program_value c
      p, previous_proof_field_value]

def innerExpressionProgram (c : Nat) : Nat :=
  innerArgumentProgram c parameterNumProgram indexNumProgram

fol_theorem inner_expression_value (c : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (innerExpressionProgram c))(packedStep x n u y a b) =
      innerAt c x n := by
  rw [innerExpressionProgram]
  pintro x n u y a b
  prw [inner_argument_value c parameterNumProgram indexNumProgram, parameter_num_value,
    index_num_value]

def innerMiddleProgram : Nat :=
  pairTermProgram indexNumProgram previousNumProgram

fol_theorem inner_middle_program_value : PRA ⊢ ∀ x n u y a b,
    (eval innerMiddleProgram)(packedStep x n u y a b) =
      pairTermNumAt n u := by
  rw [innerMiddleProgram]
  pintro x n u y a b
  prw [pair_term_program_value indexNumProgram previousNumProgram, index_num_value,
    previous_num_value]

def innerCongruenceProgram (c p : Nat) : Nat :=
  Pairing.pairCongruenceProgram indexNumProgram (priorExpressionProgram c)
    indexNumProgram previousNumProgram (reflexivityProgram indexNumProgram) (priorProofProgram c p)

fol_theorem inner_congruence_program_value (c p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (innerCongruenceProgram c p))(packedStep x n u y a b) =
      Pairing.pairCongruenceProof (numCode n) (priorAt c x n) (numCode n) (numCode u) (reflProof
          (numCode n)) (priorProof c p x n u a) := by
  rw [innerCongruenceProgram]
  pintro x n u y a b
  prw [Pairing.pair_congruence_program_value indexNumProgram (priorExpressionProgram c)
      indexNumProgram previousNumProgram (reflexivityProgram indexNumProgram)
      (priorProofProgram c p),
    reflexivity_program_value indexNumProgram, index_num_value, prior_expression_value c,
    previous_num_value, prior_proof_program_value c p]

def innerProofProgram (c p : Nat) : Nat :=
  transitivityProgram (innerExpressionProgram c) innerMiddleProgram innerNumberProgram
    (innerCongruenceProgram c p) (Primrec.Code.comp p innerPairInputProgram)

fol_theorem inner_proof_program_value (c p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (innerProofProgram c p))(packedStep x n u y a b) =
      innerProof c p x n u a := by
  rw [innerProofProgram]
  pintro x n u y a b
  prw [transitivity_program_value (innerExpressionProgram c) innerMiddleProgram innerNumberProgram
      (innerCongruenceProgram c p) (Primrec.Code.comp p innerPairInputProgram),
    inner_expression_value c, inner_middle_program_value, inner_number_program_value,
    inner_congruence_program_value c p, PRA.eval_comp p innerPairInputProgram,
    inner_pair_input_value]

def outerExpressionProgram (c : Nat) : Nat :=
  outerArgumentProgram c parameterNumProgram indexNumProgram

fol_theorem outer_expression_value (c : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (outerExpressionProgram c))(packedStep x n u y a b) =
      outerAt c x n := by
  rw [outerExpressionProgram]
  pintro x n u y a b
  prw [outer_argument_value c parameterNumProgram indexNumProgram, parameter_num_value,
    index_num_value]

def outerMiddleProgram : Nat :=
  pairTermProgram parameterNumProgram innerNumberProgram

fol_theorem outer_middle_program_value : PRA ⊢ ∀ x n u y a b,
    (eval outerMiddleProgram)(packedStep x n u y a b) =
      pairTermNumAt x (pair(n, u)) := by
  rw [outerMiddleProgram]
  pintro x n u y a b
  prw [pair_term_program_value parameterNumProgram innerNumberProgram, parameter_num_value,
    inner_number_program_value]

def outerCongruenceProgram (c p : Nat) : Nat :=
  Pairing.pairCongruenceProgram parameterNumProgram (innerExpressionProgram c) parameterNumProgram
    innerNumberProgram (reflexivityProgram parameterNumProgram) (innerProofProgram c p)

fol_theorem outer_congruence_program_value (c p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (outerCongruenceProgram c p))(packedStep x n u y a b) =
      Pairing.pairCongruenceProof (numCode x) (innerAt c x n) (numCode x) (numCode (pair(n, u)))
          (reflProof (numCode x)) (innerProof c p x n u a) := by
  rw [outerCongruenceProgram]
  pintro x n u y a b
  prw [Pairing.pair_congruence_program_value parameterNumProgram (innerExpressionProgram c)
      parameterNumProgram innerNumberProgram (reflexivityProgram parameterNumProgram)
      (innerProofProgram c p),
    reflexivity_program_value parameterNumProgram, parameter_num_value, inner_expression_value c,
    inner_number_program_value, inner_proof_program_value c p]

def outerProofProgram (c p : Nat) : Nat :=
  transitivityProgram (outerExpressionProgram c) outerMiddleProgram outerNumberProgram
    (outerCongruenceProgram c p) (Primrec.Code.comp p outerPairInputProgram)

theorem transitivityProof_congr : ∀ a b c p q u v w r s,
    (PRA ⊢ ${a} = u) → (PRA ⊢ ${b} = v) → (PRA ⊢ ${c} = w) →
    (PRA ⊢ ${p} = r) → (PRA ⊢ ${q} = s) →
    (PRA ⊢ transitivityProof ${a} ${b} ${c} ${p} ${q} =
      transitivityProof ${u} ${v} ${w} ${r} ${s}) := by
  intro a b c p q u v w r s ha hb hc hp hq
  prw [ha, hb, hc, hp, hq]

fol_theorem outer_proof_program_value (c p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (outerProofProgram c p))(packedStep x n u y a b) =
      outerProof c p x n u a := by
  rw [outerProofProgram]
  let x := Term.var language 5
  let n := Term.var language 4
  let u := Term.var language 3
  let y := Term.var language 2
  let a := Term.var language 1
  let b := Term.var language 0
  let input := fol_term[PRA | packedStep ${x} ${n} ${u} ${y} ${a} ${b}]
  have shape : (PRA ⊢ (eval (transitivityProgram (outerExpressionProgram c) outerMiddleProgram
        outerNumberProgram (outerCongruenceProgram c p)
        (Primrec.Code.comp p outerPairInputProgram)))(${input}) =
      transitivityProof ((eval (outerExpressionProgram c))(${input}))
          ((eval outerMiddleProgram)(${input})) ((eval outerNumberProgram)(${input}))
          ((eval (outerCongruenceProgram c p))(${input}))
          ((eval (Primrec.Code.comp p outerPairInputProgram))(${input}))) := by
    pexact (transitivity_program_value
        (outerExpressionProgram c) outerMiddleProgram outerNumberProgram
        (outerCongruenceProgram c p) (Primrec.Code.comp p outerPairInputProgram))(input)
  have lhs : (PRA ⊢ (eval (outerExpressionProgram c))(${input}) = outerAt c ${x} ${n}) := by
    pexact (outer_expression_value c)(x, n, u, y, a, b)
  have middle : (PRA ⊢ (eval outerMiddleProgram)(${input}) =
      pairTermNumAt ${x} (pair(${n}, ${u}))) := by
    pexact outer_middle_program_value(x, n, u, y, a, b)
  have rhs : (PRA ⊢ (eval outerNumberProgram)(${input}) =
      numCode (pair(${x}, pair(${n}, ${u})))) := by
    pexact outer_number_program_value(x, n, u, y, a, b)
  have major : (PRA ⊢ (eval (outerCongruenceProgram c p))(${input}) =
      Pairing.pairCongruenceProof (numCode ${x}) (innerAt c ${x} ${n}) (numCode ${x}) (numCode
          (pair(${n}, ${u}))) (reflProof (numCode ${x})) (innerProof c p ${x} ${n} ${u}
          ${a})) := by
    pexact (outer_congruence_program_value c p)(x, n, u, y, a, b)
  have minor : (PRA ⊢ (eval (Primrec.Code.comp p outerPairInputProgram))(${input}) =
      (eval p)(pair(${x}, pair(${n}, ${u})))) := by
    ptrans (eval p)((eval outerPairInputProgram)(input))
    · pexact (PRA.eval_comp p outerPairInputProgram)(input)
    · pcongr
      pexact outer_pair_input_value(x, n, u, y, a, b)
  have result := Evaluation.trans _ _ _ shape
    (transitivityProof_congr _ _ _ _ _ _ _ _ _ _ lhs middle rhs major minor)
  repeat apply FOL.Provable.gen language isAxiomOf _
  exact result

theorem eval_transitivity_program_congr (a b c p q : Nat) : ∀ x u v w r s,
    (PRA ⊢ (eval a)(${x}) = u) → (PRA ⊢ (eval b)(${x}) = v) →
    (PRA ⊢ (eval c)(${x}) = w) → (PRA ⊢ (eval p)(${x}) = r) →
    (PRA ⊢ (eval q)(${x}) = s) →
    (PRA ⊢ (eval (transitivityProgram a b c p q))(${x}) =
      transitivityProof ${u} ${v} ${w} ${r} ${s}) := by
  intro x u v w r s ha hb hc hp hq
  have shape : (PRA ⊢ (eval (transitivityProgram a b c p q))(${x}) =
      transitivityProof ((eval a)(${x})) ((eval b)(${x})) ((eval c)(${x})) ((eval p)(${x}))
          ((eval q)(${x}))) := by
    pexact (transitivity_program_value a b c p q)(x)
  exact Evaluation.trans _ _ _ shape (transitivityProof_congr _ _ _ _ _ _ _ _ _ _ ha hb hc hp hq)

theorem congruenceProof_congr (e : Nat) : ∀ a b p u v q,
    (PRA ⊢ ${a} = u) → (PRA ⊢ ${b} = v) → (PRA ⊢ ${p} = q) →
    (PRA ⊢ congruenceProof e ${a} ${b} ${p} =
      congruenceProof e ${u} ${v} ${q}) := by
  intro a b p u v q ha hb hp
  prw [ha, hb, hp]

theorem eval_congruence_program_congr (e a b p : Nat) : ∀ x u v q,
    (PRA ⊢ (eval a)(${x}) = u) → (PRA ⊢ (eval b)(${x}) = v) →
    (PRA ⊢ (eval p)(${x}) = q) →
    (PRA ⊢ (eval (congruenceProgram e a b p))(${x}) = congruenceProof e ${u} ${v} ${q}) := by
  intro x u v q ha hb hp
  have shape : (PRA ⊢ (eval (congruenceProgram e a b p))(${x}) =
      congruenceProof e ((eval a)(${x})) ((eval b)(${x})) ((eval p)(${x}))) := by
    pexact (congruence_program_value e a b p)(x)
  exact Evaluation.trans _ _ _ shape (congruenceProof_congr e _ _ _ _ _ _ ha hb hp)

def stepLeftProgram (c : Nat) : Nat :=
  successorApplicationProgram c parameterNumProgram indexNumProgram

fol_theorem step_left_program_value (c : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (stepLeftProgram c))(packedStep x n u y a b) =
      stepLeftAt c x n := by
  rw [stepLeftProgram]
  pintro x n u y a b
  prw [successor_application_value c parameterNumProgram indexNumProgram, parameter_num_value,
    index_num_value]

def stepRightProgram (c g : Nat) : Nat :=
  stepApplicationProgram c g parameterNumProgram indexNumProgram

fol_theorem step_right_program_value (c g : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (stepRightProgram c g))(packedStep x n u y a b) =
      stepRightAt c g x n := by
  rw [stepRightProgram]
  pintro x n u y a b
  prw [step_application_value c g parameterNumProgram indexNumProgram, parameter_num_value,
    index_num_value]

def stepChildApplicationProgram (g : Nat) : Nat :=
  appProgram g outerNumberProgram

fol_theorem step_child_application_value (g : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (stepChildApplicationProgram g))(packedStep x n u y a b) =
      applicationCode ${num g} (numCode (pair(x, pair(n, u)))) := by
  rw [stepChildApplicationProgram]
  pintro x n u y a b
  prw [app_program_value g outerNumberProgram, outer_number_program_value]

def stepCongruenceProgram (c g p : Nat) : Nat :=
  congruenceProgram g (outerExpressionProgram c) outerNumberProgram (outerProofProgram c p)

fol_theorem step_congruence_program_value (c g p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (stepCongruenceProgram c g p))(packedStep x n u y a b) =
      congruenceProof g (outerAt c x n) (numCode (pair(x, pair(n, u)))) (outerProof c p x n u
          a) := by
  rw [stepCongruenceProgram]
  let x := Term.var language 5
  let n := Term.var language 4
  let u := Term.var language 3
  let y := Term.var language 2
  let a := Term.var language 1
  let b := Term.var language 0
  let input := fol_term[PRA | packedStep ${x} ${n} ${u} ${y} ${a} ${b}]
  have lhs : (PRA ⊢ (eval (outerExpressionProgram c))(${input}) =
      outerAt c ${x} ${n}) := by
    pexact (outer_expression_value c)(x, n, u, y, a, b)
  have rhs : (PRA ⊢ (eval outerNumberProgram)(${input}) =
      numCode (pair(${x}, pair(${n}, ${u})))) := by
    pexact outer_number_program_value(x, n, u, y, a, b)
  have proofValue : (PRA ⊢ (eval (outerProofProgram c p))(${input}) =
      outerProof c p ${x} ${n} ${u} ${a}) := by
    pexact (outer_proof_program_value c p)(x, n, u, y, a, b)
  have result := eval_congruence_program_congr g (outerExpressionProgram c) outerNumberProgram
    (outerProofProgram c p) input _ _ _ lhs rhs proofValue
  repeat apply FOL.Provable.gen language isAxiomOf _
  exact result

def stepTailProgram (c g p : Nat) : Nat :=
  transitivityProgram (stepRightProgram c g) (stepChildApplicationProgram g) outputNumProgram
    (stepCongruenceProgram c g p) childProofFieldProgram

fol_theorem step_tail_program_value (c g p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (stepTailProgram c g p))(packedStep x n u y a b) =
      stepTailAt c g p x n u y a b := by
  rw [stepTailProgram]
  let x := Term.var language 5
  let n := Term.var language 4
  let u := Term.var language 3
  let y := Term.var language 2
  let a := Term.var language 1
  let b := Term.var language 0
  let input := fol_term[PRA | packedStep ${x} ${n} ${u} ${y} ${a} ${b}]
  have lhs : (PRA ⊢ (eval (stepRightProgram c g))(${input}) =
      stepRightAt c g ${x} ${n}) := by
    pexact (step_right_program_value c g)(x, n, u, y, a, b)
  have middle : (PRA ⊢ (eval (stepChildApplicationProgram g))(${input}) =
      applicationCode ${num g} (numCode (pair(${x}, pair(${n}, ${u}))))) := by
    pexact (step_child_application_value g)(x, n, u, y, a, b)
  have rhs : (PRA ⊢ (eval outputNumProgram)(${input}) =
      numCode ${y}) := by
    pexact output_num_value(x, n, u, y, a, b)
  have major : (PRA ⊢ (eval (stepCongruenceProgram c g p))(${input}) =
      congruenceProof g (outerAt c ${x} ${n}) (numCode (pair(${x}, pair(${n}, ${u})))) (outerProof
          c p ${x} ${n} ${u} ${a})) := by
    pexact (step_congruence_program_value c g p)(x, n, u, y, a, b)
  have minor : (PRA ⊢ (eval childProofFieldProgram)(${input}) =
      ${b}) := by
    pexact child_proof_field_value(x, n, u, y, a, b)
  have result := eval_transitivity_program_congr (stepRightProgram c g)
    (stepChildApplicationProgram g) outputNumProgram (stepCongruenceProgram c g p)
    childProofFieldProgram input _ _ _ _ _
    lhs middle rhs major minor
  repeat apply FOL.Provable.gen language isAxiomOf _
  exact result

def stepViaAxiomProgram (w₁ f g p : Nat) : Nat :=
  transitivityProgram (stepLeftProgram (Primrec.Code.rec f g))
    (stepRightProgram (Primrec.Code.rec f g) g) outputNumProgram
    (successorAxiomProgram w₁ f g) (stepTailProgram (Primrec.Code.rec f g) g p)

fol_theorem step_via_axiom_program_value (w₁ f g p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (stepViaAxiomProgram w₁ f g p))(packedStep x n u y a b) =
      stepViaAxiom w₁ f g p x n u y a b := by
  rw [stepViaAxiomProgram]
  let x := Term.var language 5
  let n := Term.var language 4
  let u := Term.var language 3
  let y := Term.var language 2
  let a := Term.var language 1
  let b := Term.var language 0
  let input := fol_term[PRA | packedStep ${x} ${n} ${u} ${y} ${a} ${b}]
  have lhs : (PRA ⊢ (eval (stepLeftProgram (Primrec.Code.rec f g)))(${input}) =
      stepLeftAt (Primrec.Code.rec f g) ${x} ${n}) := by
    pexact (step_left_program_value (Primrec.Code.rec f g))(x, n, u, y, a, b)
  have middle : (PRA ⊢ (eval (stepRightProgram (Primrec.Code.rec f g) g))(${input}) =
      stepRightAt (Primrec.Code.rec f g) g ${x} ${n}) := by
    pexact (step_right_program_value (Primrec.Code.rec f g) g)(x, n, u, y, a, b)
  have rhs : (PRA ⊢ (eval outputNumProgram)(${input}) =
      numCode ${y}) := by
    pexact output_num_value(x, n, u, y, a, b)
  have major : (PRA ⊢ (eval (successorAxiomProgram w₁ f g))(${input}) =
      succInstanceProof w₁ f g ${x} ${n}) := by
    pexact (successor_axiom_program_value w₁ f g)(x, n, u, y, a, b)
  have minor : (PRA ⊢ (eval (stepTailProgram (Primrec.Code.rec f g) g p))(${input}) =
      stepTailAt (Primrec.Code.rec f g) g p ${x} ${n} ${u} ${y} ${a} ${b}) := by
    pexact (step_tail_program_value (Primrec.Code.rec f g) g p)(x, n, u, y, a, b)
  have result := eval_transitivity_program_congr (stepLeftProgram (Primrec.Code.rec f g))
    (stepRightProgram (Primrec.Code.rec f g) g) outputNumProgram (successorAxiomProgram w₁ f g)
    (stepTailProgram (Primrec.Code.rec f g) g p) input _ _ _ _ _ lhs middle rhs major minor
  repeat apply FOL.Provable.gen language isAxiomOf _
  exact result

def nextNumericApplicationProgram (c : Nat) : Nat :=
  appProgram c nextNumberProgram

fol_theorem next_numeric_application_value (c : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (nextNumericApplicationProgram c))(packedStep x n u y a b) =
      numericInput c x (succ(n)) := by
  rw [nextNumericApplicationProgram]
  pintro x n u y a b
  prw [app_program_value c nextNumberProgram, next_number_value]

def nextNormalizeProgram (c p : Nat) : Nat :=
  Primrec.Code.comp (liftedPairProgram c p) nextPairInputProgram

fol_theorem next_normalize_value (c p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (nextNormalizeProgram c p))(packedStep x n u y a b) =
      liftedPairAt c p x (succ(n)) := by
  rw [nextNormalizeProgram]
  pintro x n u y a b
  ptrans (eval (liftedPairProgram c p))(pair(x, succ(n)))
  · prw [PRA.eval_comp (liftedPairProgram c p) nextPairInputProgram, next_pair_input_value]
  · pexact (lifted_pair_value c p)(x, succ(n))

/-- Produce the successor proof from `pair x (pair n (pair u (pair y (pair a b))))`. -/
def makeSuccProgram (w₁ f g p : Nat) : Nat :=
  transitivityProgram (nextNumericApplicationProgram (Primrec.Code.rec f g))
    (stepLeftProgram (Primrec.Code.rec f g)) outputNumProgram
    (nextNormalizeProgram (Primrec.Code.rec f g) p) (stepViaAxiomProgram w₁ f g p)

fol_theorem make_succ_value (w₁ f g p : Nat) : PRA ⊢ ∀ x n u y a b,
    (eval (makeSuccProgram w₁ f g p))(packedStep x n u y a b) =
      makeSuccAt w₁ f g p x n u y a b := by
  rw [makeSuccProgram]
  let x := Term.var language 5
  let n := Term.var language 4
  let u := Term.var language 3
  let y := Term.var language 2
  let a := Term.var language 1
  let b := Term.var language 0
  let input := fol_term[PRA | packedStep ${x} ${n} ${u} ${y} ${a} ${b}]
  have lhs : (PRA ⊢ (eval (nextNumericApplicationProgram (Primrec.Code.rec f g)))(${input}) =
      numericInput (Primrec.Code.rec f g) ${x} (succ(${n}))) := by
    pexact (next_numeric_application_value (Primrec.Code.rec f g))(x, n, u, y, a, b)
  have middle : (PRA ⊢ (eval (stepLeftProgram (Primrec.Code.rec f g)))(${input}) =
      stepLeftAt (Primrec.Code.rec f g) ${x} ${n}) := by
    pexact (step_left_program_value (Primrec.Code.rec f g))(x, n, u, y, a, b)
  have rhs : (PRA ⊢ (eval outputNumProgram)(${input}) =
      numCode ${y}) := by
    pexact output_num_value(x, n, u, y, a, b)
  have major : (PRA ⊢ (eval (nextNormalizeProgram (Primrec.Code.rec f g) p))(${input}) =
      liftedPairAt (Primrec.Code.rec f g) p ${x} (succ(${n}))) := by
    pexact (next_normalize_value (Primrec.Code.rec f g) p)(x, n, u, y, a, b)
  have minor : (PRA ⊢ (eval (stepViaAxiomProgram w₁ f g p))(${input}) =
      stepViaAxiom w₁ f g p ${x} ${n} ${u} ${y} ${a} ${b}) := by
    pexact (step_via_axiom_program_value w₁ f g p)(x, n, u, y, a, b)
  have result := eval_transitivity_program_congr
    (nextNumericApplicationProgram (Primrec.Code.rec f g))
    (stepLeftProgram (Primrec.Code.rec f g)) outputNumProgram
    (nextNormalizeProgram (Primrec.Code.rec f g) p)
    (stepViaAxiomProgram w₁ f g p) input _ _ _ _ _ lhs middle rhs major minor
  repeat apply FOL.Provable.gen language isAxiomOf _
  exact result

/-- The proof program follows the recursion counter to produce a proof at each input. -/
def recProofProgram (w₀ w₁ f g qf qg p : Nat) : Nat :=
  Primrec.Code.rec (baseProofProgram f qf (makeZeroProgram w₀ f g p))
    (stepProofProgram f g qg (makeSuccProgram w₁ f g p))

fol_theorem replace_proof_accepted (τ e : Nat) : PRA ⊢ ∀ x y p q,
    p = q → equationProofOf τ e x y q → equationProofOf τ e x y p := by
  pintro x y p q same h
  psubst same
  pexact h

fol_def stepValueEquality over PRA (w₁ f g p : Nat) :
    term → term → term → term → term → term → formula :=
  fun x n u y a b =>
  (eval (makeSuccProgram w₁ f g p))(packedStep x n u y a b) =
    makeSuccAt w₁ f g p x n u y a b

fol_def stepProofOf over PRA (τ w₁ f g p : Nat) :
    term → term → term → term → term → term → formula :=
  fun x n u y a b =>
  equationProofOf τ (Primrec.Code.rec f g) pair(x, succ(n)) y
    (eval (makeSuccProgram w₁ f g p))((packedStep x n u y a b))

fol_theorem open_step_value (w₁ f g p : Nat) : PRA ⊢ free b a y u n x |
    stepValueEquality w₁ f g p x n u y a b := by
  pexact (make_succ_value w₁ f g p)(x, n, u, y, a, b)

fol_theorem open_step_transport (τ w₁ f g p : Nat) : PRA ⊢ free b a y u n x |
    stepValueEquality w₁ f g p x n u y a b →
    acceptedStepResult τ w₁ f g p x n u y a b →
    stepProofOf τ w₁ f g p x n u y a b := by
  pexact (replace_proof_accepted τ (Primrec.Code.rec f g))(pair(x, succ(n)), y,
    (eval (makeSuccProgram w₁ f g p))(packedStep x n u y a b),
    makeSuccAt w₁ f g p x n u y a b)

fol_theorem transport_implications (P Q C D : Nat) : PRA ⊢
    (${C} → ${D}) → (${P} → ${Q} → ${C}) → ${P} → ${Q} → ${D} := by
  pintro transfer rule p q
  pexact transfer[rule[p, q]]

theorem make_succ_accepted (τ w₁ r₁ f g p : Nat) :
    CheckedProof τ (Formula.all (Formula.all (succBody f g))) w₁ r₁ →
    (PRA ⊢ provesPair τ p) →
    (PRA ⊢ ∀ x n u y a b, equationProofOf τ (Primrec.Code.rec f g) pair(x, n) u a →
      equationProofOf τ g pair(x, pair(n, u)) y b →
      equationProofOf τ (Primrec.Code.rec f g) pair(x, succ(n)) y
        (eval (makeSuccProgram w₁ f g p))(pair(x, pair(n, pair(u, pair(y, pair(a, b))))))) := by
  intro h₁ pairing
  let c := Primrec.Code.rec f g
  let x := Term.var language 5
  let n := Term.var language 4
  let u := Term.var language 3
  let y := Term.var language 2
  let a := Term.var language 1
  let b := Term.var language 0
  let H := fol_formula[PRA | provesPair τ p]
  let P := fol_formula[PRA | equationProofOf τ c pair(${x}, ${n}) ${u} ${a}]
  let Q := fol_formula[PRA | equationProofOf τ g pair(${x}, pair(${n}, ${u})) ${y} ${b}]
  let U := fol_formula[PRA | acceptedStepInput τ c p ${x} ${n}]
  let V := fol_formula[PRA | acceptedStepAxiom τ w₁ f g p ${x} ${n} ${u} ${y} ${a} ${b}]
  let C := fol_formula[PRA | acceptedStepResult τ w₁ f g p ${x} ${n} ${u} ${y} ${a} ${b}]
  let D := fol_formula[PRA | stepProofOf τ w₁ f g p ${x} ${n} ${u} ${y} ${a} ${b}]
  have via := Provable.mp language isAxiomOf _ _ (open_step_axiom τ w₁ f g p)
    (step_via_axiom_accepted τ w₁ r₁ f g p h₁)
  have certified := combine_accepted H P Q U V C
    (open_step_input τ f g p) via (open_step_trans τ w₁ f g p)
  have previous := Provable.mp language isAxiomOf _ _ certified pairing
  have transfer := Provable.mp language isAxiomOf _ _
    (open_step_transport τ w₁ f g p) (open_step_value w₁ f g p)
  have transport := Provable.mp language isAxiomOf _ _
    (transport_implications P Q C D) transfer
  exact close_step_formula _ (Provable.mp language isAxiomOf _ _ transport previous)

fol_theorem apply_closed_recursion_rules (F G Z S C : Nat) : PRA ⊢
    ${Z} → ${S} → (${F} → ${G} → ${Z} → ${S} → ${C}) → ${F} → ${G} → ${C} := by
  pintro base step recurse f g
  pexact recurse[f, g, base, step]

/-- The pairing and child proof programs give a proof program for recursion. -/
theorem provesEval_recursion_from_pair (τ w₀ w₁ r₀ r₁ f g qf qg p : Nat) :
    CheckedProof τ (Formula.all (zeroBody f g)) w₀ r₀ →
    CheckedProof τ (Formula.all (Formula.all (succBody f g))) w₁ r₁ →
    (PRA ⊢ provesPair τ p) →
    (PRA ⊢ provesEval τ f qf → provesEval τ g qg →
      provesEval τ (Primrec.Code.rec f g) (recProofProgram w₀ w₁ f g qf qg p)) := by
  intro h₀ h₁ pairing
  let F := fol_formula[PRA | provesEval τ f qf]
  let G := fol_formula[PRA | provesEval τ g qg]
  let H := fol_formula[PRA | provesPair τ p]
  let Z := fol_formula[PRA | ∀ x y a, equationProofOf τ f x y a →
    equationProofOf τ (Primrec.Code.rec f g) pair(x, 0) y
      (eval (makeZeroProgram w₀ f g p))(pair(x, pair(y, a)))]
  let S := fol_formula[PRA | ∀ x n u y a b,
    equationProofOf τ (Primrec.Code.rec f g) pair(x, n) u a →
    equationProofOf τ g pair(x, pair(n, u)) y b →
    equationProofOf τ (Primrec.Code.rec f g) pair(x, succ(n)) y
      (eval (makeSuccProgram w₁ f g p))(pair(x, pair(n, pair(u, pair(y, pair(a, b))))))]
  let C := fol_formula[PRA |
    provesEval τ (Primrec.Code.rec f g) (recProofProgram w₀ w₁ f g qf qg p)]
  have base : Provable language isAxiomOf Z :=
    Provable.mp language isAxiomOf H Z (make_zero_accepted τ w₀ r₀ f g p h₀) pairing
  have step : Provable language isAxiomOf S := make_succ_accepted τ w₁ r₁ f g p h₁ pairing
  have applyBase := Provable.mp language isAxiomOf _ _
    (apply_closed_recursion_rules F G Z S C) base
  have applyStep := Provable.mp language isAxiomOf _ _ applyBase step
  exact Provable.mp language isAxiomOf _ _ applyStep
    (provesEval_recursion τ f g qf qg (makeZeroProgram w₀ f g p) (makeSuccProgram w₁ f g p))

end EquationCompleteness.Recursion

namespace EquationCompleteness

theorem rec_pair_exists (τ : Nat) : ∀ p d w₀ w₁ r₀ r₁ f g a b,
    IsProofOf language isAxiomOf (provesPair τ p) d →
    CheckedProof τ (Formula.all (Recursion.zeroBody f g)) w₀ r₀ →
    CheckedProof τ (Formula.all (Formula.all (Recursion.succBody f g))) w₁ r₁ →
    EquationProofPair τ f a → EquationProofPair τ g b →
    ∃ c, EquationProofPair τ (Primrec.Code.rec f g) c := by
  intro p d w₀ w₁ r₀ r₁ f g a b paired base step ha hb
  let k := Recursion.recProofProgram w₀ w₁ f g (unpairLeft a) (unpairLeft b) p
  have branch := Recursion.provesEval_recursion_from_pair τ w₀ w₁ r₀ r₁ f g
    (unpairLeft a) (unpairLeft b) p base step ⟨d, paired⟩
  have withBase := Provable.mp language isAxiomOf _ _ branch ⟨unpairRight a, ha⟩
  rcases Provable.mp language isAxiomOf _ _ withBase ⟨unpairRight b, hb⟩ with ⟨q, hq⟩
  exact ⟨_root_.pair k q, equationProofPair_pair τ (Primrec.Code.rec f g) k q hq⟩

/-! ### Induction on primitive recursive programs -/

extract_witness Composition.universal Pairing.pair_universal Recursion.zero_universal
  Recursion.succ_universal

-- Pairing, composition and recursion use the same axiom checker `τ`. We can therefore choose
-- their shared witnesses once before the induction on program codes.
extract_scoped_witness pair_pair_exists comp_pair_exists rec_pair_exists

/-- Every program code `n` has a proof-building program and a PRA proof that its outputs are
`U`-proofs of `n`'s evaluation equations on numerals. Only defining equations for child codes at
most `n` are needed in the fold. -/
theorem equationProofPair_exists (U : Nat → Nat → Nat) (τ : Nat) (tr : Nat → Nat) (n : Nat) :
    Primrec.ComputedBy₂ U τ tr →
    Subtheory language isAxiomOf U → ∃ c, EquationProofPair τ n c := by
  intro computes inclusion
  have transfer := checkedProof_of_subtheory U τ tr computes inclusion
  rcases transfer _ pair_num_zero with ⟨w₀, r₀, h₀⟩
  rcases transfer _ Pair.zeroSucc_universal with ⟨w₁, r₁, h₁⟩
  rcases transfer _ Pair.succLeft_universal with ⟨w₂, r₂, h₂⟩
  let p := Pair.pairProofProgram w₀ w₁ w₂
  have paired : (PRA ⊢ provesPair τ p) := Pair.provesPair_at τ w₀ w₁ w₂ r₀ r₁ r₂ h₀ h₁ h₂
  rcases paired with ⟨d, hd⟩
  rcases transfer _ Zero.universal with ⟨wz, rz, ez⟩
  rcases transfer _ Successor.universal with ⟨ws, rs, es⟩
  rcases transfer _ Projection.left_universal with ⟨wl, rl, el⟩
  rcases transfer _ Projection.right_universal with ⟨wr, rr, er⟩
  rcases zero_pair_exists τ wz rz ez with ⟨z, hz⟩
  rcases succ_pair_exists τ ws rs es with ⟨s, hs⟩
  rcases left_pair_exists τ wl rl p el ⟨d, hd⟩ with ⟨l, hl⟩
  rcases right_pair_exists τ wr rr p er ⟨d, hd⟩ with ⟨r, hr⟩
  let P := fun f g => Formula.all (Pairing.body f g)
  let C := fun f g => Formula.all (Composition.body f g)
  let Z := fun f g => Formula.all (Recursion.zeroBody f g)
  let S := fun f g => Formula.all (Formula.all (Recursion.succBody f g))
  rcases binaryProof_exists U P (fun f g => Pairing.pair_universal.witness f g) n inclusion
    (fun f g => Pairing.pair_universal.witness_correct f g) with ⟨wp, hp⟩
  rcases binaryProof_exists U C (fun f g => Composition.universal.witness f g) n inclusion
    (fun f g => Composition.universal.witness_correct f g) with ⟨wc, hc⟩
  rcases binaryProof_exists U Z (fun f g => Recursion.zero_universal.witness f g) n inclusion
    (fun f g => Recursion.zero_universal.witness_correct f g) with ⟨wb, hb⟩
  rcases binaryProof_exists U S (fun f g => Recursion.succ_universal.witness f g) n inclusion
    (fun f g => Recursion.succ_universal.witness_correct f g) with ⟨wt, ht⟩
  let pp := binaryProof U P n wp
  let pc := binaryProof U C n wc
  let pb := binaryProof U Z n wb
  let pt := binaryProof U S n wt
  let trace := FOL.isProof.trace language τ U tr
  have checked := checkedProof_of_isProofOf U τ tr computes
  obtain_witness (τ)
    onPair, pairing from pair_pair_exists
    onComp, composition from comp_pair_exists
    onRec, recursion from rec_pair_exists
  let pairStep := fun f g => onPair p d (pp f g) (trace (pp f g)) f g
  let compStep := fun f g => onComp (pc f g) (trace (pc f g)) f g
  let recStep := fun f g => onRec p d (pb f g) (pt f g) (trace (pb f g)) (trace (pt f g)) f g
  let witness := Primrec.Code.fold z s l r pairStep compStep recStep
  have valid : ∀ e, e ≤ n → EquationProofPair τ e (witness e) := by
    apply Primrec.Code.fold_induction (fun e c => e ≤ n → EquationProofPair τ e c) _
      z s l r pairStep compStep recStep
    · decide
    · exact fun _ => hz
    · exact fun _ => hs
    · exact fun _ => hl
    · exact fun _ => hr
    · intro f g a b ha hb' bound
      have hf := le_trans _ _ _ (le_of_lt _ _ (Primrec.Code.left_lt_pair f g)) bound
      have hg := le_trans _ _ _ (le_of_lt _ _ (Primrec.Code.right_lt_pair f g)) bound
      exact pairing p d (pp f g) (trace (pp f g)) f g a b hd
        (checked (P f g) (pp f g) (hp f g hf hg)) (ha hf) (hb' hg)
    · intro f g a b ha hb' bound
      have hf := le_trans _ _ _ (le_of_lt _ _ (Primrec.Code.left_lt_comp f g)) bound
      have hg := le_trans _ _ _ (le_of_lt _ _ (Primrec.Code.right_lt_comp f g)) bound
      exact composition (pc f g) (trace (pc f g)) f g a b
        (checked (C f g) (pc f g) (hc f g hf hg)) (ha hf) (hb' hg)
    · intro f g a b ha hb' bound
      have hf := le_trans _ _ _ (le_of_lt _ _ (Primrec.Code.left_lt_rec f g)) bound
      have hg := le_trans _ _ _ (le_of_lt _ _ (Primrec.Code.right_lt_rec f g)) bound
      exact recursion p d (pb f g) (pt f g) (trace (pb f g)) (trace (pt f g)) f g a b hd
        (checked (Z f g) (pb f g) (hb f g hf hg))
        (checked (S f g) (pt f g) (ht f g hf hg)) (ha hf) (hb' hg)
  exact ⟨witness n, valid n (le_refl n)⟩

end EquationCompleteness

/-! ### Equation completeness -/

/-- If `U` extends PRA in `language` and `τ` computes its axiom checker, then for any program `f`,
PRA proves that `(eval f)(x) = y` implies provability in `U` of the evaluation equation on the
numerals for `x` and `y` (where `x` and `y` are variables of first-order PRA). -/
theorem equation_complete_of_subtheory (U : Nat → Nat → Nat) (τ : Nat) (tr : Nat → Nat)
    (f : Nat) :
    Primrec.ComputedBy₂ U τ tr →
    Subtheory language isAxiomOf U →
    (PRA ⊢ ∀ x y, (eval f)(x) = y → pr language τ ((evalEquationNum ${num f} x y))) := by
  intro computes inclusion
  rcases EquationCompleteness.equationProofPair_exists U τ tr f computes inclusion with ⟨c, h⟩
  exact EquationCompleteness.pr_evalEquationNum_of_pair τ f c h

theorem equation_complete (f : Nat) :
    (PRA ⊢ ∀ x y, (eval f)(x) = y →
      pr language isAxiomOf.code ((evalEquationNum ${num f} x y))) :=
  equation_complete_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace f
    isAxiomOf.computedBy (Subtheory.refl language isAxiomOf)

/-! ## Transitivity of provability -/

namespace ProvabilityTransitivity

/-! ### Existential introduction from two proofs -/

theorem provable_ex_of_instantiate (L : Nat) (T : Nat → Nat → Nat) : ∀ A B t,
    Formula.instantiate L A t = B →
    Provable L T B → Provable L T (Formula.ex A) := by
  intro A B t instanceEq hB
  let U := Formula.all (Formula.neg A)
  have negEq : Formula.instantiate L (Formula.neg A) t = Formula.neg B := by
    rw [Formula.instantiate_neg, instanceEq]
  have inst := Provable.instantiate L T (Formula.neg A) t
  rw [negEq] at inst
  have introduce := Provable.mp L T _ _ (Provable.imp_neg_swap L T U B) inst
  exact Provable.mp L T _ _ (Provable.ex_of_neg_all_neg L T A) (Provable.mp L T B _ introduce hB)

theorem provable_ex_of_conj_equal_app (L : Nat) (T : Nat → Nat → Nat) : ∀ j t y B A,
    Formula.instantiate L A t =
      Formula.conj (Formula.equal L (Term.app L j t) y) B →
    Provable L T (Formula.equal L (Term.app L j t) y) → Provable L T B →
    Provable L T (Formula.ex A) := by
  intro j t y B A instanceEq valid concluded
  exact provable_ex_of_instantiate L T A _ t instanceEq
    (Provable.conj' L T _ B valid concluded)

derive_fol_pra ProvabilityTransitivity.provable_ex_of_instantiate

derive_fol_pra (public := true) provable_ex_of_conj_equal_app as pr_ex_of_conj_equal_app

/-! ### The code of the provability sentence -/

theorem pr_num_eq_ex_proofOf (L T : Nat) : ∀ a,
    pr L T (num a) = Formula.ex (proofOf L T (num a) 1) := by
  intro a
  rw [pr, Substitution.shift_num, var_zero_language]

derive_fol_pra (public := true) pr_num_eq_ex_proofOf as pr_num_eq_ex_proofOf_inner

theorem eval_term_var_zero :
    (PRA ⊢ (eval Term.var.code)(pair(${num language}, 0)) = ${num 1}) := by
  let x := pair language 0
  have h := Term.var.computedBy x
  rw [unpairLeft_pair, unpairRight_pair, var_zero_language] at h
  have packed := eval_pair_num Term.var.code language 0
  rw [num_zero] at packed
  exact Evaluation.trans _ _ _ packed (eval_num_of_evaluates Term.var.code x 1 (Term.var.trace x) h)

theorem proofOf_eq_conj (L T : Nat) : ∀ t, proofOf L T t 1 =
    Formula.conj
      (Formula.equal language
        (Term.app language
          (Language.functionFamilyMember language 0 (FOL.isProof.code L T)) (Term.var language 0))
        (num 1))
      (Formula.equal language
        (Term.app language (Language.functionFamilyMember language 0 Proof.conclusion.code)
          (Term.var language 0))
        t) := by
  intro t
  rw [proofOf, num_succ 0, num_zero, var_zero_language]
  rfl

derive_fol_pra (public := true) proofOf_eq_conj as proofOf_eq_conj_inner

theorem eval_isProof_program_code (L T : Nat) :
    (PRA ⊢ (eval (FOL.isProof.code.code L T))(0) = ${num (FOL.isProof.code L T)}) := by
  have h := eval_num_of_evaluates (FOL.isProof.code.code L T) 0 (FOL.isProof.code L T)
    (FOL.isProof.code.trace L T 0) (FOL.isProof.code.computedBy L T 0)
  rw [num_zero] at h
  exact h

theorem eval_conclusion_program_code :
    (PRA ⊢ (eval Proof.conclusion.code.code)(0) = ${num Proof.conclusion.code}) := by
  have h := eval_num_of_evaluates Proof.conclusion.code.code 0 Proof.conclusion.code
    (Proof.conclusion.code.trace 0) (Proof.conclusion.code.computedBy 0)
  rw [num_zero] at h
  exact h

fol_def evalVarZeroEquation over PRA : term → term → term := fun e rhs =>
  (eval Formula.equal.code)(pair((eval language.code)(0), pair(
    (eval Term.app.code)(pair((eval language.code)(0), pair(
      (eval Language.functionFamilyMember.code)(pair((eval language.code)(0), pair(0, e))),
      (eval Term.var.code)(pair((eval language.code)(0), 0))))), rhs)))

fol_theorem proofOf_num_eq_conj (L T : Nat) : PRA ⊢ ∀ a,
    (eval (proofOf.code L T))(pair((eval num.code)(a), 1)) = (eval Formula.conj.code)(pair(
      evalEquation ${num (FOL.isProof.code L T)} ${num 1} (NumShift.numCode (1)),
      evalEquation ${num FOL.Proof.conclusion.code} ${num 1} (NumShift.numCode a))) := by
  pintro a
  ptrans (eval Formula.conj.code)(pair(
    evalVarZeroEquation ((eval (FOL.isProof.code.code L T))(0)) (NumShift.numCode
        (1)),
    evalVarZeroEquation ((eval Proof.conclusion.code.code)(0)) (NumShift.numCode a)))
  · pexact (proofOf_eq_conj_inner L T)(NumShift.numCode a)
  · prw [evalVarZeroEquation, evalEquation, evalApplication, evalSymbol,
        eval_isProof_program_code L T, eval_language_code, eval_term_var_zero,
        eval_conclusion_program_code]

/-! ### Substitution in the body of the provability formula -/

open FOL.PRA.NumShift Substitution

theorem instantiate_conj_eval_num : ∀ L e y f z p, L = language →
    Formula.instantiate L (Formula.conj (Formula.equal L (Term.app L
      (Language.functionFamilyMember L 0 e) 1) (num y)) (Formula.equal L (Term.app L
      (Language.functionFamilyMember L 0 f) 1) (num z))) (num p) =
      Formula.conj (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 e)
        (num p)) (num y)) (Formula.equal L (Term.app L (Language.functionFamilyMember L 0 f) (num
        p)) (num z)) := by
  intro L e y f z p languageEq
  rw [languageEq, instantiate_eq_substWithDepth, substWithDepth_conj, substWithDepth_equal,
    subst_eval, subst_var_zero_at_zero, Substitution.subst_num, substWithDepth_equal,
    subst_eval, subst_var_zero_at_zero, Substitution.subst_num, Substitution.shift_num]

derive_fol_pra instantiate_conj_eval_num as instantiate_conj_eval_num_inner

fol_theorem instantiate_conj_evalEquation : PRA ⊢ ∀ e y f z p,
    (eval Formula.instantiate.code)(pair(${num language}, pair(
      (eval Formula.conj.code)(pair(
        evalEquation e ${num 1} (numCode y),
        evalEquation f ${num 1} (numCode z))), numCode p))) =
    (eval Formula.conj.code)(pair(
      evalEquation e (numCode p) (numCode y),
      evalEquation f (numCode p) (numCode z))) := by
  pintro e y f z p
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
    (eval Formula.conj.code)(pair(
      evalEquation e (1) (numCode y),
      evalEquation f (1) (numCode z))), numCode p)))
  · prw [evalEquation, evalApplication, num_one]
  · papply instantiate_conj_eval_num_inner(${num language}, e, y, f, z, p)
    pexact Evaluation.symm _ _ eval_language_code

fol_theorem evalEquation_numCode_eq : PRA ⊢ ∀ k p y,
    evalEquation k (numCode p) (numCode y) = evalEquationNum k p y := by
  pintro k p y
  prw [evalEquation, evalApplication, evalSymbol, evalEquationNum, evalSymbolAtLanguage,
    syntaxLanguage, eval_const_language]

fol_theorem instantiate_conj_isProof_conclusion (L T : Nat) : PRA ⊢ ∀ a p,
    (eval Formula.instantiate.code)(pair(syntaxLanguage(), pair(
      (eval Formula.conj.code)(pair(
        evalEquation ${num (FOL.isProof.code L T)} ${num 1} (NumShift.numCode (1)),
        evalEquation ${num FOL.Proof.conclusion.code} ${num 1} (NumShift.numCode a))), (numCode
            p)))) =
    (eval Formula.conj.code)(pair(
      evalEquationNum ${num (FOL.isProof.code L T)} p (1),
      evalEquationNum ${num FOL.Proof.conclusion.code} p a)) := by
  pintro a p
  ptrans (eval Formula.instantiate.code)(pair(${num language}, pair(
    (eval Formula.conj.code)(pair(
      evalEquation ${num (FOL.isProof.code L T)} ${num 1} (NumShift.numCode (1)),
      evalEquation ${num FOL.Proof.conclusion.code} ${num 1} (NumShift.numCode a))), (numCode
          p))))
  · prw [syntaxLanguage, eval_const_language]
  · ptrans (eval Formula.conj.code)(pair(
      evalEquation ${num (FOL.isProof.code L T)} (numCode p) (numCode (1)),
      evalEquation ${num FOL.Proof.conclusion.code} (numCode p) (numCode a)))
    · pexact instantiate_conj_evalEquation(
        ${num (FOL.isProof.code L T)}, 1, ${num FOL.Proof.conclusion.code}, a, p)
    · prw [evalEquation_numCode_eq]

end ProvabilityTransitivity

/-! ### Transitivity of provability -/

open ProvabilityTransitivity

/-- If `U` extends PRA in `language` and `τ` computes its axiom checker, then PRA proves that
provability of a formula code `a` in `(L, T)` implies provability in `U` of the sentence asserting
that `a` is provable in `(L, T)` (where `a` is a variable of first-order PRA). -/
theorem pr_pr_of_subtheory (U : Nat → Nat → Nat) (τ : Nat) (tr : Nat → Nat) (L T : Nat) :
    Primrec.ComputedBy₂ U τ tr →
    Subtheory language isAxiomOf U →
    (PRA ⊢ ∀ a, pr L T a →
      pr language τ ((eval (pr.code L T))((eval num.code)(a)))) := by
  intro computes inclusion
  have accepts := equation_complete_of_subtheory U τ tr (FOL.isProof.code L T) computes inclusion
  have reader := equation_complete_of_subtheory U τ tr FOL.Proof.conclusion.code computes inclusion
  have bodyEquation := proofOf_num_eq_conj L T
  pintro a ⟨p, accepted, conclusion⟩
  phave instanceEq :
      (eval Formula.instantiate.code)(pair(syntaxLanguage(), pair(
        (eval (proofOf.code L T))(pair((eval num.code)(a), 1)),
        NumShift.numCode p))) =
      (eval Formula.conj.code)(pair(
        evalEquationNum ${num (FOL.isProof.code L T)} p (1),
        evalEquationNum ${num FOL.Proof.conclusion.code} p a))
  · prw [bodyEquation(a), (instantiate_conj_isProof_conclusion L T)(a, p)]
  phave sentenceProof : (pr language τ
      ((eval Formula.ex.code)((eval (proofOf.code L T))(pair((eval num.code)(a), 1))))) :=
    (pr_ex_of_conj_equal_app language τ)(
      evalSymbolAtLanguage ${num (FOL.isProof.code L T)}, NumShift.numCode p,
      NumShift.numCode (1), evalEquationNum ${num FOL.Proof.conclusion.code} p a,
      (eval (proofOf.code L T))(pair((eval num.code)(a), 1)))[instanceEq,
      accepts(p, 1)[accepted], reader(p, a)[conclusion]]
  pcases sentenceProof with ⟨q, valid, concludes⟩
  pexists q
  pconstructor
  · pexact valid
  · prw [concludes, pr_num_eq_ex_proofOf_inner L T]

/-- **The second Hilbert–Bernays–Löb provability condition** with an extension `U` of PRA in
`language` (with axiom-checker code `τ`) as the outer theory and `(L, T)` as the inner theory.
When `L = language` and `T = τ`, this gives `PRA ⊢ pr language τ (num A) →
pr language τ (num (pr language τ (num A)))`. -/
theorem pr_pr_num_of_subtheory (U : Nat → Nat → Nat) (τ : Nat) (tr : Nat → Nat)
    (L T A : Nat) :
    Primrec.ComputedBy₂ U τ tr →
    Subtheory language isAxiomOf U →
    (PRA ⊢ pr L T ${num A} → pr language τ ${num (pr L T (num A))}) := by
  intro computes inclusion
  have numValue := eval_num_of_evaluates num.code A (num A) (num.trace A) (num.computedBy A)
  have prValue := eval_num_of_evaluates (pr.code L T) (num A) (pr L T (num A))
    (pr.trace L T (num A)) (pr.computedBy L T (num A))
  pintro h
  pcases (pr_pr_of_subtheory U τ tr L T computes inclusion)(${num A})[h] with
    ⟨q, accepted, conclusion⟩
  pexists q
  pconstructor
  · pexact accepted
  · prw [conclusion, numValue, prValue]

theorem pr_pr (L T : Nat) :
    (PRA ⊢ ∀ a, pr L T a →
      pr language isAxiomOf.code ((eval (pr.code L T))((eval num.code)(a)))) :=
  pr_pr_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace L T
    isAxiomOf.computedBy (Subtheory.refl language isAxiomOf)

/-- **The second Hilbert–Bernays–Löb provability condition** with the first-order theory of PRA as
the outer theory. -/
theorem pr_pr_num (L T A : Nat) :
    (PRA ⊢ pr L T ${num A} → pr language isAxiomOf.code ${num (pr L T (num A))}) :=
  pr_pr_num_of_subtheory isAxiomOf isAxiomOf.code isAxiomOf.trace L T A
    isAxiomOf.computedBy (Subtheory.refl language isAxiomOf)

end

end FOL.PRA
