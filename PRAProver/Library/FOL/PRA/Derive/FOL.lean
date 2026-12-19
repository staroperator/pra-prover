module

public import PRAProver.Library.FOL.PRA.Derive.Nat

/-!
# First-order syntax and proof verification inside PRA

These translations let first-order PRA reason about the encoded syntax of arbitrary
first-order languages. The provability proofs use them to construct terms and formulas
and verify logical axiom instances.
-/

pra

namespace FOL.PRA

derive_fol_pra FOL.isLogicalAxiomOf_instantiation as instantiation_accepted

derive_fol_pra FOL.Formula.right_lt_imp as formula_right_lt_imp

derive_fol_pra FOL.Formula.le_equal_left as formula_le_equal_left

derive_fol_pra FOL.Term.args_lt_app as term_args_lt_app

end FOL.PRA

namespace FOL.PRA.NumShift

derive_fol_pra FOL.Term.head_app as term_head_app

derive_fol_pra FOL.Term.arg_app as term_arg_app

end FOL.PRA.NumShift

namespace FOL.PRA

derive_fol_pra FOL.isLogicalAxiomOf_implication as implication_accepted

derive_fol_pra FOL.isLogicalAxiomOf_implicationDistribution as distribution_accepted

derive_fol_pra FOL.Formula.left_lt_imp as formula_left_lt_imp

end FOL.PRA

namespace FOL.PRA.EqualityRules

derive_fol_pra FOL.isLogicalAxiomOf_functionCongruence as function_congruence_accepted

derive_fol_pra FOL.Formula.equalPremises_one as equalPremises_one_inner

derive_fol_pra FOL.Formula.equalPremises_two as equalPremises_two_inner

end FOL.PRA.EqualityRules

namespace FOL.PRA.Pair

derive_fol_pra FOL.Formula.body_lt_all as body_lt_all_inner

end FOL.PRA.Pair

/-! ## Proof codes -/

derive_fol_pra FOL.Proof.rule_mp FOL.Proof.conclusion_mp FOL.Proof.premises_mp FOL.Proof.left_lt_mp
  FOL.Proof.right_lt_mp FOL.Proof.rec_mp FOL.isProof_mp_eq FOL.isProof_mp FOL.Proof.rule_axiom
  FOL.Proof.conclusion_axiom FOL.Proof.premises_axiom FOL.Proof.rec_axiom FOL.isProof_axiom_eq

derive_fol_pra FOL.isProof_axiom

/-! ## Substitution in terms and formulas -/

derive_fol_pra FOL.Term.shift_eq_subst_shiftSubst FOL.Term.const_of_lt FOL.Term.rec_const
  FOL.Term.subst_const FOL.Language.isConstant_of_lt FOL.Language.constants_make
  FOL.Term.constants_le_app FOL.Term.rec_app FOL.Term.rec_app_one FOL.Term.subst_app_one

derive_fol_pra FOL.Language.isFunction_of_lt FOL.Language.functions_make
  FOL.Language.functionSymbolArity_of_lt FOL.Formula.head_equal FOL.Formula.arg_equal
  FOL.Formula.recWithDepth_equal FOL.Formula.substWithDepth_equal FOL.Formula.head_all

derive_fol_pra FOL.Formula.arg_all FOL.Formula.binder_rank_lt FOL.Formula.recWithDepth_all
  FOL.Formula.substWithDepth_all FOL.Formula.head_imp FOL.Formula.arg_imp
  FOL.Formula.recWithDepth_imp FOL.Formula.substWithDepth_imp FOL.Formula.head_conj

derive_fol_pra FOL.Formula.arg_conj FOL.Formula.left_lt_conj FOL.Formula.right_lt_conj
  FOL.Formula.recWithDepth_conj FOL.Formula.substWithDepth_conj FOL.Formula.recWithDepth_falsum
  FOL.Formula.substWithDepth_falsum FOL.Language.isFunction_familyMember

derive_fol_pra FOL.Language.functionFamilies_make FOL.Language.functionSymbolArity_familyMember
  FOL.Term.rec_app_two FOL.Term.subst_app_two FOL.Term.constants_le_var FOL.Term.head_var
  FOL.Term.arg_var FOL.Term.rec_var FOL.Term.subst_var FOL.Language.constantFamilyCount_make

derive_fol_pra FOL.Term.instantiateAt_below

/-! ## Logical axioms and propositional rules -/

derive_fol_pra FOL.isLogicalAxiomOf_transitivity FOL.isLogicalAxiomOf_symmetry
  FOL.isLogicalAxiomOf_reflexivity FOL.Provable.mp FOL.Provable.axiom
  FOL.isLogicalAxiomOf_existentialIntro FOL.Provable.ex_of_neg_all_neg

derive_fol_pra FOL.Provable.implicationDistribution FOL.Provable.implication
  FOL.Provable.imp_of_provable FOL.Provable.imp_mono_right_of_provable
  FOL.Provable.imp_trans_of_provable FOL.Provable.imp_swap FOL.Provable.imp_mono_right

derive_fol_pra FOL.Provable.imp_neg_swap FOL.Provable.instantiate

/-! ## Induction on syntax and instantiation -/

derive_fol_pra FOL.Formula.cases FOL.Formula.left_lt_disj FOL.Formula.right_lt_disj
  FOL.Formula.ex_rank_lt FOL.Formula.inductionWithDepth_of_bool FOL.Formula.induction_eq
  FOL.Formula.recWithDepth_verum FOL.Formula.substWithDepth_verum FOL.Term.cases

derive_fol_pra FOL.Term.induction_of_bool FOL.Term.induction_eq FOL.Term.subst_app
  FOL.Term.subst_congr FOL.Formula.head_rel FOL.Formula.relationIndex_rel FOL.Formula.arg_rel
  FOL.Formula.recWithDepth_rel FOL.Formula.substWithDepth_rel FOL.Formula.head_disj

derive_fol_pra FOL.Formula.arg_disj FOL.Formula.recWithDepth_disj FOL.Formula.substWithDepth_disj
  FOL.Formula.head_ex FOL.Formula.arg_ex FOL.Formula.recWithDepth_ex FOL.Formula.substWithDepth_ex
  FOL.Formula.substWithDepth_congr FOL.liftSubst_of_lt FOL.liftSubst_of_le FOL.consSubst_zero

derive_fol_pra FOL.Term.instantiateAt_above FOL.consSubst_succ FOL.shiftSubst_zero
  FOL.Term.shift_var FOL.Term.instantiateAt_eq_liftSubst FOL.Formula.instantiate_eq_subst
  FOL.Formula.subst_imp FOL.Formula.subst_falsum FOL.Formula.instantiate_neg

derive_fol_pra FOL.isLogicalAxiomOf_conjunctionIntro FOL.Provable.conj_intro FOL.Provable.conj'

end
