module

public import PRAProver.Library.FOL.PRA.Derive.Command

/-!
# Natural number theorems in first-order PRA

The deriver translates arithmetic, pairing, and sequence theorems into first-order PRA.
The pairing lemmas relate the derived arithmetic programs to the primitive tuple operations.
-/

pra

namespace FOL.PRA

derive_fol_pra sub_succ as sub_succ

derive_fol_pra eq_symm pred_sub pred_succ

derive_fol_pra succ_sub_succ as succ_sub_succ

derive_fol_pra eq_zero_or_ne_zero add_succ succ_add zero_add one_add add_sub_self_right
  succ_sub_self eq_trans eq_congr zero_or_succ_pred succ_pred sub_add_of_ne_zero le_antisymm
  sub_self le_refl sub_add zero_sub le_add_right le_of_add_eq add_comm lt_or_eq_of_le le_total

derive_fol_pra le_of_not_lt not_lt_zero DecidedBy.em and_congr imp_congr iff_symm bool_eq_one imp_id
  iff_refl DecidedBy.of_eq_one band_zero ite_of_ne_zero band_of_ne_zero isPos_bool band_bool
  eqb_bool isPos_eq_zero isPos_eq_one zero_ne_succ band_eq_one band_eq_one_of_bool isZero_bool

derive_fol_pra leb_bool isZero_eq_one leb_eq_one eqb_eq_one decidedBy_eqb succ_le_succ lt_succ
  add_assoc sub_add_cancel_of_le le_iff_exists_add le_trans le_succ_self le_of_lt lt_succ_iff
  ite_zero findBelow_succ ite_succ findBelow_succ_of_eq bool_eq_zero eqb_eq_zero

derive_fol_pra findBelow_succ_of_ne findBelow_min findBelow_le_of_witness not_lt_self le_succ_of_le
  findBelow_le findBelow_spec lt_of_lt_of_le findBelow_eq le_add_left le_triangular ltb_bool
  ltb_eq_one decidedBy_ltb isZero_zero isZero_eq_zero leb_eq_zero ltb_eq_zero not_le_of_lt

derive_fol_pra monotone_of_succ triangular_succ add_zero add_le_add_left add_lt_add_left
  lt_of_not_le pos_of_ne_zero triangular_step triangular_mono diagonal_unique diagonal_pair

derive_fol_pra _root_.unpairLeft_pair as eval_unpairLeft_pair

derive_fol_pra _root_.unpairRight_pair as eval_unpairRight_pair

derive_fol_pra triangular_zero zero_le lt_succ_self lt_of_le_of_lt diagonal_lt diagonal_bounds
  add_right_cancel add_left_cancel le_of_add_le_add_left lt_of_add_lt_add_left
  unpairLeft_le_diagonal

derive_fol_pra _root_.pair_unpair as eval_pair_unpair

derive_fol_pra _root_.left_le_pair as left_le_pair

derive_fol_pra _root_.right_le_pair as right_le_pair

derive_fol_pra sub_le

derive_fol_pra _root_.unpairLeft_le as unpairLeft_le

derive_fol_pra _root_.unpairRight_le as unpairRight_le

derive_fol_pra _root_.pair_lt_of_sum_lt as pair_lt_of_sum_lt

derive_fol_pra pair_zero_succ_eq pair_succ_eq

derive_fol_pra (public := true) _root_.eq_pair_of_equations as eq_pair_of_equations

/-- The identity instruction returns its input. -/
fol_theorem eval_id : PRA ⊢ ∀ x, (eval Primrec.Code.id)(x) = x := by
  have code : Primrec.Code.id = Primrec.Code.pair Primrec.Code.left Primrec.Code.right := rfl
  rw [code]
  pintro x
  ptrans pair((eval Primrec.Code.left)(x), (eval Primrec.Code.right)(x))
  · pexact (PRA.eval_pair Primrec.Code.left Primrec.Code.right)(x)
  · pexact PRA.pair_eval_left_right(x)

/-- The arithmetic pairing program computes the primitive pair of its arguments. -/
fol_theorem pair_value : PRA ⊢ ∀ x y, (eval pair.code)(pair(x, y)) = pair(x, y) := by
  have law : PRA ⊢ ∀ x y, (eval Primrec.Code.id)(pair(x, y)) = (eval pair.code)(pair(x, y)) := by
    papply (FOL.PRA.eq_pair_of_equations Primrec.Code.id)()
    · prw [FOL.PRA.eval_id, PRA.pair_zero_zero]
    · pintro n
      prw [FOL.PRA.eval_id, PRA.pair_zero_succ]
    · pintro x y
      prw [FOL.PRA.eval_id, PRA.pair_succ]
  pintro x y
  prw [← law(x, y), FOL.PRA.eval_id]

/-- Pairing the outputs of the two arithmetic projections recovers their input. -/
fol_theorem pair_eval_unpair : PRA ⊢ ∀ x,
    pair((eval unpairLeft.code)(x), (eval unpairRight.code)(x)) = x := by
  pintro x
  ptrans (eval pair.code)(pair((eval unpairLeft.code)(x), (eval unpairRight.code)(x)))
  · pexact eq_symm[FOL.PRA.pair_value((eval unpairLeft.code)(x), (eval unpairRight.code)(x))]
  · pexact FOL.PRA.eval_pair_unpair(x)

/-- The arithmetic left projection agrees with the left instruction on every input. -/
fol_theorem unpairLeft_value : PRA ⊢ ∀ x,
    (eval unpairLeft.code)(x) = (eval Primrec.Code.left)(x) := by
  pintro x
  psymm
  ptrans (eval Primrec.Code.left)(pair((eval unpairLeft.code)(x), (eval unpairRight.code)(x)))
  · pcongr
    pexact eq_symm[FOL.PRA.pair_eval_unpair(x)]
  · pexact PRA.eval_left((eval unpairLeft.code)(x), (eval unpairRight.code)(x))

/-- The arithmetic right projection agrees with the right instruction on every input. -/
fol_theorem unpairRight_value : PRA ⊢ ∀ x,
    (eval unpairRight.code)(x) = (eval Primrec.Code.right)(x) := by
  pintro x
  psymm
  ptrans (eval Primrec.Code.right)(pair((eval unpairLeft.code)(x), (eval unpairRight.code)(x)))
  · pcongr
    pexact eq_symm[FOL.PRA.pair_eval_unpair(x)]
  · pexact PRA.eval_right((eval unpairLeft.code)(x), (eval unpairRight.code)(x))

namespace Sequence

derive_fol_pra Sequence.head_cons

derive_fol_pra Sequence.get_cons_zero as get_cons_zero

derive_fol_pra iter_succ iter_succ_apply Sequence.tail_cons Sequence.drop_cons

derive_fol_pra Sequence.get_cons_succ as get_cons_succ

derive_fol_pra Sequence.length_le_of_drop Sequence.tail_le_pred le_of_add_le_add_right
  sub_le_sub_right Sequence.drop_le_sub Sequence.drop_self Sequence.length_le_code
  Sequence.drop_length Sequence.length_eq Sequence.drop_zero Sequence.cons_ne_nil

derive_fol_pra Sequence.drop_ne_nil

derive_fol_pra Sequence.length_cons as length_cons

derive_fol_pra Sequence.rget_eq_get

derive_fol_pra Sequence.rget_cons_length as rget_cons_length

derive_fol_pra succ_sub_of_le

derive_fol_pra Sequence.rget_cons as rget_cons

end Sequence

derive_fol_pra band_eq_one_of_eq_one as band_eq_one_of_eq_one_inner

end FOL.PRA

/-! ## Arithmetic used in the coding of first-order syntax -/

derive_fol_pra eqb_self ite_eqb_of_eq_zero mul_succ add_right_comm succ_mul zero_mul one_mul
  mul_comm add_add_add_comm mul_add_right_distrib mul_add_left_distrib mul_le_mul_left
  mul_le_mul_right le_mul_of_pos ite_self ite_mono le_ite add_sub_self_left sub_zero mul_zero

derive_fol_pra div_of_ne_zero div_bounds div_mod div_mod_unique mod_mul_add_of_lt div_mul_add_of_lt
  ltb_eq_zero_of_ge Sequence.generate_succ Sequence.length_generate Sequence.rget_generate
  Tuple.map_zero sub_le_sub_left ne_zero_of_pos sub_lt_of_pos Tuple.map_congr_of_get_eq

derive_fol_pra iter_invariant Tuple.get_le Tuple.map_one Sequence.length_nil mod_zero mod_mul
  div_mul add_lt_add_right pair_lt_left ite_ltb_mod_mul_add_of_lt Tuple.map_two mul_one
  allBelow_succ allBelow_bool allBelow_succ_iff strong_induction allBelow_elim

derive_fol_pra strong_induction_of_bool strong_induction_pair_of_bool sub_le_iff sub_lt_iff
  ite_ltb_mod_eq_self_of_lt_add mod_lt le_zero eq_zero_of_lt_one add_le_add_right pair_lt_right
  pair_mono eq_congr₂ isPos_zero Tuple.map_congr ltb_zero_succ bnot_eq_zero bnot_eq_one bnot_bool

derive_fol_pra allBelow_intro anyBelow_eq_zero imp_trans or_congr

end
