module

public import PRAProver.Library.FOL.Arithmetic.Incompleteness.Provability
public import PRAProver.Library.FOL.Common.Subtheory
public import PRAProver.Library.FOL.PRA.Provability.D2
meta import PRAProver.Library.Tactic.Witness.Scoped

/-!
# The second provability condition for arithmetic

First-order PRA can verify that an arithmetic theory `U` extending Robinson arithmetic (Q)
proves the arithmetic provability statement for each theorem of a theory with language code
`L` and axiom checker code `T`.

- `PRA.pr_mono_of_Q_subtheory` replaces each use of a Q axiom by its fixed proof in `U`.
- `PRA.Computation.computes_exists` supplies a program that constructs computation trees and
  a proof in first-order PRA that the trees certify the program's values.
- `PRA.pr_pr_of_Q_subtheory` applies Q's representation theorem to the programs that check a proof
  and read its conclusion. `PRA.pr_pr_num_of_Q_subtheory` specializes this result to a numeral.
-/

namespace FOL

set_option pra.maxDepth 8192

pra

/-! ## Provability in extensions of Q -/

namespace Q

open ArithmeticBase

theorem isProofOf_of_branch (L : Nat) (U : Nat → Nat → Nat) : ∀ A B p q tag rest,
    IsProofOf L U B p → (¬ rest = 0 → IsProofOf L U A q) →
    ¬ bor (band tag (eqb A B)) rest = 0 → IsProofOf L U A (ite (eqb A B) p q) := by
  intro A B p q tag rest first next accepted
  by_cases h : A = B
  · rw [h, eqb_self, ite_succ]
    exact first
  · have ne := and_right (eqb_eq_zero A B) h
    rw [ne, ite_zero]
    apply next
    intro empty
    exact accepted (and_right (bor_eq_zero _ _) ⟨and_right (band_eq_zero _ _) (or_right ne), empty⟩)

theorem subtheory_of_axioms (L : Nat) (T U : Nat → Nat → Nat) :
    (∀ A w, T A w = 1 → isAxiomOf A w = 1) →
    Provable L U succ_ne_zero.formula → Provable L U succ_injective.formula →
    Provable L U add_zero.formula → Provable L U add_succ.formula →
    Provable L U mul_zero.formula → Provable L U mul_succ.formula →
    Provable L U lt_iff_exists_add.formula → Provable L U zero_or_succ.formula →
    Subtheory L T U := by
  rintro included ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩ ⟨s, hs⟩ ⟨t, ht⟩ ⟨u, hu⟩ ⟨v, hv⟩ ⟨z, hz⟩
  let base := fun A =>
    ite (eqb A succ_ne_zero.formula) p (ite (eqb A succ_injective.formula) q
      (ite (eqb A add_zero.formula) r (ite (eqb A add_succ.formula) s
        (ite (eqb A mul_zero.formula) t (ite (eqb A mul_succ.formula) u
          (ite (eqb A lt_iff_exists_add.formula) v 0))))))
  apply subtheory_of_isProofOf L T U
    (fun A w => ite (ArithmeticBase.isAxiomOf A w) (base A) (ite (eqb A zero_or_succ.formula) z 0))
  intro A w h
  have accepted := included A w h
  rw [Q.isAxiomOf, bor_eq_one] at accepted
  have step := isProofOf_of_branch L U A
  have empty : ¬ 0 = 0 → IsProofOf L U A 0 := fun ne => false_elim (ne rfl)
  by_cases parent : ArithmeticBase.isAxiomOf A w = 0
  · rw [parent, ite_zero]
    rcases accepted with bad | last
    · exact false_elim (bad parent)
    · exact step _ _ _ _ _ hz empty last
  · rw [ite_of_ne_zero _ _ _ parent]
    rw [ArithmeticBase.isAxiomOf] at parent
    exact step _ _ _ _ _ hp (step _ _ _ _ _ hq (step _ _ _ _ _ hr (step _ _ _ _ _ hs
      (step _ _ _ _ _ ht (step _ _ _ _ _ hu (step _ _ _ _ _ hv empty)))))) parent

end Q

namespace PRA

derive_primrec Proof.gen Proof.hypothesis Proof.replace

derive_fol_pra pair_injective strong_induction_eq FOL.Proof.replace_axiom FOL.Proof.rule_hypothesis
  FOL.Proof.conclusion_hypothesis FOL.Proof.premises_hypothesis FOL.Proof.rec_hypothesis
  FOL.Proof.replace_hypothesis FOL.Proof.replace_mp FOL.Proof.rule_gen FOL.Proof.conclusion_gen

derive_fol_pra FOL.Proof.premises_gen FOL.Proof.premise_lt_gen FOL.Proof.rec_gen
  FOL.Proof.replace_gen FOL.isProof_gen_eq FOL.isProof_gen FOL.IsProofOf.gen ite_bool zero_bool
  FOL.isProof_bool FOL.isProof_node_eq FOL.isProof_zero FOL.isProof_cases FOL.isProofOf_replace

derive_fol_pra FOL.subtheory_of_isProofOf bor_zero bor_of_ne_zero bor_eq_zero band_eq_zero
  FOL.Q.isProofOf_of_branch bor_eq_one

derive_fol_pra (public := true) Q.subtheory_of_axioms as pr_mono_of_Q_axioms

/-- If `U` extends Q in the language of arithmetic and `u` computes its axiom-witness checker,
first-order PRA proves that every theorem of Q is provable in `U`. -/
theorem pr_mono_of_Q_subtheory (U : Nat → Nat → Nat) (u : Nat) (tr : Nat → Nat) :
    Primrec.ComputedBy₂ U u tr → Subtheory Arithmetic.language Q.isAxiomOf U →
    (PRA ⊢ ∀ a, pr Arithmetic.language Q.isAxiomOf.code a → pr Arithmetic.language u a) := by
  intro computes inclusion
  have accept : ∀ A e t, Primrec.Computation.Evaluates e 0 A t → (Q ⊢ ${A}) →
      (PRA ⊢ ∃ p, proofOf Arithmetic.language u ((eval e)(0)) p) := by
    intro A e t he h
    have eq := eval_num_of_evaluates e 0 A t he
    rw [num_zero] at eq
    prw [eq]
    pcases (pr_of_provable Arithmetic.language U u tr computes A (inclusion A h)) with ⟨p, hp⟩
    pexact ⟨p, hp⟩
  papply (pr_mono_of_Q_axioms Arithmetic.language Q.isAxiomOf.code u)
  · pintro a w h
    pexact h
  · refine accept _ _ _ (ArithmeticBase.succ_ne_zero.formula.computedBy 0) ?_
    pexact ArithmeticBase.succ_ne_zero
  · refine accept _ _ _ (ArithmeticBase.succ_injective.formula.computedBy 0) ?_
    pexact ArithmeticBase.succ_injective
  · refine accept _ _ _ (ArithmeticBase.add_zero.formula.computedBy 0) ?_
    pexact ArithmeticBase.add_zero
  · refine accept _ _ _ (ArithmeticBase.add_succ.formula.computedBy 0) ?_
    pexact ArithmeticBase.add_succ
  · refine accept _ _ _ (ArithmeticBase.mul_zero.formula.computedBy 0) ?_
    pexact ArithmeticBase.mul_zero
  · refine accept _ _ _ (ArithmeticBase.mul_succ.formula.computedBy 0) ?_
    pexact ArithmeticBase.mul_succ
  · refine accept _ _ _ (ArithmeticBase.lt_iff_exists_add.formula.computedBy 0) ?_
    pexact ArithmeticBase.lt_iff_exists_add
  · refine accept _ _ _ (Q.zero_or_succ.formula.computedBy 0) ?_
    pexact Q.zero_or_succ

/-! ## Computation trees in first-order PRA

For each program `e` we construct a program `t` that returns a computation tree for `e` on
the same input. Each node records the program, input, output and two subtrees. In a primitive
recursion the left subtree records the preceding stage and the right subtree records the step.
-/

namespace Computation

derive_primrec Primrec.Computation.node

open Primrec.Computation
open EquationCompleteness

/-- The first-order translation of `Primrec.Computation.Evaluates e x y t`. -/
fol_def evaluates over PRA (e : Nat) : term → term → term → formula := fun x y t =>
  (eval isValid.code)(t) = 1 ∧
  (eval program.code)(t) = (eval (Primrec.Code.const e))(0) ∧
  (eval input.code)(t) = x ∧
  (eval output.code)(t) = y

fol_def computes over PRA (e t : Nat) : formula := ∀ x, evaluates e x (eval e)(x) (eval t)(x)

theorem eval_closed (e a t : Nat) : Evaluates e 0 a t →
    (PRA ⊢ (eval (Primrec.Code.const a))(0) = (eval e)(0)) := by
  intro he
  have h := eval_num_of_evaluates e 0 a t he
  rw [num_zero] at h
  prw [constant_value a, h]

theorem eval_binary (e a b c t : Nat) : Evaluates e (pair a b) c t →
    (PRA ⊢ (eval (Primrec.Code.const c))(0) =
      (eval e)(pair((eval (Primrec.Code.const a))(0), (eval (Primrec.Code.const b))(0)))) := by
  intro he
  prw [constant_value c, constant_value a, constant_value b,
    eval_pair_num_of_evaluates e a b c t he]

def nodeProgram (e x y l r : Nat) : Nat :=
  Primrec.Code.comp node.code (Primrec.Code.pair (Primrec.Code.const e)
    (Primrec.Code.pair x (Primrec.Code.pair y (Primrec.Code.pair l r))))

fol_theorem eval_nodeProgram (e x y l r : Nat) : PRA ⊢ ∀ z,
    (eval (nodeProgram e x y l r))(z) =
      (eval node.code)(pair((eval (Primrec.Code.const e))(0), pair((eval x)(z),
        pair((eval y)(z), pair((eval l)(z), (eval r)(z)))))) := by
  rw [nodeProgram]
  pintro z
  prw [eval_comp_pair node.code (Primrec.Code.const e)
    (Primrec.Code.pair x (Primrec.Code.pair y (Primrec.Code.pair l r))),
    PRA.eval_pair x (Primrec.Code.pair y (Primrec.Code.pair l r)),
    PRA.eval_pair y (Primrec.Code.pair l r), PRA.eval_pair l r,
    constant_value e, constant_value e]

derive_fol_pra Primrec.Computation.program_node Primrec.Computation.input_node
  Primrec.Computation.output_node Primrec.Computation.childLeft_node
  Primrec.Computation.childRight_node Primrec.Computation.childLeft_lt_node

derive_fol_pra Primrec.Computation.childRight_lt_node Primrec.Computation.isValid_node
  Primrec.Computation.evaluates_node

derive_fol_pra Primrec.Computation.evaluates_zero as evaluates_zero_inner

derive_fol_pra Primrec.Computation.evaluates_succ as evaluates_succ_inner

derive_fol_pra Primrec.Computation.checkNode_left isPos_succ

derive_fol_pra Primrec.Computation.evaluates_left as evaluates_left_inner

derive_fol_pra Primrec.Computation.checkNode_right

derive_fol_pra Primrec.Computation.evaluates_right as evaluates_right_inner

def leaf (e : Nat) : Nat :=
  nodeProgram e Primrec.Code.id e Primrec.Code.zero Primrec.Code.zero

theorem computes_leaf (e : Nat) : PRA ⊢
    (∀ x, (evaluates e x (eval e)(x)
      (eval node.code)(pair((eval (Primrec.Code.const e))(0), pair(x,
        pair((eval e)(x), pair(0, 0))))))) → computes e (leaf e) := by
  rw [leaf]
  pintro h x
  prw [eval_nodeProgram e Primrec.Code.id e Primrec.Code.zero Primrec.Code.zero,
    eval_id, PRA.eval_zero]
  pexact h(x)

theorem computes_zero : PRA ⊢ computes Primrec.Code.zero (leaf Primrec.Code.zero) := by
  papply (computes_leaf Primrec.Code.zero)
  pintro x
  have eq := eval_closed _ _ _ (Primrec.Code.zero.computedBy 0)
  prw [evaluates, eq, PRA.eval_zero]
  pexact evaluates_zero_inner(x)

theorem computes_succ : PRA ⊢ computes Primrec.Code.succ (leaf Primrec.Code.succ) := by
  papply (computes_leaf Primrec.Code.succ)
  pintro x
  have eq := eval_closed _ _ _ (Primrec.Code.succ.computedBy 0)
  prw [evaluates, eq, PRA.eval_succ]
  pexact evaluates_succ_inner(x)

theorem computes_left : PRA ⊢ computes Primrec.Code.left (leaf Primrec.Code.left) := by
  papply (computes_leaf Primrec.Code.left)
  pintro x
  have eq := eval_closed _ _ _ (Primrec.Code.left.computedBy 0)
  prw [evaluates, eq, ← unpairLeft_value]
  pexact evaluates_left_inner(x)

theorem computes_right : PRA ⊢ computes Primrec.Code.right (leaf Primrec.Code.right) := by
  papply (computes_leaf Primrec.Code.right)
  pintro x
  have eq := eval_closed _ _ _ (Primrec.Code.right.computedBy 0)
  prw [evaluates, eq, ← unpairRight_value]
  pexact evaluates_right_inner(x)

derive_fol_pra Primrec.Code.tag_binary Primrec.Code.tag_pair Primrec.Code.args_binary
  Primrec.Code.args_pair

derive_fol_pra Primrec.Computation.evaluates_pair as evaluates_pair_inner

derive_fol_pra Primrec.Code.tag_comp Primrec.Code.args_comp

derive_fol_pra Primrec.Computation.evaluates_comp as evaluates_comp_inner

derive_fol_pra Primrec.Code.tag_rec Primrec.Code.args_rec

derive_fol_pra Primrec.Computation.evaluates_rec_zero as evaluates_rec_zero_inner

derive_fol_pra Primrec.Computation.evaluates_rec_succ as evaluates_rec_succ_inner

theorem computes_pair (a b l r : Nat) : PRA ⊢ computes a l → computes b r →
    computes (Primrec.Code.pair a b) (nodeProgram (Primrec.Code.pair a b)
      Primrec.Code.id (Primrec.Code.pair a b) l r) := by
  let e := Primrec.Code.pair a b
  have h := Primrec.Code.pair.computedBy (pair a b)
  rw [unpairLeft_pair, unpairRight_pair] at h
  have eq := eval_binary _ a b _ _ h
  pintro hl hr x
  phave proof := evaluates_pair_inner((eval (Primrec.Code.const a))(0),
    (eval (Primrec.Code.const b))(0), x, (eval a)(x), (eval b)(x),
    (eval l)(x), (eval r)(x))[hl(x), hr(x)]
  prw [← eq, pair_value] at proof
  prw [eval_nodeProgram e Primrec.Code.id e l r, eval_id, PRA.eval_pair a b]
  pexact proof

theorem computes_comp (a b l r : Nat) : PRA ⊢ computes a l → computes b r →
    computes (Primrec.Code.comp a b) (nodeProgram (Primrec.Code.comp a b)
      Primrec.Code.id (Primrec.Code.comp a b) r (Primrec.Code.comp l b)) := by
  let e := Primrec.Code.comp a b
  have h := Primrec.Code.comp.computedBy (pair a b)
  rw [unpairLeft_pair, unpairRight_pair] at h
  have eq := eval_binary _ a b _ _ h
  pintro hl hr x
  phave proof := evaluates_comp_inner((eval (Primrec.Code.const a))(0),
    (eval (Primrec.Code.const b))(0), x, (eval b)(x), (eval a)((eval b)(x)),
    (eval r)(x), (eval l)((eval b)(x)))[hr(x), hl((eval b)(x))]
  prw [← eq] at proof
  prw [eval_nodeProgram e Primrec.Code.id e r (Primrec.Code.comp l b),
    eval_id, PRA.eval_comp a b, PRA.eval_comp l b]
  pexact proof

open Primrec.Code

def previous : Nat := comp right right

def counter : Nat := comp left right

def recInput (e : Nat) : Nat := Primrec.Code.pair left
  (Primrec.Code.pair counter (comp e (Primrec.Code.pair left counter)))

def recProgram (e a b l r : Nat) : Nat :=
  rec (nodeProgram e (Primrec.Code.pair Primrec.Code.id Primrec.Code.zero) a l Primrec.Code.zero)
    (nodeProgram e (Primrec.Code.pair left (comp succ counter))
      (comp b (recInput e)) previous (comp r (recInput e)))

fol_theorem eval_counter : PRA ⊢ ∀ x i t,
    (eval counter)(pair(x, pair(i, t))) = i := by
  rw [counter]
  pintro x i t
  prw [PRA.eval_comp left right, PRA.eval_right, PRA.eval_left]

fol_theorem eval_previous : PRA ⊢ ∀ x i t,
    (eval previous)(pair(x, pair(i, t))) = t := by
  rw [previous]
  pintro x i t
  prw [PRA.eval_comp right right, PRA.eval_right, PRA.eval_right]

fol_theorem eval_recInput (e : Nat) : PRA ⊢ ∀ x i t,
    (eval (recInput e))(pair(x, pair(i, t))) = pair(x, pair(i, (eval e)(pair(x, i)))) := by
  rw [recInput]
  pintro x i t
  let c := counter
  prw [PRA.eval_pair left (Primrec.Code.pair c (comp e (Primrec.Code.pair left c))),
    PRA.eval_pair c (comp e (Primrec.Code.pair left c)), eval_comp_pair e left c,
    eval_counter, PRA.eval_left]

theorem computes_rec (a b l r : Nat) : PRA ⊢ computes a l → computes b r →
    computes (rec a b) (recProgram (rec a b) a b l r) := by
  let e := rec a b
  rw [recProgram]
  let u := Primrec.Code.pair Primrec.Code.id Primrec.Code.zero
  let v := Primrec.Code.pair left (comp succ counter)
  let base := nodeProgram e u a l Primrec.Code.zero
  let step := nodeProgram e v (comp b (recInput e)) previous (comp r (recInput e))
  have h := rec.computedBy (_root_.pair a b)
  rw [unpairLeft_pair, unpairRight_pair] at h
  have eq := eval_binary _ a b _ _ h
  pintro hl hr
  phave result : ∀ x n, (evaluates e pair(x, n) (eval e)(pair(x, n))
      (eval (rec base step))(pair(x, n)))
  · pintro x n
    pinduction n
    · phave proof := evaluates_rec_zero_inner((eval (const a))(0), (eval (const b))(0),
        x, (eval a)(x), (eval l)(x))[hl(x)]
      prw [← eq, pair_value] at proof
      prw [PRA.eval_rec_zero a b, PRA.eval_rec_zero base step,
        eval_nodeProgram e u a l Primrec.Code.zero, PRA.eval_pair Primrec.Code.id Primrec.Code.zero,
        eval_id, PRA.eval_zero]
      pexact proof
    · pintro i ih
      phave proof := evaluates_rec_succ_inner((eval (const a))(0), (eval (const b))(0), x, i,
        (eval e)(pair(x, i)), (eval b)(pair(x, pair(i, (eval e)(pair(x, i))))),
        (eval (rec base step))(pair(x, i)), (eval r)(pair(x, pair(i, (eval e)(pair(x, i))))))
      prw [← eq, pair_value, pair_value, pair_value, pair_value] at proof
      prw [PRA.eval_rec_succ a b, PRA.eval_rec_succ base step,
        eval_nodeProgram e v (comp b (recInput e)) previous (comp r (recInput e)),
        PRA.eval_pair left (comp succ counter), PRA.eval_comp succ counter,
        eval_counter, eval_previous, PRA.eval_comp b (recInput e),
        PRA.eval_comp r (recInput e), eval_recInput e, PRA.eval_left, PRA.eval_succ]
      pexact proof[ih, hr(pair(x, pair(i, (eval e)(pair(x, i)))))]
  pintro z
  phave h := result((eval left)(z), (eval right)(z))
  prw [PRA.pair_eval_left_right] at h
  pexact h

/-- A program for the computation tree paired with a PRA proof of its correctness.
Checking the proof keeps the induction predicate quantifier-free. -/
def TracePair : Nat → Nat → QFProp := fun e c =>
  IsProofOf language isAxiomOf (computes e (unpairLeft c)) (unpairRight c)

theorem tracePair_of_computes (e t : Nat) :
    (PRA ⊢ computes e t) → ∃ c, TracePair e c := by
  rintro ⟨p, h⟩
  exists _root_.pair t p
  rw [TracePair, unpairLeft_pair, unpairRight_pair]
  exact h

theorem tracePair_binary (a b e l r t : Nat) :
    (PRA ⊢ computes a (unpairLeft l) → computes b (unpairLeft r) → computes e t) →
    TracePair a l → TracePair b r → ∃ c, TracePair e c := by
  intro step hl hr
  apply tracePair_of_computes e t
  have left : PRA ⊢ computes a (unpairLeft l) := ⟨unpairRight l, hl⟩
  have right : PRA ⊢ computes b (unpairLeft r) := ⟨unpairRight r, hr⟩
  pexact step[left, right]

theorem tracePair_pair : ∀ a b l r, TracePair a l → TracePair b r →
    ∃ c, TracePair (Primrec.Code.pair a b) c := by
  intro a b l r
  exact tracePair_binary a b _ l r _ (computes_pair a b (unpairLeft l) (unpairLeft r))

theorem tracePair_comp : ∀ a b l r, TracePair a l → TracePair b r →
    ∃ c, TracePair (Primrec.Code.comp a b) c := by
  intro a b l r
  exact tracePair_binary a b _ l r _ (computes_comp a b (unpairLeft l) (unpairLeft r))

theorem tracePair_rec : ∀ a b l r, TracePair a l → TracePair b r →
    ∃ c, TracePair (Primrec.Code.rec a b) c := by
  intro a b l r
  exact tracePair_binary a b _ l r _ (computes_rec a b (unpairLeft l) (unpairLeft r))

extract_scoped_witness tracePair_pair tracePair_comp tracePair_rec

/-- Every program `e` has a program `t` for which first-order PRA proves that on each input
`x`, `t` returns a computation tree for `e` with output `eval e x`. -/
theorem computes_exists (e : Nat) : ∃ t, (PRA ⊢ computes e t) := by
  rcases tracePair_of_computes _ _ computes_zero with ⟨z, hz⟩
  rcases tracePair_of_computes _ _ computes_succ with ⟨s, hs⟩
  rcases tracePair_of_computes _ _ computes_left with ⟨l, hl⟩
  rcases tracePair_of_computes _ _ computes_right with ⟨r, hr⟩
  obtain_witness
    onPair, hp from tracePair_pair
    onComp, hc from tracePair_comp
    onRec, ht from tracePair_rec
  let c := Primrec.Code.fold z s l r onPair onComp onRec e
  have h : TracePair e c :=
    Primrec.Code.fold_induction TracePair _ z s l r onPair onComp onRec
      (by decide) hz hs hl hr hp hc ht e
  exact ⟨unpairLeft c, unpairRight c, h⟩

end Computation

end PRA

/-! ## Arithmetic provability -/

namespace Arithmetic

derive_primrec constGraph succGraph pair leftGraph rightGraph pairGraph compGraph
derive_primrec betaModulus betaBounded betaFunctional recStepGraph betaSequence recGraph
derive_primrec rep proofOf pr

end Arithmetic

namespace Q

open Arithmetic

theorem pr_of_evaluates (M L e : Nat) (T : Nat → Nat → Nat) :
    M = language → (∀ A w, isAxiomOf A w = 1 → T A w = 1) →
    ∀ A p, Primrec.Evaluates (isProof.code L e) p 1 →
    Primrec.Evaluates Proof.conclusion.code p A → Provable M T (pr L e (num A)) := by
  intro eq inclusion A p hp ha
  rw [eq]
  apply subtheory_of_axiom_inclusion language isAxiomOf T inclusion
  pexact ⟨${num p}, proofOf_num_of_evaluates L e A p hp ha⟩

end Q

namespace PRA

/-! ### Programs for logical rules -/

derive_primrec (codeOnly := true) Provable.conj_intro.witness
  Provable.implicationDistribution.witness Provable.mp_under.witness Provable.implication.witness
  Provable.imp_refl.witness Provable.imp_of_provable.witness
  Provable.imp_mono_right_of_provable.witness Provable.imp_imp_right.witness

derive_primrec (codeOnly := true) Sequent.lift.induction.step.witness Sequent.lift.witness
  Sequent.head.witness Provable.imp_trans_of_provable.witness Provable.imp_mono_right.witness
  Provable.imp_distrib.witness Sequent.mp.induction.step.witness Sequent.mp.witness

derive_primrec (codeOnly := true) Provable.contraposition.witness Provable.imp_swap.witness
  Provable.imp_mp.witness Provable.neg_neg_elim.witness Sequent.neg_neg_elim.witness
  Provable.imp_contrapos.witness Provable.imp_trans_under.witness
  Provable.quantifierImplication.witness Sequent.all_intro.induction.step.witness
  Sequent.all_intro.witness

derive_primrec (codeOnly := true) Sequence.revTabulate Sequence.tabulate Sequence.map
  Provable.neg_all_neg_of_ex.witness Sequent.ex_elim.witness Sequent.weaken.witness
  Provable.instantiate.witness Sequent.all_elim.witness Sequent.ex_elim_of_all_imp.witness
  Provable.conj_left.witness Sequent.subst_consSubst_of_subst_all.witness

derive_primrec (codeOnly := true) Provable.conj_right.witness Provable.ex_of_neg_all_neg.witness
  Provable.imp_neg_swap.witness Sequent.ex_intro.witness Provable.functionCongruence.witness
  Provable.falsum_imp.witness

derive_primrec (codeOnly := true) Equality.proof Equality.pack Provable.conj_intro_under.witness
  Provable.iff_refl_under.witness Equality.falsumRecord Equality.equation Equality.antecedent
  Equality.verumRecord Equality.lhs Equality.rhs Proof.mp' Equality.combineRecord

derive_primrec (codeOnly := true) Provable.imp_curry.witness Provable.imp_trans.witness
  Provable.imp_trans_under_of_provable.witness Provable.symmetry.witness
  Provable.transitivity.witness Provable.equal_imp_of_equal_under.witness
  Provable.equal_congr_under.witness Equality.equalityRecord Provable.reflexivity.witness
  Provable.equal_refl_under.witness

derive_primrec (codeOnly := true) Equality.reflexiveRecord Equality.variableRecord
  Provable.imp_mp_trans_under.witness Equality.premisePrefix Equality.dischargePremises
  Equality.congruenceProof Equality.functionRecord Equality.termRecord
  Provable.iff_intro_under.witness Provable.equal_symm_under.witness Equality.reverseEquation
  Equality.relationRecord

derive_primrec (codeOnly := true) Provable.imp_mono_under.witness Provable.imp_congr_under.witness
  Equality.implicationRecord Provable.conj_mono_under.witness Provable.conj_congr_under.witness
  Equality.conjunctionRecord Provable.disj_elim.witness Provable.disj_elim_under.witness
  Provable.disj_intro_left.witness Provable.disj_intro_right.witness
  Provable.disj_mono_under.witness Provable.disj_congr_under.witness Equality.disjunctionRecord

derive_primrec (codeOnly := true) Provable.shift_all_imp.witness Provable.all_mono.witness
  Provable.all_imp.witness Provable.all_congr_under.witness Equality.universalRecord
  Provable.ex_imp.witness Provable.ex_congr_under.witness Equality.existentialRecord
  Equality.formulaRecord Equality.substitution_congruence.witness Equality.replace.witness

derive_primrec (codeOnly := true) Equality.recordTest Equality.equivalenceFormula
  Equality.formulaTest Equality.termTest Language.relationArity closeAbove bimp

/-! ### Programs for arithmetic proofs in Q -/

derive_primrec (codeOnly := true) Arithmetic.boundedAll Arithmetic.finiteConj Arithmetic.eqNumDisj
  Arithmetic.allEqNumDisj Arithmetic.recStepFormula Arithmetic.certifiedEntryEq
  Arithmetic.stepRepresentsAt Arithmetic.representsAt

derive_primrec (codeOnly := true) ArithmeticBase.add_succ.witness
  ArithmeticBase.succ_ne_zero.witness ArithmeticBase.add_zero.witness
  ArithmeticBase.mul_zero.witness ArithmeticBase.mul_succ.witness

derive_primrec (codeOnly := true) Q.succ_not_le_zero.witness Q.succ_le_iff_lt.witness
  Q.not_lt_zero.witness Q.succ_inj.witness Q.succ_lt_succ_iff.witness Q.le_of_add_eq.witness
  Q.zero_le.witness Q.zero_lt_succ.witness

derive_primrec (codeOnly := true) Q.eqNumDisj_congr.induction.base.witness
  Q.eqNumDisj_congr.induction.step.witness Q.eqNumDisj_congr.witness
  Q.eqNumDisj_succ_zero.induction.base.witness Q.eqNumDisj_succ_zero.induction.step.witness
  Q.eqNumDisj_succ_zero.witness Q.eqNumDisj_succ_iff.induction.base.witness
  Q.eqNumDisj_succ_iff.induction.step.witness Q.eqNumDisj_succ_iff.witness
  Q.lt_num_iff.induction.base.witness Q.lt_num_iff.induction.step.witness Q.lt_num_iff.witness

derive_primrec (codeOnly := true) Q.allEqNumDisj_iff.induction.base.witness
  Q.allEqNumDisj_iff.induction.step.witness Q.allEqNumDisj_iff.witness
  Q.boundedAll_iff_finiteConj.witness Q.appendProof Q.finiteConjProof
  Q.pair_components_num_of_eq.witness Q.num_succ_ne_zero.witness Q.add_eq_zero_iff.witness

derive_primrec (codeOnly := true) Q.add_num_cancel.induction.base.witness
  Q.add_num_cancel.induction.step.witness Q.add_num_cancel.witness
  Q.add_assoc_num.induction.base.witness Q.add_assoc_num.induction.step.witness
  Q.add_assoc_num.witness Q.add_num.induction.base.witness Q.add_num.induction.step.witness
  Q.add_num.witness Q.not_le_num_succ_add.witness Q.not_le_num.witness Q.num_ne_of_lt.witness
  Q.num_ne_of_gt.witness Q.numNeProof Q.mul_num.induction.base.witness
  Q.mul_num.induction.step.witness Q.mul_num.witness

derive_primrec (codeOnly := true) Q.cantor_num.witness Q.not_pair_num.witness
  Q.pair_components_num_of_ne.witness Q.pairComponentsProof
  Q.pair_components_num_of_lt_right.witness Q.pair_components_num_of_lt.witness
  Q.pair_components_num.witness Q.le_num.witness Q.pair_num.witness

derive_primrec (codeOnly := true) Q.constGraph_num_iff.witness Q.representsAt_rep_zero.witness
  Q.succGraph_num_iff.witness Q.representsAt_rep_succ.witness Q.leftGraph_num_iff.witness
  Q.representsAt_rep_left.witness Q.rightGraph_num_iff.witness Q.representsAt_rep_right.witness
  Q.pair_num_iff_of_eq.witness Q.pair_num_iff_of_ne.witness Q.pairNumIffProof
  Q.pair_iff_of_lt.witness Q.lt_succ_iff_le.witness Q.pair_num_iff.witness

derive_primrec (codeOnly := true) Q.pairGraph_of_eq_num.witness Q.eq_num_of_pairGraph.witness
  Q.pairGraph_num_iff.witness Q.representsAt_rep_pair_of_isProofOf.witness
  Q.compGraph_num_iff.witness Q.representsAt_rep_comp_of_isProofOf.witness
  Q.exists_pair_num_iff_eq.witness

derive_primrec (codeOnly := true) Q.betaFunctional_unique.witness Q.lt_num.witness
  Q.certifiedEntryEq_zero.witness Q.certifiedEntryEq_succ.witness Q.certifiedEntryProof

derive_primrec (codeOnly := true) product factorial max maximum beta Sequence.fold

derive_primrec (codeOnly := true) Q.betaModulus_num.witness Q.betaBounded_num.witness
  Q.betaBounded_num_iff_of_eq.witness Q.num_ne_betaModulus_mul_add.witness
  Q.not_betaBounded_num.witness Q.betaBounded_num_iff_of_ne.witness Q.betaBoundedNumIffProof
  Q.betaBounded_iff_of_lt.witness Q.betaBounded_num_iff.witness Q.betaBounded_num_unique.witness

derive_primrec (codeOnly := true) Q.betaFunctional_at_num.witness Q.betaFunctional_num.witness
  Q.exists_exists_conj_intro.witness Q.exists_betaBounded_of_isProofOf.witness
  Q.recGraph_num_iff_of_isProofOf.witness

derive_primrec (codeOnly := true) Primrec.Computation.followLeft Primrec.Computation.recTraceAt
  Primrec.Computation.recValue Q.recStepGraph_of_eq_num.witness Q.exists_exists_eq_elim.witness
  Q.eq_num_of_recStepGraph.witness Q.recStepGraph_num_iff.witness
  Q.stepRepresentsAt_of_isProofOf.witness Primrec.Computation.recStepTrace
  Primrec.Computation.recBaseTrace

derive_primrec (codeOnly := true) Q.representsAt_rep_rec_of_isProofOf.witness
  Q.representationProofStep Q.representationProof

/-! ### Translating the representation theorem -/

derive_fol_pra bimp_of_ne_zero bimp_zero bimp_eq_zero DecidedBy.imp FOL.isProof_mono
  FOL.subtheory_of_axiom_inclusion FOL.Arithmetic.num_zero FOL.Arithmetic.isConstant_zero
  FOL.Arithmetic.num_succ FOL.Arithmetic.isFunction_succ FOL.Arithmetic.succ_arity

derive_fol_pra FOL.Arithmetic.subst_num FOL.Formula.substWithDepth_offset Tuple.get_of_lt_last
  Tuple.get_zero Tuple.get_pair_zero Tuple.get_succ Tuple.get_pair_succ Tuple.map_pair_succ
  Tuple.map_map FOL.Term.subst_comp FOL.Term.shift_shift FOL.liftSubst_liftSubst

derive_fol_pra FOL.Formula.substWithDepth_liftSubst FOL.Formula.substWithDepth_comp
  FOL.liftSubst_add FOL.Term.subst_liftSubst_shift FOL.liftSubst_comp FOL.Formula.subst_comp
  FOL.Formula.subst_congr FOL.Formula.subst_subst_of_eq FOL.liftSubst_succ FOL.Term.subst_shiftSubst

derive_fol_pra FOL.Term.subst_consSubst_shift_eq FOL.Term.subst_consSubst_liftSubst Tuple.map_id
  FOL.Term.subst_id FOL.Term.shift_zero FOL.liftSubst_zero FOL.Term.subst_liftSubst_zero
  FOL.Term.subst_liftSubst_shiftSubst_comm FOL.Term.subst_shiftSubst_zero_comm FOL.closeAbove_of_lt

derive_fol_pra FOL.closeAbove_of_ge FOL.Formula.subst_eq_self_of_closeAbove
  FOL.Formula.subst_liftSubst_of_closeAbove FOL.Arithmetic.constants_language
  FOL.Arithmetic.constants_pos Primrec.Code.left_lt_binary Primrec.Code.left_lt_pair

derive_fol_pra Primrec.Code.right_lt_binary Primrec.Code.right_lt_pair Primrec.Code.left_lt_comp
  Primrec.Code.right_lt_comp Primrec.Code.left_lt_rec Primrec.Code.right_lt_rec Primrec.Code.cases
  Primrec.Code.induction_of_bool FOL.Arithmetic.rep_zero FOL.Arithmetic.constGraph.subst

derive_fol_pra FOL.Arithmetic.rep_succ FOL.Arithmetic.succGraph.subst FOL.Arithmetic.rep_left
  FOL.Language.isRelation_of_lt FOL.Language.relations_make FOL.Language.relationSymbolArity_of_lt
  FOL.Arithmetic.pair.subst FOL.Arithmetic.leftGraph.subst FOL.Arithmetic.rep_right

derive_fol_pra FOL.Arithmetic.rightGraph.subst FOL.Arithmetic.rep_pair
  FOL.Arithmetic.pairGraph.subst FOL.Arithmetic.rep_comp FOL.Arithmetic.compGraph.subst
  FOL.Arithmetic.rep_rec FOL.Arithmetic.betaModulus.subst FOL.Arithmetic.betaBounded.subst

derive_fol_pra FOL.Arithmetic.betaFunctional.subst FOL.Arithmetic.betaSequence.subst
  FOL.Arithmetic.recStepGraph.subst FOL.Arithmetic.recGraph.subst
  FOL.Arithmetic.subst_closeAbove_rep FOL.Arithmetic.rep.subst FOL.Arithmetic.proofOf.subst

derive_fol_pra FOL.isLogicalAxiomOf_conjunctionRight FOL.Provable.conj_right FOL.consSubst_congr
  FOL.Formula.subst_conj FOL.Formula.subst_equal Sequence.fold_nil
  FOL.Provable.implicationDistribution.witness_correct FOL.Provable.mp_under.witness_correct

derive_fol_pra FOL.Provable.implication.witness_correct FOL.Provable.imp_refl.witness_correct
  FOL.Provable.imp_of_provable.witness_correct
  FOL.Provable.imp_mono_right_of_provable.witness_correct

derive_fol_pra FOL.Provable.imp_trans_of_provable.witness_correct
  FOL.Provable.imp_mono_right.witness_correct FOL.Provable.imp_distrib.witness_correct

derive_fol_pra FOL.Sequent.mp.induction.step.witness_correct FOL.Sequent.mp
  FOL.Provable.imp_imp_right.witness_correct

derive_fol_pra FOL.Sequent.lift.induction.step.witness_correct FOL.Sequent.lift FOL.Sequent.all_elim

derive_fol_pra FOL.Sequent.subst_consSubst_of_all FOL.Term.consSubst_eq_subst_liftSubst
  FOL.Term.subst_shiftSubst_zero_eq_self FOL.Term.eq_subst_shiftSubst_zero_liftSubst
  FOL.Provable.reflexivity allBelow_congr covrec_correct covrec_induction DecidedBy.and

derive_fol_pra Primrec.Computation.node_eta Primrec.Computation.isValid_zero
  Primrec.Computation.ne_zero_of_isValid Primrec.Computation.checkNode_of_evaluates
  Primrec.Computation.output_zero_of_evaluates FOL.Provable.conj_intro.witness_correct

derive_fol_pra Sequence.fold_cons FOL.Sequent.lift.witness_correct FOL.Sequent.head.witness_correct
  FOL.Q.constGraph_num_iff.witness_correct FOL.Q.representsAt_rep_zero.witness_correct
  Primrec.Computation.output_succ_of_evaluates FOL.Q.succGraph_num_iff.witness_correct

derive_fol_pra FOL.Q.representsAt_rep_succ.witness_correct
  Primrec.Computation.output_left_of_evaluates FOL.Sequent.mp.witness_correct
  FOL.Equality.recordTest_iff FOL.Equality.formulaTest_eq FOL.Equality.formulaRecord_eq

derive_fol_pra FOL.Equality.formulaRecord_falsum FOL.Equality.lhs_pack FOL.Equality.rhs_pack
  FOL.Equality.proof_pack FOL.Equality.record_pack FOL.Provable.conj_intro_under.witness_correct
  FOL.Provable.iff_refl_under.witness_correct FOL.Equality.falsumRecord_valid

derive_fol_pra FOL.Equality.formulaRecord_verum FOL.Equality.verumRecord_valid
  FOL.Equality.formulaRecord_equal FOL.IsProofOf.mp' FOL.Equality.combineRecord_valid
  FOL.Provable.imp_swap.witness_correct FOL.Provable.imp_trans_under.witness_correct

derive_fol_pra FOL.Provable.imp_curry.witness_correct FOL.Provable.imp_trans.witness_correct
  FOL.Provable.imp_trans_under_of_provable.witness_correct FOL.Provable.transitivity.witness_correct
  FOL.Provable.symmetry.witness_correct FOL.Provable.equal_imp_of_equal_under.witness_correct

derive_fol_pra FOL.Provable.conj_right.witness_correct FOL.isLogicalAxiomOf_conjunctionLeft
  FOL.Provable.conj_left.witness_correct FOL.Provable.equal_congr_under.witness_correct
  FOL.Equality.equalityRecord_valid FOL.Equality.termTest_eq FOL.Equality.termRecord_const

derive_fol_pra FOL.Provable.reflexivity.witness_correct
  FOL.Provable.equal_refl_under.witness_correct FOL.Equality.reflexiveRecord_valid
  FOL.Equality.termRecord_var FOL.Equality.variableRecord_valid FOL.Equality.termRecord_app

derive_fol_pra Tuple.map_map_of_get_eq FOL.Provable.imp_mp_trans_under.witness_correct
  FOL.Equality.dischargePremises_valid FOL.Equality.congruenceProof_valid Tuple.get_one
  Tuple.get_map FOL.Equality.functionRecord_valid FOL.Equality.termRecord_valid

derive_fol_pra FOL.Equality.formulaRecord_rel FOL.Provable.iff_intro_under.witness_correct
  FOL.isLogicalAxiomOf_relationCongruence FOL.Provable.equal_symm_under.witness_correct
  FOL.Equality.reverseEquation_valid FOL.Equality.relationRecord_valid

derive_fol_pra FOL.Equality.formulaRecord_imp FOL.Provable.imp_mono_under.witness_correct
  FOL.Provable.imp_congr_under.witness_correct FOL.Equality.implicationRecord_valid
  FOL.Equality.formulaRecord_conj FOL.Provable.conj_mono_under.witness_correct

derive_fol_pra FOL.Provable.conj_congr_under.witness_correct FOL.Equality.conjunctionRecord_valid
  FOL.Equality.formulaRecord_disj FOL.isLogicalAxiomOf_disjunctionElim
  FOL.Provable.disj_elim.witness_correct FOL.Provable.disj_elim_under.witness_correct

derive_fol_pra FOL.isLogicalAxiomOf_disjunctionRight FOL.Provable.disj_intro_right.witness_correct
  FOL.isLogicalAxiomOf_disjunctionLeft FOL.Provable.disj_intro_left.witness_correct
  FOL.Provable.disj_mono_under.witness_correct FOL.Provable.disj_congr_under.witness_correct

derive_fol_pra FOL.Equality.disjunctionRecord_valid FOL.Equality.formulaRecord_all add_one
  FOL.Equality.antecedent_shift FOL.Formula.shift_eq_subst
  FOL.isLogicalAxiomOf_quantifierImplication FOL.Provable.quantifierImplication.witness_correct

derive_fol_pra FOL.Formula.subst_all FOL.Formula.shift_all FOL.liftSubst_id
  FOL.Formula.substWithDepth_id FOL.Formula.subst_id FOL.liftSubst_one
  FOL.Formula.instantiate_lifted FOL.Provable.instantiate.witness_correct

derive_fol_pra FOL.Provable.shift_all_imp.witness_correct FOL.Provable.all_imp.witness_correct
  FOL.Provable.all_mono.witness_correct FOL.Provable.all_congr_under.witness_correct
  FOL.Equality.universalRecord_valid FOL.Equality.formulaRecord_ex

derive_fol_pra FOL.Provable.ex_of_neg_all_neg.witness_correct FOL.isLogicalAxiomOf_existentialElim
  FOL.Provable.neg_all_neg_of_ex.witness_correct FOL.Provable.imp_contrapos.witness_correct
  FOL.Provable.ex_imp.witness_correct FOL.Provable.ex_congr_under.witness_correct

derive_fol_pra FOL.Equality.existentialRecord_valid FOL.Equality.formulaRecord_valid
  FOL.Equality.substitution_congruence.witness_correct eq_congr₃ FOL.Provable.imp_mp.witness_correct
  FOL.isLogicalAxiomOf_contraposition FOL.Provable.contraposition.witness_correct

derive_fol_pra FOL.Provable.neg_neg_elim.witness_correct FOL.Sequent.neg_neg_elim.witness_correct
  Sequence.revTabulate_succ Sequence.length_revTabulate Sequence.length_tabulate Sequence.length_map
  sub_sub_cancel sub_succ_sub_succ_cancel Sequence.get_revTabulate_reverse sub_succ_lt_self

derive_fol_pra Sequence.get_revTabulate Sequence.get_tabulate Sequence.get_map Sequence.fold_map

derive_fol_pra FOL.Sequent.all_intro.induction.step.witness_correct
  FOL.Sequent.all_intro.witness_correct succ_sub_succ_eq_sub induction_down Sequence.cons_head_tail
  Sequence.ext Sequence.get_cons_map Sequence.map_cons FOL.Formula.shift_imp

derive_fol_pra FOL.Formula.shift_falsum FOL.Formula.shift_neg FOL.Sequent.ex_elim.witness_correct
  FOL.Sequent.weaken.witness_correct FOL.Sequent.all_elim.witness_correct
  FOL.Sequent.ex_elim_of_all_imp.witness_correct FOL.Term.subst_consSubst_shift

derive_fol_pra FOL.Formula.instantiate_subst_liftSubst
  FOL.Sequent.subst_consSubst_of_subst_all.witness_correct triangular_double pair_double
  FOL.isProof_hypothesis_eq FOL.isProof_hypothesis bor_eq_one_of_right_eq_one

derive_fol_pra bor_eq_one_of_left_eq_one FOL.ArithmeticBase.add_zero.witness_correct
  FOL.Q.isAxiomOf_of_parent FOL.ArithmeticBase.add_succ.witness_correct FOL.Term.subst_consSubst
  FOL.Term.subst_consSubst_congr FOL.Term.subst_shiftSubst_zero

derive_fol_pra FOL.Provable.functionCongruence.witness_correct

derive_fol_pra FOL.Q.add_num.induction.base.witness_correct
  FOL.Q.add_num.induction.step.witness_correct FOL.Q.add_num.witness_correct
  FOL.ArithmeticBase.mul_zero.witness_correct FOL.ArithmeticBase.mul_succ.witness_correct

derive_fol_pra FOL.Q.mul_num.induction.base.witness_correct
  FOL.Q.mul_num.induction.step.witness_correct FOL.Q.mul_num.witness_correct FOL.Formula.subst_ex
  FOL.Provable.imp_neg_swap.witness_correct

derive_fol_pra FOL.Sequent.ex_intro.witness_correct FOL.Term.subst_shiftSubst_shiftSubst
  Sequence.map_nil FOL.Q.le_of_add_eq.witness_correct FOL.Q.le_num.witness_correct
  FOL.Q.pair_num.witness_correct FOL.Arithmetic.eqNumDisj_zero

derive_fol_pra FOL.Provable.falsum_imp.witness_correct FOL.Arithmetic.finiteConj_zero
  FOL.Arithmetic.finiteConj_succ FOL.Arithmetic.eqNumDisj_succ FOL.consSubst_shiftSubst
  FOL.Formula.subst_shiftSubst_zero FOL.Equality.replace.witness_correct

derive_fol_pra FOL.Arithmetic.substWithDepth_eqNumDisj FOL.Term.subst_shiftSubst_succ_consSubst

derive_fol_pra FOL.Q.allEqNumDisj_iff.induction.base.witness_correct
  FOL.Q.allEqNumDisj_iff.induction.step.witness_correct FOL.Q.allEqNumDisj_iff.witness_correct
  FOL.Arithmetic.boundedAll.subst FOL.Q.succ_le_iff_lt.witness_correct
  FOL.ArithmeticBase.succ_ne_zero.witness_correct

derive_fol_pra FOL.Q.succ_not_le_zero.witness_correct FOL.Q.not_lt_zero.witness_correct
  FOL.Formula.subst_disj FOL.Q.succ_lt_succ_iff.witness_correct FOL.Q.zero_le.witness_correct
  FOL.Q.zero_lt_succ.witness_correct

derive_fol_pra FOL.Q.eqNumDisj_succ_zero.induction.base.witness_correct
  FOL.Q.eqNumDisj_succ_zero.induction.step.witness_correct FOL.Q.eqNumDisj_succ_zero.witness_correct

derive_fol_pra FOL.Q.succ_inj.witness_correct

derive_fol_pra FOL.Q.eqNumDisj_succ_iff.induction.base.witness_correct
  FOL.Q.eqNumDisj_succ_iff.induction.step.witness_correct FOL.Q.eqNumDisj_succ_iff.witness_correct

derive_fol_pra FOL.Q.eqNumDisj_congr.induction.base.witness_correct
  FOL.Q.eqNumDisj_congr.induction.step.witness_correct FOL.Q.eqNumDisj_congr.witness_correct

derive_fol_pra FOL.Q.lt_num_iff.induction.base.witness_correct
  FOL.Q.lt_num_iff.induction.step.witness_correct FOL.Q.lt_num_iff.witness_correct
  FOL.Q.boundedAll_iff_finiteConj.witness_correct FOL.Q.appendProof_isProofOf

derive_fol_pra FOL.Q.finiteConjProof_isProofOf FOL.Q.pair_components_num_of_eq.witness_correct
  FOL.Q.cantor_num.witness_correct FOL.Q.add_eq_zero_iff.witness_correct
  FOL.Q.num_succ_ne_zero.witness_correct

derive_fol_pra FOL.Q.add_num_cancel.induction.base.witness_correct
  FOL.Q.add_num_cancel.induction.step.witness_correct FOL.Q.add_num_cancel.witness_correct

derive_fol_pra FOL.Q.add_assoc_num.induction.base.witness_correct
  FOL.Q.add_assoc_num.induction.step.witness_correct FOL.Q.add_assoc_num.witness_correct
  FOL.Q.not_le_num_succ_add.witness_correct FOL.Q.not_le_num.witness_correct
  FOL.Q.num_ne_of_lt.witness_correct FOL.Q.num_ne_of_gt.witness_correct FOL.Q.numNeProof_checked
  add_self_lt add_self_inj

derive_fol_pra FOL.Q.not_pair_num.witness_correct FOL.Q.pair_components_num_of_ne.witness_correct
  FOL.Q.pairComponentsProof_isProofOf FOL.Q.pair_components_num_of_lt_right.witness_correct
  FOL.Q.pair_components_num_of_lt.witness_correct FOL.Q.pair_components_num.witness_correct

derive_fol_pra FOL.Q.leftGraph_num_iff.witness_correct FOL.Q.representsAt_rep_left.witness_correct
  Primrec.Computation.output_right_of_evaluates FOL.Q.rightGraph_num_iff.witness_correct
  FOL.Q.representsAt_rep_right.witness_correct FOL.Q.lt_succ_iff_le.witness_correct

derive_fol_pra FOL.Q.pair_num_iff_of_eq.witness_correct FOL.Q.pair_num_iff_of_ne.witness_correct
  FOL.Q.pairNumIffProof_isProofOf FOL.Q.pair_iff_of_lt.witness_correct
  FOL.Q.pair_num_iff.witness_correct FOL.Q.pairGraph_of_eq_num.witness_correct

derive_fol_pra FOL.Q.eq_num_of_pairGraph.witness_correct FOL.Q.pairGraph_num_iff.witness_correct
  FOL.Q.representsAt_rep_pair_of_isProofOf.witness_correct Primrec.Computation.checkNode_bool
  Primrec.Computation.isValid_bool band_ne_zero Primrec.Computation.checkNode_pair

derive_fol_pra Primrec.Computation.evaluates_pair_elim FOL.Q.compGraph_num_iff.witness_correct
  FOL.Q.representsAt_rep_comp_of_isProofOf.witness_correct Primrec.Computation.checkNode_comp
  Primrec.Computation.evaluates_comp_elim Primrec.Computation.followLeft_zero

derive_fol_pra Primrec.Computation.recValue_last FOL.Arithmetic.recStepFormula_eq
  FOL.liftSubst_congr FOL.liftSubst_shift_comm FOL.Arithmetic.recStepFormula.subst
  FOL.Q.exists_pair_num_iff_eq.witness_correct FOL.Q.betaModulus_num.witness_correct div_zero

derive_fol_pra div_le_self FOL.Q.lt_num.witness_correct beta_lt
  FOL.Q.betaBounded_num.witness_correct FOL.Q.betaBounded_num_iff_of_eq.witness_correct
  FOL.Q.num_ne_betaModulus_mul_add.witness_correct FOL.Q.not_betaBounded_num.witness_correct

derive_fol_pra FOL.Q.betaBounded_num_iff_of_ne.witness_correct
  FOL.Q.betaBoundedNumIffProof_isProofOf FOL.Q.betaBounded_iff_of_lt.witness_correct
  FOL.Q.betaBounded_num_iff.witness_correct FOL.Q.betaBounded_num_unique.witness_correct

derive_fol_pra FOL.Q.betaFunctional_at_num.witness_correct FOL.Q.betaFunctional_num.witness_correct
  FOL.Q.exists_exists_conj_intro.witness_correct
  FOL.Q.exists_betaBounded_of_isProofOf.witness_correct mod_add_mul mod_add_eq div_lt mod_of_lt

derive_fol_pra mod_mod mul_assoc mod_mul_left mod_mul_eq adjusted_remainder zero_mod product_succ
  mul_right_comm mul_mul_mul_comm product_mul product_mod_one product_mod_zero div_self mod_self
  max_of_le max_of_ge le_max_left le_max_right le_maximum factorial_succ factorial_ne_zero

derive_fol_pra factorial_mod mod_eq_of_add_mul_eq mul_left_comm inverse_of_negative beta_exists
  FOL.Q.betaFunctional_unique.witness_correct FOL.Q.certifiedEntryEq_zero.witness_correct
  FOL.Q.certifiedEntryEq_succ.witness_correct FOL.Q.recGraph_num_iff_of_isProofOf.witness_correct

derive_fol_pra FOL.Q.recStepGraph_of_eq_num.witness_correct
  FOL.Q.exists_exists_eq_elim.witness_correct FOL.Q.eq_num_of_recStepGraph.witness_correct
  FOL.Q.recStepGraph_num_iff.witness_correct FOL.Q.stepRepresentsAt_of_isProofOf.witness_correct

derive_fol_pra Primrec.Computation.childRight_lt Primrec.Computation.followLeft_succ
  Primrec.Computation.recTraceAt_step Primrec.Computation.checkNode_rec_succ
  Primrec.Computation.evaluates_rec_succ_elim Primrec.Computation.childLeft_lt

derive_fol_pra Primrec.Computation.followLeft_evaluates Primrec.Computation.recTraceAt_evaluates
  Primrec.Computation.recStepTrace_evaluates Primrec.Computation.checkNode_rec_zero
  Primrec.Computation.evaluates_rec_zero_elim Primrec.Computation.recBaseTrace_evaluates

derive_fol_pra FOL.Q.representsAt_rep_rec_of_isProofOf.witness_correct
  FOL.Q.representationProofStep_isProofOf FOL.Q.representationProof_isProofOf FOL.Q.rep_num_iff
  FOL.Q.proofOf_num_of_evaluates

derive_fol_pra (public := true) Q.pr_of_evaluates as pr_of_evaluates_inner

open ProvabilityTransitivity

/-- If `U` extends Q and `u` computes its axiom checker, first-order PRA proves that
each theorem of `(L, T)` has a proof in `U` of its arithmetic provability statement. -/
theorem pr_pr_of_Q_subtheory (U : Nat → Nat → Nat) (u : Nat) (tr : Nat → Nat)
    (L T : Nat) : Primrec.ComputedBy₂ U u tr →
    Subtheory Arithmetic.language Q.isAxiomOf U →
    (PRA ⊢ ∀ a, pr L T a →
      pr Arithmetic.language u ((eval (Arithmetic.pr.code L T))(
        (eval Arithmetic.num.internal.code)(pair(a, 0))))) := by
  intro computes inclusion
  rcases Computation.computes_exists (FOL.isProof.code L T) with ⟨t, check⟩
  rcases Computation.computes_exists Proof.conclusion.code with ⟨s, read⟩
  have lang := Computation.eval_closed _ _ _ (Arithmetic.language.computedBy 0)
  have proof := pr_of_evaluates_inner Arithmetic.language L T Q.isAxiomOf.code
  have axioms : PRA ⊢ ∀ A w, (eval Q.isAxiomOf.code)(pair(A, w)) = 1 →
      (eval Q.isAxiomOf.code)(pair(A, w)) = 1 := by
    pintro A w h
    pexact h
  pintro a ⟨p, hp, ha⟩
  papply (pr_mono_of_Q_subtheory U u tr computes inclusion)(
    (eval (Arithmetic.pr.code L T))((eval Arithmetic.num.internal.code)(pair(a, 0))))
  papply proof[lang, axioms](a, p)
  · pexists (eval t)(p)
    phave h := check(p)
    prw [Computation.evaluates, EquationCompleteness.constant_value (FOL.isProof.code L T), hp] at h
    prw [eval_isProof_program_code L T]
    pexact h
  · pexists (eval s)(p)
    phave h := read(p)
    prw [Computation.evaluates, EquationCompleteness.constant_value Proof.conclusion.code, ha] at h
    prw [eval_conclusion_program_code]
    pexact h

/-- **The second Hilbert–Bernays–Löb provability condition for arithmetic.** For
`L = Arithmetic.language` and `T = u`, first-order PRA proves that if `U` proves `A`, then
`U` proves the arithmetic sentence asserting its provability of `A`. -/
theorem pr_pr_num_of_Q_subtheory (U : Nat → Nat → Nat) (u : Nat) (tr : Nat → Nat)
    (L T A : Nat) : Primrec.ComputedBy₂ U u tr →
    Subtheory Arithmetic.language Q.isAxiomOf U →
    (PRA ⊢ pr L T ${num A} →
      pr Arithmetic.language u ${num (Arithmetic.pr L T (Arithmetic.num A))}) := by
  intro computes inclusion
  have value := Arithmetic.num.internal.computedBy (pair A 0)
  rw [unpairLeft_pair] at value
  have h := eval_pair_num_of_evaluates _ A 0 _ _ value
  rw [num_zero] at h
  have formula := eval_num_of_evaluates (Arithmetic.pr.code L T) (Arithmetic.num A)
    (Arithmetic.pr L T (Arithmetic.num A)) _ (Arithmetic.pr.computedBy L T (Arithmetic.num A))
  pintro hp
  phave provable := (pr_pr_of_Q_subtheory U u tr L T computes inclusion)(${num A})[hp]
  prw [h, formula] at provable
  pexact provable

end PRA

end

end FOL
