module

public import PRAProver.Library.Computability.Primrec
public import PRAProver.Library.FOL.Arithmetic.Representation.Composition
public import PRAProver.Library.FOL.Arithmetic.Representation.Recursion
public import PRAProver.Library.FOL.Common.Bound

/-!
# Graph formulas for primitive-recursive programs

`Arithmetic.rep e` is the graph formula for program code `e`. Free variable zero is the output
and free variable one is the input. A program with several inputs takes their Cantor code, as in
`Primrec.Computation`.

- `Arithmetic.isSigma₁_rep` proves that `rep e` is Σ₁ for every program code `e`.
- `Q.represents` proves that if `e` computes `f`, then for each numeral input `n`, Q proves
  that `rep e` holds of an output exactly when it equals the numeral for `f n`. The proof uses
  `Q.rep_num_iff` for the computation on `n`.
- `ISigma₁.rep_total` and `ISigma₁.rep_unique` prove by induction on the program code that
  every input has exactly one output.
-/

namespace FOL

set_option pra.maxDepth 8192

/-! ## Graph formulas and proof checks

`rep_zero`, `rep_succ`, `rep_left`, `rep_right`, `rep_pair`, `rep_comp`, and `rep_rec` give the
formula for each primitive-recursive operation. `subst_closeAbove_rep` shows that only the output
and input positions can occur free in `rep e`, and `rep.subst` shows that any substitution keeping
those two positions leaves `rep e` unchanged.
-/

pra

namespace Arithmetic

/-- `rep e` constructs the graph formula of the unary primitive-recursive program encoded by `e` by
course-of-values recursion on the expression code `e`. -/
fol_def rep over Arithmetic (e : Nat) : formula of 2 :=
  ${covrec (fun e history =>
      let k := Primrec.Code.tag e;
      let args := Primrec.Code.args e;
      let underInputs := liftSubst (shiftSubst language 2) language 2;
      let p := Formula.subst underInputs language (Sequence.rget history (unpairLeft args));
      let q := Formula.subst underInputs language (Sequence.rget history (unpairRight args));
      ite (eqb k 0) (fol_formula[Arithmetic | constGraph 0 #0 #1])
        (ite (eqb k 1) (fol_formula[Arithmetic | succGraph #0 #1])
          (ite (eqb k 2) (fol_formula[Arithmetic | leftGraph #0 #1])
            (ite (eqb k 3) (fol_formula[Arithmetic | rightGraph #0 #1])
              (ite (eqb k 4) (fol_formula[Arithmetic | pairGraph ${p} ${q} #0 #1])
                (ite (eqb k 5) (fol_formula[Arithmetic | compGraph ${p} ${q} #0 #1])
                  (fol_formula[Arithmetic | recGraph ${p} ${q} #0 #1]))))))) e}

theorem rep_zero : rep Primrec.Code.zero =
    constGraph 0 (Term.var language 0) (Term.var language 1) := rfl

theorem rep_succ : rep Primrec.Code.succ =
    succGraph (Term.var language 0) (Term.var language 1) := rfl

theorem rep_left : rep Primrec.Code.left =
    leftGraph (Term.var language 0) (Term.var language 1) := rfl

theorem rep_right : rep Primrec.Code.right =
    rightGraph (Term.var language 0) (Term.var language 1) := rfl

theorem rep_pair :
    ∀ f g, rep (Primrec.Code.pair f g) = pairGraph (FOL.Formula.subst (FOL.liftSubst
    (FOL.shiftSubst language 2) language 2) language (rep f))
    (FOL.Formula.subst (FOL.liftSubst (FOL.shiftSubst language 2) language
    2) language (rep g)) (Term.var language 0) (Term.var language 1) := by
  intro f g
  rw [rep, covrec, Primrec.Code.tag_pair f g, Primrec.Code.args_pair f g, unpairLeft_pair,
    unpairRight_pair, Sequence.rget_generate _ f _ (Primrec.Code.left_lt_pair f g),
    Sequence.rget_generate _ g _ (Primrec.Code.right_lt_pair f g)]
  rfl

theorem rep_comp :
    ∀ f g, rep (Primrec.Code.comp f g) = compGraph (FOL.Formula.subst (FOL.liftSubst
    (FOL.shiftSubst language 2) language 2) language (rep f))
    (FOL.Formula.subst (FOL.liftSubst (FOL.shiftSubst language 2) language
    2) language (rep g)) (Term.var language 0) (Term.var language 1) := by
  intro f g
  rw [rep, covrec, Primrec.Code.tag_comp f g, Primrec.Code.args_comp f g, unpairLeft_pair,
    unpairRight_pair, Sequence.rget_generate _ f _ (Primrec.Code.left_lt_comp f g),
    Sequence.rget_generate _ g _ (Primrec.Code.right_lt_comp f g)]
  rfl

theorem rep_rec :
    ∀ f g, rep (Primrec.Code.rec f g) = recGraph
    (Formula.subst (liftSubst (shiftSubst language 2) language 2) language (rep f))
    (Formula.subst (liftSubst (shiftSubst language 2) language 2) language (rep g))
    (Term.var language 0) (Term.var language 1) := by
  intro f g
  rw [rep, covrec, Primrec.Code.tag_rec f g, Primrec.Code.args_rec f g, unpairLeft_pair,
    unpairRight_pair, Sequence.rget_generate _ f _ (Primrec.Code.left_lt_rec f g),
    Sequence.rget_generate _ g _ (Primrec.Code.right_lt_rec f g)]
  rfl

/-- Only the output and input variables can occur free in `rep e`. -/
theorem subst_closeAbove_rep : ∀ e,
    Formula.subst (closeAbove language 2) language (rep e) = rep e := by
  let c := closeAbove language 2
  have fixed : ∀ i, i < 2 → c i = Term.var language i := closeAbove_of_lt language 2
  have output := eq_trans (Term.subst_var c language 0) (fixed 0 rfl)
  have input := eq_trans (Term.subst_var c language 1) (fixed 1 rfl)
  have keep := Formula.subst_liftSubst_of_closeAbove c language 2 constants_pos
  have shift :=
    Formula.subst_liftSubst_of_closeAbove (shiftSubst language 2) language 2 constants_pos
  intro e
  induction e using Primrec.Code.induction_of_bool _ (by decide)
  · rw [rep_zero, constGraph.subst c 0 _ _, output, input]
  · rw [rep_succ, succGraph.subst c _ _, output, input]
  · rw [rep_left, leftGraph.subst c _ _, output, input]
  · rw [rep_right, rightGraph.subst c _ _, output, input]
  · intro f g hf hg
    rw [rep_pair, pairGraph.subst c _ _ _ _, shift _ hf, shift _ hg, keep _ hf, keep _ hg,
      output, input]
  · intro f g hf hg
    rw [rep_comp, compGraph.subst c _ _ _ _, shift _ hf, shift _ hg, keep _ hf, keep _ hg,
      output, input]
  · intro f g hf hg
    rw [rep_rec, recGraph.subst c _ _ _ _, shift _ hf, shift _ hg, keep _ hf, keep _ hg,
      output, input]

theorem rep.subst (f : Nat → Nat) (e : Nat) :
    Formula.subst (liftSubst f language 2) language (rep e) = rep e :=
  Formula.subst_liftSubst_of_closeAbove f language 2 constants_pos (rep e) (subst_closeAbove_rep e)

/-- Every graph formula `rep e` is Σ₁. -/
theorem isSigma₁_rep : ∀ e, isSigma₁ (rep e) = 1 := by
  intro e
  induction e using Primrec.Code.induction_of_bool _ (by decide)
  · rw [rep_zero]
    classify_sigma₁
  · rw [rep_succ]
    classify_sigma₁
  · rw [rep_left]
    classify_sigma₁
  · rw [rep_right]
    classify_sigma₁
  · intro f g hf hg
    rw [rep_pair]
    classify_sigma₁
  · intro f g hf hg
    rw [rep_comp]
    classify_sigma₁
  · intro f g hf hg
    rw [rep_rec]
    classify_sigma₁

/-- `(isTotal p)` states that every input has an output related to it by `p`. -/
fol_def isTotal over Arithmetic (p : formula of 2) : formula := ∀ x, ∃ y, p(x, y)

/-- `(isUnique p)` states that any two outputs related by `p` to the same input are equal. -/
fol_def isUnique over Arithmetic (p : formula of 2) : formula :=
  ∀ x y z, p(x, y) → p(x, z) → y = z

end Arithmetic

/-! ## Numeralwise representation in Q

`rep_num_iff` proves the graph's output equivalence at every numeral input from a computation
of the program. `represents` applies this to a function computed by that program.
-/

namespace Q

open Arithmetic

theorem representsAt_rep_zero (x y t : Nat) :
    Primrec.Computation.Evaluates Primrec.Code.zero x y t →
    (Q ⊢ representsAt (rep Primrec.Code.zero) x y) := by
  intro h
  rw [Primrec.Computation.output_zero_of_evaluates x y t h, rep_zero]
  pexact constGraph_num_iff 0 x

theorem representsAt_rep_succ (x y t : Nat) :
    Primrec.Computation.Evaluates Primrec.Code.succ x y t →
    (Q ⊢ representsAt (rep Primrec.Code.succ) x y) := by
  intro h
  rw [Primrec.Computation.output_succ_of_evaluates x y t h, rep_succ]
  pexact succGraph_num_iff x

theorem representsAt_rep_left (x y t : Nat) :
    Primrec.Computation.Evaluates Primrec.Code.left x y t →
    (Q ⊢ representsAt (rep Primrec.Code.left) x y) := by
  intro h
  rw [Primrec.Computation.output_left_of_evaluates x y t h, rep_left]
  pexact leftGraph_num_iff x

theorem representsAt_rep_right (x y t : Nat) :
    Primrec.Computation.Evaluates Primrec.Code.right x y t →
    (Q ⊢ representsAt (rep Primrec.Code.right) x y) := by
  intro h
  rw [Primrec.Computation.output_right_of_evaluates x y t h, rep_right]
  pexact rightGraph_num_iff x

extract_witness representsAt_rep_zero representsAt_rep_succ representsAt_rep_left
  representsAt_rep_right

theorem representsAt_rep_pair_of_isProofOf (f g x u v y a b : Nat) :
    y = _root_.pair u v → IsProofOf language isAxiomOf (representsAt (rep f) x u) a →
    IsProofOf language isAxiomOf (representsAt (rep g) x v) b →
    (Q ⊢ representsAt (rep (Primrec.Code.pair f g)) x y) := by
  intro hy ha hb
  have leftResult : Q ⊢ representsAt (rep f) x u := ⟨a, ha⟩
  have rightResult : Q ⊢ representsAt (rep g) x v := ⟨b, hb⟩
  rw [hy, rep_pair]
  pexact (pairGraph_num_iff (rep f) (rep g) x u v)[leftResult, rightResult]

theorem representsAt_rep_comp_of_isProofOf (f g x u y a b : Nat) :
    IsProofOf language isAxiomOf (representsAt (rep g) x u) a → IsProofOf language isAxiomOf
    (representsAt (rep f) u y) b → (Q ⊢ representsAt (rep (Primrec.Code.comp f g)) x y) :=
    by
  intro ha hb
  have inner : Q ⊢ representsAt (rep g) x u := ⟨a, ha⟩
  have outer : Q ⊢ representsAt (rep f) u y := ⟨b, hb⟩
  rw [rep_comp]
  pexact (compGraph_num_iff (rep f) (rep g) x u y)[inner, outer]

theorem stepRepresentsAt_of_isProofOf (q x i u v proof : Nat) :
    IsProofOf language isAxiomOf (representsAt q (_root_.pair x (_root_.pair i u)) v) proof →
    (Q ⊢ stepRepresentsAt ${recStepFormula q} x i u v) := by
  intro h
  have step : Q ⊢ representsAt ${q} (_root_.pair x (_root_.pair i u)) v := ⟨proof, h⟩
  pexact (recStepGraph_num_iff ${q} x i u v)[step]

extract_witness representsAt_rep_pair_of_isProofOf representsAt_rep_comp_of_isProofOf
  stepRepresentsAt_of_isProofOf

theorem representsAt_rep_rec_of_isProofOf (f g x n y t history : Nat) :
    Primrec.Computation.Evaluates (Primrec.Code.rec f g) (_root_.pair x n) y t → (∀ u, u < t →
    Primrec.Computation.isValid u = 1 → IsProofOf language isAxiomOf (representsAt (rep
    (Primrec.Computation.program u)) (Primrec.Computation.input u) (Primrec.Computation.output u))
    (Sequence.rget history u)) →
    (Q ⊢ representsAt (rep (Primrec.Code.rec f g)) (_root_.pair x n) y) := by
  intro ht earlier
  let values := Primrec.Computation.recValue t n
  let base := Primrec.Computation.recBaseTrace t n
  let proofs := fun i => stepRepresentsAt_of_isProofOf.witness (rep g) x i (values i) (values (S i))
    (Sequence.rget history (Primrec.Computation.recStepTrace t n i))
  rcases Primrec.Computation.recBaseTrace_evaluates f g x n y t ht with
    ⟨⟨validBase, programBase, inputBase, outputBase⟩, lessBase⟩
  have baseChecked := earlier base lessBase validBase
  rw [programBase, inputBase, outputBase] at baseChecked
  have stepChecked : ∀ i, i < n → IsProofOf language isAxiomOf
      (stepRepresentsAt (recStepFormula (rep g)) x i (values i) (values (S i))) (proofs i) := by
    intro i hi
    let step := Primrec.Computation.recStepTrace t n i
    rcases Primrec.Computation.recStepTrace_evaluates f g x n y t i ht hi with
      ⟨⟨validStep, programStep, inputStep, outputStep⟩, lessStep⟩
    have checked := earlier step lessStep validStep
    rw [programStep, inputStep, outputStep] at checked
    exact stepRepresentsAt_of_isProofOf.witness_correct (rep g) x i (values i) (values (S i))
      (Sequence.rget history step) checked
  have represented := recGraph_num_iff_of_isProofOf values proofs (rep f) (rep g)
    x n (Sequence.rget history base) baseChecked stepChecked
  have last : values n = y := Primrec.Computation.recValue_last n y t
    (and_right (and_right (and_right ht)))
  rw [rep_rec, ← last]
  pexact represented

extract_witness representsAt_rep_rec_of_isProofOf

/-- `representationProofStep t history` constructs the Q proof of numeral-instance representation
for computation tree `t` from the proof history `history` of smaller subtrees. -/
def representationProofStep : Nat → Nat → Nat := fun t history =>
  let e := Primrec.Computation.program t;
  let x := Primrec.Computation.input t;
  let y := Primrec.Computation.output t;
  let k := Primrec.Code.tag e;
  let args := Primrec.Code.args e;
  let f := unpairLeft args;
  let g := unpairRight args;
  let leftTree := Primrec.Computation.childLeft t;
  let rightTree := Primrec.Computation.childRight t;
  let a := Sequence.rget history leftTree;
  let b := Sequence.rget history rightTree;
  ite (eqb k 0) (representsAt_rep_zero.witness x y t)
    (ite (eqb k 1) (representsAt_rep_succ.witness x y t)
      (ite (eqb k 2) (representsAt_rep_left.witness x y t)
        (ite (eqb k 3) (representsAt_rep_right.witness x y t)
          (ite (eqb k 4)
            (representsAt_rep_pair_of_isProofOf.witness f g x (Primrec.Computation.output leftTree)
              (Primrec.Computation.output rightTree) y a b)
            (ite (eqb k 5)
              (representsAt_rep_comp_of_isProofOf.witness f g x (Primrec.Computation.output
                  leftTree) y a b)
              (representsAt_rep_rec_of_isProofOf.witness f g (unpairLeft x) (unpairRight x) y t
                  history))))))

/-- `representationProof t` constructs the Q proof of numeral-instance representation for a checked
computation tree `t`. -/
def representationProof : Nat → Nat := covrec representationProofStep

theorem representationProofStep_isProofOf :
    ∀ t xs, Sequence.length xs = t → (∀ u, u < t → Primrec.Computation.isValid u = 1 → IsProofOf
    language isAxiomOf (representsAt (rep (Primrec.Computation.program u))
    (Primrec.Computation.input u) (Primrec.Computation.output u)) (Sequence.rget xs u)) →
    Primrec.Computation.isValid t = 1 → IsProofOf language isAxiomOf (representsAt (rep
    (Primrec.Computation.program t)) (Primrec.Computation.input t) (Primrec.Computation.output t))
    (representationProofStep t xs) := by
  intro t xs hlen ih hv
  have evaluation : Primrec.Computation.Evaluates (Primrec.Computation.program t)
      (Primrec.Computation.input t) (Primrec.Computation.output t) t := ⟨hv, rfl, rfl, rfl⟩
  have nonzero := Primrec.Computation.ne_zero_of_isValid t hv
  have leftLess := Primrec.Computation.childLeft_lt t nonzero
  have rightLess := Primrec.Computation.childRight_lt t nonzero
  rcases Primrec.Code.cases (Primrec.Computation.program t) with
    h0 | h1 | h2 | h3 | ⟨f, g, hp | hc | hr⟩
  · rw [h0] at evaluation
    rw [representationProofStep, h0]
    exact representsAt_rep_zero.witness_correct (Primrec.Computation.input t)
      (Primrec.Computation.output t) t evaluation
  · rw [h1] at evaluation
    rw [representationProofStep, h1]
    exact representsAt_rep_succ.witness_correct (Primrec.Computation.input t)
      (Primrec.Computation.output t) t evaluation
  · rw [h2] at evaluation
    rw [representationProofStep, h2]
    exact representsAt_rep_left.witness_correct (Primrec.Computation.input t)
      (Primrec.Computation.output t) t evaluation
  · rw [h3] at evaluation
    rw [representationProofStep, h3]
    exact representsAt_rep_right.witness_correct (Primrec.Computation.input t)
      (Primrec.Computation.output t) t evaluation
  · rw [hp] at evaluation
    rcases Primrec.Computation.evaluates_pair_elim f g (Primrec.Computation.input t)
        (Primrec.Computation.output t) t evaluation with
      ⟨⟨leftValid, leftProgram, leftInput, _⟩, ⟨rightValid, rightProgram, rightInput, _⟩,
        outputPair⟩
    have leftProof := ih (Primrec.Computation.childLeft t) leftLess leftValid
    have rightProof := ih (Primrec.Computation.childRight t) rightLess rightValid
    rw [leftProgram, leftInput] at leftProof
    rw [rightProgram, rightInput] at rightProof
    rw [representationProofStep, hp, Primrec.Code.tag_pair f g,
      Primrec.Code.args_pair f g, unpairLeft_pair, unpairRight_pair]
    exact representsAt_rep_pair_of_isProofOf.witness_correct f g (Primrec.Computation.input t)
      (Primrec.Computation.output (Primrec.Computation.childLeft t))
      (Primrec.Computation.output (Primrec.Computation.childRight t))
      (Primrec.Computation.output t) (Sequence.rget xs (Primrec.Computation.childLeft t))
      (Sequence.rget xs (Primrec.Computation.childRight t)) outputPair leftProof rightProof
  · rw [hc] at evaluation
    rcases Primrec.Computation.evaluates_comp_elim f g (Primrec.Computation.input t)
        (Primrec.Computation.output t) t evaluation with
      ⟨⟨leftValid, leftProgram, leftInput, _⟩, ⟨rightValid, rightProgram, rightInput, rightOutput⟩⟩
    have leftProof := ih (Primrec.Computation.childLeft t) leftLess leftValid
    have rightProof := ih (Primrec.Computation.childRight t) rightLess rightValid
    rw [leftProgram, leftInput] at leftProof
    rw [rightProgram, rightInput, rightOutput] at rightProof
    rw [representationProofStep, hc, Primrec.Code.tag_comp f g,
      Primrec.Code.args_comp f g, unpairLeft_pair, unpairRight_pair]
    exact representsAt_rep_comp_of_isProofOf.witness_correct f g (Primrec.Computation.input t)
      (Primrec.Computation.output (Primrec.Computation.childLeft t))
      (Primrec.Computation.output t) (Sequence.rget xs (Primrec.Computation.childLeft t))
      (Sequence.rget xs (Primrec.Computation.childRight t)) leftProof rightProof
  · rw [hr, ← pair_unpair (Primrec.Computation.input t)] at evaluation
    have checked := representsAt_rep_rec_of_isProofOf.witness_correct f g
      (unpairLeft (Primrec.Computation.input t))
      (unpairRight (Primrec.Computation.input t)) (Primrec.Computation.output t) t xs
      evaluation ih
    rw [pair_unpair] at checked
    rw [representationProofStep, hr, Primrec.Code.tag_rec f g,
      Primrec.Code.args_rec f g, unpairLeft_pair, unpairRight_pair]
    exact checked

theorem representationProof_isProofOf :
    ∀ t, Primrec.Computation.isValid t = 1 → IsProofOf language isAxiomOf (representsAt (rep
    (Primrec.Computation.program t)) (Primrec.Computation.input t) (Primrec.Computation.output t))
    (representationProof t) := by
  exact covrec_induction
    (fun t proof => Primrec.Computation.isValid t = 1 → IsProofOf language isAxiomOf
        (representsAt (rep (Primrec.Computation.program t))
          (Primrec.Computation.input t) (Primrec.Computation.output t)) proof)
    _ representationProofStep (by decide) representationProofStep_isProofOf

/-- At each numeral input, Q identifies every output of the program's graph with the
numeral produced by a checked computation of that program. -/
theorem rep_num_iff (e n m : Nat) :
    Primrec.Evaluates e n m →
    (Q ⊢ ∀ y, ${rep e}(${num n}, y) ↔ y = ${num m}) := by
  rintro ⟨t, valid, program, input, output⟩
  have checked := representationProof_isProofOf t valid
  rw [program, input, output] at checked
  exact ⟨representationProof t, checked⟩

/-- The formula constructed from a code represents every function computed by that code. -/
theorem represents (f : Nat → Nat) (e : Nat) :
    Primrec.Encodes f e → Represents f (rep e) := by
  intro computes n
  exact rep_num_iff e n (f n) (computes n)

end Q

/-! ## Totality and uniqueness in IΣ₁ -/

namespace ISigma₁

open Arithmetic

theorem isUnique_rep_zero : ISigma₁ ⊢ isUnique (rep Primrec.Code.zero) := by
  rw [rep_zero]
  pexact constGraph_unique 0

theorem isUnique_rep_succ : ISigma₁ ⊢ isUnique (rep Primrec.Code.succ) := by
  rw [rep_succ]
  pexact succGraph_unique

theorem isUnique_rep_left : ISigma₁ ⊢ isUnique (rep Primrec.Code.left) := by
  rw [rep_left]
  pexact leftGraph_unique

theorem isUnique_rep_right : ISigma₁ ⊢ isUnique (rep Primrec.Code.right) := by
  rw [rep_right]
  pexact rightGraph_unique

theorem isUnique_rep_pair_of_isProofOf (f g a b : Nat) :
    IsProofOf language isAxiomOf (isUnique (rep f)) a → IsProofOf language isAxiomOf
    (isUnique (rep g)) b → (ISigma₁ ⊢ isUnique (rep (Primrec.Code.pair f g))) := by
  intro ha hb
  have hf : ISigma₁ ⊢ isUnique (rep f) := ⟨a, ha⟩
  have hg : ISigma₁ ⊢ isUnique (rep g) := ⟨b, hb⟩
  rw [rep_pair]
  pexact (pairGraph_unique (fun x y => ${rep f}(x, y)) (fun x y => ${rep g}(x, y)))[hf, hg]

theorem isUnique_rep_comp_of_isProofOf (f g a b : Nat) :
    IsProofOf language isAxiomOf (isUnique (rep f)) a → IsProofOf language isAxiomOf
    (isUnique (rep g)) b → (ISigma₁ ⊢ isUnique (rep (Primrec.Code.comp f g))) := by
  intro ha hb
  have hf : ISigma₁ ⊢ isUnique (rep f) := ⟨a, ha⟩
  have hg : ISigma₁ ⊢ isUnique (rep g) := ⟨b, hb⟩
  rw [rep_comp]
  pexact (compGraph_unique (fun x y => ${rep f}(x, y)) (fun x y => ${rep g}(x, y)))[hf, hg]

theorem isUnique_recGraph (p q : Nat) :
    (ISigma₁ ⊢ isUnique ${p}) → (ISigma₁ ⊢ isUnique ${q}) → (ISigma₁ ⊢ ${isUnique (recGraph
    (Formula.subst (liftSubst (shiftSubst language 2) language 2) language p) (Formula.subst
    (liftSubst (shiftSubst language 2) language 2) language q) (Term.var language 0) (Term.var
    language 1))}) := by
  intro hp hq
  pexact (recGraph_unique ${p} ${q})[hp, hq]

theorem isUnique_rep_rec_of_isProofOf (f g a b : Nat) :
    IsProofOf language isAxiomOf (isUnique (rep f)) a → IsProofOf language isAxiomOf
    (isUnique (rep g)) b → (ISigma₁ ⊢ isUnique (rep (Primrec.Code.rec f g))) := by
  intro ha hb
  rw [rep_rec]
  exact isUnique_recGraph (rep f) (rep g) ⟨a, ha⟩ ⟨b, hb⟩

extract_witness isUnique_rep_zero isUnique_rep_succ isUnique_rep_left isUnique_rep_right
  isUnique_rep_pair_of_isProofOf isUnique_rep_comp_of_isProofOf isUnique_rep_rec_of_isProofOf

/-- For every program code `e`, IΣ₁ proves that two outputs of `rep e` at the same input are
equal. -/
theorem rep_unique (e : Nat) : (ISigma₁ ⊢ ∀ x y z, ${rep e}(x, y) → ${rep e}(x, z) → y = z) := by
  sigma_induction e using Primrec.Code.fold_induction _ (by decide)
  · exact isUnique_rep_zero
  · exact isUnique_rep_succ
  · exact isUnique_rep_left
  · exact isUnique_rep_right
  · exact fun f g a b => isUnique_rep_pair_of_isProofOf f g a b
  · exact fun f g a b => isUnique_rep_comp_of_isProofOf f g a b
  · exact fun f g a b => isUnique_rep_rec_of_isProofOf f g a b

theorem isTotal_rep_zero : ISigma₁ ⊢ isTotal (rep Primrec.Code.zero) := by
  rw [rep_zero]
  pexact constGraph_total 0

theorem isTotal_rep_succ : ISigma₁ ⊢ isTotal (rep Primrec.Code.succ) := by
  rw [rep_succ]
  pexact succGraph_total

theorem isTotal_rep_left : ISigma₁ ⊢ isTotal (rep Primrec.Code.left) := by
  rw [rep_left]
  pexact leftGraph_total

theorem isTotal_rep_right : ISigma₁ ⊢ isTotal (rep Primrec.Code.right) := by
  rw [rep_right]
  pexact rightGraph_total

theorem isTotal_rep_pair_of_isProofOf (f g a b : Nat) :
    IsProofOf language isAxiomOf (isTotal (rep f)) a → IsProofOf language isAxiomOf
    (isTotal (rep g)) b → (ISigma₁ ⊢ isTotal (rep (Primrec.Code.pair f g))) := by
  intro ha hb
  have hf : ISigma₁ ⊢ isTotal (rep f) := ⟨a, ha⟩
  have hg : ISigma₁ ⊢ isTotal (rep g) := ⟨b, hb⟩
  rw [rep_pair]
  pexact (pairGraph_total (fun x y => ${rep f}(x, y)) (fun x y => ${rep g}(x, y)))[hf, hg]

theorem isTotal_rep_comp_of_isProofOf (f g a b : Nat) :
    IsProofOf language isAxiomOf (isTotal (rep f)) a → IsProofOf language isAxiomOf
    (isTotal (rep g)) b → (ISigma₁ ⊢ isTotal (rep (Primrec.Code.comp f g))) := by
  intro ha hb
  have hf : ISigma₁ ⊢ isTotal (rep f) := ⟨a, ha⟩
  have hg : ISigma₁ ⊢ isTotal (rep g) := ⟨b, hb⟩
  rw [rep_comp]
  pexact (compGraph_total (fun x y => ${rep f}(x, y)) (fun x y => ${rep g}(x, y)))[hf, hg]

theorem isTotal_recGraph (p q : Nat) : isSigma₁ p = 1 → isSigma₁ q = 1 →
    (ISigma₁ ⊢ isTotal ${p}) → (ISigma₁ ⊢ isTotal ${q}) → (ISigma₁ ⊢ ${isTotal (recGraph
    (Formula.subst (liftSubst (shiftSubst language 2) language 2) language p) (Formula.subst
    (liftSubst (shiftSubst language 2) language 2) language q) (Term.var language 0) (Term.var
    language 1))}) := by
  intro cp cq hp hq
  have total := recGraph_total p q cp cq
  pexact total[hp, hq]

theorem isTotal_rep_rec_of_isProofOf (f g a b : Nat) :
    IsProofOf language isAxiomOf (isTotal (rep f)) a → IsProofOf language isAxiomOf
    (isTotal (rep g)) b → (ISigma₁ ⊢ isTotal (rep (Primrec.Code.rec f g))) := by
  intro ha hb
  rw [rep_rec]
  exact isTotal_recGraph (rep f) (rep g) (isSigma₁_rep f) (isSigma₁_rep g) ⟨a, ha⟩ ⟨b, hb⟩

extract_witness isTotal_rep_zero isTotal_rep_succ isTotal_rep_left isTotal_rep_right
  isTotal_rep_pair_of_isProofOf isTotal_rep_comp_of_isProofOf isTotal_rep_rec_of_isProofOf

/-- For every program code `e`, IΣ₁ proves that `rep e` has an output at every input. -/
theorem rep_total (e : Nat) : ISigma₁ ⊢ ∀ x, ∃ y, ${rep e}(x, y) := by
  have total : (ISigma₁ ⊢ isTotal (rep e)) := by
    sigma_induction e using Primrec.Code.fold_induction _ (by decide)
    · exact isTotal_rep_zero
    · exact isTotal_rep_succ
    · exact isTotal_rep_left
    · exact isTotal_rep_right
    · exact fun f g a b => isTotal_rep_pair_of_isProofOf f g a b
    · exact fun f g a b => isTotal_rep_comp_of_isProofOf f g a b
    · exact fun f g a b => isTotal_rep_rec_of_isProofOf f g a b
  pexact total

end ISigma₁

end

-- Because `rep` is defined by course-of-values recursion on program codes, register its
-- substitution rule separately for the formula elaborator.
open Lean PRAProver.Library.FOL.DSL in
run_cmd do
  let some info ← findDefinition `FOL.Arithmetic.rep | throwError "missing rep"
  modifyEnv (definitions.addEntry · { info with substitution := some `FOL.Arithmetic.rep.subst })

pra

namespace ISigma₁

open Arithmetic

/-! ## Primitive recursion on a paired input -/

/-- In IΣ₁, evaluating `Primrec.Code.rec f g` at a code `z` that pairs `x` and `n` is equivalent
to `betaRecGraph (rep f) (recStepFormula (rep g))` at step `n` and parameter `x`. -/
theorem rep_rec_iff_of_pair (f g : Nat) : ISigma₁ ⊢ ∀ x n z y, Arithmetic.pair z x n →
    ((rep (Primrec.Code.rec f g))(z, y) ↔
      betaRecGraph ${rep f} ${recStepFormula (rep g)} y n x) := by
  rw [rep_rec]
  have h := recGraph_iff_betaRecGraph (rep f) (rep g)
  pintro x n z y hz
  pconstructor
  · pintro hy
    pcases and_left[h(z, y), hy] with ⟨a, b, hp, r⟩
    pcases pair_injective(z, a, b, x, n)[hp, hz] with ⟨ha, hb⟩
    prw [ha, hb] at r
    pexact r
  · pintro hy
    pexact and_right[h(z, y), ⟨x, n, hz, hy⟩]

end ISigma₁

end

end FOL
