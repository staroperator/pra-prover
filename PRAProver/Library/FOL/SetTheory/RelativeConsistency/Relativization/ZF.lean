module

public import PRAProver.Library.FOL.SetTheory.Defs.ZF
public import PRAProver.Library.FOL.SetTheory.RelativeConsistency.Relativization.Proof

/-!
# Axiom recognition and class relativization of ZF derivations

This module relativizes `ZF` derivations to a definable class `C` by translating each `ZF` axiom
leaf `(A, w)` when given proof builders for the seven single-sentence axioms and the Separation and
Replacement schemas:

- `FOL.ZF.separation.formulaInClass` and `FOL.ZF.separation.isProofOf_guarded_of_formulaInClass`
  express the class-relativized Separation schema and lift a proof of the relativized instance to a
  guarded proof with class-membership premises for its free parameters.
- `FOL.ZF.isSingleAxiom` tests whether a formula code is one of the seven single-sentence axioms of
  `ZF`, and `FOL.ZF.translateSingleAxiom` selects the corresponding supplied proof code.
- `FOL.ZF.relativizeAxiom` uses the witness `w` to choose a proof of the relativized axiom.
  For Separation and Replacement, the witness also supplies the defining predicate.
- `FOL.ZF.relativizeProof` and `FOL.ZF.relativizeProof_correct` translate any `ZF` proof of `A` into
  a target-theory proof of the class-relativized formula `guardedFormula C A` whenever the target
  theory proves that `C` is non-empty and proves the relativized `ZF` axioms.
-/

@[expose] public section

pra

/-! ## Relativizing the ZF Separation schema

`ZF.separation.isProofOf_guarded_of_formulaInClass` connects the syntactic relativization of a
Separation instance to its explicit class-relativized schema formula.
-/

namespace FOL.ZF.separation

open SetTheory Formula

/-- Insert the fresh output slot between the element and the domain. -/
def outputSubst : Nat → Nat :=
  consSubst (Term.var language 0) (consSubst (Term.var language 2) (shiftSubst language 3))

/-- Supply the two arguments of a separation predicate in their original slots. -/
def identitySubst : Nat → Nat :=
  consSubst (Term.var language 0) (consSubst (Term.var language 1) (shiftSubst language 2))

theorem subst_identitySubst : ∀ q, subst identitySubst language q = q := by
  intro q
  let tail := consSubst (Term.var language 1) (shiftSubst language 2)
  have same : ∀ i, identitySubst i = Term.var language i := by
    apply nat_cases (fun i => identitySubst i = Term.var language i)
    · exact consSubst_zero (Term.var language 0) tail
    · intro i
      exact eq_trans (consSubst_succ (Term.var language 0) tail i)
        (eq_trans (consSubst_shiftSubst language 1 i)
          (eq_congr (Term.var language) (eq_trans (add_succ i 0) (eq_congr S (add_zero i)))))
  exact eq_trans (subst_congr identitySubst (Term.var language) language same q)
    (subst_id language q)

fol_def member over SetTheory (i j : Nat) : formula :=
  ${Term.var language i} ∈ ${Term.var language j}

fol_def iffCode over SetTheory : formula → formula → formula := fun A B => A ↔ B

theorem formula_eq : ∀ p,
    separation.formula p =
      all (imp (all (imp p (member 0 1)))
        (ex (all (iffCode (member 0 1) (subst (outputSubst) language p))))) :=
  fun p => rfl

theorem relativize_member : ∀ C i j, relativize C (member i j) = member i j :=
  fun C i j => relativize_rel_of_isRelation C 0 _ isRelation_mem

theorem relativize_iffCode : ∀ C A B,
    relativize C (iffCode A B) = iffCode (relativize C A) (relativize C B) := by
  intro C A B
  change relativize C (conj (imp A B) (imp B A)) = _
  rw [relativize_conj C, relativize_imp C A B, relativize_imp C B A]
  rfl

/-- The bounded comprehension formula with each quantifier restricted to `C`.
The predicate `p` is supplied in its interpreted form. -/
fol_def formulaInClass over SetTheory (C : Nat) (p : formula of 2) : formula :=
  ∀ a, (classPredicate C)(a) →
    (∀ x, (classPredicate C)(x) → p(a, x) → x ∈ a) →
    ¬ ∀ b, (classPredicate C)(b) → ¬ ∀ x, (classPredicate C)(x) → (x ∈ b ↔ p(a, x))

/-- The bounded premise and the subset conclusion both use the predicate interpreted in the
class. The conclusion first reserves a fresh slot for the output set. -/
theorem relativize_formula : ∀ C, bound language C ≤ 1 → ∀ p,
    relativize C (separation.formula p) =
      formulaInClass C (relativize C p) := by
  intro C hC p
  let P := subst (outputSubst) language p
  let M := member 0 1
  let B := all (imp p M)
  let D := all (iffCode M P)
  rw [formula_eq p]
  change relativize C (all (imp B (ex D))) = _
  rw [relativize_all C, relativize_imp C B (ex D), relativize_all C (imp p M),
    relativize_imp C p M, relativize_member C 0 1, relativize_ex C D,
    relativize_all C (iffCode M P), relativize_iffCode C M P, relativize_member C 0 1]
  rw [relativize_subst_of_bound_le_one outputSubst C hC p]
  rfl

/-- A derivation of the interpreted instance gives a derivation with one class premise for
each free parameter slot of the source instance. -/
theorem isProofOf_guarded_of_formulaInClass (T : Nat → Nat → Nat) : ∀ C, bound language C ≤ 1 →
    ∀ p q, IsProofOf language T (formulaInClass C (relativize C p)) q →
      IsProofOf language T (guarded C (bound language (separation.formula p))
        (separation.formula p))
        (guardOpenLift C (bound language (separation.formula p))
          (formulaInClass C (relativize C p)) q) := by
  intro C hC p q hq
  let n := bound language (separation.formula p)
  let A := formulaInClass C (relativize C p)
  have lifted := guardOpenLift_correct T C n A q hq
  change IsProofOf language T (guardOpen C n (relativize C (separation.formula p)))
    (guardOpenLift C n A q)
  rw [relativize_formula C hC p]
  exact lifted

end FOL.ZF.separation

namespace FOL

open SetTheory

namespace ZF

/-- `isSingleAxiom A` returns `1` if `A` is the code of one of the seven single-sentence axioms
of `ZF`, and `0` otherwise. -/
def isSingleAxiom : Nat → Nat := fun A =>
  bor (eqb A extensionality.formula) (bor (eqb A emptySet.formula) (bor (eqb A pairing.formula)
    (bor (eqb A unionSet.formula) (bor (eqb A powerSet.formula) (bor (eqb A infinity.formula)
      (bor (eqb A foundation.formula) 0))))))

theorem isAxiomOf_bool : ∀ A w, IsBool (isAxiomOf A w) := fun A w => bor_bool _ _

/-! ## Proof selection for the single-sentence axioms of ZF -/

/-- Choose from the supplied proofs of extensionality, empty set, pairing, union, power set,
infinity, and foundation, in that order. -/
def translateSingleAxiom : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat :=
  fun ext emp pair union power inf found A =>
    ite (eqb A extensionality.formula) ext
      (ite (eqb A emptySet.formula) emp
        (ite (eqb A pairing.formula) pair
          (ite (eqb A unionSet.formula) union
            (ite (eqb A powerSet.formula) power
              (ite (eqb A infinity.formula) inf found)))))

theorem translateSingleAxiom_eq : ∀ ext emp pair union power inf found A,
    translateSingleAxiom ext emp pair union power inf found A =
      ite (eqb A extensionality.formula) ext
        (ite (eqb A emptySet.formula) emp
          (ite (eqb A pairing.formula) pair
            (ite (eqb A unionSet.formula) union
              (ite (eqb A powerSet.formula) power
                (ite (eqb A infinity.formula) inf found))))) :=
  fun ext emp pair union power inf found A => rfl

theorem translateSingleAxiom_correct_in (T : Nat → Nat → Nat) (view : Nat → Nat) :
    ∀ ext emp pair union power inf found,
    IsProofOf language T (view extensionality.formula) ext →
    IsProofOf language T (view emptySet.formula) emp →
    IsProofOf language T (view pairing.formula) pair →
    IsProofOf language T (view unionSet.formula) union →
    IsProofOf language T (view powerSet.formula) power →
    IsProofOf language T (view infinity.formula) inf →
    IsProofOf language T (view foundation.formula) found →
    ∀ A, isSingleAxiom A = 1 → IsProofOf language T (view A)
      (translateSingleAxiom ext emp pair union power inf found A) := by
  intro ext emp pair union power inf found hExt hEmp hPair hUnion hPower hInf hFound A hA
  rw [translateSingleAxiom_eq ext emp pair union power inf found A]
  rw [isSingleAxiom] at hA
  have lookup : ∀ B p, ¬ eqb A B = 0 → IsProofOf language T (view B) p →
      IsProofOf language T (view A) p := by
    intro B p nonzero proof
    have equal := and_left (decidedBy_eqb A B) nonzero
    rw [equal]
    exact proof
  by_cases h₁ : eqb A extensionality.formula = 0
  · rw [h₁, ite_zero]
    by_cases h₂ : eqb A emptySet.formula = 0
    · rw [h₂, ite_zero]
      by_cases h₃ : eqb A pairing.formula = 0
      · rw [h₃, ite_zero]
        by_cases h₄ : eqb A unionSet.formula = 0
        · rw [h₄, ite_zero]
          by_cases h₅ : eqb A powerSet.formula = 0
          · rw [h₅, ite_zero]
            by_cases h₆ : eqb A infinity.formula = 0
            · rw [h₆, ite_zero]
              have last : ¬ eqb A foundation.formula = 0 := by
                intro h₇
                rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇] at hA
                exact zero_ne_succ 0 hA
              exact lookup foundation.formula found last hFound
            · rw [ite_of_ne_zero _ _ _ h₆]
              exact lookup infinity.formula inf h₆ hInf
          · rw [ite_of_ne_zero _ _ _ h₅]
            exact lookup powerSet.formula power h₅ hPower
        · rw [ite_of_ne_zero _ _ _ h₄]
          exact lookup unionSet.formula union h₄ hUnion
      · rw [ite_of_ne_zero _ _ _ h₃]
        exact lookup pairing.formula pair h₃ hPair
    · rw [ite_of_ne_zero _ _ _ h₂]
      exact lookup emptySet.formula emp h₂ hEmp
  · rw [ite_of_ne_zero _ _ _ h₁]
    exact lookup extensionality.formula ext h₁ hExt

theorem translateSingleAxiom_correct (view : Nat → Nat) : ∀ ext emp pair union power inf found,
    IsProofOf language isAxiomOf (view extensionality.formula) ext →
    IsProofOf language isAxiomOf (view emptySet.formula) emp →
    IsProofOf language isAxiomOf (view pairing.formula) pair →
    IsProofOf language isAxiomOf (view unionSet.formula) union →
    IsProofOf language isAxiomOf (view powerSet.formula) power →
    IsProofOf language isAxiomOf (view infinity.formula) inf →
    IsProofOf language isAxiomOf (view foundation.formula) found →
    ∀ A, isSingleAxiom A = 1 → IsProofOf language isAxiomOf (view A)
      (translateSingleAxiom ext emp pair union power inf found A) :=
  translateSingleAxiom_correct_in isAxiomOf view

/-- Seven individual ZF derivations suffice to choose proof codes for every single-sentence
axiom. -/
theorem exists_translateSingleAxiom (view : Nat → Nat) :
    Provable language isAxiomOf (view extensionality.formula) →
    Provable language isAxiomOf (view emptySet.formula) →
    Provable language isAxiomOf (view pairing.formula) →
    Provable language isAxiomOf (view unionSet.formula) →
    Provable language isAxiomOf (view powerSet.formula) →
    Provable language isAxiomOf (view infinity.formula) →
    Provable language isAxiomOf (view foundation.formula) →
    ∃ ext emp pair union power inf found,
      ∀ A, isSingleAxiom A = 1 → IsProofOf language isAxiomOf (view A)
        (translateSingleAxiom ext emp pair union power inf found A) := by
  rintro ⟨ext, he⟩ ⟨emp, hm⟩ ⟨pair, hp⟩ ⟨union, hu⟩ ⟨power, hw⟩ ⟨inf, hi⟩ ⟨found, hf⟩
  exact ⟨ext, emp, pair, union, power, inf, found,
    translateSingleAxiom_correct view ext emp pair union power inf found he hm hp hu hw hi hf⟩

/-! ## Relativizing ZF derivations -/

/-- `relativizeAxiom single sep rep A w` gives the translated proof for a `ZF` axiom leaf.
For Separation or Replacement, `w` supplies the predicate code to `sep` or `rep`, respectively.
For a single-sentence axiom, `single A` supplies its proof. -/
def relativizeAxiom (single sep rep : Nat → Nat) : Nat → Nat → Nat := fun A w =>
  ite (eqb (unpairLeft w) 7) (sep (unpairRight w))
    (ite (eqb (unpairLeft w) 8) (rep (unpairRight w)) (single A))

theorem relativizeAxiom_correct (T : Nat → Nat → Nat) (single sep rep : Nat → Nat) : ∀ C,
    (∀ A, isSingleAxiom A = 1 → IsProofOf language T (guardedFormula C A) (single A)) →
    (∀ q, IsProofOf language T (guardedFormula C (separation.formula q)) (sep q)) →
    (∀ q, IsProofOf language T (guardedFormula C (replacement.formula q)) (rep q)) →
    ∀ A w, isAxiomOf A w = 1 → IsProofOf language T (guardedFormula C A)
      (relativizeAxiom single sep rep A w) := by
  intro C hf hs hr A w valid
  rw [isAxiomOf] at valid
  have hz : IsBool 0 := by left; rfl
  repeat rw [bor_eq_one_of_bool _ _ (band_bool _ _) (bor_bool _ _)] at valid
  rw [bor_eq_one_of_bool _ _ (band_bool _ _) hz] at valid
  rcases valid with h | h | h | h | h | h | h | h | h | h
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have code := and_left (eqb_eq_one _ _) (and_left both)
    rw [relativizeAxiom, code, unpairLeft_pair]
    apply hf A
    rw [isSingleAxiom]
    exact bor_eq_one_of_left_eq_one _ _ (and_right both)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have code := and_left (eqb_eq_one _ _) (and_left both)
    rw [relativizeAxiom, code, unpairLeft_pair]
    apply hf A
    rw [isSingleAxiom]
    apply bor_eq_one_of_right_eq_one
    exact bor_eq_one_of_left_eq_one _ _ (and_right both)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have code := and_left (eqb_eq_one _ _) (and_left both)
    rw [relativizeAxiom, code, unpairLeft_pair]
    apply hf A
    rw [isSingleAxiom]
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    exact bor_eq_one_of_left_eq_one _ _ (and_right both)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have code := and_left (eqb_eq_one _ _) (and_left both)
    rw [relativizeAxiom, code, unpairLeft_pair]
    apply hf A
    rw [isSingleAxiom]
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    exact bor_eq_one_of_left_eq_one _ _ (and_right both)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have code := and_left (eqb_eq_one _ _) (and_left both)
    rw [relativizeAxiom, code, unpairLeft_pair]
    apply hf A
    rw [isSingleAxiom]
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    exact bor_eq_one_of_left_eq_one _ _ (and_right both)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have code := and_left (eqb_eq_one _ _) (and_left both)
    rw [relativizeAxiom, code, unpairLeft_pair]
    apply hf A
    rw [isSingleAxiom]
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    exact bor_eq_one_of_left_eq_one _ _ (and_right both)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have code := and_left (eqb_eq_one _ _) (and_left both)
    rw [relativizeAxiom, code, unpairLeft_pair]
    apply hf A
    rw [isSingleAxiom]
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    apply bor_eq_one_of_right_eq_one
    exact bor_eq_one_of_left_eq_one _ _ (and_right both)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have tag := and_left (eqb_eq_one _ _) (and_left both)
    have shape := and_left (eqb_eq_one _ _) (and_right both)
    rw [relativizeAxiom, tag, shape]
    exact hs (unpairRight w)
  · have both := and_left (band_eq_one_of_bool _ _ (eqb_bool _ _) (eqb_bool _ _)) h
    have tag := and_left (eqb_eq_one _ _) (and_left both)
    have shape := and_left (eqb_eq_one _ _) (and_right both)
    rw [relativizeAxiom, tag, shape]
    exact hr (unpairRight w)
  · exact false_elim (zero_ne_succ 0 h)

/-- Relativize a ZF proof to the class C in the target theory T. The number inhabited
codes a T-proof of ∃ x, C(x). Open conclusions get one class premise per free variable slot. -/
def relativizeProof (T : Nat → Nat → Nat) (single sep rep : Nat → Nat) : Nat → Nat → Nat → Nat :=
    fun C =>
  translateProof T (relativizeAxiom single sep rep) C

theorem relativizeProof_correct (T : Nat → Nat → Nat) (single sep rep : Nat → Nat) : ∀ C inhabited,
    Formula.bound language C ≤ 1 → IsProofOf language T (Formula.ex C) inhabited →
    (∀ A, isSingleAxiom A = 1 → IsProofOf language T (guardedFormula C A) (single A)) →
    (∀ q, IsProofOf language T (guardedFormula C (separation.formula q)) (sep q)) →
    (∀ q, IsProofOf language T (guardedFormula C (replacement.formula q)) (rep q)) →
    ∀ A p, IsProofOf language isAxiomOf A p → IsProofOf language T (guardedFormula C A)
      (relativizeProof T single sep rep C inhabited p) := by
  intro C inhabited bound hi hf hs hr
  exact translateProof_correct isAxiomOf T (relativizeAxiom single sep rep) C inhabited bound hi
    (relativizeAxiom_correct T single sep rep C hf hs hr)

end ZF

end FOL

end
