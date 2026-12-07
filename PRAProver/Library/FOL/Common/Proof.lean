module

public import PRAProver.Library.FOL.Common.LogicalAxiom
meta import PRAProver.Library.Tactic.Witness.Extract

/-!
# Numerical Hilbert proofs and provability

This module encodes first-order proofs as natural numbers, checks their inference rules, and
proves that the proof constructors produce accepted proofs. It also derives proofs of the
logical axioms and proves universal instantiation for arbitrary formula and term codes.

For a first-order language `L` and a theory `T` of formulas, the Hilbert proof system has four
rules:

- Logical axiom: `T ⊢ A` if `A` is an instance of a schema in `LogicalAxiom.lean`.
- Hypothesis: `T ⊢ A` if `A ∈ T`.
- Modus ponens (MP): `T ⊢ A` if `T ⊢ B → A` and `T ⊢ B`.
- Generalization (GEN): `T ⊢ ∀ A` if `T ⊢ A`, binding surrounding position `0`.

Proofs are finite trees whose leaves are logical axioms or theory axioms. Theory axioms and
proof conclusions may contain surrounding variable positions, with theory axioms understood
universally, so GEN applies at any node.
-/

@[expose] public section

pra

namespace FOL

/-! ## Proof trees and recursion

Proof trees are encoded in `Nat`. Each node stores a rule tag, its conclusion formula, and
its premise subtrees, using `S (pair rule (pair conclusion premises))`:

- `Proof.axiom A w` is encoded as `S (pair 0 (pair A w))`.
- `Proof.hypothesis A w` is encoded as `S (pair 1 (pair A w))`.
- `Proof.mp A p q` is encoded as `S (pair 2 (pair A (pair p q)))`.
- `Proof.gen A p` is encoded as `S (pair 3 (pair (Formula.all A) p))`.

Here `A` is a formula code, and `p`, `q` are complete subtree codes. In `Proof.mp`, `p` proves
`B → A` and `q` proves `B`; in `Proof.gen`, `p` proves `A`.

Taking the predecessor and unpairing recovers the node fields through `Proof.rule`,
`Proof.conclusion`, and `Proof.premises`. A leaf stores the schema witness in its last field. Code
`0` and rule tags above `3` are invalid. Every subtree code is smaller than its parent, so numerical
course-of-values recursion can traverse the tree.

- `Proof.mp'` extracts the consequent of an implication proof and constructs a modus ponens node.
- `Proof.rec` computes a function on proof trees by course-of-values recursion over the four node
  constructors.
-/

namespace Proof

/-- `Proof.axiom A w` encodes a logical axiom leaf with conclusion formula code `A` and schema
witness `w`. -/
def «axiom» : Nat → Nat → Nat := fun A w => S (pair 0 (pair A w))

/-- `Proof.hypothesis A w` encodes a theory axiom leaf with conclusion formula code `A` and axiom
witness `w`. -/
def hypothesis : Nat → Nat → Nat := fun A w => S (pair 1 (pair A w))

/--
`Proof.mp A p q` encodes modus ponens with conclusion formula code `A`, implication subtree
code `p`, and antecedent subtree code `q`.
-/
def mp : Nat → Nat → Nat → Nat := fun A p q => S (pair 2 (pair A (pair p q)))

/--
`Proof.gen A p` encodes generalization from subtree code `p`, whose conclusion should be formula
code `A`, to `Formula.all A`.
-/
def gen : Nat → Nat → Nat := fun A p => S (pair 3 (pair (Formula.all A) p))

/--
`Proof.rule prf` reads the rule tag of a nonzero tree code: `0` for a logical axiom, `1` for a
hypothesis, `2` for modus ponens, and `3` for generalization. Other tags are invalid.
-/
def rule : Nat → Nat := fun prf => unpairLeft (pred prf)

/-- `Proof.conclusion prf` reads the conclusion formula code at the root of tree code `prf`. -/
def conclusion : Nat → Nat := fun prf => unpairLeft (unpairRight (pred prf))

/--
`Proof.premises prf` extracts the payload of a nonzero node code `prf`: the witness `w` for a leaf,
the pair `pair p q` of premise subtree codes for modus ponens, or the premise subtree code `p` for
generalization.
-/
def premises : Nat → Nat := fun prf => unpairRight (unpairRight (pred prf))

/-- Apply a proof of an implication to a proof of its antecedent. The implication
conclusion supplies the consequent code; `IsProofOf.mp'` states the required premises. -/
def mp' : Nat → Nat → Nat → Nat := fun L p q =>
  mp (unpairRight (Formula.arg L (conclusion p))) p q

theorem rule_axiom : ∀ A w, rule (Proof.axiom A w) = 0 := by
  intro A w
  rw [rule, Proof.axiom, pred_succ, unpairLeft_pair]

theorem conclusion_axiom : ∀ A w, conclusion (Proof.axiom A w) = A := by
  intro A w
  rw [conclusion, Proof.axiom, pred_succ, unpairRight_pair, unpairLeft_pair]

theorem premises_axiom : ∀ A w, premises (Proof.axiom A w) = w := by
  intro A w
  rw [premises, Proof.axiom, pred_succ, unpairRight_pair, unpairRight_pair]

theorem rule_hypothesis : ∀ A w, rule (hypothesis A w) = 1 := by
  intro A w
  rw [rule, hypothesis, pred_succ, unpairLeft_pair]

theorem conclusion_hypothesis : ∀ A w, conclusion (hypothesis A w) = A := by
  intro A w
  rw [conclusion, hypothesis, pred_succ, unpairRight_pair, unpairLeft_pair]

theorem premises_hypothesis : ∀ A w, premises (hypothesis A w) = w := by
  intro A w
  rw [premises, hypothesis, pred_succ, unpairRight_pair, unpairRight_pair]

theorem rule_mp : ∀ A p q, rule (mp A p q) = 2 := by
  intro A p q
  rw [rule, mp, pred_succ, unpairLeft_pair]

theorem conclusion_mp : ∀ A p q, conclusion (mp A p q) = A := by
  intro A p q
  rw [conclusion, mp, pred_succ, unpairRight_pair, unpairLeft_pair]

theorem premises_mp : ∀ A p q, premises (mp A p q) = pair p q := by
  intro A p q
  rw [premises, mp, pred_succ, unpairRight_pair, unpairRight_pair]

theorem rule_gen : ∀ A p, rule (gen A p) = 3 := by
  intro A p
  rw [rule, gen, pred_succ, unpairLeft_pair]

theorem conclusion_gen : ∀ A p, conclusion (gen A p) = Formula.all A := by
  intro A p
  rw [conclusion, gen, pred_succ, unpairRight_pair, unpairLeft_pair]

theorem premises_gen : ∀ A p, premises (gen A p) = p := by
  intro A p
  rw [premises, gen, pred_succ, unpairRight_pair, unpairRight_pair]

theorem left_lt_mp : ∀ A p q, p < mp A p q := by
  intro A p q
  apply and_right (lt_succ p (pair 2 (pair A (pair p q))))
  exact le_trans _ _ _ (left_le_pair p q)
    (le_trans _ _ _ (right_le_pair A (pair p q)) (right_le_pair 2 (pair A (pair p q))))

theorem right_lt_mp : ∀ A p q, q < mp A p q := by
  intro A p q
  apply and_right (lt_succ q (pair 2 (pair A (pair p q))))
  exact le_trans _ _ _ (right_le_pair p q)
    (le_trans _ _ _ (right_le_pair A (pair p q)) (right_le_pair 2 (pair A (pair p q))))

theorem premise_lt_gen : ∀ A p, p < gen A p := by
  intro A p
  apply and_right (lt_succ p (pair 3 (pair (Formula.all A) p)))
  exact le_trans _ _ _ (right_le_pair (Formula.all A) p)
    (right_le_pair 3 (pair (Formula.all A) p))

/--
`Proof.rec onAxiom hypothesis mp gen prf` evaluates a function on proof tree code `prf` by
course-of-values recursion:

- `onAxiom A w` and `hypothesis A w` give the values at logical axiom and hypothesis leaves with
  conclusion `A` and witness `w`.
- `mp A p q x y` combines conclusion `A`, premise subtree codes `p` and `q`, and their recursive
  values `x` and `y`.
- `gen A p x` combines the quantified conclusion `A`, premise subtree code `p`, and its recursive
  value `x`.

It returns `0` when `prf = 0` or `Proof.rule prf > 3`.
-/
def rec (onAxiom hypothesis : Nat → Nat → Nat) (mp : Nat → Nat → Nat → Nat → Nat → Nat)
    (gen : Nat → Nat → Nat → Nat) : Nat → Nat := covrec (fun prf history =>
  let k := rule prf;
  let A := conclusion prf;
  let children := premises prf;
  ite prf
    (ite (eqb k 0) (onAxiom A children)
    (ite (eqb k 1) (hypothesis A children)
    (ite (eqb k 2) (mp A (unpairLeft children) (unpairRight children)
      (Sequence.rget history (unpairLeft children))
      (Sequence.rget history (unpairRight children)))
    (ite (eqb k 3) (gen A children (Sequence.rget history children)) 0)))) 0)

theorem rec_zero (onAxiom hypothesis : Nat → Nat → Nat) (mp : Nat → Nat → Nat → Nat → Nat → Nat)
    (gen : Nat → Nat → Nat → Nat) : rec onAxiom hypothesis mp gen 0 = 0 := rfl

theorem rec_axiom (onAxiom hypothesis : Nat → Nat → Nat) (mp : Nat → Nat → Nat → Nat → Nat → Nat)
    (gen : Nat → Nat → Nat → Nat) :
    ∀ A w, rec onAxiom hypothesis mp gen (Proof.axiom A w) = onAxiom A w := by
  intro A w
  rw [rec, covrec, rule_axiom, conclusion_axiom, premises_axiom,
    ite_of_ne_zero _ _ _ (succ_ne_zero (pred (Proof.axiom A w)))]
  rfl

theorem rec_hypothesis (onAxiom hypothesis : Nat → Nat → Nat) (mp : Nat → Nat → Nat → Nat → Nat →
    Nat)
    (gen : Nat → Nat → Nat → Nat) :
    ∀ A w, rec onAxiom hypothesis mp gen (Proof.hypothesis A w) = hypothesis A w := by
  intro A w
  rw [rec, covrec, rule_hypothesis, conclusion_hypothesis, premises_hypothesis,
    ite_of_ne_zero _ _ _ (succ_ne_zero (pred (Proof.hypothesis A w)))]
  rfl

theorem rec_mp (onAxiom hypothesis : Nat → Nat → Nat) (mp : Nat → Nat → Nat → Nat → Nat → Nat)
    (gen : Nat → Nat → Nat → Nat) :
    ∀ A p q, rec onAxiom hypothesis mp gen (Proof.mp A p q) =
      mp A p q (rec onAxiom hypothesis mp gen p) (rec onAxiom hypothesis mp gen q) := by
  intro A p q
  rw [rec, covrec, rule_mp, conclusion_mp, premises_mp,
    ite_of_ne_zero _ _ _ (succ_ne_zero (pred (Proof.mp A p q))),
    unpairLeft_pair, unpairRight_pair]
  change mp A p q _ _ = _
  rw [Sequence.rget_generate _ p (Proof.mp A p q) (left_lt_mp A p q),
    Sequence.rget_generate _ q (Proof.mp A p q) (right_lt_mp A p q)]
  rfl

theorem rec_gen (onAxiom hypothesis : Nat → Nat → Nat) (mp : Nat → Nat → Nat → Nat → Nat → Nat)
    (gen : Nat → Nat → Nat → Nat) :
    ∀ A p, rec onAxiom hypothesis mp gen (Proof.gen A p) =
      gen (Formula.all A) p (rec onAxiom hypothesis mp gen p) := by
  intro A p
  rw [rec, covrec, rule_gen, conclusion_gen, premises_gen,
    ite_of_ne_zero _ _ _ (succ_ne_zero (pred (Proof.gen A p)))]
  change gen (Formula.all A) p _ = _
  rw [Sequence.rget_generate _ p (Proof.gen A p) (premise_lt_gen A p)]
  rfl

end Proof

/-! ## Proofs and provability in a theory

A theory is represented by a binary function `T` where `T A w = 1` means that witness `w` certifies
formula code `A` as an axiom of `T`.

- `isProof L T prf` returns `1` when `prf` is a valid proof tree in language code `L` over theory
  `T`, and `0` otherwise.
- `IsProofOf L T A prf` states that `isProof L T prf = 1` and `Proof.conclusion prf = A`.
- `Provable L T A` states that some proof tree `prf` satisfies `IsProofOf L T A prf`.
-/

/--
`isProof L T prf` returns `1` when `prf` encodes a valid proof tree in language code `L` over
theory `T`, and `0` otherwise:

- `Proof.axiom A w` requires `isLogicalAxiomOf L A w = 1`.
- `Proof.hypothesis A w` requires `T A w = 1`.
- `Proof.mp A p q` requires valid subtrees `p` and `q` with
  `Proof.conclusion p = Formula.imp (Proof.conclusion q) A`.
- `Proof.gen A p` requires a valid subtree `p` with `Proof.conclusion p = A`.

Formulas at any node may contain free variable indices, so generalization applies to any conclusion.
-/
def isProof (L : Nat) (T : Nat → Nat → Nat) : Nat → Nat :=
  Proof.rec (fun A w => eqb (isLogicalAxiomOf L A w) 1) (fun A w => eqb (T A w) 1)
    (fun A p q x y => band (band x y)
      (eqb (Proof.conclusion p) (Formula.imp (Proof.conclusion q) A)))
    (fun A p x => band x (eqb A (Formula.all (Proof.conclusion p))))

theorem isProof_zero (L : Nat) (T : Nat → Nat → Nat) : isProof L T 0 = 0 := rfl

theorem isProof_axiom_eq (L : Nat) (T : Nat → Nat → Nat) : ∀ A w,
    isProof L T (Proof.axiom A w) = eqb (isLogicalAxiomOf L A w) 1 := by
  intro A w
  rw [isProof, Proof.rec_axiom _ _ _ _]

theorem isProof_hypothesis_eq (L : Nat) (T : Nat → Nat → Nat) : ∀ A w,
    isProof L T (Proof.hypothesis A w) = eqb (T A w) 1 := by
  intro A w
  rw [isProof, Proof.rec_hypothesis _ _ _ _]

theorem isProof_mp_eq (L : Nat) (T : Nat → Nat → Nat) : ∀ A p q,
    isProof L T (Proof.mp A p q) = band (band (isProof L T p) (isProof L T q))
      (eqb (Proof.conclusion p) (Formula.imp (Proof.conclusion q) A)) := by
  intro A p q
  rw [isProof, Proof.rec_mp _ _ _ _]
  rfl

theorem isProof_gen_eq (L : Nat) (T : Nat → Nat → Nat) : ∀ A p,
    isProof L T (Proof.gen A p) = band (isProof L T p)
      (eqb (Formula.all A) (Formula.all (Proof.conclusion p))) := by
  intro A p
  rw [isProof, Proof.rec_gen _ _ _ _]
  rfl

theorem isProof_node_eq (L : Nat) (T : Nat → Nat → Nat) : ∀ k A children,
    isProof L T (S (pair k (pair A children))) =
      ite (eqb k 0) (eqb (isLogicalAxiomOf L A children) 1)
        (ite (eqb k 1) (eqb (T A children) 1)
          (ite (eqb k 2)
            (band (band (isProof L T (unpairLeft children))
              (isProof L T (unpairRight children)))
              (eqb (Proof.conclusion (unpairLeft children))
                (Formula.imp (Proof.conclusion (unpairRight children)) A)))
            (ite (eqb k 3) (band (isProof L T children)
              (eqb A (Formula.all (Proof.conclusion children)))) 0))) := by
  intro k A children
  have hc : children < S (pair k (pair A children)) :=
    lt_of_le_of_lt _ _ _
      (le_trans _ _ _ (right_le_pair A children) (right_le_pair k (pair A children)))
      (lt_succ_self (pair k (pair A children)))
  have hl := lt_of_le_of_lt _ _ _ (unpairLeft_le children) hc
  have hr := lt_of_le_of_lt _ _ _ (unpairRight_le children) hc
  rw [isProof, Proof.rec, covrec, Proof.rule, Proof.conclusion, Proof.premises,
    pred_succ, unpairLeft_pair, unpairRight_pair, unpairLeft_pair, unpairRight_pair,
    ite_succ, Sequence.rget_generate _ _ _ hl, Sequence.rget_generate _ _ _ hr,
    Sequence.rget_generate _ _ _ hc]
  rfl

theorem isProof_bool (L : Nat) (T : Nat → Nat → Nat) : ∀ prf, IsBool (isProof L T prf) := by
  intro prf
  unfold isProof Proof.rec covrec
  have hz : IsBool 0 := by left; rfl
  exact ite_bool _ _ _ (ite_bool _ _ _
    (eqb_bool _ _) (ite_bool _ _ _ (eqb_bool _ _)
      (ite_bool _ _ _ (band_bool _ _) (ite_bool _ _ _ (band_bool _ _) hz)))) hz

/-- `IsProofOf L T A p` states that proof code `p` is accepted in language `L` over theory `T`
and has conclusion formula code `A`. Its two numerical equations form a quantifier-free predicate,
suitable for induction on proof-code builders. -/
def IsProofOf (L : Nat) (T : Nat → Nat → Nat) : Nat → Nat → QFProp :=
  fun A p => isProof L T p = 1 ∧ Proof.conclusion p = A

/--
`Provable L T A` states that formula code `A` has a checked proof in language code `L` over
theory `T`.
-/
def Provable (L : Nat) (T : Nat → Nat → Nat) : Nat → Prop := fun A =>
  ∃ prf, IsProofOf L T A prf

theorem IsProofOf.provable (L : Nat) (T : Nat → Nat → Nat) : ∀ A p,
    IsProofOf L T A p → Provable L T A := fun A p h => ⟨p, h⟩

/-! ## Construction of checked proofs

The proof-construction lemmas justify the four inference rules for checked proof trees.
-/

theorem isProof_axiom (L : Nat) (T : Nat → Nat → Nat) : ∀ A w,
    isLogicalAxiomOf L A w = 1 → isProof L T (Proof.axiom A w) = 1 := by
  intro A w h
  rw [isProof_axiom_eq L T, h]
  rfl

theorem isProof_hypothesis (L : Nat) (T : Nat → Nat → Nat) : ∀ A w,
    T A w = 1 → isProof L T (Proof.hypothesis A w) = 1 := by
  intro A w ht
  rw [isProof_hypothesis_eq L T, ht]
  rfl

theorem isProof_mp (L : Nat) (T : Nat → Nat → Nat) : ∀ A p q,
    isProof L T p = 1 → isProof L T q = 1 →
    Proof.conclusion p = Formula.imp (Proof.conclusion q) A →
    isProof L T (Proof.mp A p q) = 1 := by
  intro A p q hp hq he
  rw [isProof_mp_eq L T, hp, hq, he, eqb_self]
  rfl

theorem isProof_gen (L : Nat) (T : Nat → Nat → Nat) : ∀ A p,
    isProof L T p = 1 → Proof.conclusion p = A → isProof L T (Proof.gen A p) = 1 := by
  intro A p hp he
  rw [isProof_gen_eq L T, hp, he, eqb_self]
  rfl

theorem IsProofOf.mp (L : Nat) (T : Nat → Nat → Nat) : ∀ A B p q,
    IsProofOf L T (Formula.imp A B) p → IsProofOf L T A q →
      IsProofOf L T B (Proof.mp B p q) := by
  intro A B p q hp hq
  refine ⟨isProof_mp L T B p q (and_left hp) (and_left hq) ?_, Proof.conclusion_mp B p q⟩
  rw [and_right hp, and_right hq]

theorem IsProofOf.gen (L : Nat) (T : Nat → Nat → Nat) : ∀ A p,
    IsProofOf L T A p → IsProofOf L T (Formula.all A) (Proof.gen A p) := by
  intro A p hp
  exact ⟨isProof_gen L T A p (and_left hp) (and_right hp), Proof.conclusion_gen A p⟩

theorem IsProofOf.mp' (L : Nat) (T : Nat → Nat → Nat) : ∀ A B p q,
    IsProofOf L T (Formula.imp A B) p → IsProofOf L T A q →
      IsProofOf L T B (Proof.mp' L p q) := by
  intro A B p q hp hq
  rw [Proof.mp', and_right hp, Formula.arg_imp, unpairRight_pair]
  exact IsProofOf.mp L T A B p q hp hq

/-! ## Provability rules and logical axioms

The provability lemmas justify the inference rules and logical axiom instances, with congruence
restricted to symbols in the language.
-/

theorem Provable.axiom (L : Nat) (T : Nat → Nat → Nat) : ∀ A w,
    isLogicalAxiomOf L A w = 1 → Provable L T A :=
  fun A w h => ⟨Proof.axiom A w, isProof_axiom L T A w h, Proof.conclusion_axiom A w⟩

theorem Provable.hypothesis (L : Nat) (T : Nat → Nat → Nat) : ∀ A w,
    T A w = 1 → Provable L T A :=
  fun A w h => ⟨Proof.hypothesis A w, isProof_hypothesis L T A w h, Proof.conclusion_hypothesis A w⟩

theorem Provable.mp (L : Nat) (T : Nat → Nat → Nat) : ∀ A B,
    Provable L T (Formula.imp A B) → Provable L T A → Provable L T B := by
  rintro A B ⟨p, hp, ep⟩ ⟨q, hq, eq⟩
  exists Proof.mp B p q
  constructor
  · apply isProof_mp L T B p q hp hq
    rw [eq]
    exact ep
  · exact Proof.conclusion_mp B p q

theorem Provable.gen (L : Nat) (T : Nat → Nat → Nat) : ∀ A,
    Provable L T A → Provable L T (Formula.all A) := by
  rintro A ⟨p, hp, ep⟩
  exact ⟨Proof.gen A p, isProof_gen L T A p hp ep, Proof.conclusion_gen A p⟩

namespace Provable

theorem implication (L : Nat) (T : Nat → Nat → Nat) (A B : Nat) :
    Provable L T (Formula.imp A (Formula.imp B A)) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_implication L A B)

theorem implicationDistribution (L : Nat) (T : Nat → Nat → Nat) (A B C : Nat) :
    Provable L T (Formula.imp (Formula.imp A (Formula.imp B C))
      (Formula.imp (Formula.imp A B) (Formula.imp A C))) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_implicationDistribution L A B C)

theorem contraposition (L : Nat) (T : Nat → Nat → Nat) (A B : Nat) :
    Provable L T
      (Formula.imp (Formula.imp (Formula.neg A) (Formula.neg B)) (Formula.imp B A)) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_contraposition L A B)

theorem quantifierImplication (L : Nat) (T : Nat → Nat → Nat) (A B : Nat) :
    Provable L T (Formula.imp (Formula.all (Formula.imp (Formula.shift L A) B))
      (Formula.imp A (Formula.all B))) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_quantifierImplication L A B)

theorem reflexivity (L : Nat) (T : Nat → Nat → Nat) (t : Nat) :
    Provable L T (Formula.equal L t t) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_reflexivity L t)

theorem symmetry (L : Nat) (T : Nat → Nat → Nat) (s t : Nat) :
    Provable L T (Formula.imp (Formula.equal L s t) (Formula.equal L t s)) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_symmetry L s t)

theorem transitivity (L : Nat) (T : Nat → Nat → Nat) (s t u : Nat) :
    Provable L T (Formula.imp (Formula.equal L s t)
      (Formula.imp (Formula.equal L t u) (Formula.equal L s u))) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_transitivity L s t u)

theorem functionCongruence (L : Nat) (T : Nat → Nat → Nat) (j xs ys : Nat) :
    Language.IsFunction L j →
      Provable L T (Formula.equalPremises L (Language.functionSymbolArity L j) xs ys
        (Formula.equal L (Term.app L j xs) (Term.app L j ys))) :=
  fun h => FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_functionCongruence L j xs ys h)

theorem relationCongruence (L : Nat) (T : Nat → Nat → Nat) (j xs ys : Nat) :
    Language.IsRelation L j →
      Provable L T (Formula.equalPremises L (Language.relationSymbolArity L j) xs ys
        (Formula.imp (Formula.rel L j xs) (Formula.rel L j ys))) :=
  fun h => FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_relationCongruence L j xs ys h)

end Provable

namespace Provable

/-- Universal instantiation for every formula code and every term code. -/
theorem instantiate (L : Nat) (T : Nat → Nat → Nat) (A t : Nat) :
    Provable L T (Formula.imp (Formula.all A) (Formula.instantiate L A t)) :=
  FOL.Provable.axiom L T _ _ (isLogicalAxiomOf_instantiation L A t)

end Provable

end FOL

extract_witness FOL.Provable.contraposition FOL.Provable.functionCongruence FOL.Provable.implication
  FOL.Provable.implicationDistribution FOL.Provable.instantiate FOL.Provable.quantifierImplication
  FOL.Provable.reflexivity FOL.Provable.symmetry FOL.Provable.transitivity

end
