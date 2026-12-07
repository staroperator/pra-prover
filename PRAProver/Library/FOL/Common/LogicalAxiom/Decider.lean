module

public import PRAProver.Library.FOL.Common.LogicalAxiom

/-!
# Decidability of logical axiom membership

`isLogicalAxiom L F` tests whether formula code `F` is an instance of one of the ten logical axiom
schemas in language code `L` without taking a schema witness. For universal instantiation, it
searches for a substitution term code up to `F`. `decidedBy_isLogicalAxiom` proves that
`isLogicalAxiom L F = 1` holds if and only if `IsLogicalAxiom L F` holds.
-/

@[expose] public section

pra

namespace FOL

namespace LogicalAxiom

/-- `isImplication L F` tests whether formula code `F` in language code `L` has the form
`A → (B → A)`. -/
def isImplication : Nat → Nat → Nat := fun L F =>
  let A := unpairLeft (Formula.arg L F);
  let B := unpairLeft (Formula.arg L (unpairRight (Formula.arg L F)));
  eqb F (Formula.imp A (Formula.imp B A))

theorem isImplication_bool : ∀ L F, IsBool (isImplication L F) :=
  fun L F => eqb_bool F _

theorem isImplication_iff : ∀ L F,
    isImplication L F = 1 ↔ ∃ A B, F = Formula.imp A (Formula.imp B A) := by
  intro L F
  constructor
  · intro h
    exact ⟨unpairLeft (Formula.arg L F),
      unpairLeft (Formula.arg L (unpairRight (Formula.arg L F))),
      and_left (eqb_eq_one F _) h⟩
  · rintro ⟨A, B, h⟩
    rw [h, isImplication, eqb_eq_one]
    repeat first | rw [Formula.arg_imp] | rw [unpairLeft_pair] | rw [unpairRight_pair]

/-- `isImplicationDistribution L F` tests whether formula code `F` in language code `L` has the
form `(A → (B → C)) → ((A → B) → (A → C))`. -/
def isImplicationDistribution : Nat → Nat → Nat := fun L F =>
  let premise := unpairLeft (Formula.arg L F);
  let A := unpairLeft (Formula.arg L premise);
  let consequent := unpairRight (Formula.arg L premise);
  let B := unpairLeft (Formula.arg L consequent);
  let C := unpairRight (Formula.arg L consequent);
  eqb F (Formula.imp (Formula.imp A (Formula.imp B C))
    (Formula.imp (Formula.imp A B) (Formula.imp A C)))

theorem isImplicationDistribution_bool : ∀ L F, IsBool (isImplicationDistribution L F) :=
  fun L F => eqb_bool F _

theorem isImplicationDistribution_iff : ∀ L F,
    isImplicationDistribution L F = 1 ↔
      ∃ A B C, F = Formula.imp (Formula.imp A (Formula.imp B C))
        (Formula.imp (Formula.imp A B) (Formula.imp A C)) := by
  intro L F
  constructor
  · intro h
    exact ⟨unpairLeft (Formula.arg L (unpairLeft (Formula.arg L F))),
      unpairLeft (Formula.arg L (unpairRight (Formula.arg L (unpairLeft (Formula.arg L F))))),
      unpairRight (Formula.arg L (unpairRight (Formula.arg L (unpairLeft (Formula.arg L F))))),
      and_left (eqb_eq_one F _) h⟩
  · rintro ⟨A, B, C, h⟩
    rw [h, isImplicationDistribution]
    apply and_right (eqb_eq_one _ _)
    repeat first | rw [Formula.arg_imp] | rw [unpairLeft_pair] | rw [unpairRight_pair]

/-- `isContraposition L F` tests whether formula code `F` in language code `L` has the form
`(¬ A → ¬ B) → (B → A)`. -/
def isContraposition : Nat → Nat → Nat := fun L F =>
  let consequent := unpairRight (Formula.arg L F);
  let A := unpairRight (Formula.arg L consequent);
  let B := unpairLeft (Formula.arg L consequent);
  eqb F (Formula.imp (Formula.imp (Formula.neg A) (Formula.neg B)) (Formula.imp B A))

theorem isContraposition_bool : ∀ L F, IsBool (isContraposition L F) :=
  fun L F => eqb_bool F _

theorem isContraposition_iff : ∀ L F,
    isContraposition L F = 1 ↔
      ∃ A B, F = Formula.imp (Formula.imp (Formula.neg A) (Formula.neg B))
        (Formula.imp B A) := by
  intro L F
  constructor
  · intro h
    exact ⟨unpairRight (Formula.arg L (unpairRight (Formula.arg L F))),
      unpairLeft (Formula.arg L (unpairRight (Formula.arg L F))),
      and_left (eqb_eq_one F _) h⟩
  · rintro ⟨A, B, h⟩
    rw [h, isContraposition]
    apply and_right (eqb_eq_one _ _)
    repeat first | rw [Formula.arg_imp] | rw [unpairLeft_pair] | rw [unpairRight_pair]

/-- `isQuantifierImplication L F` tests whether formula code `F` in language code `L` has the form
`∀ (↑A → B) → (A → ∀ B)`. -/
def isQuantifierImplication : Nat → Nat → Nat := fun L F =>
  let consequent := unpairRight (Formula.arg L F);
  let A := unpairLeft (Formula.arg L consequent);
  let B := Formula.arg L (unpairRight (Formula.arg L consequent));
  eqb F (Formula.imp (Formula.all (Formula.imp (Formula.shift L A) B))
    (Formula.imp A (Formula.all B)))

theorem isQuantifierImplication_bool : ∀ L F, IsBool (isQuantifierImplication L F) :=
  fun L F => eqb_bool F _

theorem isQuantifierImplication_iff : ∀ L F,
    isQuantifierImplication L F = 1 ↔
      ∃ A B, F = Formula.imp (Formula.all (Formula.imp (Formula.shift L A) B))
        (Formula.imp A (Formula.all B)) := by
  intro L F
  constructor
  · intro h
    exact ⟨unpairLeft (Formula.arg L (unpairRight (Formula.arg L F))),
      Formula.arg L (unpairRight (Formula.arg L (unpairRight (Formula.arg L F)))),
      and_left (eqb_eq_one F _) h⟩
  · rintro ⟨A, B, h⟩
    rw [h, isQuantifierImplication]
    apply and_right (eqb_eq_one _ _)
    repeat first | rw [Formula.arg_imp] | rw [Formula.arg_all]
      | rw [unpairLeft_pair] | rw [unpairRight_pair]

/-- `isReflexivity L F` tests whether formula code `F` in language code `L` has the form `t = t`. -/
def isReflexivity : Nat → Nat → Nat := fun L F =>
  let t := unpairLeft (Formula.arg L F);
  eqb F (Formula.equal L t t)

theorem isReflexivity_bool : ∀ L F, IsBool (isReflexivity L F) :=
  fun L F => eqb_bool F _

theorem isReflexivity_iff : ∀ L F,
    isReflexivity L F = 1 ↔ ∃ t, F = Formula.equal L t t := by
  intro L F
  constructor
  · intro h
    exact ⟨unpairLeft (Formula.arg L F), and_left (eqb_eq_one F _) h⟩
  · rintro ⟨t, h⟩
    rw [h, isReflexivity]
    apply and_right (eqb_eq_one _ _)
    repeat first | rw [Formula.arg_imp] | rw [Formula.arg_equal]
      | rw [unpairLeft_pair] | rw [unpairRight_pair]

/-- `isSymmetry L F` tests whether formula code `F` in language code `L` has the form
`s = t → t = s`. -/
def isSymmetry : Nat → Nat → Nat := fun L F =>
  let premise := unpairLeft (Formula.arg L F);
  let s := unpairLeft (Formula.arg L premise);
  let t := unpairRight (Formula.arg L premise);
  eqb F (Formula.imp (Formula.equal L s t) (Formula.equal L t s))

theorem isSymmetry_bool : ∀ L F, IsBool (isSymmetry L F) :=
  fun L F => eqb_bool F _

theorem isSymmetry_iff : ∀ L F,
    isSymmetry L F = 1 ↔ ∃ s t, F = Formula.imp (Formula.equal L s t) (Formula.equal L t s) := by
  intro L F
  constructor
  · intro h
    exact ⟨unpairLeft (Formula.arg L (unpairLeft (Formula.arg L F))),
      unpairRight (Formula.arg L (unpairLeft (Formula.arg L F))),
      and_left (eqb_eq_one F _) h⟩
  · rintro ⟨s, t, h⟩
    rw [h, isSymmetry]
    apply and_right (eqb_eq_one _ _)
    repeat first | rw [Formula.arg_imp] | rw [Formula.arg_equal]
      | rw [unpairLeft_pair] | rw [unpairRight_pair]

/-- `isTransitivity L F` tests whether formula code `F` in language code `L` has the form
`s = t → (t = u → s = u)`. -/
def isTransitivity : Nat → Nat → Nat := fun L F =>
  let premise := unpairLeft (Formula.arg L F);
  let s := unpairLeft (Formula.arg L premise);
  let t := unpairRight (Formula.arg L premise);
  let u := unpairRight (Formula.arg L (unpairRight
    (Formula.arg L (unpairRight (Formula.arg L F)))));
  eqb F (Formula.imp (Formula.equal L s t)
    (Formula.imp (Formula.equal L t u) (Formula.equal L s u)))

theorem isTransitivity_bool : ∀ L F, IsBool (isTransitivity L F) :=
  fun L F => eqb_bool F _

theorem isTransitivity_iff : ∀ L F,
    isTransitivity L F = 1 ↔
      ∃ s t u, F = Formula.imp (Formula.equal L s t)
        (Formula.imp (Formula.equal L t u) (Formula.equal L s u)) := by
  intro L F
  constructor
  · intro h
    exact ⟨unpairLeft (Formula.arg L (unpairLeft (Formula.arg L F))),
      unpairRight (Formula.arg L (unpairLeft (Formula.arg L F))),
      unpairRight (Formula.arg L (unpairRight (Formula.arg L (unpairRight (Formula.arg L F))))),
      and_left (eqb_eq_one F _) h⟩
  · rintro ⟨s, t, u, h⟩
    rw [h, isTransitivity]
    apply and_right (eqb_eq_one _ _)
    repeat first | rw [Formula.arg_imp] | rw [Formula.arg_equal]
      | rw [unpairLeft_pair] | rw [unpairRight_pair]

/--
`isInstantiation L F` tests whether formula code `F` in language code `L` has the form
`(∀ A) → A[t]`, searching for the replacement term code `t` up to `F`.
An occurrence of `t` in `A[t]` bounds `t` by `F`; when the quantifier position is unused,
term code `0` gives the same instance.
-/
def isInstantiation : Nat → Nat → Nat := fun L F =>
  let antecedent := unpairLeft (Formula.arg L F);
  let A := Formula.arg L antecedent;
  band (eqb (Formula.head L F) 1)
    (band (eqb (Formula.head L antecedent) 2)
      (anyBelow (fun t => eqb F
        (Formula.imp (Formula.all A) (Formula.instantiate L A t))) (S F)))

theorem isInstantiation_bool : ∀ L F, IsBool (isInstantiation L F) :=
  fun L F => band_bool _ _

theorem isInstantiation_iff : ∀ L F,
    isInstantiation L F = 1 ↔ ∃ A t, t ≤ F ∧
      F = Formula.imp (Formula.all A) (Formula.instantiate L A t) := by
  intro L F
  constructor
  · intro h
    have h₁ := and_right (and_left (band_eq_one _ _) h)
    have h₂ := and_right (and_left (band_eq_one _ _)
      (and_right (bool_eq_one _ (band_bool _ _)) h₁))
    have hs := and_right (bool_eq_one _ (anyBelow_bool
      (fun t => eqb F (Formula.imp
        (Formula.all (Formula.arg L (unpairLeft (Formula.arg L F))))
        (Formula.instantiate L (Formula.arg L (unpairLeft (Formula.arg L F))) t))) (S F))) h₂
    rcases and_left (anyBelow_eq_one _ (S F)) hs with ⟨t, ht, he⟩
    exact ⟨Formula.arg L (unpairLeft (Formula.arg L F)), t,
      and_left (lt_succ t F) ht,
      and_left (eqb_eq_one F _) (and_right (bool_eq_one _ (eqb_bool F _)) he)⟩
  · rintro ⟨A, t, ht, he⟩
    rw [he, isInstantiation, Formula.head_imp, Formula.arg_imp, unpairLeft_pair,
      Formula.head_all, Formula.arg_all, eqb_self]
    apply band_eq_one_of_eq_one _ _ rfl
    apply band_eq_one_of_eq_one _ _ rfl
    rw [← he, anyBelow_eq_one _ (S F)]
    exact ⟨t, and_right (lt_succ t F) ht,
      and_left (bool_eq_one _ (eqb_bool F _)) (and_right (eqb_eq_one F _) he)⟩

/-- `isFunctionCongruence L F` tests whether formula code `F` in language code `L` has the form
`s₁ = t₁ → ⋯ → sₙ = tₙ → f(s₁, …, sₙ) = f(t₁, …, tₙ)` for a function symbol `f` of `L`. -/
def isFunctionCongruence : Nat → Nat → Nat := fun L F =>
  let p := Language.functionCount L;
  let f := Language.functionFamilyCount L;
  let count := p + f;
  anyBelow (fun b =>
    let conclusion := iter (fun B => unpairRight (Formula.arg L B))
      (Language.functionSymbolArity L b) F;
    let lhs := unpairLeft (Formula.arg L conclusion);
    let rhs := unpairRight (Formula.arg L conclusion);
    let j := pred (Term.head L lhs);
    let xs := Term.arg L lhs;
    let ys := Term.arg L rhs;
    let entry := ite (ltb j p) j (p + ((j - p) % f));
    band (ltb entry count)
      (eqb F (Formula.equalPremises L (Language.functionSymbolArity L j) xs ys
        (Formula.equal L (Term.app L j xs) (Term.app L j ys))))) count

theorem isFunctionCongruence_bool : ∀ L F, IsBool (isFunctionCongruence L F) :=
  fun L F => anyBelow_bool _ _

theorem isFunctionCongruence_iff : ∀ L F,
    isFunctionCongruence L F = 1 ↔ ∃ j xs ys, Language.IsFunction L j ∧
      F = Formula.equalPremises L (Language.functionSymbolArity L j) xs ys
        (Formula.equal L (Term.app L j xs) (Term.app L j ys)) := by
  intro L F
  let p := Language.functionCount L
  let f := Language.functionFamilyCount L
  let count := p + f
  constructor
  · intro h
    rcases and_left (anyBelow_eq_one _ count) h with ⟨b, hb, he⟩
    let conclusion := iter (fun B => unpairRight (Formula.arg L B))
      (Language.functionSymbolArity L b) F
    let lhs := unpairLeft (Formula.arg L conclusion)
    let rhs := unpairRight (Formula.arg L conclusion)
    let j := pred (Term.head L lhs)
    let xs := Term.arg L lhs
    let ys := Term.arg L rhs
    let shape := Formula.equalPremises L (Language.functionSymbolArity L j) xs ys
      (Formula.equal L (Term.app L j xs) (Term.app L j ys))
    let entry := ite (ltb j p) j (p + ((j - p) % f))
    have ht := and_left (band_eq_one_of_bool (ltb entry count) (eqb F shape)
      (ltb_bool entry count) (eqb_bool F shape))
      (and_right (bool_eq_one _ (band_bool (ltb entry count) (eqb F shape))) he)
    exact ⟨j, xs, ys, and_left (ltb_eq_one entry count) (and_left ht),
      and_left (eqb_eq_one F shape) (and_right ht)⟩
  · rintro ⟨j, xs, ys, hj, he⟩
    rw [isFunctionCongruence, anyBelow_eq_one _]
    let entry := ite (ltb j p) j (p + ((j - p) % f))
    refine ⟨entry, hj, ?_⟩
    have hc : iter (fun B => unpairRight (Formula.arg L B))
        (Language.functionSymbolArity L entry) F =
        Formula.equal L (Term.app L j xs) (Term.app L j ys) := by
      rw [Language.functionSymbolArity_ite_ltb_mod, he, Formula.equalPremises_consequent]
    rw [hc]
    change ¬ band _ _ = 0
    rw [Formula.arg_equal, unpairLeft_pair, unpairRight_pair,
      Term.head_app L j xs hj, pred_succ,
      Term.arg_app L j xs hj, Term.arg_app L j ys hj, ← bool_eq_one _ (band_bool _ _)]
    exact band_eq_one_of_eq_one _ _ (and_right (ltb_eq_one _ _) hj)
      (and_right (eqb_eq_one _ _) he)

/-- `isRelationCongruence L F` tests whether formula code `F` in language code `L` has the form
`s₁ = t₁ → ⋯ → sₙ = tₙ → (R(s₁, …, sₙ) → R(t₁, …, tₙ))` for a relation symbol `R` of `L`. -/
def isRelationCongruence : Nat → Nat → Nat := fun L F =>
  let p := Language.relationCount L;
  let f := Language.relationFamilyCount L;
  let count := p + f;
  anyBelow (fun b =>
    let conclusion := iter (fun B => unpairRight (Formula.arg L B))
      (Language.relationSymbolArity L b) F;
    let lhs := unpairLeft (Formula.arg L conclusion);
    let rhs := unpairRight (Formula.arg L conclusion);
    let j := Formula.relationIndex L lhs;
    let xs := Formula.arg L lhs;
    let ys := Formula.arg L rhs;
    let entry := ite (ltb j p) j (p + ((j - p) % f));
    band (ltb entry count)
      (eqb F (Formula.equalPremises L (Language.relationSymbolArity L j) xs ys
        (Formula.imp (Formula.rel L j xs) (Formula.rel L j ys))))) count

theorem isRelationCongruence_bool : ∀ L F, IsBool (isRelationCongruence L F) :=
  fun L F => anyBelow_bool _ _

theorem isRelationCongruence_iff : ∀ L F,
    isRelationCongruence L F = 1 ↔ ∃ j xs ys, Language.IsRelation L j ∧
      F = Formula.equalPremises L (Language.relationSymbolArity L j) xs ys
        (Formula.imp (Formula.rel L j xs) (Formula.rel L j ys)) := by
  intro L F
  let p := Language.relationCount L
  let f := Language.relationFamilyCount L
  let count := p + f
  constructor
  · intro h
    rcases and_left (anyBelow_eq_one _ count) h with ⟨b, hb, he⟩
    let conclusion := iter (fun B => unpairRight (Formula.arg L B))
      (Language.relationSymbolArity L b) F
    let lhs := unpairLeft (Formula.arg L conclusion)
    let rhs := unpairRight (Formula.arg L conclusion)
    let j := Formula.relationIndex L lhs
    let xs := Formula.arg L lhs
    let ys := Formula.arg L rhs
    let shape := Formula.equalPremises L (Language.relationSymbolArity L j) xs ys
      (Formula.imp (Formula.rel L j xs) (Formula.rel L j ys))
    let entry := ite (ltb j p) j (p + ((j - p) % f))
    have ht := and_left (band_eq_one_of_bool (ltb entry count) (eqb F shape)
      (ltb_bool entry count) (eqb_bool F shape))
      (and_right (bool_eq_one _ (band_bool (ltb entry count) (eqb F shape))) he)
    exact ⟨j, xs, ys, and_left (ltb_eq_one entry count) (and_left ht),
      and_left (eqb_eq_one F shape) (and_right ht)⟩
  · rintro ⟨j, xs, ys, hj, he⟩
    rw [isRelationCongruence]
    apply and_right (anyBelow_eq_one _ count)
    let entry := ite (ltb j p) j (p + ((j - p) % f))
    refine ⟨entry, hj, ?_⟩
    have hc : iter (fun B => unpairRight (Formula.arg L B))
        (Language.relationSymbolArity L entry) F =
        Formula.imp (Formula.rel L j xs) (Formula.rel L j ys) := by
      rw [Language.relationSymbolArity_ite_ltb_mod, he, Formula.equalPremises_consequent]
    rw [hc]
    change ¬ band _ _ = 0
    rw [Formula.arg_imp, unpairLeft_pair, unpairRight_pair,
      Formula.relationIndex_rel L j xs hj,
      Formula.arg_rel L j xs hj, Formula.arg_rel L j ys hj]
    apply and_left (bool_eq_one _ (band_bool _ _))
    exact band_eq_one_of_eq_one _ _ (and_right (ltb_eq_one _ _) hj)
      (and_right (eqb_eq_one _ _) he)

end LogicalAxiom

/--
`isLogicalAxiom L F` returns `1` when formula code `F` in language code `L` is an instance of
one of the ten logical axiom schemas, and `0` otherwise.
-/
def isLogicalAxiom : Nat → Nat → Nat := fun L F =>
  bor (LogicalAxiom.isImplication L F)
    (bor (LogicalAxiom.isImplicationDistribution L F)
    (bor (LogicalAxiom.isContraposition L F)
    (bor (LogicalAxiom.isInstantiation L F)
    (bor (LogicalAxiom.isQuantifierImplication L F)
    (bor (LogicalAxiom.isReflexivity L F)
    (bor (LogicalAxiom.isSymmetry L F)
    (bor (LogicalAxiom.isTransitivity L F)
    (bor (LogicalAxiom.isFunctionCongruence L F)
      (LogicalAxiom.isRelationCongruence L F)))))))))

theorem isLogicalAxiom_bool : ∀ L F, IsBool (isLogicalAxiom L F) :=
  fun L F => bor_bool _ _

/-- Acceptance is equivalent to a schema instance, with the instantiation search bound explicit. -/
theorem isLogicalAxiom_iff : ∀ L F, isLogicalAxiom L F = 1 ↔
    (∃ A B, F = Formula.imp A (Formula.imp B A)) ∨
    (∃ A B C, F = Formula.imp (Formula.imp A (Formula.imp B C))
      (Formula.imp (Formula.imp A B) (Formula.imp A C))) ∨
    (∃ A B, F = Formula.imp (Formula.imp (Formula.neg A) (Formula.neg B)) (Formula.imp B A)) ∨
    (∃ A t, t ≤ F ∧
      F = Formula.imp (Formula.all A) (Formula.instantiate L A t)) ∨
    (∃ A B, F = Formula.imp (Formula.all (Formula.imp (Formula.shift L A) B))
      (Formula.imp A (Formula.all B))) ∨
    (∃ t, F = Formula.equal L t t) ∨
    (∃ s t, F = Formula.imp (Formula.equal L s t) (Formula.equal L t s)) ∨
    (∃ s t u, F = Formula.imp (Formula.equal L s t)
      (Formula.imp (Formula.equal L t u) (Formula.equal L s u))) ∨
    (∃ j xs ys, Language.IsFunction L j ∧
      F = Formula.equalPremises L (Language.functionSymbolArity L j) xs ys
        (Formula.equal L (Term.app L j xs) (Term.app L j ys))) ∨
    (∃ j xs ys, Language.IsRelation L j ∧
      F = Formula.equalPremises L (Language.relationSymbolArity L j) xs ys
        (Formula.imp (Formula.rel L j xs) (Formula.rel L j ys))) := by
  intro L F
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isImplication_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isImplication_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isImplicationDistribution_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isImplicationDistribution_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isContraposition_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isContraposition_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isInstantiation_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isInstantiation_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isQuantifierImplication_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isQuantifierImplication_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isReflexivity_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isReflexivity_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isSymmetry_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isSymmetry_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isTransitivity_bool L F)
    (bor_bool _ _))
  apply or_congr (LogicalAxiom.isTransitivity_iff L F)
  apply iff_trans (bor_eq_one_of_bool _ _ (LogicalAxiom.isFunctionCongruence_bool L F)
    (LogicalAxiom.isRelationCongruence_bool L F))
  apply or_congr (LogicalAxiom.isFunctionCongruence_iff L F)
  exact LogicalAxiom.isRelationCongruence_iff L F

theorem isLogicalAxiom_falsum : ∀ L, isLogicalAxiom L Formula.falsum = 0 := by
  intro L
  rw [bool_eq_zero _ (isLogicalAxiom_bool L Formula.falsum), isLogicalAxiom_iff]
  rintro (⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ |
    ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, he⟩)
  all_goals first
    | exact Formula.imp_ne_zero _ _ (eq_symm he)
    | exact Formula.equal_ne_zero L _ _ (eq_symm he)
    | exact Formula.equalPremises_succ_ne_zero L _ _ _ _ (eq_symm he)

theorem isLogicalAxiom_all : ∀ L body, isLogicalAxiom L (Formula.all body) = 0 := by
  intro L body
  apply and_right (bool_eq_zero _ (isLogicalAxiom_bool L (Formula.all body)))
  intro h
  rcases and_left (isLogicalAxiom_iff L (Formula.all body)) h with
    ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, he⟩ |
    ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
  all_goals have hh := eq_congr (Formula.head L) he
  all_goals rw [Formula.head_all] at hh
  all_goals first
    | rw [Formula.head_imp] at hh
    | rw [Formula.head_equal] at hh
    | rw [Language.functionSymbolArity, Formula.head_equalPremises_succ] at hh
    | rw [Language.relationSymbolArity, Formula.head_equalPremises_succ] at hh
  all_goals first
    | exact succ_ne_zero 0 (succ_inj hh)
    | exact succ_ne_zero 1 hh

theorem isLogicalAxiom_of_implication : ∀ L A B,
    isLogicalAxiom L (Formula.imp A (Formula.imp B A)) = 1 := by
  intro L A B
  apply and_right (isLogicalAxiom_iff L _)
  left
  exact ⟨A, B, rfl⟩

theorem isLogicalAxiom_of_implicationDistribution : ∀ L A B C,
    isLogicalAxiom L (Formula.imp (Formula.imp A (Formula.imp B C))
      (Formula.imp (Formula.imp A B) (Formula.imp A C))) = 1 := by
  intro L A B C
  apply and_right (isLogicalAxiom_iff L _)
  right; left
  exact ⟨A, B, C, rfl⟩

theorem isLogicalAxiom_of_contraposition : ∀ L A B,
    isLogicalAxiom L
      (Formula.imp (Formula.imp (Formula.neg A) (Formula.neg B)) (Formula.imp B A)) = 1 := by
  intro L A B
  apply and_right (isLogicalAxiom_iff L _)
  right; right; left
  exact ⟨A, B, rfl⟩

theorem isLogicalAxiom_of_instantiation : ∀ L A t,
    t ≤ Formula.imp (Formula.all A) (Formula.instantiate L A t) →
    isLogicalAxiom L (Formula.imp (Formula.all A) (Formula.instantiate L A t)) = 1 := by
  intro L A t h
  apply and_right (isLogicalAxiom_iff L _)
  right; right; right; left
  exact ⟨A, t, h, rfl⟩

theorem isLogicalAxiom_of_quantifierImplication : ∀ L A B,
    isLogicalAxiom L (Formula.imp (Formula.all (Formula.imp (Formula.shift L A) B))
      (Formula.imp A (Formula.all B))) = 1 := by
  intro L A B
  apply and_right (isLogicalAxiom_iff L _)
  right; right; right; right; left
  exact ⟨A, B, rfl⟩

theorem isLogicalAxiom_of_reflexivity : ∀ L t,
    isLogicalAxiom L (Formula.equal L t t) = 1 := by
  intro L t
  apply and_right (isLogicalAxiom_iff L _)
  right; right; right; right; right; left
  exact ⟨t, rfl⟩

theorem isLogicalAxiom_of_symmetry : ∀ L s t,
    isLogicalAxiom L (Formula.imp (Formula.equal L s t) (Formula.equal L t s)) = 1 := by
  intro L s t
  apply and_right (isLogicalAxiom_iff L _)
  right; right; right; right; right; right; left
  exact ⟨s, t, rfl⟩

theorem isLogicalAxiom_of_transitivity : ∀ L s t u,
    isLogicalAxiom L (Formula.imp (Formula.equal L s t)
      (Formula.imp (Formula.equal L t u) (Formula.equal L s u))) = 1 := by
  intro L s t u
  apply and_right (isLogicalAxiom_iff L _)
  right; right; right; right; right; right; right; left
  exact ⟨s, t, u, rfl⟩

theorem isLogicalAxiom_of_functionCongruence : ∀ L j xs ys,
    Language.IsFunction L j →
    isLogicalAxiom L (Formula.equalPremises L (Language.functionSymbolArity L j) xs ys
      (Formula.equal L (Term.app L j xs) (Term.app L j ys))) = 1 := by
  intro L j xs ys h
  apply and_right (isLogicalAxiom_iff L _)
  right; right; right; right; right; right; right; right; left
  exact ⟨j, xs, ys, h, rfl⟩

theorem isLogicalAxiom_of_relationCongruence : ∀ L j xs ys,
    Language.IsRelation L j →
    isLogicalAxiom L (Formula.equalPremises L (Language.relationSymbolArity L j) xs ys
      (Formula.imp (Formula.rel L j xs) (Formula.rel L j ys))) = 1 := by
  intro L j xs ys h
  apply and_right (isLogicalAxiom_iff L _)
  right; right; right; right; right; right; right; right; right
  exact ⟨j, xs, ys, h, rfl⟩

namespace Term

/-- Instantiating position `0` by `t` in a term at binder depth `d` either gives a code at least
`t`, or gives the same code as instantiating by `0`. -/
theorem instantiateAt_dichotomy : ∀ L t d s,
    t ≤ subst (instantiateAt L 0 t d) L s ∨
      subst (instantiateAt L 0 t d) L s = subst (instantiateAt L 0 0 d) L s := by
  intro L t d s
  induction s using induction_of_bool _ L (by decide)
  · intro j hj
    right
    rw [subst_const (instantiateAt L 0 t d) L j hj, subst_const (instantiateAt L 0 0 d) L j hj]
  · intro i
    rw [subst_var (instantiateAt L 0 t d), subst_var (instantiateAt L 0 0 d)]
    change
      t ≤ ite (ltb i d) (var L i)
        (ite (eqb (i - d) 0) (shift L d t) (var L (ite (ltb 0 (i - d)) (pred i) i))) ∨
      ite (ltb i d) (var L i)
        (ite (eqb (i - d) 0) (shift L d t) (var L (ite (ltb 0 (i - d)) (pred i) i))) =
      ite (ltb i d) (var L i)
        (ite (eqb (i - d) 0) (shift L d 0) (var L (ite (ltb 0 (i - d)) (pred i) i)))
    by_cases h₁ : ltb i d = 0
    · rw [h₁, ite_zero, ite_zero]
      by_cases h₂ : eqb (i - d) 0 = 0
      · right
        rw [h₂, ite_zero, ite_zero]
      · left
        rw [ite_of_ne_zero (eqb (i - d) 0) _ _ h₂]
        exact le_shift L d t
    · right
      rw [ite_of_ne_zero (ltb i d) _ _ h₁, ite_of_ne_zero (ltb i d) _ _ h₁]
  · intro j args hj ih
    rw [subst_app (instantiateAt L 0 t d) L j args hj,
      subst_app (instantiateAt L 0 0 d) L j args hj]
    rcases Tuple.map_dichotomy (subst (instantiateAt L 0 t d) L)
        (subst (instantiateAt L 0 0 d) L) t (Language.functionSymbolArity L j) args
        ih with hm | hm
    · left
      exact le_trans t _ _ hm (le_of_lt _ _ (args_lt_app L j _))
    · right
      rw [hm]

end Term

namespace Formula

/-- Instantiating position `0` by `t` in a formula at binder depth `d` either gives a code at
least `t`, or gives the same code as instantiating by `0`. -/
theorem instantiate_dichotomy : ∀ L t A d,
    (t ≤ substWithDepth (Term.instantiateAt L 0 t) L A d ∨
      substWithDepth (Term.instantiateAt L 0 t) L A d =
        substWithDepth (Term.instantiateAt L 0 0) L A d) := by
  intro L t A d
  induction A d using inductionWithDepth_of_bool _ L (by decide)
  · intro d
    right
    rw [substWithDepth_falsum (Term.instantiateAt L 0 t) L d,
      substWithDepth_falsum (Term.instantiateAt L 0 0) L d]
  · intro a b d
    rw [substWithDepth_equal (Term.instantiateAt L 0 t) L a b d,
      substWithDepth_equal (Term.instantiateAt L 0 0) L a b d]
    rcases Term.instantiateAt_dichotomy L t d a with ha | ha
    · left
      exact le_trans t _ _ ha (le_equal_left L _ _)
    · rcases Term.instantiateAt_dichotomy L t d b with hb | hb
      · left
        exact le_trans t _ _ hb (le_equal_right L _ _)
      · right
        rw [ha, hb]
  · intro j xs d hj
    rw [substWithDepth_rel (Term.instantiateAt L 0 t) L j xs d hj,
      substWithDepth_rel (Term.instantiateAt L 0 0) L j xs d hj]
    rcases Tuple.map_dichotomy (Term.subst (Term.instantiateAt L 0 t d) L)
        (Term.subst (Term.instantiateAt L 0 0 d) L) t
        (Language.relationSymbolArity L j) xs
        (fun i hi => Term.instantiateAt_dichotomy L t d
          (Tuple.get (Language.relationSymbolArity L j) xs i)) with hm | hm
    · left
      exact le_trans t _ _ hm (args_le_rel L j _)
    · right
      rw [hm]
  · intro A B d hA hB
    rw [substWithDepth_imp (Term.instantiateAt L 0 t) L A B d,
      substWithDepth_imp (Term.instantiateAt L 0 0) L A B d]
    rcases hA d (le_refl d) with ha | ha
    · left
      exact le_trans t _ _ ha (le_of_lt _ _ (left_lt_imp _ _))
    · rcases hB d (le_refl d) with hb | hb
      · left
        exact le_trans t _ _ hb (le_of_lt _ _ (right_lt_imp _ _))
      · right
        rw [ha, hb]
  · intro A d ih
    rw [substWithDepth_all (Term.instantiateAt L 0 t) L A d,
      substWithDepth_all (Term.instantiateAt L 0 0) L A d]
    rcases ih (S d) (le_refl (S d)) with ha | ha
    · left
      exact le_trans t _ _ ha (le_of_lt _ _ (body_lt_all _))
    · right
      rw [ha]

/-- Either `t` is at most the instance `A[t]`, or `A[t]` is the instance `A[0]`. -/
theorem instantiate_bound : ∀ L A t,
    t ≤ instantiate L A t ∨ instantiate L A t = instantiate L A 0 :=
  fun L A t => instantiate_dichotomy L t A 0

end Formula

/-- Every instance `(∀ A) → A[t]` passes the test for the instantiation axiom: the search for
the term succeeds with `t` or with `0`. -/
theorem isLogicalAxiom_of_instantiate : ∀ L A t,
    isLogicalAxiom L (Formula.imp (Formula.all A) (Formula.instantiate L A t)) = 1 := by
  intro L A t
  rcases Formula.instantiate_bound L A t with h | h
  · exact isLogicalAxiom_of_instantiation L A t
      (le_trans t (Formula.instantiate L A t) _ h
        (le_of_lt _ _ (Formula.right_lt_imp (Formula.all A) (Formula.instantiate L A t))))
  · rw [h]
    exact isLogicalAxiom_of_instantiation L A 0 (zero_le _)

/-- `isLogicalAxiom` decides the relation `IsLogicalAxiom`. -/
theorem decidedBy_isLogicalAxiom : RelDecidedBy IsLogicalAxiom isLogicalAxiom := by
  intro L F
  apply DecidedBy.of_eq_one (isLogicalAxiom_bool L F)
  constructor
  · intro h
    rcases and_left (isLogicalAxiom_iff L F) h with
      ⟨A, B, h⟩ | ⟨A, B, C, h⟩ | ⟨A, B, h⟩ | ⟨A, t, ht, h⟩ | ⟨A, B, h⟩ | ⟨t, h⟩ |
      ⟨s, t, h⟩ | ⟨s, t, u, h⟩ | ⟨j, xs, ys, hj, h⟩ | ⟨j, xs, ys, hj, h⟩
    all_goals rw [h]
    · exact ⟨_, isLogicalAxiomOf_implication L A B⟩
    · exact ⟨_, isLogicalAxiomOf_implicationDistribution L A B C⟩
    · exact ⟨_, isLogicalAxiomOf_contraposition L A B⟩
    · exact ⟨_, isLogicalAxiomOf_instantiation L A t⟩
    · exact ⟨_, isLogicalAxiomOf_quantifierImplication L A B⟩
    · exact ⟨_, isLogicalAxiomOf_reflexivity L t⟩
    · exact ⟨_, isLogicalAxiomOf_symmetry L s t⟩
    · exact ⟨_, isLogicalAxiomOf_transitivity L s t u⟩
    · exact ⟨_, isLogicalAxiomOf_functionCongruence L j xs ys hj⟩
    · exact ⟨_, isLogicalAxiomOf_relationCongruence L j xs ys hj⟩
  · rintro ⟨w, accepted⟩
    rw [isLogicalAxiomOf] at accepted
    by_cases tag : unpairLeft w = 0
    · rw [tag, eqb_self 0, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_implication L _ _
    rw [and_right (eqb_eq_zero _ 0) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 1
    · rw [tag, eqb_self 1, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_implicationDistribution L _ _ _
    rw [and_right (eqb_eq_zero _ 1) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 2
    · rw [tag, eqb_self 2, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_contraposition L _ _
    rw [and_right (eqb_eq_zero _ 2) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 3
    · rw [tag, eqb_self 3, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_instantiate L _ _
    rw [and_right (eqb_eq_zero _ 3) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 4
    · rw [tag, eqb_self 4, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_quantifierImplication L _ _
    rw [and_right (eqb_eq_zero _ 4) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 5
    · rw [tag, eqb_self 5, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_reflexivity L _
    rw [and_right (eqb_eq_zero _ 5) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 6
    · rw [tag, eqb_self 6, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_symmetry L _ _
    rw [and_right (eqb_eq_zero _ 6) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 7
    · rw [tag, eqb_self 7, ite_succ] at accepted
      rw [and_left (eqb_eq_one _ _) accepted]
      exact isLogicalAxiom_of_transitivity L _ _ _
    rw [and_right (eqb_eq_zero _ 7) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 8
    · rw [tag, eqb_self 8, ite_succ] at accepted
      have checks := and_left (band_eq_one_of_bool _ _ (ltb_bool _ _) (eqb_bool _ _)) accepted
      have symbol := and_left (ltb_eq_one _ _) (and_left checks)
      rw [and_left (eqb_eq_one _ _) (and_right checks)]
      exact isLogicalAxiom_of_functionCongruence L _ _ _ symbol
    rw [and_right (eqb_eq_zero _ 8) tag, ite_zero] at accepted
    by_cases tag : unpairLeft w = 9
    · rw [tag, eqb_self 9, ite_succ] at accepted
      have checks := and_left (band_eq_one_of_bool _ _ (ltb_bool _ _) (eqb_bool _ _)) accepted
      have symbol := and_left (ltb_eq_one _ _) (and_left checks)
      rw [and_left (eqb_eq_one _ _) (and_right checks)]
      exact isLogicalAxiom_of_relationCongruence L _ _ _ symbol
    rw [and_right (eqb_eq_zero _ 9) tag, ite_zero] at accepted
    exact false_elim (zero_ne_succ 0 accepted)

end FOL

end
