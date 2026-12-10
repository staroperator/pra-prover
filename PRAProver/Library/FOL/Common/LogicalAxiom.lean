module

public import PRAProver.Library.FOL.Common.Substitution

/-!
# Logical axioms of the shared Hilbert calculus

The axiom basis has propositional, quantifier, and equality schemas. The letters `A`, `B`, and `C`
range over formulas of language `L`, and `s`, `t`, and `u` range over its terms. Implications
associate to the right, and `¬ A` means `A → ⊥`.

The witness tags follow the order below, starting at zero.

Propositional axioms (tags 0–9):

- `⊤`.
- `A → (B → A)` and `(A → (B → C)) → ((A → B) → (A → C))`.
- Classical contraposition: `(¬ A → ¬ B) → (B → A)`.
- `A → (B → A ∧ B)`, `A ∧ B → A`, and `A ∧ B → B`.
- `A → A ∨ B`, `B → A ∨ B`, and `A ∨ B → ((A → C) → ((B → C) → C))`.

Falsity elimination follows from contraposition: `¬ A → ¬ ⊥` is provable because `⊥ → ⊥`
is provable, so `⊥ → A` follows by modus ponens.

Quantifier axioms (tags 10–13):

- `(∀ A) → A[t]` and `∀ (↑A → B) → (A → ∀ B)`.
- `¬∀¬A → ∃A` and `∃A → ¬∀¬A`.

Here `A[t]` substitutes `t` for the bound variable, adjusting indices beneath nested binders.
`↑A` shifts the free variables of `A` by one. The universal implication schema is the de Bruijn
form of axiom (10) in §1H of
[Moschovakis's Logic Notes](https://www.math.ucla.edu/~ynm/lnlfiles/lnl.pdf).

Equality axioms (tags 14–18):

- `t = t`, `s = t → t = s`, and `s = t → (t = u → s = u)`.
- `s₁ = t₁ → ⋯ → sₙ = tₙ → f(s₁, …, sₙ) = f(t₁, …, tₙ)`.
- `s₁ = t₁ → ⋯ → sₙ = tₙ → (R(s₁, …, sₙ) → R(t₁, …, tₙ))`.

Here `f` and `R` belong to `L` and have arity `n`. `Formula.equalPremises` builds the chain
of equality premises.

Logical axioms are represented as a Σ₁ predicate `IsLogicalAxiom L F`, defined as
`∃ w, isLogicalAxiomOf L F w = 1`. The witness `w` is the pair of the schema number (0–18) and the
terms and formulas.

- `isLogicalAxiomOf L F w` returns `1` when witness `w` specifies an instance of a logical axiom
  schema in language code `L` with formula code `F`, and `0` otherwise.
- `IsLogicalAxiom L F` states that `isLogicalAxiomOf L F w = 1` for some witness `w`.
-/

set_option pra.maxDepth 4096

@[expose] public section

pra

namespace FOL

open Formula

namespace LogicalAxiom

/-! ## Schema witnesses

Each constructor pairs a schema number from `0` to `18` with the arguments of that schema.
For example, `instantiation A t` records both the quantified body `A` and the substitution term
`t`, even when the bound variable does not occur in `A`. -/

def verum : Nat := pair 0 0

def implication : Nat → Nat → Nat := fun A B => pair 1 (pair A B)

def implicationDistribution : Nat → Nat → Nat → Nat := fun A B C => pair 2 (pair A (pair B C))

def contraposition : Nat → Nat → Nat := fun A B => pair 3 (pair A B)

def conjunctionIntro : Nat → Nat → Nat := fun A B => pair 4 (pair A B)

def conjunctionLeft : Nat → Nat → Nat := fun A B => pair 5 (pair A B)

def conjunctionRight : Nat → Nat → Nat := fun A B => pair 6 (pair A B)

def disjunctionLeft : Nat → Nat → Nat := fun A B => pair 7 (pair A B)

def disjunctionRight : Nat → Nat → Nat := fun A B => pair 8 (pair A B)

def disjunctionElim : Nat → Nat → Nat → Nat := fun A B C => pair 9 (pair A (pair B C))

def instantiation : Nat → Nat → Nat := fun A t => pair 10 (pair A t)

def quantifierImplication : Nat → Nat → Nat := fun A B => pair 11 (pair A B)

def existentialIntro : Nat → Nat := fun A => pair 12 A

def existentialElim : Nat → Nat := fun A => pair 13 A

def reflexivity : Nat → Nat := fun t => pair 14 t

def symmetry : Nat → Nat → Nat := fun s t => pair 15 (pair s t)

def transitivity : Nat → Nat → Nat → Nat := fun s t u => pair 16 (pair s (pair t u))

def functionCongruence : Nat → Nat → Nat → Nat := fun j xs ys => pair 17 (pair j (pair xs ys))

def relationCongruence : Nat → Nat → Nat → Nat := fun j xs ys => pair 18 (pair j (pair xs ys))

end LogicalAxiom

/-- The witness `w` records a schema number and its arguments. `isLogicalAxiomOf L F w` returns
`1` exactly when those arguments give the formula with code `F` as an instance of that schema in
language `L`. For function or relation congruence, the symbol must also belong to `L`. The result
is `0` in every other case, including an unknown schema number. -/
def isLogicalAxiomOf : Nat → Nat → Nat → Nat := fun L F w =>
  let tag := unpairLeft w;
  let args := unpairRight w;
  ite (eqb tag 0) (
    eqb F verum)
  (ite (eqb tag 1) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp A (imp B A)))
  (ite (eqb tag 2) (
    let A := unpairLeft args;
    let B := unpairLeft (unpairRight args);
    let C := unpairRight (unpairRight args);
    eqb F (imp (imp A (imp B C)) (imp (imp A B) (imp A C))))
  (ite (eqb tag 3) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp (imp (neg A) (neg B)) (imp B A)))
  (ite (eqb tag 4) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp A (imp B (conj A B))))
  (ite (eqb tag 5) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp (conj A B) A))
  (ite (eqb tag 6) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp (conj A B) B))
  (ite (eqb tag 7) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp A (disj A B)))
  (ite (eqb tag 8) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp B (disj A B)))
  (ite (eqb tag 9) (
    let A := unpairLeft args;
    let B := unpairLeft (unpairRight args);
    let C := unpairRight (unpairRight args);
    eqb F (imp (disj A B) (imp (imp A C) (imp (imp B C) C))))
  (ite (eqb tag 10) (
    let A := unpairLeft args;
    let t := unpairRight args;
    eqb F (imp (all A) (instantiate L A t)))
  (ite (eqb tag 11) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp (all (imp (shift L A) B)) (imp A (all B))))
  (ite (eqb tag 12) (
    let A := args;
    eqb F (imp (neg (all (neg A))) (ex A)))
  (ite (eqb tag 13) (
    let A := args;
    eqb F (imp (ex A) (neg (all (neg A)))))
  (ite (eqb tag 14) (
    let t := args;
    eqb F (equal L t t))
  (ite (eqb tag 15) (
    let s := unpairLeft args;
    let t := unpairRight args;
    eqb F (imp (equal L s t) (equal L t s)))
  (ite (eqb tag 16) (
    let s := unpairLeft args;
    let t := unpairLeft (unpairRight args);
    let u := unpairRight (unpairRight args);
    eqb F (imp (equal L s t) (imp (equal L t u) (equal L s u))))
  (ite (eqb tag 17) (
    let j := unpairLeft args;
    let xs := unpairLeft (unpairRight args);
    let ys := unpairRight (unpairRight args);
    let valid := let p := Language.functionCount L;
      let f := Language.functionFamilyCount L;
      ltb (ite (ltb j p) j (p + ((j - p) % f))) (p + f);
    band valid (eqb F (equalPremises L (Language.functionSymbolArity L j) xs ys
      (equal L (Term.app L j xs) (Term.app L j ys)))))
  (ite (eqb tag 18) (
    let j := unpairLeft args;
    let xs := unpairLeft (unpairRight args);
    let ys := unpairRight (unpairRight args);
    let valid := let p := Language.relationCount L;
      let f := Language.relationFamilyCount L;
      ltb (ite (ltb j p) j (p + ((j - p) % f))) (p + f);
    band valid (eqb F (equalPremises L (Language.relationSymbolArity L j) xs ys
      (imp (rel L j xs) (rel L j ys)))))
    0))))))))))))))))))

/-- `IsLogicalAxiom L F` holds when some witness `w` satisfies `isLogicalAxiomOf L F w = 1`. -/
def IsLogicalAxiom : Nat → Nat → Prop := fun L F => ∃ w, isLogicalAxiomOf L F w = 1

/-- Skip one unsuccessful schema test. Applying this equation records the comparison explicitly
when the acceptance proof is translated to first-order PRA. -/
theorem LogicalAxiom.skipTag : ∀ tag n, eqb tag n = 0 → ∀ x y, ite (eqb tag n) x y = y := by
  intro tag n flag x y
  rw [flag, ite_zero]

theorem isLogicalAxiomOf_verum : ∀ L,
    isLogicalAxiomOf L verum LogicalAxiom.verum = 1 := by
  intro L
  rw [LogicalAxiom.verum, isLogicalAxiomOf, unpairLeft_pair]
  rw [eqb_self 0, ite_succ]
  exact eqb_self verum

theorem isLogicalAxiomOf_implication : ∀ L A B,
    isLogicalAxiomOf L (imp A (imp B A)) (LogicalAxiom.implication A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.implication, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 1
  rw [skip 0 rfl, eqb_self 1, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_implicationDistribution : ∀ L A B C,
    isLogicalAxiomOf L (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
      (LogicalAxiom.implicationDistribution A B C) = 1 := by
  intro L A B C
  rw [LogicalAxiom.implicationDistribution, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 2
  rw [skip 0 rfl, skip 1 rfl, eqb_self 2, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_contraposition : ∀ L A B,
    isLogicalAxiomOf L (imp (imp (neg A) (neg B)) (imp B A)) (LogicalAxiom.contraposition A B) =
      1 := by
  intro L A B
  rw [LogicalAxiom.contraposition, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 3
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, eqb_self 3, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_conjunctionIntro : ∀ L A B,
    isLogicalAxiomOf L (imp A (imp B (conj A B))) (LogicalAxiom.conjunctionIntro A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.conjunctionIntro, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 4
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, eqb_self 4, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_conjunctionLeft : ∀ L A B,
    isLogicalAxiomOf L (imp (conj A B) A) (LogicalAxiom.conjunctionLeft A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.conjunctionLeft, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 5
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, eqb_self 5, ite_succ,
    unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_conjunctionRight : ∀ L A B,
    isLogicalAxiomOf L (imp (conj A B) B) (LogicalAxiom.conjunctionRight A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.conjunctionRight, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 6
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, eqb_self 6, ite_succ,
    unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_disjunctionLeft : ∀ L A B,
    isLogicalAxiomOf L (imp A (disj A B)) (LogicalAxiom.disjunctionLeft A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.disjunctionLeft, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 7
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    eqb_self 7, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_disjunctionRight : ∀ L A B,
    isLogicalAxiomOf L (imp B (disj A B)) (LogicalAxiom.disjunctionRight A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.disjunctionRight, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 8
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, eqb_self 8, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_disjunctionElim : ∀ L A B C,
    isLogicalAxiomOf L (imp (disj A B) (imp (imp A C) (imp (imp B C) C)))
      (LogicalAxiom.disjunctionElim A B C) = 1 := by
  intro L A B C
  rw [LogicalAxiom.disjunctionElim, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 9
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, eqb_self 9, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_instantiation : ∀ L A t,
    isLogicalAxiomOf L (imp (all A) (instantiate L A t)) (LogicalAxiom.instantiation A t) = 1 := by
  intro L A t
  rw [LogicalAxiom.instantiation, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 10
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, eqb_self 10, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_quantifierImplication : ∀ L A B,
    isLogicalAxiomOf L (imp (all (imp (shift L A) B)) (imp A (all B)))
      (LogicalAxiom.quantifierImplication A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.quantifierImplication, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 11
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, eqb_self 11, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_existentialIntro : ∀ L A,
    isLogicalAxiomOf L (imp (neg (all (neg A))) (ex A)) (LogicalAxiom.existentialIntro A) = 1 := by
  intro L A
  rw [LogicalAxiom.existentialIntro, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 12
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, skip 11 rfl, eqb_self 12, ite_succ,
    unpairRight_pair]
  exact eqb_self (imp (neg (all (neg A))) (ex A))

theorem isLogicalAxiomOf_existentialElim : ∀ L A,
    isLogicalAxiomOf L (imp (ex A) (neg (all (neg A)))) (LogicalAxiom.existentialElim A) = 1 := by
  intro L A
  rw [LogicalAxiom.existentialElim, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 13
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, skip 11 rfl, skip 12 rfl, eqb_self 13,
    ite_succ, unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_reflexivity : ∀ L t,
    isLogicalAxiomOf L (equal L t t) (LogicalAxiom.reflexivity t) = 1 := by
  intro L t
  rw [LogicalAxiom.reflexivity, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 14
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, skip 11 rfl, skip 12 rfl, skip 13 rfl,
    eqb_self 14, ite_succ, unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_symmetry : ∀ L s t,
    isLogicalAxiomOf L (imp (equal L s t) (equal L t s)) (LogicalAxiom.symmetry s t) = 1 := by
  intro L s t
  rw [LogicalAxiom.symmetry, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 15
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, skip 11 rfl, skip 12 rfl, skip 13 rfl,
    skip 14 rfl, eqb_self 15, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_transitivity : ∀ L s t u,
    isLogicalAxiomOf L (imp (equal L s t) (imp (equal L t u) (equal L s u)))
      (LogicalAxiom.transitivity s t u) = 1 := by
  intro L s t u
  rw [LogicalAxiom.transitivity, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 16
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, skip 11 rfl, skip 12 rfl, skip 13 rfl,
    skip 14 rfl, skip 15 rfl, eqb_self 16, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_functionCongruence : ∀ L j xs ys,
    Language.IsFunction L j →
    isLogicalAxiomOf L (equalPremises L (Language.functionSymbolArity L j) xs ys
      (equal L (Term.app L j xs) (Term.app L j ys))) (LogicalAxiom.functionCongruence j xs ys) =
        1 := by
  intro L j xs ys h
  rw [LogicalAxiom.functionCongruence, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 17
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, skip 11 rfl, skip 12 rfl, skip 13 rfl,
    skip 14 rfl, skip 15 rfl, skip 16 rfl, eqb_self 17, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  apply band_eq_one_of_eq_one
  · exact and_right (ltb_eq_one _ _) h
  · exact eqb_self _

theorem isLogicalAxiomOf_relationCongruence : ∀ L j xs ys,
    Language.IsRelation L j →
    isLogicalAxiomOf L (equalPremises L (Language.relationSymbolArity L j) xs ys
      (imp (rel L j xs) (rel L j ys))) (LogicalAxiom.relationCongruence j xs ys) = 1 := by
  intro L j xs ys h
  rw [LogicalAxiom.relationCongruence, isLogicalAxiomOf, unpairLeft_pair]
  have skip := LogicalAxiom.skipTag 18
  rw [skip 0 rfl, skip 1 rfl, skip 2 rfl, skip 3 rfl, skip 4 rfl, skip 5 rfl, skip 6 rfl,
    skip 7 rfl, skip 8 rfl, skip 9 rfl, skip 10 rfl, skip 11 rfl, skip 12 rfl, skip 13 rfl,
    skip 14 rfl, skip 15 rfl, skip 16 rfl, skip 17 rfl, eqb_self 18, ite_succ, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  apply band_eq_one_of_eq_one
  · exact and_right (ltb_eq_one _ _) h
  · exact eqb_self _

end FOL

end
