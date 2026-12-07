module

public import PRAProver.Library.FOL.Common.Substitution

/-!
# Logical axioms of the shared Hilbert calculus

The axiom basis has three propositional schemas, two quantifier schemas, and five equality
schemas. In the formulas below, `A`, `B`, and `C` range over formulas of language `L`, and `s`, `t`,
and `u` range over its terms. Implications associate to the right, and `¬ A` means `A → ⊥`.

Propositional axioms:

1. `A → (B → A)`.
2. `(A → (B → C)) → ((A → B) → (A → C))`.
3. `(¬ A → ¬ B) → (B → A)`.

Quantifier axioms:

4. `(∀ A) → A[t]`.
5. `∀ (↑A → B) → (A → ∀ B)`.

Here `∀ A` means `Formula.all A`, `A[t]` means `Formula.instantiate L A t`, and `↑A` means
`Formula.shift L A`. Instantiation replaces the outermost quantifier position, adjusting indices
beneath nested binders. Shifting raises surrounding indices by one and preserves indices belonging
to binders inside `A`, so `↑A` does not depend on the position bound by the outer quantifier.
Schema 5 is the de Bruijn form of axiom (10) in §1H of
[Moschovakis's Logic Notes](https://www.math.ucla.edu/~ynm/lnlfiles/lnl.pdf), July 16, 2012, p. 34.

Equality axioms:

6. `t = t`.
7. `s = t → t = s`.
8. `s = t → (t = u → s = u)`.
9. `s₁ = t₁ → ⋯ → sₙ = tₙ → f(s₁, …, sₙ) = f(t₁, …, tₙ)`.
10. `s₁ = t₁ → ⋯ → sₙ = tₙ → (R(s₁, …, sₙ) → R(t₁, …, tₙ))`.

In schemas 9 and 10, `f` and `R` belong to `L` and have arity `n`. `Formula.equalPremises` builds
the chained equality premises.

Logical axioms are represented as a Σ₁ predicate `IsLogicalAxiom L F`, defined as
`∃ w, isLogicalAxiomOf L F w = 1`. The witness `w` is the pair of the schema number (0-9) and the
terms and formulas.

- `isLogicalAxiomOf L F w` returns `1` when witness `w` specifies an instance of a logical axiom
  schema in language code `L` with formula code `F`, and `0` otherwise.
- `IsLogicalAxiom L F` states that `isLogicalAxiomOf L F w = 1` for some witness `w`.
-/

@[expose] public section

pra

namespace FOL

open Formula

namespace LogicalAxiom

/-! ## Schema witnesses

Each constructor pairs a schema number from `0` to `9` with the arguments of that schema.
For example, `instantiation A t` records both the quantified body `A` and the substitution term
`t`, even when the bound variable does not occur in `A`. -/

def implication : Nat → Nat → Nat := fun A B => pair 0 (pair A B)

def implicationDistribution : Nat → Nat → Nat → Nat := fun A B C => pair 1 (pair A (pair B C))

def contraposition : Nat → Nat → Nat := fun A B => pair 2 (pair A B)

def instantiation : Nat → Nat → Nat := fun A t => pair 3 (pair A t)

def quantifierImplication : Nat → Nat → Nat := fun A B => pair 4 (pair A B)

def reflexivity : Nat → Nat := fun t => pair 5 t

def symmetry : Nat → Nat → Nat := fun s t => pair 6 (pair s t)

def transitivity : Nat → Nat → Nat → Nat := fun s t u => pair 7 (pair s (pair t u))

def functionCongruence : Nat → Nat → Nat → Nat := fun j xs ys => pair 8 (pair j (pair xs ys))

def relationCongruence : Nat → Nat → Nat → Nat := fun j xs ys => pair 9 (pair j (pair xs ys))

end LogicalAxiom

/-- The witness `w` records a schema number and its arguments. `isLogicalAxiomOf L F w` returns
`1` exactly when those arguments give the formula with code `F` as an instance of that schema in
language `L`. For function or relation congruence, the symbol must also belong to `L`. The result
is `0` in every other case, including an unknown schema number. -/
def isLogicalAxiomOf : Nat → Nat → Nat → Nat := fun L F w =>
  let tag := unpairLeft w;
  let args := unpairRight w;
  ite (eqb tag 0) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp A (imp B A)))
  (ite (eqb tag 1) (
    let A := unpairLeft args;
    let B := unpairLeft (unpairRight args);
    let C := unpairRight (unpairRight args);
    eqb F (imp (imp A (imp B C)) (imp (imp A B) (imp A C))))
  (ite (eqb tag 2) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp (imp (neg A) (neg B)) (imp B A)))
  (ite (eqb tag 3) (
    let A := unpairLeft args;
    let t := unpairRight args;
    eqb F (imp (all A) (instantiate L A t)))
  (ite (eqb tag 4) (
    let A := unpairLeft args;
    let B := unpairRight args;
    eqb F (imp (all (imp (shift L A) B)) (imp A (all B))))
  (ite (eqb tag 5) (
    let t := args;
    eqb F (equal L t t))
  (ite (eqb tag 6) (
    let s := unpairLeft args;
    let t := unpairRight args;
    eqb F (imp (equal L s t) (equal L t s)))
  (ite (eqb tag 7) (
    let s := unpairLeft args;
    let t := unpairLeft (unpairRight args);
    let u := unpairRight (unpairRight args);
    eqb F (imp (equal L s t) (imp (equal L t u) (equal L s u))))
  (ite (eqb tag 8) (
    let j := unpairLeft args;
    let xs := unpairLeft (unpairRight args);
    let ys := unpairRight (unpairRight args);
    let valid := let p := Language.functionCount L;
      let f := Language.functionFamilyCount L;
      ltb (ite (ltb j p) j (p + ((j - p) % f))) (p + f);
    band valid (eqb F (equalPremises L (Language.functionSymbolArity L j) xs ys
      (equal L (Term.app L j xs) (Term.app L j ys)))))
  (ite (eqb tag 9) (
    let j := unpairLeft args;
    let xs := unpairLeft (unpairRight args);
    let ys := unpairRight (unpairRight args);
    let valid := let p := Language.relationCount L;
      let f := Language.relationFamilyCount L;
      ltb (ite (ltb j p) j (p + ((j - p) % f))) (p + f);
    band valid (eqb F (equalPremises L (Language.relationSymbolArity L j) xs ys
      (imp (rel L j xs) (rel L j ys)))))
    0)))))))))

/-- `IsLogicalAxiom L F` holds when some witness `w` satisfies `isLogicalAxiomOf L F w = 1`. -/
def IsLogicalAxiom : Nat → Nat → Prop := fun L F => ∃ w, isLogicalAxiomOf L F w = 1

theorem isLogicalAxiomOf_implication : ∀ L A B,
    isLogicalAxiomOf L (imp A (imp B A)) (LogicalAxiom.implication A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.implication, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_implicationDistribution : ∀ L A B C,
    isLogicalAxiomOf L (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
      (LogicalAxiom.implicationDistribution A B C) = 1 := by
  intro L A B C
  rw [LogicalAxiom.implicationDistribution, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_contraposition : ∀ L A B,
    isLogicalAxiomOf L (imp (imp (neg A) (neg B)) (imp B A)) (LogicalAxiom.contraposition A B) =
      1 := by
  intro L A B
  rw [LogicalAxiom.contraposition, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_instantiation : ∀ L A t,
    isLogicalAxiomOf L (imp (all A) (instantiate L A t)) (LogicalAxiom.instantiation A t) = 1 := by
  intro L A t
  rw [LogicalAxiom.instantiation, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_quantifierImplication : ∀ L A B,
    isLogicalAxiomOf L (imp (all (imp (shift L A) B)) (imp A (all B)))
      (LogicalAxiom.quantifierImplication A B) = 1 := by
  intro L A B
  rw [LogicalAxiom.quantifierImplication, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_reflexivity : ∀ L t,
    isLogicalAxiomOf L (equal L t t) (LogicalAxiom.reflexivity t) = 1 := by
  intro L t
  rw [LogicalAxiom.reflexivity, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_symmetry : ∀ L s t,
    isLogicalAxiomOf L (imp (equal L s t) (equal L t s)) (LogicalAxiom.symmetry s t) = 1 := by
  intro L s t
  rw [LogicalAxiom.symmetry, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_transitivity : ∀ L s t u,
    isLogicalAxiomOf L (imp (equal L s t) (imp (equal L t u) (equal L s u)))
      (LogicalAxiom.transitivity s t u) = 1 := by
  intro L s t u
  rw [LogicalAxiom.transitivity, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  exact eqb_self _

theorem isLogicalAxiomOf_functionCongruence : ∀ L j xs ys,
    Language.IsFunction L j →
    isLogicalAxiomOf L (equalPremises L (Language.functionSymbolArity L j) xs ys
      (equal L (Term.app L j xs) (Term.app L j ys))) (LogicalAxiom.functionCongruence j xs ys) =
        1 := by
  intro L j xs ys h
  rw [LogicalAxiom.functionCongruence, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  apply band_eq_one_of_eq_one
  · exact and_right (ltb_eq_one _ _) h
  · exact eqb_self _

theorem isLogicalAxiomOf_relationCongruence : ∀ L j xs ys,
    Language.IsRelation L j →
    isLogicalAxiomOf L (equalPremises L (Language.relationSymbolArity L j) xs ys
      (imp (rel L j xs) (rel L j ys))) (LogicalAxiom.relationCongruence j xs ys) = 1 := by
  intro L j xs ys h
  rw [LogicalAxiom.relationCongruence, isLogicalAxiomOf, unpairLeft_pair, unpairRight_pair]
  repeat first | rw [unpairLeft_pair] | rw [unpairRight_pair]
  apply band_eq_one_of_eq_one
  · exact and_right (ltb_eq_one _ _) h
  · exact eqb_self _

end FOL

end
