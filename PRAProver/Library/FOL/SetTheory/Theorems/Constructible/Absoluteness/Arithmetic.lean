module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Assignment

/-!
# Relativized formula calculation and absoluteness of finite arithmetic

This module provides bounded quantifier macros (`∀ᴸ`, `∃ᴸ`) and the `relativize_definition`
tactic for computing syntactic `L`-relativizations of defined formulas, and proves in ZF that
finite ordinals, finite recursion histories, addition, multiplication, triangular numbers,
Cantor pairing, and small numerals are absolute for `L`.

- `relativize_definition` proves equalities `relativize guard (F ...) = FInL ...` by unfolding
  the outer formula definition and applying connective and leaf relativization equations.
- `ZF.finiteOrdinal_iff_in_L_forall` and `ZF.finiteRecursion_iff_in_L` prove absoluteness of
  finite ordinals and finite recursion histories in `L`.
- `ZF.natAdd_iff_in_L`, `ZF.natMul_iff_in_L`, `ZF.natTriangular_iff_in_L`, and
  `ZF.natPair_iff_in_L` prove absoluteness of finite ordinal arithmetic and numerical pairing.
- `ZF.natNum_three_iff_in_L` and `ZF.natNum_six_iff_in_L` prove absoluteness of the numeral
  constants used in internal formula constructors.
-/

/-! ## Relativization equations and bounded quantifiers over L -/

namespace FOL.SetTheory
public meta section
open PRAProver.Library.FOL.DSL

syntax:lead "∀ᴸ " ident+ ", " folFormula : folFormula
syntax:lead "∃ᴸ " ident+ ", " folFormula : folFormula

macro_rules
  | `(folFormula| ∀ᴸ $xs:ident* , $p:folFormula) => do
    let mut body := p
    for x in xs.reverse do
      body ← `(folFormula| ∀ $x:ident, L($x:ident) → $body)
    return body
  | `(folFormula| ∃ᴸ $xs:ident* , $p:folFormula) => do
    let mut body := p
    for x in xs.reverse do
      body ← `(folFormula| ¬ (∀ $x:ident, L($x:ident) → ¬ ($body)))
    return body

end
end FOL.SetTheory

pra

namespace FOL.SetTheory.RelativizedFormulas

open Formula

def guard : Nat := L (Term.var language 0)

theorem all_of_eq : ∀ A Q, relativize guard A = Q →
    relativize guard (all A) = all (imp guard Q) := by
  intro A Q h
  rw [relativize_all guard, h]

theorem exists_of_eq : ∀ A Q, relativize guard A = Q →
    relativize guard (ex A) = existsInClass guard Q := by
  intro A Q h
  rw [relativize_ex guard, h]

theorem neg_of_eq : ∀ A Q, relativize guard A = Q →
    relativize guard (neg A) = neg Q := by
  intro A Q h
  rw [relativize_neg guard, h]

theorem imp_of_eq : ∀ A B P Q, relativize guard A = P → relativize guard B = Q →
    relativize guard (imp A B) = imp P Q := by
  intro A B P Q hA hB
  rw [relativize_imp guard, hA, hB]

theorem conj_of_eq : ∀ A B P Q, relativize guard A = P → relativize guard B = Q →
    relativize guard (conj A B) = conj P Q := by
  intro A B P Q hA hB
  rw [relativize_conj guard, hA, hB]

theorem disj_of_eq : ∀ A B P Q, relativize guard A = P → relativize guard B = Q →
    relativize guard (disj A B) = disj P Q := by
  intro A B P Q hA hB
  rw [disj, relativize_imp guard, relativize_neg guard, hA, hB]
  rfl

theorem iff_of_eq : ∀ A B P Q, relativize guard A = P → relativize guard B = Q →
    relativize guard (conj (imp A B) (imp B A)) = conj (imp P Q) (imp Q P) := by
  intro A B P Q hA hB
  rw [relativize_conj guard, relativize_imp guard, relativize_imp guard, hA, hB]

theorem ordinal_terms : ∀ a, relativize guard (ordinal a) = ordinalInL a := by
  intro a
  have eq := relativize_ordinal a
  rw [var_eq_index a] at eq
  exact eq

theorem isEmpty_terms : ∀ a, relativize guard (isEmpty a) = isEmptyInL a := by
  intro a
  have eq := relativize_isEmpty a
  rw [var_eq_index a] at eq
  exact eq

theorem successor_terms : ∀ a b, relativize guard (successor a b) = successorInL a b := by
  intro a b
  have eq := relativize_successor a b
  rw [var_eq_index a, var_eq_index b] at eq
  exact eq

theorem functionOn_terms : ∀ a b, relativize guard (functionOn a b) = functionOnInL a b := by
  intro a b
  have eq := relativize_functionOn a b
  rw [var_eq_index a, var_eq_index b] at eq
  exact eq

theorem orderedPair_terms : ∀ a b c,
    relativize guard (orderedPair a b c) = orderedPairInL a b c := by
  intro a b c
  have eq := relativize_orderedPair a b c
  rw [var_eq_index a, var_eq_index b, var_eq_index c] at eq
  exact eq

theorem valueAt_terms : ∀ a b c, relativize guard (valueAt a b c) = valueAtInL a b c := by
  intro a b c
  have eq := relativize_valueAt a b c
  rw [var_eq_index a, var_eq_index b, var_eq_index c] at eq
  exact eq

theorem assignment_terms : ∀ a b c, relativize guard (assignment a b c) = assignmentInL a b c := by
  intro a b c
  have eq := relativize_assignment a b c
  rw [var_eq_index a, var_eq_index b, var_eq_index c] at eq
  exact eq

theorem prependAssignment_terms : ∀ a b c,
    relativize guard (prependAssignment a b c) = prependAssignmentInL a b c := by
  intro a b c
  have eq := relativize_prependAssignment a b c
  rw [var_eq_index a, var_eq_index b, var_eq_index c] at eq
  exact eq

theorem limitOrdinal_terms : ∀ a, relativize guard (limitOrdinal a) = limitOrdinalInL a := by
  intro a
  have eq := relativize_limitOrdinal a
  rw [var_eq_index a] at eq
  exact eq

theorem unionOfLevels_terms : ∀ a b c,
    relativize guard (unionOfLevels a b c) = unionOfLevelsInL a b c := by
  intro a b c
  have eq := relativize_unionOfLevels a b c
  rw [var_eq_index a, var_eq_index b, var_eq_index c] at eq
  exact eq

end FOL.SetTheory.RelativizedFormulas

end

/-! ## Calculating the relativization of a defined formula -/

public meta section

namespace PRAProver.Library.FOL.SetTheory

open Lean Elab Command PRAProver.Surface PRAProver.Surface.Tactic
open PRAProver.Library.Tactic.Construction

private def rules := `FOL.SetTheory.RelativizedFormulas
private def guard := applyDefinition (rules ++ `guard)

private partial def translation (env : Core.Environment) (source : Core.Term) :
    CommandElabM (Core.Term × Core.Proof) := do
  let (.definition name parameters, args) := getAppFnArgs source |
    throwError "expected a formula constructor in {repr source}"
  let unary (rule : Name) (target : Core.Term → Core.Term) (a : Core.Term) := do
    let (b, proof) ← translation env a
    return (target b, applyTheorem (rules ++ rule) [a, b] [] [proof])
  let binary (rule : Name) (a b : Core.Term) := do
    let (p, left) ← translation env a
    let (q, right) ← translation env b
    return (applyDefinition name [p, q], applyTheorem (rules ++ rule) [a, b, p, q] [] [left, right])
  match name, args with
  | `FOL.Formula.falsum, [] =>
    return (source, applyTheorem `FOL.SetTheory.relativize_falsum [guard])
  | `FOL.Formula.equal, [_, x, y] =>
    return (source, applyTheorem `FOL.SetTheory.relativize_equal [guard, x, y])
  | `FOL.Formula.rel, [_, i, xs] =>
    return (source, applyTheorem `FOL.SetTheory.relativize_rel_of_isRelation [guard, i, xs] []
      [applyTheorem `FOL.SetTheory.isRelation_mem])
  | `FOL.Formula.all, [a] =>
    unary `all_of_eq (fun b => applyDefinition name [applyDefinition `FOL.Formula.imp [guard, b]]) a
  | `FOL.Formula.ex, [a] =>
    unary `exists_of_eq (fun b => applyDefinition `FOL.SetTheory.existsInClass [guard, b]) a
  | `FOL.Formula.neg, [a] => unary `neg_of_eq (fun b => applyDefinition name [b]) a
  | `FOL.Formula.imp, [a, b] => binary `imp_of_eq a b
  | `FOL.Formula.conj, [a, b] => binary `conj_of_eq a b
  | `FOL.Formula.disj, [a, b] => binary `disj_of_eq a b
  | _, _ =>
    let leafName := name.getString! ++ "_terms"
    let rule := (name.getPrefix.str leafName)
    let rule := if (env.lookup rule).isSome then rule else rules.str leafName
    let some (.theoremE _) := env.lookup rule | throwError "no relativization theorem for {name}"
    let target := name.getPrefix.str (name.getString! ++ "InL")
    return (applyDefinition target args parameters, applyTheorem rule (parameters ++ args))

syntax (name := relativizeDefinitionTac) "relativize_definition" : praTactic

@[pra_tactic relativizeDefinitionTac]
def evalRelativizeDefinition : Tactic := fun _ => do
  let goal ← getGoal
  let .ok target := Metavariable.Frontend.completePredicate goal.target |
    throwError "expected a resolved equality of formula codes"
  let .equal lhs _ := Core.betaReducePredicate goal.maxDepth target |
    throwError "expected an equality of formula codes"
  let (.definition `FOL.SetTheory.relativize [], [_, source]) := getAppFnArgs lhs |
    throwError "expected a relativization on the left"
  let (.definition name parameters, args) := getAppFnArgs source |
    throwError "expected a named formula"
  let some (.function d) := goal.environment.lookup name | throwError "unknown formula {name}"
  let body := Core.betaReduceTerm goal.maxDepth (args.foldl .app (d.body.instantiate parameters))
  let (_, proof) ← translation goal.environment body
  Tactic.close (goal.projection.decodeProof proof)

end PRAProver.Library.FOL.SetTheory
end

pra

/-! ## Arithmetic formulas interpreted in L -/

namespace FOL.SetTheory

open Formula RelativizedFormulas

fol_def finiteOrdinalInL over SetTheory : formula of 1 := fun n =>
  ordinalInL(n) ∧ (∀ᴸ k, k ∈ n ∨ k = n → isEmptyInL(k) ∨ (∃ᴸ j, successorInL(j, k)))

theorem finiteOrdinal_terms : ∀ n,
    relativize guard (finiteOrdinal n) = finiteOrdinalInL n := by
  intro n
  relativize_definition

fol_def natZeroInL over SetTheory : formula of 1 := fun z =>
  isEmptyInL(z)

theorem natZero_terms : ∀ z,
    relativize guard (natZero z) = natZeroInL z := by
  intro z
  relativize_definition

fol_def finiteHistoryInL over SetTheory : formula of 6 := fun z b n y d h =>
  natZeroInL(z) ∧ successorInL(n, d) ∧ functionOnInL(h, d) ∧ z ∈ d ∧ valueAtInL(h, z, b) ∧
    valueAtInL(h, n, y) ∧ (∀ᴸ i u, i ∈ d → valueAtInL(h, i, u) → finiteOrdinalInL(u))

theorem finiteHistory_terms : ∀ z b n y d h,
    relativize guard (finiteHistory z b n y d h) = finiteHistoryInL z b n y d h := by
  intro z b n y d h
  relativize_definition

/-- Finite recursion with constructible history witnesses and a step interpreted in L. -/
fol_def finiteRecursionInL over SetTheory (P : formula of 3) : formula of 3 := fun b n y =>
  finiteOrdinalInL(n) ∧ (∃ᴸ z d h, finiteHistoryInL(z, b, n, y, d, h) ∧
    (∀ᴸ i j u v, j ∈ d → successorInL(i, j) → valueAtInL(h, i, u) → valueAtInL(h, j, v) →
      P(i, u, v)))

theorem finiteRecursion_terms : ∀ step stepInL b n y,
    relativize guard step = stepInL →
    relativize guard (finiteRecursion step b n y) = finiteRecursionInL stepInL b n y := by
  intro step stepInL b n y hStep
  let v := Term.var language
  let s := consSubst (v 0) (consSubst (v 1) (consSubst (v 3) (shiftSubst language 7)))
  let A := Formula.subst s language step
  let B := Formula.subst s language stepInL
  have hSub : relativize guard A = B := by
    rw [relativize_subst_of_bound_le_one s guard bound_L step, hStep]
  let b3 := Term.shift language 3 b
  let n3 := Term.shift language 3 n
  let y3 := Term.shift language 3 y
  let m := rel language 0 (pair (v 2) (v 5))
  let v20 := valueAt (v 4) (v 2) (v 0)
  let v20L := valueAtInL (v 4) (v 2) (v 0)
  let v31 := valueAt (v 4) (v 3) (v 1)
  let v31L := valueAtInL (v 4) (v 3) (v 1)
  let sc := successor (v 3) (v 2)
  let scL := successorInL (v 3) (v 2)
  let f1 := imp v20 A
  let f1L := imp v20L B
  let f2 := imp v31 f1
  let f2L := imp v31L f1L
  let f3 := imp sc f2
  let f3L := imp scL f2L
  let f4 := imp m f3
  let f4L := imp m f3L
  let f5a := all f4
  let f5aL := all (imp guard f4L)
  let f5b := all f5a
  let f5bL := all (imp guard f5aL)
  let f5c := all f5b
  let f5cL := all (imp guard f5bL)
  let f5 := all f5c
  let f5L := all (imp guard f5cL)
  let fh := finiteHistory (v 2) b3 n3 y3 (v 1) (v 0)
  let fhL := finiteHistoryInL (v 2) b3 n3 y3 (v 1) (v 0)
  let f6 := conj fh f5
  let f6L := conj fhL f5L
  let f7a := ex f6
  let f7aL := neg (all (imp guard (neg f6L)))
  let f7b := ex f7a
  let f7bL := neg (all (imp guard (neg f7aL)))
  let f7 := ex f7b
  let f7L := neg (all (imp guard (neg f7bL)))
  have hm : relativize guard m = m :=
    relativize_rel_of_isRelation guard 0 (pair (v 2) (v 5)) isRelation_mem
  have h1 := imp_of_eq v20 A v20L B (valueAt_terms (v 4) (v 2) (v 0)) hSub
  have h2 := imp_of_eq v31 f1 v31L f1L (valueAt_terms (v 4) (v 3) (v 1)) h1
  have h3 := imp_of_eq sc f2 scL f2L (successor_terms (v 3) (v 2)) h2
  have h4 := imp_of_eq m f3 m f3L hm h3
  have h5 := all_of_eq f5c f5cL
    (all_of_eq f5b f5bL (all_of_eq f5a f5aL (all_of_eq f4 f4L h4)))
  have h6 := conj_of_eq fh f5 fhL f5L (finiteHistory_terms (v 2) b3 n3 y3 (v 1) (v 0)) h5
  have h7 := exists_of_eq f7b f7bL (exists_of_eq f7a f7aL (exists_of_eq f6 f6L h6))
  exact conj_of_eq (finiteOrdinal n) f7 (finiteOrdinalInL n) f7L (finiteOrdinal_terms n) h7

fol_def natAddInL over SetTheory : formula of 3 := fun a b c =>
  (finiteRecursionInL (fun i u v => successorInL(u, v)))(a, b, c)

theorem natAdd_terms : ∀ a b c,
    relativize guard (natAdd a b c) = natAddInL a b c := by
  intro a b c
  exact finiteRecursion_terms
    (successor (Term.var language 1) (Term.var language 0))
    (successorInL (Term.var language 1) (Term.var language 0)) a b c
    (successor_terms (Term.var language 1) (Term.var language 0))

fol_def natMulInL over SetTheory : formula of 3 := fun a b c =>
  finiteOrdinalInL(a) ∧
    (∃ᴸ z, natZeroInL(z) ∧ (finiteRecursionInL (fun i u v => natAddInL(u, a, v)))(z, b, c))

theorem natMul_terms : ∀ a b c,
    relativize guard (natMul a b c) = natMulInL a b c := by
  intro a b c
  let v := Term.var language
  let a4 := Term.shift language 4 a
  let step1 := natAdd (v 1) a4 (v 0)
  let step2 := natAddInL (v 1) a4 (v 0)
  let b1 := Term.shift language 1 b
  let c1 := Term.shift language 1 c
  let r1 := finiteRecursion step1 (v 0) b1 c1
  let r2 := finiteRecursionInL step2 (v 0) b1 c1
  have recEq := finiteRecursion_terms step1 step2 (v 0) b1 c1 (natAdd_terms (v 1) a4 (v 0))
  have cEq := conj_of_eq (natZero (v 0)) r1 (natZeroInL (v 0)) r2 (natZero_terms (v 0)) recEq
  have eEq := exists_of_eq (conj (natZero (v 0)) r1) (conj (natZeroInL (v 0)) r2) cEq
  exact conj_of_eq (finiteOrdinal a) (ex (conj (natZero (v 0)) r1))
    (finiteOrdinalInL a) (neg (all (imp guard (neg (conj (natZeroInL (v 0)) r2)))))
    (finiteOrdinal_terms a) eEq

fol_def natTriangularInL over SetTheory : formula of 2 := fun n t =>
  ∃ᴸ z, natZeroInL(z) ∧
    (finiteRecursionInL (fun i u v => ∃ᴸ k, successorInL(i, k) ∧ natAddInL(u, k, v)))(z, n, t)

theorem natTriangular_terms : ∀ n t,
    relativize guard (natTriangular n t) = natTriangularInL n t := by
  intro n t
  let v := Term.var language
  let c1 := conj (successor (v 3) (v 0)) (natAdd (v 2) (v 0) (v 1))
  let c2 := conj (successorInL (v 3) (v 0)) (natAddInL (v 2) (v 0) (v 1))
  let step1 := ex c1
  let step2 := neg (all (imp guard (neg c2)))
  let n1 := Term.shift language 1 n
  let t1 := Term.shift language 1 t
  let r1 := finiteRecursion step1 (v 0) n1 t1
  let r2 := finiteRecursionInL step2 (v 0) n1 t1
  have hStep := exists_of_eq c1 c2
    (conj_of_eq (successor (v 3) (v 0)) (natAdd (v 2) (v 0) (v 1))
      (successorInL (v 3) (v 0)) (natAddInL (v 2) (v 0) (v 1))
      (successor_terms (v 3) (v 0)) (natAdd_terms (v 2) (v 0) (v 1)))
  have recEq := finiteRecursion_terms step1 step2 (v 0) n1 t1 hStep
  exact exists_of_eq (conj (natZero (v 0)) r1) (conj (natZeroInL (v 0)) r2)
    (conj_of_eq (natZero (v 0)) r1 (natZeroInL (v 0)) r2 (natZero_terms (v 0)) recEq)

fol_def natPairInL over SetTheory : formula of 3 := fun i j p =>
  ∃ᴸ n t, natAddInL(i, j, n) ∧ natTriangularInL(n, t) ∧ natAddInL(t, i, p)

theorem natPair_terms : ∀ i j p,
    relativize guard (natPair i j p) = natPairInL i j p := by
  intro i j p
  relativize_definition

fol_def natNumStepInL over SetTheory (P : formula of 1) : formula of 1 := fun n =>
  ∃ᴸ m, P(m) ∧ successorInL(m, n)

fol_def natNumInL over SetTheory (k : Nat) : formula of 1 := fun n =>
  ${primrec (natZeroInL (Term.var language 0))
    (fun _ P => natNumStepInL P (Term.var language 0)) k}[n]

theorem bound_natNumInL_primrec : ∀ k,
    Formula.bound language (primrec (natZeroInL (Term.var language 0))
      (fun _ P => natNumStepInL P (Term.var language 0)) k) ≤ 1 := by
  let v0 := Term.var language 0
  let z0 := natZeroInL v0
  let step := fun _ P => natNumStepInL P v0
  let c := fun _ => v0
  intro k
  induction k with j ih
  · have fixed : Formula.subst c language z0 = z0 := by
      rw [natZeroInL.subst c v0, Term.subst_var c language 0]
    have hb := bound_subst_var_zero_le z0
    rw [fixed] at hb
    exact hb
  · have fixed : Formula.subst c language (primrec z0 step (S j)) = primrec z0 step (S j) := by
      rw [primrec_succ step z0 j, natNumStepInL.subst c (primrec z0 step j) v0,
        Term.subst_var c language 0,
        subst_eq_self_of_bound_le_one (liftSubst c language 1) (primrec z0 step j)
          (liftSubst_of_lt c language 1 0 (lt_succ_self 0)) ih]
    have hb := bound_subst_var_zero_le (primrec z0 step (S j))
    rw [fixed] at hb
    exact hb

theorem natNumInL_var_zero : ∀ k,
    natNumInL k (Term.var language 0) =
      primrec (natZeroInL (Term.var language 0))
        (fun _ P => natNumStepInL P (Term.var language 0)) k := by
  intro k
  exact subst_eq_self_of_bound_le_one (consSubst (Term.var language 0) (shiftSubst language 0)) _
    (consSubst_zero (Term.var language 0) (shiftSubst language 0)) (bound_natNumInL_primrec k)

theorem natNumInL_zero : ∀ n, natNumInL 0 n = natZeroInL n := by
  intro n
  let v0 := Term.var language 0
  let s := shiftSubst language 0
  rw [natNumInL, primrec_zero (fun _ P => natNumStepInL P v0) (natZeroInL v0),
    natZeroInL.subst (consSubst n s) v0, Term.subst_var (consSubst n s) language 0,
    consSubst_zero n s]

theorem natNumInL_succ : ∀ k n,
    natNumInL (S k) n = natNumStepInL (natNumInL k (Term.var language 0)) n := by
  intro k n
  let v0 := Term.var language 0
  let z0 := natZeroInL v0
  let step := fun _ P => natNumStepInL P v0
  let s := shiftSubst language 0
  rw [natNumInL, primrec_succ step z0 k,
    natNumStepInL.subst (consSubst n s) (primrec z0 step k) v0,
    Term.subst_var (consSubst n s) language 0, consSubst_zero n s,
    subst_eq_self_of_bound_le_one (liftSubst (consSubst n s) language 1) (primrec z0 step k)
      (liftSubst_of_lt (consSubst n s) language 1 0 (lt_succ_self 0)) (bound_natNumInL_primrec k),
    ← natNumInL_var_zero k]

theorem subst_natNumInL (f : Nat → Nat) (k n : Nat) :
    Formula.subst f language (natNumInL k n) = natNumInL k (Term.subst f language n) := by
  let v0 := Term.var language 0
  let fn := Term.subst f language n
  induction k with j ih
  · rw [natNumInL_zero n, natNumInL_zero fn, natZeroInL.subst f n]
  · have hb : Formula.bound language (natNumInL j v0) ≤ 1 := by
      rw [natNumInL_var_zero j]
      exact bound_natNumInL_primrec j
    rw [natNumInL_succ j n, natNumInL_succ j fn, natNumStepInL.subst f (natNumInL j v0) n,
      subst_eq_self_of_bound_le_one (liftSubst f language 1) (natNumInL j v0)
        (liftSubst_of_lt f language 1 0 (lt_succ_self 0)) hb]

theorem natNumStep_terms : ∀ P Q n,
    relativize guard P = Q →
    relativize guard (natNumStep P n) = natNumStepInL Q n := by
  intro P Q n hPQ
  let v0 := Term.var language 0
  let s := consSubst v0 (shiftSubst language 1)
  let Ps := Formula.subst s language P
  let Qs := Formula.subst s language Q
  let n1 := Term.shift language 1 n
  have hSub : relativize guard Ps = Qs := by
    rw [relativize_subst_of_bound_le_one s guard bound_L P, hPQ]
  let cP := conj Ps (successor v0 n1)
  let cQ := conj Qs (successorInL v0 n1)
  exact exists_of_eq cP cQ (conj_of_eq Ps (successor v0 n1) Qs (successorInL v0 n1)
    hSub (successor_terms v0 n1))

theorem natNum_terms : ∀ k n,
    relativize guard (natNum k n) = natNumInL k n := by
  let v0 := Term.var language 0
  have atZero : ∀ k, relativize guard (natNum k v0) = natNumInL k v0 := by
    intro k
    induction k with j ih
    · rw [natNum_zero v0, natNumInL_zero v0]
      exact natZero_terms v0
    · rw [natNum_succ j v0, natNumInL_succ j v0]
      exact natNumStep_terms (natNum j v0) (natNumInL j v0) v0 ih
  intro k n
  induction k with j ih
  · rw [natNum_zero n, natNumInL_zero n]
    exact natZero_terms n
  · rw [natNum_succ j n, natNumInL_succ j n]
    exact natNumStep_terms (natNum j v0) (natNumInL j v0) n (atZero j)

end FOL.SetTheory

/-! ## Finite ordinals inside L -/

namespace FOL.ZF

open SetTheory Formula RelativizedFormulas

fol_theorem finiteOrdinal_iff_in_L_forall : ZF ⊢ ∀ n, L(n) →
    (finiteOrdinal(n) ↔ finiteOrdinalInL(n)) := by
  pintro n ln
  phave ordinalIff : ordinal(n) ↔ ordinalInL(n)
  · papply ordinal_iff_in_L_forall[n]
    pexact ln
  pcases ordinalIff with ⟨toL, fromL⟩
  pconstructor
  · pintro finite
    pcases finite with ⟨ord, cases⟩
    pconstructor
    · papply toL
      pexact ord
    · pintro k lk hk
      phave alternatives : isEmpty(k) ∨ ∃ j, successor(j, k)
      · papply cases[k]
        pexact hk
      pcases alternatives with empty | pred
      · pleft
        phave emptyIff : isEmpty(k) ↔ isEmptyInL(k)
        · papply isEmpty_iff_in_L[k]
          pexact lk
        pcases emptyIff with ⟨keep, _⟩
        papply keep
        pexact empty
      · pright
        pcases pred with ⟨j, step⟩
        phave lj : L(j)
        · papply transitive_L[k, j]
          · pexact lk
          · papply successor_mem_self[j, k]
            pexact step
        phave stepIff : successor(j, k) ↔ successorInL(j, k)
        · papply successor_iff_in_L[j, k]
          · pexact lj
          · pexact lk
        pcases stepIff with ⟨keep, _⟩
        pintro denied
        papply denied[j]
        · pexact lj
        · papply keep
          pexact step
  · pintro finite
    pcases finite with ⟨ord, cases⟩
    pconstructor
    · papply fromL
      pexact ord
    · pintro k hk
      phave lk : L(k)
      · pcases hk with member | same
        · papply transitive_L[n, k]
          · pexact ln
          · pexact member
        · psubst same
          pexact ln
      phave alternatives : isEmptyInL(k) ∨ ¬ (∀ j, L(j) → ¬ successorInL(j, k))
      · papply cases[k]
        · pexact lk
        · pexact hk
      pcases alternatives with empty | pred
      · pleft
        phave emptyIff : isEmpty(k) ↔ isEmptyInL(k)
        · papply isEmpty_iff_in_L[k]
          pexact lk
        pcases emptyIff with ⟨_, remove⟩
        papply remove
        pexact empty
      · pright
        pintro denied
        papply pred
        pintro j lj step
        phave stepIff : successor(j, k) ↔ successorInL(j, k)
        · papply successor_iff_in_L[j, k]
          · pexact lj
          · pexact lk
        pcases stepIff with ⟨_, remove⟩
        papply denied[j]
        papply remove
        pexact step

fol_theorem finiteOrdinal_iff_in_L : ZF ⊢ free n | L(n) →
    (finiteOrdinal(n) ↔ finiteOrdinalInL(n)) := by
  pexact finiteOrdinal_iff_in_L_forall[n]

/-- For a constructible set, the finite ordinal formula agrees with its restriction to L. -/
theorem finiteOrdinal_iff_relativize :
    let n := Term.var language 0;
    let A := finiteOrdinal n;
    let B := relativize guard A;
    Provable language isAxiom (imp (L n) (conj (imp A B) (imp B A))) := by
  rw [finiteOrdinal_terms (Term.var language 0)]
  exact finiteOrdinal_iff_in_L

end FOL.ZF

/-! ## Finite recursion histories inside L -/

namespace FOL.SetTheory

fol_def finiteHistoryStep over SetTheory (P : formula of 3) : formula of 2 := fun d h =>
  ∀ i j u v, j ∈ d → successor(i, j) → valueAt(h, i, u) → valueAt(h, j, v) → P(i, u, v)

fol_def finiteHistoryStepInL over SetTheory (P : formula of 3) : formula of 2 := fun d h =>
  ∀ i, L(i) → ∀ j, L(j) → ∀ u, L(u) → ∀ v, L(v) →
    j ∈ d → successorInL(i, j) → valueAtInL(h, i, u) → valueAtInL(h, j, v) → P(i, u, v)

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem valueAt_input_mem : ZF ⊢ ∀ h d i u, functionOn(h, d) →
    valueAt(h, i, u) → i ∈ d := by
  pintro h d i u graph lookup
  pcases graph with ⟨edges, _⟩
  pcases lookup with ⟨p, hp, pair⟩
  phave edge : ∃ x y, x ∈ d ∧ orderedPair(x, y, p)
  · papply edges[p]
    pexact hp
  pcases edge with ⟨x, y, hx, other⟩
  phave coordinates : i = x ∧ u = y
  · papply orderedPair_inj[i, u, x, y, p]
    · pexact pair
    · pexact other
  pcases coordinates with ⟨same, _⟩
  psubst same
  pexact hx

/-- The empty index, successor domain and graph of a finite recursion history all belong to L. -/
fol_theorem finiteHistory_constructible : ZF ⊢ ∀ z b n y d h, finiteOrdinal(n) →
    finiteHistory(z, b, n, y, d, h) → L(z) ∧ L(d) ∧ L(h) := by
  pintro z b n y d h finite history
  pcases history with ⟨empty, next, graph, _, _, _, range⟩
  phave fd : finiteOrdinal(d)
  · papply finiteOrdinal_successor[n, d]
    · pexact finite
    · pexact next
  pconstructor
  · papply empty_constructible[z]
    pexact empty
  pconstructor
  · papply ordinal_constructible[d]
    pcases fd with ⟨ord, _⟩
    pexact ord
  · phave atD : ∀ g, functionOn(g, d) → (∀ i u, valueAt(g, i, u) → L(u)) → L(g)
    · papply functionOn_constructible_of_finiteOrdinal[d]
      pexact fd
    papply atD[h]
    · pexact graph
    · pintro i u lookup
      phave valid : i ∈ d
      · papply valueAt_input_mem[h, d, i, u]
        · pexact graph
        · pexact lookup
      papply ordinal_constructible[u]
      phave fu : finiteOrdinal(u)
      · papply range[i, u]
        · pexact valid
        · pexact lookup
      pcases fu with ⟨ord, _⟩
      pexact ord

fol_theorem finiteHistory_iff_in_L : ZF ⊢ ∀ z b n y d h,
    L(z) → L(b) → L(n) → L(y) → L(d) → L(h) →
    (finiteHistory(z, b, n, y, d, h) ↔ finiteHistoryInL(z, b, n, y, d, h)) := by
  pintro z b n y d h lz lb ln ly ld lh
  phave zeroIff : isEmpty(z) ↔ isEmptyInL(z)
  · papply isEmpty_iff_in_L[z]
    pexact lz
  phave nextIff : successor(n, d) ↔ successorInL(n, d)
  · papply successor_iff_in_L[n, d]
    · pexact ln
    · pexact ld
  phave graphIff : functionOn(h, d) ↔ functionOnInL(h, d)
  · papply functionOn_iff_in_L_forall[h, d]
    · pexact lh
    · pexact ld
  phave firstIff : valueAt(h, z, b) ↔ valueAtInL(h, z, b)
  · papply valueAt_iff_in_L_forall[h, z, b]
    · pexact lh
    · pexact lz
    · pexact lb
  phave lastIff : valueAt(h, n, y) ↔ valueAtInL(h, n, y)
  · papply valueAt_iff_in_L_forall[h, n, y]
    · pexact lh
    · pexact ln
    · pexact ly
  pconstructor
  · pintro history
    pcases history with ⟨zero, next, graph, hz, first, last, range⟩
    pconstructor
    · papply zeroIff
      pexact zero
    pconstructor
    · papply nextIff
      pexact next
    pconstructor
    · papply graphIff
      pexact graph
    pconstructor
    · pexact hz
    pconstructor
    · papply firstIff
      pexact first
    pconstructor
    · papply lastIff
      pexact last
    · pintro i li u lu hi lookup
      papply finiteOrdinal_iff_in_L_forall[u]
      · pexact lu
      · papply range[i, u]
        · pexact hi
        · papply valueAt_iff_in_L_forall[h, i, u]
          · pexact lh
          · pexact li
          · pexact lu
          · pexact lookup
  · pintro history
    pcases history with ⟨zero, next, graph, hz, first, last, range⟩
    pconstructor
    · papply zeroIff
      pexact zero
    pconstructor
    · papply nextIff
      pexact next
    pconstructor
    · papply graphIff
      pexact graph
    pconstructor
    · pexact hz
    pconstructor
    · papply firstIff
      pexact first
    pconstructor
    · papply lastIff
      pexact last
    · pintro i u hi lookup
      phave coordinates : L(i) ∧ L(u)
      · papply valueAt_coordinates_in_L[h, i, u]
        · pexact lh
        · pexact lookup
      pcases coordinates with ⟨li, lu⟩
      papply finiteOrdinal_iff_in_L_forall[u]
      · pexact lu
      · phave atI : ∀ u, L(u) → i ∈ d → valueAtInL(h, i, u) → finiteOrdinalInL(u)
        · papply range[i]
          pexact li
        papply atI[u]
        · pexact lu
        · pexact hi
        · papply valueAt_iff_in_L_forall[h, i, u]
          · pexact lh
          · pexact li
          · pexact lu
          · pexact lookup

fol_theorem finiteHistoryStepInL_at (P : formula of 3) : ZF ⊢ ∀ d h i j u v,
    (finiteHistoryStepInL P)(d, h) → L(i) → L(j) → L(u) → L(v) → j ∈ d →
      successorInL(i, j) → valueAtInL(h, i, u) → valueAtInL(h, j, v) → P(i, u, v) := by
  pintro d h i j u v step li lj lu lv hj next first last
  phave atI : ∀ j, L(j) → ∀ u, L(u) → ∀ v, L(v) → j ∈ d → successorInL(i, j) →
      valueAtInL(h, i, u) → valueAtInL(h, j, v) → P(i, u, v)
  · papply step[i]
    pexact li
  phave atJ : ∀ u, L(u) → ∀ v, L(v) → j ∈ d → successorInL(i, j) →
      valueAtInL(h, i, u) → valueAtInL(h, j, v) → P(i, u, v)
  · papply atI[j]
    pexact lj
  phave atU : ∀ v, L(v) → j ∈ d → successorInL(i, j) →
      valueAtInL(h, i, u) → valueAtInL(h, j, v) → P(i, u, v)
  · papply atJ[u]
    pexact lu
  papply atU[v]
  · pexact lv
  · pexact hj
  · pexact next
  · pexact first
  · pexact last

/-- Steps along a constructible history agree when their result formulas agree on
constructible indices and values. -/
fol_theorem finiteHistoryStep_iff_in_L (P Q : formula of 3) : ZF ⊢
    (∀ i u v, L(i) → L(u) → L(v) → (P(i, u, v) ↔ Q(i, u, v))) →
    ∀ d h, L(h) → ((finiteHistoryStep P)(d, h) ↔ (finiteHistoryStepInL Q)(d, h)) := by
  pintro agree d h lh
  pconstructor
  · pintro step i li j lj u lu v lv hj next first last
    phave resultIff : P(i, u, v) ↔ Q(i, u, v)
    · papply agree[i, u, v]
      · pexact li
      · pexact lu
      · pexact lv
    pcases resultIff with ⟨toL, _⟩
    papply toL
    papply step[i, j, u, v]
    · pexact hj
    · papply successor_iff_in_L[i, j]
      · pexact li
      · pexact lj
      · pexact next
    · papply valueAt_iff_in_L_forall[h, i, u]
      · pexact lh
      · pexact li
      · pexact lu
      · pexact first
    · papply valueAt_iff_in_L_forall[h, j, v]
      · pexact lh
      · pexact lj
      · pexact lv
      · pexact last
  · pintro step i j u v hj next first last
    phave coordinatesI : L(i) ∧ L(u)
    · papply valueAt_coordinates_in_L[h, i, u]
      · pexact lh
      · pexact first
    phave coordinatesJ : L(j) ∧ L(v)
    · papply valueAt_coordinates_in_L[h, j, v]
      · pexact lh
      · pexact last
    pcases coordinatesI with ⟨li, lu⟩
    pcases coordinatesJ with ⟨lj, lv⟩
    phave resultIff : P(i, u, v) ↔ Q(i, u, v)
    · papply agree[i, u, v]
      · pexact li
      · pexact lu
      · pexact lv
    pcases resultIff with ⟨_, fromL⟩
    papply fromL
    papply (finiteHistoryStepInL_at Q)[d, h, i, j, u, v]
    · pexact step
    · pexact li
    · pexact lj
    · pexact lu
    · pexact lv
    · pexact hj
    · papply successor_iff_in_L[i, j]
      · pexact li
      · pexact lj
      · pexact next
    · papply valueAt_iff_in_L_forall[h, i, u]
      · pexact lh
      · pexact li
      · pexact lu
      · pexact first
    · papply valueAt_iff_in_L_forall[h, j, v]
      · pexact lh
      · pexact lj
      · pexact lv
      · pexact last

/-- Finite recursion agrees inside and outside L whenever its step agrees. In the forward
direction its finite-domain history is already constructible. -/
fol_theorem finiteRecursion_iff_in_L (P Q : formula of 3) : ZF ⊢
    (∀ i u v, L(i) → L(u) → L(v) → (P(i, u, v) ↔ Q(i, u, v))) →
    ∀ b n y, L(b) → L(n) → L(y) →
      ((finiteRecursion P)(b, n, y) ↔ (finiteRecursionInL Q)(b, n, y)) := by
  pintro agree b n y lb ln ly
  phave finiteIff : finiteOrdinal(n) ↔ finiteOrdinalInL(n)
  · papply finiteOrdinal_iff_in_L_forall[n]
    pexact ln
  pconstructor
  · pintro recursion
    pcases recursion with ⟨finite, z, d, h, history, steps⟩
    phave witnesses : L(z) ∧ L(d) ∧ L(h)
    · papply finiteHistory_constructible[z, b, n, y, d, h]
      · pexact finite
      · pexact history
    pcases witnesses with ⟨lz, ld, lh⟩
    phave traceIff : finiteHistory(z, b, n, y, d, h) ↔ finiteHistoryInL(z, b, n, y, d, h)
    · papply finiteHistory_iff_in_L[z, b, n, y, d, h]
      · pexact lz
      · pexact lb
      · pexact ln
      · pexact ly
      · pexact ld
      · pexact lh
    phave stepsIff : (finiteHistoryStep P)(d, h) ↔ (finiteHistoryStepInL Q)(d, h)
    · phave atD : ∀ d h, L(h) →
          ((finiteHistoryStep P)(d, h) ↔ (finiteHistoryStepInL Q)(d, h))
      · papply (finiteHistoryStep_iff_in_L P Q)
        pexact agree
      papply atD[d, h]
      pexact lh
    pcases traceIff with ⟨traceToL, _⟩
    pcases stepsIff with ⟨stepToL, _⟩
    pconstructor
    · papply finiteIff
      pexact finite
    · pintro deniedZ
      papply deniedZ[z]
      · pexact lz
      · pintro deniedD
        papply deniedD[d]
        · pexact ld
        · pintro deniedH
          papply deniedH[h]
          · pexact lh
          · pconstructor
            · papply traceToL
              pexact history
            · papply stepToL
              pexact steps
  · pintro recursion
    pcases recursion with ⟨finite, existsZ⟩
    pconstructor
    · papply finiteIff
      pexact finite
    · pintro denied
      papply existsZ
      pintro z lz existsD
      papply existsD
      pintro d ld existsH
      papply existsH
      pintro h lh witnesses
      pcases witnesses with ⟨history, steps⟩
      phave traceIff : finiteHistory(z, b, n, y, d, h) ↔ finiteHistoryInL(z, b, n, y, d, h)
      · papply finiteHistory_iff_in_L[z, b, n, y, d, h]
        · pexact lz
        · pexact lb
        · pexact ln
        · pexact ly
        · pexact ld
        · pexact lh
      phave stepsIff : (finiteHistoryStep P)(d, h) ↔ (finiteHistoryStepInL Q)(d, h)
      · phave atD : ∀ d h, L(h) →
            ((finiteHistoryStep P)(d, h) ↔ (finiteHistoryStepInL Q)(d, h))
        · papply (finiteHistoryStep_iff_in_L P Q)
          pexact agree
        papply atD[d, h]
        pexact lh
      pcases traceIff with ⟨_, traceFromL⟩
      pcases stepsIff with ⟨_, stepFromL⟩
      papply denied[z]
      pexists d
      pexists h
      pconstructor
      · papply traceFromL
        pexact history
      · papply stepFromL
        pexact steps

end FOL.ZF

/-! ## Addition, multiplication, pairing, and numerals inside L -/

namespace FOL.ZF

open SetTheory

/-- Addition agrees inside and outside L for constructible inputs and output. -/
fol_theorem natAdd_iff_in_L : ZF ⊢ ∀ a b c, L(a) → L(b) → L(c) →
    (natAdd(a, b, c) ↔ natAddInL(a, b, c)) := by
  pintro a b c la lb lc
  phave recursor : ∀ a b c, L(a) → L(b) → L(c) →
      ((finiteRecursion (fun i u v => successor(u, v)))(a, b, c) ↔
        (finiteRecursionInL (fun i u v => successorInL(u, v)))(a, b, c))
  · papply (finiteRecursion_iff_in_L
      (fun i u v => successor(u, v)) (fun i u v => successorInL(u, v)))
    pintro i u v li lu lv
    papply successor_iff_in_L[u, v]
    · pexact lu
    · pexact lv
  papply recursor[a, b, c]
  · pexact la
  · pexact lb
  · pexact lc

/-- A finite recursion that starts at zero agrees with the corresponding recursion in L. -/
fol_theorem zeroRecursion_iff_in_L (P Q : formula of 3) : ZF ⊢
    (∀ i u v, L(i) → L(u) → L(v) → (P(i, u, v) ↔ Q(i, u, v))) →
    ∀ b c, L(b) → L(c) →
      ((∃ z, natZero(z) ∧ (finiteRecursion P)(z, b, c)) ↔
        ¬ (∀ z, L(z) → ¬ (natZeroInL(z) ∧ (finiteRecursionInL Q)(z, b, c)))) := by
  pintro agree b c lb lc
  phave atB : ∀ z n y, L(z) → L(n) → L(y) →
      ((finiteRecursion P)(z, n, y) ↔ (finiteRecursionInL Q)(z, n, y))
  · papply (finiteRecursion_iff_in_L P Q)
    pexact agree
  phave witnessIff : ∀ z, L(z) → (natZero(z) ∧ (finiteRecursion P)(z, b, c) ↔
      natZeroInL(z) ∧ (finiteRecursionInL Q)(z, b, c))
  · pintro z lz
    phave zeroIff : natZero(z) ↔ natZeroInL(z)
    · papply isEmpty_iff_in_L[z]
      pexact lz
    phave recursionIff : (finiteRecursion P)(z, b, c) ↔ (finiteRecursionInL Q)(z, b, c)
    · papply atB[z, b, c]
      · pexact lz
      · pexact lb
      · pexact lc
    pcases zeroIff with ⟨zeroToL, zeroFromL⟩
    pcases recursionIff with ⟨recursionToL, recursionFromL⟩
    pconstructor
    · pintro witness
      pcases witness with ⟨zero, recursion⟩
      pconstructor
      · papply zeroToL
        pexact zero
      · papply recursionToL
        pexact recursion
    · pintro witness
      pcases witness with ⟨zero, recursion⟩
      pconstructor
      · papply zeroFromL
        pexact zero
      · papply recursionFromL
        pexact recursion
  pconstructor
  · pintro found denied
    pcases found with ⟨z, zero, recursion⟩
    phave lz : L(z)
    · papply empty_constructible[z]
      pexact zero
    phave atZ : natZero(z) ∧ (finiteRecursion P)(z, b, c) ↔
        natZeroInL(z) ∧ (finiteRecursionInL Q)(z, b, c)
    · papply witnessIff[z]
      pexact lz
    pcases atZ with ⟨toL, _⟩
    papply denied[z]
    · pexact lz
    · papply toL
      pconstructor
      · pexact zero
      · pexact recursion
  · pintro found denied
    papply found
    pintro z lz witness
    phave atZ : natZero(z) ∧ (finiteRecursion P)(z, b, c) ↔
        natZeroInL(z) ∧ (finiteRecursionInL Q)(z, b, c)
    · papply witnessIff[z]
      pexact lz
    pcases atZ with ⟨_, fromL⟩
    papply denied[z]
    papply fromL
    pexact witness

/-- Multiplication agrees inside and outside L for constructible inputs and output. -/
fol_theorem natMul_iff_in_L : ZF ⊢ ∀ a b c, L(a) → L(b) → L(c) →
    (natMul(a, b, c) ↔ natMulInL(a, b, c)) := by
  pintro a b c la lb lc
  phave finiteIff : finiteOrdinal(a) ↔ finiteOrdinalInL(a)
  · papply finiteOrdinal_iff_in_L_forall[a]
    pexact la
  pcases finiteIff with ⟨finiteToL, finiteFromL⟩
  phave recursor : ∀ b c, L(b) → L(c) →
      ((∃ z, natZero(z) ∧ (finiteRecursion (fun i u v => natAdd(u, a, v)))(z, b, c)) ↔
        ¬ (∀ z, L(z) → ¬ (natZeroInL(z) ∧
          (finiteRecursionInL (fun i u v => natAddInL(u, a, v)))(z, b, c))))
  · papply (zeroRecursion_iff_in_L
      (fun i u v => natAdd(u, a, v)) (fun i u v => natAddInL(u, a, v)))
    pintro i u v li lu lv
    papply natAdd_iff_in_L[u, a, v]
    · pexact lu
    · pexact la
    · pexact lv
  phave recursorIff :
      (∃ z, natZero(z) ∧ (finiteRecursion (fun i u v => natAdd(u, a, v)))(z, b, c)) ↔
        ¬ (∀ z, L(z) → ¬ (natZeroInL(z) ∧
          (finiteRecursionInL (fun i u v => natAddInL(u, a, v)))(z, b, c)))
  · papply recursor[b, c]
    · pexact lb
    · pexact lc
  pcases recursorIff with ⟨recursionToL, recursionFromL⟩
  pconstructor
  · pintro multiplication
    pcases multiplication with ⟨finite, recursion⟩
    pconstructor
    · papply finiteToL
      pexact finite
    · papply recursionToL
      pexact recursion
  · pintro multiplication
    pcases multiplication with ⟨finite, recursion⟩
    pconstructor
    · papply finiteFromL
      pexact finite
    · papply recursionFromL
      pexact recursion

fol_theorem triangularStep_iff_in_L : ZF ⊢ ∀ i u v, L(i) → L(u) → L(v) →
    ((∃ k, successor(i, k) ∧ natAdd(u, k, v)) ↔
      ¬ (∀ k, L(k) → ¬ (successorInL(i, k) ∧ natAddInL(u, k, v)))) := by
  pintro i u v li lu lv
  phave witnessIff : ∀ k, L(k) → (successor(i, k) ∧ natAdd(u, k, v) ↔
      successorInL(i, k) ∧ natAddInL(u, k, v))
  · pintro k lk
    phave successorIff : successor(i, k) ↔ successorInL(i, k)
    · papply successor_iff_in_L[i, k]
      · pexact li
      · pexact lk
    phave additionIff : natAdd(u, k, v) ↔ natAddInL(u, k, v)
    · papply natAdd_iff_in_L[u, k, v]
      · pexact lu
      · pexact lk
      · pexact lv
    pcases successorIff with ⟨successorToL, successorFromL⟩
    pcases additionIff with ⟨additionToL, additionFromL⟩
    pconstructor
    · pintro witness
      pcases witness with ⟨next, sum⟩
      pconstructor
      · papply successorToL
        pexact next
      · papply additionToL
        pexact sum
    · pintro witness
      pcases witness with ⟨next, sum⟩
      pconstructor
      · papply successorFromL
        pexact next
      · papply additionFromL
        pexact sum
  pconstructor
  · pintro found denied
    pcases found with ⟨k, next, sum⟩
    phave lk : L(k)
    · papply successor_constructible[i, k]
      · pexact li
      · pexact next
    phave atK : successor(i, k) ∧ natAdd(u, k, v) ↔ successorInL(i, k) ∧ natAddInL(u, k, v)
    · papply witnessIff[k]
      pexact lk
    pcases atK with ⟨toL, _⟩
    papply denied[k]
    · pexact lk
    · papply toL
      pconstructor
      · pexact next
      · pexact sum
  · pintro found denied
    papply found
    pintro k lk witness
    phave atK : successor(i, k) ∧ natAdd(u, k, v) ↔ successorInL(i, k) ∧ natAddInL(u, k, v)
    · papply witnessIff[k]
      pexact lk
    pcases atK with ⟨_, fromL⟩
    papply denied[k]
    papply fromL
    pexact witness

/-- The triangular number relation agrees on constructible arguments. -/
fol_theorem natTriangular_iff_in_L : ZF ⊢ ∀ n t, L(n) → L(t) →
    (natTriangular(n, t) ↔ natTriangularInL(n, t)) := by
  pintro n t ln lt
  phave recursor : ∀ n t, L(n) → L(t) → (natTriangular(n, t) ↔ natTriangularInL(n, t))
  · papply (zeroRecursion_iff_in_L
      (fun i u v => ∃ k, successor(i, k) ∧ natAdd(u, k, v))
      (fun i u v => ¬ (∀ k, L(k) → ¬ (successorInL(i, k) ∧ natAddInL(u, k, v)))))
    pexact triangularStep_iff_in_L
  papply recursor[n, t]
  · pexact ln
  · pexact lt

/-- The numerical pairing relation agrees on constructible arguments. -/
fol_theorem natPair_iff_in_L : ZF ⊢ ∀ i j p, L(i) → L(j) → L(p) →
    (natPair(i, j, p) ↔ natPairInL(i, j, p)) := by
  pintro i j p li lj lp
  phave witnesses : ∀ n t, L(n) → L(t) →
      (natAdd(i, j, n) ∧ natTriangular(n, t) ∧ natAdd(t, i, p) ↔
        natAddInL(i, j, n) ∧ natTriangularInL(n, t) ∧ natAddInL(t, i, p))
  · pintro n t ln lt
    phave leftIff : natAdd(i, j, n) ↔ natAddInL(i, j, n)
    · papply natAdd_iff_in_L[i, j, n]
      · pexact li
      · pexact lj
      · pexact ln
    phave middleIff : natTriangular(n, t) ↔ natTriangularInL(n, t)
    · papply natTriangular_iff_in_L[n, t]
      · pexact ln
      · pexact lt
    phave rightIff : natAdd(t, i, p) ↔ natAddInL(t, i, p)
    · papply natAdd_iff_in_L[t, i, p]
      · pexact lt
      · pexact li
      · pexact lp
    pcases leftIff with ⟨addToL, addFromL⟩
    pcases middleIff with ⟨triangleToL, triangleFromL⟩
    pcases rightIff with ⟨sumToL, sumFromL⟩
    pconstructor
    · pintro values
      pcases values with ⟨add, triangle, sum⟩
      pconstructor
      · papply addToL
        pexact add
      pconstructor
      · papply triangleToL
        pexact triangle
      · papply sumToL
        pexact sum
    · pintro values
      pcases values with ⟨add, triangle, sum⟩
      pconstructor
      · papply addFromL
        pexact add
      pconstructor
      · papply triangleFromL
        pexact triangle
      · papply sumFromL
        pexact sum
  pconstructor
  · pintro pair deniedN
    pcases pair with ⟨n, t, add, triangle, sum⟩
    phave ln : L(n)
    · papply ordinal_constructible[n]
      phave finite : finiteOrdinal(n)
      · papply finiteOrdinal_of_natAdd_result[i, j, n]
        pexact add
      pcases finite with ⟨ord, _⟩
      pexact ord
    phave lt : L(t)
    · papply ordinal_constructible[t]
      phave finite : finiteOrdinal(t)
      · papply finiteOrdinal_of_natAdd_left[t, i, p]
        pexact sum
      pcases finite with ⟨ord, _⟩
      pexact ord
    phave atN : natAdd(i, j, n) ∧ natTriangular(n, t) ∧ natAdd(t, i, p) ↔
        natAddInL(i, j, n) ∧ natTriangularInL(n, t) ∧ natAddInL(t, i, p)
    · papply witnesses[n, t]
      · pexact ln
      · pexact lt
    pcases atN with ⟨toL, _⟩
    papply deniedN[n]
    · pexact ln
    · pintro deniedT
      papply deniedT[t]
      · pexact lt
      · papply toL
        pconstructor
        · pexact add
        pconstructor
        · pexact triangle
        · pexact sum
  · pintro pair denied
    papply pair
    pintro n ln foundT
    papply foundT
    pintro t lt values
    phave atN : natAdd(i, j, n) ∧ natTriangular(n, t) ∧ natAdd(t, i, p) ↔
        natAddInL(i, j, n) ∧ natTriangularInL(n, t) ∧ natAddInL(t, i, p)
    · papply witnesses[n, t]
      · pexact ln
      · pexact lt
    pcases atN with ⟨_, fromL⟩
    papply denied[n]
    pexists t
    papply fromL
    pexact values

fol_theorem natNum_zero_iff_in_L : ZF ⊢ ∀ n, L(n) →
    ((natNum 0)(n) ↔ (natNumInL 0)(n)) := by
  pintro n ln
  papply isEmpty_iff_in_L[n]
  pexact ln

fol_theorem natNumStep_iff_in_L (P Q : formula of 1) : ZF ⊢
    (∀ m, L(m) → (P(m) ↔ Q(m))) →
    ∀ n, L(n) → ((natNumStep P)(n) ↔ (natNumStepInL Q)(n)) := by
  pintro agree n ln
  phave witnesses : ∀ m, L(m) → (P(m) ∧ successor(m, n) ↔ Q(m) ∧ successorInL(m, n))
  · pintro m lm
    phave baseIff : P(m) ↔ Q(m)
    · papply agree[m]
      pexact lm
    phave nextIff : successor(m, n) ↔ successorInL(m, n)
    · papply successor_iff_in_L[m, n]
      · pexact lm
      · pexact ln
    pcases baseIff with ⟨baseToL, baseFromL⟩
    pcases nextIff with ⟨nextToL, nextFromL⟩
    pconstructor
    · pintro pair
      pcases pair with ⟨hm, next⟩
      pconstructor
      · papply baseToL
        pexact hm
      · papply nextToL
        pexact next
    · pintro pair
      pcases pair with ⟨hm, next⟩
      pconstructor
      · papply baseFromL
        pexact hm
      · papply nextFromL
        pexact next
  pconstructor
  · pintro value denied
    pcases value with ⟨m, hm, next⟩
    phave lm : L(m)
    · papply transitive_L[n, m]
      · pexact ln
      · papply successor_mem_self[m, n]
        pexact next
    phave atM : P(m) ∧ successor(m, n) ↔ Q(m) ∧ successorInL(m, n)
    · papply witnesses[m]
      pexact lm
    pcases atM with ⟨toL, _⟩
    papply denied[m]
    · pexact lm
    · papply toL
      pconstructor
      · pexact hm
      · pexact next
  · pintro value denied
    papply value
    pintro m lm data
    phave atM : P(m) ∧ successor(m, n) ↔ Q(m) ∧ successorInL(m, n)
    · papply witnesses[m]
      pexact lm
    pcases atM with ⟨_, fromL⟩
    papply denied[m]
    papply fromL
    pexact data

fol_theorem natNum_three_iff_in_L : ZF ⊢ ∀ three, L(three) →
    ((natNum 3)(three) ↔ (natNumInL 3)(three)) := by
  papply (natNumStep_iff_in_L (fun n => (natNum 2)(n)) (fun n => (natNumInL 2)(n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 1)(n)) (fun n => (natNumInL 1)(n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 0)(n)) (fun n => (natNumInL 0)(n)))
  pexact natNum_zero_iff_in_L

fol_theorem natNum_six_iff_in_L : ZF ⊢ ∀ six, L(six) →
    ((natNum 6)(six) ↔ (natNumInL 6)(six)) := by
  papply (natNumStep_iff_in_L (fun n => (natNum 5)(n)) (fun n => (natNumInL 5)(n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 4)(n)) (fun n => (natNumInL 4)(n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 3)(n)) (fun n => (natNumInL 3)(n)))
  pexact natNum_three_iff_in_L

end FOL.ZF

end

public meta section

open PRAProver.Library.FOL.DSL in
run_cmd do
  registerFormulaBuilder `FOL.SetTheory.natNumInL `FOL.SetTheory.subst_natNumInL
  registerCalculation `FOL.SetTheory.natNumInL_zero
  registerCalculation `FOL.SetTheory.natNumInL_succ

end
