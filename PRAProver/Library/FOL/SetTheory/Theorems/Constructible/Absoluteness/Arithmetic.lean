module

public import PRAProver.Library.FOL.SetTheory.Theorems.Constructible.Absoluteness.Assignment

/-!
# Relativized formula calculation and absoluteness of finite arithmetic

This module provides bounded quantifier macros (`∀ᴸ`, `∃ᴸ`) and the `relativize_definition`
tactic for computing syntactic `L`-relativizations of defined formulas, and proves in ZF that
finite ordinals, finite recursion histories, addition, multiplication, triangular numbers,
Cantor pairing, and small numerals are absolute for `L`.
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
      body ← `(folFormula| ¬ ∀ $x:ident, L($x:ident) → ¬ ($body))
    return body

end
end FOL.SetTheory

pra

namespace FOL.SetTheory.RelativizedFormulas

open Formula

def guard : Nat := L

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

theorem empty_terms : ∀ a, relativize guard (empty a) = emptyInL a := by
  intro a
  have eq := relativize_empty a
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

theorem iUnion_terms : ∀ a b c,
    relativize guard (iUnion a b c) = iUnionInL a b c := by
  intro a b c
  have eq := relativize_iUnion a b c
  rw [var_eq_index a, var_eq_index b, var_eq_index c] at eq
  exact eq

end FOL.SetTheory.RelativizedFormulas

end

/-!
## Calculating the relativization of a defined formula
The `relativize_definition` tactic proves equalities `relativize guard (F ...) = FInL ...` by
unfolding the outer formula definition and applying connective and leaf relativization
equations.
-/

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

fol_def finiteOrdinalInL over SetTheory : term → formula := fun n =>
  ordinalInL n ∧ ∀ᴸ k, k ∈ n ∨ k = n → emptyInL k ∨ ∃ᴸ j, successorInL j k

theorem finiteOrdinal_terms : ∀ n,
    relativize guard (finiteOrdinal n) = finiteOrdinalInL n := by
  intro n
  relativize_definition

fol_def natZeroInL over SetTheory : term → formula := fun z =>
  emptyInL z

theorem natZero_terms : ∀ z,
    relativize guard (natZero z) = natZeroInL z := by
  intro z
  relativize_definition

fol_def finiteHistoryInL over SetTheory : term → term → term → term → term → term → formula :=
  fun z b n y d h =>
  natZeroInL z ∧ successorInL n d ∧ functionOnInL h d ∧ z ∈ d ∧ valueAtInL h z b ∧
    valueAtInL h n y ∧ ∀ᴸ i u, i ∈ d → valueAtInL h i u → finiteOrdinalInL u

theorem finiteHistory_terms : ∀ z b n y d h,
    relativize guard (finiteHistory z b n y d h) = finiteHistoryInL z b n y d h := by
  intro z b n y d h
  relativize_definition

/-- Finite recursion with constructible history witnesses and a step interpreted in L. -/
fol_def finiteRecursionInL over SetTheory (P : formula of 3) : term → term → term → formula :=
  fun b n y =>
  finiteOrdinalInL n ∧ ∃ᴸ z d h, finiteHistoryInL z b n y d h ∧
    ∀ᴸ i j u v, j ∈ d → successorInL i j → valueAtInL h i u → valueAtInL h j v →
      P(i, u, v)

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
  let m := rel language language.mem (pair (v 2) (v 5))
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

fol_def natAddInL over SetTheory : term → term → term → formula := fun a b c =>
  finiteRecursionInL (fun i u v => (successorInL u v)) a b c

theorem natAdd_terms : ∀ a b c,
    relativize guard (natAdd a b c) = natAddInL a b c := by
  intro a b c
  exact finiteRecursion_terms
    (successor (Term.var language 1) (Term.var language 0))
    (successorInL (Term.var language 1) (Term.var language 0)) a b c
    (successor_terms (Term.var language 1) (Term.var language 0))

fol_def natMulInL over SetTheory : term → term → term → formula := fun a b c =>
  finiteOrdinalInL a ∧
    ∃ᴸ z, natZeroInL z ∧ finiteRecursionInL (fun i u v => (natAddInL u a v)) z b c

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

fol_def natTriangularInL over SetTheory : term → term → formula := fun n t =>
  ∃ᴸ z, natZeroInL z ∧
    finiteRecursionInL (fun i u v => ∃ᴸ k, successorInL i k ∧ natAddInL u k v) z n t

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

fol_def natPairInL over SetTheory : term → term → term → formula := fun i j p =>
  ∃ᴸ n t, natAddInL i j n ∧ natTriangularInL n t ∧ natAddInL t i p

theorem natPair_terms : ∀ i j p,
    relativize guard (natPair i j p) = natPairInL i j p := by
  intro i j p
  relativize_definition

fol_def natNumStepInL over SetTheory (P : formula of 1) : term → formula := fun n =>
  ∃ᴸ m, P(m) ∧ successorInL m n

fol_def natNumInL over SetTheory (k : Nat) : term → formula := fun n =>
  ${primrec (natZeroInL (Term.var language 0))
    (fun _ P => natNumStepInL P (Term.var language 0)) k}(n)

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

end

public meta section

open PRAProver.Library.FOL.DSL in
run_cmd do
  registerFormulaBuilder `FOL.SetTheory.natNumInL `FOL.SetTheory.subst_natNumInL
  registerCalculation `FOL.SetTheory.natNumInL_zero
  registerCalculation `FOL.SetTheory.natNumInL_succ

end

pra

/-!
## Finite ordinals inside L
`ZF.finiteOrdinal_iff_in_L_forall` proves absoluteness of finite ordinals in `L`.
-/

namespace FOL.ZF

open SetTheory Formula RelativizedFormulas

fol_theorem finiteOrdinal_iff_in_L_forall : ZF ⊢ ∀ n, L(n) →
    (finiteOrdinal n ↔ finiteOrdinalInL n) := by
  pintro n ln
  pcases ordinal_iff_in_L_forall(n)[ln] with ⟨toL, fromL⟩
  pconstructor
  · pintro ⟨ord, cases⟩
    pconstructor
    · pexact toL[ord]
    · pintro k lk hk
      pcases cases(k)[hk] with empty | ⟨j, step⟩
      · pexact or_left[and_left[empty_iff_in_L(k)[lk], empty]]
      · pright
        phave lj : L(j) := transitive_L(k, j)[lk, successor_mem_self(j, k)[step]]
        pintro denied
        pexact denied(j)[lj, and_left[successor_iff_in_L(j, k)[lj, lk], step]]
  · pintro ⟨ord, cases⟩
    pconstructor
    · pexact fromL[ord]
    · pintro k hk
      phave lk : L(k)
      · pcases hk with member | same
        · pexact transitive_L(n, k)[ln, member]
        · psubst same
          pexact ln
      pcases cases(k)[lk, hk] with empty | pred
      · pexact or_left[and_right[empty_iff_in_L(k)[lk], empty]]
      · pright
        pintro denied
        papply pred
        pintro j lj step
        pexact denied(j)[and_right[successor_iff_in_L(j, k)[lj, lk], step]]

fol_theorem finiteOrdinal_iff_in_L : ZF ⊢ free n | L(n) →
    (finiteOrdinal n ↔ finiteOrdinalInL n) := by
  pexact finiteOrdinal_iff_in_L_forall(n)

/-- For a constructible set, the finite ordinal formula agrees with its restriction to L. -/
theorem finiteOrdinal_iff_relativize :
    let n := Term.var language 0;
    let A := finiteOrdinal n;
    let B := relativize guard A;
    Provable language isAxiom (imp L (conj (imp A B) (imp B A))) := by
  rw [finiteOrdinal_terms (Term.var language 0)]
  exact finiteOrdinal_iff_in_L

end FOL.ZF

/-!
## Finite recursion histories inside L
`ZF.finiteRecursion_iff_in_L` proves absoluteness of finite recursion histories in `L`
whenever the recursion step is absolute.
-/

namespace FOL.SetTheory

fol_def finiteHistoryStep over SetTheory (P : formula of 3) : formula of 2 := fun d h =>
  ∀ i j u v, j ∈ d → successor i j → valueAt h i u → valueAt h j v → P(i, u, v)

fol_def finiteHistoryStepInL over SetTheory (P : formula of 3) : formula of 2 := fun d h =>
  ∀ i, L(i) → ∀ j, L(j) → ∀ u, L(u) → ∀ v, L(v) →
    j ∈ d → successorInL i j → valueAtInL h i u → valueAtInL h j v → P(i, u, v)

end FOL.SetTheory

namespace FOL.ZF

open SetTheory

fol_theorem valueAt_input_mem : ZF ⊢ ∀ h d i u, functionOn h d →
    valueAt h i u → i ∈ d := by
  pintro h d i u ⟨edges, _⟩ ⟨p, hp, pair⟩
  pcases edges(p)[hp] with ⟨x, y, hx, other⟩
  psubst and_left[orderedPair_inj(i, u, x, y, p)[pair, other]]
  pexact hx

/-- The empty index, successor domain and graph of a finite recursion history all belong to L. -/
fol_theorem finiteHistory_constructible : ZF ⊢ ∀ z b n y d h, finiteOrdinal n →
    finiteHistory z b n y d h → L(z) ∧ L(d) ∧ L(h) := by
  pintro z b n y d h finite ⟨empty, next, graph, _, _, _, range⟩
  phave fd : finiteOrdinal d := finiteOrdinal_successor(n, d)[finite, next]
  pconstructor
  · pexact empty_constructible(z)[empty]
  pconstructor
  · pexact ordinal_constructible(d)[and_left[fd]]
  · papply functionOn_constructible_of_finiteOrdinal(d)[fd](h)[graph]
    pintro i u lookup
    phave valid : i ∈ d := valueAt_input_mem(h, d, i, u)[graph, lookup]
    pexact ordinal_constructible(u)[and_left[range(i, u)[valid, lookup]]]

fol_theorem finiteHistory_iff_in_L : ZF ⊢ ∀ z b n y d h,
    L(z) → L(b) → L(n) → L(y) → L(d) → L(h) →
    (finiteHistory z b n y d h ↔ finiteHistoryInL z b n y d h) := by
  pintro z b n y d h lz lb ln ly ld lh
  phave zeroIff := empty_iff_in_L(z)[lz]
  phave nextIff := successor_iff_in_L(n, d)[ln, ld]
  phave graphIff := functionOn_iff_in_L_forall(h, d)[lh, ld]
  phave firstIff := valueAt_iff_in_L_forall(h, z, b)[lh, lz, lb]
  phave lastIff := valueAt_iff_in_L_forall(h, n, y)[lh, ln, ly]
  pconstructor
  · pintro ⟨zero, next, graph, hz, first, last, range⟩
    phave rangeL : ∀ i, L(i) → ∀ u, L(u) → i ∈ d → valueAtInL h i u → finiteOrdinalInL u
    · pintro i li u lu hi lookup
      phave lookupOut := and_right[valueAt_iff_in_L_forall(h, i, u)[lh, li, lu], lookup]
      pexact and_left[finiteOrdinal_iff_in_L_forall(u)[lu], range(i, u)[hi, lookupOut]]
    pexact ⟨and_left[zeroIff, zero], and_left[nextIff, next], and_left[graphIff, graph], hz,
        and_left[firstIff, first],
        and_left[lastIff, last], rangeL⟩
  · pintro ⟨zero, next, graph, hz, first, last, range⟩
    phave rangeOut : ∀ i u, i ∈ d → valueAt h i u → finiteOrdinal u
    · pintro i u hi lookup
      pcases valueAt_coordinates_in_L(h, i, u)[lh, lookup] with ⟨li, lu⟩
      phave lookupL := and_left[valueAt_iff_in_L_forall(h, i, u)[lh, li, lu], lookup]
      pexact and_right[finiteOrdinal_iff_in_L_forall(u)[lu], range(i)[li](u)[lu, hi, lookupL]]
    pexact ⟨and_right[zeroIff, zero], and_right[nextIff, next], and_right[graphIff, graph], hz,
        and_right[firstIff, first],
        and_right[lastIff, last], rangeOut⟩

fol_theorem finiteHistoryStepInL_at (P : formula of 3) : ZF ⊢ ∀ d h i j u v,
    (finiteHistoryStepInL P)(d, h) → L(i) → L(j) → L(u) → L(v) → j ∈ d →
      successorInL i j → valueAtInL h i u → valueAtInL h j v → P(i, u, v) := by
  pintro d h i j u v step li lj lu lv hj next first last
  pexact step(i)[li](j)[lj](u)[lu](v)[lv, hj, next, first, last]

/-- Steps along a constructible history agree when their result formulas agree on
constructible indices and values. -/
fol_theorem finiteHistoryStep_iff_in_L (P Q : formula of 3) : ZF ⊢
    (∀ i u v, L(i) → L(u) → L(v) → (P(i, u, v) ↔ Q(i, u, v))) →
    ∀ d h, L(h) → ((finiteHistoryStep P)(d, h) ↔ (finiteHistoryStepInL Q)(d, h)) := by
  pintro agree d h lh
  pconstructor
  · pintro step i li j lj u lu v lv hj next first last
    phave nextOut := and_right[successor_iff_in_L(i, j)[li, lj], next]
    phave firstOut := and_right[valueAt_iff_in_L_forall(h, i, u)[lh, li, lu], first]
    phave lastOut := and_right[valueAt_iff_in_L_forall(h, j, v)[lh, lj, lv], last]
    pexact and_left[agree(i, u, v)[li, lu, lv], step(i, j, u, v)[hj, nextOut, firstOut, lastOut]]
  · pintro step i j u v hj next first last
    pcases valueAt_coordinates_in_L(h, i, u)[lh, first] with ⟨li, lu⟩
    pcases valueAt_coordinates_in_L(h, j, v)[lh, last] with ⟨lj, lv⟩
    phave nextL := and_left[successor_iff_in_L(i, j)[li, lj], next]
    phave firstL := and_left[valueAt_iff_in_L_forall(h, i, u)[lh, li, lu], first]
    phave lastL := and_left[valueAt_iff_in_L_forall(h, j, v)[lh, lj, lv], last]
    pexact and_right[agree(i, u, v)[li, lu, lv], (finiteHistoryStepInL_at Q)(d, h, i, j, u, v)[step,
        li, lj, lu, lv, hj, nextL, firstL, lastL]]

/-- Finite recursion agrees inside and outside L whenever its step agrees. In the forward
direction its finite-domain history is already constructible. -/
fol_theorem finiteRecursion_iff_in_L (P Q : formula of 3) : ZF ⊢
    (∀ i u v, L(i) → L(u) → L(v) → (P(i, u, v) ↔ Q(i, u, v))) →
    ∀ b n y, L(b) → L(n) → L(y) →
      (finiteRecursion P b n y ↔ finiteRecursionInL Q b n y) := by
  pintro agree b n y lb ln ly
  phave finiteIff := finiteOrdinal_iff_in_L_forall(n)[ln]
  phave stepsAgree := (finiteHistoryStep_iff_in_L P Q)[agree]
  pconstructor
  · pintro ⟨finite, z, d, h, history, steps⟩
    pcases finiteHistory_constructible(z, b, n, y, d, h)[finite, history] with ⟨lz, ld, lh⟩
    phave traceL := and_left[finiteHistory_iff_in_L(z, b, n, y, d, h)[lz, lb, ln, ly, ld, lh],
        history]
    phave stepsL := and_left[stepsAgree(d, h)[lh], steps]
    pconstructor
    · pexact and_left[finiteIff, finite]
    · pintro deniedZ
      papply deniedZ(z)[lz]
      pintro deniedD
      papply deniedD(d)[ld]
      pintro deniedH
      pexact deniedH(h)[lh, ⟨traceL, stepsL⟩]
  · pintro ⟨finite, existsZ⟩
    pconstructor
    · pexact and_right[finiteIff, finite]
    · pintro denied
      papply existsZ
      pintro z lz existsD
      papply existsD
      pintro d ld existsH
      papply existsH
      pintro h lh ⟨history, steps⟩
      phave trace := and_right[finiteHistory_iff_in_L(z, b, n, y, d, h)[lz, lb, ln, ly, ld, lh],
          history]
      pexact denied(z)[⟨d, h, trace, and_right[stepsAgree(d, h)[lh], steps]⟩]

end FOL.ZF

/-!
## Addition, multiplication, pairing, and numerals inside L
- `ZF.natAdd_iff_in_L`, `ZF.natMul_iff_in_L`, `ZF.natTriangular_iff_in_L`, and
  `ZF.natPair_iff_in_L` prove absoluteness of finite ordinal arithmetic and numerical pairing.
- `ZF.natNum_three_iff_in_L` and `ZF.natNum_six_iff_in_L` prove absoluteness of the numeral
  constants used in internal formula constructors.
-/

namespace FOL.ZF

open SetTheory

/-- Addition agrees inside and outside L for constructible inputs and output. -/
fol_theorem natAdd_iff_in_L : ZF ⊢ ∀ a b c, L(a) → L(b) → L(c) →
    (natAdd a b c ↔ natAddInL a b c) := by
  papply (finiteRecursion_iff_in_L
      (fun i u v => (successor u v)) (fun i u v => (successorInL u v)))
  pintro i u v li lu lv
  pexact successor_iff_in_L(u, v)[lu, lv]

/-- A finite recursion that starts at zero agrees with the corresponding recursion in L. -/
fol_theorem zeroRecursion_iff_in_L (P Q : formula of 3) : ZF ⊢
    (∀ i u v, L(i) → L(u) → L(v) → (P(i, u, v) ↔ Q(i, u, v))) →
    ∀ b c, L(b) → L(c) →
      ((∃ z, natZero z ∧ finiteRecursion P z b c) ↔
        ¬ ∀ z, L(z) → ¬ (natZeroInL z ∧ finiteRecursionInL Q z b c)) := by
  pintro agree b c lb lc
  phave witnessIff : ∀ z, L(z) → (natZero z ∧ finiteRecursion P z b c ↔
      natZeroInL z ∧ finiteRecursionInL Q z b c)
  · pintro z lz
    phave zeroIff : natZero z ↔ natZeroInL z := empty_iff_in_L(z)[lz]
    phave recursionIff := (finiteRecursion_iff_in_L P Q)[agree](z, b, c)[lz, lb, lc]
    pconstructor
    · pintro ⟨zero, recursion⟩
      pexact ⟨and_left[zeroIff, zero], and_left[recursionIff, recursion]⟩
    · pintro ⟨zero, recursion⟩
      pexact ⟨and_right[zeroIff, zero], and_right[recursionIff, recursion]⟩
  pconstructor
  · pintro ⟨z, zero, recursion⟩ denied
    phave lz : L(z) := empty_constructible(z)[zero]
    pexact denied(z)[lz, and_left[witnessIff(z)[lz], ⟨zero, recursion⟩]]
  · pintro found denied
    papply found
    pintro z lz witness
    pexact denied(z)[and_right[witnessIff(z)[lz], witness]]

/-- Multiplication agrees inside and outside L for constructible inputs and output. -/
fol_theorem natMul_iff_in_L : ZF ⊢ ∀ a b c, L(a) → L(b) → L(c) →
    (natMul a b c ↔ natMulInL a b c) := by
  pintro a b c la lb lc
  phave finiteIff := finiteOrdinal_iff_in_L_forall(a)[la]
  phave recursor : ∀ b c, L(b) → L(c) →
      ((∃ z, natZero z ∧ finiteRecursion (fun i u v => (natAdd u a v)) z b c) ↔
        ¬ ∀ z, L(z) → ¬ (natZeroInL z ∧
          finiteRecursionInL (fun i u v => (natAddInL u a v)) z b c))
  · papply (zeroRecursion_iff_in_L
      (fun i u v => (natAdd u a v)) (fun i u v => (natAddInL u a v)))
    pintro i u v li lu lv
    pexact natAdd_iff_in_L(u, a, v)[lu, la, lv]
  pconstructor
  · pintro ⟨finite, recursion⟩
    pexact ⟨and_left[finiteIff, finite], and_left[recursor(b, c)[lb, lc], recursion]⟩
  · pintro ⟨finite, recursion⟩
    pexact ⟨and_right[finiteIff, finite], and_right[recursor(b, c)[lb, lc], recursion]⟩

fol_theorem triangularStep_iff_in_L : ZF ⊢ ∀ i u v, L(i) → L(u) → L(v) →
    ((∃ k, successor i k ∧ natAdd u k v) ↔
      ¬ ∀ k, L(k) → ¬ (successorInL i k ∧ natAddInL u k v)) := by
  pintro i u v li lu lv
  phave witnessIff : ∀ k, L(k) → (successor i k ∧ natAdd u k v ↔
      successorInL i k ∧ natAddInL u k v)
  · pintro k lk
    phave successorIff := successor_iff_in_L(i, k)[li, lk]
    phave additionIff := natAdd_iff_in_L(u, k, v)[lu, lk, lv]
    pconstructor
    · pintro ⟨next, sum⟩
      pexact ⟨and_left[successorIff, next], and_left[additionIff, sum]⟩
    · pintro ⟨next, sum⟩
      pexact ⟨and_right[successorIff, next], and_right[additionIff, sum]⟩
  pconstructor
  · pintro ⟨k, next, sum⟩ denied
    phave lk : L(k) := successor_constructible(i, k)[li, next]
    pexact denied(k)[lk, and_left[witnessIff(k)[lk], ⟨next, sum⟩]]
  · pintro found denied
    papply found
    pintro k lk witness
    pexact denied(k)[and_right[witnessIff(k)[lk], witness]]

/-- The triangular number relation agrees on constructible arguments. -/
fol_theorem natTriangular_iff_in_L : ZF ⊢ ∀ n t, L(n) → L(t) →
    (natTriangular n t ↔ natTriangularInL n t) := by
  papply (zeroRecursion_iff_in_L
      (fun i u v => ∃ k, (successor i k) ∧ (natAdd u k v))
      (fun i u v => ¬ (∀ k, L(k) → ¬ ((successorInL i k) ∧ (natAddInL u k v)))))
  pexact triangularStep_iff_in_L

/-- The numerical pairing relation agrees on constructible arguments. -/
fol_theorem natPair_iff_in_L : ZF ⊢ ∀ i j p, L(i) → L(j) → L(p) →
    (natPair i j p ↔ natPairInL i j p) := by
  pintro i j p li lj lp
  phave witnesses : ∀ n t, L(n) → L(t) →
      (natAdd i j n ∧ natTriangular n t ∧ natAdd t i p ↔
        natAddInL i j n ∧ natTriangularInL n t ∧ natAddInL t i p)
  · pintro n t ln lt
    phave leftIff := natAdd_iff_in_L(i, j, n)[li, lj, ln]
    phave middleIff := natTriangular_iff_in_L(n, t)[ln, lt]
    phave rightIff := natAdd_iff_in_L(t, i, p)[lt, li, lp]
    pconstructor
    · pintro ⟨add, triangle, sum⟩
      pexact ⟨and_left[leftIff, add], and_left[middleIff, triangle], and_left[rightIff, sum]⟩
    · pintro ⟨add, triangle, sum⟩
      pexact ⟨and_right[leftIff, add], and_right[middleIff, triangle], and_right[rightIff, sum]⟩
  pconstructor
  · pintro ⟨n, t, add, triangle, sum⟩ deniedN
    phave ln : L(n) := ordinal_constructible(n)[and_left[finiteOrdinal_of_natAdd_result(i, j,
        n)[add]]]
    phave lt : L(t) := ordinal_constructible(t)[and_left[finiteOrdinal_of_natAdd_left(t, i,
        p)[sum]]]
    papply deniedN(n)[ln]
    pintro deniedT
    pexact deniedT(t)[lt, and_left[witnesses(n, t)[ln, lt], ⟨add, triangle, sum⟩]]
  · pintro pair denied
    papply pair
    pintro n ln foundT
    papply foundT
    pintro t lt values
    pexact denied(n)[⟨t, and_right[witnesses(n, t)[ln, lt], values]⟩]

fol_theorem natNum_zero_iff_in_L : ZF ⊢ ∀ n, L(n) →
    (natNum 0 n ↔ natNumInL 0 n) := by
  pintro n ln
  pexact empty_iff_in_L(n)[ln]

fol_theorem natNumStep_iff_in_L (P Q : formula of 1) : ZF ⊢
    (∀ m, L(m) → (P(m) ↔ Q(m))) →
    ∀ n, L(n) → (natNumStep P n ↔ natNumStepInL Q n) := by
  pintro agree n ln
  phave witnesses : ∀ m, L(m) → (P(m) ∧ successor m n ↔ Q(m) ∧ successorInL m n)
  · pintro m lm
    phave baseIff := agree(m)[lm]
    phave nextIff := successor_iff_in_L(m, n)[lm, ln]
    pconstructor
    · pintro ⟨hm, next⟩
      pexact ⟨and_left[baseIff, hm], and_left[nextIff, next]⟩
    · pintro ⟨hm, next⟩
      pexact ⟨and_right[baseIff, hm], and_right[nextIff, next]⟩
  pconstructor
  · pintro ⟨m, hm, next⟩ denied
    phave lm : L(m) := transitive_L(n, m)[ln, successor_mem_self(m, n)[next]]
    pexact denied(m)[lm, and_left[witnesses(m)[lm], ⟨hm, next⟩]]
  · pintro value denied
    papply value
    pintro m lm data
    pexact denied(m)[and_right[witnesses(m)[lm], data]]

fol_theorem natNum_three_iff_in_L : ZF ⊢ ∀ three, L(three) →
    (natNum 3 three ↔ natNumInL 3 three) := by
  papply (natNumStep_iff_in_L (fun n => (natNum 2 n)) (fun n => (natNumInL 2 n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 1 n)) (fun n => (natNumInL 1 n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 0 n)) (fun n => (natNumInL 0 n)))
  pexact natNum_zero_iff_in_L

fol_theorem natNum_six_iff_in_L : ZF ⊢ ∀ six, L(six) →
    (natNum 6 six ↔ natNumInL 6 six) := by
  papply (natNumStep_iff_in_L (fun n => (natNum 5 n)) (fun n => (natNumInL 5 n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 4 n)) (fun n => (natNumInL 4 n)))
  papply (natNumStep_iff_in_L (fun n => (natNum 3 n)) (fun n => (natNumInL 3 n)))
  pexact natNum_three_iff_in_L

end FOL.ZF

end
