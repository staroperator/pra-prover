module

public import PRAProver.Library.FOL.SetTheory.Defs.Function
public import PRAProver.Library.FOL.SetTheory.Defs.Ordinal

/-!
# Arithmetic of finite ordinals

- `finiteRecursion` specifies the value of a recursion by listing its values through the
  requested index.
- `natAdd`, `natMul` and `natTriangular` use finite recursion for addition, multiplication
  and the triangular numbers.
- `natPair` gives the numerical pairing used by first-order syntax.
- `natNum` builds the unary formula for a concrete finite ordinal by iterating `natNumStep`.
-/

pra

namespace FOL

namespace SetTheory

/-- The numerical zero is the empty ordinal. -/
fol_def natZero over SetTheory : term → formula := fun z =>
  (empty z)

/-- `finiteHistory z b n y d h` gives the graph h on indices z through n,
with domain d equal to the successor of n. Its finite ordinal values start at b and end at y. -/
fol_def finiteHistory over SetTheory : term → term → term → term → term → term → formula :=
  fun z b n y d h =>
  (natZero z) ∧ (successor n d) ∧ (functionOn h d) ∧ z ∈ d ∧ (valueAt h z b) ∧ (valueAt h n y) ∧
    ∀ i u, i ∈ d → (valueAt h i u) → (finiteOrdinal u)

/-- `finiteRecursion step b n y` starts at b, takes n steps and ends at y.
The step formula takes the index, the value at that index and the next value. -/
fol_def finiteRecursion over SetTheory (step : formula of 3) : term → term → term → formula :=
  fun b n y =>
  (finiteOrdinal n) ∧ ∃ z d h,
    (finiteHistory z b n y d h) ∧
    ∀ i j u v, j ∈ d → (successor i j) → (valueAt h i u) → (valueAt h j v) → step(i, u, v)

/-- `natAdd a b c` starts at a and applies successor b times to reach c. -/
fol_def natAdd over SetTheory : term → term → term → formula := fun a b c =>
  (finiteRecursion (fun i u v => (successor u v)) a b c)

/-- `natMul a b c` starts at zero and adds a at each of b steps to reach c. -/
fol_def natMul over SetTheory : term → term → term → formula := fun a b c =>
  (finiteOrdinal a) ∧ ∃ z, (natZero z) ∧ (finiteRecursion (fun i u v => (natAdd u a v)) z b c)

/-- `natTriangular n t` gives the sum t of the integers from 1 through n. -/
fol_def natTriangular over SetTheory : term → term → formula := fun n t =>
  ∃ z, (natZero z) ∧
    (finiteRecursion (fun i u v => ∃ k, (successor i k) ∧ (natAdd u k v)) z n t)

/-- `natPair i j p` says that p is the (i + j)-th triangular number plus i. -/
fol_def natPair over SetTheory : term → term → term → formula := fun i j p =>
  ∃ n t, (natAdd i j n) ∧ (natTriangular n t) ∧ (natAdd t i p)

/-- A numeral successor is the successor of a set satisfying the predecessor formula. -/
fol_def natNumStep over SetTheory (P : formula of 1) : term → formula := fun n =>
  ∃ m, P(m) ∧ (successor m n)

/-- The unary formula for the finite von Neumann ordinal at the given numerical index. -/
fol_def natNum over SetTheory (k : Nat) : term → formula := fun n =>
  ${primrec (natZero (Term.var language 0))
    (fun _ P => natNumStep P (Term.var language 0)) k}[n]

theorem bound_natNum_primrec : ∀ k,
    Formula.bound language (primrec (natZero (Term.var language 0))
      (fun _ P => natNumStep P (Term.var language 0)) k) ≤ 1 := by
  let v0 := Term.var language 0
  let z0 := natZero v0
  let step := fun _ P => natNumStep P v0
  let c := fun _ => v0
  intro k
  induction k with j ih
  · have fixed : Formula.subst c language z0 = z0 := by
      rw [natZero.subst c v0, Term.subst_var c language 0]
    have hb := bound_subst_var_zero_le z0
    rw [fixed] at hb
    exact hb
  · have fixed : Formula.subst c language (primrec z0 step (S j)) = primrec z0 step (S j) := by
      rw [primrec_succ step z0 j, natNumStep.subst c (primrec z0 step j) v0,
        Term.subst_var c language 0,
        subst_eq_self_of_bound_le_one (liftSubst c language 1) (primrec z0 step j)
          (liftSubst_of_lt c language 1 0 (lt_succ_self 0)) ih]
    have hb := bound_subst_var_zero_le (primrec z0 step (S j))
    rw [fixed] at hb
    exact hb

theorem natNum_var_zero : ∀ k,
    natNum k (Term.var language 0) =
      primrec (natZero (Term.var language 0))
        (fun _ P => natNumStep P (Term.var language 0)) k := by
  intro k
  exact subst_eq_self_of_bound_le_one (consSubst (Term.var language 0) (shiftSubst language 0)) _
    (consSubst_zero (Term.var language 0) (shiftSubst language 0)) (bound_natNum_primrec k)

theorem natNum_zero : ∀ n, natNum 0 n = natZero n := by
  intro n
  let v0 := Term.var language 0
  let s := shiftSubst language 0
  rw [natNum, primrec_zero (fun _ P => natNumStep P v0) (natZero v0),
    natZero.subst (consSubst n s) v0, Term.subst_var (consSubst n s) language 0,
    consSubst_zero n s]

theorem natNum_succ : ∀ k n,
    natNum (S k) n = natNumStep (natNum k (Term.var language 0)) n := by
  intro k n
  let v0 := Term.var language 0
  let z0 := natZero v0
  let step := fun _ P => natNumStep P v0
  let s := shiftSubst language 0
  rw [natNum, primrec_succ step z0 k, natNumStep.subst (consSubst n s) (primrec z0 step k) v0,
    Term.subst_var (consSubst n s) language 0, consSubst_zero n s,
    subst_eq_self_of_bound_le_one (liftSubst (consSubst n s) language 1) (primrec z0 step k)
      (liftSubst_of_lt (consSubst n s) language 1 0 (lt_succ_self 0)) (bound_natNum_primrec k),
    ← natNum_var_zero k]

theorem subst_natNum (f : Nat → Nat) (k n : Nat) :
    Formula.subst f language (natNum k n) = natNum k (Term.subst f language n) := by
  let v0 := Term.var language 0
  let fn := Term.subst f language n
  induction k with j ih
  · rw [natNum_zero n, natNum_zero fn, natZero.subst f n]
  · have hb : Formula.bound language (natNum j v0) ≤ 1 := by
      rw [natNum_var_zero j]
      exact bound_natNum_primrec j
    rw [natNum_succ j n, natNum_succ j fn, natNumStep.subst f (natNum j v0) n,
      subst_eq_self_of_bound_le_one (liftSubst f language 1) (natNum j v0)
        (liftSubst_of_lt f language 1 0 (lt_succ_self 0)) hb]

end SetTheory

end FOL

end

public meta section

open PRAProver.Library.FOL.DSL in
run_cmd do
  registerFormulaBuilder `FOL.SetTheory.natNum `FOL.SetTheory.subst_natNum
  registerCalculation `FOL.SetTheory.natNum_zero
  registerCalculation `FOL.SetTheory.natNum_succ

end
