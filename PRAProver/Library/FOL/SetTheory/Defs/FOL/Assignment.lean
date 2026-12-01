module

public import PRAProver.Library.FOL.SetTheory.Defs.Nat.Arithmetic

/-!
# Assignments for de Bruijn variables

- `assignment(a, n, s)` says that s assigns an element of a to each index below n.
- `assignmentSet(a, n, rows)` collects these assignments in the set rows.
- `prependAssignment(p, x, s)` puts x at index zero and shifts each entry of p one place.
- `equalEntries` and `memberEntries` compare the values at two indices of an assignment.
-/

pra

namespace FOL

namespace SetTheory

fol_def assignment over SetTheory : formula of 3 := fun a n s =>
  functionOn(s, n) ∧ ∀ i x, valueAt(s, i, x) → x ∈ a

fol_def assignmentSet over SetTheory : formula of 3 := fun a n rows =>
  ∀ s, s ∈ rows ↔ assignment(a, n, s)

/-- The proposed value y at index i after x is placed in front of p. -/
fol_def prependedValue over SetTheory : formula of 4 := fun p x i y =>
  (natZero(i) ∧ y = x) ∨ ∃ j, successor(j, i) ∧ valueAt(p, j, y)

/-- The entries of s are those of the extended assignment (x, p₀, p₁, …). -/
fol_def prependAssignment over SetTheory : formula of 3 := fun p x s =>
  ∀ i y, valueAt(s, i, y) ↔ prependedValue(p, x, i, y)

/-- Two coordinates of an assignment have the same value. -/
fol_def equalEntries over SetTheory : formula of 3 := fun s i j =>
  ∃ x, valueAt(s, i, x) ∧ valueAt(s, j, x)

/-- The value of the first coordinate belongs to the value of the second. -/
fol_def memberEntries over SetTheory : formula of 3 := fun s i j =>
  ∃ x y, valueAt(s, i, x) ∧ valueAt(s, j, y) ∧ x ∈ y

end SetTheory

end FOL

end
