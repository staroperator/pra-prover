module

public import PRAProver.Library.FOL.SetTheory.Defs.FOL.Satisfaction

/-!
# Subsets definable by a formula with parameters

- `definesRelation` expresses definability of a predicate on assignments of a fixed length.
- `definableSubset(a, b)` fixes one finite parameter tuple and varies the value at index zero.
- `definablePowerset(a, d)` collects the resulting subsets of a.
-/

pra

namespace FOL

namespace SetTheory

/-- Some numerical formula code defines the given predicate on assignments of length n. -/
fol_def definesRelation over SetTheory (P : formula of 1) : formula of 2 := fun a n =>
  ∃ e r, finiteOrdinal(e) ∧ formulaExtension(a, n, e, r) ∧
    ∀ s, s ∈ r ↔ (assignment(a, n, s) ∧ P(s))

/-- A single formula code e defines b over a with parameter assignment p of length m.
The truth set r evaluates e on assignments of length m + 1. -/
fol_def definableSubset over SetTheory : formula of 2 := fun a b =>
  ∃ m p n e r, finiteOrdinal(m) ∧ assignment(a, m, p) ∧ successor(m, n) ∧
    finiteOrdinal(e) ∧ formulaExtension(a, n, e, r) ∧
    ∀ x, x ∈ b ↔ (x ∈ a ∧ ∃ s, prependAssignment(p, x, s) ∧ s ∈ r)

/-- d is the set of all subsets definable over a with parameters from a. -/
fol_def definablePowerset over SetTheory : formula of 2 := fun a d =>
  ∀ b, b ∈ d ↔ definableSubset(a, b)

end SetTheory

end FOL

end
