module

public import PRAProver.Library.FOL.SetTheory.Defs.Cardinal

/-!
# The continuum hypothesis and its generalization

- `continuumHypothesisAt(a)` says that no size lies strictly between `a` and its power set in the
  injection order.
- `CH` asserts `continuumHypothesisAt` for ω.
- `GCH` asserts `continuumHypothesisAt` for every infinite set.
-/

pra

namespace FOL

namespace SetTheory

/-- Every size between a set and its power set equals one of the two endpoint sizes. -/
fol_def continuumHypothesisAt over SetTheory : formula of 1 := fun a =>
  ∀ p b, powerset(a, p) → injectsInto(a, b) → injectsInto(b, p) →
    equinumerous(a, b) ∨ equinumerous(b, p)

/-- No set has size strictly between ω and its power set. -/
fol_def CH over SetTheory : formula :=
  ∃ w, omega(w) ∧ continuumHypothesisAt(w)

/-- No set has size strictly between an infinite set and its power set. -/
fol_def GCH over SetTheory : formula :=
  ∀ a, infinite(a) → continuumHypothesisAt(a)

end SetTheory

end FOL

end
