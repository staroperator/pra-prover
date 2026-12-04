module

public import PRAProver.Library.FOL.SetTheory.Defs.Function

/-!
# Partial orders and well-orders

An order is a set `r` of ordered pairs, and `valueAt r x y` says that `x` is below or equal
to `y`. Each definition constrains `r` only on the members of the ordered set.

- `partialOrder(r, a)` says that `r` is reflexive, antisymmetric, and transitive on `a`.
- `chain(r, c)` says that any two members of `c` are comparable under `r`.
- `wellOrder(r, a)` says that `r` is a partial order on `a` in which every nonempty subset of
  `a` has a least member.
-/

pra

namespace FOL

namespace SetTheory

/-- The relation `r` is reflexive, antisymmetric, and transitive on the members of `a`. -/
fol_def partialOrder over SetTheory : formula of 2 := fun r a =>
  (∀ x, x ∈ a → valueAt r x x) ∧
    (∀ x y, x ∈ a → y ∈ a → valueAt r x y → valueAt r y x → x = y) ∧
    ∀ x y z, x ∈ a → y ∈ a → z ∈ a → valueAt r x y → valueAt r y z → valueAt r x z

/-- Any two members of `c` are comparable under `r`. -/
fol_def chain over SetTheory : formula of 2 := fun r c =>
  ∀ x y, x ∈ c → y ∈ c → valueAt r x y ∨ valueAt r y x

/-- The relation `r` is a partial order on `a`, and every nonempty subset `b` of `a` has a
member below or equal to all members of `b`. -/
fol_def wellOrder over SetTheory : formula of 2 := fun r a =>
  partialOrder(r, a) ∧
    ∀ b, subset b a → nonempty(b) → ∃ m, m ∈ b ∧ ∀ x, x ∈ b → valueAt r m x

end SetTheory

end FOL

end
