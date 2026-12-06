module

public import PRAProver.Library.FOL.SetTheory.Defs.Function

/-!
# Partial orders, well-orders, and well-founded relations

An order is a set `r` of ordered pairs, and `valueAt r x y` says that `x` is below or equal
to `y`. Each definition constrains `r` only on the members of the ordered set.

- `partialOrder(r, a)` says that `r` is reflexive, antisymmetric, and transitive on `a`.
- `chain(r, c)` says that any two members of `c` are comparable under `r`.
- `totalOrder(r, a)` says that `r` is a partial order on `a` in which any two members are
  comparable.
- `wellOrder(r, a)` says that `r` is a partial order on `a` in which every nonempty subset of
  `a` has a least member.
- `wellFounded(r, a)` says that every nonempty subset of `a` has a minimal member: one with no
  other member of the subset below it.
- `descendingSequence(r, a, w, f)` says that `f` is a sequence indexed by `w` with values in
  `a`, each value different from the next one and above it.

The last two definitions make sense for every set `r` of ordered pairs. For a relation in which
no member is related to itself they are the usual notions for a strict relation.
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

/-- The relation `r` is a partial order on `a` in which any two members are comparable. -/
fol_def totalOrder over SetTheory : formula of 2 := fun r a =>
  partialOrder(r, a) ∧ chain(r, a)

/-- The relation `r` is a partial order on `a`, and every nonempty subset `b` of `a` has a
member below or equal to all members of `b`. -/
fol_def wellOrder over SetTheory : formula of 2 := fun r a =>
  partialOrder(r, a) ∧
    ∀ b, subset b a → nonempty(b) → ∃ m, m ∈ b ∧ ∀ x, x ∈ b → valueAt r m x

/-- The relation `r` is well-founded on `a`: every nonempty subset `b` of `a` has a minimal
member `m`, one such that every member of `b` below or equal to `m` is `m` itself. -/
fol_def wellFounded over SetTheory : formula of 2 := fun r a =>
  ∀ b, subset b a → nonempty(b) → ∃ m, m ∈ b ∧ ∀ x, x ∈ b → valueAt r x m → x = m

/-- The graph `f` is a sequence indexed by `w` with values in `a`, and the value at the
successor of each index is below the value at that index under `r` and different from it. When
`w` is the set of finite ordinals, `f` is an infinite descending sequence. -/
fol_def descendingSequence over SetTheory : formula of 4 := fun r a w f =>
  functionOn f w ∧ (∀ n x, valueAt f n x → x ∈ a) ∧
    ∀ n m x y, successor n m → valueAt f n x → valueAt f m y → valueAt r y x ∧ ¬ y = x

end SetTheory

end FOL

end
