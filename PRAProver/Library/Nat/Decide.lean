module

public import PRAProver.Library.Nat.Boolean

/-!
# Deciding propositions by numbers in PRA

A number decides a proposition when the proposition holds exactly when the number is positive.
This is the reading of numbers as truth values used by `ite`, `band`, `bor`, and the other
operations of `Nat/Boolean.lean`: `0` is false and every positive number is true.

- `DecidedBy P b` states that the number `b` decides the proposition `P`.
- `PredDecidedBy P f` states that the unary function `f` decides the predicate `P` at every number.
- `RelDecidedBy R f` states that the binary function `f` decides the relation `R` at every pair of
  numbers.
- `DecidedBy.em` proves `P ∨ ¬ P` for a decided proposition `P` by cases on its number.
- `DecidedBy.ne_zero_iff` and `DecidedBy.eq_zero_iff` state `¬ b = 0 ↔ P` and `b = 0 ↔ ¬ P` for a
  number `b` that decides `P`, as rules for `rw`.
- `DecidedBy.not`, `DecidedBy.and`, `DecidedBy.or`, and `DecidedBy.imp` decide compound
  propositions with `bnot`, `band`, `bor`, and `bimp`.
- `decidedBy_eqb`, `decidedBy_leb`, and `decidedBy_ltb` state that `eqb`, `leb`, and `ltb` decide
  `=`, `≤`, and `<`.
-/

@[expose] public section

pra

/-- `DecidedBy P b` states that the number `b` decides the proposition `P`: `P` holds exactly
when `b` is positive. Every positive `b` counts as true. -/
def DecidedBy (P : Prop) (b : Nat) : Prop := ¬ b = 0 ↔ P

/-- `PredDecidedBy P f` states that the function `f` decides the unary predicate `P`: for every
number `x`, `P x` holds exactly when `f x` is positive. -/
def PredDecidedBy (P : Nat → Prop) (f : Nat → Nat) : Prop := ∀ x, DecidedBy (P x) (f x)

/-- `RelDecidedBy R f` states that the binary function `f` decides the binary relation `R`: for
every pair of numbers `x` and `y`, `R x y` holds exactly when `f x y` is positive. -/
def RelDecidedBy (R : Nat → Nat → Prop) (f : Nat → Nat → Nat) : Prop :=
  ∀ x y, DecidedBy (R x y) (f x y)

namespace DecidedBy

/-! ## Case analysis -/

/-- A decided proposition holds or fails. The two cases are `¬ b = 0` and `b = 0` for the
deciding number `b`. -/
theorem em {P : Prop} : ∀ {b}, DecidedBy P b → P ∨ ¬ P := by
  intro b d
  rcases eq_zero_or_ne_zero b with hz | hn
  · right
    intro h
    exact and_right d h hz
  · left
    exact and_left d hn

theorem of_not_not {P : Prop} : ∀ {b}, DecidedBy P b → ¬ ¬ P → P := by
  intro b d h
  rcases em d with hp | hn
  · exact hp
  · exact false_elim (h hn)

/-- The number `b` is positive exactly when the proposition it decides holds. This states the
definition of `DecidedBy` as an equivalence, which `rw` accepts as a rule. -/
theorem ne_zero_iff {P : Prop} : ∀ {b}, DecidedBy P b → (¬ b = 0 ↔ P) :=
  fun b d => d

theorem eq_zero_iff {P : Prop} : ∀ {b}, DecidedBy P b → (b = 0 ↔ ¬ P) := by
  intro b d
  constructor
  · intro hz hp
    exact and_right d hp hz
  · intro hn
    rcases eq_zero_or_ne_zero b with hz | hb
    · exact hz
    · exact false_elim (hn (and_left d hb))

/-! ## Equivalent propositions and tests with values `0` and `1` -/

theorem of_iff {P Q : Prop} : ∀ {b}, (P ↔ Q) → DecidedBy P b → DecidedBy Q b :=
  fun b h d => iff_trans d h

/-- A test with values `0` and `1` decides the proposition that it characterizes by the
value `1`. -/
theorem of_eq_one {P : Prop} : ∀ {b}, IsBool b → (b = 1 ↔ P) → DecidedBy P b := by
  intro b hb h
  rw [DecidedBy, ← bool_eq_one b hb]
  exact h

/-! ## Connectives -/

theorem true : DecidedBy True 1 := ⟨fun _ => trivial, fun _ => succ_ne_zero 0⟩

theorem false : DecidedBy False 0 := ⟨fun h => h rfl, fun h => false_elim h⟩

theorem not {P : Prop} : ∀ {a}, DecidedBy P a → DecidedBy (¬ P) (bnot a) := by
  intro a d
  rw [DecidedBy] at d
  rw [DecidedBy, bnot_eq_zero, d]
  exact iff_refl

theorem and {P Q : Prop} : ∀ {a b},
    DecidedBy P a → DecidedBy Q b → DecidedBy (P ∧ Q) (band a b) := by
  intro a b da db
  constructor
  · intro h
    constructor
    · exact and_left da (fun ha => h (and_right (band_eq_zero a b) (or_left ha)))
    · exact and_left db (fun hb => h (and_right (band_eq_zero a b) (or_right hb)))
  · rintro ⟨hp, hq⟩ hz
    exact or_elim (and_left (band_eq_zero a b) hz) (and_right da hp) (and_right db hq)

theorem or {P Q : Prop} : ∀ {a b},
    DecidedBy P a → DecidedBy Q b → DecidedBy (P ∨ Q) (bor a b) := by
  intro a b da db
  constructor
  · intro h
    by_cases ha : a = 0
    · right
      apply and_left db
      intro hb
      exact h (and_right (bor_eq_zero a b) ⟨ha, hb⟩)
    · left
      exact and_left da ha
  · rintro (hp | hq) hz
    · exact and_right da hp (and_left (and_left (bor_eq_zero a b) hz))
    · exact and_right db hq (and_right (and_left (bor_eq_zero a b) hz))

theorem imp {P Q : Prop} : ∀ {a b},
    DecidedBy P a → DecidedBy Q b → DecidedBy (P → Q) (bimp a b) := by
  intro a b da db
  constructor
  · intro h hp
    apply and_left db
    intro hb
    exact h (and_right (bimp_eq_zero a b) ⟨and_right da hp, hb⟩)
  · intro hpq hz
    rcases and_left (bimp_eq_zero a b) hz with ⟨ha, hb⟩
    exact and_right db (hpq (and_left da ha)) hb

theorem exists_zero_eq_one : DecidedBy (∃ w, 0 = 1) 0 := by
  constructor
  · intro h
    exact false_elim (h rfl)
  · rintro ⟨w, h⟩
    exact false_elim (zero_ne_succ 0 h)

/-- If `c` is the only value that can satisfy `f w = 1`, then `eqb (f c) 1` decides `∃ w, f w = 1`.
-/
theorem exists_eq_one_of_unique (f : Nat → Nat) : ∀ c,
    (∀ w, f w = 1 → c = w) → DecidedBy (∃ w, f w = 1) (eqb (f c) 1) := by
  intro c unique
  apply DecidedBy.of_eq_one (eqb_bool (f c) 1)
  constructor
  · intro h
    exact ⟨c, and_left (eqb_eq_one (f c) 1) h⟩
  · rintro ⟨w, h⟩
    rw [unique w h, h, eqb_self]

theorem exists_bor_eq_one (f g : Nat → Nat) : ∀ a b,
    (∀ w, IsBool (f w)) → (∀ w, IsBool (g w)) →
    DecidedBy (∃ w, f w = 1) a → DecidedBy (∃ w, g w = 1) b →
    DecidedBy (∃ w, bor (f w) (g w) = 1) (bor a b) := by
  intro a b hf hg da db
  have equivalence : ((∃ w, f w = 1) ∨ (∃ w, g w = 1)) ↔
      (∃ w, bor (f w) (g w) = 1) := by
    constructor
    · rintro (⟨w, h⟩ | ⟨w, h⟩)
      · exact ⟨w, bor_eq_one_of_left_eq_one _ _ h⟩
      · exact ⟨w, bor_eq_one_of_right_eq_one _ _ h⟩
    · rintro ⟨w, h⟩
      rcases and_left (bor_eq_one_of_bool _ _ (hf w) (hg w)) h with h | h
      · exact or_left ⟨w, h⟩
      · exact or_right ⟨w, h⟩
  exact DecidedBy.of_iff equivalence (DecidedBy.or da db)

end DecidedBy

/-! ## Equality and order -/

theorem decidedBy_eqb : ∀ x y, DecidedBy (x = y) (eqb x y) :=
  fun x y => DecidedBy.of_eq_one (eqb_bool x y) (eqb_eq_one x y)

theorem decidedBy_leb : ∀ x y, DecidedBy (x ≤ y) (leb x y) :=
  fun x y => DecidedBy.of_eq_one (leb_bool x y) (leb_eq_one x y)

theorem decidedBy_ltb : ∀ x y, DecidedBy (x < y) (ltb x y) :=
  fun x y => DecidedBy.of_eq_one (ltb_bool x y) (ltb_eq_one x y)

/-! ## Predicates -/

theorem PredDecidedBy.of_iff {P Q : Nat → Prop} {f : Nat → Nat} :
    (∀ x, P x ↔ Q x) → PredDecidedBy P f → PredDecidedBy Q f :=
  fun h d x => DecidedBy.of_iff (h x) (d x)

end
