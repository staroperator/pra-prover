module

public import PRAProver.Library.FOL.Common.Proof

/-!
# Inclusion, consistency, and incompleteness of theories

A theory is represented as a Σ₁ predicate. Concretely, a first-order theory is a binary function `T`
where `T A w = 1` means that witness `w` certifies formula code `A` as an axiom of `T`. *The
motivation to use Σ₁ theories in the proof systems, instead of Δ₁ theories (i.e. an axiom decider
`T : Nat → Nat`), is to improve the readability.**

- `IsAxiom T A` states that `T A w = 1` for some witness `w`.
- `Subtheory L T U` states that every formula provable in `T` is provable in `U`.
- `isProof_mono` shows that if every axiom witness of `T` is also accepted by `U`, then every valid
  proof tree in `T` is a valid proof tree in `U`.
- `withAxiom T A` adjoins formula code `A` to `T` with witness `0` and shifts witnesses of `T` by
  one.
- `Consistent L T` states that `Formula.falsum` is unprovable in `T`.
- `Independent L T A` states that neither `A` nor `Formula.neg A` is provable in `T`.
- `Incomplete L T` states that some closed formula of language `L` is independent of `T`.

A sentence is a closed formula (`Formula.Closed L A`), meaning its free variable bound is `0`.
Theory axioms and proof nodes may be open formulas.
-/

@[expose] public section

pra

namespace FOL

/-- `IsAxiom T A` holds when `T A w = 1` for some witness `w`. -/
def IsAxiom (T : Nat → Nat → Nat) : Nat → Prop := fun A => ∃ w, T A w = 1

/-- `Subtheory L T U` states inclusion of provable formulas in language code `L`. -/
def Subtheory (L : Nat) (T U : Nat → Nat → Nat) : Prop :=
  ∀ A, Provable L T A → Provable L U A

theorem Subtheory.refl (L : Nat) (T : Nat → Nat → Nat) : Subtheory L T T :=
  fun A h => h

theorem Subtheory.trans (L : Nat) (T U V : Nat → Nat → Nat) :
    Subtheory L T U → Subtheory L U V → Subtheory L T V :=
  fun htu huv A h => huv A (htu A h)

/-- If every axiom witness accepted by `T` is also accepted by `U`, then every valid proof tree in
`T` is also a valid proof tree in `U`. -/
theorem isProof_mono (L : Nat) (T U : Nat → Nat → Nat) :
    (∀ A w, T A w = 1 → U A w = 1) → ∀ p, isProof L T p = 1 → isProof L U p = 1 := by
  intro inclusion p
  induction p using strong_induction_of_bool _ (by decide)
  · intro p earlier hp
    by_cases hz : p = 0
    · rw [hz, isProof_zero L T] at hp
      exact false_elim (zero_ne_succ 0 hp)
    have children_lt : Proof.premises p < p := by
      have bound : Proof.premises p ≤ pred p :=
        le_trans _ _ _ (unpairRight_le (unpairRight (pred p)))
          (unpairRight_le (pred p))
      have h := lt_of_le_of_lt _ _ _ bound (lt_succ_self (pred p))
      rw [succ_pred p hz] at h
      exact h
    have left_lt : unpairLeft (Proof.premises p) < p :=
      lt_of_le_of_lt _ _ _ (unpairLeft_le (Proof.premises p)) children_lt
    have right_lt : unpairRight (Proof.premises p) < p :=
      lt_of_le_of_lt _ _ _ (unpairRight_le (Proof.premises p)) children_lt
    have reconstruct :
        S (pair (Proof.rule p) (pair (Proof.conclusion p) (Proof.premises p))) = p := by
      rw [Proof.rule, Proof.conclusion, Proof.premises, pair_unpair, pair_unpair]
      exact succ_pred p hz
    have ht := isProof_node_eq L T (Proof.rule p) (Proof.conclusion p) (Proof.premises p)
    have hu := isProof_node_eq L U (Proof.rule p) (Proof.conclusion p) (Proof.premises p)
    rw [reconstruct] at ht
    rw [reconstruct] at hu
    rw [hu]
    rw [ht] at hp
    by_cases h0 : Proof.rule p = 0
    · rw [h0, eqb_self 0, ite_succ] at hp
      rw [h0, eqb_self 0, ite_succ]
      exact hp
    rw [and_right (eqb_eq_zero (Proof.rule p) 0) h0] at hp
    rw [and_right (eqb_eq_zero (Proof.rule p) 0) h0]
    by_cases h1 : Proof.rule p = 1
    · rw [h1] at hp
      rw [h1]
      exact and_right (eqb_eq_one _ _) (inclusion _ _ (and_left (eqb_eq_one _ _) hp))
    rw [and_right (eqb_eq_zero (Proof.rule p) 1) h1] at hp
    rw [and_right (eqb_eq_zero (Proof.rule p) 1) h1]
    by_cases h2 : Proof.rule p = 2
    · rw [h2, ite_zero, ite_zero, eqb_self 2, ite_succ] at hp
      rw [h2, ite_zero, ite_zero, eqb_self 2, ite_succ]
      let a := unpairLeft (Proof.premises p)
      let b := unpairRight (Proof.premises p)
      rw [band_eq_one, ← bool_eq_one _ (band_bool _ _), band_eq_one,
        ← bool_eq_one _ (isProof_bool L T _), ← bool_eq_one _ (isProof_bool L T _)] at hp
      rcases hp with ⟨⟨ha, hb⟩, hc⟩
      rw [earlier a left_lt ha, earlier b right_lt hb, band_eq_one]
      exact ⟨succ_ne_zero 0, hc⟩
    rw [and_right (eqb_eq_zero (Proof.rule p) 2) h2] at hp
    rw [and_right (eqb_eq_zero (Proof.rule p) 2) h2]
    by_cases h3 : Proof.rule p = 3
    · rw [h3] at hp
      rw [h3]
      let a := Proof.premises p
      let guard := eqb (Proof.conclusion p) (Formula.all (Proof.conclusion a))
      have hp : band (isProof L T a) guard = 1 := hp
      change band (isProof L U a) guard = 1
      rw [band_eq_one, ← bool_eq_one _ (isProof_bool L T _)] at hp
      rcases hp with ⟨ha, hg⟩
      rw [earlier a children_lt ha, band_eq_one]
      exact ⟨succ_ne_zero 0, hg⟩
    rw [and_right (eqb_eq_zero (Proof.rule p) 3) h3] at hp
    exact false_elim (zero_ne_succ 0 hp)

theorem subtheory_of_axiom_inclusion (L : Nat) (T U : Nat → Nat → Nat) :
    (∀ A w, T A w = 1 → U A w = 1) → Subtheory L T U := by
  rintro inclusion A ⟨p, hp, ha⟩
  exact ⟨p, isProof_mono L T U inclusion p hp, ha⟩

/-- The axiom test for adjoining the formula with code `A` to the theory `T`. -/
def withAxiom (T : Nat → Nat → Nat) : Nat → Nat → Nat → Nat := fun A B w =>
  ite w (T B (pred w)) (eqb B A)

/-- The adjoined formula `A` is provable in `withAxiom T A` as a hypothesis with witness `0`. -/
theorem provable_withAxiom_self (L : Nat) (T : Nat → Nat → Nat) :
    ∀ A, Provable L (withAxiom T A) A := by
  intro A
  apply Provable.hypothesis L (withAxiom T A) A 0
  exact eqb_self A

/-- `Consistent L T` states that no numerical proof in `T` concludes falsity. -/
def Consistent (L : Nat) (T : Nat → Nat → Nat) : Prop := ¬ Provable L T Formula.falsum

/-- `Independent L T A` states that neither formula `A` nor its negation has a proof in `T`.
The formula may have free variable positions. -/
def Independent (L : Nat) (T : Nat → Nat → Nat) : Nat → Prop := fun A =>
  ¬ Provable L T A ∧ ¬ Provable L T (Formula.neg A)

/-- `Incomplete L T` states that `T` has an independent sentence. -/
def Incomplete (L : Nat) (T : Nat → Nat → Nat) : Prop :=
  ∃ A, Formula.Closed L A ∧ Independent L T A

theorem Consistent.not_both (L : Nat) (T : Nat → Nat → Nat) :
    Consistent L T → ∀ A, Provable L T A → ¬ Provable L T (Formula.neg A) :=
  fun consistent A positive negative =>
    consistent (Provable.mp L T A Formula.falsum negative positive)

theorem Consistent.of_subtheory (L : Nat) (T U : Nat → Nat → Nat) :
    Subtheory L T U → Consistent L U → Consistent L T :=
  fun htu hu ht => hu (htu Formula.falsum ht)

theorem Independent.of_subtheory (L : Nat) (T U : Nat → Nat → Nat) :
    Subtheory L T U → ∀ A, Independent L U A → Independent L T A := by
  rintro htu A ⟨positive, negative⟩
  exact ⟨fun ht => positive (htu A ht), fun ht => negative (htu (Formula.neg A) ht)⟩

theorem Incomplete.of_subtheory (L : Nat) (T U : Nat → Nat → Nat) :
    Subtheory L T U → Incomplete L U → Incomplete L T := by
  rintro htu ⟨A, closed, ha⟩
  exact ⟨A, closed, Independent.of_subtheory L T U htu A ha⟩

end FOL

end
