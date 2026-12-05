module

public import PRAProver.Library.FOL.Arithmetic.Representation.Basic

/-!
# Choosing the least witness

- `Arithmetic.minGraph` chooses the output associated with a least witness of a formula.
- `Q.leastWitness_of_boundedAny` finds a least witness below a fixed numeral bound.
- `Q.minGraph_num_iff_of_le` proves numeralwise representation from one actual
  witness and correctness for witnesses below its code.
- `PA.minGraph_total` and `PA.minGraph_unique` prove totality and uniqueness under their
  stated existence and uniqueness hypotheses.

This least-witness condition is used in the representation proof for primitive recursion.
-/

namespace FOL

set_option pra.maxDepth 4096

pra

namespace Arithmetic

/-- `(minGraph p y x)` states that `p(t, x, y)` holds for a witness `t` with every smaller
witness excluded. -/
fol_def minGraph over Arithmetic (p : formula of 3) : term → term → formula := fun y x =>
  ∃ t, p(t, x, y) ∧ ∀ u z, u < t → ¬ p(u, x, z)

/-- `(leastWitness p)` states that some value satisfies `p` and every smaller value is
excluded. -/
fol_def leastWitness over Arithmetic (p : formula of 1) : formula :=
  ∃ t, p(t) ∧ ∀ u, u < t → ¬ p(u)

end Arithmetic

namespace Q

open Arithmetic

fol_theorem leastWitness_of_finiteDisj (p n : Nat) : Q ⊢
    finiteDisj n ${p} → leastWitness ${p} := by
  sigma_induction n with
  | zero =>
    rw [finiteDisj_zero]
    pintro h
    pexact false_elim[h]
  | succ k ih =>
    rw [finiteDisj_succ]
    have bounded := boundedAny_iff_finiteDisj k p
    pintro h
    pcontradiction
    pintro hn
    phave earlier : ¬ finiteDisj k ${p}
    · pintro he
      pexact hn[ih[he]]
    phave forbidden : ¬ boundedAny k p
    · pintro hb
      pexact earlier[and_left[bounded, hb]]
    pcases h with he | hp
    · pexact earlier[he]
    · papply hn
      pexists ${num k}
      pconstructor
      · pexact hp
      · pintro u hu hpu
        pexact forbidden[⟨u, hu, hpu⟩]

fol_theorem leastWitness_of_boundedAny (p n : Nat) : Q ⊢
    boundedAny n p → leastWitness ${p} := by
  pintro h
  pexact (leastWitness_of_finiteDisj p n)[and_left[(boundedAny_iff_finiteDisj n p), h]]

fol_theorem eq_num_of_minGraph_of_le (p : formula of 3) (a b w : Nat) : Q ⊢
    p(${num w}, ${num a}, ${num b}) → (∀ t y, t ≤ ${num w} → p(t, ${num a}, y) → y = ${num b})
    → ∀ y, minGraph p y ${num a} → y = ${num b} := by
  have alternatives := Provable.gen language isAxiom _ (le_or_gt_num w)
  pintro actual correct y ⟨t, trace, minimal⟩
  pcases alternatives(t) with bound | above
  · pexact correct(t, y)[bound, trace]
  · pexact false_elim[minimal(${num w}, ${num b})[above, actual]]

fol_theorem minGraph_exists_of_num (p : formula of 3) (a b w : Nat) : Q ⊢
    p(${num w}, ${num a}, ${num b}) → ∃ y, minGraph p y ${num a} := by
  have least := leastWitness_of_boundedAny (fol_formula[Arithmetic |
      ∃ y, ${Formula.subst (liftSubst (shiftSubst language 1) language 3) language p}(
        ${Term.var language 0}, ${num a}, y)]) (S w)
  have bound := lt_num w (S w) (_root_.le_refl (S w))
  rw [leastWitness, boundedAny] at least
  pintro actual
  pcases least[⟨${num w}, bound, ${num b}, actual⟩] with ⟨t, ⟨y, hy⟩, minimal⟩
  pexists y, t
  pconstructor
  · pexact hy
  · pintro u z hu hz
    pexact minimal(u)[hu, ⟨z, hz⟩]

fol_theorem minGraph_num_iff_of_le (p : formula of 3) (a b w : Nat) : Q ⊢
    p(${num w}, ${num a}, ${num b}) → (∀ t y, t ≤ ${num w} → p(t, ${num a}, y) → y = ${num b})
    → ∀ y, minGraph p y ${num a} ↔ y = ${num b} := by
  have output := eq_num_of_minGraph_of_le p a b w
  have existence := minGraph_exists_of_num p a b w
  pintro actual correct
  phave all : ∀ y, minGraph p y ${num a} → y = ${num b} := output[actual, correct]
  pcases existence[actual] with ⟨v, hv⟩
  pintro y
  pconstructor
  · pexact all(y)
  · pintro hy
    phave hyve : y = v
    · prw [hy, all(v)[hv]]
    psubst hyve
    pexact hv

/-- A verified least numeral witness determines every output of the selected graph. -/
fol_theorem minGraph_num_iff (p : formula of 3) (a w b : Nat) : Q ⊢
    (∀ y, p(${num w}, ${num a}, y) ↔ y = ${num b}) →
    (∀ u z, u < ${num w} → ¬ p(u, ${num a}, z)) → ∀ y, minGraph p y ${num a} ↔ y =
    ${num b} := by
  have alternatives := FOL.Provable.gen language isAxiom _ (ne_num_iff w)
  pintro actual earlier y
  pconstructor
  · pintro ⟨t, trace, minimal⟩
    phave et : t = ${num w}
    · pcontradiction
      pintro hne
      pcases and_left[alternatives(t), hne] with hlt | hgt
      · pexact earlier(t, y)[hlt, trace]
      · pexact minimal(${num w}, ${num b})[hgt, and_right[actual(${num b}), rfl]]
    prw [et] at trace
    pexact and_left[actual(y), trace]
  · pintro hy
    pexact ⟨${num w}, and_right[actual(y), hy], earlier⟩

end Q

namespace PA

open Arithmetic

/-- A total witnessed graph remains total after selecting its least witness. -/
fol_theorem minGraph_total (p : formula of 3) : PA ⊢
    (∀ x, ∃ t y, p(t, x, y)) → ∀ x, ∃ y, minGraph p y x := by
  pintro total x
  pcases (exists_min (fun t => ∃ y, p(t, x, y)))[total(x)] with ⟨t, ⟨y, hy⟩, minimal⟩
  pexists y, t
  pconstructor
  · pexact hy
  · pintro u z hu hz
    pexact minimal(u)[hu, ⟨z, hz⟩]

/-- Uniqueness across all witnesses implies uniqueness for the selected graph. -/
fol_theorem minGraph_unique (p : formula of 3) : PA ⊢
    (∀ x y z t u, p(t, x, y) → p(u, x, z) → y = z) → ∀ x y z, minGraph p y x →
    minGraph p z x → y = z := by
  pintro unique x y z ⟨t, valueY, _⟩ ⟨u, valueZ, _⟩
  pexact unique(x, y, z, t, u)[valueY, valueZ]

end PA

extract_witness FOL.PA.minGraph_total FOL.PA.minGraph_unique FOL.Q.leastWitness_of_boundedAny
  FOL.Q.leastWitness_of_finiteDisj FOL.Q.minGraph_exists_of_num FOL.Q.eq_num_of_minGraph_of_le
  FOL.Q.minGraph_num_iff_of_le

end

end FOL
