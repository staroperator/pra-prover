module

public import PRAProver.Library.FOL.Arithmetic.Representation.Basic

/-!
# Representation under composition

- `Arithmetic.compGraph` is the graph formula for the composition of two unary functions.
- `Arithmetic.pairGraph` pairs the outputs of two programs on the same input.
- `Q.compGraph_num_iff` and `Q.pairGraph_num_iff` prove numeralwise
  representation from the two component proofs.
- `ISigma₁.compGraph_total` and `ISigma₁.compGraph_unique` prove totality and uniqueness from the
  component properties.

The output is at position zero and the input at position one. Further positions are parameters.
-/

namespace FOL

set_option pra.maxDepth 4096

pra

namespace Arithmetic

/-- `compGraph p q y x` is the relational composition in which `q` computes an
intermediate value from `x` and `p` computes `y` from that value. -/
fol_def compGraph over Arithmetic (p q : formula of 2) : term → term → formula := fun y x =>
  ∃ u, q(x, u) ∧ p(u, y)

/-- `pairGraph p q y x` says that `y` pairs an output of `p` at `x` with an output of `q` at `x`. -/
fol_def pairGraph over Arithmetic (p q : formula of 2) : term → term → formula :=
  fun y x =>
  ∃ u v, p(x, u) ∧ q(x, v) ∧ pair y u v

end Arithmetic

namespace Q

open Arithmetic

/-- Numeralwise output equivalences compose directly in Q. -/
fol_theorem compGraph_num_iff (p q : formula of 2) (a b c : Nat) : Q ⊢
    (∀ u, q(${num a}, u) ↔ u = ${num b}) → (∀ y, p(${num b}, y) ↔ y = ${num c}) → ∀ y,
    compGraph p q y ${num a} ↔ y = ${num c} := by
  pintro hq hp y
  pconstructor
  · pintro ⟨u, hqu, hpu⟩
    prw [and_left[hq(u), hqu]] at hpu
    pexact and_left[hp(y), hpu]
  · pintro hy
    pexact ⟨${num b}, and_right[hq(${num b}), rfl], and_right[hp(y), hy]⟩

fol_theorem eq_num_of_pairGraph (p q : formula of 2) (a b c : Nat) : Q ⊢
    (∀ u, p(${num a}, u) ↔ u = ${num b}) → (∀ v, q(${num a}, v) ↔ v = ${num c}) → ∀ y,
    pairGraph p q y ${num a} → y = ${num (_root_.pair b c)} := by
  have pairing := pair_num_iff b c
  pintro hp hq y ⟨u, v, hu, hv, huv⟩
  prw [and_left[hp(u), hu], and_left[hq(v), hv]] at huv
  pexact and_left[pairing(y), huv]

fol_theorem pairGraph_of_eq_num (p q : formula of 2) (a b c : Nat) : Q ⊢
    (∀ u, p(${num a}, u) ↔ u = ${num b}) → (∀ v, q(${num a}, v) ↔ v = ${num c}) → ∀ y, y =
    ${num (_root_.pair b c)} → pairGraph p q y ${num a} := by
  have pairing := pair_num_iff b c
  pintro hp hq y hy
  pexact ⟨${num b}, ${num c}, and_right[hp(${num b}), rfl], and_right[hq(${num c}), rfl],
    and_right[pairing(y), hy]⟩

fol_theorem pairGraph_num_iff (p q : formula of 2) (a b c : Nat) : Q ⊢
    (∀ u, p(${num a}, u) ↔ u = ${num b}) → (∀ v, q(${num a}, v) ↔ v = ${num c}) → ∀ y,
    pairGraph p q y ${num a} ↔ y = ${num (_root_.pair b c)} := by
  have forward := eq_num_of_pairGraph p q a b c
  have backward := pairGraph_of_eq_num p q a b c
  pintro hp hq
  phave hf := forward[hp, hq]
  phave hb := backward[hp, hq]
  pintro y
  pexact ⟨hf(y), hb(y)⟩

/-- Q numeralwise representations are closed under composition. The depth argument reserves
the output and input positions before any further parameters. -/
theorem represents_compGraph (f g : Nat → Nat) (p q : Nat) :
    Represents f p → Represents g q → Represents (fun x => f (g x)) (unaryFormula (fun y x =>
    compGraph (FOL.Formula.subst (FOL.liftSubst (FOL.shiftSubst language 2)
    language 2) language p) (FOL.Formula.subst (FOL.liftSubst
    (FOL.shiftSubst language 2) language 2) language q) y x)) := by
  rw [unaryFormula]
  intro hp hq x
  pexact (compGraph_num_iff ${p} ${q} x (g x) (f (g x)))[(hq x), (hp (g x))]

end Q

namespace ISigma₁

open Arithmetic

fol_theorem compGraph_total (p q : formula of 2) : ISigma₁ ⊢
    (∀ x, ∃ y, p(x, y)) → (∀ x, ∃ y, q(x, y)) → ∀ x, ∃ y, compGraph p q y x := by
  pintro hp hq x
  pcases hq(x) with ⟨u, hu⟩
  pcases hp(u) with ⟨y, hy⟩
  pexact ⟨y, u, hu, hy⟩

fol_theorem compGraph_unique (p q : formula of 2) : ISigma₁ ⊢
    (∀ x y z, p(x, y) → p(x, z) → y = z) → (∀ x y z, q(x, y) → q(x, z) → y = z) → ∀ x y
    z, compGraph p q y x → compGraph p q z x → y = z :=
    by
  pintro hp hq x y z ⟨u, hqu, hpu⟩ ⟨v, hqv, hpv⟩
  prw [← hq(x, u, v)[hqu, hqv]] at hpv
  pexact hp(u, y, z)[hpu, hpv]

/-- Pairing the outputs of two total graphs gives a total graph. -/
fol_theorem pairGraph_total (p q : formula of 2) : ISigma₁ ⊢
    (∀ x, ∃ y, p(x, y)) → (∀ x, ∃ y, q(x, y)) → ∀ x, ∃ y, pairGraph p q y x :=
    by
  pintro hp hq x
  pcases hp(x) with ⟨u, hu⟩
  pcases hq(x) with ⟨v, hv⟩
  pcases pair_total(u, v) with ⟨y, hy⟩
  pexact ⟨y, u, v, hu, hv, hy⟩

fol_theorem pairGraph_unique (p q : formula of 2) : ISigma₁ ⊢
    (∀ x y z, p(x, y) → p(x, z) → y = z) → (∀ x y z, q(x, y) → q(x, z) → y = z) → ∀ x y
    z, pairGraph p q y x → pairGraph p q z x → y
    = z := by
  pintro hp hq x y z ⟨a, b, ha, hb, hy⟩ ⟨c, d, hc, hd, hz⟩
  prw [hp(x, a, c)[ha, hc], hq(x, b, d)[hb, hd]] at hy
  pexact pair_unique(c, d, y, z)[hy, hz]

end ISigma₁

extract_witness FOL.ISigma₁.compGraph_total FOL.ISigma₁.compGraph_unique
  FOL.ISigma₁.pairGraph_total
  FOL.ISigma₁.pairGraph_unique FOL.Q.compGraph_num_iff FOL.Q.pairGraph_num_iff
  FOL.Q.pairGraph_of_eq_num FOL.Q.eq_num_of_pairGraph

end

end FOL
