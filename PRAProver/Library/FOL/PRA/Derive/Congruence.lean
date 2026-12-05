module

public import PRAProver.Library.FOL.PRA.Defs
meta import PRAProver.Library.FOL.DSL.Tactic

/-!
# Congruence of primitive recursive programs in first-order PRA

- `FOL.PRA.Evaluation.rec_congr` compares two recursions at the same counter. Their
  fixed inputs may differ.
- `FOL.PRA.Evaluation.comp_congr` and `FOL.PRA.Evaluation.pair_congr` give the
  pointwise equations for composition and pairing.
- `FOL.PRA.Evaluation.rec_congr_programs` gives the pointwise equation for recursion
  when the base and step programs agree at all inputs.
-/

pra

namespace FOL.PRA.Evaluation

/-- Compare two recursion programs at the same counter by induction on the equality
of their results. The base and step equations compare the two fixed parameters. -/
fol_theorem rec_congr (f g f' g' : Nat) : PRA ⊢ ∀ x y n,
    (eval f)(x) = (eval f')(y) →
    (∀ i r, (eval g)(pair(x, pair(i, r))) = (eval g')(pair(y, pair(i, r)))) →
    (eval (Primrec.Code.rec f g))(pair(x, n)) =
      (eval (Primrec.Code.rec f' g'))(pair(y, n)) := by
  pintro x y n base steps
  phave values : ∀ k, (eval (Primrec.Code.rec f g))(pair(x, k)) =
    (eval (Primrec.Code.rec f' g'))(pair(y, k))
  · pintro k
    pinduction k
    · prw [(PRA.eval_rec_zero f g)(x), (PRA.eval_rec_zero f' g')(y), base]
    · pintro i ih
      prw [(PRA.eval_rec_succ f g)(x, i), (PRA.eval_rec_succ f' g')(y, i), ih, steps]
  pexact values(n)

/-- Substituting pointwise equal programs in a composition preserves its value. -/
fol_theorem comp_congr (f g f' g' : Nat) : PRA ⊢
    (∀ x, (eval f)(x) = (eval f')(x)) → (∀ x, (eval g)(x) = (eval g')(x)) →
      ∀ x, (eval (Primrec.Code.comp f g))(x) = (eval (Primrec.Code.comp f' g'))(x) := by
  pintro outer inner x
  prw [(PRA.eval_comp f g)(x), (PRA.eval_comp f' g')(x), inner(x), outer]

/-- Substituting pointwise equal programs in a pair preserves its value. -/
fol_theorem pair_congr (f g f' g' : Nat) : PRA ⊢
    (∀ x, (eval f)(x) = (eval f')(x)) → (∀ x, (eval g)(x) = (eval g')(x)) →
      ∀ x, (eval (Primrec.Code.pair f g))(x) = (eval (Primrec.Code.pair f' g'))(x) := by
  pintro lhs rhs x
  prw [(PRA.eval_pair f g)(x), (PRA.eval_pair f' g')(x), lhs(x), rhs(x)]

/-- Substituting pointwise equal programs in a primitive recursion preserves its value. -/
fol_theorem rec_congr_programs (f g f' g' : Nat) : PRA ⊢
    (∀ x, (eval f)(x) = (eval f')(x)) → (∀ x, (eval g)(x) = (eval g')(x)) →
      ∀ x, (eval (Primrec.Code.rec f g))(x) = (eval (Primrec.Code.rec f' g'))(x) := by
  pintro base step x
  phave packed := PRA.pair_eval_left_right(x)
  ptrans (eval (Primrec.Code.rec f g))(pair((eval Primrec.Code.left)(x),
    (eval Primrec.Code.right)(x)))
  · prw [packed]
  · ptrans (eval (Primrec.Code.rec f' g'))(
      pair((eval Primrec.Code.left)(x), (eval Primrec.Code.right)(x)))
    · papply (rec_congr f g f' g')((eval Primrec.Code.left)(x), (eval Primrec.Code.left)(x),
        (eval Primrec.Code.right)(x))[base((eval Primrec.Code.left)(x))]
      pintro i r
      pexact step(pair((eval Primrec.Code.left)(x), pair(i, r)))
    · prw [packed]

end FOL.PRA.Evaluation

end
