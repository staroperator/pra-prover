module

public import PRAProver.Library.FOL.Common.Computability
public import PRAProver.Library.FOL.DSL.Numeral

/-!
# The first-order theory of PRA

- `FOL.PRA.language` has the constant `zero`, the unary function `succ`, the binary Cantor pairing
  function `pair`, and one unary evaluation symbol `(eval e)` for each program code `e`.
- `FOL.PRA.isAxiomOf A w` checks whether the witness `w` certifies that the formula code `A` is an
  instance of the successor or pairing laws, the defining equations of primitive recursive program
  codes, or the induction schema for quantifier-free formulas.
- Each axiom declaration also gives a theorem of the same name. For example, `FOL.PRA.eval_succ`
  states the successor program's equation for all inputs. The derived theorem `FOL.PRA.eval_succ'`
  specializes that equation to any given term.
-/

pra

namespace FOL

/-- The first-order language of primitive recursive arithmetic, with the constant `zero`, successor
`succ`, Cantor pairing function `pair`, and a unary evaluation symbol `(eval e)` for each program
code `e` of a primitive recursive function. -/
fol_language PRA where
  constant zero
  function succ of 1
  function pair of 2
  eval (e : Nat) : function of 1

/-- The first-order theory of primitive recursive arithmetic `PRA`. Its axioms include basic
properties of `succ`, the defining equations for Cantor pairing function `pair` and each primitive
recursive function construction, and the quantifier-free induction schema. -/
fol_theory PRA over PRA where
  /-- Zero is never a successor. -/
  axiom succ_ne_zero := ∀ x, succ(x) ≠ 0
  /-- Successor is injective. -/
  axiom succ_injective := ∀ x y, succ(x) = succ(y) → x = y
  /-- Defining equation of Cantor pairing function at `(0, 0)`. -/
  axiom pair_zero_zero := pair(0, 0) = 0
  /-- Defining equation of Cantor pairing function at `(0, y + 1)`. -/
  axiom pair_zero_succ := ∀ y, pair(0, succ(y)) = succ(pair(y, 0))
  /-- Defining equation of Cantor pairing function at `(x + 1, y)`. -/
  axiom pair_succ := ∀ x y, pair(succ(x), y) = succ(pair(x, succ(y)))
  /-- Every number `x` equals the pair of its left and right projections. -/
  axiom pair_eval_left_right :=
    ∀ x, pair((eval Primrec.Code.left)(x), (eval Primrec.Code.right)(x)) = x
  /-- Defining equation for the constant 0 program. -/
  axiom eval_zero := ∀ x, (eval Primrec.Code.zero)(x) = 0
  /-- Defining equation for the successor program. -/
  axiom eval_succ := ∀ x, (eval Primrec.Code.succ)(x) = succ(x)
  /-- Defining equation for the left projection program. -/
  axiom eval_left := ∀ x y, (eval Primrec.Code.left)(pair(x, y)) = x
  /-- Defining equation for the right projection program. -/
  axiom eval_right := ∀ x y, (eval Primrec.Code.right)(pair(x, y)) = y
  /-- Defining equation schema for paired programs. -/
  axiom eval_pair (f g : Nat) :=
    ∀ x, (eval (Primrec.Code.pair f g))(x) = pair((eval f)(x), (eval g)(x))
  /-- Defining equation schema for composed programs. -/
  axiom eval_comp (f g : Nat) :=
    ∀ x, (eval (Primrec.Code.comp f g))(x) = (eval f)((eval g)(x))
  /-- Defining equation schema for primitive recursion at `0`. -/
  axiom eval_rec_zero (f g : Nat) :=
    ∀ x, (eval (Primrec.Code.rec f g))(pair(x, 0)) = (eval f)(x)
  /-- Defining equation schema for primitive recursion at `succ(n)`. -/
  axiom eval_rec_succ (f g : Nat) :=
    ∀ x n, (eval (Primrec.Code.rec f g))(pair(x, succ(n))) =
      (eval g)(pair(x, pair(n, (eval (Primrec.Code.rec f g))(pair(x, n)))))
  /-- Induction schema restricted to quantifier-free formulas `P`. -/
  axiom induction (P : formula of 1) assuming Formula.isQuantifierFree PRA.language P = 1 :=
    P(0) → (∀ x, P(x) → P(succ(x))) → ∀ x, P(x)

namespace PRA

derive_primrec language language.zero language.succ language.pair language.eval

derive_primrec succ_ne_zero.formula succ_injective.formula pair_zero_zero.formula
  pair_zero_succ.formula pair_succ.formula pair_eval_left_right.formula eval_zero.formula
  eval_succ.formula eval_left.formula eval_right.formula eval_pair.formula eval_comp.formula
  eval_rec_zero.formula eval_rec_succ.formula induction.formula isAxiomOf

fol_theorem pair_zero_succ' (y : Nat) : PRA ⊢
    pair(0, succ(${y})) = succ(pair(${y}, 0)) := by
  pexact PRA.pair_zero_succ(${y})

fol_theorem pair_succ' (x y : Nat) : PRA ⊢
    pair(succ(${x}), ${y}) = succ(pair(${x}, succ(${y}))) := by
  pexact PRA.pair_succ(${x}, ${y})

fol_theorem pair_eval_left_right' (t : Nat) : PRA ⊢
    pair((eval Primrec.Code.left)(${t}), (eval Primrec.Code.right)(${t})) = ${t} := by
  pexact PRA.pair_eval_left_right(${t})

fol_theorem eval_zero' (x : Nat) : PRA ⊢ (eval Primrec.Code.zero)(${x}) = 0 := by
  pexact PRA.eval_zero(${x})

fol_theorem eval_succ' (x : Nat) : PRA ⊢ (eval Primrec.Code.succ)(${x}) = succ(${x}) := by
  pexact PRA.eval_succ(${x})

fol_theorem eval_left' (x y : Nat) : PRA ⊢
    (eval Primrec.Code.left)(pair(${x}, ${y})) = ${x} := by
  pexact PRA.eval_left(${x}, ${y})

fol_theorem eval_right' (x y : Nat) : PRA ⊢
    (eval Primrec.Code.right)(pair(${x}, ${y})) = ${y} := by
  pexact PRA.eval_right(${x}, ${y})

fol_theorem eval_pair' (f g x : Nat) : PRA ⊢
    (eval (Primrec.Code.pair f g))(${x}) = pair((eval f)(${x}), (eval g)(${x})) := by
  pexact (PRA.eval_pair f g)(${x})

fol_theorem eval_comp' (f g x : Nat) : PRA ⊢
    (eval (Primrec.Code.comp f g))(${x}) = (eval f)((eval g)(${x})) := by
  pexact (PRA.eval_comp f g)(${x})

fol_theorem eval_rec_zero' (f g x : Nat) : PRA ⊢
    (eval (Primrec.Code.rec f g))(pair(${x}, 0)) = (eval f)(${x}) := by
  pexact (PRA.eval_rec_zero f g)(${x})

fol_theorem eval_rec_succ' (f g x n : Nat) : PRA ⊢
    (eval (Primrec.Code.rec f g))(pair(${x}, succ(${n}))) =
      (eval g)(pair(${x}, pair(${n}, (eval (Primrec.Code.rec f g))(pair(${x}, ${n}))))) := by
  pexact (PRA.eval_rec_succ f g)(${x}, ${n})

end PRA

end FOL

end
