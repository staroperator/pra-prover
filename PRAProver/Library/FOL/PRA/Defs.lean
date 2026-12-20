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

/-! ## Recursion on terms and formulas

`PRA.term_induction_of_bool` proves properties of PRA terms decided by a numerical test.
`PRA.foldTerm` and `PRA.foldFormula` compute values by course-of-values recursion on PRA terms and
formulas, passing both the immediate subexpressions and their recursive results to each step.
`PRA.foldTerm_induction` and `PRA.foldFormula_induction` verify their outputs.
-/

theorem not_isRelation : ∀ j, ¬ Language.IsRelation language j := by
  intro j hj
  rw [Language.IsRelation, relationCount_language, relationFamilyCount_language] at hj
  exact not_lt_zero _ hj

theorem eval_eq_succ_succ : ∀ e, language.eval e = S (S e) := by
  intro e
  rw [language.eval, Language.functionFamilyMember, functionCount_language,
    functionFamilyCount_language, one_mul, add_zero, add_comm, add_succ, add_succ, add_zero]

theorem function_cases (P : Nat → Prop) : P language.succ → P language.pair →
    (∀ e, P (language.eval e)) → ∀ j, P j := by
  intro hs hp he
  apply nat_cases P hs
  apply nat_cases (fun j => P (S j)) hp
  intro e
  rw [← eval_eq_succ_succ e]
  exact he e

theorem term_induction_of_bool (P : Nat → Prop) (f : Nat → Nat) :
    PredDecidedBy P f →
    P (fol_term[PRA | 0]) → (∀ i, P (Term.var language i)) →
    (∀ t, P t → P (fol_term[PRA | succ(${t})])) →
    (∀ t u, P t → P u → P (fol_term[PRA | pair(${t}, ${u})])) →
    (∀ e t, P t → P (fol_term[PRA | (eval e)(${t})])) → ∀ t, P t := by
  intro spec hz hv hs hp he
  apply Term.induction_of_bool P f language spec
  · intro j hj
    rcases hj with h | h
    · rw [constants_language] at h
      rw [eq_zero_of_lt_one j h]
      exact hz
    · exact false_elim (h constantFamilyCount_language)
  · exact hv
  · intro j xs hj ih
    have cases := function_cases (fun k => (∀ i, i < Language.functionSymbolArity language k →
      P (Tuple.get (Language.functionSymbolArity language k) xs i)) →
      P (Term.app language k xs))
    refine cases ?_ ?_ ?_ j ih
    · rw [succ_arity]
      intro h
      exact hs xs (h 0 rfl)
    · rw [pair_arity, ← pair_unpair xs]
      intro h
      have a := h 0 rfl
      have b := h 1 rfl
      rw [Tuple.get_pair_zero] at a
      rw [Tuple.get_two_one] at b
      exact hp _ _ a b
    · intro e
      rw [eval_arity]
      intro h
      exact he e xs (h 0 rfl)

/-- `foldTerm z v s p ev t` returns `z` for zero and `v i` for variable `i`. Given recursive
results `a` and `b` for subterms `x` and `y`, it returns `s x a` for `succ(x)`, `p x y a b`
for `pair(x, y)`, and `ev e x a` for `(eval e)(x)`. -/
def foldTerm (z : Nat) (v : Nat → Nat) (s : Nat → Nat → Nat)
    (p : Nat → Nat → Nat → Nat → Nat) (ev : Nat → Nat → Nat → Nat) : Nat → Nat :=
  covrec (fun t history =>
    let k := Term.head language t;
    let x := Term.arg language t;
    let a := unpairLeft x;
    let b := unpairRight x;
    ite (ltb t (Language.constants language)) z
      (ite k (ite (pred k) (ite (pred (pred k))
        (ev (pred (pred (pred k))) x (Sequence.rget history x))
        (p a b (Sequence.rget history a) (Sequence.rget history b)))
        (s x (Sequence.rget history x))) (v x)))

/-- If `check t` decides `P t`, one can prove `P t (foldTerm z v s p ev t)` by checking the
zero and variable cases and showing that successor, pairing, and evaluation preserve `P`. -/
theorem foldTerm_induction (P : Nat → Nat → Prop) (check : Nat → Nat → Nat)
    (z : Nat) (v : Nat → Nat) (s : Nat → Nat → Nat)
    (p : Nat → Nat → Nat → Nat → Nat) (ev : Nat → Nat → Nat → Nat) :
    (∀ t, PredDecidedBy (P t) (check t)) →
    P (fol_term[PRA | 0]) z → (∀ i, P (Term.var language i) (v i)) →
    (∀ t a, P t a → P (fol_term[PRA | succ(${t})]) (s t a)) →
    (∀ t u a b, P t a → P u b → P (fol_term[PRA | pair(${t}, ${u})]) (p t u a b)) →
    (∀ e t a, P t a → P (fol_term[PRA | (eval e)(${t})]) (ev e t a)) →
    ∀ t, P t (foldTerm z v s p ev t) := by
  intro spec hz hv hs hp he
  apply term_induction_of_bool (fun t => P t (foldTerm z v s p ev t))
    (fun t => check t (foldTerm z v s p ev t)) (fun t => spec t _)
  · have lt : Term.const language language.zero < Language.constants language := by
      rw [Term.const_of_lt language language.zero (by rw [constants_language]; rfl),
        constants_language]
      rfl
    rw [foldTerm, covrec, and_right (ltb_eq_one _ _) lt, ite_succ]
    exact hz
  · intro i
    rw [foldTerm, covrec, ltb_eq_zero_of_ge _ _ (Term.constants_le_var language i), ite_zero,
      Term.head_var, ite_zero, Term.arg_var]
    exact hv i
  · intro t h
    rw [foldTerm, covrec, ltb_eq_zero_of_ge _ _ (Term.constants_le_app language language.succ t),
      ite_zero, Term.head_app language _ _ isFunction_succ,
      Term.arg_app language _ _ isFunction_succ,
      Sequence.rget_generate _ t _ (Term.args_lt_app language language.succ t)]
    exact hs t _ h
  · intro t u h g
    have lt := Term.args_lt_app language language.pair (pair t u)
    rw [foldTerm, covrec, ltb_eq_zero_of_ge _ _ (Term.constants_le_app language language.pair _),
      ite_zero, Term.head_app language _ _ isFunction_pair,
      Term.arg_app language _ _ isFunction_pair,
      unpairLeft_pair, unpairRight_pair,
      Sequence.rget_generate _ t _ (lt_of_le_of_lt _ _ _ (left_le_pair t u) lt),
      Sequence.rget_generate _ u _ (lt_of_le_of_lt _ _ _ (right_le_pair t u) lt)]
    exact hp t u _ _ h g
  · intro e t h
    rw [foldTerm, covrec, ltb_eq_zero_of_ge _ _
      (Term.constants_le_app language (language.eval e) t), ite_zero,
      Term.head_app language _ _ (isFunction_eval e), Term.arg_app language _ _ (isFunction_eval e),
      Sequence.rget_generate _ t _ (Term.args_lt_app language (language.eval e) t),
      eval_eq_succ_succ e]
    have result := he e t (foldTerm z v s p ev t) h
    rw [eval_eq_succ_succ e] at result
    exact result

/-! ### Formulas under binders -/

open Formula

def foldFormulaStep (f v : Nat → Nat) (eq : Nat → Nat → Nat → Nat)
    (i c o : Nat → Nat → Nat → Nat → Nat → Nat) (u x : Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat := fun n history =>
  let A := unpairLeft n;
  let d := unpairRight n;
  let h := head language A;
  let args := arg language A;
  let a := unpairLeft args;
  let b := unpairRight args;
  let p := Sequence.rget history (pair a d);
  let q := Sequence.rget history (pair b d);
  let r := Sequence.rget history (pair args (S d));
  ite (pred A)
    (ite h (ite (eqb h 1) (i a b d p q)
      (ite (eqb h 2) (c a b d p q) (ite (eqb h 3) (o a b d p q)
        (ite (eqb h 4) (u args d r) (x args d r))))) (eq a b d))
    (ite A (v d) (f d))

/-- `foldFormula f v eq i c o u x A d` computes a value by recursion on the PRA formula code `A`
starting at binder depth `d`. Falsum and verum call `f d` and `v d`, equations call `eq t s d`,
connectives receive their two subformulas, `d`, and both recursive results at depth `d`, and
quantifiers receive their body, `d`, and the recursive result on the body at depth `d + 1`. -/
def foldFormula (f v : Nat → Nat) (eq : Nat → Nat → Nat → Nat)
    (i c o : Nat → Nat → Nat → Nat → Nat → Nat) (u x : Nat → Nat → Nat → Nat) :
    Nat → Nat → Nat := fun A d => covrec (foldFormulaStep f v eq i c o u x) (pair A d)

/-- If `check A d` decides `P A d`, one can prove `P A d (foldFormula f v eq i c o u x A d)`
by induction on `A`. The hypotheses for a binary connective use depth `d`. The hypothesis for
the body of a quantifier uses depth `d + 1`. -/
theorem foldFormula_induction (P : Nat → Nat → Nat → Prop) (check : Nat → Nat → Nat → Nat)
    (f v : Nat → Nat) (eq : Nat → Nat → Nat → Nat)
    (i c o : Nat → Nat → Nat → Nat → Nat → Nat) (u x : Nat → Nat → Nat → Nat) :
    (∀ A d, PredDecidedBy (P A d) (check A d)) →
    (∀ d, P falsum d (f d)) → (∀ d, P verum d (v d)) →
    (∀ t s d, P (equal language t s) d (eq t s d)) →
    (∀ A B d a b, P A d a → P B d b → P (imp A B) d (i A B d a b)) →
    (∀ A B d a b, P A d a → P B d b → P (conj A B) d (c A B d a b)) →
    (∀ A B d a b, P A d a → P B d b → P (disj A B) d (o A B d a b)) →
    (∀ A d a, P A (S d) a → P (all A) d (u A d a)) →
    (∀ A d a, P A (S d) a → P (ex A) d (x A d a)) →
    ∀ A d, P A d (foldFormula f v eq i c o u x A d) := by
  intro spec hf hv he hi hc ho hu hx
  apply inductionWithDepth_of_bool
    (fun A d => P A d (covrec (foldFormulaStep f v eq i c o u x) (pair A d)))
    (fun A d => check A d (covrec (foldFormulaStep f v eq i c o u x) (pair A d)))
    language (fun A d => spec A d _)
  · intro d
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair]
    exact hf d
  · intro d
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair]
    exact hv d
  · intro t s d
    have h : ¬ pred (equal language t s) = 0 := _root_.succ_ne_zero _
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair,
      ite_of_ne_zero _ _ _ h, head_equal, ite_zero, arg_equal, unpairLeft_pair, unpairRight_pair]
    exact he t s d
  · exact fun j args d hj => false_elim (not_isRelation j hj)
  · intro A B d ha hb
    have h : ¬ pred (imp A B) = 0 := _root_.succ_ne_zero _
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair,
      ite_of_ne_zero _ _ _ h, head_imp, arg_imp, unpairLeft_pair, unpairRight_pair,
      Sequence.rget_generate _ (pair A d) _ (pair_lt_left _ _ _ _ (left_lt_imp A B) (le_refl d)),
      Sequence.rget_generate _ (pair B d) _ (pair_lt_left _ _ _ _ (right_lt_imp A B) (le_refl d))]
    exact hi A B d _ _ (ha d (le_refl d)) (hb d (le_refl d))
  · intro A B d ha hb
    have h : ¬ pred (conj A B) = 0 := _root_.succ_ne_zero _
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair,
      ite_of_ne_zero _ _ _ h, head_conj, arg_conj, unpairLeft_pair, unpairRight_pair,
      Sequence.rget_generate _ (pair A d) _ (pair_lt_left _ _ _ _ (left_lt_conj A B) (le_refl d)),
      Sequence.rget_generate _ (pair B d) _ (pair_lt_left _ _ _ _ (right_lt_conj A B) (le_refl d))]
    exact hc A B d _ _ (ha d (le_refl d)) (hb d (le_refl d))
  · intro A B d ha hb
    have h : ¬ pred (disj A B) = 0 := _root_.succ_ne_zero _
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair,
      ite_of_ne_zero _ _ _ h, head_disj, arg_disj, unpairLeft_pair, unpairRight_pair,
      Sequence.rget_generate _ (pair A d) _ (pair_lt_left _ _ _ _ (left_lt_disj A B) (le_refl d)),
      Sequence.rget_generate _ (pair B d) _ (pair_lt_left _ _ _ _ (right_lt_disj A B) (le_refl d))]
    exact ho A B d _ _ (ha d (le_refl d)) (hb d (le_refl d))
  · intro A d ha
    have h : ¬ pred (all A) = 0 := _root_.succ_ne_zero _
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair,
      ite_of_ne_zero _ _ _ h, head_all, arg_all,
      Sequence.rget_generate _ (pair A (S d)) _ (binder_rank_lt A d)]
    exact hu A d _ (ha (S d) (le_refl _))
  · intro A d ha
    have h : ¬ pred (ex A) = 0 := _root_.succ_ne_zero _
    rw [covrec, foldFormulaStep, unpairLeft_pair, unpairRight_pair,
      ite_of_ne_zero _ _ _ h, head_ex, arg_ex,
      Sequence.rget_generate _ (pair A (S d)) _ (ex_rank_lt A d)]
    exact hx A d _ (ha (S d) (le_refl _))

end PRA

end FOL

end
