module

public import PRAProver.Library.FOL.Common.Substitution

/-!
# Free-variable bounds of substituted syntax

`Term.bound` and `Formula.bound` count the surrounding variable positions that a code uses. This
module bounds the result of a substitution by bounds on its replacement terms. A formula whose
free variables are all replaced by closed terms is therefore a sentence.

- `Tuple.max_le_of_get_le` bounds the largest component of a tuple of positive length.
- `Term.bound_subst_le_of_bound_le` and `Formula.bound_substWithDepth_le_of_bound_le` bound a
  substituted term or formula using bounds on the replacements for the variable positions it uses.
- `Formula.closed_subst` proves that replacing the free variables of a formula by closed terms
  produces a sentence.
- `Formula.bound_substWithDepth_le` bounds a formula substitution in which the replacement at
  binder depth `d` may use `d` additional positions, one for each enclosing quantifier.
- `Formula.bound_subst_le` specializes this to `Formula.subst`.
- `closeAbove L k` keeps the variables below position `k` and replaces every other variable by
  the constant with index `0`. `Formula.bound_subst_closeAbove` shows that the result uses at most
  `k` positions.
- `Formula.subst_eq_self_of_closeAbove` shows that a formula fixed by `closeAbove L k` is also
  fixed by every substitution that keeps the variables below `k`.
-/

@[expose] public section

pra

namespace Tuple

/-- A bound on every component of a tuple of positive length bounds its largest component. -/
theorem max_le_of_get_le : ∀ n xs m, 0 < n → (∀ i, i < n → get n xs i ≤ m) → max n xs ≤ m := by
  intro n xs m hn h
  have prefixes : ∀ k, k < n →
      primrec (get n xs 0) (fun i r => _root_.max r (get n xs (S i))) k ≤ m := by
    intro k
    induction k with k ih
    · exact h 0
    · intro hk
      change _root_.max (primrec (get n xs 0) (fun i r => _root_.max r (get n xs (S i))) k)
        (get n xs (S k)) ≤ m
      have hlt : k < n := lt_of_lt_of_le k (S k) n (lt_succ_self k) (le_of_lt (S k) n hk)
      exact max_le _ _ _ (ih hlt) (h (S k) hk)
  have hz : ¬ n = 0 := by
    intro h0
    rw [h0] at hn
    exact not_lt_self 0 hn
  have hp := lt_succ_self (pred n)
  rw [succ_pred n hz] at hp
  exact prefixes (pred n) hp

end Tuple

namespace FOL

namespace Term

theorem bound_subst_le_of_bound_le (f : Nat → Nat) : ∀ L m n,
    (∀ i, i < m → bound L (f i) ≤ n) → ∀ t, bound L t ≤ m → bound L (subst f L t) ≤ n := by
  intro L m n hf t
  induction t using induction_of_bool _ L (by decide)
  · intro j hj _
    rw [subst_const f L j hj, bound_const L j hj]
    exact zero_le n
  · intro i h
    rw [bound_var] at h
    rw [subst_var f L i]
    exact hf i h
  · intro j args hj ih h
    rw [subst_app f L j args hj, bound_app L j _ hj]
    apply Tuple.max_le_of_get_le _ _ n (Language.functionSymbolArity_pos L j)
    intro i hi
    rw [Tuple.get_map (bound L) _ _ i hi, Tuple.get_map (subst f L) _ _ i hi]
    rw [bound_app L j args hj] at h
    have le := le_trans _ _ _ (Tuple.get_le_max _ _ i hi) h
    rw [Tuple.get_map (bound L) _ _ i hi] at le
    exact ih i hi le

/-- If every replacement term uses at most `n` positions, so does the substituted term. -/
theorem bound_subst_le (f : Nat → Nat) : ∀ L n, (∀ i, bound L (f i) ≤ n) →
    ∀ t, bound L (subst f L t) ≤ n :=
  fun L n hf t => bound_subst_le_of_bound_le f L (bound L t) n (fun i _ => hf i) t (le_refl _)

end Term

namespace Formula

theorem bound_substWithDepth_le_of_bound_le (f : Nat → Nat → Nat) : ∀ L m n,
    (∀ d i, i < m + d → Term.bound L (f d i) ≤ n + d) →
    ∀ A d, bound L A ≤ m + d → bound L (substWithDepth f L A d) ≤ n + d := by
  intro L m n hf A d
  have termBound : ∀ d t, Term.bound L t ≤ m + d → Term.bound L (Term.subst (f d) L t) ≤ n + d :=
    fun d => Term.bound_subst_le_of_bound_le (f d) L (m + d) (n + d) (hf d)
  induction A d using inductionWithDepth_of_bool _ L (by decide)
  · intro d _
    rw [substWithDepth_falsum f L d, bound_falsum L]
    exact zero_le _
  · intro d _
    rw [substWithDepth_verum f L d, bound_verum L]
    exact zero_le _
  · intro t u d h
    rw [bound_equal] at h
    rw [substWithDepth_equal f, bound_equal]
    exact max_le _ _ _ (termBound d t (le_trans _ _ _ (le_max_left _ _) h))
      (termBound d u (le_trans _ _ _ (le_max_right _ _) h))
  · intro j xs d hj h
    rw [substWithDepth_rel f L j xs d hj, bound_rel L j _ hj]
    apply Tuple.max_le_of_get_le _ _ (n + d) (Language.relationSymbolArity_pos L j)
    intro i hi
    rw [Tuple.get_map (Term.bound L) _ _ i hi, Tuple.get_map (Term.subst (f d) L) _ _ i hi]
    rw [bound_rel L j xs hj] at h
    have le := le_trans _ _ _ (Tuple.get_le_max _ _ i hi) h
    rw [Tuple.get_map (Term.bound L) _ _ i hi] at le
    exact termBound d _ le
  · intro A B d hA hB h
    rw [bound_imp] at h
    rw [substWithDepth_imp f, bound_imp]
    exact max_le _ _ _ (hA d (le_refl d) (le_trans _ _ _ (le_max_left _ _) h))
      (hB d (le_refl d) (le_trans _ _ _ (le_max_right _ _) h))
  · intro A B d hA hB h
    rw [bound_conj] at h
    rw [substWithDepth_conj f, bound_conj]
    exact max_le _ _ _ (hA d (le_refl d) (le_trans _ _ _ (le_max_left _ _) h))
      (hB d (le_refl d) (le_trans _ _ _ (le_max_right _ _) h))
  · intro A B d hA hB h
    rw [bound_disj] at h
    rw [substWithDepth_disj f, bound_disj]
    exact max_le _ _ _ (hA d (le_refl d) (le_trans _ _ _ (le_max_left _ _) h))
      (hB d (le_refl d) (le_trans _ _ _ (le_max_right _ _) h))
  · intro A d hA h
    rw [bound_all, pred_le_iff, ← add_succ] at h
    rw [substWithDepth_all f, bound_all, pred_le_iff, ← add_succ]
    exact hA (S d) (le_refl _) h
  · intro A d hA h
    rw [bound_ex, pred_le_iff, ← add_succ] at h
    rw [substWithDepth_ex f, bound_ex, pred_le_iff, ← add_succ]
    exact hA (S d) (le_refl _) h

/-- If the replacement terms at binder depth `d` use at most `n + d` positions, then substituting
from depth `d` produces a formula using at most `n + d` positions. -/
theorem bound_substWithDepth_le (f : Nat → Nat → Nat) : ∀ L n,
    (∀ d i, Term.bound L (f d i) ≤ n + d) →
    ∀ A d, bound L (substWithDepth f L A d) ≤ n + d :=
  fun L n hf A d => bound_substWithDepth_le_of_bound_le f L (bound L A) n
    (fun k i _ => hf k i) A d (le_add_right _ _)

/-- If every lifted replacement term `liftSubst f L d i` uses at most `n + d` positions, then
`Formula.subst f L A` uses at most `n` positions. -/
theorem bound_subst_le (f : Nat → Nat) : ∀ L n,
    (∀ d i, Term.bound L (FOL.liftSubst f L d i) ≤ n + d) → ∀ A, bound L (subst f L A) ≤ n := by
  intro L n hf A
  exact bound_substWithDepth_le (FOL.liftSubst f L) L n hf A 0

theorem closed_subst (f : Nat → Nat) : ∀ L A m, bound L A ≤ m →
    (∀ i, i < m → Term.bound L (f i) = 0) → Closed L (subst f L A) := by
  intro L A m h hf
  refine le_zero _ (bound_substWithDepth_le_of_bound_le (liftSubst f L) L m 0 ?_ A 0 h)
  intro d i hi
  rw [zero_add]
  by_cases lt : i < d
  · rw [liftSubst_of_lt f L d i lt, Term.bound_var]
    exact lt
  · have le := le_of_not_lt d i lt
    rw [liftSubst_of_le f L d i le, Term.shift]
    rw [add_comm] at hi
    exact Term.bound_subst_le_of_bound_le (fun j => Term.var L (j + d)) L 0 d
      (fun j hj => false_elim (not_lt_zero j hj)) _ (hf _ (and_right (sub_lt_iff i d m le) hi))

end Formula

/-- `closeAbove L k` keeps each variable below position `k` and replaces every other variable by
the constant with index `0` in language `L`. -/
def closeAbove : Nat → Nat → Nat → Nat := fun L k i =>
  ite (ltb i k) (Term.var L i) (Term.const L 0)

theorem closeAbove_of_lt : ∀ L k i, i < k → closeAbove L k i = Term.var L i := by
  intro L k i h
  rw [closeAbove, and_right (ltb_eq_one i k) h, ite_succ]

theorem closeAbove_of_ge : ∀ L k i, k ≤ i → closeAbove L k i = Term.const L 0 := by
  intro L k i h
  rw [closeAbove, ltb_eq_zero_of_ge i k h, ite_zero]

/-- Beneath `d` binders, a replacement term of `closeAbove L k` uses at most `k + d` positions. -/
theorem bound_liftSubst_closeAbove : ∀ L k, 0 < Language.constants L →
    ∀ d i, Term.bound L (liftSubst (closeAbove L k) L d i) ≤ k + d := by
  intro L k hc d i
  by_cases hi : i < d
  · rw [liftSubst_of_lt (closeAbove L k) L d i hi, Term.bound_var L i]
    exact le_trans (S i) d (k + d) hi (le_add_left k d)
  · have hd := le_of_not_lt d i hi
    rw [liftSubst_of_le (closeAbove L k) L d i hd]
    by_cases hk : i - d < k
    · rw [closeAbove_of_lt L k (i - d) hk, Term.shift_var L d (i - d),
        sub_add_cancel_of_le i d hd, Term.bound_var L i, add_comm k d]
      exact and_left (sub_lt_iff i d k hd) hk
    · rw [closeAbove_of_ge L k (i - d) (le_of_not_lt k (i - d) hk), Term.shift,
        Term.subst_const (fun n => Term.var L (n + d)) L 0 (Language.isConstant_of_lt L 0 hc),
        Term.bound_const L 0 (Language.isConstant_of_lt L 0 hc)]
      exact zero_le (k + d)

namespace Formula

/-- Replacing every variable at position `k` or above by a constant leaves at most `k` free
positions. -/
theorem bound_subst_closeAbove : ∀ L k, 0 < Language.constants L → ∀ A,
    bound L (subst (closeAbove L k) L A) ≤ k :=
  fun L k hc A => bound_subst_le (closeAbove L k) L k (bound_liftSubst_closeAbove L k hc) A

/-- A formula fixed by `closeAbove L k` is fixed by every substitution that keeps the variables
below `k`. -/
theorem subst_eq_self_of_closeAbove (g : Nat → Nat) : ∀ L k A, 0 < Language.constants L →
    (∀ i, i < k → g i = Term.var L i) → subst (closeAbove L k) L A = A → subst g L A = A := by
  intro L k A hc hg hA
  have pointwise : ∀ i, Term.subst g L (closeAbove L k i) = closeAbove L k i := by
    intro i
    by_cases hi : i < k
    · rw [closeAbove_of_lt L k i hi, Term.subst_var g L i]
      exact hg i hi
    · rw [closeAbove_of_ge L k i (le_of_not_lt k i hi),
        Term.subst_const g L 0 (Language.isConstant_of_lt L 0 hc)]
  rw [← hA, subst_comp g (closeAbove L k) L A]
  exact subst_congr (fun i => Term.subst g L (closeAbove L k i)) (closeAbove L k) L pointwise A

end Formula

end FOL

end
