module

public import PRAProver.Library.FOL.DSL.Tactic

/-!
# The first-order language of set theory

`SetTheory.language` has one binary relation, `mem(x, y)`, meaning that x belongs to y.
The proof calculus supplies equality. The notation x ∈ y abbreviates mem(x, y).

- `not_isConstant` and `not_isFunction` exclude constant and function symbols.
- `eq_mem_of_isRelation` identifies membership as the only relation symbol.
- `var_eq_index` identifies each variable code with its de Bruijn index.
- `bound_subst_var_zero_le` bounds a formula after replacing all free variables by variable zero.
- `subst_agree_below` shows that substitutions agreeing below a formula's free-variable bound
  produce the same substituted formula.
- `subst_eq_self_of_bound_le_one` shows that any substitution fixing position `0` leaves a
  formula of bound at most `1` unchanged.
-/

namespace FOL

public meta section

open PRAProver.Library.FOL.DSL

syntax:50 folTerm " ∈ " folTerm : folFormula
syntax:50 folTerm " ∉ " folTerm : folFormula

macro_rules
  | `(folFormula| $x:folTerm ∈ $a:folTerm) => `(folFormula| mem($x, $a))
  | `(folFormula| $x:folTerm ∉ $a:folTerm) => `(folFormula| ¬ mem($x, $a))

end

pra

/-- The first-order language of set theory, with the binary membership relation `mem` (`∈`). -/
fol_language SetTheory where
  relation mem of 2

namespace SetTheory

theorem not_isConstant : ∀ j, ¬ Language.IsConstant language j := by
  intro j h
  rcases h with ordinary | family
  · rw [constants_language] at ordinary
    exact not_lt_zero j ordinary
  · exact family constantFamilyCount_language

theorem not_isFunction : ∀ j, ¬ Language.IsFunction language j := by
  intro j h
  rw [Language.IsFunction, functionCount_language, functionFamilyCount_language] at h
  exact not_lt_zero _ h

theorem eq_mem_of_isRelation : ∀ j, Language.IsRelation language j → j = language.mem := by
  intro j h
  by_cases small : j < 1
  · exact le_zero j (and_left (lt_succ j 0) small)
  · have large := le_of_not_lt 1 j small
    rw [Language.IsRelation, relationCount_language, relationFamilyCount_language,
      ltb_eq_zero_of_ge j 1 large, ite_zero, add_zero] at h
    exact false_elim (not_lt_self 1 (lt_of_le_of_lt 1 _ 1 (le_add_right 1 _) h))

/-- With only membership and equality, the term code of a variable is its index. -/
theorem var_eq_index : ∀ i, Term.var language i = i := by
  intro i
  rw [Term.var, constants_language, functionCount_language, functionFamilyCount_language,
    constantFamilyCount_language]
  change 0 + 1 * i = i
  rw [zero_add, one_mul]

/-- Replacing all free variables by variable zero leaves at most one free variable position. -/
theorem bound_subst_var_zero_le : ∀ A,
    Formula.bound language (Formula.subst (fun _ => Term.var language 0) language A) ≤ 1 := by
  let f := fun _ => Term.var language 0
  let g := liftSubst f language
  have termBound : ∀ d t, Term.bound language (Term.subst (g d) language t) ≤ 1 + d := by
    intro d
    apply Term.cases (fun t => Term.bound language (Term.subst (g d) language t) ≤ 1 + d)
      language
    · intro j hj
      exact false_elim (not_isConstant j hj)
    · intro i
      rw [Term.subst_var (g d) language i]
      by_cases hi : i < d
      · rw [liftSubst_of_lt f language d i hi, Term.bound_var language]
        exact le_trans (S i) d (1 + d) hi (le_add_left 1 d)
      · rw [liftSubst_of_le f language d i (le_of_not_lt d i hi)]
        change Term.bound language (Term.shift language d (Term.var language 0)) ≤ 1 + d
        rw [Term.shift_var, Term.bound_var language, zero_add, succ_add, zero_add]
        exact le_refl (S d)
    · intro j xs hj
      exact false_elim (not_isFunction j hj)
  have formulaBound : ∀ A d, Formula.bound language
      (Formula.substWithDepth g language A d) ≤ 1 + d := by
    intro A d
    induction A d using Formula.inductionWithDepth_of_bool _ language (by decide)
    · intro d
      rw [Formula.substWithDepth_falsum g, Formula.bound_falsum language]
      exact zero_le (1 + d)
    · intro d
      rw [Formula.substWithDepth_verum g, Formula.bound_verum language]
      exact zero_le (1 + d)
    · intro t u d
      rw [Formula.substWithDepth_equal g, Formula.bound_equal language]
      exact max_le _ _ _ (termBound d t) (termBound d u)
    · intro j xs d hj
      have hj0 := eq_mem_of_isRelation j hj
      rw [hj0, ← pair_unpair xs,
        Formula.substWithDepth_rel g language language.mem _ d isRelation_mem,
        mem_arity, Tuple.map_two (Term.subst (g d) language),
        Formula.bound_rel language language.mem _ isRelation_mem, mem_arity,
        Tuple.map_two (Term.bound language), Tuple.max_two]
      exact max_le _ _ _ (termBound d (unpairLeft xs)) (termBound d (unpairRight xs))
    · intro A B d hA hB
      rw [Formula.substWithDepth_imp g, Formula.bound_imp language]
      exact max_le _ _ _ (hA d (le_refl d)) (hB d (le_refl d))
    · intro A B d hA hB
      rw [Formula.substWithDepth_conj g, Formula.bound_conj language]
      exact max_le _ _ _ (hA d (le_refl d)) (hB d (le_refl d))
    · intro A B d hA hB
      rw [Formula.substWithDepth_disj g, Formula.bound_disj language]
      exact max_le _ _ _ (hA d (le_refl d)) (hB d (le_refl d))
    · intro A d hA
      rw [Formula.substWithDepth_all g, Formula.bound_all language]
      have h := hA (S d) (le_refl (S d))
      rw [add_succ] at h
      change pred (Formula.bound language (Formula.substWithDepth g language A (S d))) -
        (1 + d) = 0
      rw [← pred_sub, ← sub_succ]
      exact h
    · intro A d hA
      rw [Formula.substWithDepth_ex g, Formula.bound_ex language]
      have h := hA (S d) (le_refl (S d))
      rw [add_succ] at h
      change pred (Formula.bound language (Formula.substWithDepth g language A (S d))) -
        (1 + d) = 0
      rw [← pred_sub, ← sub_succ]
      exact h
  intro A
  exact formulaBound A 0

/-- Substitutions that agree below position `k` act alike on any membership formula whose
free positions are all below `k`. -/
theorem subst_agree_below (f g : Nat → Nat) : ∀ k,
    (∀ i, i < k → f i = g i) → ∀ A, Formula.bound language A ≤ k →
    Formula.subst f language A = Formula.subst g language A := by
  intro k agrees
  let F := liftSubst f language
  let G := liftSubst g language
  have termAgree : ∀ t d, Term.bound language t ≤ k + d →
      Term.subst (F d) language t = Term.subst (G d) language t := by
    apply Term.cases (fun t => ∀ d, Term.bound language t ≤ k + d →
      Term.subst (F d) language t = Term.subst (G d) language t) language
    · intro j hj
      exact false_elim (not_isConstant j hj)
    · intro i d hi
      rw [Term.bound_var language i] at hi
      rw [Term.subst_var (F d), Term.subst_var (G d)]
      by_cases hid : i < d
      · rw [liftSubst_of_lt f language d i hid, liftSubst_of_lt g language d i hid]
      · have hle := le_of_not_lt d i hid
        have hk : i - d < k := by
          rw [sub_lt_iff i d k hle, add_comm d k]
          exact hi
        rw [liftSubst_of_le f language d i hle, liftSubst_of_le g language d i hle,
          agrees (i - d) hk]
    · intro j xs hj
      exact false_elim (not_isFunction j hj)
  have formulaAgree : ∀ A d, Formula.bound language A ≤ k + d →
      Formula.substWithDepth F language A d = Formula.substWithDepth G language A d := by
    intro A d
    induction A d using Formula.inductionWithDepth_of_bool _ language (by decide)
    · intro d _
      rw [Formula.substWithDepth_falsum F, Formula.substWithDepth_falsum G]
    · intro d _
      rw [Formula.substWithDepth_verum F, Formula.substWithDepth_verum G]
    · intro t u d h
      rw [Formula.bound_equal language] at h
      rw [Formula.substWithDepth_equal F, Formula.substWithDepth_equal G,
        termAgree t d (le_trans _ _ _ (le_max_left _ _) h),
        termAgree u d (le_trans _ _ _ (le_max_right _ _) h)]
    · intro j xs d hj h
      have hj0 := eq_mem_of_isRelation j hj
      rw [hj0, ← pair_unpair xs] at h
      rw [Formula.bound_rel language language.mem _ isRelation_mem, mem_arity,
        Tuple.map_two (Term.bound language), Tuple.max_two] at h
      rw [hj0, ← pair_unpair xs,
        Formula.substWithDepth_rel F language language.mem _ d isRelation_mem,
        Formula.substWithDepth_rel G language language.mem _ d isRelation_mem, mem_arity,
        Tuple.map_two (Term.subst (F d) language), Tuple.map_two (Term.subst (G d) language),
        termAgree (unpairLeft xs) d (le_trans _ _ _ (le_max_left _ _) h),
        termAgree (unpairRight xs) d (le_trans _ _ _ (le_max_right _ _) h)]
    · intro A B d hA hB h
      rw [Formula.bound_imp language] at h
      let a := Formula.bound language A
      let b := Formula.bound language B
      have hLeft := hA d (le_refl d) (le_trans a (max a b) (k + d) (le_max_left a b) h)
      have hRight := hB d (le_refl d) (le_trans b (max a b) (k + d) (le_max_right a b) h)
      rw [Formula.substWithDepth_imp F language A B d,
        Formula.substWithDepth_imp G language A B d]
      exact eq_congr₂ Formula.imp hLeft hRight
    · intro A B d hA hB h
      rw [Formula.bound_conj language] at h
      let a := Formula.bound language A
      let b := Formula.bound language B
      have hLeft := hA d (le_refl d) (le_trans a (max a b) (k + d) (le_max_left a b) h)
      have hRight := hB d (le_refl d) (le_trans b (max a b) (k + d) (le_max_right a b) h)
      rw [Formula.substWithDepth_conj F language A B d,
        Formula.substWithDepth_conj G language A B d]
      exact eq_congr₂ Formula.conj hLeft hRight
    · intro A B d hA hB h
      rw [Formula.bound_disj language] at h
      let a := Formula.bound language A
      let b := Formula.bound language B
      have hLeft := hA d (le_refl d) (le_trans a (max a b) (k + d) (le_max_left a b) h)
      have hRight := hB d (le_refl d) (le_trans b (max a b) (k + d) (le_max_right a b) h)
      rw [Formula.substWithDepth_disj F language A B d,
        Formula.substWithDepth_disj G language A B d]
      exact eq_congr₂ Formula.disj hLeft hRight
    · intro A d hA h
      rw [Formula.bound_all language] at h
      have hb : Formula.bound language A ≤ k + S d := by
        rw [add_succ]
        rcases zero_or_succ_pred (Formula.bound language A) with hz | hs
        · rw [hz]
          exact zero_le _
        · rw [hs]
          exact and_right (succ_le_succ _ _) h
      rw [Formula.substWithDepth_all F language A d, Formula.substWithDepth_all G language A d]
      exact eq_congr Formula.all (hA (S d) (le_refl (S d)) hb)
    · intro A d hA h
      rw [Formula.bound_ex language] at h
      have hb : Formula.bound language A ≤ k + S d := by
        rw [add_succ]
        rcases zero_or_succ_pred (Formula.bound language A) with hz | hs
        · rw [hz]
          exact zero_le _
        · rw [hs]
          exact and_right (succ_le_succ _ _) h
      rw [Formula.substWithDepth_ex F language A d, Formula.substWithDepth_ex G language A d]
      exact eq_congr Formula.ex (hA (S d) (le_refl (S d)) hb)
  intro A h
  have hk : Formula.bound language A ≤ k + 0 := h
  exact formulaAgree A 0 hk

/-- Any substitution that leaves position `0` unchanged fixes a formula with free-variable bound
at most `1`. -/
theorem subst_eq_self_of_bound_le_one (f : Nat → Nat) : ∀ A,
    f 0 = Term.var language 0 → Formula.bound language A ≤ 1 →
    Formula.subst f language A = A := by
  intro A hf hA
  have agree : ∀ i, i < 1 → f i = Term.var language i := by
    intro i hi
    have hz := le_zero i (and_left (lt_succ i 0) hi)
    rw [hz]
    exact hf
  exact eq_trans (subst_agree_below f (Term.var language) 1 agree A hA)
    (Formula.subst_id language A)

end SetTheory

end

end FOL
