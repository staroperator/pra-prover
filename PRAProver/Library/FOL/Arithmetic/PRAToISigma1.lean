module

public import PRAProver.Library.FOL.Arithmetic.Representation.Theorems
public import PRAProver.Library.FOL.PRA.Numeral

/-!
# Translating first-order PRA into IΣ₁

The language of arithmetic has no function symbols for Cantor pairing or for evaluating
arbitrary primitive-recursive programs. The translation describes their outputs by formulas.

- `PRA.termGraph t` uses `Arithmetic.rep` and `Arithmetic.pair` to construct a Σ₁ formula for
  the value of `t`. IΣ₁ proves that this value exists and is unique.
- `PRA.toArithmetic A` translates each equation into the assertion that the two term graphs
  share an output. It preserves connectives, quantifiers, and free variable indices.
- `PRA.proofToISigma₁ p` replaces each axiom in a PRA proof with an IΣ₁ proof of its translation.
  The translation of a quantifier-free formula is Δ₁, so Σ₁ induction suffices for the
  induction axioms of PRA.
- `PRA.provable_toArithmetic` shows that if PRA proves `A`, then IΣ₁ proves `toArithmetic A`.
  The formula `A` may have free variables.
-/

namespace FOL

pra

/-! ## Arithmetic formulas for term values

A unary formula `p : formula of 1` represents the value of a term at variable `0`, with any
surrounding free variables shifted up by one as parameters.

- `Arithmetic.eqTerm t` is the graph `y = t` of an arithmetic term `t`, shifting variables in `t`
  up by one past `y`.
- `Arithmetic.evalValue e p` applies `Arithmetic.rep e` to an output of `p`.
- `Arithmetic.pairValue p q` combines outputs of `p` and `q` with `Arithmetic.pair`.
- `Arithmetic.sameValue p q`, `Arithmetic.distinctValues p q`, `Arithmetic.uniqueValue p`, and
  `Arithmetic.graphEquiv p q` express sharing an output, having distinct outputs, having a unique
  output, and pointwise equivalence of two graphs.

IΣ₁ proves that `eqTerm t` has exactly one output and that `evalValue` and `pairValue` preserve
this property. For two such Σ₁ graphs, `ISigma₁.delta₁By_sameValue` shows that sharing an
output is Δ₁ by proving `sameValue p q` equivalent to `¬ distinctValues p q`.
-/

namespace Arithmetic

fol_def eqTerm over Arithmetic (t : term) : formula of 1 := fun y => y = t

fol_def evalValue over Arithmetic (e : Nat) (p : formula of 1) : formula of 1 :=
  fun y => ∃ x, p(x) ∧ (Arithmetic.rep e)(x, y)

fol_def pairValue over Arithmetic (p q : formula of 1) : formula of 1 :=
  fun z => ∃ x y, p(x) ∧ q(y) ∧ Arithmetic.pair z x y

fol_def sameValue over Arithmetic (p q : formula of 1) : formula := ∃ y, p(y) ∧ q(y)

fol_def distinctValues over Arithmetic (p q : formula of 1) : formula :=
  ∃ x y, p(x) ∧ q(y) ∧ x ≠ y

fol_def uniqueValue over Arithmetic (p : formula of 1) : formula :=
  ∃ x, p(x) ∧ ∀ y, p(y) → y = x

fol_def graphEquiv over Arithmetic (p q : formula of 1) : formula :=
  ∀ y, p(y) ↔ q(y)

end Arithmetic

namespace ISigma₁

open Arithmetic

/-! ### Existence and uniqueness -/

fol_theorem uniqueValue_eqTerm (t : Nat) : ISigma₁ ⊢ uniqueValue ${eqTerm t} := by
  pexists ${t}
  pconstructor
  · prefl
  · pintro y h
    pexact h

fol_theorem uniqueValue_evalValue (e : Nat) (p : formula of 1) : ISigma₁ ⊢
    uniqueValue p → uniqueValue ${evalValue e p} := by
  have ht := rep_total e
  have hu := rep_unique e
  pintro ⟨x, hx, h⟩
  pcases ht(x) with ⟨y, hy⟩
  pexists y
  pconstructor
  · pexact ⟨x, hx, hy⟩
  · pintro z ⟨w, hw, hwz⟩
    prw [h(w)[hw]] at hwz
    pexact hu(x, z, y)[hwz, hy]

fol_theorem uniqueValue_pairValue (p q : formula of 1) : ISigma₁ ⊢
    uniqueValue p → uniqueValue q → uniqueValue ${pairValue p q} := by
  pintro ⟨x, hx, h⟩ ⟨y, hy, g⟩
  pcases pair_total(x, y) with ⟨z, hz⟩
  pexists z
  pconstructor
  · pexact ⟨x, y, hx, hy, hz⟩
  · pintro w ⟨a, b, ha, hb, hw⟩
    prw [h(a)[ha], g(b)[hb]] at hw
    pexact pair_unique(x, y, w, z)[hw, hz]

extract_witness uniqueValue_eqTerm uniqueValue_evalValue uniqueValue_pairValue

fol_theorem instantiate_of_uniqueValue (p A : formula of 1) (B : formula) : ISigma₁ ⊢
    uniqueValue p → (∀ x, (∀ y, p(y) ↔ y = x) → (B ↔ A(x))) → (∀ x, A(x)) → B := by
  pintro ⟨x, hx, hu⟩ h ha
  phave e : ∀ y, p(y) ↔ y = x
  · pintro y
    pconstructor
    · pexact hu(y)
    · pintro hy
      prw [hy]
      pexact hx
  pexact and_right[h(x)[e], ha(x)]

/-! ### Equivalence of graphs -/

fol_theorem evalValue_congr (e : Nat) (G : formula) (p q : formula of 1) : ISigma₁ ⊢
    (G → graphEquiv p q) → G → graphEquiv ${evalValue e p} ${evalValue e q} := by
  pintro h g y
  pconstructor
  · pintro ⟨x, hx, hy⟩
    pexact ⟨x, and_left[h[g](x), hx], hy⟩
  · pintro ⟨x, hx, hy⟩
    pexact ⟨x, and_right[h[g](x), hx], hy⟩

fol_theorem pairValue_congr (G : formula) (p q r s : formula of 1) : ISigma₁ ⊢
    (G → graphEquiv p r) → (G → graphEquiv q s) → G →
    graphEquiv ${pairValue p q} ${pairValue r s} := by
  pintro h k g z
  pconstructor
  · pintro ⟨x, y, hx, hy, hz⟩
    pexact ⟨x, y, and_left[h[g](x), hx], and_left[k[g](y), hy], hz⟩
  · pintro ⟨x, y, hx, hy, hz⟩
    pexact ⟨x, y, and_right[h[g](x), hx], and_right[k[g](y), hy], hz⟩

fol_theorem sameValue_congr (G : formula) (p q r s : formula of 1) : ISigma₁ ⊢
    (G → graphEquiv p r) → (G → graphEquiv q s) → G → (sameValue p q ↔ sameValue r s) := by
  pintro h k g
  pconstructor
  · pintro ⟨x, hx, hy⟩
    pexact ⟨x, and_left[h[g](x), hx], and_left[k[g](x), hy]⟩
  · pintro ⟨x, hx, hy⟩
    pexact ⟨x, and_right[h[g](x), hx], and_right[k[g](x), hy]⟩

fol_theorem graphEquiv_refl (G : formula) (p : formula of 1) : ISigma₁ ⊢
    G → graphEquiv p p := by
  pintro g y
  pconstructor
  all_goals (pintro h; pexact h)

extract_witness graphEquiv_refl evalValue_congr pairValue_congr sameValue_congr

fol_theorem graphEquiv_succ_of_graphEquiv (p : formula of 1) (t : term) : ISigma₁ ⊢
    graphEquiv p ${eqTerm t} →
    graphEquiv ${evalValue Primrec.Code.succ p}
      ${eqTerm (fol_term[Arithmetic | succ(${t})])} := by
  rw [evalValue, rep_succ]
  pintro h y
  pconstructor
  · pintro ⟨a, ha, hy⟩
    prw [and_left[h(a), ha]] at hy
    pexact hy
  · pintro hy
    pexact ⟨t, and_right[h(t), rfl], hy⟩

fol_theorem graphEquiv_succ_eqTerm (x : term) : ISigma₁ ⊢
    graphEquiv ${evalValue Primrec.Code.succ (eqTerm x)}
      ${eqTerm (fol_term[Arithmetic | succ(${x})])} := by
  papply graphEquiv_succ_of_graphEquiv (eqTerm x) x
  pintro y
  pconstructor
  all_goals (pintro h; pexact h)

/-! ### Equality of values -/

fol_theorem sameValue_evalValue (e : Nat) (p q : formula of 1) : ISigma₁ ⊢
    sameValue p q → sameValue ${evalValue e p} ${evalValue e q} := by
  pintro ⟨x, hp, hq⟩
  pcases (rep_total e)(x) with ⟨y, hy⟩
  pexact ⟨y, ⟨x, hp, hy⟩, x, hq, hy⟩

fol_theorem sameValue_pairValue (p q r s : formula of 1) : ISigma₁ ⊢
    sameValue p r → sameValue q s → sameValue ${pairValue p q} ${pairValue r s} := by
  pintro ⟨x, hp, hr⟩ ⟨y, hq, hs⟩
  pcases pair_total(x, y) with ⟨z, hz⟩
  pexact ⟨z, ⟨x, y, hp, hq, hz⟩, x, y, hr, hs, hz⟩

extract_witness sameValue_evalValue sameValue_pairValue

fol_theorem iffBoth_sameValue (p q : formula of 1) : ISigma₁ ⊢
    uniqueValue p → uniqueValue q →
      iffBoth (sameValue p q) (sameValue p q) (¬ distinctValues p q) := by
  pintro ⟨x, hx, hu⟩ ⟨y, hy, hv⟩
  pconstructor
  · pconstructor
    all_goals (pintro h; pexact h)
  · pconstructor
    · pintro ⟨z, hz, hw⟩ ⟨a, b, ha, hb, hn⟩
      papply hn
      prw [hu(a)[ha], hv(b)[hb], ← hu(z)[hz], ← hv(z)[hw]]
    · pintro h
      phave e : x = y
      · pcontradiction
        pintro hn
        pexact h[⟨x, y, hx, hy, hn⟩]
      prw [e] at hx
      pexact ⟨y, hx, hy⟩

/-- If `p` and `q` are Σ₁ unary formulas that IΣ₁ proves to have unique values, then
`sameValue p q` is Δ₁ in IΣ₁, with `sameValue p q` as its Σ₁ form and `¬ distinctValues p q` as
its Π₁ form. -/
theorem delta₁By_sameValue (p q : Nat) : isSigma₁ p = 1 → isSigma₁ q = 1 →
    (ISigma₁ ⊢ uniqueValue ${p}) → (ISigma₁ ⊢ uniqueValue ${q}) →
    ∃ w, Delta₁By (sameValue p q) w := by
  intro hp hq hu hv
  have h : isSigma₁ (distinctValues p q) = 1 := by classify_sigma₁
  apply exists_delta₁By _ (sameValue p q) (Formula.neg (distinctValues p q))
  · classify_sigma₁
  · rw [Formula.neg, hasHierarchy_imp, hasHierarchy_falsum]
    exact band_eq_one_of_eq_one _ _ h rfl
  · pexact (iffBoth_sameValue ${p} ${q})[hu, hv]

end ISigma₁

namespace PRA

open Formula Arithmetic

/-! ## Arithmetic graphs of PRA terms

`PRA.termGraph` maps each PRA term code to its Σ₁ value graph in `Arithmetic.language`, and
`PRA.uniqueValue_termGraph` proves in IΣ₁ that every PRA term has a unique value.
-/

def appGraph : Nat → Nat → Nat := fun j args =>
  ite j (ite (pred j) (evalValue (pred (pred j)) args)
    (pairValue (unpairLeft args) (unpairRight args))) (evalValue Primrec.Code.succ args)

/-- `termGraph t` is the unary arithmetic formula defining the value of the PRA term code `t`.
Variable `0` is the output, and each free variable `i` of `t` becomes variable `i + 1`. -/
def termGraph : Nat → Nat :=
  Term.rec (fun i => eqTerm (Term.var Arithmetic.language i))
    (fun _ => eqTerm (fol_term[Arithmetic | 0])) appGraph language

theorem termGraph_zero : termGraph (fol_term[PRA | 0]) = eqTerm (fol_term[Arithmetic | 0]) := by
  rw [termGraph, Term.rec_const _ _ _ language _ isConstant_zero]

theorem termGraph_var : ∀ i,
    termGraph (Term.var language i) = eqTerm (Term.var Arithmetic.language i) := by
  intro i
  rw [termGraph, Term.rec_var _ _ _]

theorem termGraph_succ : ∀ t,
    termGraph (fol_term[PRA | succ(${t})]) = evalValue Primrec.Code.succ (termGraph t) := by
  intro t
  rw [termGraph, Term.rec_app_one _ _ _ language _ _ isFunction_succ succ_arity]
  rfl

theorem termGraph_pair : ∀ t u,
    termGraph (fol_term[PRA | pair(${t}, ${u})]) = pairValue (termGraph t) (termGraph u) := by
  intro t u
  rw [termGraph, Term.rec_app_two _ _ _ language _ _ _ isFunction_pair pair_arity, appGraph,
    unpairLeft_pair, unpairRight_pair]
  rfl

theorem termGraph_eval : ∀ e t,
    termGraph (fol_term[PRA | (eval e)(${t})]) = evalValue e (termGraph t) := by
  intro e t
  rw [termGraph, Term.rec_app_one _ _ _ language _ _ (isFunction_eval e) (eval_arity e),
    appGraph, eval_eq_succ_succ e]
  rfl

theorem isSigma₁_termGraph : ∀ t, Arithmetic.isSigma₁ (termGraph t) = 1 := by
  intro t
  induction t using term_induction_of_bool _ (by decide)
  · rw [termGraph_zero]
    classify_sigma₁
  · intro i
    rw [termGraph_var]
    classify_sigma₁
  · intro x h
    have hs := Arithmetic.isSigma₁_rep Primrec.Code.succ
    rw [termGraph_succ]
    classify_sigma₁
  · intro x y h g
    rw [termGraph_pair]
    classify_sigma₁
  · intro e x h
    have he := Arithmetic.isSigma₁_rep e
    rw [termGraph_eval]
    classify_sigma₁

/-- IΣ₁ proves that each PRA term has exactly one value for every assignment to its variables. -/
theorem uniqueValue_termGraph (t : Nat) : ISigma₁ ⊢ uniqueValue ${termGraph t} := by
  sigma_induction t using foldTerm_induction _ (by decide)
  · rw [termGraph_zero]
    exact ISigma₁.uniqueValue_eqTerm (fol_term[Arithmetic | 0])
  · intro i
    rw [termGraph_var]
    exact ISigma₁.uniqueValue_eqTerm (Term.var Arithmetic.language i)
  · intro x a ha
    rw [termGraph_succ]
    exact Provable.mp Arithmetic.language ISigma₁.isAxiomOf (uniqueValue (termGraph x)) _
      (ISigma₁.uniqueValue_evalValue Primrec.Code.succ (termGraph x)) ⟨a, ha⟩
  · intro x y a b ha hb
    rw [termGraph_pair]
    exact Provable.mp Arithmetic.language ISigma₁.isAxiomOf (uniqueValue (termGraph y)) _
      (Provable.mp Arithmetic.language ISigma₁.isAxiomOf (uniqueValue (termGraph x)) _
        (ISigma₁.uniqueValue_pairValue (termGraph x) (termGraph y)) ⟨a, ha⟩) ⟨b, hb⟩
  · intro e x a ha
    rw [termGraph_eval]
    exact Provable.mp Arithmetic.language ISigma₁.isAxiomOf (uniqueValue (termGraph x)) _
      (ISigma₁.uniqueValue_evalValue e (termGraph x)) ⟨a, ha⟩

theorem graphEquiv_termGraph_zero : ISigma₁ ⊢
    graphEquiv ${termGraph (fol_term[PRA | 0])} ${eqTerm (fol_term[Arithmetic | 0])} := by
  rw [termGraph_zero]
  pintro y
  pconstructor
  all_goals (pintro h; pexact h)

theorem graphEquiv_termGraph_num (n : Nat) :
    ISigma₁ ⊢ graphEquiv ${termGraph (num n)} ${eqTerm (Arithmetic.num n)} := by
  sigma_induction n with k ih
  · rw [num_zero, Arithmetic.num_zero]
    exact graphEquiv_termGraph_zero
  · rw [num_succ, Arithmetic.num_succ, termGraph_succ]
    pexact (ISigma₁.graphEquiv_succ_of_graphEquiv
      ${termGraph (num k)} ${Arithmetic.num k})[ih]

theorem sameValue_evalValue_num_iff (e n x : Nat) : ISigma₁ ⊢
    sameValue ${evalValue e (eqTerm x)} ${termGraph (num n)} ↔
    (Arithmetic.rep e)(${x}, ${Arithmetic.num n}) := by
  phave h := graphEquiv_termGraph_num n
  pconstructor
  · pintro ⟨y, ⟨a, ha, hy⟩, hp⟩
    prw [ha, and_left[h(y), hp]] at hy
    pexact hy
  · pintro hy
    pexact ⟨${Arithmetic.num n}, ⟨${x}, rfl, hy⟩, and_right[h(${Arithmetic.num n}), rfl]⟩

/-! ## Translating formulas -/

/-- `toArithmetic A` translates the PRA formula code `A` to `Arithmetic.language` by replacing each
equation `t = u` with `sameValue (termGraph t) (termGraph u)` and preserving `⊥`, `⊤`, propositional
connectives, quantifiers, and free-variable indices. -/
def toArithmetic : Nat → Nat :=
  Formula.rec (fun t u => sameValue (termGraph t) (termGraph u)) (fun _ _ => falsum)
    imp conj disj all ex language falsum verum

theorem toArithmetic_falsum : toArithmetic falsum = falsum := by
  rw [toArithmetic, rec_falsum _ _ _ _ _ _ _]

theorem toArithmetic_verum : toArithmetic verum = verum := by
  rw [toArithmetic, rec_verum _ _ _ _ _ _ _]

theorem toArithmetic_equal : ∀ t u, toArithmetic (equal language t u) =
    sameValue (termGraph t) (termGraph u) := by
  intro t u
  rw [toArithmetic, rec_equal _ _ _ _ _ _ _]

theorem toArithmetic_imp : ∀ A B,
    toArithmetic (imp A B) = imp (toArithmetic A) (toArithmetic B) := by
  intro A B
  rw [toArithmetic, rec_imp _ _ _ _ _ _ _]
  rfl

theorem toArithmetic_conj : ∀ A B,
    toArithmetic (conj A B) = conj (toArithmetic A) (toArithmetic B) := by
  intro A B
  rw [toArithmetic, rec_conj _ _ _ _ _ _ _]
  rfl

theorem toArithmetic_disj : ∀ A B,
    toArithmetic (disj A B) = disj (toArithmetic A) (toArithmetic B) := by
  intro A B
  rw [toArithmetic, rec_disj _ _ _ _ _ _ _]
  rfl

theorem toArithmetic_all : ∀ A, toArithmetic (all A) = all (toArithmetic A) := by
  intro A
  rw [toArithmetic, rec_all _ _ _ _ _ _ _]
  rfl

theorem toArithmetic_ex : ∀ A, toArithmetic (ex A) = ex (toArithmetic A) := by
  intro A
  rw [toArithmetic, rec_ex _ _ _ _ _ _ _]
  rfl

theorem toArithmetic_neg : ∀ A, toArithmetic (neg A) = neg (toArithmetic A) := by
  intro A
  rw [neg, toArithmetic_imp, toArithmetic_falsum]
  rfl

/-! ## Renaming free variables -/

theorem termGraph_rename (f g : Nat → Nat) :
    (∀ i, ∃ j, f i = Term.var language j ∧ g i = Term.var Arithmetic.language j) →
    ∀ t, termGraph (Term.subst f language t) =
      subst (liftSubst g Arithmetic.language 1) Arithmetic.language (termGraph t) := by
  intro vars t
  induction t using term_induction_of_bool _ (by decide)
  · rw [Term.subst_const f language _ isConstant_zero, termGraph_zero, eqTerm.subst g _,
      Term.subst_const g Arithmetic.language _ Arithmetic.isConstant_zero]
  · intro i
    rcases vars i with ⟨j, hj, hk⟩
    rw [Term.subst_var f, hj, termGraph_var, termGraph_var, eqTerm.subst g _, Term.subst_var g,
      hk]
  · intro x h
    rw [Term.subst_app_one f language _ _ isFunction_succ succ_arity, termGraph_succ,
      termGraph_succ, evalValue.subst g _ _, h]
  · intro x y h k
    rw [Term.subst_app_two f language _ _ _ isFunction_pair pair_arity, termGraph_pair,
      termGraph_pair, pairValue.subst g _ _, h, k]
  · intro e x h
    rw [Term.subst_app_one f language _ _ (isFunction_eval e) (eval_arity e), termGraph_eval,
      termGraph_eval, evalValue.subst g _ _, h]

theorem termGraph_shift : ∀ n t, termGraph (Term.shift language n t) =
    subst (liftSubst (shiftSubst Arithmetic.language n) Arithmetic.language 1)
      Arithmetic.language (termGraph t) := by
  intro n
  exact termGraph_rename (shiftSubst language n) (shiftSubst Arithmetic.language n)
    (fun i => ⟨i + n, rfl, rfl⟩)

theorem toArithmetic_shift : ∀ A, toArithmetic (shift language A) =
    shift Arithmetic.language (toArithmetic A) := by
  let f := liftSubst (shiftSubst language 1) language
  let g := liftSubst (shiftSubst Arithmetic.language 1) Arithmetic.language
  have h : ∀ A d, toArithmetic (substWithDepth f language A d) =
      substWithDepth g Arithmetic.language (toArithmetic A) d := by
    intro A d
    induction A d using inductionWithDepth_of_bool _ language (by decide)
    · intro k
      rw [substWithDepth_falsum f, toArithmetic_falsum, substWithDepth_falsum g]
    · intro k
      rw [substWithDepth_verum f, toArithmetic_verum, substWithDepth_verum g]
    · intro x y k
      have vars : ∀ i, ∃ j,
          f k i = Term.var language j ∧ g k i = Term.var Arithmetic.language j := by
        intro i
        by_cases hi : i < k
        · exact ⟨i, liftSubst_of_lt (shiftSubst language 1) language k i hi,
            liftSubst_of_lt (shiftSubst Arithmetic.language 1) Arithmetic.language k i hi⟩
        · have hki := le_of_not_lt k i hi
          exists i - k + 1 + k
          exact ⟨eq_trans (liftSubst_of_le (shiftSubst language 1) language k i hki)
            (Term.shift_var language k (i - k + 1)),
            eq_trans
              (liftSubst_of_le (shiftSubst Arithmetic.language 1) Arithmetic.language k i hki)
              (Term.shift_var Arithmetic.language k (i - k + 1))⟩
      rw [substWithDepth_equal f, toArithmetic_equal, toArithmetic_equal,
        substWithDepth_liftSubst (shiftSubst Arithmetic.language 1), sameValue.subst (g k) _ _,
        termGraph_rename (f k) (g k) vars, termGraph_rename (f k) (g k) vars]
    · exact fun j args k hj => false_elim (not_isRelation j hj)
    · intro B C k hb hc
      rw [substWithDepth_imp f, toArithmetic_imp, toArithmetic_imp, substWithDepth_imp g,
        hb k (le_refl k), hc k (le_refl k)]
    · intro B C k hb hc
      rw [substWithDepth_conj f, toArithmetic_conj, toArithmetic_conj, substWithDepth_conj g,
        hb k (le_refl k), hc k (le_refl k)]
    · intro B C k hb hc
      rw [substWithDepth_disj f, toArithmetic_disj, toArithmetic_disj, substWithDepth_disj g,
        hb k (le_refl k), hc k (le_refl k)]
    · intro B k hb
      rw [substWithDepth_all f, toArithmetic_all, toArithmetic_all, substWithDepth_all g,
        hb (S k) (le_refl _)]
    · intro B k hb
      rw [substWithDepth_ex f, toArithmetic_ex, toArithmetic_ex, substWithDepth_ex g,
        hb (S k) (le_refl _)]
  intro A
  rw [shift_eq_subst, shift_eq_subst]
  exact h A 0

open ISigma₁

/-! ## Substituting terms under binders

Suppose the arithmetic term `u` gives the value of the PRA term `t`. The proofs of
`PRA.termGraph_subst` and `PRA.toArithmetic_subst` relate substitution of `t` in PRA to
substitution of `u` in the translation. Under `d` binders, `PRA.shiftedGraphEquiv t u d`
shifts the free variables in this assumption by `d`.

For universal instantiation, `PRA.toArithmetic_instantiate` uses the unique output of
`termGraph t` to instantiate the translated universal quantifier.
-/

/-- `shiftedGraphEquiv t u d` states under `d` binders that the PRA term code `t` has the same
value as the arithmetic term code `u`. -/
def shiftedGraphEquiv (t u d : Nat) : Nat :=
  subst (shiftSubst Arithmetic.language d) Arithmetic.language
    (graphEquiv (termGraph t) (eqTerm u))

theorem shiftedGraphEquiv_succ : ∀ t u d, shiftedGraphEquiv t u (S d) =
    subst (shiftSubst Arithmetic.language 1) Arithmetic.language (shiftedGraphEquiv t u d) := by
  intro t u d
  rw [shiftedGraphEquiv, shiftedGraphEquiv,
    subst_comp (shiftSubst Arithmetic.language 1) (shiftSubst Arithmetic.language d)]
  exact eq_symm (subst_congr _ _ Arithmetic.language
    (Term.subst_shiftSubst_shiftSubst Arithmetic.language 1 d) _)

theorem termGraph_replaceAt (t u k d i : Nat) : ISigma₁ ⊢ ${shiftedGraphEquiv t u d} →
    graphEquiv ${termGraph (replaceAt language t k d i)}
      ${eqTerm (replaceAt Arithmetic.language u k d i)} := by
  let j := ite (ltb i d) i (pred (i - d) + k + d)
  exists ite (eqb i d)
    (Provable.imp_refl.witness Arithmetic.language ISigma₁.isAxiomOf (shiftedGraphEquiv t u d))
    (graphEquiv_refl.witness (shiftedGraphEquiv t u d) (eqTerm (Term.var Arithmetic.language j)))
  by_cases h : i = d
  · rw [h, eqb_self, ite_succ, replaceAt_self, replaceAt_self, termGraph_shift]
    have e : shiftedGraphEquiv t u d =
        graphEquiv (subst (liftSubst (shiftSubst Arithmetic.language d) Arithmetic.language 1)
          Arithmetic.language (termGraph t))
          (eqTerm (Term.shift Arithmetic.language d u)) := by
      rw [shiftedGraphEquiv, graphEquiv.subst _ _ _, eqTerm.subst _ _]
      rfl
    rw [← e]
    exact Provable.imp_refl.witness_correct Arithmetic.language ISigma₁.isAxiomOf _
  · rw [and_right (eqb_eq_zero i d) h, ite_zero, replaceAt_of_ne language t k d i h,
      replaceAt_of_ne Arithmetic.language u k d i h, termGraph_var]
    exact graphEquiv_refl.witness_correct _ _

theorem termGraph_subst (t u k d x : Nat) :
    (ISigma₁ ⊢ ${shiftedGraphEquiv t u d} →
      graphEquiv ${termGraph (Term.subst (replaceAt language t k d) language x)}
        ${subst (liftSubst (replaceAt Arithmetic.language u k d) Arithmetic.language 1)
          Arithmetic.language (termGraph x)}) := by
  let f := replaceAt language t k d
  let g := replaceAt Arithmetic.language u k d
  let G := shiftedGraphEquiv t u d
  let p := fun y => termGraph (Term.subst f language y)
  let q := fun y => subst (liftSubst g Arithmetic.language 1) Arithmetic.language (termGraph y)
  sigma_induction x using foldTerm_induction _ (by decide)
  · rw [Term.subst_const f language _ isConstant_zero, termGraph_zero, eqTerm.subst g _,
      Term.subst_const g Arithmetic.language _ Arithmetic.isConstant_zero]
    exact graphEquiv_refl G _
  · intro i
    rw [Term.subst_var f, termGraph_var, eqTerm.subst g _, Term.subst_var g]
    exact termGraph_replaceAt t u k d i
  · intro y a ha
    rw [Term.subst_app_one f language _ _ isFunction_succ succ_arity, termGraph_succ,
      termGraph_succ, evalValue.subst g _ _]
    exact Provable.mp Arithmetic.language ISigma₁.isAxiomOf (imp G (graphEquiv (p y) (q y))) _
      (evalValue_congr Primrec.Code.succ G (p y) (q y)) ⟨a, ha⟩
  · intro y z a b ha hb
    rw [Term.subst_app_two f language _ _ _ isFunction_pair pair_arity, termGraph_pair,
      termGraph_pair, pairValue.subst g _ _]
    exact Provable.mp Arithmetic.language ISigma₁.isAxiomOf (imp G (graphEquiv (p z) (q z))) _
      (Provable.mp Arithmetic.language ISigma₁.isAxiomOf (imp G (graphEquiv (p y) (q y))) _
        (pairValue_congr G (p y) (p z) (q y) (q z)) ⟨a, ha⟩) ⟨b, hb⟩
  · intro e y a ha
    rw [Term.subst_app_one f language _ _ (isFunction_eval e) (eval_arity e), termGraph_eval,
      termGraph_eval, evalValue.subst g _ _]
    exact Provable.mp Arithmetic.language ISigma₁.isAxiomOf (imp G (graphEquiv (p y) (q y))) _
      (evalValue_congr e G (p y) (q y)) ⟨a, ha⟩

extract_witness termGraph_subst

theorem toArithmetic_substWithDepth (t u k A d : Nat) :
    ISigma₁ ⊢ ${shiftedGraphEquiv t u d} →
      (${toArithmetic (substWithDepth (liftSubst (consSubst t (shiftSubst language k)) language)
          language A d)} ↔
       ${substWithDepth (liftSubst (consSubst u (shiftSubst Arithmetic.language k))
          Arithmetic.language) Arithmetic.language (toArithmetic A) d}) := by
  let f := liftSubst (consSubst t (shiftSubst language k)) language
  let g := liftSubst (consSubst u (shiftSubst Arithmetic.language k)) Arithmetic.language
  let p := fun B n => toArithmetic (substWithDepth f language B n)
  let q := fun B n => substWithDepth g Arithmetic.language (toArithmetic B) n
  let G := fun n => shiftedGraphEquiv t u n
  let L := Arithmetic.language
  sigma_induction A d using foldFormula_induction _ (by decide)
  · intro n
    rw [substWithDepth_falsum f, toArithmetic_falsum, substWithDepth_falsum g]
    exact Provable.iff_refl_under L ISigma₁.isAxiomOf (G n) falsum
  · intro n
    rw [substWithDepth_verum f, toArithmetic_verum, substWithDepth_verum g]
    exact Provable.iff_refl_under L ISigma₁.isAxiomOf (G n) verum
  · intro x y n
    rw [substWithDepth_equal f, toArithmetic_equal, toArithmetic_equal,
      substWithDepth_liftSubst (consSubst u (shiftSubst L k)), sameValue.subst (g n) _ _]
    let a := fun z => termGraph (Term.subst (f n) language z)
    let b := fun z => subst (liftSubst (g n) L 1) L (termGraph z)
    exact Provable.mp L ISigma₁.isAxiomOf (imp (G n) (graphEquiv (a y) (b y))) _
      (Provable.mp L ISigma₁.isAxiomOf (imp (G n) (graphEquiv (a x) (b x))) _
        (sameValue_congr (G n) (a x) (a y) (b x) (b y)) (termGraph_subst t u k n x))
      (termGraph_subst t u k n y)
  · intro B C n a b ha hb
    rw [substWithDepth_imp f, toArithmetic_imp, toArithmetic_imp, substWithDepth_imp g]
    exact Provable.mp L ISigma₁.isAxiomOf _ _
      (Provable.mp L ISigma₁.isAxiomOf _ _
        (Provable.imp_congr_under L ISigma₁.isAxiomOf (G n) (p B n) (p C n) (q B n) (q C n))
        ⟨a, ha⟩) ⟨b, hb⟩
  · intro B C n a b ha hb
    rw [substWithDepth_conj f, toArithmetic_conj, toArithmetic_conj, substWithDepth_conj g]
    exact Provable.mp L ISigma₁.isAxiomOf _ _
      (Provable.mp L ISigma₁.isAxiomOf _ _
        (Provable.conj_congr_under L ISigma₁.isAxiomOf (G n) (p B n) (p C n) (q B n) (q C n))
        ⟨a, ha⟩) ⟨b, hb⟩
  · intro B C n a b ha hb
    rw [substWithDepth_disj f, toArithmetic_disj, toArithmetic_disj, substWithDepth_disj g]
    exact Provable.mp L ISigma₁.isAxiomOf _ _
      (Provable.mp L ISigma₁.isAxiomOf _ _
        (Provable.disj_congr_under L ISigma₁.isAxiomOf (G n) (p B n) (p C n) (q B n) (q C n))
        ⟨a, ha⟩) ⟨b, hb⟩
  · intro B n a ha
    rw [substWithDepth_all f, toArithmetic_all, toArithmetic_all, substWithDepth_all g]
    rw [shiftedGraphEquiv_succ t u n] at ha
    exact Provable.mp L ISigma₁.isAxiomOf _ _
      (Provable.all_congr_under L ISigma₁.isAxiomOf (G n) (p B (S n)) (q B (S n)))
      (Provable.gen L ISigma₁.isAxiomOf _ ⟨a, ha⟩)
  · intro B n a ha
    rw [substWithDepth_ex f, toArithmetic_ex, toArithmetic_ex, substWithDepth_ex g]
    rw [shiftedGraphEquiv_succ t u n] at ha
    exact Provable.mp L ISigma₁.isAxiomOf _ _
      (Provable.ex_congr_under L ISigma₁.isAxiomOf (G n) (p B (S n)) (q B (S n)))
      (Provable.gen L ISigma₁.isAxiomOf _ ⟨a, ha⟩)

/-- If `termGraph t` and `eqTerm u` are equivalent, translating after substituting `t` in `A`
gives a formula equivalent in IΣ₁ to substituting `u` in `toArithmetic A`. Both substitutions
replace free variable `0` and send free variable `i + 1` to `i + k`. -/
theorem toArithmetic_subst (t u k A : Nat) :
    ISigma₁ ⊢ graphEquiv ${termGraph t} ${eqTerm u} →
      (${toArithmetic (subst (consSubst t (shiftSubst language k)) language A)} ↔
       ${subst (consSubst u (shiftSubst Arithmetic.language k))
         Arithmetic.language (toArithmetic A)}) := by
  have h := toArithmetic_substWithDepth t u k A 0
  rw [shiftedGraphEquiv, subst_shiftSubst_zero] at h
  exact h

/-- IΣ₁ proves the translation of every PRA universal instantiation axiom `(∀ A) → A[t]`. -/
theorem toArithmetic_instantiate (A t : Nat) :
    ISigma₁ ⊢ ${all (toArithmetic A)} → ${toArithmetic (instantiate language A t)} := by
  let L := Arithmetic.language
  have h := toArithmetic_subst (Term.shift language 1 t) (Term.var L 0) 1 A
  have e := subst_congr (consSubst (Term.var L 0) (shiftSubst L 1)) (shiftSubst L 0)
    L (consSubst_shiftSubst L 0) (toArithmetic A)
  rw [subst_shiftSubst_zero] at e
  rw [e, termGraph_shift, ← shift_instantiate, toArithmetic_shift] at h
  have g := Provable.gen L ISigma₁.isAxiomOf _ h
  have v := uniqueValue_termGraph t
  pexact (instantiate_of_uniqueValue ${termGraph t} ${toArithmetic A}
    ${toArithmetic (instantiate language A t)})[v, g]

/-! ## Quantifier-free induction

`PRA.delta₁By_toArithmetic_of_isQuantifierFree` constructs a `Delta₁By` witness for the translation
of any quantifier-free PRA formula from `ISigma₁.delta₁By_sameValue` on equations and the
propositional closure rules for Δ₁ formulas. `PRA.toArithmetic_induction` applies
`ISigma₁.sigma₁_induction` to the Σ₁ component of that witness and uses `PRA.toArithmetic_subst` on
`0` and `succ(#0)` to rewrite the base and step back to the translated PRA instances.
-/

theorem delta₁By_toArithmetic_of_isQuantifierFree (A : Nat) :
    isQuantifierFree language A = 1 → ∃ w, Delta₁By (toArithmetic A) w := by
  have h : ∀ B d, ∃ w, ¬ isQuantifierFree language B = 0 → Delta₁By (toArithmetic B) w := by
    intro B d
    sigma_induction B d using foldFormula_induction _ (by decide)
    · intro n
      rw [toArithmetic_falsum]
      have f := exists_delta₁By falsum falsum falsum (Arithmetic.hasHierarchy_falsum 1)
        (Arithmetic.hasHierarchy_falsum 2) (iffBoth_refl falsum)
      rcases f with ⟨w, hw⟩
      exact ⟨w, fun _ => hw⟩
    · intro n
      rw [toArithmetic_verum]
      have f := exists_delta₁By verum verum verum (Arithmetic.hasHierarchy_verum 1)
        (Arithmetic.hasHierarchy_verum 2) (iffBoth_refl verum)
      rcases f with ⟨w, hw⟩
      exact ⟨w, fun _ => hw⟩
    · intro t u n
      rw [toArithmetic_equal]
      rcases delta₁By_sameValue (termGraph t) (termGraph u)
        (isSigma₁_termGraph t) (isSigma₁_termGraph u) (uniqueValue_termGraph t)
        (uniqueValue_termGraph u) with ⟨w, hw⟩
      exact ⟨w, fun _ => hw⟩
    · intro X Y n a b ha hb
      rw [toArithmetic_imp, isQuantifierFree_imp]
      exists delta₁By_imp.witness (toArithmetic X) (toArithmetic Y) a b
      intro hxy
      have both := and_left (band_eq_one _ _) (and_right (bool_eq_one _ (band_bool _ _)) hxy)
      exact delta₁By_imp.witness_correct (toArithmetic X) (toArithmetic Y) a b
        (ha (and_left both)) (hb (and_right both))
    · intro X Y n a b ha hb
      rw [toArithmetic_conj, isQuantifierFree_conj]
      exists delta₁By_conj.witness (toArithmetic X) (toArithmetic Y) a b
      intro hxy
      have both := and_left (band_eq_one _ _) (and_right (bool_eq_one _ (band_bool _ _)) hxy)
      exact delta₁By_conj.witness_correct (toArithmetic X) (toArithmetic Y) a b
        (ha (and_left both)) (hb (and_right both))
    · intro X Y n a b ha hb
      rw [toArithmetic_disj, isQuantifierFree_disj]
      exists delta₁By_disj.witness (toArithmetic X) (toArithmetic Y) a b
      intro hxy
      have both := and_left (band_eq_one _ _) (and_right (bool_eq_one _ (band_bool _ _)) hxy)
      exact delta₁By_disj.witness_correct (toArithmetic X) (toArithmetic Y) a b
        (ha (and_left both)) (hb (and_right both))
    · intro X n a ha
      exact ⟨0, fun hn => false_elim (hn (isQuantifierFree_all language X))⟩
    · intro X n a ha
      exact ⟨0, fun hn => false_elim (hn (isQuantifierFree_ex language X))⟩
  intro hA
  rcases h A 0 with ⟨w, hw⟩
  exact ⟨w, hw (fun hz => zero_ne_succ 0 (eq_trans (eq_symm hz) hA))⟩

theorem toArithmetic_induction (A : Nat) : isQuantifierFree language A = 1 →
    (ISigma₁ ⊢ ${toArithmetic (PRA.induction.formula A)}) := by
  intro h
  rcases delta₁By_toArithmetic_of_isQuantifierFree A h with ⟨w, hw⟩
  let p := unpairLeft w
  have ind := ISigma₁.sigma₁_induction p (and_left hw)
  have both := iffBoth_of_delta₁By (toArithmetic A) w hw
  have eqv : ISigma₁ ⊢ ${toArithmetic A} ↔ ${p} := by pexact and_left[both]
  let z := fol_term[PRA | 0]
  let s := fol_term[PRA | succ(#0)]
  let b := toArithmetic (subst (consSubst z (shiftSubst language 0)) language A)
  let c := toArithmetic (subst (consSubst s (shiftSubst language 1)) language A)
  have base := toArithmetic_subst z (fol_term[Arithmetic | 0]) 0 A
  have step := toArithmetic_subst s (fol_term[Arithmetic | succ(#0)]) 1 A
  let L := Arithmetic.language
  have zero := Provable.mp L ISigma₁.isAxiomOf _ _ base graphEquiv_termGraph_zero
  rw [termGraph_succ, termGraph_var] at step
  have succ := Provable.mp L ISigma₁.isAxiomOf _ _ step
    (graphEquiv_succ_eqTerm (Term.var L 0))
  have he := Provable.gen L ISigma₁.isAxiomOf _ eqv
  have hs := Provable.gen L ISigma₁.isAxiomOf _ succ
  rw [PRA.induction.formula, toArithmetic_imp, toArithmetic_imp, toArithmetic_all, toArithmetic_imp,
    toArithmetic_all]
  pexact (induction_of_iff ${toArithmetic A} ${p} ${b} ${c})[ind, he, zero, hs]

extract_witness toArithmetic_induction toArithmetic_instantiate

/-! ## Translating theory axioms

Each defining axiom of first-order PRA translates to a theorem of IΣ₁ using the totality and
constructor equations of `Arithmetic.rep` and `Arithmetic.pair`. For primitive recursion,
`ISigma₁.rep_rec_iff_of_pair` reduces `(rep (Primrec.Code.rec f g))(z, y)` on a paired input `z` to
`Arithmetic.betaRecGraph`, where the zero and successor introduction rules apply directly.
-/

theorem toArithmetic_succ_ne_zero : ISigma₁ ⊢ ${toArithmetic PRA.succ_ne_zero.formula} := by
  rw [PRA.succ_ne_zero.formula, toArithmetic_all, toArithmetic_imp, toArithmetic_falsum,
    toArithmetic_equal, termGraph_succ, termGraph_var, termGraph_zero, evalValue, rep_succ]
  pintro x ⟨y, ⟨a, ha, hy⟩, hz⟩
  papply ArithmeticBase.succ_ne_zero(a)
  prw [← hy, hz]

theorem toArithmetic_succ_injective : ISigma₁ ⊢ ${toArithmetic PRA.succ_injective.formula} := by
  rw [PRA.succ_injective.formula, toArithmetic_all, toArithmetic_all, toArithmetic_imp,
    toArithmetic_equal, toArithmetic_equal, termGraph_succ, termGraph_succ, termGraph_var,
    termGraph_var, evalValue, evalValue, rep_succ]
  pintro x y ⟨z, ⟨a, ha, h⟩, b, hb, g⟩
  pexists a
  pconstructor
  · pexact ha
  · phave e : a = b
    · papply ArithmeticBase.succ_injective(a, b)
      prw [← h, ← g]
    prw [e]
    pexact hb

theorem toArithmetic_pair_zero_zero : ISigma₁ ⊢ ${toArithmetic PRA.pair_zero_zero.formula} := by
  rw [PRA.pair_zero_zero.formula, toArithmetic_equal, termGraph_pair, termGraph_zero]
  have p := Q.pair_num 0 0
  have e : _root_.pair 0 0 = 0 := rfl
  rw [e, Arithmetic.num_zero] at p
  pexact ⟨0, ⟨0, 0, rfl, rfl, p⟩, rfl⟩

theorem toArithmetic_pair_zero_succ : ISigma₁ ⊢ ${toArithmetic PRA.pair_zero_succ.formula} := by
  rw [PRA.pair_zero_succ.formula, toArithmetic_all, toArithmetic_equal, termGraph_pair,
    termGraph_succ, termGraph_succ, termGraph_pair, termGraph_zero, termGraph_var, evalValue,
    evalValue, rep_succ]
  pintro y
  pcases pair_total(y, 0) with ⟨z, hz⟩
  pexact ⟨succ(z), ⟨0, succ(y), rfl, ⟨y, rfl, rfl⟩, pair_succ_right(z, y)[hz]⟩,
    z, ⟨y, 0, rfl, rfl, hz⟩, rfl⟩

theorem toArithmetic_pair_succ : ISigma₁ ⊢ ${toArithmetic PRA.pair_succ.formula} := by
  rw [PRA.pair_succ.formula, toArithmetic_all, toArithmetic_all, toArithmetic_equal, termGraph_pair,
    termGraph_succ, termGraph_succ, termGraph_pair, termGraph_succ, termGraph_var, termGraph_var,
    evalValue, evalValue, evalValue, rep_succ]
  pintro x y
  pcases pair_total(x, succ(y)) with ⟨z, hz⟩
  pexact ⟨succ(z), ⟨succ(x), y, ⟨x, rfl, rfl⟩, rfl, pair_succ_left(z, x, y)[hz]⟩,
    z, ⟨x, succ(y), rfl, ⟨y, rfl, rfl⟩, hz⟩, rfl⟩

theorem toArithmetic_pair_eval_left_right :
    ISigma₁ ⊢ ${toArithmetic PRA.pair_eval_left_right.formula} := by
  rw [PRA.pair_eval_left_right.formula, toArithmetic_all, toArithmetic_equal, termGraph_pair,
    termGraph_eval, termGraph_eval, termGraph_var, evalValue, evalValue, rep_left, rep_right]
  pintro z
  pcases pair_surjective(z) with ⟨x, y, h⟩
  pexact ⟨z, ⟨x, y, ⟨z, rfl, y, h⟩, ⟨z, rfl, x, h⟩, h⟩, rfl⟩

theorem toArithmetic_eval_zero : ISigma₁ ⊢ ${toArithmetic PRA.eval_zero.formula} := by
  rw [PRA.eval_zero.formula, toArithmetic_all, toArithmetic_equal, termGraph_eval, termGraph_var,
    termGraph_zero, evalValue, rep_zero]
  pintro x
  pexact ⟨0, ⟨x, rfl, rfl⟩, rfl⟩

theorem toArithmetic_eval_succ : ISigma₁ ⊢ ${toArithmetic PRA.eval_succ.formula} := by
  rw [PRA.eval_succ.formula, toArithmetic_all, toArithmetic_equal, termGraph_eval, termGraph_succ,
    termGraph_var, evalValue, rep_succ]
  pintro x
  pexact ⟨succ(x), ⟨x, rfl, rfl⟩, x, rfl, rfl⟩

theorem toArithmetic_eval_left : ISigma₁ ⊢ ${toArithmetic PRA.eval_left.formula} := by
  rw [PRA.eval_left.formula, toArithmetic_all, toArithmetic_all, toArithmetic_equal, termGraph_eval,
    termGraph_pair, termGraph_var, termGraph_var, evalValue, rep_left]
  pintro x y
  pcases pair_total(x, y) with ⟨z, h⟩
  pexact ⟨x, ⟨z, ⟨x, y, rfl, rfl, h⟩, y, h⟩, rfl⟩

theorem toArithmetic_eval_right : ISigma₁ ⊢ ${toArithmetic PRA.eval_right.formula} := by
  rw [PRA.eval_right.formula, toArithmetic_all, toArithmetic_all, toArithmetic_equal,
    termGraph_eval, termGraph_pair, termGraph_var, termGraph_var, evalValue, rep_right]
  pintro x y
  pcases pair_total(x, y) with ⟨z, h⟩
  pexact ⟨y, ⟨z, ⟨x, y, rfl, rfl, h⟩, x, h⟩, rfl⟩

theorem toArithmetic_eval_pair (f g : Nat) :
    ISigma₁ ⊢ ${toArithmetic (PRA.eval_pair.formula f g)} := by
  rw [PRA.eval_pair.formula, toArithmetic_all, toArithmetic_equal, termGraph_eval, termGraph_pair,
    termGraph_eval, termGraph_eval, termGraph_var, evalValue, rep_pair]
  have hf := rep_total f
  have hg := rep_total g
  pintro x
  pcases hf(x) with ⟨a, ha⟩
  pcases hg(x) with ⟨b, hb⟩
  pcases pair_total(a, b) with ⟨z, hz⟩
  pexact ⟨z, ⟨x, rfl, a, b, ha, hb, hz⟩, a, b, ⟨x, rfl, ha⟩, ⟨x, rfl, hb⟩, hz⟩

theorem toArithmetic_eval_comp (f g : Nat) :
    ISigma₁ ⊢ ${toArithmetic (PRA.eval_comp.formula f g)} := by
  rw [PRA.eval_comp.formula, toArithmetic_all, toArithmetic_equal, termGraph_eval, termGraph_eval,
    termGraph_eval, termGraph_var, evalValue, rep_comp]
  have hf := rep_total f
  have hg := rep_total g
  pintro x
  pcases hg(x) with ⟨a, ha⟩
  pcases hf(a) with ⟨z, hz⟩
  pexact ⟨z, ⟨x, rfl, a, ha, hz⟩, a, ⟨x, rfl, ha⟩, hz⟩

theorem toArithmetic_eval_rec_zero (f g : Nat) :
    ISigma₁ ⊢ ${toArithmetic (PRA.eval_rec_zero.formula f g)} := by
  rw [PRA.eval_rec_zero.formula, toArithmetic_all, toArithmetic_equal, termGraph_eval,
    termGraph_eval, termGraph_pair, termGraph_zero, termGraph_var]
  have hf := rep_total f
  have base := betaRecGraph_zero_intro (rep f) (recStepFormula (rep g))
  have rec := rep_rec_iff_of_pair f g
  pintro x
  pcases hf(x) with ⟨y, hy⟩
  pcases pair_total(x, 0) with ⟨z, hz⟩
  pexact ⟨y, ⟨z, ⟨x, 0, rfl, rfl, hz⟩,
    and_right[rec(x, 0, z, y)[hz], base(y, x)[hy]]⟩, x, rfl, hy⟩

theorem toArithmetic_eval_rec_succ (f g : Nat) :
    ISigma₁ ⊢ ${toArithmetic (PRA.eval_rec_succ.formula f g)} := by
  rw [PRA.eval_rec_succ.formula, toArithmetic_all, toArithmetic_all, toArithmetic_equal,
    termGraph_eval, termGraph_eval, termGraph_pair, termGraph_pair, termGraph_pair, termGraph_eval,
    termGraph_pair, termGraph_succ, termGraph_var, termGraph_var]
  repeat rw [evalValue]
  rw [rep_succ]
  have rec := rep_rec_iff_of_pair f g
  have hr := rep_total (Primrec.Code.rec f g)
  have hg := rep_total g
  have step := betaRecGraph_succ_intro (rep f) (recStepFormula (rep g))
  pintro x n
  pcases pair_total(x, n) with ⟨z, hz⟩
  pcases hr(z) with ⟨u, hu⟩
  phave h := and_left[rec(x, n, z, u)[hz], hu]
  pcases pair_total(n, u) with ⟨v, hv⟩
  pcases pair_total(x, v) with ⟨w, hw⟩
  pcases hg(w) with ⟨y, hy⟩
  pcases pair_total(x, succ(n)) with ⟨s, hs⟩
  pexists y
  pconstructor
  · pexact ⟨s, ⟨x, succ(n), rfl, ⟨n, rfl, rfl⟩, hs⟩,
      and_right[rec(x, succ(n), s, y)[hs], step(y, n, x)[⟨u, h, v, w, hv, hw, hy⟩]]⟩
  · pexact ⟨w, ⟨x, v, rfl, ⟨n, u, rfl, ⟨z, ⟨x, n, rfl, rfl, hz⟩, hu⟩, hv⟩, hw⟩, hy⟩

/-! ## Translating axiom instances

The rules for `PRA.ArithmeticProofIf` follow the tests in the two axiom checkers. For each
formula `A` and witness `w`, they construct a code that proves `toArithmetic A` in IΣ₁ if
the checker accepts `w`. This allows the proof translation to compute the code before using
the hypothesis that the axiom check succeeds.
-/

/-- `ArithmeticProofIf A b` asserts the existence of a code `p` that proves `toArithmetic A` in
IΣ₁ whenever `b = 1`. -/
def ArithmeticProofIf (A b : Nat) : Prop :=
  ∃ p, b = 1 → IsProofOf Arithmetic.language ISigma₁.isAxiomOf (toArithmetic A) p

theorem arithmeticProofIf_zero (A : Nat) : ArithmeticProofIf A 0 :=
  ⟨0, fun h => false_elim (zero_ne_succ 0 h)⟩

theorem arithmeticProofIf_eqb {A B : Nat} :
    (ISigma₁ ⊢ ${toArithmetic B}) → ArithmeticProofIf A (eqb A B) := by
  rintro ⟨p, hp⟩
  exists p
  intro h
  rw [and_left (eqb_eq_one _ _) h]
  exact hp

theorem arithmeticProofIf_band {A b c : Nat} :
    IsBool c → ArithmeticProofIf A c → ArithmeticProofIf A (band b c) := by
  rintro hc ⟨p, hp⟩
  exact ⟨p, fun h => hp (and_right (bool_eq_one c hc) (and_right (and_left (band_eq_one b c) h)))⟩

theorem arithmeticProofIf_bor {A b c : Nat} : IsBool b → IsBool c →
    ArithmeticProofIf A b → ArithmeticProofIf A c → ArithmeticProofIf A (bor b c) := by
  rintro hb hc ⟨p, hp⟩ ⟨q, hq⟩
  exists ite b p q
  intro h
  by_cases e : b = 0
  · rw [e, ite_zero]
    rcases and_left (bor_eq_one_of_bool _ _ hb hc) h with left | right
    · exact false_elim (zero_ne_succ 0 (eq_trans (eq_symm e) left))
    · exact hq right
  · rw [ite_of_ne_zero _ _ _ e]
    exact hp (and_right (bool_eq_one b hb) e)

theorem arithmeticProofIf_axiom {A b B c : Nat} : (ISigma₁ ⊢ ${toArithmetic B}) → IsBool c →
    ArithmeticProofIf A c → ArithmeticProofIf A (bor (band b (eqb A B)) c) :=
  fun h hc => arithmeticProofIf_bor (band_bool _ _) hc
    (arithmeticProofIf_band (eqb_bool _ _) (arithmeticProofIf_eqb h))

theorem arithmeticProofIf_induction {A B : Nat} :
    ArithmeticProofIf A (band (eqb A (PRA.induction.formula B))
      (eqb (Formula.isQuantifierFree language B) 1)) := by
  exists toArithmetic_induction.witness B
  intro h
  rw [eq_of_band_eqb_left _ _ _ h]
  exact toArithmetic_induction.witness_correct B (eq_of_band_eqb_right _ _ _ h)

theorem arithmeticProofIf_isAxiomOf (A w : Nat) : ArithmeticProofIf A (PRA.isAxiomOf A w) := by
  let f := unpairLeft (unpairRight w)
  let g := unpairRight (unpairRight w)
  rw [PRA.isAxiomOf]
  apply arithmeticProofIf_axiom toArithmetic_succ_ne_zero (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_succ_injective (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_pair_zero_zero (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_pair_zero_succ (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_pair_succ (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_pair_eval_left_right (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_eval_zero (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_eval_succ (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_eval_left (bor_bool _ _)
  apply arithmeticProofIf_axiom toArithmetic_eval_right (bor_bool _ _)
  apply arithmeticProofIf_axiom (toArithmetic_eval_pair f g) (bor_bool _ _)
  apply arithmeticProofIf_axiom (toArithmetic_eval_comp f g) (bor_bool _ _)
  apply arithmeticProofIf_axiom (toArithmetic_eval_rec_zero f g) (bor_bool _ _)
  apply arithmeticProofIf_axiom (toArithmetic_eval_rec_succ f g) (bor_bool _ _)
  exact arithmeticProofIf_bor (band_bool _ _) zero_bool
    (arithmeticProofIf_band (band_bool _ _) arithmeticProofIf_induction) (arithmeticProofIf_zero A)

extract_witness arithmeticProofIf_isAxiomOf

/-! ## Equality and logical axioms

Existence and uniqueness of term values give reflexivity, symmetry, and transitivity of
translated equality. The lemmas `ISigma₁.sameValue_evalValue` and `ISigma₁.sameValue_pairValue`
give congruence for the function symbols. PRA has no relation symbols.

The propositional axioms translate directly. The universal quantifier axioms use
`PRA.toArithmetic_instantiate` and `PRA.toArithmetic_shift`.
-/

theorem toArithmetic_reflexivity (t : Nat) :
    ISigma₁ ⊢ ${toArithmetic (equal language t t)} := by
  rw [toArithmetic_equal]
  pcases (uniqueValue_termGraph t) with ⟨x, h, _⟩
  pexact ⟨x, h, h⟩

theorem toArithmetic_symmetry (s t : Nat) :
    ISigma₁ ⊢ ${toArithmetic (imp (equal language s t) (equal language t s))} := by
  rw [toArithmetic_imp, toArithmetic_equal, toArithmetic_equal]
  pintro ⟨x, h, g⟩
  pexact ⟨x, g, h⟩

theorem toArithmetic_transitivity (s t u : Nat) :
    ISigma₁ ⊢ ${toArithmetic (imp (equal language s t)
      (imp (equal language t u) (equal language s u)))} := by
  rw [toArithmetic_imp, toArithmetic_imp, toArithmetic_equal, toArithmetic_equal,
    toArithmetic_equal]
  pcases (uniqueValue_termGraph t) with ⟨z, _, hu⟩
  pintro ⟨x, hx, h⟩ ⟨y, g, hy⟩
  prw [hu(x)[h]] at hx
  prw [hu(y)[g]] at hy
  pexact ⟨z, hx, hy⟩

theorem toArithmetic_functionCongruence (x y j : Nat) :
    ISigma₁ ⊢ ${toArithmetic (equalPremises language (Language.functionSymbolArity language j)
      x y (equal language (Term.app language j x) (Term.app language j y)))} := by
  let p := fun k => ite k
    (ite (pred k) (sameValue_evalValue.witness (pred (pred k)) (termGraph x) (termGraph y))
      (sameValue_pairValue.witness (termGraph (unpairLeft x)) (termGraph (unpairRight x))
        (termGraph (unpairLeft y)) (termGraph (unpairRight y))))
    (sameValue_evalValue.witness Primrec.Code.succ (termGraph x) (termGraph y))
  exists p j
  induction j using function_cases
  · rw [succ_arity, equalPremises_one, toArithmetic_imp, toArithmetic_equal,
      toArithmetic_equal, termGraph_succ, termGraph_succ]
    exact sameValue_evalValue.witness_correct Primrec.Code.succ (termGraph x) (termGraph y)
  · rw [pair_arity, ← pair_unpair x, ← pair_unpair y, equalPremises_two,
      toArithmetic_imp, toArithmetic_imp, toArithmetic_equal, toArithmetic_equal,
      toArithmetic_equal, termGraph_pair, termGraph_pair]
    rw [unpairLeft_pair, unpairRight_pair, unpairLeft_pair, unpairRight_pair]
    exact sameValue_pairValue.witness_correct (termGraph (unpairLeft x)) (termGraph (unpairRight x))
      (termGraph (unpairLeft y)) (termGraph (unpairRight y))
  · intro e
    rw [eval_arity, equalPremises_one, toArithmetic_imp, toArithmetic_equal,
      toArithmetic_equal, termGraph_eval, termGraph_eval]
    rw [eval_eq_succ_succ e]
    exact sameValue_evalValue.witness_correct e (termGraph x) (termGraph y)

theorem arithmeticProofIf_ite {A b c d : Nat} :
    ArithmeticProofIf A c → ArithmeticProofIf A d → ArithmeticProofIf A (ite b c d) := by
  rintro ⟨p, hp⟩ ⟨q, hq⟩
  exists ite b p q
  by_cases h : b = 0
  · rw [h, ite_zero, ite_zero]
    exact hq
  · rw [ite_of_ne_zero b c d h, ite_of_ne_zero b p q h]
    exact hp

theorem arithmeticProofIf_isLogicalAxiomOf (F w : Nat) :
    ArithmeticProofIf F (isLogicalAxiomOf language F w) := by
  let L := Arithmetic.language
  let args := unpairRight w
  let A := unpairLeft args
  let B := unpairRight args
  let C := unpairLeft B
  let D := unpairRight B
  rw [isLogicalAxiomOf]
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_verum]
    exact Provable.verum_intro L ISigma₁.isAxiomOf
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_imp]
    exact Provable.implication L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    repeat rw [toArithmetic_imp]
    exact Provable.implicationDistribution L ISigma₁.isAxiomOf
      (toArithmetic A) (toArithmetic C) (toArithmetic D)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_imp, toArithmetic_imp, toArithmetic_neg, toArithmetic_neg]
    exact Provable.contraposition L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_imp, toArithmetic_conj]
    exact Provable.conj_intro L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_conj]
    exact Provable.conj_left L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_conj]
    exact Provable.conj_right L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_disj]
    exact Provable.disj_intro_left L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_disj]
    exact Provable.disj_intro_right L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    repeat rw [toArithmetic_imp]
    rw [toArithmetic_disj]
    exact Provable.disj_elim L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic C) (toArithmetic D)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_all]
    exact toArithmetic_instantiate A B
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_all, toArithmetic_imp, toArithmetic_shift, toArithmetic_imp,
      toArithmetic_all]
    exact Provable.quantifierImplication L ISigma₁.isAxiomOf (toArithmetic A) (toArithmetic B)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_neg, toArithmetic_all, toArithmetic_neg, toArithmetic_ex]
    exact Provable.ex_of_neg_all_neg L ISigma₁.isAxiomOf (toArithmetic args)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    rw [toArithmetic_imp, toArithmetic_ex, toArithmetic_neg, toArithmetic_all, toArithmetic_neg]
    exact Provable.neg_all_neg_of_ex L ISigma₁.isAxiomOf (toArithmetic args)
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    exact toArithmetic_reflexivity args
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    exact toArithmetic_symmetry A B
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_eqb
    exact toArithmetic_transitivity A C D
  apply arithmeticProofIf_ite
  · apply arithmeticProofIf_band (eqb_bool _ _)
    exact arithmeticProofIf_eqb (toArithmetic_functionCongruence C D A)
  apply arithmeticProofIf_ite
  · exists 0
    intro h
    have valid := and_left (and_left (band_eq_one_of_bool _ _ (ltb_bool _ _) (eqb_bool _ _)) h)
    exact false_elim (not_isRelation A (and_left (ltb_eq_one _ _) valid))
  · exact arithmeticProofIf_zero F

extract_witness arithmeticProofIf_isLogicalAxiomOf

/-! ## Translating derivations -/

/-- `proofToISigma₁ p` translates a PRA Hilbert proof tree code `p` into an IΣ₁ proof tree code by
replacing logical and theory axiom leaves with the extracted IΣ₁ proof witnesses and rebuilding
modus ponens and generalization nodes with translated conclusion formulas. -/
def proofToISigma₁ : Nat → Nat :=
  Proof.rec (fun A w => arithmeticProofIf_isLogicalAxiomOf.witness A w)
    (fun A w => arithmeticProofIf_isAxiomOf.witness A w)
    (fun A _ _ p q => Proof.mp (toArithmetic A) p q)
    (fun _ p q => Proof.gen (toArithmetic (Proof.conclusion p)) q)

/-- Every valid PRA proof tree `p` translates under `proofToISigma₁` to a valid IΣ₁ proof tree of
`toArithmetic (Proof.conclusion p)`. -/
theorem isProofOf_proofToISigma₁ : ∀ p, isProof language isAxiomOf p = 1 →
    IsProofOf Arithmetic.language ISigma₁.isAxiomOf (toArithmetic (Proof.conclusion p))
      (proofToISigma₁ p) := by
  intro p
  induction p using strong_induction_of_bool _ (by decide)
  intro r ih valid
  rcases isProof_cases language isAxiomOf r valid with
    ⟨A, w, e, h⟩ | ⟨A, w, e, h⟩ | ⟨A, p, q, e, hp, hq, hc⟩ | ⟨p, e, hp⟩
  · rw [e, Proof.conclusion_axiom, proofToISigma₁, Proof.rec_axiom _ _ _ _]
    exact arithmeticProofIf_isLogicalAxiomOf.witness_correct A w h
  · rw [e, Proof.conclusion_hypothesis, proofToISigma₁, Proof.rec_hypothesis _ _ _ _]
    exact arithmeticProofIf_isAxiomOf.witness_correct A w h
  · have left := ih p (by rw [e]; exact Proof.left_lt_mp A p q) hp
    have right := ih q (by rw [e]; exact Proof.right_lt_mp A p q) hq
    rw [hc, toArithmetic_imp] at left
    rw [e, Proof.conclusion_mp, proofToISigma₁, Proof.rec_mp _ _ _ _]
    exact IsProofOf.mp Arithmetic.language ISigma₁.isAxiomOf _ _ _ _ left right
  · have h := ih p (by rw [e]; exact Proof.premise_lt_gen _ p) hp
    rw [e, Proof.conclusion_gen, toArithmetic_all, proofToISigma₁, Proof.rec_gen _ _ _ _]
    exact IsProofOf.gen Arithmetic.language ISigma₁.isAxiomOf _ _ h

/-- Every formula provable in first-order PRA has a translation provable in IΣ₁.
The formula may have free variables. -/
theorem provable_toArithmetic (A : Nat) : (PRA ⊢ ${A}) → (ISigma₁ ⊢ ${toArithmetic A}) := by
  rintro ⟨p, hp, hA⟩
  rw [← hA]
  exact ⟨proofToISigma₁ p, isProofOf_proofToISigma₁ p hp⟩

end PRA

end

end FOL
