module

public import PRAProver.Library.FOL.Common.Language
public import PRAProver.Library.Nat.Tuple

/-!
# First-order syntax

Terms and formulas are encoded in `Nat` such that there is a one-to-one correspondence between each
number and each term or formula.

Variables use de Bruijn indices. Index zero refers to the nearest binder, and larger indices refer
to outer binders. Terms and formulas can also refer to free variables.
-/

@[expose] public section

pra

namespace FOL

open Language

/-! ## Constructors

For terms, let `c = Language.constants L`, `p = Language.functionCount L`, and
`s = S (p + Language.functionFamilyCount L)`. The stride `k` is `s` when there are no constant
families and `s + 1` otherwise.

- `Term.const L j` is encoded as `j` for an ordinary constant `j < c`. For member `i` of constant
  family `b`, let `q = Language.constantFamilyCount L * i + b`. Its symbol index is `c + q`,
  and its term code is `c + (k * q + s)`.
- `Term.var L i` is encoded as `c + k * i`.
- `Term.app L j args` is encoded as `c + (k * args + S j)` for an ordinary function `j < p`.
  For `j = Language.functionFamilyMember L b i`, its code is `c + (k * pair i args + S (p + b))`.

For formulas, let `m = S (Language.relationCount L + Language.relationFamilyCount L)`.
Falsum and verum have codes 0 and 1. Every other formula has code `2 + 6 * payload + tag`.

- Tag 0 denotes an atom. Equality has payload `m * pair t u`. An ordinary relation has payload
  `m * args + S j`. A relation family uses `pair i args` in place of `args` and its signature
  entry in place of `j`.
- Tags 1, 2, and 3 denote implication, conjunction, and disjunction. Their payload is `pair A B`.
- Tags 4 and 5 denote universal and existential quantification. Their payload is the body code.

Here `t`, `u` are term codes, and `A`, `B` are formula codes. The tuple `args` contains one term
code per argument. One argument has its own code, and a longer
tuple pairs its first argument with the remaining tuple.
-/

namespace Term

/--
`Term.const L j` encodes constant symbol `j` in language code `L`,
for `Language.IsConstant L j`.
-/
def const : Nat → Nat → Nat := fun L j =>
  let c := constants L;
  let s := S (functionCount L + functionFamilyCount L);
  ite (ltb j c) j (c + (S s * (j - c) + s))

theorem const_of_lt : ∀ L j, j < constants L → const L j = j := by
  intro L j hj
  rw [const, and_right (ltb_eq_one j (constants L)) hj, ite_succ]

/--
`Term.var L i` encodes variable index `i` in language code `L`. Indices start at zero;
under `d` surrounding binders, `i < d` refers to one of those binders and `i - d` otherwise
identifies a position in the surrounding context. Indices count outward from the nearest binder.
-/
def var : Nat → Nat → Nat := fun L i =>
  constants L + S (functionCount L + functionFamilyCount L + isPos (constantFamilyCount L)) * i

/--
`Term.app L j args` encodes an application of function symbol `j` in language code `L`,
for `Language.IsFunction L j`. The tuple `args` contains `Language.functionSymbolArity L j`
term codes.
-/
def app : Nat → Nat → Nat → Nat := fun L j args =>
  let p := functionCount L;
  let f := functionFamilyCount L;
  let b := ite (ltb j p) j (p + ((j - p) % f));
  let k := (j - p) / f;
  let xs := ite (ltb b p) args (pair k args);
  constants L + (S (p + f + isPos (constantFamilyCount L)) * xs + S b)

end Term

namespace Formula

/-- `Formula.falsum` is the formula code for falsity (`0`). -/
def falsum : Nat := 0

/-- The formula code for truth (⊤). -/
def verum : Nat := 1

/--
`Formula.equal L t u` encodes the equality formula between term codes `t` and `u`
in language code `L`.
-/
def equal : Nat → Nat → Nat → Nat :=
  fun L t u => S (S (6 * (S (relationCount L + relationFamilyCount L) * pair t u)))

/--
`Formula.rel L j args` encodes the atomic formula for relation symbol `j` in language code `L`,
for `Language.IsRelation L j`. The tuple `args` contains `Language.relationSymbolArity L j`
term codes.
-/
def rel : Nat → Nat → Nat → Nat := fun L j args =>
  let p := relationCount L;
  let f := relationFamilyCount L;
  let b := ite (ltb j p) j (p + ((j - p) % f));
  let k := (j - p) / f;
  let xs := ite (ltb b p) args (pair k args);
  S (S (6 * (S (p + f) * xs + S b)))

/-- `Formula.imp A B` encodes implication from formula code `A` to formula code `B`. -/
def imp : Nat → Nat → Nat := fun A B => S (S (6 * pair A B + 1))

/-- Conjunction pairs its two formula codes. -/
def conj : Nat → Nat → Nat := fun A B => S (S (6 * pair A B + 2))

/-- Disjunction pairs its two formula codes. -/
def disj : Nat → Nat → Nat := fun A B => S (S (6 * pair A B + 3))

/-- `Formula.neg A` encodes negation of formula code `A` as `A → ⊥`. -/
def neg : Nat → Nat := fun A => imp A falsum

/--
`Formula.all A` encodes universal quantification with formula code `A` as its body.
The new binder binds index `0` at the root of `A`, index `1` beneath one inner quantifier,
and so on.
-/
def all : Nat → Nat := fun A => S (S (6 * A + 4))

/-- Existential quantification binds variable zero in its body, as in `all`. -/
def ex : Nat → Nat := fun A => S (S (6 * A + 5))

end Formula

/-! ## Destructing terms

`Term.head` and `Term.arg` recover a nonconstant term's constructor and arguments.

- `Term.cases` recovers the constructor represented by any term code.
- `Term.induction_of_bool` proves predicates represented by numerical tests, using hypotheses for
  the immediate children.
- `Term.induction_eq` specializes this principle to equations.
-/

namespace Term

/--
`Term.head L t` reads the head of a nonconstant term code `t` in language code `L`.
It returns zero for a variable or `S j` for an application of function symbol `j`.
-/
def head : Nat → Nat → Nat := fun L t =>
  let m := S (functionCount L + functionFamilyCount L + isPos (constantFamilyCount L));
  let u := t - constants L;
  let b := pred (u % m);
  let xs := u / m;
  let k := unpairLeft xs;
  let j := ite (ltb b (functionCount L)) b (functionFamilyMember L (b - functionCount L) k);
  ite (u % m) (S j) 0

/--
`Term.arg L t` reads the variable index or argument tuple from a nonconstant term code `t`
in language code `L`.
-/
def arg : Nat → Nat → Nat := fun L t =>
  let m := S (functionCount L + functionFamilyCount L + isPos (constantFamilyCount L));
  let u := t - constants L;
  let b := pred (u % m);
  let xs := u / m;
  let args := ite (ltb b (functionCount L)) xs (unpairRight xs);
  ite (u % m) args xs

/-- `Term.constantIndex L t` recovers the symbol index from a constant term code. -/
def constantIndex : Nat → Nat → Nat := fun L t =>
  let c := constants L;
  let s := S (functionCount L + functionFamilyCount L);
  ite (ltb t c) t (c + (t - c) / S s)

theorem constantIndex_const_of_le : ∀ L j, constants L ≤ j → constantIndex L (const L j) = j := by
  intro L j h
  let c := constants L
  let s := S (functionCount L + functionFamilyCount L)
  rw [constantIndex, const, ltb_eq_zero_of_ge j c h, ite_zero,
    ltb_eq_zero_of_ge _ c (le_add_right c _), ite_zero, add_sub_self_left,
    div_mul_add_of_lt (S s) (j - c) s (succ_ne_zero s) (lt_succ_self s),
    add_comm, sub_add_cancel_of_le j c h]

theorem constants_le_var : ∀ L i, constants L ≤ var L i :=
  fun L i => le_add_right (constants L) _

theorem constants_le_app : ∀ L j args, constants L ≤ app L j args :=
  fun L j args => le_add_right (constants L) _

theorem head_var : ∀ L i, head L (var L i) = 0 := by
  intro L i
  rw [head, var, add_sub_self_left, mod_mul, ite_zero]

theorem arg_var : ∀ L i, arg L (var L i) = i := by
  intro L i
  rw [arg, var, add_sub_self_left, mod_mul, ite_zero, div_mul _ _ (succ_ne_zero _)]

theorem head_app : ∀ L j args, IsFunction L j → head L (app L j args) = S j := by
  intro L j args hj
  let p := functionCount L
  let f := functionFamilyCount L
  have hb := and_right (succ_le_succ _ _) (lt_of_lt_of_le _ _ _ hj
    (le_add_right (p + f) (isPos (constantFamilyCount L))))
  rw [head, app, add_sub_self_left, mod_mul_add_of_lt _ _ _ (succ_ne_zero _) hb,
    div_mul_add_of_lt _ _ _ (succ_ne_zero _) hb, ite_succ, pred_succ]
  by_cases ho : j < p
  · rw [and_right (ltb_eq_one j p) ho, ite_succ, and_right (ltb_eq_one j p) ho, ite_succ]
  · have hle := le_of_not_lt p j ho
    rw [ltb_eq_zero_of_ge j p hle, ite_zero, ltb_eq_zero_of_ge _ _ (le_add_right p _),
      ite_zero, ite_zero, add_sub_self_left]
    rw [unpairLeft_pair]
    change S (p + (f * ((j - p) / f) + (j - p) % f)) = S j
    rw [div_mod, add_comm, sub_add_cancel_of_le j p hle]

theorem arg_app : ∀ L j args, IsFunction L j →
    arg L (app L j args) = args := by
  intro L j args hj
  let p := functionCount L
  let f := functionFamilyCount L
  have hb := and_right (succ_le_succ _ _) (lt_of_lt_of_le _ _ _ hj
    (le_add_right (p + f) (isPos (constantFamilyCount L))))
  rw [arg, app, add_sub_self_left, mod_mul_add_of_lt _ _ _ (succ_ne_zero _) hb,
    div_mul_add_of_lt _ _ _ (succ_ne_zero _) hb, ite_succ, pred_succ]
  let b := ite (ltb j p) j (p + ((j - p) % f))
  by_cases ho : b < p
  · rw [and_right (ltb_eq_one b p) ho, ite_succ, ite_succ]
  · rw [ltb_eq_zero_of_ge b p (le_of_not_lt p b ho), ite_zero, ite_zero, unpairRight_pair]

theorem args_lt_app : ∀ L j args, args < app L j args := by
  intro L j args
  let p := functionCount L
  let f := functionFamilyCount L
  let b := ite (ltb j p) j (p + ((j - p) % f))
  let m := S (p + f + isPos (constantFamilyCount L))
  let k := (j - p) / f
  let xs := ite (ltb b p) args (pair k args)
  have hp := le_ite (ltb b p) args args (pair k args) (le_refl args) (right_le_pair k args)
  have hm := le_mul_of_pos xs m (succ_ne_zero _)
  have h := le_trans _ _ _ (le_trans _ _ _ hp hm) (le_add_right (m * xs) b)
  exact lt_of_lt_of_le _ _ _ (and_right (lt_succ _ _) h) (le_add_left (constants L) _)

theorem var_mono : ∀ L i d, var L i ≤ var L (i + d) :=
  fun L i d => add_le_add_left _ _ (constants L) (mul_le_mul_left i (i + d) _ (le_add_right i d))

theorem app_mono : ∀ L j xs ys, xs ≤ ys → app L j xs ≤ app L j ys := by
  intro L j xs ys h
  apply add_le_add_left
  apply add_le_add_right
  apply mul_le_mul_left
  exact ite_mono _ _ _ _ _ h (pair_mono _ _ _ _ (le_refl _) h)

/-- Every number denotes a constant, variable, or application with a valid symbol index. -/
theorem cases (P : Nat → Prop) : ∀ L,
    (∀ j, IsConstant L j → P (const L j)) →
    (∀ i, P (var L i)) →
    (∀ j args, IsFunction L j → P (app L j args)) → ∀ t, P t := by
  intro L hc hv ha t
  by_cases ht : t < constants L
  · rw [← const_of_lt L t ht]
    exact hc t (isConstant_of_lt L t ht)
  · have hle := le_of_not_lt (constants L) t ht
    let p := functionCount L
    let f := functionFamilyCount L
    let m := S (p + f + isPos (constantFamilyCount L))
    let u := t - constants L
    have hdiv := div_mod u m
    by_cases hh : u % m = 0
    · have form : var L (u / m) = t := by
        rw [hh, add_zero] at hdiv
        rw [var, hdiv, add_comm, sub_add_cancel_of_le t (constants L) hle]
      rw [← form]
      exact hv (u / m)
    · by_cases h : u % m < S (p + f)
      · let b := pred (u % m)
        let v := u / m
        let k := unpairLeft v
        let j := ite (ltb b p) b (functionFamilyMember L (b - p) k)
        have hb : b < p + f := by
          rw [← succ_pred (u % m) hh] at h
          exact and_left (succ_le_succ _ _) h
        have hentry : ite (ltb j p) j (p + ((j - p) % f)) = b :=
          ite_ltb_mod_eq_self_of_lt_add p f b k hb
        let xs := ite (ltb b p) v (unpairRight v)
        have form : app L j xs = t := by
          rw [app, hentry]
          have hx : ite (ltb b p) xs (pair ((j - p) / f) xs) = v := by
            by_cases ho : b < p
            · rw [and_right (ltb_eq_one b p) ho, ite_succ, ite_succ]
            · have hle := le_of_not_lt p b ho
              have hf : b - p < f := and_right (sub_lt_iff b p f hle) hb
              have hnz := ne_zero_of_pos f (lt_of_le_of_lt 0 _ f (zero_le _) hf)
              rw [ltb_eq_zero_of_ge b p hle, ite_zero, ite_zero, functionFamilyMember,
                add_sub_self_left, div_mul_add_of_lt f _ (b - p) hnz hf]
              exact pair_unpair v
          rw [hx, succ_pred (u % m) hh, hdiv, add_comm, sub_add_cancel_of_le t (constants L) hle]
        rw [← form]
        apply ha
        rw [IsFunction, hentry]
        exact hb
      · have hm := mod_lt u m (succ_ne_zero _)
        have hC : ¬ constantFamilyCount L = 0 := by
          intro hz
          have he : m = S (p + f) := by
            change S (p + f + isPos (constantFamilyCount L)) = S (p + f)
            rw [hz, isPos_zero, add_zero]
          exact h (eq_subst (fun n => u % m < n) he hm)
        have hp := and_right (isPos_eq_one _) hC
        have hm' : m = S (S (p + f)) := by
          change S (p + f + isPos (constantFamilyCount L)) = S (S (p + f))
          rw [hp, add_succ, add_zero]
        have hr : u % m = S (p + f) := by
          have he := eq_subst (fun n => u % m < n) hm' hm
          exact le_antisymm _ _ (and_left (lt_succ _ _) he) (le_of_not_lt _ _ h)
        let j := constants L + u / m
        have form : const L j = t := by
          rw [hr] at hdiv
          rw [const, ltb_eq_zero_of_ge _ _ (le_add_right (constants L) (u / m)), ite_zero,
            add_sub_self_left, ← hm', hdiv, add_comm, sub_add_cancel_of_le t (constants L) hle]
        rw [← form]
        apply hc j
        right
        exact hC

/-- Structural induction on term codes for a predicate decided by the numerical test `f`.
The application case assumes the predicate for each component of its argument tuple. -/
theorem induction_of_bool (P : Nat → Prop) (f : Nat → Nat) : ∀ L,
    PredDecidedBy P f →
    (∀ j, IsConstant L j → P (const L j)) →
    (∀ i, P (var L i)) →
    (∀ j args, IsFunction L j →
      (∀ i, i < functionSymbolArity L j → P (Tuple.get (functionSymbolArity L j) args i)) →
      P (app L j args)) → ∀ t, P t := by
  intro L spec hc hv ha
  apply strong_induction_of_bool P f spec
  apply cases (fun t => (∀ u, u < t → P u) → P t) L
  · exact fun j hj ih => hc j hj
  · exact fun i ih => hv i
  · intro j args hj ih
    apply ha j args hj
    intro i hi
    exact ih (Tuple.get (functionSymbolArity L j) args i) (lt_of_le_of_lt _ args _
      (Tuple.get_le (functionSymbolArity L j) args i) (args_lt_app L j args))

/-- Prove equations on term codes from their constant, variable, and application cases. -/
theorem induction_eq (f g : Nat → Nat) : ∀ L,
    (∀ j, IsConstant L j → f (const L j) = g (const L j)) →
    (∀ i, f (var L i) = g (var L i)) →
    (∀ j args, IsFunction L j →
      (∀ i, i < Language.functionSymbolArity L j →
        f (Tuple.get (Language.functionSymbolArity L j) args i) =
          g (Tuple.get (Language.functionSymbolArity L j) args i)) →
      f (app L j args) = g (app L j args)) → ∀ t, f t = g t := by
  intro L
  exact induction_of_bool (fun t => f t = g t) _ L (by decide)

end Term

/-! ## Destructing formulas

The head and argument projections decode each formula of code two or greater.
-/

namespace Formula

/--
`Formula.head L A` reads the head code of nonconstant formula code `A` in language code `L`:
`0` for equality, `1` for implication, `2` for conjunction, `3` for disjunction,
`4` for universal quantification, `5` for existential quantification, and `6` for a relation.
Codes 0 and 1 denote falsity and truth.
-/
def head : Nat → Nat → Nat := fun L A =>
  ite (pred (pred A) % 6) (pred (pred A) % 6)
    (ite ((pred (pred A) / 6) % S (relationCount L + relationFamilyCount L)) 6 0)

/--
`Formula.arg L A` reads the arguments of nonconstant formula code `A` in language code `L`:
a pair of term codes for equality, a tuple code of term codes for a relation, a pair of formula
codes for a binary connective, or the body code for either quantifier.
-/
def arg : Nat → Nat → Nat := fun L A =>
  let u := pred (pred A) / 6;
  let m := S (relationCount L + relationFamilyCount L);
  let b := pred (u % m);
  let xs := u / m;
  ite (pred (pred A) % 6) u
    (ite (u % m) (ite (ltb b (relationCount L)) xs (unpairRight xs)) xs)

/--
`Formula.relationIndex L A` reads the relation symbol index from relation formula code `A`
in language code `L`. Use with `Formula.head L A = 6` and `0 < A`.
-/
def relationIndex : Nat → Nat → Nat := fun L A =>
  let u := pred (pred A) / 6;
  let m := S (relationCount L + relationFamilyCount L);
  let b := pred (u % m);
  ite (ltb b (relationCount L)) b
    (relationFamilyMember L (b - relationCount L) (unpairLeft (u / m)))

theorem equal_ne_zero : ∀ L t u, ¬ equal L t u = 0 :=
  fun L t u => succ_ne_zero _

theorem rel_ne_zero : ∀ L j args, ¬ rel L j args = 0 :=
  fun L j args => succ_ne_zero _

theorem imp_ne_zero : ∀ A B, ¬ imp A B = 0 := fun A B => succ_ne_zero _

theorem conj_ne_zero : ∀ A B, ¬ conj A B = 0 := fun A B => succ_ne_zero _

theorem disj_ne_zero : ∀ A B, ¬ disj A B = 0 := fun A B => succ_ne_zero _

theorem all_ne_zero : ∀ A, ¬ all A = 0 := fun A => succ_ne_zero _

theorem ex_ne_zero : ∀ A, ¬ ex A = 0 := fun A => succ_ne_zero _

theorem head_verum : ∀ L, head L verum = 0 := by
  intro L
  change ite 0 0 (ite (0 % S (relationCount L + relationFamilyCount L)) 6 0) = 0
  rw [zero_mod]
  rfl

theorem head_equal : ∀ L t u, head L (equal L t u) = 0 := by
  intro L t u
  rw [head, equal, pred_succ, pred_succ, mod_mul, div_mul 6 _ (succ_ne_zero 5),
    mod_mul, ite_zero, ite_zero]

theorem arg_equal : ∀ L t u, arg L (equal L t u) = pair t u := by
  intro L t u
  rw [arg, equal, pred_succ, pred_succ, mod_mul,
    div_mul 6 _ (succ_ne_zero 5), mod_mul, div_mul _ _ (succ_ne_zero _),
    ite_zero, ite_zero]

theorem head_rel : ∀ L j args, IsRelation L j → head L (rel L j args) = 6 := by
  intro L j args h
  rw [head, rel, pred_succ, pred_succ, mod_mul, ite_zero, div_mul 6 _ (succ_ne_zero 5),
    mod_mul_add_of_lt _ _ _ (succ_ne_zero _) (and_right (succ_le_succ _ _) h), ite_succ]

theorem arg_rel : ∀ L j args, IsRelation L j → arg L (rel L j args) = args := by
  intro L j args h
  let p := relationCount L
  let f := relationFamilyCount L
  have hb := and_right (succ_le_succ _ _) h
  rw [arg, rel, pred_succ, pred_succ, mod_mul, ite_zero, div_mul 6 _ (succ_ne_zero 5),
    mod_mul_add_of_lt _ _ _ (succ_ne_zero _) hb, ite_succ, pred_succ,
    div_mul_add_of_lt _ _ _ (succ_ne_zero _) hb]
  let b := ite (ltb j p) j (p + ((j - p) % f))
  by_cases ho : b < p
  · rw [and_right (ltb_eq_one b p) ho, ite_succ, ite_succ]
  · rw [ltb_eq_zero_of_ge b p (le_of_not_lt p b ho), ite_zero, ite_zero, unpairRight_pair]

theorem relationIndex_rel : ∀ L j args, IsRelation L j →
    relationIndex L (rel L j args) = j := by
  intro L j args h
  let p := relationCount L
  let f := relationFamilyCount L
  have hb := and_right (succ_le_succ _ _) h
  rw [relationIndex, rel, pred_succ, pred_succ, div_mul 6 _ (succ_ne_zero 5),
    mod_mul_add_of_lt _ _ _ (succ_ne_zero _) hb, pred_succ,
    div_mul_add_of_lt _ _ _ (succ_ne_zero _) hb]
  by_cases ho : j < p
  · rw [and_right (ltb_eq_one j p) ho, ite_succ, and_right (ltb_eq_one j p) ho, ite_succ]
  · have hle := le_of_not_lt p j ho
    rw [ltb_eq_zero_of_ge j p hle, ite_zero, ltb_eq_zero_of_ge _ _ (le_add_right p _),
      ite_zero, ite_zero, add_sub_self_left, unpairLeft_pair]
    change p + (f * ((j - p) / f) + (j - p) % f) = j
    rw [div_mod, add_comm, sub_add_cancel_of_le j p hle]

theorem head_imp : ∀ L A B, head L (imp A B) = 1 := by
  intro L A B
  rw [head, imp, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 1 (succ_ne_zero 5) rfl]
  rfl

theorem head_conj : ∀ L A B, head L (conj A B) = 2 := by
  intro L A B
  rw [head, conj, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 2 (succ_ne_zero 5) rfl]
  rfl

theorem head_disj : ∀ L A B, head L (disj A B) = 3 := by
  intro L A B
  rw [head, disj, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 3 (succ_ne_zero 5) rfl]
  rfl

theorem arg_imp : ∀ L A B, arg L (imp A B) = pair A B := by
  intro L A B
  rw [arg, imp, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 1 (succ_ne_zero 5) rfl,
    div_mul_add_of_lt 6 _ 1 (succ_ne_zero 5) rfl]
  rfl

theorem arg_conj : ∀ L A B, arg L (conj A B) = pair A B := by
  intro L A B
  rw [arg, conj, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 2 (succ_ne_zero 5) rfl,
    div_mul_add_of_lt 6 _ 2 (succ_ne_zero 5) rfl]
  rfl

theorem arg_disj : ∀ L A B, arg L (disj A B) = pair A B := by
  intro L A B
  rw [arg, disj, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 3 (succ_ne_zero 5) rfl,
    div_mul_add_of_lt 6 _ 3 (succ_ne_zero 5) rfl]
  rfl

theorem head_all : ∀ L A, head L (all A) = 4 := by
  intro L A
  rw [head, all, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 4 (succ_ne_zero 5) rfl]
  rfl

theorem head_ex : ∀ L A, head L (ex A) = 5 := by
  intro L A
  rw [head, ex, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 5 (succ_ne_zero 5) rfl]
  rfl

theorem arg_all : ∀ L A, arg L (all A) = A := by
  intro L A
  rw [arg, all, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 4 (succ_ne_zero 5) rfl,
    div_mul_add_of_lt 6 _ 4 (succ_ne_zero 5) rfl]
  rfl

theorem arg_ex : ∀ L A, arg L (ex A) = A := by
  intro L A
  rw [arg, ex, pred_succ, pred_succ, mod_mul_add_of_lt 6 _ 5 (succ_ne_zero 5) rfl,
    div_mul_add_of_lt 6 _ 5 (succ_ne_zero 5) rfl]
  rfl

theorem left_lt_imp : ∀ A B, A < imp A B := by
  intro A B
  apply and_right (lt_succ A (S (6 * pair A B + 1)))
  apply le_succ_of_le
  exact le_trans _ _ _ (left_le_pair A B)
    (le_trans _ _ _ (le_mul_of_pos (pair A B) 6 (succ_ne_zero 5))
      (le_add_right (6 * pair A B) 1))

theorem left_lt_conj : ∀ A B, A < conj A B := by
  intro A B
  apply and_right (lt_succ A (S (6 * pair A B + 2)))
  apply le_succ_of_le
  exact le_trans _ _ _ (left_le_pair A B)
    (le_trans _ _ _ (le_mul_of_pos (pair A B) 6 (succ_ne_zero 5))
      (le_add_right (6 * pair A B) 2))

theorem left_lt_disj : ∀ A B, A < disj A B := by
  intro A B
  apply and_right (lt_succ A (S (6 * pair A B + 3)))
  apply le_succ_of_le
  exact le_trans _ _ _ (left_le_pair A B)
    (le_trans _ _ _ (le_mul_of_pos (pair A B) 6 (succ_ne_zero 5))
      (le_add_right (6 * pair A B) 3))

theorem right_lt_imp : ∀ A B, B < imp A B := by
  intro A B
  apply and_right (lt_succ B (S (6 * pair A B + 1)))
  apply le_succ_of_le
  exact le_trans _ _ _ (right_le_pair A B)
    (le_trans _ _ _ (le_mul_of_pos (pair A B) 6 (succ_ne_zero 5))
      (le_add_right (6 * pair A B) 1))

theorem right_lt_conj : ∀ A B, B < conj A B := by
  intro A B
  apply and_right (lt_succ B (S (6 * pair A B + 2)))
  apply le_succ_of_le
  exact le_trans _ _ _ (right_le_pair A B)
    (le_trans _ _ _ (le_mul_of_pos (pair A B) 6 (succ_ne_zero 5))
      (le_add_right (6 * pair A B) 2))

theorem right_lt_disj : ∀ A B, B < disj A B := by
  intro A B
  apply and_right (lt_succ B (S (6 * pair A B + 3)))
  apply le_succ_of_le
  exact le_trans _ _ _ (right_le_pair A B)
    (le_trans _ _ _ (le_mul_of_pos (pair A B) 6 (succ_ne_zero 5))
      (le_add_right (6 * pair A B) 3))

theorem body_lt_all : ∀ A, A < all A := by
  intro A
  apply and_right (lt_succ A (S (6 * A + 4)))
  apply le_succ_of_le
  exact le_trans _ _ _ (le_mul_of_pos A 6 (succ_ne_zero 5)) (le_add_right (6 * A) 4)

theorem body_lt_ex : ∀ A, A < ex A := by
  intro A
  apply and_right (lt_succ A (S (6 * A + 5)))
  apply le_succ_of_le
  exact le_trans _ _ _ (le_mul_of_pos A 6 (succ_ne_zero 5)) (le_add_right (6 * A) 5)

theorem le_equal_left : ∀ L t u, t ≤ equal L t u := by
  intro L t u
  let m := S (relationCount L + relationFamilyCount L)
  apply le_succ_of_le
  change t ≤ S (6 * (m * pair t u))
  exact le_trans _ _ _ (left_le_pair t u)
    (le_trans _ _ _
      (le_mul_of_pos (pair t u) m (succ_ne_zero _))
      (le_trans _ _ _
        (le_mul_of_pos (m * pair t u) 6 (succ_ne_zero 5))
        (le_succ_self (6 * (m * pair t u)))))

theorem le_equal_right : ∀ L t u, u ≤ equal L t u := by
  intro L t u
  let m := S (relationCount L + relationFamilyCount L)
  apply le_succ_of_le
  change u ≤ S (6 * (m * pair t u))
  exact le_trans _ _ _ (right_le_pair t u)
    (le_trans _ _ _
      (le_mul_of_pos (pair t u) m (succ_ne_zero _))
      (le_trans _ _ _
        (le_mul_of_pos (m * pair t u) 6 (succ_ne_zero 5))
        (le_succ_self (6 * (m * pair t u)))))

theorem args_le_rel : ∀ L j xs, xs ≤ rel L j xs := by
  intro L j xs
  let p := relationCount L
  let f := relationFamilyCount L
  let b := ite (ltb j p) j (p + ((j - p) % f))
  let m := S (p + f)
  let k := (j - p) / f
  let args := ite (ltb b p) xs (pair k xs)
  have hp := le_ite (ltb b p) xs xs (pair k xs) (le_refl xs) (right_le_pair k xs)
  have hm := le_mul_of_pos args m (succ_ne_zero _)
  have ha := le_add_right (m * args) (S b)
  have ht := le_mul_of_pos (m * args + S b) 6 (succ_ne_zero 5)
  apply le_succ_of_le
  exact le_trans _ _ _ hp (le_trans _ _ _ hm
    (le_trans _ _ _ ha (le_trans _ _ _ ht (le_succ_self _))))

/-- Every number denotes one of the formula constructors. -/
theorem cases (P : Nat → Prop) : ∀ L, P falsum → P verum →
    (∀ t u, P (equal L t u)) →
    (∀ j xs, IsRelation L j → P (rel L j xs)) →
    (∀ A B, P (imp A B)) → (∀ A B, P (conj A B)) → (∀ A B, P (disj A B)) →
    (∀ A, P (all A)) → (∀ A, P (ex A)) → ∀ A, P A := by
  intro L hf hv he hr hi hc hd ha hx A
  by_cases hz : A = 0
  · rw [hz]
    exact hf
  · by_cases ho : pred A = 0
    · rw [← succ_pred A hz, ho]
      exact hv
    · let n := pred (pred A)
      have hA : S (S n) = A := eq_trans (eq_congr S (succ_pred (pred A) ho)) (succ_pred A hz)
      let r := n % 6
      have hrng := mod_lt n 6 (succ_ne_zero 5)
      let q := n / 6
      by_cases htag : r = 5
      · have h := div_mod n 6
        rw [htag] at h
        have form : ex q = A := by rw [ex, h, hA]
        rw [← form]
        exact hx q
      have hrng := or_elim (and_left (lt_succ_iff r 5) hrng) (fun h => h)
        (fun h => false_elim (htag h))
      by_cases htag : r = 4
      · have h := div_mod n 6
        rw [htag] at h
        have form : all q = A := by rw [all, h, hA]
        rw [← form]
        exact ha q
      have hrng := or_elim (and_left (lt_succ_iff r 4) hrng) (fun h => h)
        (fun h => false_elim (htag h))
      by_cases htag : r = 3
      · have h := div_mod n 6
        rw [htag] at h
        have form : disj (unpairLeft q) (unpairRight q) = A := by rw [disj, pair_unpair, h, hA]
        rw [← form]
        exact hd (unpairLeft q) (unpairRight q)
      have hrng := or_elim (and_left (lt_succ_iff r 3) hrng) (fun h => h)
        (fun h => false_elim (htag h))
      by_cases htag : r = 2
      · have h := div_mod n 6
        rw [htag] at h
        have form : conj (unpairLeft q) (unpairRight q) = A := by rw [conj, pair_unpair, h, hA]
        rw [← form]
        exact hc (unpairLeft q) (unpairRight q)
      have hrng := or_elim (and_left (lt_succ_iff r 2) hrng) (fun h => h)
        (fun h => false_elim (htag h))
      by_cases htag : r = 1
      · have h := div_mod n 6
        rw [htag] at h
        have form : imp (unpairLeft q) (unpairRight q) = A := by rw [imp, pair_unpair, h, hA]
        rw [← form]
        exact hi (unpairLeft q) (unpairRight q)
      have hrng := or_elim (and_left (lt_succ_iff r 1) hrng) (fun h => h)
        (fun h => false_elim (htag h))
      have htag : r = 0 := eq_zero_of_lt_one r hrng
      let p := relationCount L
      let f := relationFamilyCount L
      let m := S (p + f)
      have outer : 6 * q = n := by
        have h := div_mod n 6
        rw [htag, add_zero] at h
        exact h
      by_cases hq : q % m = 0
      · have inner : m * (q / m) = q := by
          have h := div_mod q m
          rw [hq, add_zero] at h
          exact h
        have form : equal L (unpairLeft (q / m)) (unpairRight (q / m)) = A := by
          rw [equal, pair_unpair, inner, outer, hA]
        rw [← form]
        exact he (unpairLeft (q / m)) (unpairRight (q / m))
      · let b := pred (q % m)
        let v := q / m
        let j := ite (ltb b p) b
          (relationFamilyMember L (b - p) (unpairLeft v))
        have hb : b < p + f := by
          have h := mod_lt q m (succ_ne_zero _)
          rw [← succ_pred (q % m) hq] at h
          exact and_left (succ_le_succ _ _) h
        have hentry : ite (ltb j p) j (p + ((j - p) % f)) = b :=
          ite_ltb_mod_eq_self_of_lt_add p f b (unpairLeft v) hb
        let xs := ite (ltb b p) v (unpairRight v)
        have form : rel L j xs = A := by
          rw [rel, hentry]
          have hx : ite (ltb b p) xs
              (pair ((j - p) / f) xs) = v := by
            by_cases ho : b < p
            · rw [and_right (ltb_eq_one b p) ho, ite_succ, ite_succ]
            · have hle := le_of_not_lt p b ho
              have hf : b - p < f := and_right (sub_lt_iff b p f hle) hb
              have hnz := ne_zero_of_pos f (lt_of_le_of_lt 0 _ f (zero_le _) hf)
              rw [ltb_eq_zero_of_ge b p hle, ite_zero, ite_zero, relationFamilyMember,
                add_sub_self_left, div_mul_add_of_lt f _ (b - p) hnz hf]
              exact pair_unpair v
          rw [hx, succ_pred (q % m) hq, div_mod, outer, hA]
        rw [← form]
        apply hr
        rw [IsRelation, hentry]
        exact hb

theorem imp_arg_of_head_eq_one : ∀ L A, ¬ A = 0 → head L A = 1 →
    imp (unpairLeft (arg L A)) (unpairRight (arg L A)) = A := by
  intro L
  apply cases (fun A => ¬ A = 0 → head L A = 1 →
    imp (unpairLeft (arg L A)) (unpairRight (arg L A)) = A) L
  · exact fun hz hh => false_elim (hz rfl)
  · intro hz hh
    rw [head_verum] at hh
    exact false_elim (zero_ne_succ _ hh)
  · intro t u hz hh
    rw [head_equal] at hh
    exact false_elim (zero_ne_succ 0 hh)
  · intro j xs hj hz hh
    rw [head_rel L j xs hj] at hh
    exact false_elim (succ_ne_zero _ (eq_congr pred hh))
  · intro A B hz hh
    rw [arg_imp, unpairLeft_pair, unpairRight_pair]
  · intro A B hz hh
    rw [head_conj] at hh
    exact false_elim (succ_ne_zero _ (eq_congr pred hh))
  · intro A B hz hh
    rw [head_disj] at hh
    exact false_elim (succ_ne_zero _ (eq_congr pred hh))
  · intro A hz hh
    rw [head_all] at hh
    exact false_elim (succ_ne_zero _ (eq_congr pred hh))
  · intro A hz hh
    rw [head_ex] at hh
    exact false_elim (succ_ne_zero _ (eq_congr pred hh))

theorem all_arg_of_head_eq_four : ∀ L A, ¬ A = 0 → head L A = 4 → all (arg L A) = A := by
  intro L
  apply cases (fun A => ¬ A = 0 → head L A = 4 → all (arg L A) = A) L
  · exact fun hz hh => false_elim (hz rfl)
  · intro hz hh
    rw [head_verum] at hh
    exact false_elim (zero_ne_succ _ hh)
  · intro t u hz hh
    rw [head_equal] at hh
    exact false_elim (zero_ne_succ _ hh)
  · intro j xs hj hz hh
    rw [head_rel L j xs hj] at hh
    exact false_elim (succ_ne_zero _ (succ_inj (succ_inj (succ_inj (succ_inj hh)))))
  · intro A B hz hh
    rw [head_imp] at hh
    exact false_elim (zero_ne_succ _ (succ_inj hh))
  · intro A B hz hh
    rw [head_conj] at hh
    exact false_elim (zero_ne_succ _ (succ_inj (succ_inj hh)))
  · intro A B hz hh
    rw [head_disj] at hh
    exact false_elim (zero_ne_succ _ (succ_inj (succ_inj (succ_inj hh))))
  · intro A hz hh
    rw [arg_all]
  · intro A hz hh
    rw [head_ex] at hh
    exact false_elim (succ_ne_zero _ (succ_inj (succ_inj (succ_inj (succ_inj hh)))))

/--
`Formula.allN n A` adds `n` universal quantifiers around formula code `A`.
When `Formula.bound L A ≤ n`, the result has bound `0`.
-/
def allN : Nat → Nat → Nat := fun n A => iter all n A

theorem allN_zero : ∀ A, allN 0 A = A := fun A => rfl

theorem allN_succ : ∀ n A, allN (S n) A = all (allN n A) := fun n A => rfl

/--
`Formula.equalPremises L n xs ys A` encodes `x₀ = y₀ → ⋯ → xₙ₋₁ = yₙ₋₁ → A`
in language code `L`. `xs` and `ys` are tuple codes of `n` terms, and `A` is a formula code.
For `n = 0`, the result is `A` and both tuple arguments are ignored.
-/
def equalPremises : Nat → Nat → Nat → Nat → Nat → Nat := fun L n xs ys A =>
  primrec A (fun i B => imp
    (equal L (Tuple.get n xs (n - S i)) (Tuple.get n ys (n - S i))) B) n

theorem equalPremises_succ_ne_zero : ∀ L n xs ys A,
    ¬ equalPremises L (S n) xs ys A = 0 :=
  fun L n xs ys A => imp_ne_zero _ _

theorem head_equalPremises_succ : ∀ L n xs ys A,
    head L (equalPremises L (S n) xs ys A) = 1 :=
  fun L n xs ys A => head_imp L _ _

theorem equalPremises_consequent : ∀ L n xs ys A,
    iter (fun B => unpairRight (arg L B)) n (equalPremises L n xs ys A) = A := by
  intro L n xs ys A
  let step := fun i B => imp
    (equal L (Tuple.get n xs (n - S i)) (Tuple.get n ys (n - S i))) B
  have hstep : ∀ i B, unpairRight (arg L (step i B)) = B := fun i B =>
    eq_trans (eq_congr unpairRight (arg_imp L _ B)) (unpairRight_pair _ B)
  exact iter_primrec_eq_base (fun B => unpairRight (arg L B)) step A hstep n

theorem equalPremises_one : ∀ L x y A,
    equalPremises L 1 x y A = imp (equal L x y) A := fun L x y A => rfl

theorem equalPremises_two : ∀ L x y u v A,
    equalPremises L 2 (pair x y) (pair u v) A =
      imp (equal L x u) (imp (equal L y v) A) := by
  intro L x y u v A
  change imp (equal L (unpairLeft (pair x y)) (unpairLeft (pair u v)))
    (imp (equal L (unpairRight (pair x y)) (unpairRight (pair u v))) A) = _
  rw [unpairLeft_pair, unpairLeft_pair, unpairRight_pair, unpairRight_pair]

end Formula

/-! ## Recursion

- `Term.rec` processes variables, constants, and function applications by numerical recursion,
  passing an exact-arity tuple of child results to the application handler.
- `Formula.induction_of_bool` proves predicates represented by numerical tests, using hypotheses for
  the immediate children.
- `Formula.inductionWithDepth_of_bool` also tracks binder depth, allowing smaller child depths.
- `Formula.induction_eq` specializes induction to equations and tracks binder depth.
- `Formula.recWithDepth` makes the binder depth available to every formula handler.
  Its paired recursion rank decreases when entering a quantified body, even though depth increases.
- `Formula.rec` processes the same cases with handlers that ignore binder depth.
-/

namespace Term

/--
`Term.rec var const app L t` processes term code `t` in language code `L` to a numerical value:

- `var i` handles variable index `i`.
- `const j` handles constant symbol index `j`.
- `app j xs` handles function symbol index `j`, with `xs` a tuple of child results of length
  `Language.functionSymbolArity L j`.
-/
def rec (var const : Nat → Nat) (app : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun L => covrec (fun t history =>
    let c := Language.constants L;
    let s := S (functionCount L + functionFamilyCount L);
    let m := S (functionCount L + functionFamilyCount L + isPos (constantFamilyCount L));
    ite (ltb t c) (const t)
      (ite (eqb ((t - c) % m) s) (const (c + (t - c) / m))
        (ite (head L t)
          (app (pred (head L t)) (Tuple.map (fun a => Sequence.rget history a)
            (Language.functionSymbolArity L (pred (head L t))) (arg L t)))
          (var (arg L t)))))

theorem rec_const (var const : Nat → Nat) (app : Nat → Nat → Nat) :
    ∀ L j, IsConstant L j → rec var const app L (Term.const L j) = const j := by
  intro L j hj
  by_cases ho : j < constants L
  · rw [const_of_lt L j ho, rec, covrec, and_right (ltb_eq_one j (constants L)) ho, ite_succ]
  · have hC : ¬ constantFamilyCount L = 0 := by
      rcases hj with h | h
      · exact false_elim (ho h)
      · exact h
    let c := constants L
    let s := S (functionCount L + functionFamilyCount L)
    have hle := le_of_not_lt c j ho
    have hm : S (functionCount L + functionFamilyCount L + isPos (constantFamilyCount L)) =
        S s := by
      rw [and_right (isPos_eq_one _) hC, add_succ, add_zero]
    rw [Term.const, ltb_eq_zero_of_ge j c hle, ite_zero, rec, covrec,
      ltb_eq_zero_of_ge _ _ (le_add_right c _), ite_zero, add_sub_self_left, hm,
      mod_mul_add_of_lt _ _ s (succ_ne_zero _) (lt_succ_self s),
      eqb_self, ite_succ, div_mul_add_of_lt _ _ s (succ_ne_zero _) (lt_succ_self s),
      add_comm, sub_add_cancel_of_le j c hle]

theorem rec_var (var const : Nat → Nat) (app : Nat → Nat → Nat) :
    ∀ L i, rec var const app L (Term.var L i) = var i := by
  intro L i
  rw [rec, covrec,
    ltb_eq_zero_of_ge (Term.var L i) (Language.constants L) (constants_le_var L i),
    head_var, arg_var, Term.var, add_sub_self_left, mod_mul,
    and_right (eqb_eq_zero 0 _) (zero_ne_succ _)]
  rfl

theorem rec_app (var const : Nat → Nat) (app : Nat → Nat → Nat) :
    ∀ L j args, IsFunction L j →
    rec var const app L (Term.app L j args) =
      app j (Tuple.map (rec var const app L) (Language.functionSymbolArity L j) args) := by
  intro L j args hj
  let p := functionCount L
  let f := functionFamilyCount L
  let b := ite (ltb j p) j (p + ((j - p) % f))
  let m := S (p + f + isPos (constantFamilyCount L))
  have hb : S b < m := and_right (succ_le_succ _ _) (lt_of_lt_of_le _ _ _ hj
    (le_add_right (p + f) (isPos (constantFamilyCount L))))
  have hr : (Term.app L j args - constants L) % m = S b := by
    rw [Term.app, add_sub_self_left, mod_mul_add_of_lt _ _ _ (succ_ne_zero _) hb]
  have hne : ¬ S b = S (p + f) := fun h =>
    not_lt_self _ (eq_subst (fun n => n < p + f) (succ_inj h) hj)
  rw [rec, covrec,
    ltb_eq_zero_of_ge (Term.app L j args) (Language.constants L) (constants_le_app L j args),
    hr, and_right (eqb_eq_zero _ _) hne, ite_zero, head_app L j args hj, arg_app L j args hj,
    ite_zero, ite_succ, pred_succ]
  apply eq_congr (app j)
  apply Tuple.map_congr_of_get_eq _ _
  intro i hi
  have h := lt_of_le_of_lt _ args _ (Tuple.get_le (functionSymbolArity L j) args i)
    (args_lt_app L j args)
  rw [Sequence.rget_generate _ (Tuple.get (functionSymbolArity L j) args i) (Term.app L j args) h]
  rfl

theorem rec_app_one (var const : Nat → Nat) (app : Nat → Nat → Nat) :
    ∀ L j x, IsFunction L j → Language.functionSymbolArity L j = 1 →
    rec var const app L (Term.app L j x) = app j (rec var const app L x) := by
  intro L j x hj ha
  rw [rec_app var const app L j x hj, ha, Tuple.map_one _]

theorem rec_app_two (var const : Nat → Nat) (app : Nat → Nat → Nat) :
    ∀ L j x y, IsFunction L j → Language.functionSymbolArity L j = 2 →
    rec var const app L (Term.app L j (pair x y)) =
      app j (pair (rec var const app L x) (rec var const app L y)) := by
  intro L j x y hj ha
  rw [rec_app var const app L j (pair x y) hj, ha, Tuple.map_two _]

end Term

namespace Formula

/-- Binder traversal increases depth by one while strictly decreasing the paired recursion rank. -/
theorem binder_rank_lt : ∀ A d, pair A (S d) < pair (all A) d := by
  intro A d
  apply pair_lt_of_sum_lt A (S d) (all A) d
  have h : S A < all A := and_right (succ_le_succ _ _) (and_right (lt_succ A _) (le_trans _ _ _
    (le_mul_of_pos A 6 (succ_ne_zero 5)) (le_add_right (6 * A) 4)))
  rw [add_succ, ← succ_add]
  exact add_lt_add_right (S A) (all A) d h

theorem ex_rank_lt : ∀ A d, pair A (S d) < pair (ex A) d := by
  intro A d
  apply pair_lt_of_sum_lt A (S d) (ex A) d
  have h : S A < ex A := and_right (succ_le_succ _ _) (and_right (lt_succ A _) (le_trans _ _ _
    (le_mul_of_pos A 6 (succ_ne_zero 5)) (le_add_right (6 * A) 5)))
  rw [add_succ, ← succ_add]
  exact add_lt_add_right (S A) (ex A) d h

/-- Structural induction with a binder depth for a predicate decided by the numerical test
`f`. At depth `d`, each binary connective may use either child at depths up to `d`.
Either quantifier may use its body at depths up to `S d`. Atomic cases receive their term codes.
This allows comparisons between a traversal at its current depth and at a smaller depth. -/
theorem inductionWithDepth_of_bool (P : Nat → Nat → Prop) (f : Nat → Nat → Nat) : ∀ L,
    (∀ A, PredDecidedBy (P A) (f A)) →
    (∀ d, P falsum d) →
    (∀ d, P verum d) →
    (∀ t u d, P (equal L t u) d) →
    (∀ j xs d, IsRelation L j → P (rel L j xs) d) →
    (∀ A B d, (∀ e, e ≤ d → P A e) → (∀ e, e ≤ d → P B e) → P (imp A B) d) →
    (∀ A B d, (∀ e, e ≤ d → P A e) → (∀ e, e ≤ d → P B e) → P (conj A B) d) →
    (∀ A B d, (∀ e, e ≤ d → P A e) → (∀ e, e ≤ d → P B e) → P (disj A B) d) →
    (∀ A d, (∀ e, e ≤ S d → P A e) → P (all A) d) →
    (∀ A d, (∀ e, e ≤ S d → P A e) → P (ex A) d) → ∀ A d, P A d := by
  intro L spec hf hv he hr hi hc hd ha hx
  have step : ∀ A d, (∀ B e, pair B e < pair A d → P B e) → P A d := by
    apply cases (fun A => ∀ d, (∀ B e, pair B e < pair A d → P B e) → P A d) L
    · exact fun d ih => hf d
    · exact fun d ih => hv d
    · exact fun t u d ih => he t u d
    · exact fun j xs hj d ih => hr j xs d hj
    · intro A B d ih
      exact hi A B d
        (fun e h => ih A e (pair_lt_left A e (imp A B) d (left_lt_imp A B) h))
        (fun e h => ih B e (pair_lt_left B e (imp A B) d (right_lt_imp A B) h))
    · intro A B d ih
      exact hc A B d
        (fun e h => ih A e (pair_lt_left A e (conj A B) d (left_lt_conj A B) h))
        (fun e h => ih B e (pair_lt_left B e (conj A B) d (right_lt_conj A B) h))
    · intro A B d ih
      exact hd A B d
        (fun e h => ih A e (pair_lt_left A e (disj A B) d (left_lt_disj A B) h))
        (fun e h => ih B e (pair_lt_left B e (disj A B) d (right_lt_disj A B) h))
    · intro A d ih
      apply ha A d
      intro e h
      exact ih A e (lt_of_le_of_lt _ _ _
        (pair_mono A e A (S d) (le_refl A) h) (binder_rank_lt A d))
    · intro A d ih
      apply hx A d
      intro e h
      exact ih A e (lt_of_le_of_lt _ _ _
        (pair_mono A e A (S d) (le_refl A) h) (ex_rank_lt A d))
  exact strong_induction_pair_of_bool P f spec step

/-- Structural induction on formula codes for a predicate decided by the numerical test `f`.
Implication has one hypothesis for each child, and quantification has one for its body.
Equality and relation cases receive term codes; use term induction when reasoning about them. -/
theorem induction_of_bool (P : Nat → Prop) (f : Nat → Nat) : ∀ L,
    PredDecidedBy P f → P falsum → P verum →
    (∀ t u, P (equal L t u)) →
    (∀ j xs, IsRelation L j → P (rel L j xs)) →
    (∀ A B, P A → P B → P (imp A B)) →
    (∀ A B, P A → P B → P (conj A B)) → (∀ A B, P A → P B → P (disj A B)) →
    (∀ A, P A → P (all A)) → (∀ A, P A → P (ex A)) → ∀ A, P A := by
  intro L spec hf hv he hr hi hc hd ha hx A
  exact inductionWithDepth_of_bool (fun A d => P A) (fun A d => f A) L
    (fun A d => spec A) (fun d => hf) (fun _ => hv)
    (fun t u d => he t u)
    (fun j xs d hj => hr j xs hj)
    (fun A B d hA hB => hi A B (hA d (le_refl d)) (hB d (le_refl d)))
    (fun A B d hA hB => hc A B (hA d (le_refl d)) (hB d (le_refl d)))
    (fun A B d hA hB => hd A B (hA d (le_refl d)) (hB d (le_refl d)))
    (fun A d hA => ha A (hA (S d) (le_refl (S d))))
    (fun A d hA => hx A (hA (S d) (le_refl (S d)))) A 0

/-- Prove equations on formula codes and binder depths from their constructor cases.
The body of a quantifier is at depth `S d`. Both sides of a binary connective are at depth `d`. -/
theorem induction_eq (f g : Nat → Nat → Nat) : ∀ L,
    (∀ d, f falsum d = g falsum d) →
    (∀ d, f verum d = g verum d) →
    (∀ t u d, f (equal L t u) d = g (equal L t u) d) →
    (∀ j xs d, IsRelation L j → f (rel L j xs) d = g (rel L j xs) d) →
    (∀ A B d, f A d = g A d → f B d = g B d → f (imp A B) d = g (imp A B) d) →
    (∀ A B d, f A d = g A d → f B d = g B d → f (conj A B) d = g (conj A B) d) →
    (∀ A B d, f A d = g A d → f B d = g B d → f (disj A B) d = g (disj A B) d) →
    (∀ A d, f A (S d) = g A (S d) → f (all A) d = g (all A) d) →
    (∀ A d, f A (S d) = g A (S d) → f (ex A) d = g (ex A) d) →
    ∀ A d, f A d = g A d := by
  intro L hf hv he hr hi hc hd ha hx A d
  induction A d using inductionWithDepth_of_bool _ L (by decide)
  · exact hf
  · exact hv
  · exact he
  · exact hr
  · exact fun A B d hA hB => hi A B d (hA d (le_refl d)) (hB d (le_refl d))
  · exact fun A B d hA hB => hc A B d (hA d (le_refl d)) (hB d (le_refl d))
  · exact fun A B d hA hB => hd A B d (hA d (le_refl d)) (hB d (le_refl d))
  · exact fun A d hA => ha A d (hA (S d) (le_refl (S d)))
  · exact fun A d hA => hx A d (hA (S d) (le_refl (S d)))

/-- One step of formula recursion. The input `n` pairs the formula code with the binder depth.
The history gives the results at smaller pairs. -/
def recWithDepthStep (falsum verum : Nat → Nat) (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat :=
  fun L n history =>
    let A := unpairLeft n;
    let d := unpairRight n;
    let h := head L A;
    let x := arg L A;
    let left := Sequence.rget history (pair (unpairLeft x) d);
    let right := Sequence.rget history (pair (unpairRight x) d);
    let body := Sequence.rget history (pair x (S d));
    ite (pred A)
      (ite h
        (ite (eqb h 1) (imp d left right)
          (ite (eqb h 2) (conj d left right)
            (ite (eqb h 3) (disj d left right)
              (ite (eqb h 4) (all d body)
                (ite (eqb h 5) (ex d body) (rel d (relationIndex L A) x))))))
        (equal d (unpairLeft x) (unpairRight x))) (ite A (verum d) (falsum d))

/--
Fold a formula starting at binder depth `d`. Every handler receives the current depth.
The falsum and verum handlers take only the depth. Equality receives two term codes, and a
relation receives its symbol and argument tuple. Each binary connective combines the results for
its two children at the current depth. Both quantifiers visit their body one level deeper.
-/
def recWithDepth (falsum verum : Nat → Nat) (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) :
    Nat → Nat → Nat → Nat :=
  fun L A d =>
    covrec (recWithDepthStep falsum verum equal rel imp conj disj all ex L) (pair A d)


theorem recWithDepth_falsum (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L d,
    recWithDepth falsum verum equal rel imp conj disj all ex L Formula.falsum d = falsum d := by
  intro L d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  rfl

theorem recWithDepth_verum (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L d,
    recWithDepth falsum verum equal rel imp conj disj all ex L Formula.verum d = verum d := by
  intro L d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  rfl

theorem recWithDepth_equal (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L t s d,
    recWithDepth falsum verum equal rel imp conj disj all ex L (Formula.equal L t s) d =
      equal d t s := by
  intro L t s d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  have hn : ¬ pred (Formula.equal L t s) = 0 := succ_ne_zero _
  rw [ite_of_ne_zero _ _ _ hn, head_equal,
    arg_equal, unpairLeft_pair, unpairRight_pair]
  rfl

theorem recWithDepth_rel (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L j xs d, IsRelation L j →
    recWithDepth falsum verum equal rel imp conj disj all ex L (Formula.rel L j xs) d =
      rel d j xs := by
  intro L j xs d hj
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  have hn : ¬ pred (Formula.rel L j xs) = 0 := succ_ne_zero _
  rw [ite_of_ne_zero _ _ _ hn, head_rel L j xs hj,
    relationIndex_rel L j xs hj, arg_rel L j xs hj]
  rfl

theorem recWithDepth_imp (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L A B d,
    recWithDepth falsum verum equal rel imp conj disj all ex L (Formula.imp A B) d =
      imp d (recWithDepth falsum verum equal rel imp conj disj all ex L A d)
        (recWithDepth falsum verum equal rel imp conj disj all ex L B d) := by
  intro L A B d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  have hn : ¬ pred (Formula.imp A B) = 0 := succ_ne_zero _
  rw [ite_of_ne_zero _ _ _ hn, head_imp, arg_imp,
    unpairLeft_pair, unpairRight_pair]
  change imp d (Sequence.rget _ (pair A d)) (Sequence.rget _ (pair B d)) = _
  rw [Sequence.rget_generate _ (pair A d) (pair (Formula.imp A B) d)
      (pair_lt_left A d (Formula.imp A B) d (left_lt_imp A B) (le_refl d)),
    Sequence.rget_generate _ (pair B d) (pair (Formula.imp A B) d)
      (pair_lt_left B d (Formula.imp A B) d (right_lt_imp A B) (le_refl d))]
  rfl

theorem recWithDepth_conj (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L A B d,
    recWithDepth falsum verum equal rel imp conj disj all ex L (Formula.conj A B) d =
      conj d (recWithDepth falsum verum equal rel imp conj disj all ex L A d)
        (recWithDepth falsum verum equal rel imp conj disj all ex L B d) := by
  intro L A B d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  have hn : ¬ pred (Formula.conj A B) = 0 := succ_ne_zero _
  rw [ite_of_ne_zero _ _ _ hn, head_conj, arg_conj,
    unpairLeft_pair, unpairRight_pair]
  change conj d (Sequence.rget _ (pair A d)) (Sequence.rget _ (pair B d)) = _
  rw [Sequence.rget_generate _ (pair A d) (pair (Formula.conj A B) d)
      (pair_lt_left A d (Formula.conj A B) d (left_lt_conj A B) (le_refl d)),
    Sequence.rget_generate _ (pair B d) (pair (Formula.conj A B) d)
      (pair_lt_left B d (Formula.conj A B) d (right_lt_conj A B) (le_refl d))]
  rfl

theorem recWithDepth_disj (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L A B d,
    recWithDepth falsum verum equal rel imp conj disj all ex L (Formula.disj A B) d =
      disj d (recWithDepth falsum verum equal rel imp conj disj all ex L A d)
        (recWithDepth falsum verum equal rel imp conj disj all ex L B d) := by
  intro L A B d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  have hn : ¬ pred (Formula.disj A B) = 0 := succ_ne_zero _
  rw [ite_of_ne_zero _ _ _ hn, head_disj, arg_disj,
    unpairLeft_pair, unpairRight_pair]
  change disj d (Sequence.rget _ (pair A d)) (Sequence.rget _ (pair B d)) = _
  rw [Sequence.rget_generate _ (pair A d) (pair (Formula.disj A B) d)
      (pair_lt_left A d (Formula.disj A B) d (left_lt_disj A B) (le_refl d)),
    Sequence.rget_generate _ (pair B d) (pair (Formula.disj A B) d)
      (pair_lt_left B d (Formula.disj A B) d (right_lt_disj A B) (le_refl d))]
  rfl

theorem recWithDepth_all (falsum verum : Nat → Nat)
    (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L A d,
    recWithDepth falsum verum equal rel imp conj disj all ex L (Formula.all A) d =
      all d (recWithDepth falsum verum equal rel imp conj disj all ex L A (S d)) := by
  intro L A d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  have hn : ¬ pred (Formula.all A) = 0 := succ_ne_zero _
  rw [ite_of_ne_zero _ _ _ hn, head_all, arg_all]
  change all d (Sequence.rget _ (pair A (S d))) = _
  rw [Sequence.rget_generate _ (pair A (S d)) (pair (Formula.all A) d) (binder_rank_lt A d)]
  rfl

theorem recWithDepth_ex (falsum verum : Nat → Nat) (equal rel imp conj disj : Nat → Nat → Nat → Nat)
    (all ex : Nat → Nat → Nat) : ∀ L A d,
    recWithDepth falsum verum equal rel imp conj disj all ex L (Formula.ex A) d =
      ex d (recWithDepth falsum verum equal rel imp conj disj all ex L A (S d)) := by
  intro L A d
  rw [recWithDepth, covrec, recWithDepthStep, unpairLeft_pair, unpairRight_pair]
  have hn : ¬ pred (Formula.ex A) = 0 := succ_ne_zero _
  rw [ite_of_ne_zero _ _ _ hn, head_ex, arg_ex]
  change ex d (Sequence.rget _ (pair A (S d))) = _
  rw [Sequence.rget_generate _ (pair A (S d)) (pair (Formula.ex A) d) (ex_rank_lt A d)]
  rfl

/-- When the handlers ignore binder depth, the result is independent of the starting depth. -/
theorem recWithDepth_eq_zero_depth (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum A d,
    recWithDepth (fun _ => falsum) (fun _ => verum)
    (fun _ => equal) (fun _ => rel) (fun _ => imp) (fun _ => conj) (fun _ => disj)
    (fun _ => all) (fun _ => ex) L A d =
    recWithDepth (fun _ => falsum) (fun _ => verum)
    (fun _ => equal) (fun _ => rel) (fun _ => imp) (fun _ => conj) (fun _ => disj)
    (fun _ => all) (fun _ => ex) L A 0 := by
  intro L falsum verum A d
  induction A d using inductionWithDepth_of_bool _ L (by decide)
  · intro d
    rw [recWithDepth_falsum _ _ _ _ _ _ _ _ _ L d,
      recWithDepth_falsum _ _ _ _ _ _ _ _ _ L 0]
  · intro d
    rw [recWithDepth_verum _ _ _ _ _ _ _ _ _ L d,
      recWithDepth_verum _ _ _ _ _ _ _ _ _ L 0]
  · intro t s d
    rw [recWithDepth_equal _ _ _ _ _ _ _ _ _ L t s d,
      recWithDepth_equal _ _ _ _ _ _ _ _ _ L t s 0]
  · intro j xs d hj
    rw [recWithDepth_rel _ _ _ _ _ _ _ _ _ L j xs d hj,
      recWithDepth_rel _ _ _ _ _ _ _ _ _ L j xs 0 hj]
  · intro A B d hA hB
    rw [recWithDepth_imp _ _ _ _ _ _ _ _ _ L A B d,
      recWithDepth_imp _ _ _ _ _ _ _ _ _ L A B 0]
    exact eq_congr₂ imp (hA d (le_refl d)) (hB d (le_refl d))
  · intro A B d hA hB
    rw [recWithDepth_conj _ _ _ _ _ _ _ _ _ L A B d,
      recWithDepth_conj _ _ _ _ _ _ _ _ _ L A B 0]
    exact eq_congr₂ conj (hA d (le_refl d)) (hB d (le_refl d))
  · intro A B d hA hB
    rw [recWithDepth_disj _ _ _ _ _ _ _ _ _ L A B d,
      recWithDepth_disj _ _ _ _ _ _ _ _ _ L A B 0]
    exact eq_congr₂ disj (hA d (le_refl d)) (hB d (le_refl d))
  · intro A d hA
    rw [recWithDepth_all _ _ _ _ _ _ _ _ _ L A d,
      recWithDepth_all _ _ _ _ _ _ _ _ _ L A 0]
    exact eq_congr all (eq_trans (hA (S d) (le_refl (S d)))
      (eq_symm (hA 1 (and_right (succ_le_succ 0 d) (zero_le d)))))
  · intro A d hA
    rw [recWithDepth_ex _ _ _ _ _ _ _ _ _ L A d,
      recWithDepth_ex _ _ _ _ _ _ _ _ _ L A 0]
    exact eq_congr ex (eq_trans (hA (S d) (le_refl (S d)))
      (eq_symm (hA 1 (and_right (succ_le_succ 0 d) (zero_le d)))))

/-- Fold a formula with one handler per constructor. Quantifier handlers receive the folded body. -/
def rec (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    Nat → Nat → Nat → Nat → Nat := fun L falsum verum A =>
  recWithDepth (fun _ => falsum) (fun _ => verum)
    (fun _ => equal) (fun _ => rel) (fun _ => imp) (fun _ => conj) (fun _ => disj)
    (fun _ => all) (fun _ => ex) L A 0

theorem rec_falsum (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum,
    rec equal rel imp conj disj all ex L falsum verum Formula.falsum =
      falsum := by
  intro L falsum verum
  rw [rec]
  rw [recWithDepth_falsum _ _ _ _ _ _ _ _ _ L 0]

theorem rec_verum (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum,
    rec equal rel imp conj disj all ex L falsum verum Formula.verum =
      verum := by
  intro L falsum verum
  rw [rec]
  rw [recWithDepth_verum _ _ _ _ _ _ _ _ _ L 0]

theorem rec_equal (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum t s,
    rec equal rel imp conj disj all ex L falsum verum (Formula.equal L t s) =
      equal t s := by
  intro L falsum verum t s
  rw [rec]
  rw [recWithDepth_equal _ _ _ _ _ _ _ _ _ L t s 0]

theorem rec_rel (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum j xs, IsRelation L j →
    rec equal rel imp conj disj all ex L falsum verum (Formula.rel L j xs) =
      rel j xs := by
  intro L falsum verum j xs hj
  rw [rec]
  rw [recWithDepth_rel _ _ _ _ _ _ _ _ _ L j xs 0 hj]

theorem rec_imp (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum A B,
    rec equal rel imp conj disj all ex L falsum verum (Formula.imp A B) =
      imp (rec equal rel imp conj disj all ex L falsum verum A)
        (rec equal rel imp conj disj all ex L falsum verum B) := by
  intro L falsum verum A B
  rw [rec]
  rw [recWithDepth_imp _ _ _ _ _ _ _ _ _ L A B 0]
  rfl

theorem rec_conj (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum A B,
    rec equal rel imp conj disj all ex L falsum verum (Formula.conj A B) =
      conj (rec equal rel imp conj disj all ex L falsum verum A)
        (rec equal rel imp conj disj all ex L falsum verum B) := by
  intro L falsum verum A B
  rw [rec]
  rw [recWithDepth_conj _ _ _ _ _ _ _ _ _ L A B 0]
  rfl

theorem rec_disj (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum A B,
    rec equal rel imp conj disj all ex L falsum verum (Formula.disj A B) =
      disj (rec equal rel imp conj disj all ex L falsum verum A)
        (rec equal rel imp conj disj all ex L falsum verum B) := by
  intro L falsum verum A B
  rw [rec]
  rw [recWithDepth_disj _ _ _ _ _ _ _ _ _ L A B 0]
  rfl

theorem rec_all (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum A,
    rec equal rel imp conj disj all ex L falsum verum (Formula.all A) =
      all (rec equal rel imp conj disj all ex L falsum verum A) := by
  intro L falsum verum A
  rw [rec]
  rw [recWithDepth_all _ _ _ _ _ _ _ _ _ L A 0]
  exact eq_congr all (recWithDepth_eq_zero_depth equal rel imp conj disj all ex L falsum verum A 1)

theorem rec_ex (equal rel imp conj disj : Nat → Nat → Nat)
    (all ex : Nat → Nat) :
    ∀ L falsum verum A,
    rec equal rel imp conj disj all ex L falsum verum (Formula.ex A) =
      ex (rec equal rel imp conj disj all ex L falsum verum A) := by
  intro L falsum verum A
  rw [rec]
  rw [recWithDepth_ex _ _ _ _ _ _ _ _ _ L A 0]
  exact eq_congr ex (recWithDepth_eq_zero_depth equal rel imp conj disj all ex L falsum verum A 1)

/-- Test whether a formula contains no quantifiers. Both constants and all atomic formulas are
quantifier-free in every language. -/
def isQuantifierFree : Nat → Nat → Nat := fun L =>
  rec (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1

theorem isQuantifierFree_falsum : ∀ L, isQuantifierFree L falsum = 1 :=
  fun L => rec_falsum (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1

theorem isQuantifierFree_verum : ∀ L, isQuantifierFree L verum = 1 :=
  fun L => rec_verum (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1

theorem isQuantifierFree_equal : ∀ L t u, isQuantifierFree L (equal L t u) = 1 :=
  fun L t u =>
    rec_equal (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1 t u

theorem isQuantifierFree_rel : ∀ L j ts, IsRelation L j → isQuantifierFree L (rel L j ts) = 1 :=
  fun L j ts h =>
    rec_rel (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1 j ts h

theorem isQuantifierFree_imp : ∀ L A B, isQuantifierFree L (imp A B) =
    band (isQuantifierFree L A) (isQuantifierFree L B) :=
  fun L A B =>
    rec_imp (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1 A B

theorem isQuantifierFree_conj : ∀ L A B, isQuantifierFree L (conj A B) =
    band (isQuantifierFree L A) (isQuantifierFree L B) :=
  fun L A B =>
    rec_conj (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1 A B

theorem isQuantifierFree_disj : ∀ L A B, isQuantifierFree L (disj A B) =
    band (isQuantifierFree L A) (isQuantifierFree L B) :=
  fun L A B =>
    rec_disj (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1 A B

theorem isQuantifierFree_all : ∀ L A, isQuantifierFree L (all A) = 0 :=
  fun L A => rec_all (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1 A

theorem isQuantifierFree_ex : ∀ L A, isQuantifierFree L (ex A) = 0 :=
  fun L A => rec_ex (fun _ _ => 1) (fun _ _ => 1) band band band (fun _ => 0) (fun _ => 0) L 1 1 A

end Formula

/-! ## Free variable bounds

- `Term.bound` and `Formula.bound` count the surrounding variable positions needed by a term or
  formula. A quantifier binds position zero in its body.
- `Formula.Closed` states that a formula has no free variables. `Formula.isClosed` tests this
  condition on its code.
-/

namespace Term

/--
`Term.bound L t` is one more than the largest variable index in term code `t` in language
code `L`, or `0` when the term contains no variables.
-/
def bound : Nat → Nat → Nat := fun L =>
  rec S (fun _ => 0) (fun j xs => Tuple.max (Language.functionSymbolArity L j) xs) L

theorem bound_const : ∀ L j, IsConstant L j → bound L (const L j) = 0 :=
  fun L j hj => rec_const S (fun _ => 0)
    (fun j xs => Tuple.max (Language.functionSymbolArity L j) xs) L j hj

theorem bound_var : ∀ L n, bound L (var L n) = S n :=
  fun L n => rec_var S (fun _ => 0)
    (fun j xs => Tuple.max (Language.functionSymbolArity L j) xs) L n

theorem bound_app : ∀ L j args, IsFunction L j →
    bound L (app L j args) = Tuple.max (Language.functionSymbolArity L j)
      (Tuple.map (bound L) (Language.functionSymbolArity L j) args) :=
  fun L j args hj => rec_app S (fun _ => 0)
    (fun j xs => Tuple.max (Language.functionSymbolArity L j) xs) L j args hj

theorem bound_app_one : ∀ L j t,
    IsFunction L j → Language.functionSymbolArity L j = 1 →
    bound L (app L j t) = bound L t := by
  intro L j t hj ha
  rw [bound_app L j t hj, ha, Tuple.map_one _, Tuple.max_one]

theorem bound_app_two : ∀ L j t u,
    IsFunction L j → Language.functionSymbolArity L j = 2 →
    bound L (app L j (pair t u)) = max (bound L t) (bound L u) := by
  intro L j t u hj ha
  rw [bound_app L j (pair t u) hj, ha, Tuple.map_two _, Tuple.max_two]

end Term

namespace Formula

/--
`Formula.bound L A` gives the number of surrounding variable positions needed by formula
code `A` in language code `L`. Atoms take the maximum of their term bounds. Binary
connectives take the maximum of their formula bounds. A quantifier decreases its body's bound by
one, down to `0`. Both constants have bound `0`.
-/
def bound : Nat → Nat → Nat := fun L =>
  rec (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs)) max max max pred pred L 0 0

/-- `Formula.Closed L A` states that formula code `A` has no free variable positions in
language code `L`. Such a formula is a sentence. -/
def Closed : Nat → Nat → QFProp := fun L A => bound L A = 0

/-- `Formula.isClosed L A` returns `1` when `Formula.Closed L A` holds, and `0` otherwise. -/
def isClosed : Nat → Nat → Nat := fun L A => eqb (bound L A) 0

theorem isClosed_eq_one : ∀ L A, isClosed L A = 1 ↔ Closed L A :=
  fun L A => eqb_eq_one (bound L A) 0

theorem bound_falsum : ∀ L, bound L falsum = 0 :=
  fun L => rec_falsum
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs)) max max max pred pred L 0 0

theorem bound_verum : ∀ L, bound L verum = 0 :=
  fun L => rec_verum
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs)) max max max pred pred L 0 0

theorem bound_equal : ∀ L t s,
    bound L (equal L t s) = max (Term.bound L t) (Term.bound L s) :=
  fun L t s => rec_equal
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs))
    max max max pred pred L 0 0 t s

theorem bound_rel : ∀ L j xs, IsRelation L j →
    bound L (rel L j xs) = Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs) :=
  fun L j xs hj => rec_rel
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs))
    max max max pred pred L 0 0 j xs hj

theorem bound_imp : ∀ L A B, bound L (imp A B) = max (bound L A) (bound L B) :=
  fun L A B => rec_imp
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs))
    max max max pred pred L 0 0 A B

theorem bound_conj : ∀ L A B, bound L (conj A B) = max (bound L A) (bound L B) :=
  fun L A B => rec_conj
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs))
    max max max pred pred L 0 0 A B

theorem bound_disj : ∀ L A B, bound L (disj A B) = max (bound L A) (bound L B) :=
  fun L A B => rec_disj
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs))
    max max max pred pred L 0 0 A B

theorem bound_all : ∀ L A, bound L (all A) = pred (bound L A) :=
  fun L A => rec_all
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs))
    max max max pred pred L 0 0 A

theorem bound_ex : ∀ L A, bound L (ex A) = pred (bound L A) :=
  fun L A => rec_ex
    (fun t s => max (Term.bound L t) (Term.bound L s))
    (fun j xs => Tuple.max (Language.relationSymbolArity L j)
      (Tuple.map (Term.bound L) (Language.relationSymbolArity L j) xs))
    max max max pred pred L 0 0 A

end Formula

end FOL

end
