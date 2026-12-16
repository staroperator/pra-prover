# PRA tactics

Tactic modules in `PRAProver/Library/Tactic` provide interactive proof construction and witness
compilation for the PRA language. Tactics are host Lean programs that fill contextual PRA proof
metavariables inside `by ...` expressions. Every finished proof and generated helper declaration is
checked by the PRA core checker before it enters the environment.

Import `PRAProver.Library.Tactic` for the general proof tactics. For existential induction, import
`PRAProver.Library.Tactic.Witness.SigmaInduction`. For witness extraction, import
`PRAProver.Library.Tactic.Witness.Extract` or `PRAProver.Library.Tactic.Witness.Scoped`.

## Module organization

| Module | Responsibility |
| --- | --- |
| `Combinators` | Sequencing, goal focusing, multi-goal application, and backtracking. |
| `Logic` | Introductions, destructuring patterns, logical connectives, and rule application. |
| `Decide` | Case splits, proofs by contradiction, and proofs of `DecidedBy` for propositions that a number decides. |
| `Rewrite` | Rewriting with numerical equalities and equivalences, and definition unfolding, in goals and hypotheses. |
| `Induction` | Quantifier-free induction, local bindings, and target conversion. |
| `Witness.SigmaInduction` | Induction for existential goals with quantifier-free bodies via witness compilation. |
| `Witness.Compiler` | Shared compilation of constructive proofs into numerical programs and checked specifications. |
| `Witness.Extract` | `extract_witness` for a program whose inputs come from the source statement. |
| `Witness.Scoped` | `extract_scoped_witness` and `obtain_witness` for fixed witnesses in steps. |
| `Construction` | Shared metaprogramming helpers for building terms, equality proofs, inequalities, and checked declarations. |
| `Marker` | Name markers (`let h := t; h`) that attach local names to numerical terms inside goals. |

## Combinators and goal control

Tactics in a `by` block separated by newlines or `;` run in sequence on the first open goal.
Failed tactic steps restore proof assignments, constraint state, diagnostics, and editor snapshots.

| Tactic | Action |
| --- | --- |
| `· seq` or `{ seq }` | Focus on the first goal and require `seq` to close it completely. |
| `(seq)` | Group a tactic sequence as a single step. |
| `a <;> b` | Run `a` on the first goal, then run `b` on every goal produced by `a`. |
| `all_goals seq` | Run `seq` on each open goal in order. |
| `first \| s₁ \| s₂` | Run the first alternative sequence that succeeds, rolling back failed attempts. |
| `try seq` | Run `seq` and keep the original state if it fails. |
| `repeat seq` | Repeat `seq` until it fails, solves all goals, or leaves the goal list unchanged (bounded by the maximum depth). |
| `skip` | Leave the goals unchanged. |
| `fail "msg"` | Fail immediately with the error message `"msg"`. |

```lean
theorem and_comm : ∀ x y, x = 0 ∧ y = 0 → y = 0 ∧ x = 0 := by
  rintro x y ⟨hx, hy⟩
  constructor <;> assumption
```

## Logical tactics

Logical tactics build PRA proof terms through the Surface refinement interface. In `refine`,
explicit `?_` and named proof holes become new goals in source order, while `_` in a numerical or
predicate argument position is inferred from elaboration constraints.

| Tactic | Action |
| --- | --- |
| `exact e` | Close the first goal with `e`, requiring all proof holes to be solved. |
| `refine e` | Elaborate `e` against the first goal and replace it with any `?_` holes in `e`. |
| `intro x₁ x₂ ...` | Introduce universal variables and implication premises. Bare `intro` chooses a fresh name `h`. |
| `rintro p₁ p₂ ...` | Introduce and destructure arguments using case patterns. |
| `rcases e with p` | Destructure the proof expression `e` using the pattern `p`. |
| `apply e` | Supply inferred `_` arguments and `?_` proof subgoals until the conclusion of `e` matches the goal. Prefix `@` to supply implicit universal arguments explicitly. |
| `assumption` | Close the goal with the first matching hypothesis in the local context. |
| `rfl` | Close an equality goal `a = b` by reflexivity when `a` and `b` are definitionally equal. |
| `constructor` | Prove `True` with `⟨⟩`, or split a conjunction `A ∧ B` into two goals `A` and `B`. |
| `left`, `right` | Reduce a disjunction goal `A ∨ B` to `A` or `B`. |
| `exists t₁, t₂, ...` | Provide one or more existential witnesses in order, leaving the instantiated body as the new goal. |
| `exfalso` | Replace the current goal target with `False`. |

```lean
theorem succ_pred : ∀ n, ¬ n = 0 → S (pred n) = n := by
  intro n hn
  rcases zero_or_succ_pred n with hz | hs
  · exfalso
    exact hn hz
  · exact eq_symm hs
```

### Patterns in `rintro` and `rcases`

`rintro` and `rcases` share the pattern grammar `praCasesPattern`:

- An identifier `x` binds a numerical variable or proof hypothesis.
- An underscore `_` ignores the bound value.
- A tuple pattern `⟨p₁, p₂, ...⟩` destructures conjunctions (`∧`), equivalences (`↔`), or
  existential pairs (`∃ x, P x`).
- A disjunction pattern `p₁ | p₂` splits a disjunction (`∨`) into two goals. In `rintro`, wrap
  top-level disjunction patterns in parentheses, as in `rintro (hp | hq)`.

`rcases h with p` removes the local hypothesis `h` from the resulting branches. Its name can be
reused in the pattern. Ignored components and intermediate tuple proofs are removed as well.

Patterns can nest arbitrarily, such as `rintro n (⟨hp, hq⟩ | hr)` or `rcases h with ⟨x, hx | hy⟩`.
When `rintro` has patterns after a disjunction split, those remaining patterns are introduced in
each resulting branch in depth-first, left-to-right order.

## Case splits and proofs by contradiction

The `Decide` module provides three tactics for a proposition that a number decides:

| Tactic | Action |
| --- | --- |
| `by_cases h : P` | Split the goal into two branches, binding `h : P` in the first branch and `h : ¬ P` in the second. |
| `by_contra h` | Replace a goal `P` by `False` under the hypothesis `h : ¬ P`. Bare `by_contra` chooses a fresh name. |
| `by_cases (classical := true) h : P`, `by_contra (classical := true) h` | Do the same for every proposition `P`, using the excluded-middle rule `lem P`. |
| `decide` | Prove a `DecidedBy`, `PredDecidedBy`, or `RelDecidedBy` goal, including under leading `∀` quantifiers. When the deciding number is written `_`, `decide` fills it with the number built by the rules below. |

The tactics build a number that decides `P` and a proof of `DecidedBy P b` from the shape of `P`.
`by_cases` and `by_contra` split on whether that number is zero, so the proof uses no
excluded-middle step. The rules are:

- `True`, `False`, and `t = u` are decided by `1`, `0`, and `eqb t u`.
- `¬ A`, `A ∧ B`, `A ∨ B`, `A → B`, and `A ↔ B` combine the deciders of their parts with `bnot`,
  `band`, `bor`, and `bimp`.
- `x ≤ y` and `x < y` are decided by `leb x y` and `ltb x y`.
- `∀ i, i < n → A i` and `∃ i, i < n ∧ A i` are decided by `allBelow` and `anyBelow` applied to the
  decider of `A i`. The bound `n` must not mention `i`.
- A `DecidedBy`, `PredDecidedBy`, or `RelDecidedBy` hypothesis decides the corresponding
  proposition, predicate application `P x`, or relation application `R x y`.
- Any other defined predicate is opened by one definition, and the rules are tried again. A
  proposition inside a definition is therefore decided in the form in which it is written there:
  `x ≤ y` by `leb x y`, and a predicate that has a decider among the hypotheses by that decider.

A proposition that reduces to `t = 0` is split by `eq_zero_or_ne_zero t` without a decider, which
makes `by_cases` and `by_contra` available before `DecidedBy` is defined. The three tactics fail on
other quantified formulas and on predicate parameters without such a hypothesis.

`decide` supplies the premise of an induction theorem that asks for a test. The test is written
`_`, and the proof of the premise fixes it:

```lean
theorem strong_induction_eq (f g : Nat → Nat) :
    (∀ n, (∀ i, i < n → f i = g i) → f n = g n) → ∀ n, f n = g n := by
  exact strong_induction_of_bool (fun n => f n = g n) _ (by decide)
```

With `induction … using`, described below, the predicate is read from the goal as well.

When the test is written, `decide` closes the goal if the built number equals it by definition.

## Rewriting and unfolding

`rw [r₁, r₂, ...]` applies a sequence of rewrite rules to the goal, then attempts to close a
resulting equality goal by beta-only reflexivity. Append `at h` to rewrite inside the local
hypothesis `h`, replacing `h` in place while keeping its name and context position.

```lean
theorem add_right_comm : ∀ x y z, x + y + z = x + z + y := by
  intro x y z
  rw [add_assoc, add_assoc, add_comm y z]
```

Each rule in the list has one of these forms:

- `e`: rewrite left-to-right with the proof `e` of a numerical equality `a = b` or of an
  equivalence `A ↔ B`. If `e` is universally quantified, the tactic inspects the numerical
  subterms of the target for an equality, or its subformulas for an equivalence, and instantiates
  `e` from the first one that matches its left-hand side.
- `← e`: rewrite right-to-left with `e`, matching against its right-hand side and replacing
  matches with its left-hand side.
- `f`: when `f` resolves to a global function or predicate definition (with no local binding of the
  same name), unfold the first matching application of `f` and all other occurrences of that same
  application, reducing exposed lambda applications and head `let` bindings.

Equality matching compares subterms up to beta reduction and ignores binder names. Definitions,
`let` bindings, primitive-recursion equations, and eta expansion keep their written form during
matching so that individual steps remain predictable. Once a rule instance `a = b` is chosen, all
occurrences of `a` in the target (including occurrences beneath binders) are replaced by `b` using
equality substitution (`eq_subst`) and symmetry (`eq_symm`). Every inferred argument of the rule
must be well-scoped in the goal's context; introduce quantified variables with `intro` before
rewriting subterms that depend on them.

An equivalence rule follows the same contract with formulas in place of numbers. The tactic looks
for a subformula that matches `A`, from the outside in, and replaces every occurrence of that
instance by `B`. The search and the replacement pass through implications, conjunctions,
disjunctions, and quantifiers, which covers negations and equivalences as well. Formulas inside
the arguments of a defined predicate stay as written; unfold the definition to rewrite there. The
proof uses the congruence theorems of `Library.Logic` (`imp_congr`, `and_congr`, `or_congr`,
`forall_congr`, `exists_congr`). Implicit parameters of a rule, such as the formulas `P` and `Q`
of `and_comm`, are inferred from the occurrence.

The statement of a rule is read as written. A fact `d : DecidedBy P b` serves as a rule through
`DecidedBy.ne_zero_iff d`, which states `¬ b = 0 ↔ P`, or `DecidedBy.eq_zero_iff d`, which states
`b = 0 ↔ ¬ P`. For example, `rw [DecidedBy.ne_zero_iff (decidedBy_eqb _ _)] at h` turns
`h : ¬ eqb x y = 0` into `h : x = y`.

```lean
theorem lt_succ_of_le_and (P : Prop) : ∀ x y, P ∧ x ≤ y → P ∧ x < S y := by
  intro x y h
  rw [lt_succ]
  exact h

theorem le_of_lt_succ : ∀ x y, x < S y → x ≤ y := by
  intro x y h
  rw [lt_succ] at h
  exact h
```

Definition unfolding only works forward. To fold an expression back into a definition, rewrite with
an equality theorem (for example, `rw [← add_succ]`).

## Induction and local bindings

The induction module provides tactics for quantifier-free induction, local definitions, and
definitional target changes:

| Tactic | Action |
| --- | --- |
| `induction n with k ih` | Refine the goal by induction on `n`, producing a base goal for `0` and a step goal with predecessor `k` and induction hypothesis `ih`. |
| `induction x₁ … xₖ using e` | Apply an induction theorem to the goal, read as a predicate of the variables `x₁ … xₖ`, and leave its remaining premises as goals. `with x y …` names what the cases introduce. |
| `have h : P := e`, `have h := e` | Add a proved local hypothesis `h` to the context for the remainder of the goal. |
| `let x : T := v`, `let x := v` | Define a local number, function, predicate, or proof `x` in the context. Replace `x` with `_` for an anonymous check. |
| `change P` | Replace the goal target with `P`, checking that `P` is definitionally equal to the current target. |

```lean
theorem sub_self : ∀ x, x - x = 0 := by
  intro x
  induction x with k ih
  · rfl
  · rw [succ_sub_succ, ih]
```

`induction` has one form, `induction x₁ … xₖ (using e)? (with …)?`.

- Without `using`, the principle is the built-in rule. It takes one number, its goals are the
  case for `0` and the case for a successor, and the goal must be quantifier-free.
- With `using e`, the principle is a theorem whose statement ends in `∀ y₁ … yₖ, P y₁ … yₖ` for a
  predicate parameter `P`. The tactic fills `P` with the goal. `e` is the theorem with the
  arguments it takes before its remaining premises, in the order of the statement and without the
  predicate. Each `xᵢ` is an introduced variable. A hypothesis that mentions one of them must
  still be in the goal, so that it is part of the predicate.
- `with x y …` gives names, in order, to the variables and hypotheses that the cases introduce.
  For the built-in rule the case for `0` introduces none, and the successor case introduces its
  variable and the induction hypothesis. When the names run out, the rest stays in the goal for
  `intro`.
- The cases are separate goals, usually proved with bullets.

```lean
theorem le_subst (h : Nat → Nat) : ∀ L, (∀ n, var L n ≤ h n) → ∀ s, s ≤ subst h L s := by
  intro L hv s
  induction s using induction_of_bool _ L (by decide)
  · intro j hj
    ...
```

Here `induction_of_bool` asks for a test that decides the predicate. The test is written `_`, and
`(by decide)` proves that it decides the predicate, which fixes the test.

## Existential induction and witness compilation

When a goal has the existential form `∃ w, R x₁ … xₖ w` for a quantifier-free relation `R`,
`sigma_induction` proves it by compiling constructive proofs of its cases into numerical witness
functions. The cases are bullets that belong to the tactic.

```lean
sigma_induction n with k ih
· ...
· ...
```

- `sigma_induction n` uses primitive recursion on the number `n`. The first case is
  `∃ w, R 0 w`. In the second, `k` is the predecessor, `ih : ∃ w, R k w`, and the goal is
  `∃ w, R (S k) w`.
- `sigma_induction x₁ … xₖ using e` uses a theorem that a recursion keeps a predicate `P`: its
  statement ends in `∀ y₁ … yₖ, P y₁ … yₖ t`, where `t` is built from function parameters of the
  theorem, and each case is a premise that ends in `P s (W v₁ … vₘ)` for one of those function
  parameters `W` and the variables `v₁ … vₘ` of the premise. `covrec_induction` and
  `Primrec.Code.fold_induction` are of this form. The tactic reads the goal as `P`, and `e` is the
  theorem followed by its other arguments. Each case is shown as its premise with the witness
  replaced by `∃`.
- `with x y …` names what the cases introduce, in order.
- A case must construct its witness from explicit existential introductions, local `let`/`have`
  bindings, existential eliminations (`rcases`), equality transport (`rw` or `eq_subst`), falsity
  elimination, or previously compiled theorems.

```lean
theorem rep_total (e : Nat) : (PA ⊢ isTotal (rep e)) := by
  sigma_induction e using Primrec.Code.fold_induction _ (by decide)
  · exact isTotal_rep_zero
  ...
  · exact fun f g a b => isTotal_rep_rec_of_isProofOf f g a b
```

### Sharing witnesses with `extract_witness`

Inside a `pra ... end` block, the command

```lean
extract_witness thm₁ thm₂ ...
```

compiles each named theorem `thm` into two checked PRA declarations:

- `thm.witness`: a function taking the theorem's universal numerical arguments and the witnesses of
  any existential premises.
- `thm.witness_correct`: a theorem proving that `thm.witness` satisfies the existential matrix
  whenever the premises hold. For example, a theorem of type
  `∀ x, (∃ u, Q x u) → ∃ v, R x v` produces `thm.witness : Nat → Nat → Nat` and
  `thm.witness_correct : ∀ x u, Q x u → R x (thm.witness x u)`.

When a `sigma_induction` branch or another compiled proof uses an existential theorem from the
current module, the compiler extracts `thm.witness` and `thm.witness_correct` automatically (or
unfolds the theorem in place when its witness is a single variable or function call and its proof
has at most 128 inference steps). To reuse a compiled witness across module imports without
unfolding the theorem in downstream modules, place `extract_witness thm` at the end of the module
that defines `thm`.

### Fixing witnesses before an induction

When a branch proof uses an existential fact `h : ∃ p, Q p` that does not depend on the induction
variable, scoped extraction opens `h` once before the induction and passes the same `p` to every
step. For `step : ∀ x, ∃ y, R x y`, `step.scopedWitness p x` takes `p` as a fixed parameter, and
`step.scopedWitness_correct p` proves `Q p → ∀ x, R x (step.scopedWitness p x)`. Both ordinary and
scoped witness pairs can be extracted for the same theorem.

```lean
extract_scoped_witness left_step right_step
```

Extraction reuses published ordinary witnesses and shares other existential facts whose witness
conditions are quantifier-free and whose arguments stay fixed across steps (including arguments
built from the step's leading numerical declaration parameters). In the calling proof,
`obtain_witness` opens the shared facts and specializes the functions and correctness proofs.

```lean
  obtain_witness
    leftFn, leftCorrect from left_step
    rightFn, rightCorrect from right_step
```

In the resulting goal, each distinct shared fact has been opened once, and the requested function
definitions and correctness hypotheses are in scope. When a step has leading numerical declaration
parameters, `obtain_witness (t) f, hf from step` supplies them once for all bindings. See
[Witness/Scoped.lean](Witness/Scoped.lean) for the sharing rule and generated signatures.

## Metaprogramming support

`Construction` and `Marker` provide building blocks for custom tactic modules:

- `numeral` and `numeralValue?` convert between Lean `Nat` values and PRA successor numerals.
- `applyDefinition`, `getAppFnArgs`, `applyTheorem`, and `projectTheorem` assemble and inspect Core
  applications and theorem instantiations.
- `mkEqSymm`, `mkEqTrans`, and `mkEqCongr` construct equality proofs from `eq_symm`, `eq_trans`,
  and `eq_congr`.
- `mapProof` and `shiftProof` traverse Core proof trees while tracking numerical and hypothesis
  binder depths.
- `proveArithmeticLe` proves numerical inequalities `a ≤ b` built from numerals, addition,
  multiplication, successor, and pairing.
- `sequenceCode` and `tupleCode` build Core terms for `Sequence` lists and nested `pair` tuples.
- `publishChecked` runs the Core declaration checker on a generated declaration (using common
  subterm sharing) and registers it with its source location.
- `markName`, `markedName?`, and `unmarked` wrap and inspect identity `let` bindings
  (`let h := t; h`) so tactics and custom goal printers can preserve user-chosen names inside
  numerical terms.
