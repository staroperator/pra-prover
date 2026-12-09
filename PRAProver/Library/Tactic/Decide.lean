module

public meta import PRAProver.Library.Tactic.Logic

/-!
# Case splits and proofs by contradiction in PRA

`by_cases`, `by_contra`, and `decide` work on a proposition that a number decides. They build the
number and a proof of `DecidedBy P b` from the shape of `P`. `by_cases` and `by_contra` split on
whether the number is zero, so the resulting proof has no excluded-middle step.

- `by_cases h : P` splits the goal into the cases `h : P` and `h : ¬ P`.
- `by_contra h` replaces the goal `P` by `False` under the hypothesis `h : ¬ P`. Bare `by_contra`
  chooses a fresh hypothesis name.
- `by_cases (classical := true) h : P` and `by_contra (classical := true) h` accept every
  proposition `P` and use the excluded-middle rule `lem P`.
- `decide` proves `DecidedBy`, `PredDecidedBy`, and `RelDecidedBy` goals, including under leading
  `∀` quantifiers. When the elaborator must infer the deciding number, as in
  `strong_induction_of_bool P _ (by decide)`, `decide` supplies the number built by the rules.

The rules that build a decider are listed at `findDecider`. The tactics fail when no rule applies.
-/

public meta section

namespace PRAProver.Library.Tactic

open Lean Elab PRAProver.Surface PRAProver.Surface.Tactic

/-- Split on a decidable proposition using its numerical test. -/
syntax (name := byCasesTac) "by_cases " ident " : " praExpr : praTactic
/-- Split on a proposition using excluded middle when `classical := true`. -/
syntax (name := byCasesClassicalTac) "by_cases " "(" &"classical" " := " (&"true" <|> &"false") ")"
  ident " : " praExpr : praTactic
/-- Prove a decidable goal by assuming its negation and deriving `False`. -/
syntax (name := byContraTac) "by_contra" (ppSpace colGt ident)? : praTactic
/-- Assume the negation of the goal using excluded middle when `classical := true`. -/
syntax (name := byContraClassicalTac) "by_contra " "(" &"classical" " := "
  (&"true" <|> &"false") ")" (ppSpace colGt ident)? : praTactic
/-- Close a decidability goal by building and checking a numerical test. -/
syntax (name := decideTac) "decide" : praTactic

open Metavariable in
/-- Apply the theorem `name` to schema arguments, numbers, and premise proofs, in this order. -/
private def applyRule (name : Name) (predicates : List Predicate) (terms : List Metavariable.Term)
    (premises : List Proof := []) : Proof :=
  premises.foldl .impElim (terms.foldl .forallElim (.theoremE name [] predicates))

open Metavariable in
/-- Apply the numerical function `name` to `arguments`. -/
private def applyFunction (name : Name) (arguments : List Metavariable.Term) : Metavariable.Term :=
  arguments.foldl .app (.definition name [])

open Metavariable in
/-- Split an applied predicate into its head and numerical arguments. -/
private def predicateApp : Predicate → Predicate × List Metavariable.Term
  | .app f a => let (head, arguments) := predicateApp f; (head, arguments ++ [a])
  | p => (p, [])

open Metavariable in
/-- `findDecider tactic goal p` returns a number `b` and a proof of `DecidedBy p b` in `goal`, or
fails with `tactic` as the tactic name when no rule applies. It first searches the hypotheses of
`goal`, and then matches the outer connective of `p` to combine deciders for the subformulas:

- a `DecidedBy`, `PredDecidedBy`, or `RelDecidedBy` hypothesis supplies its deciding number or
  function application;
- `True`, `False`, and `t = u` use `1`, `0`, and `eqb t u`;
- `¬ A`, `A ∧ B`, `A ∨ B`, and `A → B` use `bnot`, `band`, `bor`, and `bimp`, respectively;
- `x ≤ y` and `x < y` use `leb x y` and `ltb x y`;
- `∀ i, i < n → A i` and `∃ i, i < n ∧ A i` use `allBelow` and `anyBelow` on the decider of `A i`;
- any other defined predicate is unfolded by one step, and `findDecider` runs again on the result.

Unfolding one definition at a time lets the rules match a proposition inside a definition in the
form written there: `x ≤ y` inside a defined predicate uses `leb x y`, and a predicate with a
decider in the context matches that hypothesis before its own definition is unfolded. Other
quantified formulas and predicate parameters without a matching hypothesis have no rule. -/
private partial def findDecider (tactic : String) (goal : Goal) (p : Predicate) :
    TacticM (Metavariable.Term × Metavariable.Proof) := do
  for (type, i) in goal.context.proofs.zipIdx do
    match type, p with
    | .definition `DecidedBy [b] [q], _ => if q == p then return (b, .hyp i)
    | .definition `PredDecidedBy [f] [q], .app head x =>
      if q == head then return (.app f x, .forallElim (.hyp i) x)
    | .definition `RelDecidedBy [f] [q], .app (.app head x) y =>
      if q == head then return (.app (.app f x) y, .forallElim (.forallElim (.hyp i) x) y)
    | _, _ => pure ()
  match p with
  | .true => return (.app .succ .zero, applyRule `DecidedBy.true [] [])
  | .false => return (.zero, applyRule `DecidedBy.false [] [])
  | .equal t u => return (applyFunction `eqb [t, u], applyRule `decidedBy_eqb [] [t, u])
  | .imp q .false =>
    let (a, d) ← findDecider tactic goal q
    return (applyFunction `bnot [a], applyRule `DecidedBy.not [q] [a] [d])
  | .imp q r =>
    let (a, d) ← findDecider tactic goal q
    let (b, e) ← findDecider tactic goal r
    return (applyFunction `bimp [a, b], applyRule `DecidedBy.imp [q, r] [a, b] [d, e])
  | .and q r =>
    let (a, d) ← findDecider tactic goal q
    let (b, e) ← findDecider tactic goal r
    return (applyFunction `band [a, b], applyRule `DecidedBy.and [q, r] [a, b] [d, e])
  | .or q r =>
    let (a, d) ← findDecider tactic goal q
    let (b, e) ← findDecider tactic goal r
    return (applyFunction `bor [a, b], applyRule `DecidedBy.or [q, r] [a, b] [d, e])
  | .all (.lam name (.imp bound body)) =>
    belowBound name bound body `PredDecidedBy.forall_lt `allBelow
  | .ex (.lam name (.and bound body)) =>
    belowBound name bound body `PredDecidedBy.exists_lt `anyBelow
  | _ => atom
where
  /-- Report that no rule applies to `p`. -/
  noDecider : TacticM (Metavariable.Term × Metavariable.Proof) := do
    let shown ← delabPredicate goal.names
      (Core.betaReducePredicate goal.maxDepth (goal.projection.encodePredicate p))
    let classical := if tactic == "decide" then "" else s!", or use `{tactic} (classical := true)`"
    throwError "{tactic} found no number that decides `{← formatSyntax `praExpr shown}`; \
      supply a hypothesis of `DecidedBy`{classical}"
  /-- Decide a quantifier whose variable is bounded by `bound`, which must be `i < n` for the
  bound variable `i` and a number `n` that does not mention `i`. -/
  belowBound (name : Core.BinderInfo) (bound body : Predicate) (rule function : Name) :
      TacticM (Metavariable.Term × Metavariable.Proof) := do
    let (.definition `LT [] [], [.bvar 0, shifted]) := predicateApp bound | noDecider
    let n := shifted.subst0 .zero
    unless n.shift == shifted do return ← noDecider
    let inner := { goal with
      context := goal.context.pushLocal
      names := { goal.names with locals := name.name :: goal.names.locals } }
    let (t, d) ← findDecider tactic inner body
    let f : Metavariable.Term := .lam name.name t
    let q : Predicate := .lam name body
    let motive : Predicate :=
      .lam name (.definition `DecidedBy [.app f.shift (.bvar 0)] [.app q.shift (.bvar 0)])
    return (.app (.definition function [f]) n,
      .forallElim (.impElim (.theoremE rule [f] [q]) (.forallIntro name.name motive d)) n)
  /-- Decide an order relation by its test, and any other defined predicate by its definition. -/
  atom : TacticM (Metavariable.Term × Metavariable.Proof) := do
    match predicateApp p with
    | (.definition `LE [] [], [x, y]) =>
      return (applyFunction `leb [x, y], applyRule `decidedBy_leb [] [x, y])
    | (.definition `LT [] [], [x, y]) =>
      return (applyFunction `ltb [x, y], applyRule `decidedBy_ltb [] [x, y])
    | _ =>
      let .ok opened := Bridge.exposePredicate goal.projection goal.maxDepth goal.environment p
        | noDecider
      let opened := Bridge.betaReducePredicate goal.projection goal.maxDepth opened
      if opened == p then noDecider else findDecider tactic goal opened

open Metavariable in
/-- Prove `p ∨ ¬ p` with a decider built by `findDecider`. A proposition that reduces to `t = 0`
uses `eq_zero_or_ne_zero t`, which needs no decider. -/
private def decidedCases (tactic : String) (goal : Goal) (p : Predicate) :
    TacticM Metavariable.Proof := do
  match ← headPredicate goal p with
  | .equal t .zero => return applyRule `eq_zero_or_ne_zero [] [t]
  | _ =>
    let (b, d) ← findDecider tactic goal p
    return applyRule `DecidedBy.em [p] [b] [d]

/-- Introduce the hypothesis `h` in the first goal, attaching editor information to `h`. -/
private def introHypothesis (h : Ident) : TacticM Unit := do
  let binder ← `(praFunBinder| $h:ident)
  let binder : TSyntax `praFunBinder := ⟨binder.raw.setInfo h.raw.getHeadInfo⟩
  Tactic.refine (← `(praExpr| fun $binder:praFunBinder => ?_))

open Metavariable in
/-- Split the first goal into the cases `h : p` and `h : ¬ p`. -/
private def byCases (classical : Bool) (h : Ident) (p : TSyntax `praExpr) : TacticM Unit := do
  if classical then
    return ← Tactic.refine (← `(praExpr| or_elim (lem $p)
      (fun $h:ident => ?_) (fun $h:ident => ?_)))
  let goal ← getGoal
  let .or q notQ ← Tactic.infer (← `(praExpr| lem $p)) | throwError "by_cases expects a proposition"
  let cases ← decidedCases "by_cases" goal q
  Tactic.applyProof (.impElim (.orElim q notQ goal.target) cases)
    [.imp q goal.target, .imp notQ goal.target]
  let yes :: no :: rest ← get | throwError "by_cases lost its goals"
  let mut branches := []
  for branch in [yes, no] do
    set [branch]
    introHypothesis h
    branches := branches ++ (← get)
  set (branches ++ rest)

open Metavariable in
/-- Replace the goal `p` by `False` under the hypothesis `h : ¬ p`. The case `p` of the split
closes the goal, and the case `¬ p` contradicts the new goal's proof. -/
private def byContra (classical : Bool) (name : Option Ident) : TacticM Unit := do
  let goal ← getGoal
  let h := name.getD (mkIdent (goal.names.freshName "h" `h))
  let p := goal.target
  let notP : Predicate := .imp p .false
  let refuted : Predicate := .imp notP .false
  if classical then
    Tactic.applyProof (.theoremE `dne [] [p]) [refuted]
  else
    let cases ← decidedCases "by_contra" goal p
    let holds : Metavariable.Proof := .impIntro `h p (.impIntro `k refuted (.hyp 1))
    let fails : Metavariable.Proof := .impIntro `h notP
      (.impIntro `k refuted (.impElim (.falseElim p) (.impElim (.hyp 0) (.hyp 1))))
    Tactic.applyProof
      (.impElim (.impElim (.impElim (.orElim p notP (.imp refuted p)) cases) holds) fails) [refuted]
  introHypothesis h

open Metavariable in
/-- `decide` closes a `DecidedBy p b`, `PredDecidedBy P f`, or `RelDecidedBy R f` goal (including
under leading universal quantifiers) using the number and proof that `findDecider` builds for `p`.
It unfolds `PredDecidedBy` and `RelDecidedBy` and introduces leading universal variables before
calling `findDecider`. When `b` contains metavariables, unification assigns it the constructed
number; when `b` is already given, `b` must be definitionally equal to the constructed number. -/
private partial def decide : TacticM Unit := do
  let goal ← getGoal
  match Bridge.betaReducePredicate goal.projection goal.maxDepth goal.target with
  | .definition `DecidedBy [b] [p] =>
    let p := Bridge.betaReducePredicate goal.projection goal.maxDepth p
    let (built, proof) ← findDecider "decide" goal p
    try
      Tactic.close proof
    catch ex =>
      if ex.isInterrupt || !b.isComplete then throw ex
      let shown (t : Metavariable.Term) : TacticM Format := do
        formatSyntax `praExpr (← delabTerm goal.names (goal.projection.encodeTerm t))
      throwError "decide builds the number `{← shown built}` for this proposition, and the goal \
        states `{← shown b}`; the two numbers are not equal by definition"
  | target@(.definition `PredDecidedBy _ _) | target@(.definition `RelDecidedBy _ _) =>
    let .ok opened := Bridge.exposePredicate goal.projection goal.maxDepth goal.environment target
      | throwError "decide could not open the decision predicate"
    Tactic.change opened
    decide
  | .all (.lam name _) =>
    introHypothesis (mkIdent (goal.names.freshName "x" name.name))
    decide
  | _ => throwError "decide expects a goal of the form `DecidedBy P b`"

/-- Elaborate case splits, proofs by contradiction, and proofs of `DecidedBy`. -/
@[pra_tactic byCasesTac, pra_tactic byCasesClassicalTac, pra_tactic byContraTac,
  pra_tactic byContraClassicalTac, pra_tactic decideTac]
def evalDecide : Tactic := fun stx => do
  match stx with
  | `(praTactic| decide) => decide
  | `(praTactic| by_cases $h:ident : $p:praExpr) => byCases false h p
  | `(praTactic| by_cases (classical := true) $h:ident : $p:praExpr) => byCases true h p
  | `(praTactic| by_cases (classical := false) $h:ident : $p:praExpr) => byCases false h p
  | `(praTactic| by_contra $[$name:ident]?) => byContra false name
  | `(praTactic| by_contra (classical := true) $[$name:ident]?) => byContra true name
  | `(praTactic| by_contra (classical := false) $[$name:ident]?) => byContra false name
  | _ => throwUnsupportedSyntax

end PRAProver.Library.Tactic
