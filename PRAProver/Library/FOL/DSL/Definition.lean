module

public meta import PRAProver.Library.FOL.DSL.Reduction

/-!
# FOL definitions

`fol_def` gives a name to a term or a formula. The name stands for a PRA function from the
definition's parameters and ordinary arguments to a syntax code. `Nat`, `term of n`, and
`formula of n` can appear as ordinary input types. Contextual syntax inputs carry their
surrounding variables, which are transported when entering a binder.

A result written `term of n` or `formula of n` is one code with `n` places. The places are the
variables `0`, …, `n - 1` of the code, and the variables from `n` on are its context. A lambda
after `:=` names the places inside the body; the last name is the place of index `0`. Without
the lambda, the body is a value with `n` places: another definition, a partial application, or
a `${...}` expression whose author determines the layout of the places and the context. A use
`D(a₁, …, aₙ)` fills the places by the substitution
`consSubst aₙ (… (consSubst a₁ (shiftSubst L 0)))`.

A result written with arrows, such as `term → term → formula`, is a PRA function of its term
arguments, and a use `D a b` applies that function.

For supported bodies the command proves how substitution acts on the definition. For a
definition `D` with places, the theorem `D.subst` states how a substitution of the context acts
on the code: the substitution, lifted past the places, moves into the parameters of the
definition. Tactics use this theorem to carry a defined formula through instantiation and
shifting without opening it. A definition whose body has a shape the proof does not cover has
no substitution theorem and is unfolded when needed. Registered calculation and substitution
equations allow computational constructors to stay symbolic.

The docstring of the generated PRA function ends with the definition as written in first-order
syntax, so its numerical code can be compared with the source.

- `proveSubstitution` proves the substitution theorem of a definition.
- `elaborateDefinition` elaborates `fol_def`.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open PRAProver.Library.Tactic.Construction

open Lean hiding Term

open Lean.Elab Lean.Elab.Command PRAProver.Surface

open PRAProver.Core

/-- The language and ambient substitution of the theorem being proved. -/
private structure SubstitutionGoal where
  language : Term
  f : Term
  parameters : List (Term × SyntaxParameter)

private abbrev SubstitutionM := ReaderT SubstitutionGoal (StateRefT (List Term) CommandElabM)

private def lifted (k : Nat) : SubstitutionM Term := do
  let g ← read
  return applyDefinition `FOL.liftSubst [g.language, numeral k] [g.f]

private def less (a b : Term) : CommandElabM Proof := do
  let h ← calculateClosedEquality (applyDefinition `ltb [a, b]) (numeral 1)
  return .impElim (← projectTheorem false `ltb_eq_one [a, b]) h

/-- From proofs of `old = new` for each entry, a proof of `build olds = build news`. The entries
contain no loose bound variables. -/
private def congruence (build : List Term → Term) (steps : List (Term × Term × Proof)) :
    Proof := Id.run do
  let olds := steps.map (·.1)
  let news := steps.map (·.2.1)
  let source := build olds
  let mut current := source
  let mut proof := Proof.forallElim .eqRefl source
  for ((old, new, step), i) in steps.zipIdx do
    if old == new then continue
    let hole := build (news.take i ++ [Term.bvar 0] ++ olds.drop (i + 1))
    let next := build (news.take (i + 1) ++ olds.drop (i + 1))
    let p := mkEqCongr (.lam `x hole) old new step
    proof := if current == source then p else mkEqTrans source current next proof p
    current := next
  return proof

private def substitutedTerm (f L t : Term) : Term :=
  applyDefinition `FOL.Term.subst [L, t] [f]

private def substitutedFormula (f L A : Term) : Term :=
  applyDefinition `FOL.Formula.subst [L, A] [f]

mutual

/-- Transport the application `info.name fs` of a definition without a substitution theorem by
opening it one step. When the substitution leaves the opened body unchanged, as for a closed
sentence such as a fixed point built from a program code, the result is the application itself.
Its equation with the opened body holds by unfolding, so the proof uses reflexivity there. Any
other application is reported as unsupported. -/
private partial def substOpened (k : Nat) (info : DefinitionInfo) (fs : List Term) :
    SubstitutionM (Term × Proof) := do
  let g ← read
  let s ← lifted k
  let source := info.apply fs
  let (.definition name parameters, args) := getAppFnArgs source |
    throwError "`{info.name}` has no substitution theorem"
  let some (.function d) := (Surface.CoreEnvironment.getState (← getEnv)).lookup name |
    throwError "`{info.name}` has no substitution theorem"
  let opened := Core.betaReduceTerm (← Surface.getMaxDepth)
    (args.foldl .app (d.body.instantiate parameters))
  let operation := if info.isFormula then substitutedFormula else substitutedTerm
  let (result, proof) ← if info.isFormula then substFormula k opened else substTerm k opened
  unless result == opened do throwError "`{info.name}` has no substitution theorem"
  let substituted := operation s g.language
  -- The recursive formula proof starts at `substWithDepth`; the caller expects `subst`.
  let proof := if info.isFormula then
    let atDepth := applyDefinition `FOL.Formula.substWithDepth [g.language, opened, numeral k]
      [applyDefinition `FOL.liftSubst [g.language] [g.f]]
    let ordinary := substituted opened
    let eq := applyTheorem `FOL.Formula.substWithDepth_liftSubst
      [g.language, opened, numeral k] [g.f]
    mkEqTrans ordinary atDepth opened (mkEqSymm atDepth ordinary eq) proof
  else proof
  return (source, mkEqTrans (substituted source) (substituted opened) source
    (.forallElim .eqRefl (substituted source))
    (mkEqTrans (substituted opened) opened source proof (.forallElim .eqRefl opened)))

/-- Apply the substitution theorem of the definition `info` to its application `info.name fs`
beneath `k` binders. The proof states `Term.subst s L t = result` for a term definition and
`Formula.subst s L t = result` for a formula definition, where `s` is the lifted
substitution. -/
private partial def substDefinition (k : Nat) (info : DefinitionInfo) (fs : List Term) :
    SubstitutionM (Term × Proof) := do
  let g ← read
  if info.substitution.isNone then return ← substOpened k info fs
  -- The theorem of a definition with `n` places describes a substitution lifted past them, so
  -- the parameters are moved at the depth outside the places.
  let places := info.resultArity
  unless places ≤ k do
    throwError "`{info.name}` has {places} places and is used beneath {k} binders"
  let (result, proof) ← substDefinitionAt (k - places) info fs
  if places == 0 then return (result, proof)
  -- The caller's substitution is lifted once past all `k` binders.
  let outer := applyDefinition `FOL.liftSubst [g.language, numeral places] [← lifted (k - places)]
  let canonical ← lifted k
  let operation := if info.isFormula then substitutedFormula else substitutedTerm
  let congr := if info.isFormula then `FOL.Formula.subst_congr else `FOL.Term.subst_congr
  let source := operation outer g.language (info.apply fs)
  let target := operation canonical g.language (info.apply fs)
  let same := Proof.forallElim (applyTheorem congr [g.language] [outer, canonical]
    [applyTheorem `FOL.liftSubst_liftSubst [g.language, numeral places, numeral (k - places)]
      [g.f]]) (info.apply fs)
  return (result, mkEqTrans target source result (mkEqSymm source target same) proof)

/-- Apply the substitution theorem of the definition `info` to `info.name fs`, where `k` is the
number of binders outside the places of the definition. For a definition with `n` places the
proof states `subst (liftSubst s L n) L t = result` with `s` the substitution lifted past `k`
binders; without places it states `subst s L t = result`. -/
private partial def substDefinitionAt (k : Nat) (info : DefinitionInfo) (fs : List Term) :
    SubstitutionM (Term × Proof) := do
  let g ← read
  let some theoremName := info.substitution |
    throwError "`{info.name}` has no substitution theorem"
  let places := info.resultArity
  let s ← lifted k
  let values := fs
  let mut steps := []
  for (value, i) in values.zipIdx do
    if let some p := info.syntaxAt? i then
      let depth := k + p.arity
      let (result, proof) ← if p.isFormula then substFormula depth value else substTerm depth value
      let canonical := applyDefinition `FOL.liftSubst [g.language, numeral depth] [g.f]
      let nested := if p.arity == 0 then s else
        applyDefinition `FOL.liftSubst [g.language, numeral p.arity] [s]
      let operation := if p.isFormula then substitutedFormula else substitutedTerm
      let congr := if p.isFormula then `FOL.Formula.subst_congr else `FOL.Term.subst_congr
      let equal := if p.arity == 0 then Proof.forallElim .eqRefl (operation s g.language value)
        else .forallElim (applyTheorem congr [g.language] [nested, canonical]
          [applyTheorem `FOL.liftSubst_liftSubst
            [g.language, numeral p.arity, numeral k] [g.f]]) value
      let proof := if p.isFormula then
          mkEqTrans (operation nested g.language value) (operation canonical g.language value)
            result equal
            (mkEqTrans (substitutedFormula canonical g.language value)
              (applyDefinition `FOL.Formula.substWithDepth [g.language, value, numeral depth]
                [applyDefinition `FOL.liftSubst [g.language] [g.f]]) result
              (mkEqSymm
                (applyDefinition `FOL.Formula.substWithDepth [g.language, value, numeral depth]
                  [applyDefinition `FOL.liftSubst [g.language] [g.f]])
                (substitutedFormula canonical g.language value)
                (applyTheorem `FOL.Formula.substWithDepth_liftSubst
                  [g.language, value, numeral depth] [g.f])) proof)
        else mkEqTrans (operation nested g.language value)
          (operation canonical g.language value) result equal proof
      steps := steps ++ [(p.transport g.language s value, result, proof)]
    else if info.termPositions.contains i then
      let (result, proof) ← substTerm k value
      steps := steps ++ [(substitutedTerm s g.language value, result, proof)]
    else steps := steps ++ [(value, value, .forallElim .eqRefl value)]
  let build := info.apply
  let applied := applyTheorem theoremName [] (s :: values)
  let operation := if info.isFormula then substitutedFormula else substitutedTerm
  let outer := if places == 0 then s else
    applyDefinition `FOL.liftSubst [g.language, numeral places] [s]
  let source := operation outer g.language (build values)
  let middle := build (steps.map (·.1))
  let result := build (steps.map (·.2.1))
  return (result, mkEqTrans source middle result applied (congruence build steps))

/-- Transport an application substitution and prove its action on every position. -/
private partial def substArguments (k : Nat) (values : Term) :
    SubstitutionM (Nat × Term × Proof) := do
  let g ← read
  let L := g.language
  let f ← lifted k
  match values with
  | .definition `FOL.consSubst [t, rest] =>
    let (t', pt) ← substTerm k t
    let (n, rest', pr) ← substArguments k rest
    return (n + 1, .definition `FOL.consSubst [t', rest'],
      applyTheorem `FOL.Term.subst_consSubst_liftSubst [L, numeral n, t, t']
        [f, g.f, rest, rest'] [pt, pr])
  | .definition `FOL.shiftSubst [_, count] =>
    unless count == numeral k do throwError "unexpected application context"
    return (0, values,
      applyTheorem `FOL.Term.subst_liftSubst_shiftSubst_comm [L, count] [g.f])
  | _ => throwError "unsupported application substitution"

/-- Transport the arguments that fill the places of a definition. The code of the definition
lives in the current scope, so the list ends with the identity `shiftSubst L 0`. -/
private partial def substPlaceArguments (k : Nat) (values : Term) :
    SubstitutionM (Nat × Term × Proof) := do
  let g ← read
  let L := g.language
  let f ← lifted k
  match values with
  | .definition `FOL.consSubst [t, rest] =>
    let (t', pt) ← substTerm k t
    let (n, rest', pr) ← substPlaceArguments k rest
    return (n + 1, .definition `FOL.consSubst [t', rest'],
      applyTheorem `FOL.Term.subst_consSubst_liftSubst [L, numeral n, t, t']
        [f, f, rest, rest'] [pt, pr])
  | .definition `FOL.shiftSubst [_, count] =>
    unless count == numeral 0 do
      throwError "the arguments of a definition with places belong to the current scope"
    return (0, values, applyTheorem `FOL.Term.subst_shiftSubst_zero_comm [L] [f])
  | _ => throwError "unsupported application substitution"

private partial def substApplication (k : Nat) (formula : Bool) (values p : Term) :
    SubstitutionM (Term × Proof) := do
  let g ← read
  -- A definition with places receives its arguments by a substitution in front of its code.
  if (g.parameters.lookup p).isNone then
    if let some (d, inputs) ← appliedDefinition? p then
      if d.resultArity > 0 && d.isFormula == formula then
        let operation := if formula then substitutedFormula else substitutedTerm
        let s ← lifted k
        let (count, values', pointwise) ← substPlaceArguments k values
        unless count == d.resultArity do
          throwError "`{d.name}` has {d.resultArity} places and receives {count} arguments"
        let liftedPlaces := applyDefinition `FOL.liftSubst [g.language, numeral count] [s]
        let (moved, movedProof) ← substDefinitionAt k d inputs
        let lemma := if formula then `FOL.Formula.subst_subst_of_eq
          else `FOL.Term.subst_subst_of_eq
        let source := operation s g.language (operation values g.language p)
        let middle := operation values' g.language (operation liftedPlaces g.language p)
        let final := operation values' g.language moved
        let first := Proof.forallElim (applyTheorem lemma [g.language]
          [s, values, values', liftedPlaces] [pointwise]) p
        return (final, mkEqTrans source middle final first
          (congruence (fun ts => operation values' g.language ts[0]!)
            [(operation liftedPlaces g.language p, moved, movedProof)]))
  let some parameter := g.parameters.lookup p |
    throwError "a code argument needs a syntax parameter type"
  let (arity, values', pointwise) ←
    match getAppFnArgs values with
    | (.definition `FOL.liftSubst [shift], [_, n]) => do
      let .definition `FOL.shiftSubst [_, count] := shift |
        throwError "expected a context embedding"
      let some arity := numeralValue? n | throwError "expected a numerical syntax arity"
      let some offset := numeralValue? count | throwError "expected a numerical context size"
      unless k == arity + offset do throwError "syntax context mismatch"
      pure (arity, values,
        applyTheorem `FOL.liftSubst_shift_comm [g.language, n, count] [g.f])
    | _ => substArguments k values
  unless parameter.isFormula == formula && parameter.arity == arity do
    throwError "syntax application kind or arity mismatch"
  let sourceSubstitution ← lifted k
  let liftedParameter := applyDefinition `FOL.liftSubst [g.language, numeral arity] [g.f]
  let transformed := parameter.transport g.language g.f p
  let operation := if formula then substitutedFormula else substitutedTerm
  let result := operation values' g.language transformed
  let lemma := if formula then `FOL.Formula.subst_subst_of_eq
    else `FOL.Term.subst_subst_of_eq
  let proof := .forallElim (applyTheorem lemma [g.language]
    [sourceSubstitution, values, values', liftedParameter] [pointwise]) p
  if arity > 0 then return (result, proof)
  let middle := operation values' g.language (operation liftedParameter g.language p)
  let unlift := if formula then applyTheorem `FOL.Formula.subst_congr [g.language]
      [liftedParameter, g.f] [applyTheorem `FOL.liftSubst_zero [g.language] [g.f]]
    else applyTheorem `FOL.Term.subst_congr [g.language]
      [liftedParameter, g.f] [applyTheorem `FOL.liftSubst_zero [g.language] [g.f]]
  return (result, mkEqTrans (operation sourceSubstitution g.language
    (operation values g.language p)) middle result proof
      (congruence (fun ts => operation values' g.language ts[0]!)
        [(operation liftedParameter g.language p, transformed, .forallElim unlift p)]))

/-- Substitute into the term `t` of a definition body beneath `k` binders. The proof states
`Term.subst (liftSubst f L k) L t = result`. -/
private partial def substTerm (k : Nat) (t : Term) : SubstitutionM (Term × Proof) := do
  let g ← read
  let L := g.language
  let s ← lifted k
  let source := substitutedTerm s L t
  let (head, args) := getAppFnArgs t
  match head, args with
  | .definition `FOL.Term.var [], [_, j] =>
    let some n := numeralValue? j | throwError "unsupported variable position"
    unless n < k do throwError "a definition body refers to a position outside its binders"
    let lt ← less j (numeral k)
    return (t, mkEqTrans source (.app s j) t (applyTheorem `FOL.Term.subst_var [L, j] [s])
      (applyTheorem `FOL.liftSubst_of_lt [L, numeral k, j] [g.f] [lt]))
  | .definition `FOL.Term.const [], [_, j] =>
    let hj ← (constantProof L j).run' {}
    return (t, applyTheorem `FOL.Term.subst_const [L, j] [s] [hj])
  | .definition `FOL.Term.app [], [_, j, xs] =>
    let hj ← (symbolProof L j).run' {}
    let arity ← (calculate (applyDefinition `FOL.Language.functionSymbolArity [L, j])).run' {}
    match numeralValue? arity.value, getAppFnArgs xs with
    | some 1, _ =>
      let build (ts : List Term) := applyDefinition `FOL.Term.app [L, j, ts[0]!]
      let (x, px) ← substTerm k xs
      let middle := build [substitutedTerm s L xs]
      return (build [x], mkEqTrans source middle (build [x])
        (applyTheorem `FOL.Term.subst_app_one [L, j, xs] [s] [hj, arity.proof])
        (congruence build [(substitutedTerm s L xs, x, px)]))
    | some 2, (.definition `pair [], [x, y]) =>
      let build (ts : List Term) :=
        applyDefinition `FOL.Term.app [L, j, applyDefinition `pair [ts[0]!, ts[1]!]]
      let (x', px) ← substTerm k x
      let (y', py) ← substTerm k y
      let middle := build [substitutedTerm s L x, substitutedTerm s L y]
      return (build [x', y'], mkEqTrans source middle (build [x', y'])
        (applyTheorem `FOL.Term.subst_app_two [L, j, x, y] [s] [hj, arity.proof])
        (congruence build [(substitutedTerm s L x, x', px), (substitutedTerm s L y, y', py)]))
    | some n, _ =>
      let arityTerm := applyDefinition `FOL.Language.functionSymbolArity [L, j]
      let f := applyDefinition `FOL.Term.subst [L] [s]
      let app (xs : Term) := applyDefinition `FOL.Term.app [L, j, xs]
      let mapped (n : Term) := app (applyDefinition `Tuple.map [n, xs] [f])
      let (xs', proof) ← substTuple k n xs
      let counted := mkEqTrans source (mapped arityTerm) (mapped arity.value)
        (applyTheorem `FOL.Term.subst_app [L, j, xs] [s] [hj])
        (congruence (fun ts => mapped ts[0]!) [(arityTerm, arity.value, arity.proof)])
      return (app xs', mkEqTrans source (mapped arity.value) (app xs') counted
        (congruence (fun ts => app ts[0]!)
          [(applyDefinition `Tuple.map [arity.value, xs] [f], xs', proof)]))
    | _, _ => throwError "function arity did not reduce to a numeral"
  | .definition `FOL.Term.shift [], [_, count, x] =>
    unless k > 0 && count == numeral k do
      -- A shift of a bound variable past a binder is calculated to the moved variable first.
      let moved ← (calculate t).run' {}
      if moved.value == t then throwError "unexpected shift in a definition body"
      let (result, proof) ← substTerm k moved.value
      return (result, mkEqTrans source (substitutedTerm s L moved.value) result
        (congruence (fun ts => substitutedTerm s L ts[0]!) [(t, moved.value, moved.proof)]) proof)
    let .parameter _ := x | throwError "a shifted term must be a parameter of the definition"
    modify (x :: ·)
    return (applyDefinition `FOL.Term.shift [L, count, substitutedTerm g.f L x],
      applyTheorem `FOL.Term.subst_liftSubst_shift [L, count, x] [g.f])
  | .parameter _, [] =>
    let some p := g.parameters.lookup t | throwError "expected a term parameter"
    unless !p.isFormula && k == p.arity do throwError "unexpected term parameter context"
    modify (t :: ·)
    let result := p.transport L g.f t
    if k == 0 then
      return (result, applyTheorem `FOL.Term.subst_liftSubst_zero [L, t] [g.f])
    return (result, .forallElim .eqRefl result)
  | .definition `FOL.Term.subst [values], [_, p] =>
    substApplication k false values p
  | .definition name _, _ =>
    -- A registered closed term, such as a numeral, is unchanged by the substitution.
    if let some proof ← closedTermProof? (← read).language (← lifted k) t then return (t, proof)
    let some (info, values) ← appliedDefinition? t | throwError "unsupported term `{name}`"
    if info.isFormula then throwError "expected a term definition"
    substDefinition k info values
  | _, _ => throwError "unsupported term in a definition body"

/-- Substitute across an exact-arity tuple of terms, keeping its shape. -/
private partial def substTuple (k n : Nat) (xs : Term) : SubstitutionM (Term × Proof) := do
  let L := (← read).language
  let f := applyDefinition `FOL.Term.subst [L] [← lifted k]
  if n == 0 then
    return (numeral 0, applyTheorem `Tuple.map_zero [xs] [f])
  let source := applyDefinition `Tuple.map [numeral n, xs] [f]
  if n == 1 then
    let (x, proof) ← substTerm k xs
    return (x, mkEqTrans source (.app f xs) x (applyTheorem `Tuple.map_one [xs] [f]) proof)
  let (.definition `pair [], [x, rest]) := getAppFnArgs xs |
    throwError "expected a pair in a tuple of {n} terms"
  let (x', px) ← substTerm k x
  let (rest', pr) ← substTuple k (n - 1) rest
  let tail := applyDefinition `Tuple.map [numeral (n - 1), rest] [f]
  let pair (values : List Term) := applyDefinition `pair values
  return (pair [x', rest'], mkEqTrans source (pair [.app f x, tail]) (pair [x', rest'])
    (applyTheorem `Tuple.map_pair_succ [numeral (n - 2), x, rest] [f])
    (congruence pair [(.app f x, x', px), (tail, rest', pr)]))

/-- Substitute into the formula `A` of a definition body beneath `k` binders. The proof states
`Formula.substWithDepth (liftSubst f L) L A k = result`. For `neg`, `conj`, `disj`, and `ex`,
the proof is that of the formula they abbreviate. -/
private partial def substFormula (k : Nat) (A : Term) : SubstitutionM (Term × Proof) := do
  let g ← read
  let L := g.language
  let F := applyDefinition `FOL.liftSubst [L] [g.f]
  let depth := numeral k
  let at_ (A : Term) (k : Nat) := applyDefinition `FOL.Formula.substWithDepth [L, A, numeral k] [F]
  let source := at_ A k
  let imp (a b : Term) := applyDefinition `FOL.Formula.imp [a, b]
  let falsum := applyDefinition `FOL.Formula.falsum
  let (head, args) := getAppFnArgs A
  match head, args with
  | .definition `FOL.Formula.falsum [], [] =>
    return (A, applyTheorem `FOL.Formula.substWithDepth_falsum [L, depth] [F])
  | .definition `FOL.Formula.equal [], [_, x, y] =>
    let s ← lifted k
    let build (ts : List Term) := applyDefinition `FOL.Formula.equal [L, ts[0]!, ts[1]!]
    let (x', px) ← substTerm k x
    let (y', py) ← substTerm k y
    let middle := build [substitutedTerm s L x, substitutedTerm s L y]
    return (build [x', y'], mkEqTrans source middle (build [x', y'])
      (applyTheorem `FOL.Formula.substWithDepth_equal [L, x, y, depth] [F])
      (congruence build [(substitutedTerm s L x, x', px), (substitutedTerm s L y, y', py)]))
  | .definition `FOL.Formula.rel [], [_, j, xs] =>
    let s ← lifted k
    let hj ← (symbolProof L j true).run' {}
    let arityTerm := applyDefinition `FOL.Language.relationSymbolArity [L, j]
    let arity ← (calculate arityTerm).run' {}
    let entrywise := applyDefinition `FOL.Term.subst [L] [s]
    let rel (xs : Term) := applyDefinition `FOL.Formula.rel [L, j, xs]
    let mapped (n : Term) := rel (applyDefinition `Tuple.map [n, xs] [entrywise])
    let counted := mkEqTrans source (mapped arityTerm) (mapped arity.value)
      (applyTheorem `FOL.Formula.substWithDepth_rel [L, j, xs, depth] [F] [hj])
      (congruence (fun ts => mapped ts[0]!) [(arityTerm, arity.value, arity.proof)])
    match numeralValue? arity.value, getAppFnArgs xs with
    | some 1, _ =>
      let (x, px) ← substTerm k xs
      let middle := rel (substitutedTerm s L xs)
      let unfolded := mkEqTrans source (mapped arity.value) middle counted
        (congruence (fun ts => rel ts[0]!)
          [(applyDefinition `Tuple.map [arity.value, xs] [entrywise], substitutedTerm s L xs,
            applyTheorem `Tuple.map_one [xs] [entrywise])])
      return (rel x, mkEqTrans source middle (rel x) unfolded
        (congruence (fun ts => rel ts[0]!) [(substitutedTerm s L xs, x, px)]))
    | some 2, (.definition `pair [], [x, y]) =>
      let build (ts : List Term) := rel (applyDefinition `pair [ts[0]!, ts[1]!])
      let (x', px) ← substTerm k x
      let (y', py) ← substTerm k y
      let middle := build [substitutedTerm s L x, substitutedTerm s L y]
      let unfolded := mkEqTrans source (mapped arity.value) middle counted
        (congruence (fun ts => rel ts[0]!)
          [(applyDefinition `Tuple.map [arity.value, xs] [entrywise],
            applyDefinition `pair [substitutedTerm s L x, substitutedTerm s L y],
            applyTheorem `Tuple.map_two [x, y] [entrywise])])
      return (build [x', y'], mkEqTrans source middle (build [x', y']) unfolded
        (congruence build [(substitutedTerm s L x, x', px), (substitutedTerm s L y, y', py)]))
    | some n, _ =>
      let (xs', proof) ← substTuple k n xs
      return (rel xs', mkEqTrans source (mapped arity.value) (rel xs') counted
        (congruence (fun ts => rel ts[0]!)
          [(applyDefinition `Tuple.map [arity.value, xs] [entrywise], xs', proof)]))
    | _, _ => throwError "relation arity did not reduce to a numeral"
  | .definition `FOL.Formula.imp [], [a, b] =>
    let build (ts : List Term) := imp ts[0]! ts[1]!
    let (a', pa) ← substFormula k a
    let (b', pb) ← substFormula k b
    let middle := build [at_ a k, at_ b k]
    return (build [a', b'], mkEqTrans source middle (build [a', b'])
      (applyTheorem `FOL.Formula.substWithDepth_imp [L, a, b, depth] [F])
      (congruence build [(at_ a k, a', pa), (at_ b k, b', pb)]))
  | .definition `FOL.Formula.all [], [a] =>
    let build (ts : List Term) := applyDefinition `FOL.Formula.all [ts[0]!]
    let (a', pa) ← substFormula (k + 1) a
    let middle := build [at_ a (k + 1)]
    return (build [a'], mkEqTrans source middle (build [a'])
      (applyTheorem `FOL.Formula.substWithDepth_all [L, a, depth] [F])
      (congruence build [(at_ a (k + 1), a', pa)]))
  | .definition `FOL.Formula.neg [], [a] =>
    let (result, proof) ← substFormula k (imp a falsum)
    let (_, [a', _]) := getAppFnArgs result | throwError "unexpected negation result"
    return (applyDefinition `FOL.Formula.neg [a'], proof)
  | .definition `FOL.Formula.conj [], [a, b] =>
    let (result, proof) ← substFormula k (imp (imp a (imp b falsum)) falsum)
    let (_, [inner, _]) := getAppFnArgs result | throwError "unexpected conjunction result"
    let (_, [a', rest]) := getAppFnArgs inner | throwError "unexpected conjunction result"
    let (_, [b', _]) := getAppFnArgs rest | throwError "unexpected conjunction result"
    return (applyDefinition `FOL.Formula.conj [a', b'], proof)
  | .definition `FOL.Formula.disj [], [a, b] =>
    let (result, proof) ← substFormula k (imp (imp a falsum) b)
    let (_, [negated, b']) := getAppFnArgs result | throwError "unexpected disjunction result"
    let (_, [a', _]) := getAppFnArgs negated | throwError "unexpected disjunction result"
    return (applyDefinition `FOL.Formula.disj [a', b'], proof)
  | .definition `FOL.Formula.ex [], [a] =>
    let all (a : Term) := applyDefinition `FOL.Formula.all [a]
    let (result, proof) ← substFormula k (imp (all (imp a falsum)) falsum)
    let (_, [quantified, _]) := getAppFnArgs result | throwError "unexpected existence result"
    let (_, [body]) := getAppFnArgs quantified | throwError "unexpected existence result"
    let (_, [a', _]) := getAppFnArgs body | throwError "unexpected existence result"
    return (applyDefinition `FOL.Formula.ex [a'], proof)
  | .parameter _, [] =>
    let some p := g.parameters.lookup A | throwError "expected a formula parameter"
    unless p.isFormula && k == p.arity do throwError "unexpected formula parameter context"
    let result := p.transport L g.f A
    if k == 0 then return (result, .forallElim .eqRefl result)
    return (result, applyTheorem `FOL.Formula.substWithDepth_liftSubst [L, A, depth] [g.f])
  | .definition `FOL.Formula.subst [values], [_, p] =>
    let (result, proof) ← substApplication k true values p
    return (result, mkEqTrans source (substitutedFormula (← lifted k) L A) result
      (applyTheorem `FOL.Formula.substWithDepth_liftSubst [L, A, depth] [g.f]) proof)
  | .definition name _, _ =>
    let some (info, values) ← appliedDefinition? A | throwError "unsupported formula `{name}`"
    unless info.isFormula do throwError "expected a formula definition"
    let (result, proof) ← substDefinition k info values
    return (result, mkEqTrans source (substitutedFormula (← lifted k) L A) result
      (applyTheorem `FOL.Formula.substWithDepth_liftSubst [L, A, depth] [g.f]) proof)
  | _, _ => throwError "unsupported formula in a definition body"

end

/-- Generate a checked equation transporting the syntax arguments of a definition. -/
def proveSubstitution (L : LanguageInfo) (info : DefinitionInfo) (source : Syntax) :
    CommandElabM DefinitionInfo := do
  let places := info.resultArity
  let environment := CoreEnvironment.getState (← getEnv)
  let some (.function declaration) := environment.lookup info.name | return info
  let count := info.binders.size
  let language := languageTerm L
  let f := Term.parameter 0
  let values := (List.range count).map fun i => Term.parameter (1 + i)
  let depth ← Surface.getMaxDepth
  let body := fun inputs : List Term =>
    let instantiated := declaration.body.instantiate (inputs.take declaration.parameters.length)
    Core.betaReduceTerm depth ((inputs.drop declaration.parameters.length).foldl .app instantiated)
  try
    let syntaxParameters := values.zipIdx.filterMap fun (value, i) =>
      (info.syntaxAt? i).map (value, ·)
    let goal : SubstitutionGoal := ⟨language, f, syntaxParameters⟩
    let action := if info.isFormula then substFormula places (body values)
      else substTerm places (body values)
    let ((result, proof), found) ← (action.run goal).run []
    unless found.all (fun value => (syntaxParameters.lookup value).isSome) do
      throwError "ordinary PRA data used as contextual syntax needs an explicit syntax type"
    let termPositions := (List.range count).filter fun i =>
      (info.syntaxAt? i).any (fun p => !p.isFormula && p.arity == 0)
    let arguments := values.zipIdx.map fun (value, i) =>
      if let some p := info.syntaxAt? i then p.transport language f value else value
    let expected := body arguments
    unless result == expected do
      throwError "a spliced expression depends on a term of the current scope"
    let lhs := info.apply values
    let rhs := info.apply arguments
    let liftedPlaces := applyDefinition `FOL.liftSubst [language, numeral places] [f]
    let (lhs, proof) :=
      if places > 0 then
        -- With `n` places the theorem is `subst (liftSubst f L n) L (D ps) = D ps'`: the
        -- substitution acts on the surrounding variables and leaves the places alone.
        if info.isFormula then
          let ordinary := substitutedFormula liftedPlaces language lhs
          let atDepth := applyDefinition `FOL.Formula.substWithDepth
            [language, lhs, numeral places] [applyDefinition `FOL.liftSubst [language] [f]]
          (ordinary, mkEqTrans ordinary atDepth rhs (mkEqSymm atDepth ordinary
            (applyTheorem `FOL.Formula.substWithDepth_liftSubst
              [language, lhs, numeral places] [f])) proof)
        else (substitutedTerm liftedPlaces language lhs, proof)
      else if info.isFormula then (substitutedFormula f language lhs, proof) else
      let unlifted := substitutedTerm (applyDefinition `FOL.liftSubst [language, numeral 0] [f])
        language lhs
      (substitutedTerm f language lhs, mkEqTrans (substitutedTerm f language lhs) unlifted rhs
        (mkEqSymm unlifted (substitutedTerm f language lhs)
          (applyTheorem `FOL.Term.subst_liftSubst_zero [language, lhs] [f])) proof)
    let arguments := info.binders.toList.drop declaration.parameters.length
    let parameters := Parameter.function `f 1 ::
      (declaration.parameters.map (fun p => .function p.binderName p.arity) ++
        arguments.map (fun name => .function name 0))
    let name := info.name ++ `subst
    publishChecked (.theoremE ⟨name, parameters, Predicate.equal lhs rhs, proof⟩) source
    return { info with substitution := some name, termPositions }
  catch error =>
    if error.isInterrupt then throw error
    return info

@[command_elab PRAProver.Surface.praEntry]
def elaborateDefinition : CommandElab := fun stx => do
  let (doc, entry) ← match stx[0] with
    | `(praDecl| $doc:docComment $decl:praDecl) => pure (some doc, decl.raw)
    | entry => pure (none, entry)
  let (name, language, ps, inputs, formula, arity, lambda, body) ← match entry with
    | `(praDecl| fol_def $n:ident over $L:ident $ps:praParam* :
        $[$inputs:folDefInput →]* term $[of $k:num]? := $[fun $xs:ident* =>]? $t:folTerm) =>
      pure (n, L, ps, inputs, false, k.map (·.getNat) |>.getD 0, xs, t.raw)
    | `(praDecl| fol_def $n:ident over $L:ident $ps:praParam* :
        $[$inputs:folDefInput →]* formula $[of $k:num]? := $[fun $xs:ident* =>]? $a:folFormula) =>
      pure (n, L, ps, inputs, true, k.map (·.getNat) |>.getD 0, xs, a.raw)
    | _ => throwUnsupportedSyntax
  let L ← findLanguage language.getId.eraseMacroScopes
  L.addSourceInfo language
  addSourceInfo entry[7] (syntaxTypeText formula arity)
  let names := lambda.getD #[]
  unless names.size ≥ inputs.size do
    throwErrorAt entry "expected {inputs.size} ordinary input binders"
  let ordinary := names.extract 0 inputs.size
  let slots := names.extract inputs.size names.size
  unless slots.isEmpty || slots.size == arity do
    throwErrorAt entry "expected {arity} explicit result binders"
  -- A result of type `term of n` or `formula of n` is one code with `n` open places. Explicit
  -- result binders name the places inside the body; the last binder is the place of index 0.
  let (binders, syntaxParameters) ← declarationParameters ps
  let mut binderNames := ps.flatMap (fun p => p.raw[1].getArgs.map (·.getId.eraseMacroScopes))
  let slotNames := slots.toList.map (·.getId.eraseMacroScopes)
  unless (binderNames.toList ++ slotNames).eraseDups.length ==
      binderNames.size + slotNames.length do
    throwErrorAt entry "duplicate result binder"
  let implicit := ps.flatMap fun p => match p with
    | `(praParam| {$ids:ident* : $_:praExpr}) => ids.map (·.getId.eraseMacroScopes)
    | _ => #[]
  let mut syntaxParameters := syntaxParameters
  let mut dataNames := dataParameterNames ps
  let parameterBinders := syntaxSourceBinders ps syntaxParameters
  for (ref, kind) in parameterBinders do addFOLBinderInfo ref kind (declaration := true)
  let mut sourceBinders := parameterBinders ++
    slots.toList.reverse.map (fun x => (x.raw, "term"))
  for x in slots do addFOLBinderInfo x "term" (declaration := true)
  for (input, x) in inputs.zip ordinary do
    let n := x.getId.eraseMacroScopes
    if binderNames.contains n then throwErrorAt x "duplicate binder `{n}`"
    binderNames := binderNames.push n
    let `(folDefInput| $kind:ident $[of $k:num]?) := input | throwUnsupportedSyntax
    let type := kind.getId.eraseMacroScopes
    match type with
    | `Nat =>
      unless k.isNone do throwErrorAt input "an ordinary Nat input has no syntax slots"
      dataNames := dataNames.push n
    | `term | `formula =>
      let arity := k.map (·.getNat) |>.getD 0
      let formula := type == `formula
      let text := syntaxTypeText formula arity
      addFOLBinderInfo x text (declaration := true)
      sourceBinders := (x.raw, text) :: sourceBinders
      syntaxParameters := syntaxParameters.push ⟨n, .syntax formula arity⟩
    | _ => throwErrorAt input "expected Nat, term, or formula"
  -- Without explicit result binders, the body is a value whose places are the de Bruijn indices
  -- of its code.
  let (body, scope) ← if !slots.isEmpty then pure (body, slotNames.reverse)
    else if body.isOfKind ``termSplice || body.isOfKind ``formulaSplice then pure (body, [])
    else completeApplication body ⟨name.getId, .syntax formula arity⟩ []
  let resultArity := arity
  let previousData := activeDataParameters.getState (← getEnv)
  modifyEnv (activeDataParameters.setState · dataNames)
  let value ← try withFOLSourceBinders sourceBinders do
      if formula then formulaExpression L scope body syntaxParameters
      else termExpression L scope body syntaxParameters
    finally modifyEnv (activeDataParameters.setState · previousData)
  let mut value := value
  let mut type ← `(praExpr| Nat)
  for x in ordinary.reverse do
    value ← `(praExpr| fun $x:ident => $value)
    type ← `(praExpr| Nat → $type)
  let declaration ←
    `(praDecl| def $name:ident $binders:praParam* : $type:praExpr := $value:praExpr)
  let declaration ←
    if let some doc ← documentationWithSource (← doc.mapM getDocStringText)
        name.getId.eraseMacroScopes entry then
      let doc : TSyntax ``Parser.Command.docComment :=
        ⟨mkNode ``Parser.Command.docComment
          #[mkAtom "/--", mkNode ``Parser.Command.commentBody #[mkAtom doc, mkAtom "-/"]]⟩
      `(praDecl| $doc:docComment $declaration:praDecl)
    else pure declaration
  let ns ← getCurrNamespace
  let info : DefinitionInfo := {
    name := ns ++ name.getId.eraseMacroScopes
    language := L.name
    binders := binderNames
    implicit, syntaxParameters
    arity := inputs.size, isFormula := formula, resultArity }
  elaborateDeclaration declaration (sourceSignature? := some info.sourceSignature)
  let template ← if (resultArity == 0 || !slots.isEmpty) && implicit.isEmpty &&
      syntaxParameters.size == binderNames.size && syntaxParameters.all (·.kind == .term 0) then do
      let templateNames := binderNames ++ slotNames.toArray
      let names ← templateNames.mapM (fun n => liftCoreM (mkFreshUserName n))
      let vars := templateNames.toList.zip names.toList
      try withFOLSourceBinders sourceBinders do
        let body ← if formula then Sum.inr <$> parseFormula L vars ⟨body⟩
          else Sum.inl <$> parseTerm L vars ⟨body⟩
        pure (some (names, body))
      catch error =>
        if error.isInterrupt then throw error
        pure none
    else pure none
  let info := { info with template }
  let info ← proveSubstitution L info name
  modifyEnv (definitions.addEntry · info)

end PRAProver.Library.FOL.DSL
