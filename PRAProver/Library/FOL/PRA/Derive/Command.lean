module

public import PRAProver.Library.FOL.PRA.Derive.Evaluation
public meta import PRAProver.Library.Computability.Derive.Command

/-!
# Deriving proofs in first-order PRA

`derive_fol_pra source as target` translates a checked PRA theorem into a proof of provability
in the first-order theory of PRA. Each theorem used in the proof must already have a registered
translation. A list such as `derive_fol_pra a b c` translates the theorems in order under
`FOL.PRA.Derived`, using their full source names. Numerical calls use programs registered by
`derive_primrec`.

- A number becomes a universally quantified variable. A function becomes a program index with
  a universally quantified input for the values captured by the function.
- A predicate becomes a formula code. Its arguments replace the first free variables, starting
  with the last argument at position zero. A predicate of sort `QFProp` requires a proof that
  its code is quantifier-free.
- A theorem application supplies the program and formula codes, then instantiates the quantified
  variables with the translated arguments and captured values.

`derive_fol_pra (public := true) source as target` also gives a specialization with numerical
parameters and public program indices. The command registers the general form for later calls.
`register_fol_pra_deriver source as target` checks an existing proof against the same translation
and registers it.

## Translation goal

For each checked source proof, the target is a derivation of its translated conclusion in the
first-order theory of PRA, under the translated hypotheses. For a numerical conversion recorded by
the core checker, the target is a first-order proof of equality between the translated endpoints.

In particular, unfolding a definition substitutes the actual parameters into its body. The
translator must prove that evaluating the registered program with those parameters gives the
translation of the instantiated body. At a numerical binder this equation holds for an arbitrary
argument. At a function parameter it compares evaluations at corresponding arguments, with each
callback using its own captured values. The program indices and capture layouts may differ.

Replay follows the recorded core step and the compiler's rules for variables, application,
binders and recursion. The core checker checks the resulting proof before registration.
-/

meta section

namespace PRAProver.Library.FOL.PRA.Derive.Command

open Lean hiding Term
open Lean.Elab.Command
open PRAProver.Core PRAProver.Surface
open PRAProver.Library.Tactic.Construction
open PRAProver.Library.Computability.Derive.Command
  (ProgramInput prepareProgramCall prepareProgramFunction
    prepareProgramRecursion programHead)
open PRAProver.Library.FOL.DSL
open PRAProver.Library.FOL.PRA.Derive.Evaluation
  (evalTerm zeroTerm succTerm mkPair instanceEquality sourceApplication specializeTerm)

-- A local proof is specific to its sequent. If a premise is used under an additional
-- binder, keep it in the sequent so that generalization and weakening act on it.
private def crossesBinder (p : Proof) (size : Nat := 1) (bound : Nat := 1) : Bool :=
  match p with
  | .hyp i => bound ≤ i && i < size
  | .impElim (.forallElim (.forallIntro _ _ (.impIntro _ _ b)) _) v
  | .impElim (.impIntro _ _ b) v =>
    crossesBinder b (size + 1) (bound + 1) || crossesBinder v size bound
  | .impIntro _ _ b => crossesBinder b (size + 1) 1
  | .forallIntro _ _ b => crossesBinder b size 0
  | .impElim a b | .andIntro a b => crossesBinder a size bound || crossesBinder b size bound
  | .forallElim a _ | .ascribe _ a | .existsIntro _ _ a => crossesBinder a size bound
  | _ => false

private structure Translation where
  depth : Nat
  target : Name
  parameters : List Parameter := []
  sourceFunctions : List Arity := []
  sourcePredicates : List PredicateSignature := []
  contextual : Bool := true
  -- Callback bodies can be replayed at translated arguments in a different object context.
  inputSlots : List Term := []
  objectLocals : Option Nat := none

private def Translation.sourceContext (tr : Translation) : Core.Context :=
  { functions := tr.sourceFunctions, predicates := tr.sourcePredicates }

private def Translation.programIndex (tr : Translation) (i : Nat) : Nat :=
  if tr.contextual then ((tr.sourceFunctions.take i).filter (· > 0)).length else i

private def Translation.predicateCode (tr : Translation) (i : Nat) : Term :=
  .parameter (tr.programIndex tr.sourceFunctions.length + i)

private def Translation.guards (tr : Translation) : List Term :=
  tr.sourcePredicates.zipIdx.filterMap fun (sig, i) =>
    if sig.sort == .qf then some (tr.predicateCode i) else none

private def language : Term := applyDefinition `FOL.PRA.language

private def guardType (p : Term) : Predicate :=
  .equal (applyDefinition `FOL.Formula.isQuantifierFree [language, p]) (numeral 1)

private def configuration (source : TheoremDefinition) (target : Name) (depth : Nat)
    (contextual := true) : Translation :=
  let programs := source.parameters.filterMap fun
    | .function n k => if k > 0 || !contextual then some (Parameter.function n 0) else none
    | _ => none
  let formulas := source.parameters.filterMap fun
    | .predicate n _ => some (Parameter.function n 0)
    | _ => none
  { depth, target, contextual, sourceFunctions := source.functions,
    sourcePredicates := source.predicates, parameters := programs ++ formulas }

private abbrev DeriveM := ReaderT Translation CommandElabM

private initialize translatedTheorems :
    SimplePersistentEnvExtension (Name × Name) (Std.HashMap Name Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun names (source, target) => names.insert source target
    addImportedFn := fun modules => Id.run do
      let mut names := {}
      for entries in modules do
        for (source, target) in entries do
          names := names.insert source target
      return names
  }

private def checked {α : Type} (result : CheckResult α) : DeriveM α :=
  match result with
  | .ok value => pure value
  | .error error => throwError "{error.message}"

private def axioms : Term := applyDefinition `FOL.PRA.isAxiomOf

private def var (i : Nat) : Term := applyDefinition `FOL.Term.var [language, numeral i]

private def equal (a b : Term) : Term := applyDefinition `FOL.Formula.equal [language, a, b]

private def imp (a b : Term) : Term := applyDefinition `FOL.Formula.imp [a, b]

private def all (a : Term) : Term := applyDefinition `FOL.Formula.all [a]

private def falsum : Term := applyDefinition `FOL.Formula.falsum

private def neg (a : Term) : Term := imp a falsum

private def conj (a b : Term) : Term := applyDefinition `FOL.Formula.conj [a, b]

private def disj (a b : Term) : Term := applyDefinition `FOL.Formula.disj [a, b]

private def ex (a : Term) : Term := applyDefinition `FOL.Formula.ex [a]

private def pack : List Term → Term
  | [] => zeroTerm
  | [a] => a
  | a :: rest => mkPair a (pack rest)

private def environment : DeriveM Core.Environment := return CoreEnvironment.getState (← getEnv)

private def whnf (a : Predicate) : DeriveM Predicate := do
  checked (whnfPredicate (← read).depth (← environment) a)

private def Translation.callback (translation : Translation) (i : Nat) : Option (Term × Term) := do
  guard ((translation.sourceFunctions[i]?.getD 0) > 0)
  if translation.contextual then
    let env := Term.parameter (translation.sourceFunctions.length + i)
    return (.parameter (translation.programIndex i), env)
  let code := applyDefinition `Primrec.Code.comp [.parameter i, applyDefinition `Primrec.Code.right]
  return (code, .zero)

-- A proof can bind a numerical witness to an existing first-order term. Such a binding
-- consumes a source variable without adding an object quantifier.
private def Translation.objectDepth (tr : Translation) (locals : Nat) : Nat :=
  match tr.objectLocals with
  | none => locals
  | some n => n + (locals - tr.inputSlots.length)

private partial def encodeTerm (locals : Nat) (term : Term) : DeriveM Term := do
  let (head, args) := getAppFnArgs (programHead term)
  match head, args with
  | .bvar i, [] =>
    unless i < locals do throwError "unbound numerical variable {i}"
    let slots := (← read).inputSlots
    let n := locals - slots.length
    if i < n then return var i
    Evaluation.underBinders n slots[i - n]!
  | .parameter i, _ =>
    let translation ← read
    if translation.contextual && translation.sourceFunctions.length ≤ i && args.isEmpty then
      return var (translation.objectDepth locals + i - translation.sourceFunctions.length)
    let some arity := translation.sourceFunctions[i]? |
      throwError "unknown function parameter {i}"
    unless args.length == arity do
      throwError "function parameter {i} needs all its arguments"
    if arity == 0 then
      if translation.contextual then return var (translation.objectDepth locals + i)
      return evalTerm (applyDefinition `Primrec.Code.const [.parameter i]) zeroTerm
    let argument := pack (← args.mapM (encodeTerm locals))
    return evalTerm (.parameter (translation.programIndex i)) (if translation.contextual then
      mkPair (var (translation.objectDepth locals + i)) argument else argument)
  | .zero, [] => return zeroTerm
  | .succ, [a] => return succTerm (← encodeTerm locals a)
  | .primrec base step, [n] =>
    let (code, inputs) ← prepareProgramRecursion base step (← read).callback
    let fixed := pack (← inputs.mapM fun field =>
      field.foldM (encodeTerm locals) (fun x y => pure (mkPair x y)))
    return evalTerm code (mkPair fixed (← encodeTerm locals n))
  | .definition name actuals, _ => do
    let (code, input) ← prepareProgramCall name actuals args (← read).callback
    return evalTerm code (← input.foldM (encodeTerm locals) (fun a b => pure (mkPair a b)))
  | _, _ => throwError "unsupported numerical expression {repr term}"

private def openMotive (a : Predicate) : Predicate := .app a.shift (.bvar 0)

private inductive FormulaSyntax where
  | falsum
  | verum
  | atom (locals : Nat) (p : Term) (offset : Nat) (args codes : List Term)
  | equal (locals : Nat) (lhs rhs lhsCode rhsCode : Term)
  | conj (lhs rhs : FormulaSyntax)
  | disj (lhs rhs : FormulaSyntax)
  | imp (lhs rhs : FormulaSyntax)
  | all (body : FormulaSyntax)
  | ex (body : FormulaSyntax)

private def atomCode (p : Term) (offset : Nat) (codes : List Term) : Term :=
  applyDefinition `FOL.Formula.subst [language, p] [QuotedSubstitution.substitution codes offset]

private def FormulaSyntax.code : FormulaSyntax → Term
  | .falsum => Command.falsum
  | .verum => applyDefinition `FOL.Formula.verum
  | .atom _ p k _ xs => atomCode p k xs
  | .equal _ _ _ a b => Command.equal a b
  | .imp a b => Command.imp a.code b.code
  | .conj a b => Command.conj a.code b.code
  | .disj a b => Command.disj a.code b.code
  | .all a => Command.all a.code
  | .ex a => Command.ex a.code

private partial def quoteFormula (locals : Nat) (formula : Predicate) :
    DeriveM FormulaSyntax := do
  match ← whnf formula with
  | .false => return .falsum
  | .true => return .verum
  | .equal a b => return .equal locals a b (← encodeTerm locals a) (← encodeTerm locals b)
  | .imp a b => return .imp (← quoteFormula locals a) (← quoteFormula locals b)
  | .and a b => return .conj (← quoteFormula locals a) (← quoteFormula locals b)
  | .or a b => return .disj (← quoteFormula locals a) (← quoteFormula locals b)
  | .all a => return .all (← quoteFormula (locals + 1) (openMotive a))
  | .ex a => return .ex (← quoteFormula (locals + 1) (openMotive a))
  | a =>
    let rec collect : Predicate → List Term → DeriveM FormulaSyntax
      | .app f x, xs => collect f (x :: xs)
      | .parameter i, xs => do
        let tr ← read
        let offset := tr.objectDepth locals + if tr.contextual then tr.sourceFunctions.length else 0
        let args := xs.reverse
        return .atom locals (tr.predicateCode i) offset args (← args.mapM (encodeTerm locals))
      | _, _ => throwError "expected a predicate application, got {repr a}"
    collect a []

private def encodeFormula (locals : Nat) (formula : Predicate) : DeriveM Term :=
  return (← quoteFormula locals formula).code

private def rule (name : Name) (args : List Term) (premises : List Proof := []) : Proof :=
  applyTheorem name args [language, axioms] premises

private def lemma (name : Name) (args : List Term) (premises : List Proof := []) : Proof :=
  applyTheorem name [] (language :: axioms :: args) premises

private def lift (Γ a : Term) (p : Proof) : Proof :=
  rule `FOL.Sequent.lift [Γ, a] [p]

private def mp (Γ a b : Term) (p q : Proof) : Proof :=
  rule `FOL.Sequent.mp [Γ, a, b] [p, q]

private def introduce (Γ a b : Term) (p : Proof) : Proof :=
  rule `FOL.Sequent.imp_intro [Γ, a, b] [p]

private def shiftFormula (a : Term) : Term := applyDefinition `FOL.Formula.shift [language, a]

private def instantiateFormula (a x : Term) : Term :=
  applyDefinition `FOL.Formula.instantiate [language, a, x]

private def transportCode (Γ a b : Term) (h p : Proof) : Proof :=
  let motive := Predicate.lam `A (sequent language axioms Γ.shift (.bvar 0))
  .impElim (.impElim (.forallElim (.forallElim (.eqSubst motive) a) b) h) p

private def convertCode (Γ a b : Term) (p : Proof) : DeriveM Proof := do
  if a == b then return p
  return transportCode Γ a b (← calculateClosedEquality a b) p

private def convertInstance (Γ body arg target : Term) (p : Proof)
    (reverse : Bool := false) : DeriveM Proof := do
  let source := instantiateFormula body arg
  -- Share the substitution proof while it is still separate from the caller's proof.
  let equality := ShareCommon.shareCommon' (← instanceEquality body arg target)
  if reverse then
    return transportCode Γ target source (mkEqSymm source target equality) p
  return transportCode Γ source target equality p

private def reverseEquation (eq : Evaluation.Equation) : Evaluation.Equation :=
  ⟨eq.rhs, eq.lhs, eq.proof?.map fun h =>
    applyTheorem `FOL.PRA.Evaluation.symm [eq.lhs, eq.rhs] [] [h]⟩

-- Read the argument comparisons from the application spine. At numerical arity these
-- arguments translate to first-order terms. Callback comparisons act on program evaluations.
private def argumentConversions (a b : Term) (path : TermConversion) :
    List (Term × Term × TermConversion) :=
  match a, b, path with
  | .app f u, .app g v, .pair h p => (u, v, p) :: argumentConversions f g h
  | .primrec u _, .primrec v _, .pair h _ => [(u, v, h)]
  | _, _, _ => []

private partial def replaySteps (locals : Nat) (t : Term) (args : List Term)
    (h : HeadReduction) : DeriveM (Term × Evaluation.Equation) := do
  let encode := fun x => encodeTerm locals (args.foldl .app x)
  match h with
  | .refl => return (t, Evaluation.unchanged (← encode t))
  | .trans p q =>
    let (u, a) ← replaySteps locals t args p
    let (v, b) ← replaySteps locals u args q
    return (v, a.thenEq b)
  | .function p =>
    let .app f a := t | throwError "expected an application around a function contraction"
    let (g, h) ← replaySteps locals f (a :: args) p
    return (.app g a, h)
  | .counter p =>
    let .app (.primrec b s) a := t | throwError "expected a recursion around a counter contraction"
    let (n, h) ← replaySteps locals a [] p
    let next := Term.app (.primrec b s) n
    let some r := sourceApplication (← environment) (← encode t) (← encode next) [h] |
      throwError "the compiled recursion does not expose its counter"
    return (next, r)
  | .unfold =>
    let .definition name fs := t | throwError "expected a definition at the recorded unfold"
    let some (.function d) := (← environment).lookup name | throwError "missing definition {name}"
    let next := d.body.instantiate fs
    let config ← read
    let (head, ordinary) := getAppFnArgs (programHead (args.foldl .app t))
    let .definition _ actuals := head | throwError "missing program for {name}"
    let (code, fields) ← prepareProgramCall name actuals ordinary config.callback
    let input ← fields.foldM (encodeTerm locals) (fun a b => pure (mkPair a b))
    let y ← encode next
    if evalTerm code input == y then return (next, Evaluation.unchanged y)
    try
      return (next, ← Evaluation.unfoldEquation code input y)
    catch e =>
      if e.isInterrupt then throw e
      throwError "unfolding {repr t} at {repr args}: {e.toMessageData}"
  | _ =>
    let next ← match t, h with
      | .app (.lam _ b) a, .beta => pure (b.subst0 a)
      | .app (.primrec b _) .zero, .recZero => pure b
      | .app (.primrec b s) (.app .succ i), .recSucc =>
        pure (.app (.app s i) (.app (.primrec b s) i))
      | _, _ => throwError "invalid recorded contraction at {repr t}"
    let x ← encode t
    let y ← encode next
    if x == y then return (next, Evaluation.unchanged x)
    let q ← try Evaluation.recordedEquation x y h catch e =>
      if e.isInterrupt then throw e
      throwError "recorded {repr h} from {repr t} to {repr next}: {e.toMessageData}"
    return (next, q)

private def replaySide (locals : Nat) (a b x : Term) (h : HeadReduction) :
    DeriveM Evaluation.Equation := do
  let (u, result) ← replaySteps locals a [] h
  unless u == b && result.lhs == x do throwError "the recorded reduction has different endpoints"
  return result

private def parameterConversions (a b : Term) (path : TermConversion) :
    List (Term × Term × TermConversion) :=
  match a, b, path with
  | .app f _, .app g _, .pair h _ => parameterConversions f g h
  | .definition _ fs, .definition _ gs, h =>
    let rec params : List Term → List Term → TermConversion → List (Term × Term × TermConversion)
      | f :: fs, g :: gs, .pair p q => (f, g, p) :: params fs gs q
      | _, _, _ => []
    params fs gs h
  | _, _, _ => []

-- Opening a function comparison places the recorded intermediate terms under a new binder.
private def weakenConversion (cutoff : Nat) : TermConversion → TermConversion
  | .same => .same
  | .pair h p => .pair (weakenConversion cutoff h) (weakenConversion cutoff p)
  | .reduce u v l r h => .reduce (u.shift 1 cutoff) (v.shift 1 cutoff) l r
      (weakenConversion cutoff h)
  | .eta p => .eta (weakenConversion (cutoff + 1) p)
  | .lambda p => .lambda (weakenConversion (cutoff + 1) p)

private def functionBody : Nat → Term → Term → TermConversion → Term × Term × TermConversion
  | 0, f, g, h => (f, g, h)
  | k + 1, .lam _ l, .lam _ r, .lambda p => functionBody k l r p
  | k + 1, f, g, .eta p =>
    functionBody k (.app f.shift (.bvar 0)) (.app g.shift (.bvar 0)) p
  | k + 1, f, g, h =>
    functionBody k (.app f.shift (.bvar 0)) (.app g.shift (.bvar 0))
      (.pair (weakenConversion 0 h) .same)

private def underInputs (locals depth : Nat) (inputs : List Term) (action : DeriveM α) :
    DeriveM α := do
  let config ← read
  let outer ← (List.range locals).mapM fun i => do
    Evaluation.underBinders depth (← encodeTerm locals (.bvar i))
  action.run { config with
    inputSlots := inputs.reverse ++ outer
    objectLocals := some (config.objectDepth locals + depth) }

private partial def replayConversion (locals : Nat) (a b x y : Term) (path : TermConversion) :
    DeriveM Evaluation.Equation := do
  if x == y then return Evaluation.unchanged x
  match path with
  | .reduce u v l r rest =>
    let lhs ← replaySide locals a u x l
    let rhs ← replaySide locals b v y r
    let middle ← replayConversion locals u v lhs.rhs rhs.rhs rest
    return (lhs.thenEq middle).thenEq (reverseEquation rhs)
  | .pair .. =>
    if let (.app (.primrec u f) n, .app (.primrec v g) m, .pair (.pair hb hs) hn) :=
        (a, b, path) then
      let base ← replayConversion locals u v (← encodeTerm locals u) (← encodeTerm locals v) hb
      let count ← replayConversion locals n m (← encodeTerm locals n) (← encodeTerm locals m) hn
      let config ← read
      let action : DeriveM Evaluation.Equation := do
        let (l, r, p) := functionBody 2 f g hs
        underInputs locals 2 [var 1, var 0] do
          replayConversion (locals + 2) l r (← encodeTerm (locals + 2) l)
            (← encodeTerm (locals + 2) r) p
      return ← Evaluation.compareRecursor x y base count (action.run config)
    let mut args := []
    for (u, v, h) in argumentConversions a b path do
      let eq ← replayConversion locals u v (← encodeTerm locals u) (← encodeTerm locals v) h
      args := eq :: args
    let parameters := parameterConversions a b path
    let mut rules := []
    if !parameters.isEmpty then
      let .definition name _ := (getAppFnArgs a).1 | throwError "expected a named call"
      let some (.function decl) := (← environment).lookup name |
        throwError "unknown function {name}"
      for ((f, g, h), arity) in parameters.zip decl.functions do
        if arity == 0 then
          let eq ← replayConversion locals f g (← encodeTerm locals f) (← encodeTerm locals g) h
          args := eq :: args
          continue
        if h matches .same then continue
        let (l, r, p) := functionBody arity f g h
        let config ← read
        let (lf, lc) ← prepareProgramFunction arity f config.callback
        let (rf, rc) ← prepareProgramFunction arity g config.callback
        let frame (input : ProgramInput) := do
          let term ← input.foldM (encodeTerm locals) (fun x y => pure (mkPair x y))
          Evaluation.captureFrame term
        let atInput := fun depth left right arg => do
          let inputs ← Evaluation.ordinaryInputs arity arg
          let action := underInputs locals depth inputs do
            replayConversion (locals + arity) l r (← encodeTerm (locals + arity) l)
              (← encodeTerm (locals + arity) r) p
          let body ← action.run config
          Evaluation.callbackInstance lf rf left right arg body
        let rule : Evaluation.CallbackComparison := ⟨lf, rf, ← frame lc, ← frame rc, atInput⟩
        rules := rule :: rules
    -- Align the numerical inputs before comparing the two sets of captured callbacks.
    if let ((.definition name fs, _), (.definition _ gs, rightArgs)) :=
        (getAppFnArgs a, getAppFnArgs b) then
      let some (.function decl) := (← environment).lookup name |
        throwError "missing definition {name}"
      let actuals := (decl.functions.zip (fs.zip gs)).map fun (k, f, g) => if k == 0 then g else f
      let intermediate ← encodeTerm locals (rightArgs.foldl .app (.definition name actuals))
      let some numeric := sourceApplication (← environment) x intermediate args |
        throwError "numerical inputs of {name} do not match the core comparison"
      return numeric.thenEq (← Evaluation.compareCall intermediate y rules)
    -- A parameter application (or successor) uses its numerical inputs directly. Transport
    -- their recorded equations before any routing changes the syntax of those inputs.
    let some numeric := sourceApplication (← environment) x y args |
      throwError "cannot lift the recorded argument comparisons from {repr a} to {repr b}"
    return numeric
  | .same =>
    Evaluation.compareCall x y
  | _ => throwError "expected a numerical conversion"

private def sourceTermEquality (locals : Nat) (a b x y : Term) : DeriveM Proof := do
  if x == y then return (Evaluation.unchanged x).proof
  let depth := (← read).depth
  let some path ← checked (termConversion depth (← environment) 0 a b) |
    throwError "the source terms are not definitionally equal"
  try
    return ShareCommon.shareCommon' (← replayConversion locals a b x y path).proof
  catch e =>
    if e.isInterrupt then throw e
    throwError "replaying the comparison of {repr a} and {repr b}: {e.toMessageData}"

private abbrev TermEquality := Nat → Term → Term → Term → Term → DeriveM Proof

-- Build the object implication, carrying the source terms down to each equality atom.
private partial def formulaImplication (a b : FormulaSyntax)
    (termEquality : TermEquality := sourceTermEquality) : DeriveM Proof := do
  let A := a.code
  let B := b.code
  if A == B then return lemma `FOL.Provable.imp_refl [A]
  match a, b with
  | .atom n p k xs us, .atom _ q l ys vs =>
    unless p == q && k == l && us.length == vs.length do
      throwError "source conversion gives different predicate parameters"
    let mut current := us
    let mut proof := lemma `FOL.Provable.imp_refl [A]
    for i in List.range us.length do
      let u := us[i]!
      let v := vs[i]!
      if u == v then continue
      let eq ← termEquality n xs[i]! ys[i]! u v
      let args ← current.zipIdx.mapM fun (x, j) =>
        if i == j then pure (var 0) else Evaluation.underBinders 1 x
      let body := atomCode p (k + 1) args
      let before := atomCode p k current
      current := current.set i v
      let after := atomCode p k current
      let step := applyTheorem `FOL.PRA.QuotedSubstitution.imp_of_equal [body, u, v, before, after]
        [] [← instanceEquality body u before, ← instanceEquality body v after]
      let step := rule `FOL.Provable.mp [equal u v, imp before after] [step, eq]
      proof := lemma `FOL.Provable.imp_trans_of_provable [A, before, after] [proof, step]
    return proof
  | .equal locals xa ya x y, .equal _ ua va u v =>
    let Γ := consList A emptyList
    let h := rule `FOL.Sequent.head [emptyList, A]
    let hu ← termEquality locals ua xa u x
    let hv ← termEquality locals ya va y v
    let chain (s t w : Term) (p q : Proof) : Proof :=
      let trans := imp (equal s t) (imp (equal t w) (equal s w))
      mp Γ (equal t w) (equal s w)
        (mp Γ (equal s t) (imp (equal t w) (equal s w))
          (lift Γ trans (lemma `FOL.Provable.transitivity [s, t, w])) p) q
    let h := chain u x y (lift Γ (equal u x) hu) h
    let h := chain u y v h (lift Γ (equal y v) hv)
    return ofSequent language axioms emptyList (imp A B) (introduce emptyList A B h)
  | .imp p q, .imp r s =>
    let P := p.code
    let Q := q.code
    let R := r.code
    let S := s.code
    let context := consList A emptyList
    let Γ := consList R context
    let hp := rule `FOL.Sequent.head [context, R]
    let ha := rule `FOL.Sequent.weaken [context, R, A] [rule `FOL.Sequent.head [emptyList, A]]
    let hp := mp Γ R P (lift Γ (imp R P) (← formulaImplication r p termEquality)) hp
    let hq := mp Γ P Q ha hp
    let hs := mp Γ Q S (lift Γ (imp Q S) (← formulaImplication q s termEquality)) hq
    let h := introduce emptyList A B (introduce context R S hs)
    return ofSequent language axioms emptyList (imp A B) h
  | .conj p q, .conj r s =>
    return lemma `FOL.Provable.conj_mono [p.code, q.code, r.code, s.code]
      [← formulaImplication p r termEquality, ← formulaImplication q s termEquality]
  | .disj p q, .disj r s =>
    return lemma `FOL.Provable.disj_mono [p.code, q.code, r.code, s.code]
      [← formulaImplication p r termEquality, ← formulaImplication q s termEquality]
  | .ex p, .ex q =>
    return lemma `FOL.Provable.ex_mono [p.code, q.code] [← formulaImplication p q termEquality]
  | .all p, .all q =>
    return lemma `FOL.Provable.all_mono [p.code, q.code] [← formulaImplication p q termEquality]
  | _, _ => throwError "source conversion gives different first-order formula shapes"

private structure Scope where
  locals : Nat := 0
  Γ : Term := emptyList
  -- A proof reference either names a local derivation or selects a sequent assumption.
  lets : Nat := 0
  entries : List (Option Nat) := []

private def Scope.encode (s : Scope) (a : Predicate) : DeriveM Term := encodeFormula s.locals a

-- Shift the written list once. Hypothesis accesses can then use its quoted formulas directly.
private partial def shiftAssumptions (Γ : Term) : DeriveM (Term × Proof) := do
  let f := Term.app (.definition `FOL.Formula.shift []) language
  match getAppFnArgs Γ with
  | (.definition `Sequence.cons [], [a, rest]) =>
    let (b, head) ← QuotedSubstitution.shift a
    let (tail, tailProof) ← shiftAssumptions rest
    let source := shiftedList language Γ
    let middle := consList (.app f a) (shiftedList language rest)
    let target := consList b tail
    let unfold := applyTheorem `Sequence.map_cons [a, rest] [f]
    let congruence := applyTheorem `eq_congr₂ [.app f a, shiftedList language rest, b, tail]
      [.definition `Sequence.cons []] [head, tailProof]
    return (target, mkEqTrans source middle target unfold congruence)
  | _ =>
    unless Γ == emptyList do throwError "expected a written list of local assumptions"
    return (emptyList, applyTheorem `Sequence.map_nil [] [f])

private def Scope.bind (s : Scope) : DeriveM Scope := do
  let (Γ, _) ← shiftAssumptions s.Γ
  return { s with locals := s.locals + 1, Γ }

private def Scope.bindProof (s : Scope) : Scope :=
  { s with lets := s.lets + 1, entries := some s.lets :: s.entries }

private def Scope.assume (s : Scope) (a : Term) : Scope :=
  { s with entries := none :: s.entries, Γ := consList a s.Γ }

private def generalize (s : Scope) (a : Term) (p : Proof) : DeriveM Proof := do
  if s.Γ == emptyList then
    let h := ofSequent language axioms emptyList a p
    return asSequent language axioms emptyList (all a) (rule `FOL.Provable.gen [a] [h])
  let shifted := shiftedList language s.Γ
  let (actual, h) ← shiftAssumptions s.Γ
  let p := transportList language axioms actual shifted a (mkEqSymm shifted actual h) p
  return rule `FOL.Sequent.all_intro [s.Γ, a] [p]

-- Apply equality substitution to the two supplied terms. This also handles a source rewrite
-- whose proof immediately specializes both quantifiers of the substitution rule.
private def substituteAt (s : Scope) (motive : Predicate) (fromTerm toTerm : Term) :
    DeriveM (Term × Proof) := do
  let x ← encodeTerm s.locals fromTerm
  let y ← encodeTerm s.locals toTerm
  let a ← encodeFormula (s.locals + 1) (openMotive motive)
  let lhs ← s.encode (.app motive fromTerm)
  let rhs ← s.encode (.app motive toTerm)
  let body := imp (equal x y) (imp lhs rhs)
  let h := applyTheorem `FOL.PRA.QuotedSubstitution.imp_of_equal [a, x, y, lhs, rhs]
    [] [← instanceEquality a x lhs, ← instanceEquality a y rhs]
  return (body, lift s.Γ body h)

private def substituteEquality (s : Scope) (motive : Predicate) : DeriveM Proof := do
  let next ← s.bind
  let inner ← next.bind
  let (body, h) ← substituteAt inner (motive.shift 2) (.bvar 1) (.bvar 0)
  generalize s (all body) (← generalize next body h)

private def eliminateExists (s : Scope) (motive target : Predicate) : DeriveM Proof := do
  let a ← encodeFormula (s.locals + 1) (openMotive motive)
  let b ← s.encode target
  let bShift ← encodeFormula (s.locals + 1) target.shift
  let existential := ex a
  let branch := all (imp a bShift)
  let context := consList existential s.Γ
  let Γ := consList branch context
  let witness := rule `FOL.Sequent.head [s.Γ, existential]
  let witness := rule `FOL.Sequent.weaken [context, branch, existential] [witness]
  let branchProof := rule `FOL.Sequent.head [context, branch]
  let (shifted, shiftProof) ← QuotedSubstitution.shift b
  let target := all (imp a (shiftFormula b))
  let branchProof ← if shifted == bShift then
      let motive : Term := .lam `B (all (imp a.shift (.bvar 0)))
      let equality := applyTheorem `eq_congr [bShift, shiftFormula b] [motive]
        [mkEqSymm (shiftFormula b) bShift shiftProof]
      pure (transportCode Γ branch target equality branchProof)
    else convertCode Γ branch target branchProof
  let conclusion := rule `FOL.Sequent.ex_elim_of_all_imp [Γ, a, b] [witness, branchProof]
  return introduce s.Γ existential (imp branch b) (introduce context branch b conclusion)

-- The test examines formula constructors, so the guard works for symbolic program indices.
private partial def quantifierFree (lets : Nat) (body : Term) : DeriveM Proof := do
  let binary (equation : Name) (a b : Term) : DeriveM Proof := do
    let test := fun f => applyDefinition `FOL.Formula.isQuantifierFree [language, f]
    let ha ← quantifierFree lets a
    let hb ← quantifierFree lets b
    let band := applyDefinition `band [test a, test b]
    let unfold := applyTheorem equation [language, a, b]
    let guard := applyTheorem `band_eq_one_of_eq_one [test a, test b] [] [ha, hb]
    return mkEqTrans (test body) band (numeral 1) unfold guard
  match getAppFnArgs body with
  | (.definition `FOL.Formula.falsum [], []) =>
    return applyTheorem `FOL.Formula.isQuantifierFree_falsum [language]
  | (.definition `FOL.Formula.verum [], []) =>
    return applyTheorem `FOL.Formula.isQuantifierFree_verum [language]
  | (.definition `FOL.Formula.equal [], [_, a, b]) =>
    return applyTheorem `FOL.Formula.isQuantifierFree_equal [language, a, b]
  | (.definition `FOL.Formula.imp [], [a, b]) => binary `FOL.Formula.isQuantifierFree_imp a b
  | (.definition `FOL.Formula.conj [], [a, b]) => binary `FOL.Formula.isQuantifierFree_conj a b
  | (.definition `FOL.Formula.disj [], [a, b]) => binary `FOL.Formula.isQuantifierFree_disj a b
  | (.definition `FOL.Formula.subst [f], [_, p]) =>
    let guards := (← read).guards.reverse
    let some i := guards.idxOf? p | throwError "missing quantifier-free predicate premise"
    let test := fun a => applyDefinition `FOL.Formula.isQuantifierFree [language, a]
    let h := applyTheorem `FOL.Formula.isQuantifierFree_subst [language, p] [f]
    return mkEqTrans (test body) (test p) (numeral 1) h (.hyp (lets + i))
  | _ => throwError "expected a quantifier-free formula in source induction"

private def replayInduction (s : Scope) (motive type : Predicate) : DeriveM Proof := do
  let body ← encodeFormula (s.locals + 1) (openMotive motive)
  let guard ← quantifierFree s.lets body
  let (base, hb) ← QuotedSubstitution.substitute body (QuotedSubstitution.substitution [zeroTerm] 0)
  let (successor, hs) ← QuotedSubstitution.substitute body
    (QuotedSubstitution.substitution [succTerm (var 0)] 1)
  let schema := imp base (imp (all (imp body successor)) (all body))
  let proof := applyTheorem `FOL.PRA.QuotedSubstitution.induction_instances [body, base, successor]
    [] [guard, hb, hs]
  convertCode s.Γ schema (← s.encode type) (lift s.Γ schema proof)

private structure Replay where
  formula : Predicate
  proof : Proof

private def Replay.convert (s : Scope) (r : Replay) (target : Predicate) : DeriveM Proof := do
  let a ← quoteFormula s.locals r.formula
  let b ← quoteFormula s.locals target
  let A := a.code
  let B := b.code
  if A == B then return r.proof
  let h ← formulaImplication a b
  return mp s.Γ A B (lift s.Γ (imp A B) h) r.proof

private partial def FormulaSyntax.withCode (a : FormulaSyntax) (code : Term) :
    Option FormulaSyntax := do
  match a, getAppFnArgs code with
  | .atom n p k args _, (.definition `FOL.Formula.subst [g], [_, q]) =>
    let (codes, offset) ← QuotedSubstitution.unpack g
    guard (p == q && k == offset && codes.length == args.length)
    return .atom n p k args codes
  | .falsum, (.definition `FOL.Formula.falsum [], []) => return .falsum
  | .verum, (.definition `FOL.Formula.verum [], []) => return .verum
  | .equal n lhs rhs _ _, (.definition `FOL.Formula.equal [], [_, x, y]) =>
    return .equal n lhs rhs x y
  | .imp p q, (.definition `FOL.Formula.imp [], [pCode, qCode]) =>
    return .imp (← p.withCode pCode) (← q.withCode qCode)
  | .conj p q, (.definition `FOL.Formula.conj [], [pCode, qCode]) =>
    return .conj (← p.withCode pCode) (← q.withCode qCode)
  | .disj p q, (.definition `FOL.Formula.disj [], [pCode, qCode]) =>
    return .disj (← p.withCode pCode) (← q.withCode qCode)
  | .all p, (.definition `FOL.Formula.all [], [pCode]) => return .all (← p.withCode pCode)
  | .ex p, (.definition `FOL.Formula.ex [], [pCode]) => return .ex (← p.withCode pCode)
  | _, _ => none

-- After supplying a predicate code, calculate its instances at each occurrence in the
-- theorem. The formulas supplied by the caller may themselves have predicate parameters.
private partial def instantiatePredicates (a : Term) : DeriveM (Term × Proof) := do
  match getAppFnArgs a with
  | (.definition `FOL.Formula.subst [f], [_, p]) => QuotedSubstitution.substitute p f
  | (.definition name [], [x, y]) =>
    let (u, h) ← instantiatePredicates x
    let (v, k) ← instantiatePredicates y
    return (applyDefinition name [u, v],
      applyTheorem `eq_congr₂ [x, y, u, v] [.definition name []] [h, k])
  | (.definition name [], [x]) =>
    let (u, h) ← instantiatePredicates x
    return (applyDefinition name [u], applyTheorem `eq_congr [x, u] [.definition name []] [h])
  | _ => return (a, .forallElim .eqRefl a)

-- Consecutive universal eliminations amount to one simultaneous substitution. Calculate
-- the formula once, after all arguments have been supplied.
private def instantiateAll (Γ code : Term) (proof : Proof) (args : List Term) :
    DeriveM (Term × Proof) := do
  if args.isEmpty then return (code, proof)
  let mut a := code
  let mut h := proof
  let mut values := []
  for x in args do
    let (.definition `FOL.Formula.all [], [body]) := getAppFnArgs a |
      throwError "missing theorem input binder"
    h := if values.isEmpty then
        rule `FOL.Sequent.subst_consSubst_of_all [Γ, body, x] [h]
      else
        applyTheorem `FOL.Sequent.subst_consSubst_of_subst_all [Γ, body, x]
          [language, axioms, QuotedSubstitution.substitution values 0] [h]
    values := x :: values
    a := body
  let f := QuotedSubstitution.substitution values 0
  let (next, eq) ← QuotedSubstitution.substitute a f
  let before := applyDefinition `FOL.Formula.subst [language, a] [f]
  return (next, transportCode Γ before next eq h)

private def applyTranslation (s : Scope) (name : Name) (functions : List Term)
    (predicates : List Predicate) : DeriveM Replay := do
  let some (.theoremE source) := (← environment).lookup name |
    throwError "missing checked source theorem `{name}`"
  let some target := (translatedTheorems.getState (← getEnv))[name]? |
    throwError "missing translation of `{name}`. Use `derive_fol_pra {name}` first"
  let some (.theoremE theoremDecl) := (← environment).lookup target |
    throwError "missing registered first-order proof `{target}`"
  let tr ← read
  let mut programs := #[]
  let mut values := #[]
  for (arity, f) in source.functions.zip functions do
    if arity == 0 then
      values := values.push (← encodeTerm s.locals f)
    else
      let (program, input) ← prepareProgramFunction arity f tr.callback
      programs := programs.push program
      values := values.push (← input.foldM (encodeTerm s.locals) (fun a b => pure (mkPair a b)))
  let mut guards := #[]
  let mut type := theoremDecl.type
  for (sig, p) in source.predicates.zip predicates do
    let body := Nat.repeat openMotive sig.arity p
    let code ← encodeFormula (s.locals + sig.arity) body
    programs := programs.push code
    if sig.sort == .qf then
      guards := guards.push (← quantifierFree s.lets code)
      let .imp _ rest := type | throwError "expected a quantifier-free predicate premise"
      type := rest
  let .app _ template := type | throwError "expected first-order provability"
  let template := template.instantiate programs.toList
  let h := lift s.Γ template (applyTheorem target [] programs.toList guards.toList)
  let (code, proof) ← instantiateAll s.Γ template h values.reverse.toList
  let (code, proof) ← if predicates.isEmpty then pure (code, proof) else do
    let (next, h) ← instantiatePredicates code
    pure (next, transportCode s.Γ code next h proof)
  let a := source.type.instantiate functions predicates
  let expected ← quoteFormula s.locals a
  let proof := ShareCommon.shareCommon' proof
  if code == expected.code then return ⟨a, proof⟩
  let some provided := expected.withCode code |
    throwError "translation of `{name}` has different formula constructors"
  let h ← formulaImplication provided expected
  return ⟨a, mp s.Γ code expected.code (lift s.Γ (imp code expected.code) h) proof⟩

private partial def replay (s : Scope) (context : Core.Context) (p : Proof)
    (expected : Option Predicate := none) : DeriveM Replay := do
  let infer : DeriveM Predicate := do
    checked (inferProof (← read).depth (← environment) context p)
  let leaf (name : Name) (args : List Term) : DeriveM Replay := do
    let a ← infer
    return ⟨a, lift s.Γ (← s.encode a) (lemma name args)⟩
  match p with
  | .hyp i =>
    let a ← infer
    if let some (some j) := s.entries[i]? then return ⟨a, .hyp (s.lets - 1 - j)⟩
    let index := ((s.entries.take i).filter Option.isNone).length
    let some (code, h) := assumptionProof language axioms s.Γ index |
      throwError "missing source hypothesis {i}"
    return ⟨a, ← convertCode s.Γ code (← s.encode a) h⟩
  | .trueIntro => leaf `FOL.Provable.verum_intro []
  | .impIntro _ a body =>
    let A ← s.encode a
    let conclusion ← match expected with
      | some expected =>
        match ← whnf expected with
        | .imp _ b => pure (some b)
        | _ => pure none
      | none => pure none
    let inner := context.pushProof a
    let child ← replay (s.assume A) inner body conclusion
    return ⟨.imp a child.formula, introduce s.Γ A (← s.encode child.formula) child.proof⟩
  -- A witness and its proof are local to the continuation. Bind them together so each
  -- use refers to the same number and the same derivation of its property.
  | .impElim (.forallElim (.forallIntro _ motive (.impIntro _ a body)) arg) value =>
    let localProof := s.lets > 0 || !crossesBinder body
    let x ← encodeTerm s.locals arg
    let .imp lhs rhs ← whnf (.app motive arg) | throwError "missing implication"
    let val ← replay s context value (some lhs)
    let h := ShareCommon.shareCommon' (← val.convert s lhs)
    let .imp _ conclusion ← whnf (openMotive motive) | throwError "missing premise"
    if localProof then
      let inner := { s.bindProof with locals := s.locals + 1, Γ := s.Γ.shift }
      let cfg ← read
      let outer ← (List.range s.locals).mapM fun i => do
        return (← encodeTerm s.locals (.bvar i)).shift
      let action : DeriveM Proof := do
        let premise := sequent language axioms inner.Γ (← inner.encode a)
        let result := sequent language axioms inner.Γ (← inner.encode conclusion)
        let p ← replay inner (context.pushLocal.pushProof a) body (some conclusion)
        let fn := Proof.impIntro `h premise (← p.convert inner conclusion)
        return .forallIntro `x (.lam `x (.imp premise result)) fn
      let proof ← action.run { cfg with
        inputSlots := .bvar 0 :: outer
        objectLocals := some (cfg.objectDepth s.locals) }
      return ⟨rhs, .impElim (.forallElim proof x) h⟩
    let A ← underInputs s.locals 0 [x] (encodeFormula (s.locals + 1) a)
    let inner := { s.assume A with locals := s.locals + 1 }
    let child : DeriveM Proof := do
      let p ← replay inner (context.pushLocal.pushProof a) body (some conclusion)
      p.convert inner conclusion
    let pr ← underInputs s.locals 0 [x] child
    let B ← s.encode rhs
    return ⟨rhs, mp s.Γ A B (introduce s.Γ A B pr) h⟩
  | .impElim (.impIntro _ a body) value =>
    let value ← replay s context value (some a)
    let h := ShareCommon.shareCommon' (← value.convert s a)
    let A ← s.encode a
    if s.lets == 0 then
      let child ← replay (s.assume A) (context.pushProof a) body expected
      let B ← s.encode child.formula
      return ⟨child.formula, mp s.Γ A B (introduce s.Γ A B child.proof) h⟩
    let child ← replay s.bindProof (context.pushProof a) body expected
    let assumption := sequent language axioms s.Γ A
    return ⟨child.formula, Proof.letE `h assumption h child.proof⟩
  | .impElim f a =>
    let fn ← replay s context f
    let .imp lhs rhs ← whnf fn.formula | throwError "expected a source implication"
    let arg ← replay s context a
    let h ← arg.convert s lhs
    return ⟨rhs, mp s.Γ (← s.encode lhs) (← s.encode rhs) fn.proof h⟩
  | .andIntro a b =>
    let lhs ← replay s context a
    let rhs ← replay s context b
    return ⟨.and lhs.formula rhs.formula, rule `FOL.Sequent.conj_intro
      [s.Γ, ← s.encode lhs.formula, ← s.encode rhs.formula] [lhs.proof, rhs.proof]⟩
  | .andLeft a b => leaf `FOL.Provable.conj_left [← s.encode a, ← s.encode b]
  | .andRight a b => leaf `FOL.Provable.conj_right [← s.encode a, ← s.encode b]
  | .orLeft a b => leaf `FOL.Provable.disj_intro_left [← s.encode a, ← s.encode b]
  | .orRight a b => leaf `FOL.Provable.disj_intro_right [← s.encode a, ← s.encode b]
  | .orElim a b c => leaf `FOL.Provable.disj_elim [← s.encode a, ← s.encode b, ← s.encode c]
  | .falseElim a => leaf `FOL.Provable.falsum_imp [← s.encode a]
  | .lem a => leaf `FOL.Provable.disj_neg [← s.encode a]
  | .forallIntro _ motive body =>
    let inner ← s.bind
    let a := openMotive motive
    let locals := context.pushLocal
    let child ← replay inner locals body (some a)
    let h ← child.convert inner a
    return ⟨.all motive, ← generalize s (← inner.encode a) h⟩
  | .forallElim (.forallElim (.eqSubst motive) a) b =>
    let (_, h) ← substituteAt s motive a b
    return ⟨.imp (.equal a b) (.imp (.app motive a) (.app motive b)), h⟩
  | .forallElim .eqRefl t =>
    let x ← encodeTerm s.locals t
    return ⟨.equal t t, lift s.Γ (equal x x) (lemma `FOL.Provable.reflexivity [x])⟩
  | .forallElim .. =>
    let rec collect : Proof → List Term → Proof × List Term
      | .forallElim f x, xs => collect f (x :: xs)
      | f, xs => (f, xs)
    let (f, args) := collect p []
    let child ← replay s context f
    let mut a := child.formula
    for x in args do
      let .all motive ← whnf a | throwError "expected a source universal"
      a := .app motive x
    let values ← args.mapM (encodeTerm s.locals)
    let (code, h) ← instantiateAll s.Γ (← s.encode child.formula) child.proof values
    return ⟨a, ← convertCode s.Γ code (← s.encode a) h⟩
  | .existsIntro motive witness proof =>
    let child ← replay s context proof
    let h ← child.convert s (.app motive witness)
    let body ← encodeFormula (s.locals + 1) (openMotive motive)
    let x ← encodeTerm s.locals witness
    let h ← convertInstance s.Γ body x (← s.encode (.app motive witness)) h true
    return ⟨.ex motive, rule `FOL.Sequent.ex_intro [s.Γ, body, x] [h]⟩
  | .existsElim motive target =>
    return ⟨existentialEliminationType motive target, ← eliminateExists s motive target⟩
  | .ascribe a body =>
    let child ← replay s context body (some a)
    return ⟨a, ← child.convert s a⟩
  | .eqRefl =>
    let x := var 0
    let a := equal x x
    let inner ← s.bind
    let h := lift inner.Γ a (lemma `FOL.Provable.reflexivity [x])
    return ⟨reflexivityType, ← generalize s a h⟩
  | .eqSubst motive => return ⟨substitutionType motive, ← substituteEquality s motive⟩
  | .theoremE name functions predicates => applyTranslation s name functions predicates
  | .succNeZero =>
    let a := neg (equal (succTerm (var 0)) zeroTerm)
    return ⟨successorNonzeroType, lift s.Γ (all a) (applyTheorem `FOL.PRA.succ_ne_zero)⟩
  | .succInj =>
    let x := var 1
    let y := var 0
    let a := imp (equal (succTerm x) (succTerm y)) (equal x y)
    return ⟨successorInjectivityType,
      lift s.Γ (all (all a)) (applyTheorem `FOL.PRA.succ_injective)⟩
  | .induction motive =>
    let type ← infer
    return ⟨type, ← replayInduction s motive type⟩

private def FormulaSyntax.specialize (env : Core.Environment) : FormulaSyntax → FormulaSyntax
  | .atom n p k args xs => .atom n p k args (xs.map fun x => (specializeTerm env x).rhs)
  | .equal n a b x y => .equal n a b (specializeTerm env x).rhs (specializeTerm env y).rhs
  | .imp p q => .imp (p.specialize env) (q.specialize env)
  | .conj p q => .conj (p.specialize env) (q.specialize env)
  | .disj p q => .disj (p.specialize env) (q.specialize env)
  | .all p => .all (p.specialize env)
  | .ex p => .ex (p.specialize env)
  | .falsum => .falsum
  | .verum => .verum

private def specializedTermEquality (env : Core.Environment) (_ : Nat) (_ _ x y : Term) :
    DeriveM Proof := do
  if x == y then return applyTheorem `FOL.PRA.Evaluation.refl [x]
  let forward := specializeTerm env x
  if forward.rhs == y then return forward.proof
  let reverse := specializeTerm env y
  if reverse.rhs == x then
    return applyTheorem `FOL.PRA.Evaluation.symm [y, x] [] [reverse.proof]
  throwError "cannot relate the packed and specialized program calls"

private def Translation.statement (tr : Translation) (a : Term) : Predicate :=
  tr.guards.foldr (fun p body => .imp (guardType p) body) (provable language axioms a)

private def publish (ref : Syntax) (a : Term) (proof : Proof) : DeriveM Unit := do
  let tr ← read
  let body := tr.guards.foldr (fun p h => Proof.impIntro `qf (guardType p) h) proof
  publishChecked (.theoremE ⟨tr.target, tr.parameters, tr.statement a, body⟩) ref

private def transfer (source : TheoremDefinition) (target : Syntax) (publicCode : Bool) :
    DeriveM Unit := do
  let tr ← read
  let packed ← quoteFormula 0 source.type
  let specialize := publicCode && (!source.functions.isEmpty ||
    (packed.specialize (← environment)).code != packed.code)
  let name := if specialize then tr.target ++ `internal else tr.target
  let replayed ← replay {} tr.sourceContext source.body (some source.type)
  let p ← replayed.convert {} source.type
  let mut proof := ofSequent language axioms emptyList packed.code p
  let mut code := packed.code
  for _ in source.functions do
    proof := rule `FOL.Provable.gen [code] [proof]
    code := all code
  (publish target code proof).run { tr with target := name }
  modifyEnv (translatedTheorems.addEntry · (source.name, name))
  if specialize then
    let action : DeriveM Unit := do
      let fs := (List.range source.functions.length).map Term.parameter
      let ps := (List.range source.predicates.length).map Predicate.parameter
      let r ← applyTranslation {} source.name fs ps
      let env ← environment
      let a ← quoteFormula 0 source.type
      let b := a.specialize env
      let mut h := ofSequent language axioms emptyList a.code r.proof
      if a.code != b.code then
        let convert ← formulaImplication a b (specializedTermEquality env)
        h := rule `FOL.Provable.mp [a.code, b.code] [convert, h]
      publish target b.code h
    action.run (configuration source tr.target tr.depth false)

end PRAProver.Library.FOL.PRA.Derive.Command

end

public meta section

namespace PRAProver.Library.FOL.PRA.Derive.Command

open Lean Elab Command PRAProver.Surface
open PRAProver.Library.Tactic.Construction

/-- Use an existing first-order proof when translating a call to a source theorem.
Check the proof against the translation of the source statement before recording it. -/
def registerFolPraDeriver (source target : Name) : CommandElabM Unit := do
  let core := CoreEnvironment.getState (← getEnv)
  let some (.theoremE decl) := core.lookup source | throwError "expected a checked PRA theorem"
  let depth := pra.maxDepth.get (← getOptions)
  let tr := configuration decl target depth
  let a ← (encodeFormula 0 decl.type).run tr
  let expected := tr.statement (decl.functions.foldl (fun b _ => all b) a)
  let args := (List.range tr.parameters.length).map Core.Term.parameter
  let context : Core.Context := { functions := Core.Parameter.functions tr.parameters }
  match Core.checkProof depth core context (applyTheorem target [] args) expected with
  | .error e => throwError "cannot use `{target}` for `{source}`: {e.message}"
  | .ok _ => modifyEnv (translatedTheorems.addEntry · (source, target))

declare_syntax_cat folPraOption
syntax "(" &"public" " := " &"true" ")" : folPraOption
syntax (name := deriveFolPra)
  "derive_fol_pra " folPraOption* ident " as " ident : praDecl
syntax (name := registerFolPraDeriverCmd)
  "register_fol_pra_deriver " ident " as " ident : praDecl

/-- Register the checked first-order translation of a theorem named in a PRA block. -/
@[command_elab PRAProver.Surface.praEntry]
def elaborateRegisterFolPraDeriver : CommandElab := fun stx => do
  let `(praDecl| register_fol_pra_deriver $source:ident as $target:ident) := stx[0]
    | throwUnsupportedSyntax
  let env := CoreEnvironment.getState (← getEnv)
  let some (.theoremE sourceDecl) ← resolveDeclaration? env source.getId |
    throwErrorAt source "expected a checked PRA source theorem"
  let some (.theoremE targetDecl) ← resolveDeclaration? env target.getId |
    throwErrorAt target "expected a checked first-order PRA theorem"
  withRef target <| registerFolPraDeriver sourceDecl.name targetDecl.name

private def resolveSource (source : Ident) : CommandElabM Core.TheoremDefinition := do
  let env := CoreEnvironment.getState (← getEnv)
  let some (.theoremE declaration) ← resolveDeclaration? env source.getId |
    throwErrorAt source "derive_fol_pra expects a checked PRA theorem"
  return declaration

private def derive (declaration : Core.TheoremDefinition) (ref : Syntax)
    (target : Name := `FOL.PRA.Derived ++ declaration.name) (publicCode := false) :
    CommandElabM Unit := do
  let tr := configuration declaration target (pra.maxDepth.get (← getOptions))
  let initial ← getEnv
  try
    (transfer declaration ref publicCode).run tr
  catch e =>
    setEnv initial
    if e.isInterrupt then throw e
    throwError "translating `{declaration.name}`: {e.toMessageData}"

/-- Publish the first-order derivation of a checked PRA theorem. -/
@[command_elab PRAProver.Surface.praEntry]
def elaborateDeriveFolPra : CommandElab := fun stx => do
  let `(praDecl| derive_fol_pra $opts:folPraOption* $source:ident as $target:ident) := stx[0]
    | throwUnsupportedSyntax
  if opts.size > 1 then throwErrorAt opts[1]! "duplicate public option"
  let ns ← getCurrNamespace
  let name := if target.getId.getRoot == `_root_ then
    target.getId.replacePrefix `_root_ .anonymous
    else ns ++ target.getId
  withRef source <| derive (← resolveSource source) target name (!opts.isEmpty)

syntax (name := deriveFolPraList) "derive_fol_pra " ident+ : praDecl

/-- Translate each theorem in order and keep its source name under `FOL.PRA.Derived`. -/
@[command_elab PRAProver.Surface.praEntry]
def elaborateDeriveFolPraList : CommandElab := fun stx => do
  let `(praDecl| derive_fol_pra $sources:ident*) := stx[0] | throwUnsupportedSyntax
  for source in sources do
    withRef source <| derive (← resolveSource source) source

end PRAProver.Library.FOL.PRA.Derive.Command
