module

public meta import PRAProver.Library.FOL.DSL.Theory
public meta import PRAProver.Library.Tactic.Witness.SigmaInduction

/-!
# FOL expressions in PRA declarations

FOL quotations expand to ordinary PRA expressions before elaboration. A splice supplies a
numerical syntax code in the surrounding context; entering a quantifier shifts its free positions.
Syntax parameters describe a result kind and an explicit argument arity. Their captured variables
are transported beneath new binders, and application fills the explicit slots in reverse numerical
order: the last argument occupies position zero. Definitions receive contextual codes as
numerical declaration parameters or ordinary numerical arguments.

The application form `(D a₁ … aₘ)` supplies the PRA parameters of a definition or a theorem.
Each argument is read by the declared kind of its parameter: a term or formula parameter takes
first-order syntax, and any other parameter takes a PRA expression.

- `termExpression` and `formulaExpression` expand notation to PRA syntax constructors.
- `applicationExpression` expands the application form of a theorem or of an ordinary PRA
  declaration; `headSignature` lists the parameters that the form supplies.
- `elaborateTheorem` checks proofs through the ordinary PRA elaborator.
- `expandQuotation` makes provability notation available inside ordinary PRA expressions.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean Elab Command PRAProver.Surface

def expressionCall (name : Name) (args : List (TSyntax `praExpr)) :
    CommandElabM (TSyntax `praExpr) := do
  let mut result ← `(praExpr| $(mkIdent (`_root_ ++ name)):ident)
  for arg in args do result ← `(praExpr| $result ($arg))
  return result

private def numberExpression (n : Nat) : CommandElabM (TSyntax `praExpr) :=
  `(praExpr| $(Syntax.mkNumLit (toString n)):num)

private def languageExpression (L : LanguageInfo) : CommandElabM (TSyntax `praExpr) :=
  expressionCall (L.name ++ `language) []

/-- The number of a symbol, written as the definition that `fol_language` creates for it. For a
family, `indices` select the member. -/
private def symbolExpression (L : LanguageInfo) (symbol : Name)
    (indices : List (TSyntax `praExpr) := []) : CommandElabM (TSyntax `praExpr) :=
  expressionCall (L.symbolName symbol) indices

private def tupleExpression (xs : List (TSyntax `praExpr)) :
    CommandElabM (TSyntax `praExpr) := do
  match xs with
  | [] => numberExpression 0
  | [x] => pure x
  | x :: xs => expressionCall `pair [x, ← tupleExpression xs]

/-- Transport a syntax code beneath new binders while protecting its explicit slots. -/
private def shiftExpression (L : LanguageInfo) (depth : Nat) (value : TSyntax `praExpr)
    (formula : Bool := false) (arity : Nat := 0) : CommandElabM (TSyntax `praExpr) := do
  if depth == 0 then return value
  let language ← languageExpression L
  if !formula && arity == 0 then
    return ← expressionCall `FOL.Term.shift [language, ← numberExpression depth, value]
  let mut substitution ← expressionCall `FOL.shiftSubst [language, ← numberExpression depth]
  if arity > 0 then
    substitution ← expressionCall `FOL.liftSubst
      [substitution, language, ← numberExpression arity]
  expressionCall (if formula then `FOL.Formula.subst else `FOL.Term.subst)
    [substitution, language, value]

/-- Fill explicit slots in source order, with the last argument at index zero. -/
private def applySyntax (L : LanguageInfo) (formula : Bool) (value : TSyntax `praExpr)
    (arguments : List (TSyntax `praExpr)) (depth : Nat) : CommandElabM (TSyntax `praExpr) := do
  if arguments.isEmpty then return ← shiftExpression L depth value formula
  let language ← languageExpression L
  let mut substitution ← expressionCall `FOL.shiftSubst [language, ← numberExpression depth]
  for argument in arguments do
    substitution ← expressionCall `FOL.consSubst [argument, substitution]
  expressionCall (if formula then `FOL.Formula.subst else `FOL.Term.subst)
    [substitution, language, value]

/-- The numeral at the leaf of a language's numeral notation, such as `0` in arithmetic. -/
private partial def numeralLeaf? (stx : Syntax) : Option (TSyntax `num) :=
  if stx.isOfKind numLitKind then some ⟨stx⟩
  else if stx.getNumArgs == 1 then numeralLeaf? stx[0] else none

/-- The reading of `arg` as a named argument `(x := a)`, when it has one. -/
def namedArgument? (arg : TSyntax `folArg) : Option (TSyntax `folArg) :=
  ((argumentReadings arg).find? (·.isOfKind ``namedArg)).map (⟨·⟩)

/-- Whether `arg` is the hole `_`. -/
def isHoleArgument (arg : TSyntax `folArg) : Bool :=
  (argumentReadings arg).any fun reading =>
    reading.isOfKind ``praArg && reading[0].isOfKind ``PRAProver.Surface.praHole

/-- Select the reading of an argument by the parameter `expected` it fills: the term reading for
a term parameter, the formula reading for a formula parameter, and the PRA reading when the
parameter is no syntax. A lambda is a first-order reading of either kind. An argument that only
another grammar accepts is kept, and the reader of the parameter's kind reports it. -/
private def selectReading (expected : Option SyntaxParameter) (arg : TSyntax `folArg) :
    TSyntax `folArg :=
  let readings := argumentReadings arg
  let find (kind : SyntaxNodeKind) := readings.find? (·.isOfKind kind)
  let wanted := match expected with
    | none => find ``praArg
    | some p =>
      (find ``lambdaArg).orElse fun _ =>
        ((if p.isFormula then none else find ``termArg).orElse fun _ => find ``formulaArg)
  ⟨(wanted.getD readings[0]!)⟩

mutual

/-- Read an argument of the application form as a PRA expression: its PRA reading when the PRA
grammar accepts it, otherwise a braced splice or a named argument. -/
partial def argumentAsPra (arg : TSyntax `folArg) : CommandElabM (TSyntax `praExpr) :=
  withRef arg do
  if let some reading := (argumentReadings arg).find? (·.isOfKind ``praArg) then
    return ⟨reading[0]⟩
  if let some named := namedArgument? arg then
    let `(folArg| ($x:ident := $value:folArg)) := named | throwUnsupportedSyntax
    return ← `(praExpr| ($x:ident := $(← argumentAsPra value)))
  if let some reading := (argumentReadings arg).find? (·.isOfKind ``formulaArg) then
    return ← formulaAsPra ⟨reading[0]⟩
  if let some reading := (argumentReadings arg).find? (·.isOfKind ``termArg) then
    return ← termAsPra ⟨reading[0]⟩
  throwErrorAt arg "expected a PRA expression; write it as a braced splice"

partial def formulaAsPra (s : TSyntax `folFormula) : CommandElabM (TSyntax `praExpr) :=
  withRef s do
  let stx := s.raw
  if stx.isOfKind ``formulaSplice then return ⟨stx[2]⟩
  if stx.isOfKind ``formulaApplication then return ← applicationAsPra stx
  if let some n := numeralLeaf? stx then return ← `(praExpr| $n:num)
  if stx.isOfKind ``formulaTerm || stx.isOfKind ``formulaTermWide then
    return ← termAsPra ⟨stx[0]⟩
  match s with
  | `(folFormula| ($a:folFormula)) => return ← `(praExpr| ($(← formulaAsPra a)))
  | `(folFormula| $n:ident) => `(praExpr| $n:ident)
  | _ => throwErrorAt s "expected a PRA expression; write it as a braced splice"

partial def termAsPra (s : TSyntax `folTerm) : CommandElabM (TSyntax `praExpr) :=
  withRef s do
  let stx := s.raw
  if stx.isOfKind ``termSplice then return ⟨stx[2]⟩
  if stx.isOfKind ``termApplication then return ← applicationAsPra stx
  match s with
  | `(folTerm| ($t:folTerm)) => return ← `(praExpr| ($(← termAsPra t)))
  | `(folTerm| $n:ident) => `(praExpr| $n:ident)
  | _ => throwErrorAt s "expected a PRA expression; write it as a braced splice"

private partial def applicationAsPra (stx : Syntax) : CommandElabM (TSyntax `praExpr) := do
  let mut result ← `(praExpr| $(⟨stx[1]⟩):ident)
  for arg in stx[2].getArgs do result ← `(praExpr| $result $(← argumentAsPra ⟨arg⟩))
  return result

end

/-- Abstract the arguments still expected by a partially applied syntax value. -/
partial def completeApplication (body : Syntax) (expected : SyntaxParameter) (bound : List Name) :
    CommandElabM (Syntax × List Name) := do
  if expected.arity == 0 then return (body, bound)
  if let `(folFormula| ($inner:folFormula)) := body then
    return ← completeApplication inner expected bound
  if let `(folTerm| ($inner:folTerm)) := body then
    return ← completeApplication inner expected bound
  -- An application form without parentheses expands to the parenthesized form.
  if let some expanded ← Lean.Elab.liftMacroM (expandMacro? body) then
    return ← completeApplication expanded expected bound
  let names ← (List.range expected.arity).mapM fun _ => do
    let name ← liftCoreM (mkFreshUserName `_folSlot)
    pure (Name.mkSimple name.toString)
  let slots ← names.toArray.mapM fun name => `(folTerm| $(mkIdent name):ident)
  let slotList (existing : Array Syntax) :=
    Syntax.mkSep (existing ++ slots.map (·.raw)) (mkAtom ",")
  -- A definition typed with arrows takes the missing term arguments in the application form:
  -- `D a` for a parameter with two places stands for `fun x y => D a x y`.
  let takesArguments (head : Syntax) (given : Nat) : CommandElabM Bool := do
    unless head.isIdent do return false
    let some d ← findDefinition head.getId.eraseMacroScopes | return false
    let explicit := d.binders.filter fun binder => !d.implicit.contains binder
    unless d.resultArity == 0 && given + expected.arity == explicit.size do return false
    return (explicit.extract given explicit.size).all fun binder =>
      d.syntaxParameters.any fun p => p.name == binder && !p.isFormula && p.arity == 0
  let arguments : Array Syntax := slots.map fun slot =>
    mkNode ``formulaArg #[mkNode ``formulaTerm #[slot.raw]]
  let applicationKind := if expected.isFormula then ``formulaApplication else ``termApplication
  if body.isOfKind ``formulaApplication || body.isOfKind ``termApplication then
    let given := (body[2].getArgs.filter fun a => !a.isOfKind ``namedArg).size
    if ← takesArguments body[1] given then
      return (body.setArg 2 (mkNullNode (body[2].getArgs ++ arguments)), names.reverse ++ bound)
  if body.isIdent || (body.getNumArgs == 1 && body[0].isIdent) then
    let head := if body.isIdent then body else body[0]
    if ← takesArguments head 0 then
      return (mkNode applicationKind #[mkAtom "(", head, mkNullNode arguments, mkAtom ")"],
        names.reverse ++ bound)
  if body.isOfKind ``formulaApplicationSlots || body.isOfKind ``termApplicationSlots then
    return (body.setArg 5 (slotList body[5].getSepArgs), names.reverse ++ bound)
  if body.isOfKind ``formulaApplication || body.isOfKind ``termApplication then
    let kind := if expected.isFormula then ``formulaApplicationSlots else ``termApplicationSlots
    return (.node .none kind (body.getArgs ++ #[mkAtom "(", slotList #[], mkAtom ")"]),
      names.reverse ++ bound)
  let result ← if expected.isFormula then do
      let (name, arguments) ← match body with
        | `(folFormula| $name:ident) => pure (name, #[])
        | `(folFormula| $name:ident($args:folTerm,*)) => pure (name, args.getElems)
        | _ => throwErrorAt body "expected a predicate or a partial predicate application"
      let args := arguments ++ slots
      pure (← `(folFormula| $name:ident($args,*))).raw
    else do
      let (name, arguments) ← match body with
        | `(folTerm| $name:ident) => pure (name, #[])
        | `(folTerm| $name:ident($args:folTerm,*)) => pure (name, args.getElems)
        | _ => throwErrorAt body "expected a function or a partial function application"
      let args := arguments ++ slots
      pure (← `(folTerm| $name:ident($args,*))).raw
  return (result, names.reverse ++ bound)

/-- The parameters that the application form supplies for a head: the explicit parameters in
order, each with its first-order kind when it has one, and the implicit parameters that a named
argument may fill. The explicit result binders of a definition are left out, since the slot list
fills them. A head that is not a declaration takes PRA arguments only. -/
structure HeadSignature where
  /-- The resolved declaration, when the head names one. -/
  name : Option Name := none
  explicit : Array (Name × Option SyntaxKind) := #[]
  implicit : Array Name := #[]
  isDefinition : Bool := false

def headSignature (name : Name) : CommandElabM HeadSignature := do
  if let some d ← findDefinition name then
    let explicit := d.binders.filterMap fun binder =>
      if d.implicit.contains binder then none
      else some (binder, (d.syntaxParameters.find? (·.name == binder)).map (·.kind))
    return { name := d.name, explicit, implicit := d.implicit, isDefinition := true }
  let some (.theoremE declaration) ←
      resolveDeclaration? (CoreEnvironment.getState (← getEnv)) name | return {}
  let kinds := (((theoremParameters.getState (← getEnv)).find?
    (·.1 == declaration.name)).map (·.2)).getD #[]
  let binders := declaration.parameters.toArray.map fun (parameter : Core.Parameter) =>
    match parameter with
    | .function info _ | .predicate info _ => info
  -- The universal quantifiers at the front of the statement take PRA arguments as well.
  let mut quantified : Array (Name × Option SyntaxKind) := #[]
  let mut type := declaration.type
  while let .all (.lam name body) := type do
    quantified := quantified.push ((name : Name), none)
    type := body
  return {
    name := declaration.name
    explicit := (binders.filterMap fun info =>
      if info.isImplicit then none
      else some (info.name, (kinds.find? (·.name == info.name)).map (·.kind))) ++ quantified
    implicit := binders.filterMap fun info => if info.isImplicit then some info.name else none }

mutual

partial def termExpression (L : LanguageInfo) (bound : List Name) (s : Syntax)
    (parameters : Array SyntaxParameter := #[]) (ambient : Nat := 0) :
    CommandElabM (TSyntax `praExpr) := withRef s do
  addFOLExpressionInfo s "term"
  let environment ← getEnv
  let parameters := if parameters.isEmpty then activeSyntaxParameters.getState environment
    else parameters
  if ← editorInfoEnabled then
    let sourceTerms := (folSourceBinders.getState environment).filterMap fun (ref, kind) =>
      if kind == "term" then some ref.getId.eraseMacroScopes else none
    addFOLNameCompletion L (bound ++ sourceTerms) s parameters.toList false
  if let some expanded ← Lean.Elab.liftMacroM (expandMacro? s) then
    return ← withFOLNotationSource s (termExpression L bound expanded parameters ambient)
  let language ← languageExpression L
  if s.isOfKind ``termSplice then
    return ← shiftExpression L (bound.length + ambient) ⟨s[2]⟩ false
  if s.isOfKind ``termApplication || s.isOfKind ``termApplicationSlots then
    let slots := if s.isOfKind ``termApplicationSlots then s[5].getSepArgs.map (⟨·⟩) else #[]
    return ← functionApplication L bound s[1] slots
      (s[2].getArgs.map (⟨·⟩)) parameters ambient
  let stx : TSyntax `folTerm := ⟨s⟩
  match stx with
  | `(folTerm| #$i:num) =>
    expressionCall `FOL.Term.var [language, ← numberExpression (bound.length + ambient + i.getNat)]
  | `(folTerm| ($t:folTerm)) => termExpression L bound t parameters ambient
  | `(folTerm| $n:ident($args:folTerm,*)) =>
    functionApplication L bound n args.getElems #[] parameters ambient
  | `(folTerm| $n:ident) =>
    if let some i := bound.idxOf? n.getId.eraseMacroScopes then
      addFOLBinderInfo n "term"
      return ← expressionCall `FOL.Term.var [language, ← numberExpression i]
    if let some p := parameters.find? (·.name == n.getId.eraseMacroScopes) then
      unless !p.isFormula && p.arity == 0 do throwError "expected a term of arity zero"
      p.addSourceInfo n
      return ← shiftExpression L (bound.length + ambient) (← `(praExpr| $n:ident))
    if L.constants.contains n.getId.eraseMacroScopes then
      L.addSymbolInfo n n.getId.eraseMacroScopes .constant 0
      return ← expressionCall `FOL.Term.const
        [language, ← symbolExpression L n.getId.eraseMacroScopes]
    if let some d ← findDefinition n.getId.eraseMacroScopes then
      d.addSourceInfo n
      return ← definitionApplication L bound n d #[] #[] false parameters ambient
    if (activeDataParameters.getState (← getEnv)).contains n.getId.eraseMacroScopes then
      throwErrorAt n "ordinary PRA data requires an explicit braced code injection"
    if (folSourceBinders.getState (← getEnv)).any
        (fun (ref, _) => ref.getId.eraseMacroScopes == n.getId.eraseMacroScopes) then
      addFOLBinderInfo n "term"
    shiftExpression L bound.length (← `(praExpr| $n:ident))
  | _ => throwError "unsupported FOL term"

/-- Apply a syntax parameter in its current context. When the arguments name all the bound
variables in order, each slot and each captured free variable keeps its index. -/
private partial def parameterApplication (L : LanguageInfo) (bound : List Name)
    (p : SyntaxParameter) (args : Array (TSyntax `folTerm)) (parameters : Array SyntaxParameter)
    (ambient : Nat) :
    CommandElabM (TSyntax `praExpr) := do
  let value ← `(praExpr| $(mkIdent p.name):ident)
  if ambient == 0 && args.size == bound.length then
    let identity := args.toList.reverse.zipIdx.all fun (arg, i) =>
      match arg with
      | `(folTerm| $x:ident) => bound.idxOf? x.getId.eraseMacroScopes == some i
      | _ => false
    if identity then return value
  let values ← args.toList.mapM (fun t => termExpression L bound t.raw parameters ambient)
  applySyntax L p.isFormula value values (bound.length + ambient)

private partial def functionApplication (L : LanguageInfo) (bound : List Name) (head : Syntax)
    (args : Array (TSyntax `folTerm)) (actuals : Array (TSyntax `folArg))
    (parameters : Array SyntaxParameter) (ambient : Nat) :
    CommandElabM (TSyntax `praExpr) := do
  let name := head.getId.eraseMacroScopes
  if let some p := parameters.find? (·.name == name) then
    unless actuals.isEmpty do
      throwError "term parameter `{name}` takes its arguments in parentheses"
    unless !p.isFormula && p.arity == args.size do
      throwError "term parameter `{name}` expects {p.arity} arguments"
    p.addSourceInfo head
    return ← parameterApplication L bound p args parameters ambient
  -- A name that the language declares denotes its symbol. Other names are looked up as
  -- first-order definitions in the PRA scope.
  if L.hasTermSymbol name then
    L.addSymbolInfo head name (if args.isEmpty then .constant else .function) args.size
    let language ← languageExpression L
    if actuals.isEmpty then
      if args.isEmpty && L.constants.contains name then
        return ← expressionCall `FOL.Term.const [language, ← symbolExpression L name]
      discard <| functionIndex L name args.size
      let values ← args.toList.mapM (fun t => termExpression L bound t.raw parameters ambient)
      return ← expressionCall `FOL.Term.app
        [language, ← symbolExpression L name, ← tupleExpression values]
    -- The application form on a symbol family selects a member: `(d k)` and `(f k)(t₁, …, tₙ)`.
    unless (L.constantFamilies ++ L.functionFamilies).any (·.name == name) do
      throwError "the symbol `{name}` has no PRA parameters"
    let symbol ← symbolExpression L name (← actuals.toList.mapM argumentAsPra)
    if args.isEmpty then
      discard <| familyIndex L.constantFamilies name actuals.size 0
      return ← expressionCall `FOL.Term.const [language, symbol]
    discard <| familyIndex L.functionFamilies name actuals.size args.size
    let values ← args.toList.mapM (fun t => termExpression L bound t.raw parameters ambient)
    return ← expressionCall `FOL.Term.app [language, symbol, ← tupleExpression values]
  if let some d ← findDefinition name then
    d.addSourceInfo head
    return ← definitionApplication L bound head d args actuals false parameters ambient
  throwError "unknown function or term definition `{name}` in `{L.name}`"

/-- Read the arguments of the application form against the explicit parameters of `head`. The
values of the explicit parameters are returned in order, with the named arguments for implicit
parameters after them. -/
private partial def applicationArguments (L : LanguageInfo) (bound : List Name) (head : Name)
    (signature : HeadSignature) (actuals : Array (TSyntax `folArg))
    (parameters : Array SyntaxParameter) (ambient : Nat) :
    CommandElabM (Array (TSyntax `praExpr) × Array (Name × TSyntax `praExpr)) := do
  let mut values := #[]
  let mut named := #[]
  for actual in actuals do
    if let some namedActual := namedArgument? actual then
      let `(folArg| ($x:ident := $value:folArg)) := namedActual | throwUnsupportedSyntax
      let name := x.getId.eraseMacroScopes
      if signature.name.isSome then
        unless signature.implicit.contains name do
          throwErrorAt x "`{name}` is not an implicit parameter of `{head}`"
      if named.any (·.1 == name) then throwErrorAt x "duplicate argument for `{name}`"
      named := named.push (name, ← argumentAsPra value)
      continue
    let expected ← if signature.name.isNone then pure none else
      match signature.explicit[values.size]? with
      | some expected => pure (some expected)
      | none => throwErrorAt actual "`{head}` takes {signature.explicit.size} explicit arguments"
    let value ← match expected with
      | some (name, some kind) =>
        if kind == .nat then argumentAsPra actual
        else
          let reading := selectReading (some ⟨name, kind⟩) actual
          syntaxActual L bound parameters ⟨name, kind⟩ reading ambient
      | _ => argumentAsPra actual
    values := values.push value
  if signature.isDefinition && values.size < signature.explicit.size then
    throwError "missing argument `{(signature.explicit[values.size]!).1}` of `{head}`"
  return (values, named)

private partial def definitionApplication (L : LanguageInfo) (bound : List Name)
    (head : Syntax) (d : DefinitionInfo) (args : Array (TSyntax `folTerm))
    (actuals : Array (TSyntax `folArg)) (formula : Bool)
    (parameters : Array SyntaxParameter) (ambient : Nat := 0) :
    CommandElabM (TSyntax `praExpr) := do
  unless d.language == L.name do throwError "FOL definition `{d.name}` uses another language"
  unless d.isFormula == formula do throwError "FOL definition `{d.name}` has the wrong result kind"
  unless args.size == d.resultArity do
    throwError "FOL definition `{d.name}` expects {d.resultArity} term arguments"
  let (values, named) ← applicationArguments L bound d.name (← headSignature d.name) actuals
    parameters ambient
  let mut result ← `(praExpr| $(mkIdentFrom head (`_root_ ++ d.name) true):ident)
  let mut next := 0
  for binder in d.binders do
    if d.implicit.contains binder then
      if let some (_, value) := named.find? (·.1 == binder) then
        result ← `(praExpr| $result ($(mkIdent binder):ident := $value))
    else
      result ← `(praExpr| $result ($(values[next]!)))
      next := next + 1
  if d.resultArity > 0 then
    let slots := args.toList
    -- A closed value whose raw slots are filled with the slot variables themselves, in order,
    -- is the code itself; this is how a partially applied value reaches a parameter.
    let slotName? (t : Syntax) : Option Name :=
      if t.isIdent then some t.getId.eraseMacroScopes
      else if t.getNumArgs == 1 && t[0].isIdent then some t[0].getId.eraseMacroScopes
      else none
    -- The variables of the scope are the bound variables, then the free variables of the
    -- statement.
    let free := (activeFreeVariables.getState (← getEnv)).toList
    let position (x : Name) : Option Nat :=
      match bound.idxOf? x with
      | some i => some i
      | none => (free.idxOf? x).map (· + bound.length)
    if d.syntaxParameters.isEmpty && slots.zipIdx.all (fun (t, i) =>
        (slotName? t.raw).any fun x => position x == some (d.resultArity - 1 - i)) then
      for slot in slots do
        addFOLBinderInfo (if slot.raw.isIdent then slot.raw else slot.raw[0]) "term"
      return result
    let terms ← slots.mapM fun t => termExpression L bound t.raw parameters ambient
    return ← applySyntax L formula result terms 0
  return result

/-- Elaborate a term or formula argument in the context where it is supplied. -/
private partial def syntaxActual (L : LanguageInfo) (bound : List Name)
    (parameters : Array SyntaxParameter) (expected : SyntaxParameter)
    (actual : TSyntax `folArg) (ambient : Nat := 0) :
    CommandElabM (TSyntax `praExpr) := do
  if actual.raw.isOfKind ``termArg then
    let body := actual.raw[0]
    if body.isOfKind ``termSplice then
      return ← shiftExpression L (bound.length + ambient) ⟨body[2]⟩ expected.isFormula
        expected.arity
    if expected.isFormula then throwErrorAt actual "expected a formula argument"
    let (body, scope) ← completeApplication body expected bound
    return ← termExpression L scope body parameters ambient
  match actual with
  | `(folArg| (fun $xs:ident* => $body:folFormula)) =>
    unless xs.size == expected.arity do
      throwErrorAt actual "expected {expected.arity} explicit binders"
    let scope := xs.toList.reverse.map (·.getId.eraseMacroScopes) ++ bound
    for x in xs do addFOLBinderInfo x "term" (declaration := true)
    withFOLSourceBinders (xs.toList.reverse.map (fun x => (x.raw, "term"))) do
      if expected.isFormula then formulaExpression L scope body parameters ambient
      else termExpression L scope (← formulaAsTerm body) parameters ambient
  | `(folArg| $body:folFormula) =>
    if body.raw.isOfKind ``formulaSplice then
      return ← shiftExpression L (bound.length + ambient) ⟨body.raw[2]⟩ expected.isFormula
        expected.arity
    let body ← if expected.isFormula then pure body.raw else pure (← formulaAsTerm body).raw
    let (body, scope) ← completeApplication body expected bound
    if expected.isFormula then formulaExpression L scope body parameters ambient
    else termExpression L scope body parameters ambient
  | _ =>
    if isHoleArgument actual then return ← `(praExpr| _)
    throwErrorAt actual "expected a {if expected.isFormula then "formula" else "term"} argument; \
      a PRA expression holding a code is written as a braced splice"

partial def formulaExpression (L : LanguageInfo) (bound : List Name) (s : Syntax)
    (parameters : Array SyntaxParameter := #[]) (ambient : Nat := 0) :
    CommandElabM (TSyntax `praExpr) := withRef s do
  addFOLExpressionInfo s "formula"
  let environment ← getEnv
  let parameters := if parameters.isEmpty then activeSyntaxParameters.getState environment
    else parameters
  addFOLNameCompletion L [] s parameters.toList true
  if let some expanded ← Lean.Elab.liftMacroM (expandMacro? s) then
    return ← withFOLNotationSource s (formulaExpression L bound expanded parameters ambient)
  if let `(folFormula| ${$p:praExpr}($args:folTerm,*)) := s then
    let values ← args.getElems.toList.mapM
      (fun t => termExpression L bound t.raw parameters ambient)
    return ← applySyntax L true p values (bound.length + ambient)
  if s.isOfKind ``formulaSplice then
    return ← shiftExpression L (bound.length + ambient) ⟨s[2]⟩ true
  if s.isOfKind ``formulaApplication || s.isOfKind ``formulaApplicationSlots then
    let slots := if s.isOfKind ``formulaApplicationSlots then s[5].getSepArgs.map (⟨·⟩)
      else #[]
    return ← relationApplication L bound s[1] slots
      (s[2].getArgs.map (⟨·⟩)) parameters ambient
  let stx : TSyntax `folFormula := ⟨s⟩
  match stx with
  | `(folFormula| ($a:folFormula)) => formulaExpression L bound a parameters ambient
  | `(folFormula| ⊥) => expressionCall `FOL.Formula.falsum []
  | `(folFormula| ⊤) => expressionCall `FOL.Formula.verum []
  | `(folFormula| $a:folTerm = $b:folTerm) =>
    expressionCall `FOL.Formula.equal
      [← languageExpression L, ← termExpression L bound a parameters ambient,
        ← termExpression L bound b parameters ambient]
  | `(folFormula| $a:folTerm ≠ $b:folTerm) => do
    let eq ← expressionCall `FOL.Formula.equal
      [← languageExpression L, ← termExpression L bound a parameters ambient,
        ← termExpression L bound b parameters ambient]
    expressionCall `FOL.Formula.neg [eq]
  | `(folFormula| ¬ $a:folFormula) =>
    expressionCall `FOL.Formula.neg [← formulaExpression L bound a parameters ambient]
  | `(folFormula| $a:folFormula → $b:folFormula) =>
    expressionCall `FOL.Formula.imp
      [← formulaExpression L bound a parameters ambient,
        ← formulaExpression L bound b parameters ambient]
  | `(folFormula| $a:folFormula ∧ $b:folFormula) =>
    expressionCall `FOL.Formula.conj
      [← formulaExpression L bound a parameters ambient,
        ← formulaExpression L bound b parameters ambient]
  | `(folFormula| $a:folFormula ∨ $b:folFormula) =>
    expressionCall `FOL.Formula.disj
      [← formulaExpression L bound a parameters ambient,
        ← formulaExpression L bound b parameters ambient]
  | `(folFormula| $a:folFormula ↔ $b:folFormula) =>
    let a ← formulaExpression L bound a parameters ambient
    let b ← formulaExpression L bound b parameters ambient
    expressionCall `FOL.Formula.conj
      [← expressionCall `FOL.Formula.imp [a, b], ← expressionCall `FOL.Formula.imp [b, a]]
  | `(folFormula| ∀ $xs:ident* , $a:folFormula)
  | `(folFormula| ∃ $xs:ident* , $a:folFormula) =>
    let variables := xs.toList.reverse.map (·.getId.eraseMacroScopes) ++ bound
    for x in xs do addFOLBinderInfo x "term" (declaration := true)
    let mut body ← withFOLSourceBinders (xs.toList.reverse.map (fun x => (x.raw, "term"))) <|
      formulaExpression L variables a parameters ambient
    let constructorName := if s[0].getAtomVal.trimAscii.toString == "∃" then
      `FOL.Formula.ex else `FOL.Formula.all
    for _ in xs do body ← expressionCall constructorName [body]
    return body
  | `(folFormula| $n:ident($args:folTerm,*)) =>
    relationApplication L bound n args.getElems #[] parameters ambient
  | `(folFormula| $n:ident) =>
    relationApplication L bound n #[] #[] parameters ambient
  | _ => throwError "unsupported FOL formula"

private partial def relationApplication (L : LanguageInfo) (bound : List Name) (head : Syntax)
    (args : Array (TSyntax `folTerm)) (actuals : Array (TSyntax `folArg))
    (parameters : Array SyntaxParameter) (ambient : Nat) :
    CommandElabM (TSyntax `praExpr) := do
  let name := head.getId.eraseMacroScopes
  if let some p := parameters.find? (·.name == name) then
    unless actuals.isEmpty do
      throwError "formula parameter `{name}` takes its arguments in parentheses"
    unless p.isFormula && p.arity == args.size do
      throwError "formula parameter `{name}` expects {p.arity} arguments"
    p.addSourceInfo head
    return ← parameterApplication L bound p args parameters ambient
  -- A name that the language declares denotes its symbol. Other names are looked up as
  -- first-order definitions in the PRA scope.
  if L.hasRelationSymbol name then
    L.addSymbolInfo head name .relation args.size
    let language ← languageExpression L
    let values ← args.toList.mapM (fun t => termExpression L bound t.raw parameters ambient)
    if actuals.isEmpty then
      unless L.relations.any (fun (n, k) => n == name && k == args.size) do
        throwError "unknown relation `{name}` of arity {args.size} in `{L.name}`"
      return ← expressionCall `FOL.Formula.rel
        [language, ← symbolExpression L name, ← tupleExpression values]
    -- The application form on a relation family selects a member: `(R k)(t₁, …, tₙ)`.
    let symbol ← symbolExpression L name (← actuals.toList.mapM argumentAsPra)
    discard <| familyIndex L.relationFamilies name actuals.size args.size
    return ← expressionCall `FOL.Formula.rel [language, symbol, ← tupleExpression values]
  if let some d ← findDefinition name then
    d.addSourceInfo head
    return ← definitionApplication L bound head d args actuals true parameters ambient
  throwError "unknown relation or formula definition `{name}`"

/-- Expand the application form `(head a₁ … aₘ)` of a theorem, a local PRA proof, or another
PRA declaration to a PRA application. The arguments are read by the kinds of the parameters of
`head`; a head without a declaration takes PRA arguments. For a theorem, the arguments after
its parameters are returned separately: they are proofs of its PRA antecedents. -/
partial def applicationHead (L : LanguageInfo) (bound : List Name) (head : Ident)
    (actuals : Array (TSyntax `folArg)) (parameters : Array SyntaxParameter := #[])
    (ambient : Nat := 0) :
    CommandElabM (TSyntax `praExpr × Array (TSyntax `folArg)) := withRef head do
  let environment ← getEnv
  let parameters := if parameters.isEmpty then activeSyntaxParameters.getState environment
    else parameters
  let name := head.getId.eraseMacroScopes
  let signature ← headSignature name
  if let some resolved := signature.name then addFOLDeclarationInfo head resolved
  if signature.isDefinition then
    throwError "`{name}` is a first-order definition; its application is a term or a formula"
  let (actuals, antecedents) := if signature.name.isNone then (actuals, #[]) else
    let positional := actuals.filter fun actual => (namedArgument? actual).isNone
    let extra := positional.size - signature.explicit.size
    (actuals.extract 0 (actuals.size - extra), actuals.extract (actuals.size - extra) actuals.size)
  let (values, named) ← applicationArguments L bound name signature actuals parameters ambient
  let mut result ← match signature.name with
    | some resolved => `(praExpr| $(mkIdentFrom head (`_root_ ++ resolved)):ident)
    | none => `(praExpr| $head:ident)
  for value in values do result ← `(praExpr| $result ($value))
  for (x, value) in named do result ← `(praExpr| $result ($(mkIdent x):ident := $value))
  return (result, antecedents)

/-- The application form as one PRA expression, applying a theorem to the proofs of its PRA
antecedents as well. -/
partial def applicationExpression (L : LanguageInfo) (bound : List Name) (head : Ident)
    (actuals : Array (TSyntax `folArg)) (parameters : Array SyntaxParameter := #[])
    (ambient : Nat := 0) : CommandElabM (TSyntax `praExpr) := do
  let (result, antecedents) ← applicationHead L bound head actuals parameters ambient
  let mut result := result
  for antecedent in antecedents do result ← `(praExpr| $result ($(← argumentAsPra antecedent)))
  return result

end

private def theoryExpression (ref : TSyntax ``folTheoryRef)
    (parameters : Array SyntaxParameter := #[]) : CommandElabM (TheoryInfo × TSyntax `praExpr) := do
  let `(folTheoryRef| $T:ident $[+ $axioms:ident]*) := ref | throwUnsupportedSyntax
  let theory ← withRef T <| findTheory T.getId
  theory.addSourceInfo T
  let mut test ← expressionCall (theory.name ++ `isAxiomOf) []
  for a in axioms do
    let code ← formulaExpression theory.language [] (← `(folFormula| $a:ident)) parameters
    test ← expressionCall `FOL.withAxiom [test, code]
  return (theory, test)

@[pra_expander provableQuote, pra_expander openProvableQuote,
  pra_expander termQuote, pra_expander formulaQuote]
def expandQuotation : ExpressionExpander := fun stx => do
  match stx with
  | `(praExpr| fol_term [ $L:ident | $t:folTerm ]) =>
    let language ← findLanguage L.getId.eraseMacroScopes
    language.addSourceInfo L
    termExpression language [] t
  | `(praExpr| fol_formula [ $L:ident | $a:folFormula ]) =>
    let language ← findLanguage L.getId.eraseMacroScopes
    language.addSourceInfo L
    formulaExpression language [] a
  | _ =>
    let (ref, formula, free) ← match stx with
      | `(praExpr| $T:folTheoryRef ⊢ $a:folFormula) => pure (T, a, #[])
      | `(praExpr| $T:folTheoryRef ⊢ free $xs:ident* | $a:folFormula) =>
        pure (T, a, xs)
      | _ => throwUnsupportedSyntax
    let (T, test) ← theoryExpression ref
    let previousFree := activeFreeVariables.getState (← getEnv)
    modifyEnv (activeFreeVariables.setState · (free.map (·.getId.eraseMacroScopes)))
    let mut body ← try formulaExpression T.language [] formula
      finally modifyEnv (activeFreeVariables.setState · previousFree)
    for (x, i) in free.toList.zipIdx do
      let value ← expressionCall `FOL.Term.var
        [← languageExpression T.language, ← numberExpression i]
      body ← `(praExpr| let $x:ident := $value; $body)
    expressionCall `FOL.Provable
      [← languageExpression T.language, test, body]

@[command_elab PRAProver.Surface.praEntry]
def elaborateTheorem : CommandElab := fun stx => do
  let (doc, entry) ← match stx[0] with
    | `(praDecl| $doc:docComment $decl:praDecl) => pure (some doc, decl.raw)
    | entry => pure (none, entry)
  let (name, ps, T, a, free, body) ← match entry with
    | `(praDecl| fol_theorem $name:ident $ps:praParam* :
        $T:folTheoryRef ⊢ $a:folFormula := $body:praExpr) =>
      pure (name, ps, T, a, #[], body)
    | `(praDecl| fol_theorem $name:ident $ps:praParam* :
        $T:folTheoryRef ⊢ free $xs:ident* | $a:folFormula := $body:praExpr) =>
      pure (name, ps, T, a, xs, body)
    | _ => throwUnsupportedSyntax
  let (binders, parameters) ← declarationParameters ps
  let (theory, test) ← theoryExpression T parameters
  let language ← languageExpression theory.language
  let previousData := activeDataParameters.getState (← getEnv)
  let ordinary := (dataParameterNames ps).filter fun n =>
    !(free.any (·.getId.eraseMacroScopes == n))
  modifyEnv (activeDataParameters.setState · ordinary)
  let previousFree := activeFreeVariables.getState (← getEnv)
  modifyEnv (activeFreeVariables.setState · (free.map (·.getId.eraseMacroScopes)))
  let sourceBinders := syntaxSourceBinders ps parameters ++
    free.toList.map (fun x => (x.raw, "term"))
  for (ref, kind) in sourceBinders do addFOLBinderInfo ref kind (declaration := true)
  let mut code ← try withFOLSourceBinders sourceBinders <|
      formulaExpression theory.language [] a parameters
    catch error =>
      modifyEnv (activeDataParameters.setState · previousData)
      modifyEnv (activeFreeVariables.setState · previousFree)
      throw error
  modifyEnv (activeFreeVariables.setState · previousFree)
  let mut body := body
  for (x, i) in free.toList.zipIdx do
    let value ← expressionCall `FOL.Term.var [language, ← numberExpression i]
    code ← `(praExpr| let $x:ident := $value; $code)
    body ← `(praExpr| let $x:ident := let _folBoundVariable := $value; _folBoundVariable; $body)
  let type ← expressionCall `FOL.Provable
    [language, test, code]
  -- The statement takes the source range of the formula, so editor information about its
  -- arguments is placed at the formula instead of spanning the whole declaration.
  let type : TSyntax `praExpr := match a.raw.getPos?, a.raw.getTailPos? with
    | some start, some stop =>
      ⟨type.raw.setInfo (.original "".toRawSubstring start "".toRawSubstring stop)⟩
    | _, _ => type
  let declaration ← `(praDecl| theorem $name:ident $binders:praParam* : $type := $body)
  let declaration ← if let some doc := doc then
      `(praDecl| $doc:docComment $declaration:praDecl)
    else pure declaration
  let previous := activeSyntaxParameters.getState (← getEnv)
  let previousContext := activeSyntaxContext.getState (← getEnv)
  modifyEnv (activeSyntaxContext.setState · free.size)
  modifyEnv (activeSyntaxParameters.setState · parameters)
  try withFOLSourceBinders sourceBinders (elaborateDeclaration declaration)
  finally
    modifyEnv (activeSyntaxParameters.setState · previous)
    modifyEnv (activeSyntaxContext.setState · previousContext)
    modifyEnv (activeDataParameters.setState · previousData)
  let name := (← getCurrNamespace) ++ name.getId.eraseMacroScopes
  modifyEnv (theoremParameters.addEntry · (name, parameters))

end PRAProver.Library.FOL.DSL
