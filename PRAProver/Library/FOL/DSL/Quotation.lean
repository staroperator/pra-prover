module

public meta import PRAProver.Library.FOL.DSL.Linter
public meta import PRAProver.Library.FOL.DSL.Substitution

/-!
# Elaboration of first-order quotations

Frontend views track named variables and symbol arities while constructing numerical PRA syntax.
Bound names receive distinct internal names, and numerical output uses de Bruijn indices.

- `TermView` and `FormulaView` represent the source expressions during elaboration.
- `DefinitionInfo` records a definition, its optional static axiom template, and its
  substitution theorem.
- `parseTerm` and `parseFormula` resolve names in the selected language and binder context.
- `TermView.encode` and `FormulaView.encode` produce numerical PRA expressions. A definition
  applied to term arguments is encoded as an application of its numerical definition.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open PRAProver.Library.Tactic.Construction

open Lean hiding Term

open Lean.Elab.Command

open Lean.Elab (getInfoState throwUnsupportedSyntax)

open PRAProver.Core
open PRAProver.Surface

inductive TermView where
  | var (name : Name)
  | constant (index : Nat)
  | indexedConst (family : Nat) (member : Core.Term)
  | app (index : Nat) (args : List TermView)
  | indexedApp (family : Nat) (member : Core.Term) (args : List TermView)
  | parameter (index : Nat) (args : List TermView)
  | code (language value : Core.Term) (arguments : List TermView)
  deriving BEq, Hashable, Repr, Inhabited

inductive FormulaView where
  | falsum
  | verum
  | equal (lhs rhs : TermView)
  | relation (index : Nat) (args : List TermView)
  | indexedRelation (family : Nat) (member : Core.Term) (args : List TermView)
  | parameter (index : Nat) (args : List TermView)
  | conj (lhs rhs : FormulaView)
  | disj (lhs rhs : FormulaView)
  | imp (lhs rhs : FormulaView)
  | all (name : Name) (body : FormulaView)
  | ex (name : Name) (body : FormulaView)
  | code (language value : Core.Term) (arguments : List TermView)
  deriving BEq, Hashable, Repr, Inhabited

/-- The kind of a declaration parameter as the frontend reads it. A term or formula parameter
has a number of explicit slots and may capture surrounding free variables; a numerical
parameter is an ordinary PRA number. -/
inductive SyntaxKind where
  | term (arity : Nat)
  | formula (arity : Nat)
  | nat
  deriving BEq, Inhabited, Repr

/-- The term or formula kind with `arity` slots. -/
def SyntaxKind.syntax (formula : Bool) (arity : Nat) : SyntaxKind :=
  if formula then .formula arity else .term arity

structure SyntaxParameter where
  name : Name
  kind : SyntaxKind
  deriving BEq, Inhabited, Repr

def SyntaxParameter.isFormula (p : SyntaxParameter) : Bool :=
  match p.kind with | .formula _ => true | _ => false

def SyntaxParameter.isNumeric (p : SyntaxParameter) : Bool :=
  match p.kind with | .nat => true | _ => false

/-- The number of explicit slots; zero for a numerical parameter. -/
def SyntaxParameter.arity (p : SyntaxParameter) : Nat :=
  match p.kind with | .term n | .formula n => n | .nat => 0

/-- Read the syntax type of a declaration parameter. -/
def syntaxParameterType? (type : Syntax) : Option (Bool × Nat) :=
  if type.isOfKind ``termParameterType || type.isOfKind ``formulaParameterType then
    some (type.isOfKind ``formulaParameterType,
      if type[1].getArgs.isEmpty then 0 else type[1][1].isNatLit?.getD 0)
  else if type.isIdent && [ `term, `formula ].contains type.getId.eraseMacroScopes then
    some (type.getId.eraseMacroScopes == `formula, 0)
  else none

/-- Translate syntax parameter types to numerical PRA parameters, keeping their frontend types. -/
def declarationParameters (ps : Array (TSyntax `praParam)) :
    CommandElabM (Array (TSyntax `praParam) × Array SyntaxParameter) := do
  let mut binders := #[]
  let mut syntaxParameters := #[]
  for p in ps do
    let (ids, type) ← match p with
      | `(praParam| ($ids:ident* : $type:praExpr)) => pure (ids, type)
      | `(praParam| {$ids:ident* : $type:praExpr}) => pure (ids, type)
      | _ => throwUnsupportedSyntax
    if let some (formula, arity) := syntaxParameterType? type then
      for id in ids do
        syntaxParameters := syntaxParameters.push
          ⟨id.getId.eraseMacroScopes, .syntax formula arity⟩
      binders := binders.push (← `(praParam| ($ids:ident* : Nat)))
    else binders := binders.push p
  return (binders, syntaxParameters)

initialize activeDataParameters : EnvExtension (Array Name) ←
  registerEnvExtension (pure #[])

/-- Ordinary PRA binders need an explicit code injection when used as FOL syntax. -/
def dataParameterNames (ps : Array (TSyntax `praParam)) : Array Name := Id.run do
  let mut names := #[]
  for p in ps do
    let ids := p.raw[1].getArgs
    let type := p.raw[3]
    if (syntaxParameterType? type).isNone then
      names := names ++ ids.map (·.getId.eraseMacroScopes)
  return names

initialize activeSyntaxContext : EnvExtension Nat ← registerEnvExtension (pure 0)

/-- The free variables of the statement being elaborated, in the order of their indices. The
variable at position `i` is the variable of index `i` outside every quantifier. -/
initialize activeFreeVariables : EnvExtension (Array Name) ← registerEnvExtension (pure #[])

initialize activeSyntaxParameters : EnvExtension (Array SyntaxParameter) ←
  registerEnvExtension (pure #[])

initialize theoremParameters : SimplePersistentEnvExtension
    (Name × Array SyntaxParameter) (Array (Name × Array SyntaxParameter)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

/-- Format the source type of a FOL syntax code. -/
def syntaxTypeText (formula : Bool) (arity : Nat) : String :=
  let kind := if formula then "formula" else "term"
  if arity == 0 then kind else s!"{kind} of {arity}"

/-- Attach hover info for a syntax parameter at its declaration or at a use. -/
def SyntaxParameter.addSourceInfo (p : SyntaxParameter) (stx : Syntax)
    (declaration := false) : CommandElabM Unit :=
  addFOLBinderInfo stx (if p.isNumeric then "Nat" else syntaxTypeText p.isFormula p.arity)
    declaration

/-- Pair source parameter binders with their FOL type strings. -/
def syntaxSourceBinders (ps : Array (TSyntax `praParam)) (parameters : Array SyntaxParameter) :
    List (Syntax × String) :=
  ps.toList.flatMap fun p => p.raw[1].getArgs.toList.filterMap fun ref =>
    (parameters.find? (·.name == ref.getId.eraseMacroScopes)).map fun kind =>
      (ref, if kind.isNumeric then "Nat" else syntaxTypeText kind.isFormula kind.arity)

/-- An abbreviation's PRA interface and, when available, its syntax without PRA splices.
The static template uses fresh names for its result binders. -/
structure DefinitionInfo where
  name : Name
  language : Name
  /-- The declaration parameters followed by the ordinary arguments, in source order. -/
  binders : Array Name
  /-- The implicit binders, which a named argument of the application form fills. -/
  implicit : Array Name := #[]
  isFormula : Bool
  /-- The number of ordinary inputs to the PRA function. -/
  arity : Nat := 0
  /-- The number of places of the code that the definition returns. A use fills them with
  terms; in the code they are the variables `0` to `resultArity - 1`. -/
  resultArity : Nat := 0
  syntaxParameters : Array SyntaxParameter := #[]
  template : Option (Array Name × Sum TermView FormulaView) := none
  /-- The theorem stating how a substitution acts on the definition, when it was proved. For a
  definition with `n` places it is stated for a substitution lifted past the places:
  `subst (liftSubst f L n) L (D ps) = D ps'`. -/
  substitution : Option Name := none
  /-- Whether the definition is a registered formula builder, whose term arguments are listed
  in `termPositions` and are moved by a substitution through its own theorem. -/
  builder : Bool := false
  /-- The positions, among the parameters and arguments, of the terms that a substitution
  changes: the term arguments, and the PRA parameters that the body uses as terms. -/
  termPositions : List Nat := []
  deriving Inhabited

/-- Format a definition's signature using FOL syntax types. -/
def DefinitionInfo.sourceSignature (d : DefinitionInfo) : String := Id.run do
  let binders := d.binders.toList.map fun name =>
    let type := match d.syntaxParameters.find? (·.name == name) with
      | some p => syntaxTypeText p.isFormula p.arity
      | none => "Nat"
    if d.implicit.contains name then " {" ++ s!"{name} : {type}" ++ "}"
    else s!" ({name} : {type})"
  return s!"{d.name}{String.join binders} : {syntaxTypeText d.isFormula d.resultArity}"

/-- Attach hover and definition info for FOL definition `d` at `stx`. -/
def DefinitionInfo.addSourceInfo (d : DefinitionInfo) (stx : Syntax) : CommandElabM Unit := do
  unless (← getInfoState).enabled do return
  addFOLNameInfo stx d.name d.sourceSignature

/-- The syntax type of a binder at its position in the numerical definition. -/
def DefinitionInfo.syntaxAt? (d : DefinitionInfo) (i : Nat) : Option SyntaxParameter := do
  let name ← d.binders[i]?
  d.syntaxParameters.find? (·.name == name)

/-- Apply the numerical definition to its parameters and ordinary arguments in source order. -/
def DefinitionInfo.apply (d : DefinitionInfo) (values : List Term) : Term :=
  if d.arity == 0 then .definition d.name values
  else
    let (parameters, arguments) := values.splitAt (d.binders.size - d.arity)
    applyDefinition d.name arguments parameters

/-- Move a syntax parameter along a substitution, protecting its explicit slots.
Numerical parameters keep their value. -/
def SyntaxParameter.transport (p : SyntaxParameter) (L f value : Term) : Term :=
  if p.isNumeric then value else
    let substitution := if p.arity == 0 then f else
      applyDefinition `FOL.liftSubst [L, numeral p.arity] [f]
    applyDefinition (if p.isFormula then `FOL.Formula.subst else `FOL.Term.subst)
      [L, value] [substitution]

/-- Add a definition entry, replacing an earlier entry of the same name. -/
private def addDefinition (entries : Array DefinitionInfo) (info : DefinitionInfo) :
    Array DefinitionInfo :=
  match entries.findIdx? (·.name == info.name) with
  | some i => entries.set! i info
  | none => entries.push info

initialize definitions : SimplePersistentEnvExtension DefinitionInfo (Array DefinitionInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := addDefinition
    addImportedFn := fun entries =>
      entries.foldl (fun all added => added.foldl addDefinition all) #[]
  }

/-- Record completions for the head of a FOL term or formula from the language and scope. -/
def addFOLNameCompletion (L : LanguageInfo) (bound : List Name) (s : Syntax)
    (parameters : List SyntaxParameter) (isFormula : Bool) : CommandElabM Unit := do
  unless ← editorInfoEnabled do return
  let head := if s.isOfKind ``termApplication || s.isOfKind ``termApplicationSlots ||
      s.isOfKind ``formulaApplication || s.isOfKind ``formulaApplicationSlots then s[1]
    else if isFormula then
      match (⟨s⟩ : TSyntax `folFormula) with
      | `(folFormula| $id:ident($_:folTerm,*)) | `(folFormula| $id:ident) => id.raw
      | _ => .missing
    else
      match (⟨s⟩ : TSyntax `folTerm) with
      | `(folTerm| $id:ident($_:folTerm,*)) | `(folTerm| $id:ident) => id.raw
      | _ => .missing
  unless head.isIdent do return
  let locals := (if isFormula then [] else bound) ++
    (parameters.filter fun p => !p.isNumeric && p.isFormula == isFormula).map (·.name)
  let symbols := if isFormula then L.relations.map (·.1) ++ L.relationFamilies.map (·.name)
    else L.constants ++ L.functions.map (·.1) ++ L.constantFamilies.map (·.name) ++
      L.functionFamilies.map (·.name)
  addScopedNameCompletion head locals symbols.toList fun env =>
    (definitions.getState env).filterMap fun d =>
      if d.language == L.name && d.isFormula == isFormula then some d.name else none

/-- Find a FOL definition at a saturated numerical application and return all its inputs. -/
def appliedDefinition? (t : Term) : CommandElabM (Option (DefinitionInfo × List Term)) := do
  let (.definition name parameters, args) := getAppFnArgs t | return none
  let some d := (definitions.getState (← getEnv)).find? (·.name == name) | return none
  unless d.arity == args.length do return none
  return some (d, if args.isEmpty then parameters else parameters ++ args)

def findDefinition (name : Name) : CommandElabM (Option DefinitionInfo) := do
  let some declaration ← PRAProver.Surface.resolveDeclaration?
      (PRAProver.Surface.CoreEnvironment.getState (← getEnv)) name.eraseMacroScopes | return none
  return (definitions.getState (← getEnv)).find? (·.name == declaration.name)

def FormulaView.neg (a : FormulaView) : FormulaView := .imp a .falsum

partial def TermView.replace (target : TermView) (x : Name) (t : TermView) : TermView :=
  match target with
  | .var y => if x == y then t else .var y
  | .constant i => .constant i
  | .indexedConst i k => .indexedConst i k
  | .app i args => .app i (args.map (fun a => replace a x t))
  | .indexedApp i k args => .indexedApp i k (args.map (fun a => replace a x t))
  | .parameter i args => .parameter i (args.map (fun a => replace a x t))
  | .code L value args => .code L value (args.map (fun a => replace a x t))

def FormulaView.replace (x : Name) (t : TermView) : FormulaView → FormulaView
  | .falsum => .falsum
  | .verum => .verum
  | .code L value args => .code L value (args.map (·.replace x t))
  | .equal a b => .equal (a.replace x t) (b.replace x t)
  | .relation i args => .relation i (args.map (·.replace x t))
  | .indexedRelation i k args => .indexedRelation i k (args.map (·.replace x t))
  | .parameter i args => .parameter i (args.map (·.replace x t))
  | .imp a b => .imp (replace x t a) (replace x t b)
  | .conj a b => .conj (replace x t a) (replace x t b)
  | .disj a b => .disj (replace x t a) (replace x t b)
  | .all y a => if x == y then .all y a else .all y (replace x t a)
  | .ex y a => if x == y then .ex y a else .ex y (replace x t a)

/-- Replace free variables simultaneously; inserted terms are left untouched. -/
partial def TermView.substitute (values : List (Name × TermView)) : TermView → TermView
  | .var x => (values.lookup x).getD (.var x)
  | .constant i => .constant i
  | .indexedConst i k => .indexedConst i k
  | .app i args => .app i (args.map (substitute values))
  | .indexedApp i k args => .indexedApp i k (args.map (substitute values))
  | .parameter i args => .parameter i (args.map (substitute values))
  | .code L value args => .code L value (args.map (substitute values))

def FormulaView.substitute (values : List (Name × TermView)) : FormulaView → FormulaView
  | .falsum => .falsum
  | .verum => .verum
  | .equal t u => .equal (t.substitute values) (u.substitute values)
  | .relation i args => .relation i (args.map (·.substitute values))
  | .indexedRelation i k args => .indexedRelation i k (args.map (·.substitute values))
  | .parameter i args => .parameter i (args.map (·.substitute values))
  | .code L value args => .code L value (args.map (·.substitute values))
  | .imp a b => .imp (substitute values a) (substitute values b)
  | .conj a b => .conj (substitute values a) (substitute values b)
  | .disj a b => .disj (substitute values a) (substitute values b)
  | .all x a => .all x (substitute (values.filter (·.1 != x)) a)
  | .ex x a => .ex x (substitute (values.filter (·.1 != x)) a)

partial def TermView.variables : TermView → List Name
  | .var n => [n]
  | .constant _ | .indexedConst .. => []
  | .app _ args | .indexedApp _ _ args | .parameter _ args | .code _ _ args =>
    args.flatMap variables

def FormulaView.variables : FormulaView → List Name
  | .falsum => []
  | .verum => []
  | .code _ _ args => args.flatMap TermView.variables
  | .equal a b => a.variables ++ b.variables
  | .relation _ args | .indexedRelation _ _ args | .parameter _ args =>
    args.flatMap TermView.variables
  | .imp a b => a.variables ++ b.variables
  | .conj a b => a.variables ++ b.variables
  | .disj a b => a.variables ++ b.variables
  | .all x a => a.variables.filter (· != x)
  | .ex x a => a.variables.filter (· != x)

/-- Rebuild a closed definition from the explicit term arguments in its view. For a definition
with places, the first values fill the places and the term arguments follow; the result is
the standard form that the calculation produces. -/
private def definitionCode? (formula : Bool) (L value : Term) (values : List Term) :
    CommandElabM (Option Term) := do
  let some (d, inputs) ← appliedDefinition? value | return none
  if d.syntaxParameters.any (fun p => p.isFormula || p.arity > 0) then return none
  unless L == applyDefinition (d.language ++ `language) && d.isFormula == formula do return none
  let positions := if d.template.isSome then List.range d.binders.size else d.termPositions
  let count := d.resultArity
  unless (d.template.isSome || d.substitution.isSome || d.builder) &&
      values.length == count + positions.length do
    return none
  unless positions.zipIdx.all (fun (position, i) =>
      inputs[position]? == some (applyDefinition `FOL.Term.var [L, numeral i])) do
    return none
  let applied := d.apply (positions.zipIdx.foldl (fun inputs (position, i) =>
    inputs.set position values[count + i]!) inputs)
  let places := values.take count
  if count == 0 || (d.syntaxParameters.isEmpty &&
      places == (List.range count).map fun i => applyDefinition `FOL.Term.var [L, numeral i]) then
    return some applied
  return some (applyDefinition (if formula then `FOL.Formula.subst else `FOL.Term.subst)
    [L, applied] [SubstitutionView.encode L ⟨places, 0⟩])

partial def TermView.encode (L : Term) (bound fvars : List Name) : TermView → CommandElabM Term
  | .parameter _ _ => throwError "a term parameter requires a schema instance"
  | .code _ value args => do
    let scope := bound ++ fvars
    let values ← args.mapM (encode L bound fvars)
    if let some applied ← definitionCode? false L value values then return applied
    if args == scope.map TermView.var then return value
    return applyDefinition `FOL.Term.subst [L, value]
      [SubstitutionView.encode L ⟨values, scope.length⟩]
  | .var n => do
    if let some i := bound.idxOf? n then return applyDefinition `FOL.Term.var [L, numeral i]
    if let some i := fvars.idxOf? n then
      return applyDefinition `FOL.Term.var [L, numeral (bound.length + i)]
    throwError "unbound first-order variable `{n}`"
  | .constant i => return applyDefinition `FOL.Term.const [L, ← symbolTerm L .constant i]
  | .indexedConst i k =>
    return applyDefinition `FOL.Term.const [L, ← memberTerm L .constant i k]
  | .app i args => do
    return applyDefinition `FOL.Term.app
      [L, ← symbolTerm L .function i, tupleCode (← args.mapM (encode L bound fvars))]
  | .indexedApp i k args => do
    return applyDefinition `FOL.Term.app
      [L, ← memberTerm L .function i k, tupleCode (← args.mapM (encode L bound fvars))]

def FormulaView.encode (L : Term) (bound fvars : List Name) : FormulaView → CommandElabM Term
  | .code _ value args => do
    let scope := bound ++ fvars
    let values ← args.mapM (TermView.encode L bound fvars)
    if let some applied ← definitionCode? true L value values then return applied
    if args == scope.map TermView.var then return value
    return applyDefinition `FOL.Formula.subst [L, value]
      [SubstitutionView.encode L ⟨values, scope.length⟩]
  | .parameter _ _ => throwError "a formula parameter requires a schema instance"
  | .falsum => pure (applyDefinition `FOL.Formula.falsum)
  | .verum => pure (applyDefinition `FOL.Formula.verum)
  | .equal a b => do
    return applyDefinition `FOL.Formula.equal
      [L, ← a.encode L bound fvars, ← b.encode L bound fvars]
  | .relation i args => do
    return applyDefinition `FOL.Formula.rel
      [L, ← symbolTerm L .relation i, tupleCode (← args.mapM (TermView.encode L bound fvars))]
  | .indexedRelation i k args => do
    return applyDefinition `FOL.Formula.rel
      [L, ← memberTerm L .relation i k,
       tupleCode (← args.mapM (TermView.encode L bound fvars))]
  | .imp a b => do
    return applyDefinition `FOL.Formula.imp [← a.encode L bound fvars, ← b.encode L bound fvars]
  | .conj a b => do
    return applyDefinition `FOL.Formula.conj [← a.encode L bound fvars, ← b.encode L bound fvars]
  | .disj a b => do
    return applyDefinition `FOL.Formula.disj [← a.encode L bound fvars, ← b.encode L bound fvars]
  | .all x a => do
    return applyDefinition `FOL.Formula.all [← a.encode L (x :: bound) fvars]
  | .ex x a => do
    return applyDefinition `FOL.Formula.ex [← a.encode L (x :: bound) fvars]

def functionIndex (L : LanguageInfo) (n : Name) (arity : Nat) : CommandElabM Nat := do
  match L.functions.toList.findIdx? (fun (m, k) => m == n && k == arity) with
  | some i => pure i
  | none => throwError "unknown function `{n}` of arity {arity} in `{L.name}`"

/-- Read an argument written as a formula whose spelling is also a term: a name, a symbol or
definition application, a family member, a parenthesized term, a splice, or an application form.
The syntax tree is converted directly; no source text is parsed again. -/
partial def formulaAsTerm (s : TSyntax `folFormula) : CommandElabM (TSyntax `folTerm) :=
  withRef s do
  let stx := s.raw
  if stx.isOfKind ``formulaTerm || stx.isOfKind ``formulaTermWide then return ⟨stx[0]⟩
  if stx.isOfKind ``formulaSplice then return ⟨← `(folTerm| ${$(⟨stx[2]⟩):praExpr})⟩
  if stx.isOfKind ``formulaApplication then return ⟨stx.setKind ``termApplication⟩
  if stx.isOfKind ``formulaApplied then return ⟨stx.setKind ``termApplied⟩
  if stx.isOfKind ``formulaApplicationSlots then return ⟨stx.setKind ``termApplicationSlots⟩
  match s with
  | `(folFormula| ($a:folFormula)) => return ← `(folTerm| ($(← formulaAsTerm a)))
  | `(folFormula| $n:ident) => `(folTerm| $n:ident)
  | `(folFormula| $n:ident($args:folTerm,*)) => `(folTerm| $n:ident($args,*))
  | _ => throwErrorAt s "expected a term argument"

/-- The readings of an argument: both when the first-order and the PRA grammar accept its text,
otherwise the one that does. -/
def argumentReadings (arg : TSyntax `folArg) : Array Syntax :=
  if arg.raw.isOfKind choiceKind then arg.raw.getArgs else #[arg.raw]

/-- Theory axioms can use named definitions directly. Static templates for later expansion
keep their full syntax so schemas can recover parameters inside an abbreviation. -/
private structure TemplateContext where
  parameters : List SyntaxParameter := []
  useDefinitions : Bool := false
  numericalBinders : Array (TSyntax `praParam) := #[]

private partial def hasNumericalParameter : Core.Term → Bool
  | .parameter _ => true
  | .lam _ body => hasNumericalParameter body
  | .app f a | .primrec f a => hasNumericalParameter f || hasNumericalParameter a
  | .definition _ arguments => arguments.any hasNumericalParameter
  | _ => false

private partial def containsParameter : TermView → Bool
  | .parameter .. => true
  | .indexedConst _ k => hasNumericalParameter k
  | .indexedApp _ k args => hasNumericalParameter k || args.any containsParameter
  | .app _ args | .code _ _ args => args.any containsParameter
  | _ => false

private def DefinitionInfo.hasOnlyTermBinders (d : DefinitionInfo) : Bool :=
  d.implicit.isEmpty &&
    d.syntaxParameters.size == d.binders.size &&
    d.syntaxParameters.all (·.kind == .term 0)

private def abbreviation (L : LanguageInfo) (ctx : TemplateContext) (d : DefinitionInfo)
    (slots : List TermView) (actuals : List TermView := []) :
    CommandElabM (Sum TermView FormulaView) := do
  unless d.language == L.name do throwError "FOL definition `{d.name}` uses another language"
  unless d.template.isSome ||
      (ctx.useDefinitions && d.hasOnlyTermBinders && d.substitution.isSome) do
    throwError "axiom templates require FOL definitions without PRA parameters or splices"
  unless d.resultArity == slots.length && d.binders.size == actuals.length do
    throwError "`{d.name}` expects {d.binders.size} ordinary arguments and \
      {d.resultArity} result slots"
  -- The static template names the parameters first and the places of the result after them.
  let values := actuals ++ slots
  if ctx.useDefinitions && !values.any containsParameter then
    -- The definition is one code: its places are the variables `0` to `n - 1`, the last slot
    -- at `0`, and its term parameters stand at the variables after them.
    let language := languageTerm L
    let parameters := (List.range actuals.length).map (fun i =>
      applyDefinition `FOL.Term.var [language, numeral i])
    let code := d.apply parameters
    let arguments := slots.reverse ++ actuals
    return if d.isFormula then .inr (.code language code arguments)
      else .inl (.code language code arguments)
  let some (arguments, body) := d.template |
    throwError "axiom templates require FOL definitions without PRA parameters or splices"
  return match body with
    | .inl t => .inl (t.substitute (arguments.toList.zip values))
    | .inr a => .inr (a.substitute (arguments.toList.zip values))

private def TemplateContext.member (ctx : TemplateContext) (indices : Array (TSyntax `praExpr)) :
    CommandElabM Term := do
  let slots := ctx.parameters.zipIdx.filterMap fun (p, i) =>
    if p.isNumeric then some (Term.parameter i) else none
  let values ← indices.toList.mapM fun (index : TSyntax `praExpr) => do
    if let `(praExpr| $value:num) := index then return numeral value.getNat
    let value ← PRAProver.Surface.elaborateNumericalExpression index 0
      (ctx.numericalBinders.map (·.raw))
    return value.instantiate slots
  return tupleCode values

/-- The family indices written as arguments of the application form: each must have a PRA
reading. -/
private def familyIndices (args : Array Syntax) : CommandElabM (Array (TSyntax `praExpr)) :=
  args.mapM fun arg => do
    let some reading := (argumentReadings ⟨arg⟩).find? (·.isOfKind ``praArg) |
      throwErrorAt arg "expected a numerical PRA expression as a family index"
    return ⟨reading[0]⟩

/-- Read the ordinary term arguments and result slots of a definition in an axiom template. -/
private def templateApplication (ctx : TemplateContext) (s : Syntax) :
    CommandElabM (DefinitionInfo × List (TSyntax `folTerm) × List (TSyntax `folTerm)) := do
  let name := s[1].getId.eraseMacroScopes
  let some d ← findDefinition name | throwError "unknown FOL definition `{name}`"
  unless d.template.isSome ||
      (ctx.useDefinitions && d.hasOnlyTermBinders && d.substitution.isSome) do
    throwError "axiom templates require FOL definitions without PRA parameters or splices"
  let actuals ← s[2].getArgs.toList.mapM fun arg => do
    if let some t := (argumentReadings ⟨arg⟩).find? (·.isOfKind ``termArg) then
      return (⟨t[0]⟩ : TSyntax `folTerm)
    let some a := (argumentReadings ⟨arg⟩).find? (·.isOfKind ``formulaArg) |
      throwErrorAt arg "expected a first-order term"
    formulaAsTerm ⟨a[0]⟩
  return (d, s[5].getSepArgs.toList.map (⟨·⟩), actuals)

private partial def TemplateContext.term (ctx : TemplateContext) (L : LanguageInfo)
    (vars : List (Name × Name))
    (s : TSyntax `folTerm) :
    CommandElabM TermView := withRef s do
  addFOLExpressionInfo s "term"
  addFOLNameCompletion L (vars.map (·.1)) s ctx.parameters false
  if let some expanded ← Lean.Elab.liftMacroM (expandMacro? s.raw) then
    return ← withFOLNotationSource s (ctx.term L vars ⟨expanded⟩)
  if s.raw.isOfKind ``termApplication || s.raw.isOfKind ``termApplicationSlots then
    let head := s.raw[1].getId.eraseMacroScopes
    if (L.constantFamilies ++ L.functionFamilies).any (·.name == head) then
      let indices ← familyIndices s.raw[2].getArgs
      if s.raw.isOfKind ``termApplication then
        L.addSymbolInfo s.raw[1] head .constant 0
        let family ← familyIndex L.constantFamilies head indices.size 0
        return .indexedConst family (← ctx.member indices)
      let args := s.raw[5].getSepArgs.toList
      L.addSymbolInfo s.raw[1] head .function args.length
      let family ← familyIndex L.functionFamilies head indices.size args.length
      return .indexedApp family (← ctx.member indices)
        (← args.mapM (fun t => ctx.term L vars ⟨t⟩))
    let (d, slots, actuals) ← templateApplication ctx s
    d.addSourceInfo s.raw[1]
    let .inl t ← abbreviation L ctx d (← slots.mapM (ctx.term L vars))
      (← actuals.mapM (ctx.term L vars)) | throwError "expected a term definition"
    return t
  if s.raw.isOfKind ``termSplice then
    throwError "axiom templates do not support PRA splices or parameterized FOL definitions"
  match s with
  | `(folTerm| ($t:folTerm)) => ctx.term L vars t
  | `(folTerm| $n:ident($args:folTerm,*)) =>
    let values ← args.getElems.toList.mapM (fun t => ctx.term L vars t)
    if let some i := ctx.parameters.findIdx? (·.name == n.getId.eraseMacroScopes) then
      let p := ctx.parameters[i]!
      unless !p.isNumeric && !p.isFormula && p.arity == values.length do
        throwError "term parameter kind or arity mismatch"
      p.addSourceInfo n
      return .parameter i values
    if values.isEmpty then
      if let some i := L.constants.toList.idxOf? n.getId.eraseMacroScopes then
        L.addSymbolInfo n n.getId.eraseMacroScopes .constant 0
        return .constant i
    -- A name that the language declares denotes its symbol.
    if L.hasTermSymbol n.getId.eraseMacroScopes then
      L.addSymbolInfo n n.getId.eraseMacroScopes .function values.length
      return .app (← functionIndex L n.getId.eraseMacroScopes values.length) values
    if let some d ← findDefinition n.getId.eraseMacroScopes then
      d.addSourceInfo n
      let .inl t ← abbreviation L ctx d values | throwError "expected a term definition"
      return t
    return .app (← functionIndex L n.getId.eraseMacroScopes values.length) values
  | `(folTerm| $n:ident) =>
    if let some (_, v) := vars.find? (fun (k, _) => k == n.getId.eraseMacroScopes) then
      addFOLBinderInfo n "term"
      return .var v
    if let some i := ctx.parameters.findIdx? (·.name == n.getId.eraseMacroScopes) then
      let p := ctx.parameters[i]!
      unless !p.isNumeric && !p.isFormula && p.arity == 0 do
        throwError "expected a term of arity zero"
      p.addSourceInfo n
      return .parameter i []
    if let some i := L.constants.toList.idxOf? n.getId.eraseMacroScopes then
      L.addSymbolInfo n n.getId.eraseMacroScopes .constant 0
      return .constant i
    if let some d ← findDefinition n.getId.eraseMacroScopes then
      d.addSourceInfo n
      let .inl t ← abbreviation L ctx d [] | throwError "expected a term definition"
      return t
    throwError "unknown variable or constant `{n.getId.eraseMacroScopes}`"
  | _ => throwUnsupportedSyntax

private def TemplateContext.relation (ctx : TemplateContext) (L : LanguageInfo)
    (vars : List (Name × Name))
    (head : Ident) (args : List (TSyntax `folTerm)) :
    CommandElabM FormulaView := do
  let name := head.getId.eraseMacroScopes
  let values ← args.mapM (fun t => ctx.term L vars t)
  if let some i := ctx.parameters.findIdx? (·.name == name) then
    let arity := ctx.parameters[i]!.arity
    unless ctx.parameters[i]!.isFormula && values.length == arity do
      throwError "formula parameter `{name.eraseMacroScopes}` expects {arity} arguments, \
        got {values.length}"
    ctx.parameters[i]!.addSourceInfo head
    return .parameter i values
  -- A name that the language declares denotes its symbol.
  if !L.hasRelationSymbol name then
    if let some d ← findDefinition name then
      d.addSourceInfo head
      let .inr a ← abbreviation L ctx d values | throwError "expected a formula definition"
      return a
  let some i := L.relations.toList.findIdx? (fun (m, k) => m == name && k == values.length)
    | throwError "unknown relation `{name}` of arity {values.length}"
  L.addSymbolInfo head name .relation values.length
  return .relation i values

private partial def TemplateContext.formula (ctx : TemplateContext) (L : LanguageInfo)
    (vars : List (Name × Name))
    (s : TSyntax `folFormula) :
    CommandElabM FormulaView := withRef s do
  addFOLExpressionInfo s "formula"
  addFOLNameCompletion L [] s ctx.parameters true
  if let some expanded ← Lean.Elab.liftMacroM (expandMacro? s.raw) then
    return ← withFOLNotationSource s (ctx.formula L vars ⟨expanded⟩)
  if s.raw.isOfKind ``formulaApplication || s.raw.isOfKind ``formulaApplicationSlots then
    let head := s.raw[1].getId.eraseMacroScopes
    if L.relationFamilies.any (·.name == head) then
      let indices ← familyIndices s.raw[2].getArgs
      let args := if s.raw.isOfKind ``formulaApplicationSlots then s.raw[5].getSepArgs.toList
        else []
      L.addSymbolInfo s.raw[1] head .relation args.length
      let family ← familyIndex L.relationFamilies head indices.size args.length
      return .indexedRelation family (← ctx.member indices)
        (← args.mapM (fun t => ctx.term L vars ⟨t⟩))
    let (d, slots, actuals) ← templateApplication ctx s
    d.addSourceInfo s.raw[1]
    let .inr a ← abbreviation L ctx d (← slots.mapM (ctx.term L vars))
      (← actuals.mapM (ctx.term L vars)) | throwError "expected a formula definition"
    return a
  if s.raw.isOfKind ``formulaSplice then
    throwError "axiom templates do not support PRA splices or parameterized FOL definitions"
  match s with
  | `(folFormula| ($a:folFormula)) => ctx.formula L vars a
  | `(folFormula| ⊥) => pure .falsum
  | `(folFormula| ⊤) => pure .verum
  | `(folFormula| $a:folTerm = $b:folTerm) =>
    return .equal (← ctx.term L vars a) (← ctx.term L vars b)
  | `(folFormula| $a:folTerm ≠ $b:folTerm) =>
    return (FormulaView.equal (← ctx.term L vars a)
      (← ctx.term L vars b)).neg
  | `(folFormula| ¬ $a:folFormula) => return (← ctx.formula L vars a).neg
  | `(folFormula| $a:folFormula → $b:folFormula) =>
    return .imp (← ctx.formula L vars a) (← ctx.formula L vars b)
  | `(folFormula| $a:folFormula ∧ $b:folFormula) =>
    return (← ctx.formula L vars a).conj (← ctx.formula L vars b)
  | `(folFormula| $a:folFormula ∨ $b:folFormula) =>
    return (← ctx.formula L vars a).disj (← ctx.formula L vars b)
  | `(folFormula| $a:folFormula ↔ $b:folFormula) =>
    let a ← ctx.formula L vars a
    let b ← ctx.formula L vars b
    return (FormulaView.imp a b).conj (.imp b a)
  | `(folFormula| ∀ $xs:ident* , $a:folFormula)
  | `(folFormula| ∃ $xs:ident* , $a:folFormula) =>
    let mut env := vars
    let mut names := #[]
    for x in xs do
      addFOLBinderInfo x "term" (declaration := true)
      let fresh ← liftCoreM (mkFreshUserName x.getId.eraseMacroScopes)
      names := names.push fresh
      env := (x.getId.eraseMacroScopes, fresh) :: env
    let body ← withFOLSourceBinders (xs.toList.reverse.map (fun x => (x.raw, "term"))) <|
      ctx.formula L env a
    let existential := s.raw[0].getAtomVal.trimAscii.toString == "∃"
    return names.toList.foldr (fun x b => if existential then .ex x b else .all x b) body
  | `(folFormula| $n:ident($args:folTerm,*)) =>
    ctx.relation L vars n args.getElems.toList
  | `(folFormula| $n:ident) => ctx.relation L vars n []
  | _ => throwUnsupportedSyntax

def parseTerm (L : LanguageInfo) (vars : List (Name × Name)) (s : TSyntax `folTerm)
    (parameters : List SyntaxParameter := []) : CommandElabM TermView :=
  TemplateContext.term { parameters } L vars s

def parseFormula (L : LanguageInfo) (vars : List (Name × Name)) (s : TSyntax `folFormula)
    (parameters : List SyntaxParameter := []) (useDefinitions : Bool := false)
    (numericalBinders : Array (TSyntax `praParam) := #[]) :
    CommandElabM FormulaView :=
  TemplateContext.formula { parameters, useDefinitions, numericalBinders } L vars s

private partial def unparenGuard : TSyntax `praExpr → TSyntax `praExpr
  | `(praExpr| ($inner:praExpr)) => unparenGuard inner
  | expr => expr

/-- Elaborate an axiom restriction to a numerical lambda over the original axiom parameters.
Its value is `1` exactly when the restriction holds. For a test compared to `1`, the test
itself supplies the body. Other numerical equalities use `eqb`. -/
def elaborateAxiomGuard (ps : Array (TSyntax `praParam)) (guard : Option (TSyntax `praExpr)) :
    CommandElabM (Option Term) := do
  let some guard := guard | return none
  withRef guard do
    let expanded := unparenGuard ⟨← expandPraSyntax guard⟩
    let `(praExpr| $lhs:praExpr = $rhs:praExpr) := expanded |
      throwError "an axiom restriction must be an equality of numerical expressions"
    let isOne := match unparenGuard rhs with
      | `(praExpr| $n:num) => n.getNat == 1
      | _ => false
    let expr ← if isOne then pure lhs else `(praExpr| $(mkIdent `_root_.eqb):ident ($lhs) ($rhs))
    let (binders, _) ← declarationParameters ps
    let names := (dataParameterNames binders).toList
    let value ← PRAProver.Surface.elaborateNumericalExpression expr 0 (binders.map (·.raw))
    let vars := (List.range names.length).reverse.map Term.bvar
    return some (names.foldr Term.lam (value.instantiate vars))

end PRAProver.Library.FOL.DSL
