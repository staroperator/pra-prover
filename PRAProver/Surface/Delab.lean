module

public meta import PRAProver.Surface.LetAnnotation
public meta import PRAProver.Surface.Notation
public meta import PRAProver.Surface.Metavariable.Frontend

/-!
# Reconstructing PRA syntax from checked expressions

Delaboration from Core expressions to `praExpr` and `praDecl` syntax:

- `delabTerm` delaborates a term.
- `delabPredicate` delaborates a predicate or formula.
- `delabProof` delaborates a proof expression.
- `delabDeclaration` delaborates a full declaration.
- `delabSignature` formats a declaration signature for `#check` and hover.
- `@[pra_display name]` and `@[pra_display_tree name]` let a library show statements with head
  `name` in its own notation.

Binder names come from Core hints when available, disambiguated against names in scope.
-/

public meta section

namespace PRAProver.Surface

open Lean Elab Command
open Core (Predicate Proof)

/-- Binder names and local let-alias values in scope during delaboration, ordered to match
`Core.Context` indices. -/
structure Names where
  lets : LetNames := {}
  locals : List Name := []
  functions : List Name := []
  predicates : List Name := []
  proofs : List Name := []
  unknownFunctions : List (Nat × Nat) := []
  unknownPredicates : List (Nat × Nat) := []
  termAliases : List (Name × Core.Term) := []
  predicateAliases : List (Name × Predicate) := []
  /-- Locals at the hover site can shadow globals, but the signature has its own binders. -/
  outer : List Name := []
  deriving Inhabited

private def Names.bound (names : Names) : List Name :=
  names.locals ++ names.functions ++ names.predicates ++ names.proofs ++
    names.termAliases.map (·.1) ++ names.predicateAliases.map (·.1) ++
    names.lets.references.map (·.2)

/-- Names that can shadow a global reference in the displayed expression. -/
def Names.used (names : Names) : List Name :=
  names.outer ++ names.bound

/-- Push a local variable name `n` and shift free variable indices in stored aliases. -/
def Names.pushLocal (names : Names) (n : Name) : Names :=
  { names with
    locals := n :: names.locals
    termAliases := names.termAliases.map fun (n, t) => (n, t.shift)
    predicateAliases := names.predicateAliases.map fun (n, p) => (n, p.shift) }

/-- Pretty-print `stx` in syntax `category`. -/
def formatSyntax (category : Name) (stx : Syntax) : CommandElabM Format :=
  let stx := stx.rewriteBottomUp fun
    | .ident info raw name _ => .ident info raw name.eraseMacroScopes []
    | other => other
  liftCoreM (PrettyPrinter.ppCategory category stx)

private def fresh (stem : String) (names : List Name) : Name :=
  let index := ((List.range (names.length + 1)).find? fun i =>
    !names.contains (.mkSimple s!"{stem}{i}")).getD names.length
  .mkSimple s!"{stem}{index}"

/-- Pick an unused binder name, starting from `hint` or `stem`. -/
def Names.freshName (names : Names) (stem : String) (hint : Name := .anonymous) : Name :=
  let suggestion := if hint.isAnonymous then fresh stem names.bound else hint.eraseMacroScopes
  let used := names.bound ++ builtinNames
  let context := (used.zipIdx).foldl (fun (ctx : LocalContext) (name, i) =>
    ctx.mkLocalDecl ⟨.num `_praDisplay i⟩ name (mkConst ``Nat)) {}
  context.getUnusedName suggestion

private def identExpr (name : Name) : CommandElabM (TSyntax `praExpr) :=
  `(praExpr| $(mkIdent name):ident)

private def globalExpr (names : Names) (name : Name) : CommandElabM (TSyntax `praExpr) := do
  identExpr (← relativeName name names.used)

private def numeral (n : Nat) : CommandElabM (TSyntax `praExpr) :=
  `(praExpr| $(Syntax.mkNumLit (toString n)):num)

private def applyExpr (f a : TSyntax `praExpr) : CommandElabM (TSyntax `praExpr) := do
  -- Parenthesize a lambda argument when another argument follows it.
  if let `(praExpr| $head:praExpr $arg:praExpr) := f then
    match arg with
    | `(praExpr| fun $_xs:praFunBinder* => $_body:praExpr)
    | `(praExpr| fun $_xs:praFunBinder* : $_type:praExpr => $_body:praExpr) =>
      return ← `(praExpr| $head ($arg) $a)
    | _ => pure ()
  `(praExpr| $f $a)

private def applyParameters (names : Names) (name : Name) (fs ps : List (TSyntax `praExpr)) :
    CommandElabM (TSyntax `praExpr) := do
  let environment := CoreEnvironment.getState (← getEnv)
  let parameters ← match lookupSignature environment name with
    | some (.predicate d) => pure d.parameters
    | some (.theoremE d) => pure d.parameters
    | _ => throwError "cannot find predicate/theorem signature for printing `{name}`"
  let mut fs := fs
  let mut ps := ps
  let mut result ← globalExpr names name
  let implicitParameters := parameters.any fun
    | .function info _ | .predicate info _ => info.isImplicit
  let depth := pra.maxDepth.get (← getOptions)
  let implicitUniversals := match lookupSignature environment name with
    | some (.theoremE d) => Metavariable.Frontend.hasImplicitBinders depth environment d.type
    | _ => false
  if implicitParameters || implicitUniversals then
    let `(praExpr| $id:ident) := result | throwError "expected a declaration name"
    result ← `(praExpr| @$id:ident)
  for parameter in parameters do
    match parameter with
    | .function _ _ =>
      let arg :: rest := fs | throwError "missing function argument when printing `{name}`"
      result ← applyExpr result arg
      fs := rest
    | .predicate _ _ =>
      let arg :: rest := ps | throwError "missing predicate argument when printing `{name}`"
      result ← applyExpr result arg
      ps := rest
  unless fs.isEmpty && ps.isEmpty do
    throwError "extra declaration arguments when printing `{name}`"
  return result

private def call (name : Name) (args : List (TSyntax `praExpr)) :
    CommandElabM (TSyntax `praExpr) := do
  args.foldlM applyExpr (← identExpr name)

private def lambda (name : Name) (body : TSyntax `praExpr) :
    CommandElabM (TSyntax `praExpr) := do
  let binder ← `(praFunBinder| $(mkIdent name):ident)
  if let `(praExpr| fun $binders:praFunBinder* => $inner:praExpr) := body then
    `(praExpr| fun $binder:praFunBinder $binders:praFunBinder* => $inner)
  else `(praExpr| fun $binder:praFunBinder => $body)

/-- Delaborate an arity as `Nat → … → Nat`. -/
def delabArity : Nat → CommandElabM (TSyntax `praExpr)
  | 0 => identExpr `Nat
  | n + 1 => do `(praExpr| Nat → $(← delabArity n))

/-- Delaborate a `PredicateSignature` as `Nat → … → QFProp` or `Nat → … → Prop`. -/
def delabPredicateType (s : Core.PredicateSignature) : CommandElabM (TSyntax `praExpr) := do
  let mut result ← if s.sort == .qf then identExpr `QFProp else `(praExpr| Prop)
  for _ in [:s.arity] do result ← `(praExpr| Nat → $result)
  return result

private def numeralValue? (names : Names) : Core.Term → Option Nat
  | .zero => some 0
  | .app f@(.succ) t | .app f@(.definition `S []) t => do
    guard (!names.termAliases.any fun (_, value) => value == f || value == t)
    return (← numeralValue? names t) + 1
  | _ => none

private def predicateHead (names : Names) : Predicate → Option Name
  | .app p _ => if names.predicateAliases.any (·.2 == p) then none else predicateHead names p
  | .definition name _ _ => some name
  | _ => none

/-- Hover type attached to a `DelabTree` node. -/
inductive DelabType where
  | none
  | term (arity : Core.Arity)
  | predicate (signature : Core.PredicateSignature)
  | declaration (value : DeclarationSignature)
  | shown (text : String) (category : Name)
  deriving Inhabited

/-- Delaborated syntax node paired with its `DelabType` and child subtrees. -/
structure DelabTree where
  stx : Syntax
  type : DelabType := .none
  children : Array DelabTree := #[]
  deriving Inhabited

/-- Format a statement in library notation, or return `none` to try the next printer. -/
abbrev PredicateDisplay := Names → Predicate → CommandElabM (Option (TSyntax `praExpr))

/-- `@[pra_display name]` registers a display function for the statements whose head is the PRA
predicate `name`. Every printed statement with that head, in goals, hypotheses, and messages, is
passed to the registered functions before the ordinary notation is used. -/
unsafe initialize predicateDisplayAttribute : KeyedDeclsAttribute PredicateDisplay ←
  KeyedDeclsAttribute.init {
    builtinName := `builtin_pra_display
    name := `pra_display
    descr := "display of a PRA statement in a library's notation"
    valueTypeName := ``PredicateDisplay
    evalKey := fun _ stx => return (← Attribute.Builtin.getIdent stx).getId.eraseMacroScopes
  }

/-- Library display printer that also builds subterm trees for hover types. -/
abbrev PredicateDisplayTree := Names → Predicate → CommandElabM (Option DelabTree)

/-- `@[pra_display_tree name]` registers an interactive display for statements with head `name`.
Plain printing uses `@[pra_display]`. -/
unsafe initialize predicateDisplayTreeAttribute : KeyedDeclsAttribute PredicateDisplayTree ←
  KeyedDeclsAttribute.init {
    builtinName := `builtin_pra_display_tree
    name := `pra_display_tree
    descr := "interactive display of a PRA statement in a library's notation"
    valueTypeName := ``PredicateDisplayTree
    evalKey := fun _ stx => return (← Attribute.Builtin.getIdent stx).getId.eraseMacroScopes
  }

private partial def descendants (tree : DelabTree) : Array DelabTree :=
  #[tree] ++ tree.children.flatMap descendants

private partial def visibleChildren (stx : Syntax) (available : Array DelabTree) :
    Array DelabTree :=
  if let some child := available.find? (·.stx == stx) then #[child]
  else stx.getArgs.flatMap (visibleChildren · available)

private def notationTree (names : Names) (tree : DelabTree) : CommandElabM DelabTree := do
  let stx ← unexpandPraSyntax tree.stx names.used
  return { tree with stx, children := if stx.getKind == tree.stx.getKind then tree.children
    else stx.getArgs.flatMap (visibleChildren · (tree.children.flatMap descendants)) }

/-- Flatten child trees when consecutive lambdas are grouped into one `fun`. -/
private def lambdaChildren (binder body : DelabTree) : Array DelabTree :=
  match body.stx with
  | `(praExpr| fun $_binders:praFunBinder* => $_inner:praExpr) => #[binder] ++ body.children
  | _ => #[binder, body]

/-- Well-formed environment and local context used to infer subterm types during delaboration. -/
structure DelabContext where
  environment : Core.Environment
  context : Core.Context

private def DelabContext.pushLocal (c : DelabContext) : DelabContext :=
  { c with context := c.context.pushLocal }

private def termType (typing : Option DelabContext) (t : Core.Term) :
    CommandElabM DelabType := do
  let some c := typing | return .none
  match Core.inferTerm (pra.maxDepth.get (← getOptions)) c.environment c.context t with
  | .ok arity => return .term arity
  | .error error => throwError "cannot infer a delaboration term: {error.message}"

private def predicateType (typing : Option DelabContext) (p : Predicate) :
    CommandElabM DelabType := do
  let some c := typing | return .none
  match Core.inferPredicate (pra.maxDepth.get (← getOptions)) c.environment c.context p with
  | .ok sig => return .predicate sig
  | .error error => throwError "cannot infer a delaboration predicate: {error.message}"

private def declarationTree (names : Names) (n : Name) : CommandElabM DelabTree := do
  let some d := lookupSignature (CoreEnvironment.getState (← getEnv)) n
    | throwError "cannot find declaration for printing `{n}`"
  return ⟨← globalExpr names n, .declaration d, #[]⟩

private def writtenLet (name : Name) (type : Option (Sum Core.Arity Core.PredicateSignature))
    (value body : TSyntax `praExpr) : CommandElabM (TSyntax `praExpr) := do
  if let some type := type then
    let ty ← match type with
      | .inl k => delabArity k
      | .inr sig => delabPredicateType sig
    `(praExpr| let $(mkIdent name):ident : $ty := $value; $body)
  else `(praExpr| let $(mkIdent name):ident := $value; $body)

private def Names.withLet (s : Names) (ref : Option Nat) (n : Name) : Names :=
  match ref with
  | some i => { s with lets := s.lets.bind i n }
  | none => s.pushLocal n

/-- Delaborate a term, using local aliases first. A caller that knows how a numerical code
is used can supply notation for that code wherever it occurs inside the term. -/
partial def delabTermTree (names : Names) (term : Core.Term)
    (typing : Option DelabContext := none)
    (display? : Option (Names → Core.Term → CommandElabM (Option (TSyntax `praExpr))) := none) :
    CommandElabM DelabTree := do
  let type ← termType typing term
  if let some (name, _) := names.termAliases.find? (·.2 == term) then
    return ⟨← identExpr name, type, #[]⟩
  if let some display := display? then
    if let some stx ← display names term then return ⟨stx, type, #[]⟩
  let recur := fun t => delabTermTree names t typing display?
  let node (stx : TSyntax `praExpr) (children : Array DelabTree := #[]) :=
    notationTree names (⟨stx, type, children⟩ : DelabTree)
  match names.lets.useCoreLets, term with
  | _, .bvar i => node (← identExpr (names.locals[i]?.getD (.mkSimple s!"unbound{i}")))
  | _, .parameter i =>
    match names.lets.lookup names.functions.length i with
    | some .reference => return ← node (← identExpr (names.lets.name names.functions.length i))
    | some (.binding hint ref ty (.term value) (.term body)) =>
      let x := names.freshName "x" hint
      let value ← recur value
      let body ← delabTermTree (names.withLet ref x) body
      return ← node (← writtenLet x ty ⟨value.stx⟩ ⟨body.stx⟩) #[value, body]
    | _ => pure ()
    if let some (_, id) := names.unknownFunctions.find? (·.1 == i) then
      node (← `(praExpr| ?$(Syntax.mkNumLit (toString id)):num))
    else node (← identExpr (names.functions[i]?.getD (.mkSimple s!"parameter{i}")))
  | _, .zero => node (← numeral 0)
  | _, .succ => notationTree names (← declarationTree names `S)
  | _, .lam hint body =>
    let x := names.freshName "x" hint
    let inner := fun t => delabTermTree (names.pushLocal x) t (typing.map (·.pushLocal)) display?
    let binder ← inner (.bvar 0)
    let body ← inner body
    node (← lambda x ⟨body.stx⟩) (lambdaChildren binder body)
  | true, .letE hint value body =>
    let x := names.freshName "x" hint
    let value ← recur value
    let inner := fun t =>
      delabTermTree (names.pushLocal x) t (typing.map (·.pushLocal)) display?
    let binder ← inner (.bvar 0)
    let body ← inner body
    node (← `(praExpr| let $(mkIdent x):ident := $(⟨value.stx⟩):praExpr;
      $(⟨body.stx⟩):praExpr)) #[value, binder, body]
  | _, .app f a =>
    if let some n := numeralValue? names term then return ← node (← numeral n)
    let parameterHead := match f with
      | .definition _ (_ :: _) => true
      | _ => false
    let f ← recur f
    let a ← recur a
    let children := if parameterHead then f.children.push a else #[f, a]
    node (← applyExpr ⟨f.stx⟩ ⟨a.stx⟩) children
  | _, .primrec b s =>
    let b ← recur b
    let s ← recur s
    let head ← declarationTree names `primrec
    node (← call `primrec [⟨b.stx⟩, ⟨s.stx⟩]) #[head, b, s]
  | _, .definition n fs =>
    let head ← declarationTree names n
    let args ← fs.mapM recur
    let mut headSyntax : TSyntax `praExpr := ⟨head.stx⟩
    let implicitParameters := match (CoreEnvironment.getState (← getEnv)).lookup n with
      | some (.function d) => d.parameters.any (fun p => p.binderName.isImplicit)
      | _ => false
    if implicitParameters then
      let `(praExpr| $id:ident) := headSyntax | throwError "expected a declaration name"
      headSyntax ← `(praExpr| @$id:ident)
    let stx ← args.foldlM (fun f a => applyExpr f ⟨a.stx⟩) headSyntax
    node stx (#[head] ++ args.toArray)

/-- Run registered library displays for `predicate` before falling back to reduction and ordinary
delaboration. -/
def delabCustomPredicate (names : Names) (predicate : Predicate)
    (typing : Option DelabContext := none) : CommandElabM (Option DelabTree) := do
  if names.predicateAliases.any (·.2 == predicate) then return none
  let some head := predicateHead names predicate | return none
  let env ← getEnv
  if typing.isSome then
    for display in predicateDisplayTreeAttribute.getEntries env head do
      let shown ← try display.value names predicate
        catch error => if error.isInterrupt then throw error else pure none
      if let some tree := shown then
        return some { tree with type := ← predicateType typing predicate }
  for display in predicateDisplayAttribute.getEntries env head do
    let shown ← try display.value names predicate
      catch error => if error.isInterrupt then throw error else pure none
    if let some stx := shown then
      return some ⟨stx, ← predicateType typing predicate, #[]⟩
  return none

/-- Delaborate `predicate` to a `DelabTree`, inferring subterm types when `typing` is given. -/
partial def delabPredicateTree (names : Names) (predicate : Predicate)
    (typing : Option DelabContext := none) : CommandElabM DelabTree := do
  let type ← predicateType typing predicate
  if let some (name, _) := names.predicateAliases.find? (·.2 == predicate) then
    return ⟨← identExpr name, type, #[]⟩
  if let some tree ← delabCustomPredicate names predicate typing then return tree
  let pred := fun p => delabPredicateTree names p typing
  let term := fun t => delabTermTree names t typing
  let node (stx : TSyntax `praExpr) (children : Array DelabTree := #[]) :=
    notationTree names (⟨stx, type, children⟩ : DelabTree)
  let bind (hint : Core.BinderInfo) (body : Predicate) (kind : Nat) := do
    let x := names.freshName "x" hint
    let innerTyping := typing.map (·.pushLocal)
    let binder ← delabTermTree (names.pushLocal x) (.bvar 0) innerTyping
    let body ← delabPredicateTree (names.pushLocal x) body innerTyping
    let b ← `(praBinder| $(mkIdent x):ident)
    let stx ← match kind with
      | 0 => lambda x ⟨body.stx⟩
      | 1 => do
        if hint.isImplicit then
          `(praExpr| ∀ {$b:praBinder : Nat}, $(⟨body.stx⟩):praExpr)
        else `(praExpr| ∀ $b:praBinder : Nat, $(⟨body.stx⟩):praExpr)
      | _ => `(praExpr| ∃ $b:praBinder : Nat, $(⟨body.stx⟩):praExpr)
    node stx (if kind == 0 then lambdaChildren binder body else #[binder, body])
  match names.lets.useCoreLets, predicate with
  | _, .false => notationTree names (← declarationTree names `False)
  | _, .true => notationTree names (← declarationTree names `True)
  | _, .equal a b =>
    let a ← term a
    let b ← term b
    node (← `(praExpr| $(⟨a.stx⟩):praExpr = $(⟨b.stx⟩):praExpr)) #[a, b]
  | _, .imp a b =>
    let a ← pred a
    if (b matches .false | .definition `False [] []) && !names.predicateAliases.any (·.2 == b) then
      return ← node (← `(praExpr| ¬ $(⟨a.stx⟩):praExpr)) #[a]
    let b ← pred b
    node (← `(praExpr| $(⟨a.stx⟩):praExpr → $(⟨b.stx⟩):praExpr)) #[a, b]
  | _, .and a b =>
    if let (.imp p q, .imp q' p') := (a, b) then
      if p == p' && q == q' && !names.predicateAliases.any (fun (_, v) => v == a || v == b) then
        let p ← pred p
        let q ← pred q
        return ← node (← `(praExpr| $(⟨p.stx⟩):praExpr ↔ $(⟨q.stx⟩):praExpr)) #[p, q]
    let a ← pred a
    let b ← pred b
    node (← `(praExpr| $(⟨a.stx⟩):praExpr ∧ $(⟨b.stx⟩):praExpr)) #[a, b]
  | _, .or a b =>
    let a ← pred a
    let b ← pred b
    node (← `(praExpr| $(⟨a.stx⟩):praExpr ∨ $(⟨b.stx⟩):praExpr)) #[a, b]
  | _, .all p | _, .ex p =>
    let kind := if predicate matches .all _ then 1 else 2
    if let .lam hint body := p then
      if !names.predicateAliases.any (·.2 == p) then return ← bind hint body kind
      return ← bind hint (.app p.shift (.bvar 0)) kind
    bind .anonymous (.app p.shift (.bvar 0)) kind
  | _, .parameter i =>
    match names.lets.lookup names.predicates.length i with
    | some .reference => return ← node (← identExpr (names.lets.name names.predicates.length i))
    | some (.binding hint ref ty value (.predicate body)) =>
      let x := names.freshName "x" hint
      let value ← match value with
        | .term t => term t
        | .predicate p => pred p
      let body ← delabPredicateTree (names.withLet ref x) body
      return ← node (← writtenLet x ty ⟨value.stx⟩ ⟨body.stx⟩) #[value, body]
    | _ => pure ()
    if let some (_, id) := names.unknownPredicates.find? (·.1 == i) then
      node (← `(praExpr| ?$(Syntax.mkNumLit (toString id)):num))
    else
      node (← identExpr (names.predicates[i]?.getD (.mkSimple s!"predicate{i}")))
  | _, .lam hint body => bind hint body 0
  | true, .app (.lam ⟨hint, false⟩ body) value =>
    let x := names.freshName "x" hint
    let value ← term value
    let inner := names.pushLocal x
    let binder ← delabTermTree inner (.bvar 0) (typing.map (·.pushLocal))
    let body ← delabPredicateTree inner body (typing.map (·.pushLocal))
    node (← `(praExpr| let $(mkIdent x):ident := $(⟨value.stx⟩):praExpr;
      $(⟨body.stx⟩):praExpr)) #[value, binder, body]
  | _, .app p n =>
    let parameterHead := match p with
      | .definition _ fs ps => !fs.isEmpty || !ps.isEmpty
      | _ => false
    let p ← pred p
    let n ← term n
    let children := if parameterHead then p.children.push n else #[p, n]
    node (← applyExpr ⟨p.stx⟩ ⟨n.stx⟩) children
  | _, .definition n fs ps =>
    let head ← declarationTree names n
    let fs ← fs.mapM term
    let ps ← ps.mapM pred
    node (← applyParameters names n (fs.map fun t => ⟨t.stx⟩) (ps.map fun p => ⟨p.stx⟩))
      (#[head] ++ fs.toArray ++ ps.toArray)

/-- Delaborate `term` to `praExpr` syntax. -/
def delabTerm (names : Names) (term : Core.Term) : CommandElabM (TSyntax `praExpr) :=
  return ⟨(← delabTermTree names term).stx⟩

/-- Delaborate `predicate` to `praExpr` syntax. -/
def delabPredicate (names : Names) (predicate : Predicate) : CommandElabM (TSyntax `praExpr) :=
  return ⟨(← delabPredicateTree names predicate).stx⟩

private def proofType (context : Core.Context) (p : Proof) : CommandElabM Predicate := do
  let env := CoreEnvironment.getState (← getEnv)
  match Core.inferProof (pra.maxDepth.get (← getOptions)) env context p with
  | .ok type => return type
  | .error error => throwError "cannot infer a proof type for printing: {error.message}"

private def typedLambda (name : Name) (type body : TSyntax `praExpr) :
    CommandElabM (TSyntax `praExpr) := do
  let binder ← `(praFunBinder| $(mkIdent name):ident)
  if let `(praExpr| fun $binders:praFunBinder* : $innerType:praExpr => $inner:praExpr) := body then
    if type.raw == innerType.raw then
      return ← `(praExpr| fun $binder:praFunBinder $binders:praFunBinder* : $type => $inner)
  `(praExpr| fun $binder:praFunBinder : $type => $body)

/-- Delaborate `p` to `praExpr` syntax, adding a type ascription when `hasExpected` is false and
the constructor's result formula is not determined by its arguments. The supplied context must
be well formed. -/
partial def delabProof (names : Names) (p : Proof) (context : Core.Context := {})
    (hasExpected : Bool := false) : CommandElabM (TSyntax `praExpr) := do
  let type ← proofType context p
  let finish (result : TSyntax `praExpr) (needsExpected : Bool := false) := do
    if needsExpected && !hasExpected then
      `(praExpr| ($result : $(← delabPredicate names type)))
    else pure result
  let result ← do
    match p with
    | .hyp i =>
      let result ← identExpr (names.proofs[i]?.getD (.mkSimple s!"hypothesis{i}"))
      let environment := CoreEnvironment.getState (← getEnv)
      let depth := pra.maxDepth.get (← getOptions)
      if Metavariable.Frontend.hasImplicitBinders depth environment type then
        let `(praExpr| $id:ident) := result | throwError "expected a hypothesis name"
        `(praExpr| @$id:ident)
      else pure result
    | .trueIntro => identExpr `trivial
    | .theoremE n fs ps =>
      applyParameters names n (← fs.mapM (delabTerm names)) (← ps.mapM (delabPredicate names))
    | .impIntro hint a p =>
      let h := names.freshName "h" hint
      typedLambda h (← delabPredicate names a)
        (← delabProof { names with proofs := h :: names.proofs } p
          (context.pushProof a) hasExpected)
    | .letE hint type value body =>
      let h := names.freshName "h" hint
      `(praExpr| let $(mkIdent h):ident : $(← delabPredicate names type) :=
        $(← delabProof names value context true);
        $(← delabProof { names with proofs := h :: names.proofs } body
          (context.pushProof type) hasExpected))
    | .impElim f a => do
      applyExpr (← delabProof names f context) (← delabProof names a context true)
    | .andIntro a b => do
      `(praExpr| ⟨$(← delabProof names a context hasExpected),
        $(← delabProof names b context hasExpected)⟩)
    | .andLeft a b =>
      applyParameters names `and_left [] (← [a, b].mapM (delabPredicate names))
    | .andRight a b =>
      applyParameters names `and_right [] (← [a, b].mapM (delabPredicate names))
    | .orLeft a b =>
      applyParameters names `or_left [] (← [a, b].mapM (delabPredicate names))
    | .orRight a b =>
      applyParameters names `or_right [] (← [a, b].mapM (delabPredicate names))
    | .orElim a b c =>
      applyParameters names `or_elim [] (← [a, b, c].mapM (delabPredicate names))
    | .falseElim a =>
      applyParameters names `false_elim [] (← [a].mapM (delabPredicate names))
    | .forallIntro hint _ p =>
      let x := names.freshName "x" hint
      typedLambda x (← identExpr `Nat)
        (← delabProof (names.pushLocal x) p context.pushLocal hasExpected)
    | .forallElim p n => do applyExpr (← delabProof names p context) (← delabTerm names n)
    | .existsIntro _ n p => do
      finish (← `(praExpr| ⟨$(← delabTerm names n), $(← delabProof names p context true)⟩)) true
    | .existsElim motive target =>
      applyParameters names `exists_elim []
        (← [motive, target].mapM (delabPredicate names))
    | .ascribe type p =>
      let result ← `(praExpr|
        ($(← delabProof names p context true) : $(← delabPredicate names type)))
      let environment := CoreEnvironment.getState (← getEnv)
      if Metavariable.Frontend.hasImplicitBinders
          (pra.maxDepth.get (← getOptions)) environment type then
        `(praExpr| @($result))
      else pure result
    | .eqRefl => identExpr `eq_refl
    | .eqSubst motive =>
      applyParameters names `eq_subst [] [← delabPredicate names motive]
    | .succNeZero => identExpr `succ_ne_zero
    | .succInj => applyParameters names `succ_inj [] []
    | .lem a => call `lem [← delabPredicate names a]
    | .induction motive =>
      applyParameters names `induction [] [← delabPredicate names motive]
  return ⟨← unexpandPraSyntax result.raw names.used⟩

private def parameters (signature : List Core.Parameter) :
    CommandElabM (Names × Array (TSyntax `praParam)) := do
  let mut names : Names := {}
  let mut binders := #[]
  for parameter in signature do
    match parameter with
    | .function hint arity =>
      let n := names.freshName "f" hint
      let binder ← if hint.isImplicit then
        `(praParam| {$(mkIdent n):ident : $(← delabArity arity)})
      else `(praParam| ($(mkIdent n):ident : $(← delabArity arity)))
      binders := binders.push binder
      names := { names with functions := names.functions ++ [n] }
    | .predicate hint sig =>
      let n := names.freshName "P" hint
      let binder ← if hint.isImplicit then
        `(praParam| {$(mkIdent n):ident : $(← delabPredicateType sig)})
      else `(praParam| ($(mkIdent n):ident : $(← delabPredicateType sig)))
      binders := binders.push binder
      names := { names with predicates := names.predicates ++ [n] }
  return (names, binders)

/-- Print the declaration's full name and resolve references in its type and body in the
scope of `#print`. -/
def delabDeclaration (d : Core.Declaration) (lets : Option LetAnnotations := none)
    (authored : Bool := false) : CommandElabM (TSyntax `praDecl) := do
  let name := d.name
  let presentation (names : Names) (e : LetExpression) :=
    let (hints, view) := LetAnnotations.presentation lets names.functions.length
      names.predicates.length e authored
    ({ names with lets := hints }, view)
  match d with
  | .function d =>
    let (names, ps) ← parameters d.parameterSignature
    let (names, body) := presentation names (.term d.body)
    let .term body := body | throwError "invalid numerical presentation"
    `(praDecl| def $(mkIdent name):ident $ps:praParam* : $(← delabArity d.arity) :=
      $(← delabTerm names body))
  | .predicate d =>
    let (names, ps) ← parameters d.parameters
    let (names, body) := presentation names (.predicate d.body)
    let .predicate body := body | throwError "invalid predicate presentation"
    `(praDecl| def $(mkIdent name):ident $ps:praParam* : $(← delabPredicateType d.signature) :=
      $(← delabPredicate names body))
  | .theoremE d =>
    let (names, ps) ← parameters d.parameters
    let (statementNames, type) := presentation names (.predicate d.type)
    let .predicate type := type | throwError "invalid statement presentation"
    `(praDecl| theorem $(mkIdent name):ident $ps:praParam* :
      $(← delabPredicate statementNames type) :=
      $(← delabProof names d.body { functions := d.functions, predicates := d.predicates } true))

private def signatureParts (d : DeclarationSignature) (locals : List Name := []) :
    CommandElabM (Array (TSyntax `praParam) × TSyntax `praExpr) := do
  match d with
  | .function d =>
    let signature := d.parameterSignature
    let (_, ps) ← parameters signature
    return (ps, ← delabArity d.arity)
  | .predicate d =>
    let (_, ps) ← parameters d.parameters
    return (ps, ← delabPredicateType d.signature)
  | .theoremE d =>
    let (names, ps) ← parameters d.parameters
    let depth := pra.maxDepth.get (← getOptions)
    let type := Core.betaReducePredicate depth d.type
    return (ps, ← delabPredicate { names with outer := locals } type)

/-- Format a declaration's parameter and result types separated by `→`, without its name. -/
def delabSignatureType (d : DeclarationSignature) : CommandElabM MessageData := do
  let (ps, type) ← signatureParts d
  let mut text := ""
  for p in ps do
    text := text ++ (← formatSyntax `praParam p).pretty ++ " → "
  return m!"{text}{← formatSyntax `praExpr type}"

/-- Format the signature in the current scope. Hover requests the full name only for the
declaration itself. References in its type can use shorter names when they resolve uniquely. -/
def delabSignature (d : DeclarationSignature) (fullName : Bool := false)
    (locals : List Name := []) : CommandElabM MessageData := do
  let (ps, type) ← signatureParts d locals
  let name ← relativeName d.name locals fullName
  let mut text := name.toString
  for p in ps do
    text := text ++ " " ++ (← formatSyntax `praParam p).pretty
  return m!"{text} : {← formatSyntax `praExpr type}"

end PRAProver.Surface
