module

public meta import PRAProver.Surface.Display
meta import Lean.Server.FileWorker.RequestHandling

/-!
# PRA editor information

This module connects PRA syntax to Lean's editor and infoview.

- `sourceLocation` converts a syntax span to a `DeclarationLocation`.
- `DeclarationMetadata` and `declarationMetadata` store declaration locations and docstrings.
- `OutlineEntry` and `addOutlineInfo` record declarations for the document outline.
- `withDeclarationReference` indexes written declaration names and uses for reference lookup and
  renaming.
- `addSourceInfo`, `addDeclarationInfo`, `addExpressionInfo`, and `addProofTypeInfo` attach hover
  signatures, docstrings, and definition targets.
- `GoalTarget`, `GoalBinding`, `GoalView`, `makeGoalInfo`, `makeGoalsInfo`, and `expressionGoalTree`
  build tactic and term goal snapshots for the infoview.
- `addNameCompletion`, `addScopedNameCompletion`, `addTacticCompletion`, and
  `addApplicationSignature` record completion and signature-help sites.
- `addUnresolvedInfo` suppresses fallback navigation on unresolved identifiers.
-/

public meta section

namespace PRAProver.Surface

open Lean Elab Command

/-- Expected or inferred type of a goal in the infoview. -/
inductive GoalTarget where
  | term (arity : Nat)
  | predicate (signature : Core.PredicateSignature)
  | proof (type : Core.Predicate)
  deriving BEq

/-- Whether a saved goal is open, waiting for inference, or part of a conflicting declaration. -/
inductive GoalStatus where
  | openGoal
  | blocked
  | conflicting

/-- Entry in a goal's local context, identified by its Core index or alias value. -/
inductive GoalBinding where
  | local (name : Name) (index : Nat)
  | functionParameter (name : Name) (index : Nat)
  | predicateParameter (name : Name) (index : Nat)
  | proof (name : Name) (index : Nat)
  | termAlias (name : Name) (value : Core.Term)
  | predicateAlias (name : Name) (value : Core.Predicate)

/-- Source name of a `GoalBinding`. -/
def GoalBinding.name : GoalBinding → Name
  | .local n _ | .functionParameter n _ | .predicateParameter n _
  | .proof n _ | .termAlias n _ | .predicateAlias n _ => n

private def GoalBinding.subject : GoalBinding → Core.CheckSubject
  | .local _ i => .term (.bvar i)
  | .functionParameter _ i => .term (.parameter i)
  | .predicateParameter _ i => .predicate (.parameter i)
  | .proof _ i => .proof (.hyp i)
  | .termAlias _ t => .term t
  | .predicateAlias _ p => .predicate p

private def renameBinding (names : Names) (binding : GoalBinding) (name : Name) : Names :=
  match binding with
  | .local _ i => { names with locals := names.locals.set i name }
  | .functionParameter _ i => { names with functions := names.functions.set i name }
  | .predicateParameter _ i => { names with predicates := names.predicates.set i name }
  | .proof _ i => { names with proofs := names.proofs.set i name }
  | _ => names

private def targetSyntax (names : Names) : GoalTarget → CommandElabM (TSyntax `praExpr)
  | .term arity => delabArity arity
  | .predicate signature => delabPredicateType signature
  | .proof type => delabPredicate names type

private def targetExpr (environment : Core.Environment) (context : Core.Context) (names : Names)
    (target : GoalTarget) (deferred : Bool) : CommandElabM Expr := do
  let render := do
    match target with
    | .proof type => makeTypeDisplay environment context names type
    | _ => makeSignatureDisplay (← targetSyntax names target)
  if deferred then deferDisplay render else render

private def inferTarget (environment : Core.Environment) (context : Core.Context)
    (subject : Core.CheckSubject) : CommandElabM (Option GoalTarget) := do
  let depth := pra.maxDepth.get (← getOptions)
  return match subject with
    | .term t => (Core.inferTerm depth environment context t).toOption.map .term
    | .predicate p =>
      (Core.inferPredicate depth environment context p).toOption.map .predicate
    | .proof p => (Core.inferProof depth environment context p).toOption.map .proof

/-- The context and target of one PRA goal displayed by the infoview. -/
structure GoalView where
  environment : Core.Environment
  context : Core.Context
  names : Names
  bindings : List GoalBinding
  target : Option GoalTarget
  status : GoalStatus := .openGoal

private def goalContext (view : GoalView) (deferred := true) :
    CommandElabM (LocalContext × Expr) := do
  let { environment, context, names, bindings, target, .. } := view
  let mut lctx : LocalContext := {}
  let mut locals := #[]
  for binding in bindings do
    if binding.name.isAnonymous then continue
    let some type ← inferTarget environment context binding.subject | continue
    let id ← liftCoreM mkFreshFVarId
    lctx := lctx.mkLocalDecl id binding.name (mkConst ``PUnit)
    locals := locals.push (binding, id, type)
  lctx := lctx.sanitizeNames.run' { options := ← getOptions }
  let mut names := { names with termAliases := [], predicateAliases := [] }
  for (binding, id, _) in locals do
    names := renameBinding names binding (lctx.get! id).userName
  let mut previous : Option (GoalTarget × Expr) := none
  for (binding, id, type) in locals do
    let expr ← match previous with
      | some (previousType, expr) =>
        if previousType == type then pure expr
        else targetExpr environment context names type deferred
      | none => targetExpr environment context names type deferred
    lctx := lctx.setType id expr
    -- Equal adjacent types share an expression so Lean can group their hypotheses.
    previous := some (type, expr)
    -- Save each alias's own type before making that alias available to later displays.
    let name := (lctx.get! id).userName
    match binding with
    | .termAlias _ t =>
      names := { names with termAliases := (name, t) :: names.termAliases }
    | .predicateAlias _ p =>
      names := { names with predicateAliases := (name, p) :: names.predicateAliases }
    | _ => pure ()
  let type ← match target with
    | some target => targetExpr environment context names target deferred
    | none => pure (mkApp (mkConst ``goalType) (mkStrLit "type not yet known"))
  return (lctx, type)

/-- Build one native tactic snapshot containing an ordered list of PRA goals. -/
def makeGoalsInfo (stx : Syntax) (views : List GoalView) : CommandElabM Info := do
  let absent := Info.ofCommandInfo { elaborator := `Delab, stx := .missing }
  unless ← editorInfoEnabled do return absent
  unless (stx.getRange? (canonicalOnly := true)).isSome do return absent
  try
    let contexts ← views.mapM (goalContext ·)
    liftTermElabM do
      let mut goals := []
      for (view, (lctx, type)) in views.zip contexts do
        let userName := match view.status with
          | .openGoal => Name.anonymous
          | .blocked => `waitingForInference
          | .conflicting => `declarationHasConflict
        let goal ← Meta.withLCtx lctx #[] <| Meta.mkFreshExprMVar type (userName := userName)
        goals := goals ++ [goal.mvarId!]
      let mctx ← getMCtx
      return .ofTacticInfo {
        elaborator := `Delab
        stx
        mctxBefore := mctx
        mctxAfter := mctx
        goalsBefore := goals
        goalsAfter := goals }
  catch ex =>
    if ex.isInterrupt then throw ex
    return absent

/-- Build a `TacticInfo` goal snapshot for the infoview from `bindings` and `target`. -/
def makeGoalInfo (stx : Syntax) (environment : Core.Environment) (context : Core.Context)
    (names : Names) (bindings : List GoalBinding)
    (target : Option GoalTarget) (status : GoalStatus := .openGoal) : CommandElabM Info :=
  makeGoalsInfo stx [⟨environment, context, names, bindings, target, status⟩]

/-- Infoview goal state for a PRA expression. -/
inductive ExpressionGoal where
  | snapshot (info : TacticInfo)
  | render (run : Options → IO (LocalContext × Expr))
  deriving TypeName

/-- Store an expression's expected type and context for term-goal requests. Inside a tactic, build
the display on demand so the tactic keeps its own before and after goals. -/
def expressionGoalTree (stx : Syntax) (view : GoalView) (inTactic : Bool)
    (children : PersistentArray InfoTree) : CommandElabM InfoTree := do
  if inTactic then
    let render ← captureDisplay (goalContext view false)
    let value := Dynamic.mk (ExpressionGoal.render render)
    return .node (.ofCustomInfo { stx, value }) children
  let info ← makeGoalsInfo stx [view]
  let .ofTacticInfo saved := info | return .node info children
  let term : Info := .ofCustomInfo { stx, value := Dynamic.mk (ExpressionGoal.snapshot saved) }
  return .node info (children.push (.node term {}))

/-- Source location and documentation recorded after a PRA declaration passes Core checking. -/
structure DeclarationMetadata where
  location? : Option DeclarationLocation := none
  doc? : Option String := none
  lets : Option LetAnnotations := none
  /-- Surface elaborated the expression printed for this declaration. Generated declarations
  can also have a source location, which points to the command that produced them. -/
  hasSurfaceExpression : Bool := false

/-- Editor metadata for local and imported PRA declarations, indexed by fully qualified name. -/
initialize declarationMetadata :
    Lean.SimplePersistentEnvExtension (Name × DeclarationMetadata) (NameMap DeclarationMetadata) ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := fun metadata (name, entry) => metadata.insert name entry
    addImportedFn := fun modules => modules.foldl (init := {}) fun metadata entries =>
      entries.foldl (fun metadata (name, entry) => metadata.insert name entry) metadata
    -- Public imports supply their own metadata. Forward complete entries for private imports
    -- and declarations whose source module is unknown.
    exportEntriesFnEx? := some fun env metadata _ =>
      .uniform (metadata.toArray.filter fun (_, entry) =>
        !entry.location?.any fun location => isPublicModule env location.module)
  }

/-- Convert `stx`'s canonical range in the current file to a `DeclarationLocation`. -/
def sourceLocation (stx : Syntax) : CommandElabM (Option DeclarationLocation) := do
  let some range := stx.getRange? (canonicalOnly := true) | return none
  return some { module := (← getEnv).mainModule
                range := .ofStringPositions (← getFileMap) range.start range.stop }

/-- Document outline entry at a declaration's identifier. -/
structure OutlineEntry where
  name : Name
  kind : Lsp.SymbolKind
  deriving TypeName

/-- Record a declaration for the document outline. -/
def addOutlineInfo (id : Syntax) (name : Name) (kind : Lsp.SymbolKind) : CommandElabM Unit := do
  unless ← editorInfoEnabled do return
  unless id.isIdent && (id.getRange? (canonicalOnly := true)).isSome do return
  pushInfoLeaf (.ofCustomInfo { stx := id, value := Dynamic.mk (⟨name, kind⟩ : OutlineEntry) })

private initialize indexBase : IO.Ref (Option Environment) ← IO.mkRef none

private initialize indexEnvironments : EnvExtension (NameMap Environment) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

-- Lean indexes constants. Each PRA name gets a constant in its own editor environment.
private def indexEnvironment (owner key : Name) : CommandElabM (Option Environment) := do
  if let some env := (indexEnvironments.getState (← getEnv)).find? key then return env
  let base ← match ← indexBase.get with
    | some base => pure base
    | none => do
      let base ← mkEmptyEnvironment
      indexBase.set (some base)
      pure base
  let decl := Declaration.defnDecl {
    name := key, levelParams := [], type := mkSort 1, value := mkSort 0,
    hints := .abbrev, safety := .safe }
  let .ok env := (base.setMainModule owner).addDeclCore 0 256 decl none
    | return none
  modifyEnv (indexEnvironments.modifyState · (·.insert key env))
  return env

/-- Name used by Lean's index for a PRA declaration in its defining module. -/
private def declarationReferenceName (owner name : Name) : Name :=
  mkPrivateNameCore (`PRAProver.Surface ++ owner) name

/-- Include a written declaration name or use in Lean's reference index. The source span covers
the final identifier so that renaming a qualified use preserves its namespace. -/
def withDeclarationReference (stx : Syntax) (name : Name) (location : DeclarationLocation)
    (isBinder : Bool) (action : CommandElabM Unit) : CommandElabM Unit := do
  unless (← getInfoState).enabled do return ← action
  let id := if stx.isIdent then stx else stx[0]
  let .ident (.original leading pos trailing stop) raw spelled _ := id | return ← action
  let .str _ last := name | return ← action
  let .str _ writtenLast := spelled.eraseMacroScopes | return ← action
  unless writtenLast == last do return ← action
  let source := (← getFileMap).source
  let written := String.Pos.Raw.extract source pos stop
  unless written == raw.toString do return ← action
  let quoted := "«" ++ last ++ "»"
  let short := if written.endsWith quoted then quoted else (Name.mkSimple last).toString
  unless written == short || written.endsWith ("." ++ short) do return ← action
  let start := stop.unoffsetBy ⟨short.utf8ByteSize⟩
  let key := declarationReferenceName location.module name
  let some env ← indexEnvironment location.module key | return ← action
  -- Lean skips null syntax nodes during hover selection and indexes their original range.
  let selection := Syntax.node (.original leading start trailing stop) nullKind #[]
  let ref := Info.ofTermInfo {
    elaborator := `PRAProver.Surface.withDeclarationReference, stx := selection
    lctx := {}, expr := mkConst key, expectedType? := none, isBinder }
  let tree := InfoTree.context (.commandCtx {
    env, fileMap := ← getFileMap, ngen := (← get).ngen })
    (.node ref {})
  withInfoTreeContext action fun children =>
    return .node (.ofCommandInfo { elaborator := `Delab, stx := .missing }) (children.push tree)

private def localReference? (stx : Syntax) (target : DeclarationLocation) :
    CommandElabM (Option TermInfo) := do
  let id := if stx.isIdent then stx else stx[0]
  unless id.isIdent && id.getRange? == stx.getRange? do return none
  let .ident (.original _ start _ stop) raw _ _ := id | return none
  unless String.Pos.Raw.extract (← getFileMap).source start stop == raw.toString do return none
  let some source ← sourceLocation id | return none
  unless target.module == source.module do return none
  let pos := target.range.pos
  -- The binder's position distinguishes shadowed names and is shared by all its occurrences.
  let fvar : FVarId := ⟨Name.num (Name.num `_praLocal pos.line) pos.column⟩
  let lctx := LocalContext.empty.mkLocalDecl fvar id.getId.eraseMacroScopes (mkConst ``PUnit)
  return some {
    stx := id, elaborator := `Delab, expr := .fvar fvar, lctx
    expectedType? := none, isBinder := source.range == target.range }

private def addInfo (stx : Syntax) (text? : Option (Options → IO String))
    (location? : Option DeclarationLocation) (doc : String := "") (localBinder := false) :
    CommandElabM Unit := do
  unless ← editorInfoEnabled do return
  unless (stx.getRange? (canonicalOnly := true)).isSome do return
  -- `Delab` prevents Lean from falling back to the command elaborator's definition.
  let hover := Info.ofDelabTermInfo {
    elaborator := `Delab
    stx
    lctx := {}
    expectedType? := none
    expr := mkSort .zero
    location?
    mkDocString? := text?.map fun render => fun context => do
      let text ← render context.opts
      return s!"```lean\n{text}\n```" ++ if doc.isEmpty then "" else "\n\n" ++ doc }
  if localBinder then
    if let some target := location? then
      if let some reference ← localReference? stx target then
        pushInfoTree (.node (.ofTermInfo reference) (({} : PersistentArray InfoTree).push
          (.node hover {})))
        return
  pushInfoLeaf hover

/-- Attach hover text, documentation, and an optional definition location to `stx`. -/
def addSourceInfo (stx : Syntax) (text : String) (target? : Option DeclarationLocation := none)
    (doc : String := "") (localBinder := false) : CommandElabM Unit :=
  addInfo stx (some fun _ => pure text) target? doc localBinder

/-- Record empty `DelabTermInfo` on `stx` so unresolved names do not jump to the elaborator. -/
def addUnresolvedInfo (stx : Syntax) : CommandElabM Unit :=
  addInfo stx none none

/-- Attach the hover signature, documentation, and go-to-definition target for `d` to `stx`. -/
def addDeclarationInfo (stx : Syntax) (d : DeclarationSignature) (isBinder := false)
    (sourceSignature? : Option String := none) (locals : List Name := []) : CommandElabM Unit := do
  unless (← getInfoState).enabled && (stx.getRange? (canonicalOnly := true)).isSome do return
  let metadata := ((declarationMetadata.getState (← getEnv)).find? d.name).getD {}
  let hover := do
    unless ← editorInfoEnabled do return
    let text ← captureDisplay do
      if let some text := sourceSignature? then return text
      return ← (← delabSignature d (fullName := true) (locals := locals)).toString
    addInfo stx text metadata.location? (metadata.doc?.getD "")
  if let some target := metadata.location? then
    withDeclarationReference stx d.name target isBinder hover
  else hover

/-- Attach hover info and optional binder location for a proof expression's resolved formula `type`.
-/
def addProofTypeInfo (stx : Syntax) (names : Names) (type : Core.Predicate)
    (target : Syntax := .missing) : CommandElabM Unit := do
  unless ← editorInfoEnabled do return
  unless (stx.getRange? (canonicalOnly := true)).isSome do return
  let text ← captureDisplay do
    let depth := pra.maxDepth.get (← getOptions)
    let type ← delabPredicate names (Core.betaReducePredicate depth type)
    let type := (← formatSyntax `praExpr type).pretty
    let id := if stx.isIdent then stx else stx[0]
    return if id.isIdent then s!"{id.getId.eraseMacroScopes} : {type}" else type
  addInfo stx text (← sourceLocation target) (localBinder := true)

private def displayResult (result : Core.CheckResult α) : CommandElabM α :=
  match result with
  | .ok value => pure value
  | .error error => throwError error.message

/-- Format an expression's inferred type for hover and application signature help. -/
def formatExpressionSignature (stx : Syntax) (environment : Core.Environment)
    (context : Core.Context) (names : Names) (subject : Core.CheckSubject) :
    CommandElabM String := do
  let depth := pra.maxDepth.get (← getOptions)
  let type ← match subject with
    | .term t =>
      let arity ← displayResult (Core.inferTerm depth environment context t)
      delabArity arity
    | .predicate p =>
      let signature ← displayResult (Core.inferPredicate depth environment context p)
      delabPredicateType signature
    | .proof p =>
      let type ← displayResult (Core.inferProof depth environment context p)
      delabPredicate names (Core.betaReducePredicate depth type)
  let type := (← formatSyntax `praExpr type).pretty
  let id := if stx.isIdent then stx else stx[0]
  return if id.isIdent then s!"{id.getId.eraseMacroScopes} : {type}" else type

private partial def addFormulaOperatorInfo (stx : Syntax) (type : Options → IO String) :
    CommandElabM Unit := do
  if let `(praExpr| ($body:praExpr)) := stx then
    return ← addFormulaOperatorInfo body type
  for arg in stx.getArgs do
    let .atom (.original ..) token := arg | continue
    let doc := match token with
      | "=" => "Equality."
      | "∧" => "Conjunction."
      | "∨" => "Disjunction."
      | "→" => "Implication."
      | "↔" => "Equivalence."
      | "¬" => "Negation."
      | "∀" => "Universal quantifier."
      | "∃" => "Existential quantifier."
      | _ => ""
    unless doc.isEmpty do addInfo arg (some type) none doc

/-- Infer the type of `subject` and attach hover and optional binder location info to `stx`. -/
def addExpressionInfo (stx : Syntax) (environment : Core.Environment) (context : Core.Context)
    (names : Names) (subject : Core.CheckSubject) (target : Syntax := .missing) :
    CommandElabM Unit := do
  unless ← editorInfoEnabled do return
  unless (stx.getRange? (canonicalOnly := true)).isSome do return
  let text ← captureDisplay (formatExpressionSignature stx environment context names subject)
  addInfo stx text (← sourceLocation target) (localBinder := true)
  if let .predicate _ := subject then addFormulaOperatorInfo stx text

open Server Lsp

private inductive CompletionSite where
  | name (locals : List Name)
  | scoped (locals symbols : List Name) (declarations : Environment → Array Name)
  | tactic
  deriving TypeName

private def addCompletionSite (stx : Syntax) (site : CompletionSite) : CommandElabM Unit := do
  unless ← editorInfoEnabled do return
  unless (stx.getRange? (canonicalOnly := true)).isSome do return
  pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk site })

/-- Record local names available for completion at `stx`. -/
def addNameCompletion (stx : Syntax) (locals : List Name) : CommandElabM Unit :=
  addCompletionSite stx (.name locals)

/-- Record scoped local names, symbols, and declarations available for completion at `stx`. -/
def addScopedNameCompletion (stx : Syntax) (locals symbols : List Name)
    (declarations : Environment → Array Name) : CommandElabM Unit :=
  addCompletionSite stx (.scoped locals symbols declarations)

/-- Record a tactic's leading token for tactic completion. -/
def addTacticCompletion (stx : Syntax) : CommandElabM Unit :=
  if stx.isAtom || stx.isIdent then addCompletionSite stx .tactic else pure ()

private structure ApplicationSignature where
  headEnd : String.Pos.Raw
  render : Options → IO String
  deriving TypeName

/-- Record a resolved head's signature for signature help across `application`. -/
def addApplicationSignature (application head : Syntax) (render : CommandElabM String) :
    CommandElabM Unit := do
  unless ← editorInfoEnabled do return
  let some headEnd := head.getTailPos? (canonicalOnly := true) | return
  unless (application.getRange? (canonicalOnly := true)).isSome do return
  let render ← captureDisplay render
  let value := Dynamic.mk ({ headEnd, render } : ApplicationSignature)
  pushInfoLeaf (.ofCustomInfo { stx := application, value })

private def declarationSpellings (ctx : ContextInfo) (name : Name) : List Name := Id.run do
  let mut spellings := [name, `_root_ ++ name]
  let mut namespaceName := ctx.currNamespace
  while !namespaceName.isAnonymous do
    if namespaceName.isPrefixOf name then
      spellings := name.replacePrefix namespaceName .anonymous :: spellings
    namespaceName := namespaceName.getPrefix
  for openDecl in ctx.openDecls do
    match openDecl with
    | .simple ns _ =>
      if ns.isPrefixOf name then spellings := name.replacePrefix ns .anonymous :: spellings
    | .explicit alias target =>
      if target.isPrefixOf name then spellings := name.replacePrefix target alias :: spellings
  return spellings.eraseDups

private def completeNames (ctx : ContextInfo) (typed : String) (locals symbols keywords : List Name)
    (declarations : Array Name) :
    Array (Name × CompletionItemKind) := Id.run do
  let environment := CoreEnvironment.getState ctx.env
  let mut items : Array (Name × CompletionItemKind) := #[]
  for name in locals.eraseDups do
    if !name.isAnonymous && typed.isPrefixOf name.toString then
      items := items.push (name, .variable)
  for name in symbols.eraseDups do
    if !name.isAnonymous && !locals.contains name && typed.isPrefixOf name.toString then
      items := items.push (name, .function)
  let add (items : Array (Name × CompletionItemKind)) (name : Name) (kind : CompletionItemKind) :=
    let candidates := (declarationSpellings ctx name).filter fun candidate =>
      !candidate.isAnonymous && !locals.contains candidate && !symbols.contains candidate &&
        typed.isPrefixOf candidate.toString &&
        resolveDeclarationNames environment ctx.currNamespace ctx.openDecls candidate == [name]
    if let some candidate := candidates.head? then items.push (candidate, kind) else items
  for name in keywords do
    if typed.isPrefixOf name.toString && !locals.contains name then
      items := items.push (name, .keyword)
  for name in declarations do
    items := add items name .function
  return items

private def completeTactics (ctx : ContextInfo) (typed : String) :
    Array (Name × CompletionItemKind) := Id.run do
  let some category := Parser.getParserCategory? ctx.env `praTactic | return #[]
  let mut items : Array (Name × CompletionItemKind) := #[]
  for (name, _) in category.tables.leadingTable do
    if typed.isPrefixOf name.toString then items := items.push (name, .keyword)
  return items

private def completeAt (text : FileMap) (pos : String.Pos.Raw) (tree : InfoTree) :
    Option ResolvableCompletionList := do
  let empty : Option (ContextInfo × Syntax.Range × CompletionSite × Bool) := none
  let (ctx, range, site, missing) ← tree.foldInfo (init := empty) fun ctx info best => Id.run do
    let .ofCustomInfo custom := info | return best
    let some site := custom.value.get? CompletionSite | return best
    let some range := custom.stx.getRange? (canonicalOnly := true) | return best
    unless range.start <= pos && pos <= range.stop do return best
    if let some (_, previous, previousSite, _) := best then
      let previousSize := previous.stop.byteIdx - previous.start.byteIdx
      let size := range.stop.byteIdx - range.start.byteIdx
      if previousSize < size then return best
      if previousSize == size then
        match site, previousSite with
        | .scoped .., .name .. => pure ()
        | _, _ => return best
    return some (ctx, range, site, custom.stx.isOfKind `PRAProver.Surface.recoveredHole)
  let editStart := text.utf8PosToLspPos (if missing then pos else range.start)
  let editEnd := text.utf8PosToLspPos (if missing then pos else range.stop)
  let cursor := text.utf8PosToLspPos pos
  let typed := if missing then "" else String.Pos.Raw.extract text.source range.start pos
  let candidates := match site with
    | .name names => completeNames ctx typed names [] builtinNames
        (CoreEnvironment.declarationNames ctx.env)
    | .scoped locals symbols declarations => completeNames ctx typed locals symbols []
        (declarations ctx.env)
    | .tactic => completeTactics ctx typed
  let candidates := candidates.qsort (fun (a, _) (b, _) => Name.quickLt a b)
  let items := candidates.map fun (name, kind) => {
    label := name.toString
    kind? := some kind
    textEdit? := some ⟨name.toString, ⟨editStart, cursor⟩, ⟨editStart, editEnd⟩⟩
  }
  return { items, isIncomplete := false }

private def handleCompletion (p : CompletionParams)
    (native : RequestTask ResolvableCompletionList) :
    RequestM (RequestTask ResolvableCompletionList) := do
  let doc ← RequestM.readDoc
  let text := doc.meta.text
  let pos := text.lspPosToUtf8Pos p.position
  RequestM.bindTaskCostly (FileWorker.findCompletionCmdDataAtPos doc pos) fun data => do
    if let some (_, tree) := data then
      if let some result := completeAt text pos tree then
        return ServerTask.pure (.ok result)
    return native

private def signatureAt (text : FileMap) (pos : String.Pos.Raw) (tree : InfoTree) :
    IO (Option SignatureHelp) := do
  let empty : Option (ContextInfo × Nat × ApplicationSignature) := none
  let candidate := tree.foldInfo (init := empty) fun ctx info best => Id.run do
    let .ofCustomInfo custom := info | return best
    let some site := custom.value.get? ApplicationSignature | return best
    let some range := custom.stx.getRange? (canonicalOnly := true) | return best
    if pos < site.headEnd then return best
    if range.stop < pos then
      let endWithWhitespace := range.stop.increaseBy custom.stx.getTrailingSize
      if endWithWhitespace < pos || (text.toPosition range.stop).line !=
          (text.toPosition pos).line then return best
    let size := range.stop.byteIdx - range.start.byteIdx
    if let some (_, previous, _) := best then
      if previous <= size then return best
    return some (ctx, size, site)
  let some (ctx, _, site) := candidate | return none
  try
    let label ← site.render ctx.options
    return some { signatures := #[{ label }], activeSignature? := some 0 }
  catch _ =>
    return none

private def handleSignatureHelp (p : SignatureHelpParams)
    (native : RequestTask (Option SignatureHelp)) : RequestM (RequestTask (Option SignatureHelp)) :=
    do
      let doc ← RequestM.readDoc
      let text := doc.meta.text
      let pos := text.lspPosToUtf8Pos p.position
      RequestM.bindTaskCostly (FileWorker.findCompletionCmdDataAtPos doc pos) fun data => do
        if let some (_, tree) := data then
          if let some result ← signatureAt text pos tree then
            return ServerTask.pure (.ok (some result))
        return native

initialize do
  chainLspRequestHandler "textDocument/completion"
    CompletionParams ResolvableCompletionList handleCompletion
  chainLspRequestHandler "textDocument/signatureHelp"
    SignatureHelpParams (Option SignatureHelp) handleSignatureHelp

end PRAProver.Surface
