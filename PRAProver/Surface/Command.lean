module

public meta import PRAProver.Surface.Elab
meta import Lean.Server.FileWorker.WidgetRequests

/-!
# PRA commands

`pra` opens a command scope where entries are parsed and elaborated one command at a time, so
notation declared in a block can be used in later entries of the same block. Lean's command
snapshots handle incremental reuse, diagnostics, and editor information for each entry.
The server uses these snapshots for document outlines, definition links, and term goals.

- `elaborateBlock` opens a PRA scope, disables `autoImplicit`, and restricts command parsing to
  PRA entries until the matching `end`.
- `praEntry` parses a command in an active PRA scope using `praDecl`.
- `elaborateEntry` elaborates declarations, notation, inspection commands, and `open`,
  `namespace`, and `end` commands. Module documentation uses Lean's command elaborator.
-/

public meta section

namespace PRAProver.Surface

open Lean Elab Command Parser

private def registerImportedNamespace (id : Ident) : CommandElabM Unit := do
  let name := id.getId
  let mut ns ← getCurrNamespace
  let mut candidates := [name.replacePrefix `_root_ .anonymous]
  if name.getRoot != `_root_ then
    while !ns.isAnonymous do
      candidates := (ns ++ name) :: candidates
      ns := ns.getPrefix
    for opened in ← getOpenDecls do
      if let .simple openedNs _ := opened then candidates := (openedNs ++ name) :: candidates
  for candidate in candidates do
    if CoreEnvironment.hasNamespace (← getEnv) candidate then
      modifyEnv (registerNamespaceParents · candidate)

private def inPraFn : ParserFn := fun ctx s =>
  if (praScopes.getState ctx.env).isEmpty then s.mkError "expected a PRA block" else s

private def inPra : Parser := { fn := inPraFn }

@[combinator_formatter inPra] private def formatInPra : PrettyPrinter.Formatter := pure ()

@[combinator_parenthesizer inPra] private def parenthesizeInPra :
    PrettyPrinter.Parenthesizer := pure ()

-- Parse each entry using the environment produced by the previous command.
@[command_parser 2000] def praEntry := leading_parser inPra >> categoryParser `praDecl 0

-- PRA creates local editor variables for source binders, while checking its own terms and proofs.
@[unused_variables_ignore_fn]
def ignorePraBinders : Linter.IgnoreFunction := fun _ stack _ =>
  stack.any fun (stx, _) => stx.isOfKind ``praEntry

/-- Open a PRA block. The matching `end` restores the enclosing Lean scope. -/
@[command_elab praBlock] def elaborateBlock : CommandElab := fun _ => do
  unless (praScopes.getState (← getEnv)).isEmpty do throwError "nested PRA blocks are unsupported"
  elabCommand (← `(section))
  modifyScope fun scope => { scope with opts := autoImplicit.set scope.opts false }
  modifyEnv (praScopes.setState · [.anonymous])
  -- Use only PRA entry parsers until this scope closes, including after a parse error.
  modifyEnv fun env => parserExtension.modifyState env fun state =>
    match state.categories.find? `command with
    | none => state
    | some category =>
      let category := { category with tables := { leadingParsers := [(praEntry, 2000)] } }
      { state with categories := state.categories.insert `command category }

/-- Elaborate one PRA entry and publish declarations only after Core checking succeeds. -/
@[command_elab praEntry] def elaborateEntry : CommandElab := fun stx => withDeferredDisplays do
  let entry := stx[0]
  try
    withRef entry do
      match entry with
      | `(praDecl| $doc:moduleDoc) => elabCommand doc
      | `(praDecl| #check $e:praExpr) => elaborateCheck e
      | `(praDecl| #print $id:ident) =>
        addNameCompletion id []
        elaboratePrint id
      | `(praDecl| open $ids:ident*) =>
        for id in ids do registerImportedNamespace id
        elabCommand (← `(open $ids:ident*))
      | `(praDecl| namespace $id:ident) =>
        let name := id.getId
        let current ← getCurrNamespace
        let ns := if name.getRoot == `_root_ then name.replacePrefix `_root_ .anonymous
          else current ++ name
        modifyEnv (registerNamespaceParents · ns)
        elabCommand (← `(section))
        modifyScope fun scope => { scope with currNamespace := ns }
        activateScoped ns
        modifyEnv fun env => praScopes.setState env (name :: praScopes.getState env)
      | `(praDecl| end $[$closing:ident]?) =>
        let name :: rest := praScopes.getState (← getEnv) | throwError "no open PRA scope"
        if let some closing := closing then
          unless closing.getId == name do logErrorAt closing m!"expected `end {name}`"
        elabCommand (← `(end))
        modifyEnv (praScopes.setState · rest)
      | _ =>
        if entry.isOfKind ``praNotation || entry.isOfKind ``praMixfix then
          elaborateNotation entry addDeclarationInfo fun token expansion => do
            unless ← editorInfoEnabled do return
            let rhs := (← formatSyntax `praExpr expansion).pretty
            addSourceInfo token rhs (doc := "Notation expansion.")
        else elaborateDeclaration entry
  catch ex =>
    if ex.isInterrupt then throw ex
    let entry := if entry.isOfKind ``praDocumented then entry[1] else entry
    match entry with
    | `(praDecl| def $id:ident $_ps:praParam* : $_type:praExpr := $_body:praExpr)
    | `(praDecl| theorem $id:ident $_ps:praParam* : $_type:praExpr := $_body:praExpr) =>
      addUnresolvedInfo id
    | _ => pure ()
    logException ex

open Server Lsp

private partial def decodeSymbol (value : Json) : Except String DocumentSymbol := do
  letI : FromJson DocumentSymbol := ⟨decodeSymbol⟩
  return .mk (← fromJson? value)

private def start : DocumentSymbol → Lsp.Position
  | .mk symbol => symbol.range.start

private partial def insertSymbol (entries : Array DocumentSymbol) (entry : DocumentSymbol) :
    Array DocumentSymbol := Id.run do
  let .mk symbol := entry
  for h : i in [:entries.size] do
    let .mk parent := entries[i]
    if parent.range.start <= symbol.range.start && symbol.range.end <= parent.range.end &&
        parent.range != symbol.range then
      return entries.set i (.mk { parent with
        children? := some (insertSymbol (parent.children?.getD #[]) entry) })
  return (entries.push entry).qsort (fun a b => start a < start b)

private def outline (_ : DocumentSymbolParams) (native : RequestTask (Array Json)) :
    RequestM (RequestTask (Array Json)) := do
  let doc ← RequestM.readDoc
  RequestM.bindRequestTaskCostly native fun result =>
    RequestM.mapTaskCostly doc.cmdSnaps.waitAll fun (snaps, _) => do
      let mut extra := #[]
      for snap in snaps do
        RequestM.checkCancelled
        let some range := snap.stx.getRange? | continue
        let names := snap.infoTree.foldInfo (init := #[]) fun _ info names => Id.run do
          let .ofCustomInfo custom := info | return names
          let some entry := custom.value.get? OutlineEntry | return names
          let some id := custom.stx.getRange? (canonicalOnly := true) | return names
          return names.push (id, entry)
        let names := names.qsort (fun a b => a.1.start < b.1.start)
        for h : i in [:names.size] do
          let (id, entry) := names[i]
          extra := extra.push (DocumentSymbol.mk {
            name := entry.name.toString
            kind := entry.kind
            selectionRange := id.toLspRange doc.meta.text
            range := (if i == 0 then range else id).toLspRange doc.meta.text })
      if extra.isEmpty then return result
      let .ok original := result.mapM decodeSymbol | return result
      return (extra.foldl insertSymbol original).map toJson

private def locateReference (p : TextDocumentPositionParams)
    (native : RequestTask (Array LeanLocationLink)) :
    RequestM (RequestTask (Array LeanLocationLink)) :=
  RequestM.bindRequestTaskCheap native fun links => do
    let #[link] := links | return ServerTask.pure (.ok links)
    let some origin := link.originSelectionRange? | return ServerTask.pure (.ok links)
    -- A local target already has its range in this document snapshot.
    if link.targetUri == p.textDocument.uri || link.ident?.isSome || link.isDefault then
      return ServerTask.pure (.ok links)
    let doc ← RequestM.readDoc
    let pos := doc.meta.text.lspPosToUtf8Pos p.position
    let task := Language.Lean.findInfoTreeAtPos doc.initSnap doc.meta.text pos true
    RequestM.mapTaskCostly task.asServerTask fun tree =>
      return tree.bind (fun tree => tree.foldInfo (init := none) fun ctx info found => Id.run do
        let .ofTermInfo ti := info | return found
        unless ti.elaborator == ``withDeclarationReference do return found
        let some r := ti.stx.getRange? | return found
        let range := r.toLspRange doc.meta.text
        unless range.end == origin.end && origin.start <= range.start do return found
        let some key := ti.expr.constName? | return found
        return some #[{ link with ident? := some ⟨ctx.env.mainModule, key⟩ }]) |>.getD links

private def termGoal (p : PlainTermGoalParams) :
    RequestM (RequestTask (Option Widget.InteractiveTermGoal)) := do
  let doc ← RequestM.readDoc
  let pos := doc.meta.text.lspPosToUtf8Pos p.position
  let task := Language.Lean.findInfoTreeAtPos doc.initSnap doc.meta.text pos true
  RequestM.mapTaskCostly task.asServerTask <| Option.bindM fun tree => do
    let best := tree.foldInfo (init := none) fun ctx info best => Id.run do
      let .ofCustomInfo custom := info | return best
      let some goal := custom.value.get? ExpressionGoal | return best
      let some r := custom.stx.getRange? (canonicalOnly := true) | return best
      unless r.contains pos (includeStop := true) do return best
      if let some (_, previous, _, _) := best then
        if previous.stop != pos && r.stop == pos then return best
        if (previous.stop == pos) == (r.stop == pos) && r.includes previous then return best
      return some (ctx, r, custom.stx, goal)
    let some (ctx, range, stx, saved) := best | return none
    let (lctx, type) ← match saved with
      | .render run => run ctx.options
      | .snapshot info => do
        let [id] := info.goalsBefore | return none
        let some decl := info.mctxBefore.findDecl? id | return none
        pure (decl.lctx, decl.type)
    let (goal, ti) ← ctx.runMetaM lctx do
      let expr ← Meta.mkFreshExprMVar type
      let ti : TermInfo := { elaborator := `Delab, stx, lctx, expr, expectedType? := some type }
      return (← Widget.goalToInteractive expr.mvarId!, ti)
    return some { goal with range := range.toLspRange doc.meta.text, term := ← WithRpcRef.mk ti }

private def plainTerm (p : PlainTermGoalParams) (native : RequestTask (Option PlainTermGoal)) :
    RequestM (RequestTask (Option PlainTermGoal)) :=
  RequestM.bindRequestTaskCheap native fun original => do
    if original.isSome then return ServerTask.pure (.ok original)
    let result ← termGoal p
    return result.mapCheap <| Except.map <| Option.map fun g =>
      { goal := toString g.pretty, range := g.range : PlainTermGoal }

private def interactiveTerm (p : RpcCallParams) (native : RequestTask Json) :
    RequestM (RequestTask Json) := do
  unless p.method == `Lean.Widget.getInteractiveTermGoal do return native
  RequestM.bindRequestTaskCheap native fun original => do
    unless original == Json.null do return ServerTask.pure (.ok original)
    let proc := wrapRpcProcedure p.method PlainTermGoalParams (Option Widget.InteractiveTermGoal)
      termGoal
    proc.wrapper p.sessionId p.params

initialize
  chainLspRequestHandler "textDocument/documentSymbol" DocumentSymbolParams (Array Json) outline
  chainLspRequestHandler "$/lean/plainTermGoal" PlainTermGoalParams (Option PlainTermGoal) plainTerm
  chainLspRequestHandler "$/lean/rpc/call" RpcCallParams Json interactiveTerm
  for method in ["textDocument/definition", "textDocument/declaration"] do
    chainLspRequestHandler method TextDocumentPositionParams (Array LeanLocationLink)
      locateReference

end PRAProver.Surface
