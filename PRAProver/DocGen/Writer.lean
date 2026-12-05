module

public meta import PRAProver.Surface.IDE
public meta import PRAProver.DocGen.Pretty

/-!
# PRA documentation extraction

`writeModule` reads a module's own checked Core declarations and writes documentation data.
Lean module comments and persistent editor metadata supply the documentation text.
Each declaration is written with the names of the declarations it mentions, which the site
turns into its dependency views.
-/

meta section

namespace PRAProver.DocGen

open Lean Surface

private def writeData (directory : System.FilePath) (owner : Name)
    (imports : Array Import) (docs entries : Array Json) : IO Unit := do
  IO.FS.createDirAll directory
  let path := directory / s!"{owner}.json"
  let temporary := path.addExtension "tmp"
  IO.FS.writeFile temporary (Json.mkObj [
    ("module", toJson owner.toString),
    ("imports", toJson (imports.map (·.module.toString))),
    ("moduleDocs", .arr docs),
    ("declarations", .arr entries)]).compress
  IO.FS.rename temporary path

private unsafe def writeIfEmpty (directory : System.FilePath) (owner : Name) : IO Bool := do
  let (data, region) ← readModuleData (← findOLean owner)
  try
    if ← IO.ofExcept (CoreEnvironment.hasModuleDeclarations data owner) then return false
    writeData directory owner data.imports #[] #[]
    return true
  finally
    region.free

private def moduleComments (docs : Array Lean.ModuleDoc) (starts : Array (Option Position)) :
    Array Json := Id.run do
  let mut positions : Array (Option Position) := #[]
  let mut next := none
  -- Place declarations without locations with the next located declaration in export order.
  for start in starts.reverse do
    if start.isSome then next := start
    positions := positions.push next
  positions := positions.reverse
  let located := positions.any Option.isSome
  let docs := docs.toList.mergeSort fun a b =>
    !Position.lt b.declarationRange.pos a.declarationRange.pos
  return docs.toArray.map fun doc =>
    let before := if !located then 0 else
      (positions.findIdx? fun pos =>
        pos.any fun pos => !Position.lt pos doc.declarationRange.pos).getD starts.size
    Json.mkObj [("doc", toJson doc.doc), ("before", toJson before)]

/-- The global names met while walking Core expressions, in order of first appearance.
`visited` holds the memory addresses of the nodes already walked. -/
private structure References where
  visited : Std.HashSet USize := {}
  seen : NameSet := {}
  names : Array Name := #[]

private abbrev Walk := StateM References

/-- Run `visit` unless `node` was walked before. Expressions read from an `.olean` file store
each repeated part once, and a proof can repeat a part so often that it is far larger written
out than stored. Walking each stored node once keeps the work proportional to the stored size. -/
private unsafe def once (node : α) (visit : Walk Unit) : Walk Unit := do
  let address := ptrAddrUnsafe node
  if (← get).visited.contains address then return
  modify fun state => { state with visited := state.visited.insert address }
  visit

private def record (name : Name) : Walk Unit :=
  modify fun state => if state.seen.contains name then state else
    { state with seen := state.seen.insert name, names := state.names.push name }

private unsafe def termReferences (t : Core.Term) : Walk Unit :=
  match t with
  | .bvar _ | .parameter _ | .zero | .succ => pure ()
  | .lam _ body => once t (termReferences body)
  | .app f a | .letE _ f a | .primrec f a => once t do termReferences f; termReferences a
  | .definition name functions => once t do record name; functions.forM termReferences

private unsafe def predicateReferences (p : Core.Predicate) : Walk Unit :=
  match p with
  | .false | .true | .parameter _ => pure ()
  | .equal a b => once p do termReferences a; termReferences b
  | .imp a b | .and a b | .or a b | .letPredicate _ a b => once p do
    predicateReferences a; predicateReferences b
  | .all body | .ex body | .lam _ body => once p (predicateReferences body)
  | .app head argument => once p do predicateReferences head; termReferences argument
  | .letTerm _ value body => once p do termReferences value; predicateReferences body
  | .definition name functions predicates => once p do
    record name; functions.forM termReferences; predicates.forM predicateReferences

private unsafe def proofReferences (proof : Core.Proof) : Walk Unit :=
  match proof with
  | .hyp _ | .trueIntro | .eqRefl | .succNeZero | .succInj => pure ()
  | .theoremE name functions predicates => once proof do
    record name; functions.forM termReferences; predicates.forM predicateReferences
  | .impIntro _ type body | .forallIntro _ type body | .letPredicate _ type body
  | .ascribe type body => once proof do predicateReferences type; proofReferences body
  | .impElim a b | .andIntro a b => once proof do proofReferences a; proofReferences b
  | .andLeft a b | .andRight a b | .orLeft a b | .orRight a b | .existsElim a b =>
    once proof do predicateReferences a; predicateReferences b
  | .orElim a b c => once proof do
    predicateReferences a; predicateReferences b; predicateReferences c
  | .falseElim a | .eqSubst a | .lem a | .induction a => once proof (predicateReferences a)
  | .forallElim body argument => once proof do proofReferences body; termReferences argument
  | .existsIntro motive witness body => once proof do
    predicateReferences motive; termReferences witness; proofReferences body
  | .letE _ type value body => once proof do
    predicateReferences type; proofReferences value; proofReferences body
  | .letTerm _ value body => once proof do termReferences value; proofReferences body

/-- The declarations named by `d`: first those in the statement of a theorem or the body of a
definition, then those that only the proof of a theorem names. -/
private unsafe def references (d : Core.Declaration) : Array Name × Array Name :=
  let run (walk : Walk Unit) (state : References := {}) := (walk.run state).2
  match d with
  | .function f => ((run (termReferences f.body)).names, #[])
  | .predicate p => ((run (predicateReferences p.body)).names, #[])
  | .theoremE t =>
    let statement := run (predicateReferences t.type)
    let proof := run (proofReferences t.body) { statement with names := #[] }
    (statement.names, proof.names)

/-- Write all PRA declarations owned by `owner`, preserving their order in the module export.
An empty export skips loading dependencies. For populated modules, stored source positions place
module comments between declarations. Parser and notation extensions are initialized while PRA
imports reuse cached Core admission. -/
public unsafe def writeModule (directory : System.FilePath) (owner : Name) : IO Unit := do
  initSearchPath (← findSysroot)
  if ← writeIfEmpty directory owner then return
  enableInitializersExecution
  let env ← importModules #[{ module := owner }] {} (loadExts := true)
  let mut declarations := #[]
  let mut context : Pretty.Context := {}
  let mut metadata : NameMap DeclarationMetadata := {}
  for i in [:env.header.modules.size] do
    for entry in CoreEnvironment.getModuleEntries env i do
      if entry.owner == owner then declarations := declarations ++ entry.declarations
      for d in entry.declarations do context := context.add d
      for dependency in entry.dependencies do
        for d in dependency.declarations do context := context.add d
    for (name, entry) in declarationMetadata.getModuleEntries env i do
      metadata := metadata.insert name entry
  context := context.withNotations env
  let mut seen : NameSet := {}
  let mut entries := #[]
  let mut starts := #[]
  for declaration in declarations do
    if seen.contains declaration.name then
      throw (IO.userError s!"duplicate PRA declaration: {declaration.name}")
    seen := seen.insert declaration.name
    let (signature, body) := Pretty.declaration context declaration
    let signatureCode := Pretty.render context signature
    let bodyCode := body.map (Pretty.render context)
    let plain := fun code => String.join (code.toList.map Pretty.CodeSpan.text)
    let kind := match declaration with
      | .function _ => "function"
      | .predicate _ => "predicate"
      | .theoremE _ => "theorem"
    let info := (metadata.find? declaration.name).getD {}
    let start := info.location?.bind fun loc =>
      if loc.module == owner then some loc.range.pos else none
    starts := starts.push start
    let (uses, proofUses) := references declaration
    entries := entries.push (Json.mkObj [
      ("name", toJson declaration.name.toString), ("kind", toJson kind),
      ("signature", toJson (plain signatureCode)),
      ("body", toJson (bodyCode.map plain)),
      ("signatureCode", toJson signatureCode),
      ("bodyCode", toJson bodyCode),
      ("sourceLine", toJson (start.map (·.line))),
      ("uses", toJson (uses.map (·.toString))),
      ("proofUses", toJson (proofUses.map (·.toString))),
      ("doc", toJson info.doc?)])
  let some idx := env.getModuleIdx? owner | throw (IO.userError s!"missing module: {owner}")
  writeData directory owner env.header.moduleData[idx]!.imports
    (moduleComments ((getModuleDoc? env owner).getD #[]) starts) entries

end PRAProver.DocGen
