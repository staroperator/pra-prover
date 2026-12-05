module

public meta import Lean

/-!
# Static PRA documentation pages

`writeSite` assembles extracted declarations into module pages, a module index, and a browser
search index. Each module has one page with an anchor for every declaration. Navigation uses
relative URLs so the directory can be published under a GitHub Pages project.

`declarationGraph` collects which declarations each declaration mentions. The page
`declaration-dependencies.html` reads this data in the browser and shows, for one declaration,
its dependencies, its uses, and the specification of a theorem. `moduleCode` writes the
statements and definition bodies of each module to a file that the page loads on demand.
-/

meta section

namespace PRAProver.DocGen

open Lean

private structure CodeSpan where
  text : String
  target : Option String := none
  deriving FromJson, Inhabited

private structure Entry where
  name : String
  kind : String
  signature : String
  body : Option String
  doc : Option String
  sourceLine : Option Nat := none
  signatureCode : Array CodeSpan := #[]
  bodyCode : Option (Array CodeSpan) := none
  uses : Array String := #[]
  proofUses : Array String := #[]
  deriving FromJson, Inhabited

private structure ModuleComment where
  doc : String
  before : Nat
  deriving FromJson

private structure ModuleData where
  owner : String
  entries : Array Entry
  docs : Array ModuleComment := #[]

private def escape (s : String) : String :=
  s.foldl (init := "") fun out c =>
    match c with
    | '&' => out ++ "&amp;"
    | '<' => out ++ "&lt;"
    | '>' => out ++ "&gt;"
    | '"' => out ++ "&quot;"
    | '\'' => out ++ "&#39;"
    | c => out.push c

private def url (s : String) : String := String.join <| s.toUTF8.toList.map fun b =>
  let c := Char.ofNat b.toNat
  if c.isAlphanum && b.toNat < 128 || "-_.~".contains c then String.singleton c
  else "%" ++ String.ofList ["0123456789ABCDEF".toList[b.toNat / 16]!,
    "0123456789ABCDEF".toList[b.toNat % 16]!]

private def pageName (owner : String) : String := owner ++ ".html"

private def anchor (name : String) : String := "d-" ++ name

private def link (href label : String) : String :=
  s!"<a href=\"{escape href}\">{escape label}</a>"

private def safeUrl (href : String) : Bool :=
  !href.toList.any (fun c => c.isWhitespace || c == '\\' || c.toNat < 32) &&
    (href.startsWith "https://" || href.startsWith "http://" || href.startsWith "mailto:" ||
      (!href.contains ':' && !href.startsWith "//"))

private def takeUntil (delimiter : List Char) (input : List Char) : Option (String × List Char) :=
  go input []
where
  go : List Char → List Char → Option (String × List Char)
    | [], _ => none
    | c :: cs, acc =>
      if delimiter.isPrefixOf (c :: cs) then some (String.ofList acc.reverse, (c :: cs).drop
        delimiter.length)
      else go cs (c :: acc)

/-- Split `input` at the first `delimiter` outside a code span. A delimiter of emphasis inside
a code span, such as the `*` of a product, is part of the code. -/
private partial def takeUntilOutsideCode (delimiter : List Char) (input : List Char) :
    Option (String × List Char) :=
  go input []
where
  go : List Char → List Char → Option (String × List Char)
    | [], _ => none
    | '`' :: cs, acc =>
      let fence := '`' :: cs.takeWhile (· == '`')
      let rest := cs.drop (fence.length - 1)
      match takeUntil fence rest with
      | some (body, rest) => go rest ((fence ++ body.toList ++ fence).reverse ++ acc)
      | none => go rest (fence.reverse ++ acc)
    | c :: cs, acc =>
      if delimiter.isPrefixOf (c :: cs) then some (String.ofList acc.reverse, (c :: cs).drop
        delimiter.length)
      else go cs (c :: acc)

private partial def markdownInline (text : String) : String := go text.toList
where
  go : List Char → String
    | [] => ""
    | '\\' :: c :: cs => escape (String.singleton c) ++ go cs
    | '`' :: cs =>
      let ticks := cs.takeWhile (· == '`')
      let delimiter := '`' :: ticks
      match takeUntil delimiter (cs.drop ticks.length) with
      | some (body, rest) => "<code>" ++ escape (body.replace "\n" " ") ++ "</code>" ++ go rest
      | none => escape (String.ofList delimiter) ++ go (cs.drop ticks.length)
    | '[' :: cs =>
      match takeUntil [']', '('] cs with
      | some (label, rest) =>
        match takeUntil [')'] rest with
        | some (href, rest) =>
          let label := markdownInline label
          (if safeUrl href then "<a href=\"" ++ escape href ++ "\">" ++ label ++ "</a>"
            else label) ++ go rest
        | none => "[" ++ go cs
      | none => "[" ++ go cs
    | c :: cs =>
      if c == '*' || c == '_' then
        let double := cs.head? == some c
        let delimiter := if double then [c, c] else [c]
        let rest := if double then cs.drop 1 else cs
        match takeUntilOutsideCode delimiter rest with
        | some (body, rest) =>
          let tag := if double then "strong" else "em"
          "<" ++ tag ++ ">" ++ markdownInline body ++ "</" ++ tag ++ ">" ++ go rest
        | none => escape (String.ofList delimiter) ++ go rest
      else escape (String.singleton c) ++ go cs

private def trimmed (s : String) : String := s.trimAscii.toString

private def fence? (s : String) : Option (Char × Nat × String) := do
  let chars := (trimmed s).toList
  let c ← chars.head?
  unless c == '`' || c == '~' do none
  let count := (chars.takeWhile (· == c)).length
  unless count ≥ 3 do none
  some (c, count, trimmed (String.ofList (chars.drop count)))

private def heading? (s : String) : Option (Nat × String) := do
  let chars := (trimmed s).toList
  let count := (chars.takeWhile (· == '#')).length
  unless count > 0 && count ≤ 6 && chars[count]? == some ' ' do none
  some (min 6 (count + 1), trimmed (String.ofList (chars.drop (count + 1))))

private def listItem? (s : String) : Option (Bool × String) := do
  let chars := s.toList
  match chars with
  | '-' :: ' ' :: rest | '*' :: ' ' :: rest | '+' :: ' ' :: rest =>
    some (false, String.ofList rest)
  | _ =>
    let digits := chars.takeWhile Char.isDigit
    unless !digits.isEmpty do none
    match chars.drop digits.length with
    | '.' :: ' ' :: rest | ')' :: ' ' :: rest => some (true, String.ofList rest)
    | _ => none

private def startsBlock (s : String) : Bool :=
  (trimmed s).isEmpty || (fence? s).isSome || (heading? s).isSome ||
    (listItem? s).isSome || s.startsWith "> "

private partial def markdownBlocks (lines : List String) : String :=
  match lines with
  | [] => ""
  | line :: rest => Id.run do
    if (trimmed line).isEmpty then return markdownBlocks rest
    if let some (marker, width, language) := fence? line then
      let (body, remaining) := rest.span fun s =>
        match fence? s with
        | some (c, n, tail) => !(c == marker && n ≥ width && tail.isEmpty)
        | none => true
      let cls := if language.isEmpty then "" else
        " class=\"language-" ++ escape language ++ "\""
      return "<pre><code" ++ cls ++ ">" ++
        escape (String.intercalate "\n" body) ++ "</code></pre>" ++
        markdownBlocks (remaining.drop 1)
    if let some (level, text) := heading? line then
      let tag := s!"h{level}"
      return s!"<{tag}>" ++ markdownInline text ++ s!"</{tag}>" ++ markdownBlocks rest
    if line.startsWith "> " then
      let (body, remaining) := lines.span (·.startsWith "> ")
      return "<blockquote>" ++ markdownBlocks (body.map (fun s => (s.drop 2).toString)) ++
        "</blockquote>" ++ markdownBlocks remaining
    if let some (ordered, _) := listItem? line then
      let (items, remaining) := listItems ordered lines
      let tag := if ordered then "ol" else "ul"
      return s!"<{tag}>" ++ items ++ s!"</{tag}>" ++ markdownBlocks remaining
    let (paragraph, remaining) := rest.span (fun s => !startsBlock s)
    return "<p>" ++ markdownInline (String.intercalate "\n" (line :: paragraph)) ++
      "</p>" ++ markdownBlocks remaining
where
  listItems (ordered : Bool) (lines : List String) : String × List String := Id.run do
    let line :: rest := lines | return ("", [])
    let some (kind, first) := listItem? line | return ("", lines)
    if kind != ordered then return ("", lines)
    let (continuation, rest) := rest.span fun s =>
      s.startsWith "  " || (!(trimmed s).isEmpty && !startsBlock s)
    let continuation := continuation.map fun s =>
      if s.startsWith "  " then (s.drop 2).toString else s
    let body := markdownBlocks (first :: continuation)
    let (next, rest) := listItems ordered rest
    return ("<li>" ++ body ++ "</li>" ++ next, rest)

private def markdown (s : String) : String := markdownBlocks (s.splitOn "\n")

private abbrev Links := Std.HashMap String String

private def codeHtml (links : Links) (plain : String) (code : Array CodeSpan) : String :=
  if code.isEmpty then escape plain else
    String.join (code.toList.map fun span =>
      match span.target.bind links.get? with
      | some href => link href span.text
      | none => escape span.text)

private partial def moduleTree (paths : Array (List String × String)) (current : String) :
    String := Id.run do
  let mut labels : Array String := #[]
  for (parts, _) in paths do
    if let label :: _ := parts then
      unless labels.contains label do labels := labels.push label
  let mut items := #[]
  for label in labels.qsort (· < ·) do
    let branch := paths.filter fun (parts, _) => parts.head? == some label
    let owner := branch.findSome? fun (parts, owner) =>
      if parts.length == 1 then some owner else none
    let children := branch.filterMap fun (parts, owner) =>
      match parts with
      | _ :: child :: rest => some (child :: rest, owner)
      | _ => none
    let heading := match owner with
      | none => escape label
      | some owner =>
        let selected := if owner == current then " aria-current=\"page\"" else ""
        let href := pageName owner
        s!"<a href=\"{escape href}\"{selected}>{escape label}</a>"
    if children.isEmpty then
      items := items.push ("<li class=\"module-leaf\">" ++ heading ++ "</li>")
    else
      let expanded := if current.isEmpty || branch.any (fun (_, owner) => owner == current)
        then " open" else ""
      items := items.push (s!"<li><details class=\"module-branch\"{expanded}><summary>" ++
        heading ++ "</summary>" ++ moduleTree children current ++ "</details></li>")
  return "<ul>" ++ String.join items.toList ++ "</ul>"

private abbrev ModuleImports := Std.HashMap String (Array String)

/-- Follow imports through modules with no page until each path reaches a documented module. -/
private def documentedImports (imports : ModuleImports) (documented : Std.HashSet String)
    (owner : String) : Array String := Id.run do
  let mut pending := imports.getD owner #[]
  let mut seen : Std.HashSet String := {owner}
  let mut result := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    if documented.contains name then
      result := result.push name
    else
      pending := pending ++ imports.getD name #[]
  return result

private def importList (title : String) (owners : Array String) : String :=
  let label := s!"{title} ({owners.size})"
  if owners.isEmpty then s!"<div class=\"import-list muted\">{label}</div>"
  else
    let items := (owners.qsort (· < ·)).toList.map fun owner =>
      "<li>" ++ link (pageName owner) owner ++ "</li>"
    s!"<details class=\"import-list\"><summary>{label}</summary><ul>" ++
      String.join items ++ "</ul></details>"

private def navigation (modules : Array ModuleData) (current : String := "")
    (relations : String := "") : String :=
  "<nav class=\"modules\" aria-label=\"Modules\">" ++ relations ++
    "<details class=\"module-index\" open>" ++
    "<summary>Modules</summary><div class=\"module-tree\">" ++
    moduleTree (modules.map fun m => (m.owner.splitOn ".", m.owner)) current ++
    "</div></details></nav>"

private def declarationGraphPage := "declaration-dependencies.html"

/-- One page of the site. `version` is added to the addresses of the stylesheet and the scripts.
It changes whenever one of these files changes, so a browser that stored an older copy loads
the new file together with the new page. `active` names the header tab of the page.
`tabs.js` makes each of the other tabs return to the page last visited under it. -/
private def sitePage (version title content : String) (active : String := "index")
    (graphModule : Option String := none) : String :=
  let graphHref := "dependencies.html" ++ (graphModule.map (fun m => "#module=" ++ url m)).getD ""
  let tab := fun (href label name : String) =>
    let current := if name == active then " aria-current=\"true\"" else ""
    s!"<a href=\"{escape href}\" data-tab=\"{name}\"{current}>{escape label}</a>"
  "<!doctype html><html lang=\"en\"><head><meta charset=\"utf-8\">" ++
  "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">" ++
  s!"<title>{escape title} · PRA Library</title>" ++
  s!"<link rel=\"stylesheet\" href=\"style.css?v={version}\"></head><body>" ++
  "<header><a class=\"brand\" href=\"index.html\">PRA Library</a>" ++
  "<nav class=\"site-tabs\" aria-label=\"Library sections\">" ++
  tab "index.html" "Definitions & theorems" "index" ++
  tab graphHref "Module dependencies" "modules" ++
  tab declarationGraphPage "Declaration dependencies" "declarations" ++ "</nav>" ++
  "<a href=\"index.html#search\">Search</a></header>" ++ content ++
  s!"<script src=\"tabs.js?v={version}\"></script></body></html>"

private def shell (version title nav body toc : String) (graphModule : Option String := none) :
    String :=
  sitePage version title (graphModule := graphModule) <| "<div class=\"layout\">" ++ nav ++
  "<main id=\"content\">" ++ body ++ "</main>" ++
  "<nav class=\"toc\" aria-label=\"On this page\"><h2>On this page</h2>" ++
  link "#content" "Return to top" ++ toc ++
  "</nav></div>"

private def dependencyPage (version : String) (imports : ModuleImports) : String :=
  let graph := Json.mkObj (imports.toList.map fun (name, deps) => (name, toJson deps))
  sitePage version "Module dependencies" (active := "modules") <|
    "<main class=\"dependency-map\"><h1>Module dependencies</h1>" ++
    "<noscript>Enable JavaScript to explore the map.</noscript>" ++
    s!"<div id=\"module-graph\" data-imports=\"{escape graph.compress}\"></div>" ++
    s!"<script src=\"dependencies.js?v={version}\"></script></main>"

private partial def visitModule (imports : ModuleImports)
    (state : Std.HashSet String × Array String) (owner : String) :
    Std.HashSet String × Array String :=
  if state.1.contains owner then state else
    let state := (imports.getD owner #[]).foldl (visitModule imports)
      (state.1.insert owner, state.2)
    (state.1, state.2.push owner)

/-- List the modules so that each one follows the modules it imports. The imports of a module
are visited in the order they are written, starting from `owners` in the given order. -/
private def dependencyOrder (imports : ModuleImports) (owners : List String) : Array String :=
  (owners.foldl (visitModule imports) ({}, #[])).2

/-- The part of a definition's signature after its name, such as `(f : Nat → Nat) : Nat`. -/
private def signatureTail (entry : Entry) : String :=
  let start := (entry.signature.splitOn " ").headD "" ++ " " ++ entry.name
  if entry.signature.startsWith start then trimmed (entry.signature.drop start.length).toString
  else entry.signature

/-- The longest definition body, in characters, that the declaration dependency page shows
itself. Every definition written by hand is shorter; the longer ones are generated programs,
some of them millions of characters long, and are left to their module page. -/
private def bodyLimit := 20000

/-- The place of every declaration in the list of the declaration dependency page: modules in
the given order, and within a module in page order. -/
private def declarationPositions (modules : Array ModuleData) : Std.HashMap String Nat :=
  Id.run do
    let mut positions : Std.HashMap String Nat := {}
    for m in modules do
      for e in m.entries do positions := positions.insert e.name positions.size
    return positions

/-- The data behind the declaration dependency page, as a script that sets
`window.praDeclarationGraph`. `modules` lists the documented modules so that each one follows
its imports. `declarations` lists every declaration in that module order, and within a module
in page order, so a declaration follows everything it mentions. Each row holds the name, `1`
for a theorem and `0` for a definition, the position of the module, the positions of the
declarations mentioned in the statement or the definition body, the positions of those
mentioned only in the proof, the signature after the name for a definition, and the docstring
as HTML. Theorem statements and definition bodies are large, and `moduleCode` writes them to
one file per module. `codeVersions` lists, in the order of `modules`, the number that the page
adds to the address of each of these files, so a browser reloads a file that changed. -/
private def declarationGraph (modules : Array ModuleData) (codeVersions : Array String) :
    String := Id.run do
  let positions := declarationPositions modules
  let mut rows := #[]
  for m in modules, index in [:modules.size] do
    for e in m.entries do
      let resolve := fun (names : Array String) =>
        (names.filterMap positions.get?).qsort (· < ·)
      let uses := resolve e.uses
      let proofUses := (resolve e.proofUses).filter (!uses.contains ·)
      let theoremE := e.kind == "theorem"
      rows := rows.push (Json.arr #[toJson e.name, toJson (if theoremE then 1 else 0 : Nat),
        toJson index, toJson uses, toJson proofUses,
        toJson (if theoremE then "" else signatureTail e),
        toJson ((e.doc.map markdown).getD "")])
  return "window.praDeclarationGraph=" ++ (Json.mkObj [
    ("modules", toJson (modules.map (·.owner))), ("codeVersions", toJson codeVersions),
    ("declarations", .arr rows)]).compress ++ ";\n"

/-- The declaration dependency page. `dataVersion` is the version of its data file, which
changes with the declarations and not with the scripts. -/
private def declarationGraphHtml (version dataVersion : String) : String :=
  sitePage version "Declaration dependencies" (active := "declarations") <|
    "<main class=\"declaration-map\"><h1>Declaration dependencies</h1>" ++
    "<noscript>Enable JavaScript to explore the dependencies.</noscript>" ++
    "<div id=\"declaration-graph\"></div>" ++
    s!"<script src=\"declaration-dependencies-data.js?v={dataVersion}\"></script>" ++
    s!"<script src=\"declaration-dependencies.js?v={version}\"></script></main>"

/-- Remove the first `count` characters of `code`. -/
private def dropCode (count : Nat) (code : Array CodeSpan) : Array CodeSpan := Id.run do
  let mut count := count
  let mut result := #[]
  for span in code do
    if count ≥ span.text.length then count := count - span.text.length
    else
      result := result.push { span with text := (span.text.drop count).toString }
      count := 0
  return result

/-- Formatted text for the declaration dependency page: plain text, and for each reference a
pair of its text and the position of the declaration it names. `plain` stands in for data
extracted without reference identities. -/
private def codeData (positions : Std.HashMap String Nat) (plain : String)
    (code : Array CodeSpan) : Json := Id.run do
  if code.isEmpty then return .arr #[toJson plain]
  let mut parts : Array Json := #[]
  let mut text := ""
  for span in code do
    match span.target.bind positions.get? with
    | some position =>
      unless text.isEmpty do parts := parts.push (toJson text)
      text := ""
      parts := parts.push (toJson (span.text, position))
    | none => text := text ++ span.text
  unless text.isEmpty do parts := parts.push (toJson text)
  return .arr parts

/-- The large texts of one module for the declaration dependency page, as a script that the
page loads when it first shows a declaration of the module. The script stores, under the
position `index` of the module in `window.praDeclarationCode`, one value for each declaration
at the declaration's position: for a theorem the statement after its name, as on the module
page; for a definition its body, or the length of a body longer than `bodyLimit`. -/
private def moduleCode (positions : Std.HashMap String Nat) (index : Nat) (m : ModuleData) :
    String :=
  let rows := m.entries.toList.filterMap fun e => do
    let position ← positions.get? e.name
    let value := match e.body with
      | some body =>
        if body.length > bodyLimit then toJson body.length
        else codeData positions body (e.bodyCode.getD #[])
      | none =>
        let start := (e.signature.splitOn " ").headD "" ++ " " ++ e.name
        if e.signature.startsWith start then
          codeData positions (e.signature.drop start.length).toString
            (dropCode start.length e.signatureCode)
        else codeData positions (" " ++ e.signature) e.signatureCode
    return (toString position, value)
  s!"(window.praDeclarationCode ||= \{})[{index}] = " ++ (Json.mkObj rows).compress ++ ";\n"

private def moduleCodeName (owner : String) : String := owner ++ ".code.js"

/-- The page section of one declaration, laid out like a declaration of doc-gen4: the signature
as running text with the keyword and the name in bold, then the docstring, then the collapsed
body of a definition. The buttons at the right of the signature open the declaration
dependency page: `specification` for a theorem, and `dependencies` and `uses` for every
declaration. The section has the kind of the declaration as a class, which the
stylesheet uses to color its border. Signatures and bodies stay outside `pre` elements, so only
code blocks of the docstring get the box of a code block. -/
private def entryHtml (links : Links) (sourceFile : Option String) (entry : Entry) : String :=
  let source := sourceFile.map (fun file =>
    let line := entry.sourceLine.map (fun n => s!"#L{n}") |>.getD ""
    s!"<a class=\"source\" href=\"{escape (file ++ line)}\" " ++
      s!"aria-label=\"Source for {escape entry.name}\">source</a>") |>.getD ""
  let view := fun (mode label : String) =>
    s!"<a href=\"{declarationGraphPage}#{mode}={url entry.name}\" " ++
      s!"aria-label=\"{label} of {escape entry.name}\">{mode}</a>"
  let views := "<span class=\"decl-links\">" ++
    (if entry.kind == "theorem" then view "specification" "Specification" else "") ++
    view "dependencies" "Dependencies" ++ view "uses" "Uses" ++ source ++ "</span>"
  let keyword := (entry.signature.splitOn " ").headD ""
  let start := keyword ++ " " ++ entry.name
  let name := link ("#" ++ url (anchor entry.name)) entry.name
  let signature :=
    if entry.signature.startsWith start then
      s!"<span class=\"decl-kind\">{escape keyword}</span> " ++
        s!"<span class=\"decl-name\">{name}</span>" ++
        codeHtml links (entry.signature.drop start.length).toString
          (dropCode start.length entry.signatureCode)
    else codeHtml links entry.signature entry.signatureCode
  let doc := entry.doc.map (fun s => s!"<div class=\"doc\">{markdown s}</div>") |>.getD ""
  let body := entry.body.map (fun s =>
    "<details class=\"definition\"><summary>Definition</summary>" ++
    "<div class=\"definition-body\">" ++
    codeHtml links s (entry.bodyCode.getD #[]) ++ "</div></details>") |>.getD ""
  s!"<section class=\"declaration {escape entry.kind}\" id=\"{escape (anchor entry.name)}\">" ++
    "<div class=\"decl-header\">" ++ views ++ signature ++ "</div>" ++ doc ++ body ++
    "</section>"

private def writeModulePage (dir : System.FilePath) (version nav : String) (links : Links)
    (sourceUrlBase : Option String) (m : ModuleData) : IO Unit := do
  let declarations := "<h2>Declarations</h2><ul class=\"declaration-list\">" ++
    String.join (m.entries.toList.map fun e =>
      "<li>" ++ link ("#" ++ url (anchor e.name)) e.name ++ "</li>") ++ "</ul>"
  let toc := (if m.docs.isEmpty then "" else
    link "#module-docs" "Module documentation") ++ declarations
  let mut docs := Array.replicate (m.entries.size + 1) ""
  for doc in m.docs, i in [:m.docs.size] do
    unless doc.before ≤ m.entries.size do
      throw (IO.userError s!"invalid module comment position in {m.owner}: {doc.before}")
    let id := if i == 0 then "module-docs" else s!"module-docs-{i + 1}"
    let html := s!"<section id=\"{id}\" class=\"doc module-doc\">" ++
      markdown doc.doc ++ "</section>"
    docs := docs.modify doc.before (· ++ html)
  let mut parts := #[]
  let sourceFile := sourceUrlBase.map fun base =>
    base ++ "/" ++ String.intercalate "/" ((m.owner.splitOn ".").map url) ++ ".lean"
  for entry in m.entries, i in [:m.entries.size] do
    parts := parts.push (docs[i]! ++ entryHtml links sourceFile entry)
  parts := parts.push docs.back!
  let count := s!"<p class=\"muted\">{m.entries.size} PRA declarations</p>"
  let body := "<div class=\"breadcrumb\">Library / Module</div>" ++
    s!"<h1>{escape m.owner}</h1>" ++ count ++ String.join parts.toList
  IO.FS.writeFile (dir / pageName m.owner) (shell version m.owner nav body toc (some m.owner))

private def fileStamp (path : System.FilePath) : IO Json := do
  let info ← path.metadata
  unless info.type == .file do throw (IO.userError s!"expected a file: {path}")
  return toJson #[path.fileName.getD "", toString info.byteSize,
    toString info.modified.sec, toString info.modified.nsec]

private def siteAssets :=
  ["style.css", "search.js", "dependencies.js", "declaration-dependencies.js", "tabs.js"]

/-- A number that changes whenever the stylesheet or a script of the site changes. -/
private def assetVersion (assets : System.FilePath) : IO String := do
  let contents ← siteAssets.mapM fun (name : String) => IO.FS.readFile (assets / name)
  return toString (hash contents)

private def siteInputs (dataDir assets : System.FilePath) (owners : List String)
    (sourceUrlBase : Option String) : IO Json := do
  let inputs ← owners.mapM fun owner => fileStamp (dataDir / s!"{owner}.json")
  let assets ← siteAssets.mapM fun (name : String) => do
    return toJson (name, hash (← IO.FS.readFile (assets / name)))
  return Json.mkObj [
    ("renderer", toJson (hash (include_str "Site.lean"))),
    ("sourceUrlBase", toJson sourceUrlBase),
    ("modules", toJson inputs), ("assets", toJson assets)]

private def siteOutputs (directory : System.FilePath) : IO Json := do
  let files := (← directory.readDir).qsort (fun a b => a.fileName < b.fileName)
  return toJson (← files.mapM fun file => fileStamp file.path)

private def siteUnchanged (directory : System.FilePath) (inputs : Json) : IO Bool := do
  try
    let .ok cache := Json.parse (← IO.FS.readFile (directory.addExtension "cache.json"))
      | return false
    let .ok previous := cache.getObjVal? "inputs" | return false
    unless previous == inputs do return false
    let .ok outputs := cache.getObjVal? "outputs" | return false
    return outputs == (← siteOutputs directory)
  catch _ => return false

/-- Build module pages and a search index from the data files named in `owners`.
`sourceUrlBase` points to the directory containing the Lean source tree.
Reuse the site when its inputs and output files match the saved cache. -/
public def writeSite (dataDir directory assets : System.FilePath) (owners : List String)
    (sourceUrlBase : Option String := none) : IO Unit := do
  if let some base := sourceUrlBase then
    unless !base.isEmpty && safeUrl base && !base.startsWith "mailto:" &&
        !base.contains '#' && !base.contains '?' do
      throw (IO.userError s!"expected a source directory URL, got '{base}'")
  let sourceUrlBase := sourceUrlBase.map (·.dropEndWhile (· == '/') |>.toString)
  let inputs ← siteInputs dataDir assets owners sourceUrlBase
  if ← siteUnchanged directory inputs then
    IO.println s!"PRA docs are up to date: {directory / "index.html"}"
    return
  let mut modules := #[]
  let mut imports : ModuleImports := {}
  for owner in owners do
    let raw ← IO.FS.readFile (dataDir / s!"{owner}.json")
    let parsed := do
      let json ← Json.parse raw
      let found ← json.getObjValAs? String "module"
      unless found == owner do throw s!"module mismatch: expected {owner}, found {found}"
      let entries ← json.getObjValAs? (Array Entry) "declarations"
      let docs ← json.getObjValAs? (Array ModuleComment) "moduleDocs"
      let direct ← json.getObjValAs? (Array String) "imports" |>.mapError fun err =>
        s!"invalid import data for {owner}: {err}; regenerate the module documentation data"
      return ({ owner, entries, docs : ModuleData }, direct)
    let (m, direct) ← IO.ofExcept parsed
    imports := imports.insert owner direct
    unless m.entries.isEmpty do modules := modules.push m
  let mut links : Links := {}
  for m in modules do
    for e in m.entries do
      let name := e.name
      if links.contains name then throw (IO.userError s!"duplicate PRA declaration: {name}")
      links := links.insert name (pageName m.owner ++ "#" ++ url (anchor name))
  let nav := navigation modules
  let documented := Std.HashSet.ofArray (modules.map (·.owner))
  let mut visibleImports : ModuleImports := {}
  let mut importedBy : ModuleImports := {}
  for m in modules do
    let deps := documentedImports imports documented m.owner
    visibleImports := visibleImports.insert m.owner deps
    for dep in deps do
      importedBy := importedBy.insert dep ((importedBy.getD dep #[]).push m.owner)
  let version ← assetVersion assets
  let temporary := directory.addExtension "next"
  if ← temporary.pathExists then IO.FS.removeDirAll temporary
  IO.FS.createDirAll temporary
  let mut search := #[]
  let mut manifest := #[]
  let mut definitions := 0
  let mut theorems := 0
  for m in modules do
    let relations := importList "Imports" (visibleImports.getD m.owner #[]) ++
      importList "Imported by" (importedBy.getD m.owner #[])
    writeModulePage temporary version (navigation modules m.owner relations) links
      sourceUrlBase m
    for e in m.entries do
      if e.kind == "theorem" then theorems := theorems + 1
      else definitions := definitions + 1
      search := search.push (toJson #[e.name, pageName m.owner, e.kind])
    manifest := manifest.push (Json.mkObj [("module", toJson m.owner),
      ("declarations", toJson m.entries.size), ("pages", toJson (1 : Nat))])
  let declarations := "window.praDeclarations=" ++ (Json.arr search).compress ++ ";\n"
  IO.FS.writeFile (temporary / "declarations.js") declarations
  let summary := s!"{modules.size} modules · {definitions} definitions · {theorems} theorems"
  let listing := "<ul class=\"module-list\">" ++ String.join (modules.toList.map fun m =>
    "<li>" ++ link (pageName m.owner) m.owner ++
    s!" <span class=\"muted\">({m.entries.size})</span></li>") ++ "</ul>"
  let body := "<div class=\"breadcrumb\">Documentation</div><h1>PRA Library</h1>" ++
    s!"<p class=\"muted\">{summary}</p>" ++
    "<label for=\"search\">Find a declaration</label>" ++
    "<input id=\"search\" type=\"search\" placeholder=\"Search by name, e.g. add_comm\">" ++
    "<p id=\"search-status\" role=\"status\"></p><ul id=\"search-results\"></ul>" ++
    "<noscript>Search requires JavaScript.</noscript>" ++
    "<h2 id=\"modules\">Modules</h2>" ++ listing ++
    s!"<script src=\"declarations.js?v={hash declarations}\"></script>" ++
    s!"<script src=\"search.js?v={version}\"></script>"
  IO.FS.writeFile (temporary / "index.html")
    (shell version "Index" nav body (link "#modules" "Modules"))
  IO.FS.writeFile (temporary / "dependencies.html") (dependencyPage version visibleImports)
  let order := dependencyOrder imports owners
  let ordered := order.filterMap fun owner => modules.find? (·.owner == owner)
  let positions := declarationPositions ordered
  let mut codeVersions := #[]
  for m in ordered, index in [:ordered.size] do
    let code := moduleCode positions index m
    codeVersions := codeVersions.push (toString (hash code))
    IO.FS.writeFile (temporary / moduleCodeName m.owner) code
  let graph := declarationGraph ordered codeVersions
  IO.FS.writeFile (temporary / "declaration-dependencies-data.js") graph
  IO.FS.writeFile (temporary / declarationGraphPage)
    (declarationGraphHtml version (toString (hash graph)))
  IO.FS.writeFile (temporary / "manifest.json") (Json.mkObj [
    ("modules", .arr manifest), ("definitions", toJson definitions),
    ("theorems", toJson theorems)]).pretty
  for asset in siteAssets do
    IO.FS.writeFile (temporary / asset) (← IO.FS.readFile (assets / asset))
  IO.FS.writeFile (temporary / ".nojekyll") ""
  if ← directory.pathExists then IO.FS.removeDirAll directory
  IO.FS.rename temporary directory
  if inputs == (← siteInputs dataDir assets owners sourceUrlBase) then
    let cache := directory.addExtension "cache.json"
    let temporary := cache.addExtension "tmp"
    IO.FS.writeFile temporary (Json.mkObj [
      ("inputs", inputs), ("outputs", ← siteOutputs directory)]).compress
    IO.FS.rename temporary cache
  IO.println s!"PRA docs: {summary}\n{directory / "index.html"}"

end PRAProver.DocGen
