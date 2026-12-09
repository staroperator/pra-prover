module

public meta import PRAProver.Library.Tactic.Construction

/-!
# FOL declaration support

Language metadata records source names and arities for quotation elaboration.
The mathematical language is an ordinary numerical PRA definition.

- `FamilyInfo` stores a family name, object arity, and number of index parameters.
- `LanguageInfo` stores the symbols and families used by the frontend.
- `findLanguage` resolves a language name in the current namespace.
- `languageTerm` refers to its numerical PRA definition.
- `LanguageInfo.symbolTheorem` names the theorems that `fol_language` proves about a symbol.
- `symbolTerm` and `memberTerm` refer to the PRA definition that `fol_language` creates for
  the number of a symbol, and `openSymbol` replaces such a reference by the number.
- `documentationWithSource` adds to a docstring a code block that shows a first-order
  declaration as it is written in the source file.
- `addFOLNameInfo`, `addFOLDeclarationInfo`, `addFOLExpressionInfo`, and `addFOLBinderInfo` attach
  hover types, operator descriptions, binder locations, and reference entries to FOL syntax.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open PRAProver.Library.Tactic.Construction

open Lean hiding Term

open Lean.Elab Command

open PRAProver

open Core

structure FamilyInfo where
  name : Name
  arity : Nat
  indexArity : Nat
  /-- The names of the index parameters, in declaration order. -/
  indexNames : List Name := []
  deriving Inhabited

/-- The three kinds of symbols of a language. -/
inductive SymbolKind where
  | constant
  | function
  | relation
  deriving BEq, Inhabited, Repr

structure LanguageInfo where
  name : Name
  constants : Array Name := #[]
  functions : Array (Name × Nat) := #[]
  relations : Array (Name × Nat) := #[]
  constantFamilies : Array FamilyInfo := #[]
  functionFamilies : Array FamilyInfo := #[]
  relationFamilies : Array FamilyInfo := #[]
  deriving Inhabited

initialize languages : SimplePersistentEnvExtension LanguageInfo (Array LanguageInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

/-- Resolve a family and check the numbers of indices and object arguments. -/
def familyIndex (families : Array FamilyInfo) (name : Name) (indices arity : Nat) :
    CommandElabM Nat := do
  let some i := families.findIdx? (·.name == name) | throwError "unknown symbol family `{name}`"
  let family := families[i]!
  unless indices == family.indexArity do
    throwError "symbol family `{name}` expects {family.indexArity} indices, got {indices}"
  unless arity == family.arity do
    throwError "symbol family `{name}` expects {family.arity} term arguments, got {arity}"
  return i

def languageTerm (L : LanguageInfo) : Term := applyDefinition (L.name ++ `language)

/-- The name of the PRA definition that holds the number of `symbol`: `SetTheory.language.mem`
for the relation `mem` of `SetTheory`. The definitions of a language's symbols live under the
name of its numerical definition, where they cannot shadow a PRA function of the same name. -/
def LanguageInfo.symbolName (L : LanguageInfo) (symbol : Name) : Name :=
  L.name ++ `language ++ symbol

/-- The library function that computes the number of a family member. -/
def SymbolKind.memberFunction : SymbolKind → Name
  | .constant => `FOL.Language.constantFamilyMember
  | .function => `FOL.Language.functionFamilyMember
  | .relation => `FOL.Language.relationFamilyMember

/-- The name of ordinary symbol `i` of the given kind. -/
def LanguageInfo.symbol? (L : LanguageInfo) (kind : SymbolKind) (i : Nat) : Option Name :=
  match kind with
  | .constant => L.constants[i]?
  | .function => L.functions[i]?.map (·.1)
  | .relation => L.relations[i]?.map (·.1)

def LanguageInfo.families (L : LanguageInfo) : SymbolKind → Array FamilyInfo
  | .constant => L.constantFamilies
  | .function => L.functionFamilies
  | .relation => L.relationFamilies

/-- Whether the language declares `name` as a constant, a function, or a family of either. In
first-order syntax over the language, such a name denotes the symbol. -/
def LanguageInfo.hasTermSymbol (L : LanguageInfo) (name : Name) : Bool :=
  L.constants.contains name || L.functions.any (·.1 == name) ||
    L.constantFamilies.any (·.name == name) || L.functionFamilies.any (·.name == name)

/-- Whether the language declares `name` as a relation or a relation family. -/
def LanguageInfo.hasRelationSymbol (L : LanguageInfo) (name : Name) : Bool :=
  L.relations.any (·.1 == name) || L.relationFamilies.any (·.name == name)

/-- The number of ordinary symbol `i`, written as the PRA definition that `fol_language`
creates for the symbol: `SetTheory.language.mem` for the relation `mem` of `SetTheory`. -/
def LanguageInfo.symbolTerm (L : LanguageInfo) (kind : SymbolKind) (i : Nat) : Term :=
  match L.symbol? kind i with
  | some name => .definition (L.symbolName name) []
  | none => numeral i

/-- Split a tuple of `n` components that is written with `pair`. -/
private def tupleParts? : Nat → Term → Option (List Term)
  | 0, _ => some []
  | 1, t => some [t]
  | n + 2, t =>
    match getAppFnArgs t with
    | (.definition `pair [], [a, rest]) => (tupleParts? (n + 1) rest).map (a :: ·)
    | _ => none

/-- The number of member `member` of family `i`, written as an application of the PRA
definition that `fol_language` creates for the family: `PRA.language.eval e`. A family with several
indices takes them as separate arguments; when the packed member is not written with `pair`,
the library function is applied to it directly. -/
def LanguageInfo.memberTerm (L : LanguageInfo) (kind : SymbolKind) (i : Nat) (member : Term) :
    Term :=
  let direct := applyDefinition kind.memberFunction [languageTerm L, numeral i, member]
  match (L.families kind)[i]? with
  | some family =>
    match tupleParts? family.indexArity member with
    | some indices => .definition (L.symbolName family.name) indices
    | none => direct
  | none => direct

/-- Replace a reference to a symbol's definition by the number it stands for: the literal number
of an ordinary symbol, or the library function applied to the family number and the packed
indices. Other terms are returned unchanged. -/
def LanguageInfo.openSymbol? (L : LanguageInfo) (t : Term) : Option Term := do
  let .definition name indices := t | none
  guard (name.getPrefix == L.name ++ `language && !name.isAnonymous)
  let symbol := name.componentsRev.head!
  let symbol := Name.mkSimple symbol.toString
  for kind in [SymbolKind.constant, .function, .relation] do
    if indices.isEmpty then
      let names : Array Name := match kind with
        | .constant => L.constants
        | .function => L.functions.map (·.1)
        | .relation => L.relations.map (·.1)
      if let some i := names.idxOf? symbol then return numeral i
    if let some i := (L.families kind).findIdx? (·.name == symbol) then
      if (L.families kind)[i]!.indexArity == indices.length then
        return applyDefinition kind.memberFunction [languageTerm L, numeral i, tupleCode indices]
  none

/-- The theorems that `fol_language` proves about a symbol or family live next to the
language, named `isConstant_c`, `isFunction_f`, `isRelation_R`, and `f_arity`. -/
def LanguageInfo.symbolTheorem (L : LanguageInfo) (label : String) (symbol : Name)
    (tail : String := "") : Name :=
  L.name ++ Name.mkSimple (label ++ symbol.toString ++ tail)

/-- The source ranges of the tokens of `stx`, in order. Documentation comments are left out,
and where the parser kept several readings of the same text, the first one supplies the tokens.
Syntax that a macro produced has no source range and contributes nothing. -/
private partial def sourceTokens (stx : Syntax)
    (ranges : Array (String.Pos.Raw × String.Pos.Raw)) :
    Array (String.Pos.Raw × String.Pos.Raw) :=
  match stx with
  | .node _ kind args =>
    if kind == ``Lean.Parser.Command.docComment then ranges
    else if kind == choiceKind then sourceTokens args[0]! ranges
    else args.foldl (fun ranges arg => sourceTokens arg ranges) ranges
  | .atom (.original _ start _ stop) _ | .ident (.original _ start _ stop) .. =>
    ranges.push (start, stop)
  | _ => ranges

/-- The text of `stx` as written in the source file, from its first token to its last one, with
the line breaks of the source. A documentation comment at the start is left out. Each line after
the first loses the indentation of the first line, so a declaration that is indented in the
source starts at the left margin. -/
private def sourceText (stx : Syntax) : CommandElabM String := do
  let ranges := sourceTokens stx #[]
  let (some (start, _), some (_, stop)) := (ranges[0]?, ranges.back?) | return ""
  let fileMap ← getFileMap
  let indentation := (fileMap.toPosition start).column
  let first :: rest := (String.Pos.Raw.extract fileMap.source start stop).splitOn "\n"
    | return ""
  let rest := rest.map fun line =>
    (line.drop (min indentation (line.toList.takeWhile (· == ' ')).length)).trimAsciiEnd.toString
  return "\n".intercalate (first.trimAsciiEnd.toString :: rest)

/-- `text` as a Markdown code block marked as Lean code. The block is delimited by at least
three backticks, and by one more than the longest run of backticks in `text`, so the text
cannot end it early. -/
private def codeBlock (text : String) : String :=
  let (longest, _) := text.foldl (init := (0, 0)) fun (longest, run) c =>
    if c == '`' then (max longest (run + 1), run + 1) else (longest, 0)
  let fence := String.ofList (List.replicate (max 3 (longest + 1)) '`')
  fence ++ "lean\n" ++ text ++ "\n" ++ fence

/-- The docstring of the first-order declaration `name`: `doc?`, then the sentence
"The first-order syntax of `name` is:" in italics, then a code block that shows the declaration
`stx` as it is written in the source file. A reader of the generated PRA definition can compare
its numerical code with this text. Without `doc?`, the sentence and the code block are the
entire docstring. A declaration that a macro produced has no source text, and `doc?` is returned
unchanged. -/
def documentationWithSource (doc? : Option String) (name : Name) (stx : Syntax) :
    CommandElabM (Option String) := do
  let text ← sourceText stx
  if text.isEmpty then return doc?
  let source := s!"*The first-order syntax of `{name}` is:*\n\n{codeBlock text}"
  return some <| match doc? with
    | some doc => doc.trimAsciiEnd.toString ++ "\n\n" ++ source
    | none => source

def findLanguage (name : Name) : CommandElabM LanguageInfo := do
  let name := name.eraseMacroScopes
  let resolved ← Surface.resolveDeclaration? (Surface.CoreEnvironment.getState (← getEnv))
    (name ++ `language)
  let entries := languages.getState (← getEnv)
  match entries.find? (fun L => resolved.any (·.name == L.name ++ `language)) with
  | some L => pure L
  | none => throwError "unknown first-order language `{name}`"

private initialize folNotationSource : EnvExtension Syntax ← registerEnvExtension (pure .missing)

/-- Show the generated name's hover on the operator as written. -/
def withFOLNotationSource (stx : Syntax) (action : CommandElabM α) : CommandElabM α := do
  unless ← Surface.editorInfoEnabled do return ← action
  let #[symbol] := stx.getArgs.filter fun arg =>
    arg.isAtom && (arg.getRange? (canonicalOnly := true)).isSome | return ← action
  let previous := folNotationSource.getState (← getEnv)
  modifyEnv (folNotationSource.setState · symbol)
  try action
  finally modifyEnv (folNotationSource.setState · previous)

/-- Attach hover text, docstring, and reference metadata from generated PRA declaration `name`. -/
def addFOLNameInfo (stx : Syntax) (name : Name) (text : String) (isBinder := false) :
    CommandElabM Unit := do
  unless (← getInfoState).enabled do return
  let env ← getEnv
  let metadata := ((Surface.declarationMetadata.getState env).find? name).getD {}
  let stx := if (stx.getRange? (canonicalOnly := true)).isSome then stx
    else folNotationSource.getState env
  let hover := Surface.addSourceInfo stx text metadata.location? (metadata.doc?.getD "")
  if let some target := metadata.location? then
    Surface.withDeclarationReference stx name target isBinder hover
  else hover

/-- Attach the checked PRA signature of FOL-generated declaration `name` to `stx`. -/
def addFOLDeclarationInfo (stx : Syntax) (name : Name) (isBinder := false) :
    CommandElabM Unit := do
  unless (← getInfoState).enabled do return
  if let some decl := (Surface.CoreEnvironment.getState (← getEnv)).lookup name then
    Surface.addDeclarationInfo stx decl isBinder

/-- Attach hover and definition info for language `L` at `stx`. -/
def LanguageInfo.addSourceInfo (L : LanguageInfo) (stx : Syntax) : CommandElabM Unit :=
  addFOLNameInfo stx (L.name ++ `language) s!"{L.name} : first-order language"

/-- Attach hover and definition info for symbol `name` of `L` at `stx`. -/
def LanguageInfo.addSymbolInfo (L : LanguageInfo) (stx : Syntax) (name : Name)
    (kind : SymbolKind) (arity : Nat) (isBinder := false) : CommandElabM Unit := do
  let label := match kind with
    | .constant => "constant"
    | .function => s!"function of {arity}"
    | .relation => s!"relation of {arity}"
  addFOLNameInfo stx (L.symbolName name) s!"{name} : {label} in {L.name}" isBinder

/-- Source binders in the FOL expression currently being elaborated. -/
initialize folSourceBinders : EnvExtension (List (Syntax × String)) ←
  registerEnvExtension (pure [])

/-- Record the expected FOL syntax kind and in-scope binders for term goals, and attach hover
descriptions to written operator tokens. -/
def addFOLExpressionInfo (stx : Syntax) (kind : String) : CommandElabM Unit := do
  unless ← Surface.editorInfoEnabled do return
  unless (stx.getRange? (canonicalOnly := true)).isSome do return
  let binders := folSourceBinders.getState (← getEnv)
  let render := fun _ => do
    let type := fun text => mkApp (mkConst ``Surface.goalType) (mkStrLit text)
    let mut ctx := LocalContext.empty
    for ((ref, label), i) in binders.reverse.zipIdx do
      if ref.isIdent then
        ctx := ctx.mkLocalDecl ⟨Name.num `_folSource i⟩ ref.getId.eraseMacroScopes (type label)
    pure (ctx, type kind)
  pushInfoLeaf (.ofCustomInfo { stx, value := Dynamic.mk (Surface.ExpressionGoal.render render) })
  for arg in stx.getArgs do
    let .atom (.original ..) token := arg | continue
    let doc := match token with
      | "∀" => "Universal quantifier."
      | "∃" => "Existential quantifier."
      | "∧" => "Conjunction."
      | "∨" => "Disjunction."
      | "→" => "Implication."
      | "↔" => "Equivalence."
      | "¬" => "Negation."
      | "⊥" => "Falsity."
      | "=" => "Equality."
      | "≠" => "Inequality."
      | "$" => "PRA code splice."
      | "#" => "Zero-based free variable index."
      | _ => ""
    unless doc.isEmpty do Surface.addSourceInfo arg kind none doc

/-- Run `action` with `binders` added to the in-scope FOL source binders. -/
def withFOLSourceBinders (binders : List (Syntax × String)) (action : CommandElabM α) :
    CommandElabM α := do
  unless ← Surface.editorInfoEnabled do return ← action
  let previous := folSourceBinders.getState (← getEnv)
  modifyEnv (folSourceBinders.setState · (binders ++ previous))
  try action
  finally modifyEnv (folSourceBinders.setState · previous)

/-- Attach hover info to a FOL variable or parameter and link it to its binder in scope. -/
def addFOLBinderInfo (stx : Syntax) (kind : String) (declaration := false) : CommandElabM Unit := do
  unless ← Surface.editorInfoEnabled do return
  let name := stx.getId.eraseMacroScopes
  let binder := (folSourceBinders.getState (← getEnv)).find? (fun (ref, _) =>
    ref.getId.eraseMacroScopes == name)
  let target ← Surface.sourceLocation (if declaration then stx else
    binder.map (·.1) |>.getD .missing)
  let type := (if declaration then none else binder.map (·.2)).getD kind
  Surface.addSourceInfo stx s!"{name} : {type}" target (localBinder := true)

/-- A proof that family number `i` of the given kind is below the number of such families of
the language, from the count theorem that `fol_language` proves. -/
def LanguageInfo.familyBound (L : LanguageInfo) (kind : SymbolKind) (i : Nat) : Proof :=
  let (countName, countTheorem) := match kind with
    | .constant => (`FOL.Language.constantFamilyCount, `constantFamilyCount_language)
    | .function => (`FOL.Language.functionFamilyCount, `functionFamilyCount_language)
    | .relation => (`FOL.Language.relationFamilyCount, `relationFamilyCount_language)
  let count := applyDefinition countName [languageTerm L]
  let size := numeral (L.families kind).size
  let motive := Predicate.lam `n (.app (.app (.definition `LT [] []) (numeral i)) (.bvar 0))
  let transport := Proof.forallElim (Proof.forallElim (.eqSubst motive) size) count
  .impElim (.impElim transport (mkEqSymm count size (applyTheorem (L.name ++ countTheorem))))
    (.forallElim .eqRefl .zero)

/-- The language whose numerical definition is `L`. -/
def languageOfTerm? (L : Term) : CommandElabM (Option LanguageInfo) := do
  let .definition name [] := L | return none
  return (languages.getState (← getEnv)).find? (·.name ++ `language == name)

/-- `LanguageInfo.symbolTerm` for the language whose numerical definition is `L`. -/
def symbolTerm (L : Term) (kind : SymbolKind) (i : Nat) : CommandElabM Term := do
  return ((← languageOfTerm? L).map (·.symbolTerm kind i)).getD (numeral i)

/-- `LanguageInfo.memberTerm` for the language whose numerical definition is `L`. -/
def memberTerm (L : Term) (kind : SymbolKind) (i : Nat) (member : Term) : CommandElabM Term := do
  return ((← languageOfTerm? L).map (·.memberTerm kind i member)).getD
    (applyDefinition kind.memberFunction [L, numeral i, member])

/-- Replace a reference to the definition of a symbol of any declared language by its number. -/
def openSymbol (t : Term) : CommandElabM Term := do
  let .definition .. := t | return t
  return ((languages.getState (← getEnv)).findSome? (·.openSymbol? t)).getD t

end PRAProver.Library.FOL.DSL
