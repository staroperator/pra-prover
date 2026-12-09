module

public meta import PRAProver.Library.FOL.DSL.Tactic.Context

/-!
# Display of provability statements

A statement `Sequent L T Γ C` of a declared theory is displayed as a sequent,

```
T;
h₁ : A₁
h₂ : A₂
⊢ C
```

with one assumption per line, the oldest first, and the formulas in FOL notation. Without
assumptions it is displayed as `T ⊢ C`, the form in which theorems are stated. This applies to
every goal, hypothesis, and message.

- `termSyntax` and `formulaSyntax` format a term or formula tree in FOL notation.
- `TermDisplay` lets a language module supply notation for its constants and functions.
- `displayProvable` and `displayProvableTree` are the plain and interactive display functions
  registered for `FOL.Provable` and `FOL.Sequent`.

The names of the assumptions are read from their name markers. An object variable is shown by
the local PRA name that stands for its code. A bound variable receives a fresh name, since a
formula code stores de Bruijn indices rather than binder names. The derived connectives `¬`,
`∧`, `∨`, `∃`, and `↔` are shown whenever a formula has their shape. A subformula or subterm
given by an opaque PRA expression is shown as a splice `${…}`. Named formula codes stay visible
even when their definitions have no substitution theorem. Rendering leaves the tactic goal
unchanged.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean Elab Command PRAProver.Core PRAProver.Surface
open PRAProver.Library.Tactic.Construction
open PRAProver.Library.Tactic (markName markedName? unmarked)

declare_syntax_cat folAssumption
syntax ident " : " folFormula : folAssumption
/-- A sequent as it is displayed. It is not accepted as input. -/
syntax:20 (name := sequentDisplay) atomic(folTheoryRef ";"
  ppDedent(ppLine (folAssumption ppLine)+ ppRealGroup("⊢ " folFormula))) : praExpr

private def spliceNode (kind : Name) (value : Syntax) (arguments : Option (Array Syntax)) :
    Syntax :=
  let base := #[mkAtom "$", mkAtom "{", value, mkAtom "}"]
  match arguments with
  | none => .node .none kind base
  | some args => .node .none kind
    (base ++ #[mkAtom "(", Syntax.mkSep args (mkAtom ","), mkAtom ")"])

private def parenthesizedTerm (level wanted : Nat) (t : TSyntax `folTerm) :
    CommandElabM (TSyntax `folTerm) :=
  if level < wanted then `(folTerm| ($t)) else pure t

/-- A language-specific term display receives a printer for its children. It returns syntax
with its precedence, or `none` to use the ordinary symbol application. -/
abbrev TermDisplay := LanguageInfo → (TermView → Nat → CommandElabM (TSyntax `folTerm)) →
  TermView → CommandElabM (Option (Nat × TSyntax `folTerm))

/-- `@[fol_term_display symbol]` registers notation for a constant or function named `symbol`.
The display function can inspect the language and arity before choosing a notation. -/
unsafe initialize termDisplayAttribute : KeyedDeclsAttribute TermDisplay ←
  KeyedDeclsAttribute.init {
    builtinName := `builtin_fol_term_display
    name := `fol_term_display
    descr := "display of a first-order term in a language's notation"
    valueTypeName := ``TermDisplay
    evalKey := fun _ stx => return (← Attribute.Builtin.getIdent stx).getId.eraseMacroScopes
  }

/-- An argument of the application form for a PRA value: a name or a numeral as it is, any
other expression as a braced splice. -/
private def argumentSyntax (value : TSyntax `praExpr) : CommandElabM (TSyntax `folArg) := do
  match value with
  | `(praExpr| $id:ident) => `(folArg| $(← `(folFormula| $id:ident)):folFormula)
  | `(praExpr| $n:num) => `(folArg| $n:num)
  | _ => `(folArg| $(← `(folFormula| ${$value:praExpr})):folFormula)

/-- Print a member of a symbol family in the application form: `(d k)` for a constant family
and `(f k)(t₁, …, tₙ)` for a function or relation family. -/
private def familySyntax (isFormula : Bool) (name : Name) (indices : Array (TSyntax `praExpr))
    (slots : Option (Array (TSyntax `folTerm))) : CommandElabM Syntax := do
  let actuals ← indices.mapM fun index => return (← argumentSyntax index).raw
  let application := #[mkAtom "(", mkIdent name, mkNullNode actuals, mkAtom ")"]
  let some slots := slots |
    return .node .none (if isFormula then ``formulaApplication else ``termApplication) application
  return .node .none (if isFormula then ``formulaApplicationSlots else ``termApplicationSlots)
    (application ++ #[mkAtom "(", Syntax.mkSep (slots.map (·.raw)) (mkAtom ","), mkAtom ")"])

private def parenthesizedFormula (level wanted : Nat) (a : TSyntax `folFormula) :
    CommandElabM (TSyntax `folFormula) :=
  if level < wanted then `(folFormula| ($a)) else pure a

private def freshDisplayName (stem : Name) (used : List Name) : Name := Id.run do
  let mut candidate := stem
  let mut i := 0
  while used.contains candidate do
    i := i + 1
    candidate := stem.appendAfter (toString i)
  return candidate

/-- Compute explicit substitutions and shifts when decoding a display. Ordinary PRA
applications inside a code keep their arguments, including local names for numerical bounds. -/
private def reduceDisplayCode (L : LanguageInfo) (value : Core.Term) : CommandElabM Core.Term := do
  let (.definition name _, _) := getAppFnArgs value | return value
  if (← opensDefinitions) || [`FOL.Formula.subst, `FOL.Formula.instantiate, `FOL.Formula.shift,
      `FOL.Formula.substWithDepth, `FOL.Formula.allN, `FOL.Term.subst, `FOL.Term.shift,
      `FOL.Formula.instantiateAt, `FOL.Term.instantiateAt].contains name then
    return (← (calculate value).run' {}).value
  if ← isRegisteredClosedTerm (languageTerm L) value then
    if let some r ← calculationRule value then return r.value
  return value

/-- A connective has no language argument of its own. Check its visible atoms before printing
a numerical argument as a formula of the surrounding language. -/
private partial def sameFormulaLanguage (language : Core.Term) (value : Core.Term) : Bool :=
  match getAppFnArgs value with
  | (.definition `FOL.Formula.equal _, [l, _, _])
  | (.definition `FOL.Formula.rel _, [l, _, _]) => l == language
  | (.definition `FOL.Formula.imp _, [a, b]) | (.definition `FOL.Formula.conj _, [a, b])
  | (.definition `FOL.Formula.disj _, [a, b]) =>
    sameFormulaLanguage language a && sameFormulaLanguage language b
  | (.definition `FOL.Formula.all _, [a]) | (.definition `FOL.Formula.ex _, [a])
  | (.definition `FOL.Formula.neg _, [a]) => sameFormulaLanguage language a
  | _ => true

mutual

/-- Render a term or formula argument in its own binders and the surrounding object scope. -/
private partial def syntaxParameterArgument (L : LanguageInfo) (names : Names)
    (rename : Name → Name) (used : List Name) (param : SyntaxParameter) (value : Core.Term)
    (outer : List TermView) : CommandElabM (TSyntax `folArg) := do
  -- Result slots are separate from the scope captured by the argument. Its own
  -- lambda parameters occupy the first positions, before those captures.
  let free := (List.range outer.length).map positionName
  let captures := free.zip outer
  let mut visible := used
  let mut binders := #[]
  for _ in [:param.arity] do
    let x := freshDisplayName `x visible
    visible := x :: visible
    binders := binders.push (mkIdent x)
  let bound := binders.toList.reverse.map (·.getId)
  let prec := if bound.isEmpty then 1024 else 0
  let body ← if param.isFormula then do
    let body ← readFormulaWith (reduceDisplayCode L) L bound free value
    formulaSyntax L names rename visible (body.substitute captures) prec
  else do
    let body ← readTermWith (reduceDisplayCode L) L bound free value
    let t ← termSyntax L names rename (body.substitute captures) prec visible
    pure (⟨mkNode ``formulaTerm #[t.raw]⟩ : TSyntax `folFormula)
  if binders.isEmpty then
    pure (⟨mkNode ``formulaArg #[body.raw]⟩ : TSyntax `folArg)
  else `(folArg| (fun $binders:ident* => $body:folFormula))

/-- Print a folded definition with its ordinary arguments after the name and its result slots
in a comma-separated list. Parenthesize the ordinary application before slots or where the
surrounding syntax requires an atomic argument. -/
private partial def namedDefinitionSyntax (L : LanguageInfo) (names : Names) (rename : Name → Name)
    (used : List Name) (isFormula : Bool)
    (value : Core.Term) (arguments : List TermView) (level : Nat) :
    CommandElabM (Option Syntax) := do
  let some (d, values) ← appliedDefinition? value | return none
  -- The view of a definition with places lists the terms that fill the places first, with
  -- the last place of the definition at the front.
  let count := d.resultArity
  unless d.language == L.name && d.isFormula == isFormula &&
      (d.builder || d.substitution.isSome) && arguments.length ≥ count do return none
  let hasSyntaxBody := d.syntaxParameters.any fun p => p.isFormula || p.arity > 0
  unless hasSyntaxBody do
    -- Simple applications have a numbered placeholder for each explicit term argument.
    unless arguments.length == count + d.termPositions.length &&
        d.termPositions.zipIdx.all (fun (pos, i) =>
          values[pos]? == some (applyDefinition `FOL.Term.var [languageTerm L, numeral i])) do
      return none
  let name := mkIdent (← relativeName d.name used)
  let outer := arguments.drop count
  let terms := if hasSyntaxBody then [] else d.termPositions.zip outer
  let slots ← (arguments.take count).reverse.toArray.mapM (termSyntax L names rename · 0 used)
  let mut actuals := #[]
  for ((binder, value), i) in (d.binders.toList.zip values).zipIdx do
    let param := (d.syntaxAt? i).filter fun p => hasSyntaxBody && !p.isNumeric
    let mut argument ← if let some p := param then
      syntaxParameterArgument L names rename used p value outer
    else if let some t := terms.lookup i then do
      let t ← termSyntax L names rename t 1024 used
      pure (⟨mkNode ``formulaArg #[mkNode ``formulaTerm #[t.raw]]⟩ : TSyntax `folArg)
    else argumentSyntax (← codeSyntax L names value)
    -- Built directly: in a quotation, `(x := a)` would also parse as a PRA named argument.
    if d.implicit.contains binder then
      argument := ⟨mkNode ``namedArg
        #[mkAtom "(", mkIdent binder, mkAtom ":=", argument, mkAtom ")"]⟩
    actuals := actuals.push argument.raw
  if actuals.isEmpty then
    if slots.isEmpty then
      if isFormula then return some (← `(folFormula| $name:ident)).raw
      return some (← `(folTerm| $name:ident)).raw
    if isFormula then return some (← `(folFormula| $name:ident($slots,*))).raw
    return some (← `(folTerm| $name:ident($slots,*))).raw
  if slots.isEmpty && level ≤ Parser.leadPrec then
    let kind := if isFormula then ``formulaApplied else ``termApplied
    return some (mkNode kind #[name.raw, mkNullNode actuals])
  let application := #[mkAtom "(", name.raw, mkNullNode actuals, mkAtom ")"]
  if slots.isEmpty then
    let kind := if isFormula then ``formulaApplication else ``termApplication
    return some (.node .none kind application)
  let kind := if isFormula then ``formulaApplicationSlots else ``termApplicationSlots
  return some (.node .none kind
    (application ++ #[mkAtom "(", Syntax.mkSep slots (mkAtom ","), mkAtom ")"]))

/-- Use the language's quotation for constructor code inside a PRA argument. Each quotation
has its own object scope. A free variable there is written by its position. -/
private partial def codeSyntax (L : LanguageInfo) (names : Names) (value : Core.Term) :
    CommandElabM (TSyntax `praExpr) := do
  let display (localNames : Names) (t : Core.Term) := do
    let (.definition head _, args) := getAppFnArgs t | return none
    let language := languageTerm L
    let isFormula ← match head, args with
      | `FOL.Formula.falsum, [] | `FOL.Formula.imp, [_, _] | `FOL.Formula.all, [_]
      | `FOL.Formula.neg, [_] | `FOL.Formula.ex, [_] | `FOL.Formula.conj, [_, _]
      | `FOL.Formula.disj, [_, _] => pure true
      | `FOL.Formula.equal, [l, _, _] | `FOL.Formula.rel, [l, _, _] =>
        if l != language then return none
        pure true
      | `FOL.Term.var, [l, _] | `FOL.Term.const, [l, _] | `FOL.Term.app, [l, _, _] =>
        if l != language then return none
        pure false
      | _, _ =>
        let some (d, _) ← appliedDefinition? t | return none
        unless d.language == L.name &&
            (!d.termPositions.isEmpty || d.syntaxParameters.any (!·.isNumeric)) do return none
        pure d.isFormula
    let count := freePositions (← closedDefinitions) t (visibleOnly := true)
    let free := (List.range count).map positionName
    let lang := mkIdent L.name
    if isFormula then
      unless sameFormulaLanguage language t do return none
      let a ← readFormulaWith (reduceDisplayCode L) L [] free t
      if let .code _ body terms := a then
        let some stx ← namedDefinitionSyntax L localNames id localNames.used true body terms 0
          | return none
        return some (← `(praExpr| fol_formula[$lang | $(⟨stx⟩):folFormula]))
      return some (← `(praExpr| fol_formula[$lang |
        $(← formulaSyntax L localNames id localNames.used a):folFormula]))
    let v ← readTermWith (reduceDisplayCode L) L [] free t
    if let .code .. := v then return none
    return some (← `(praExpr| fol_term[$lang | $(← termSyntax L localNames id v):folTerm]))
  -- Numerical arguments can contain partially constructed codes. Their PRA applications
  -- still have a display when the object constructor or its symbol cannot be decoded.
  let tryDisplay ns t := try display ns t catch e =>
    if e.isInterrupt then throw e else pure none
  return ⟨(← delabTermTree names value none (some tryDisplay)).stx⟩

/-- Print a term tree in FOL notation. `level` is the precedence the position requires. -/
partial def termSyntax (L : LanguageInfo) (names : Names) (rename : Name → Name)
    (t : TermView) (level : Nat := 0) (used : List Name := names.used) :
    CommandElabM (TSyntax `folTerm) := do
  let symbol : Option Name := match t with
    | .constant i => L.constants[i]?
    | .app i _ => L.functions[i]?.map (·.1)
    | _ => none
  if let some symbol := symbol then
    for display in termDisplayAttribute.getEntries (← getEnv) symbol do
      if let some (precedence, shown) ←
          display.value L (fun child level => termSyntax L names rename child level used) t then
        return ← parenthesizedTerm precedence level shown
  match t with
  | .var x =>
    let x := rename x
    if let .num `_folVariable i := x then
      return ← `(folTerm| #$(Syntax.mkNumLit (toString i)):num)
    `(folTerm| $(mkIdent x):ident)
  | .constant i => `(folTerm| $(mkIdent (L.constants[i]?.getD (Name.num `constant i))):ident)
  | .parameter _ _ => throwError "uninstantiated term parameter"
  | .app i args =>
    let name := (L.functions[i]?.map (·.1)).getD (Name.num `function i)
    let args ← args.toArray.mapM (termSyntax L names rename · 0 used)
    `(folTerm| $(mkIdent name):ident($args,*))
  | .indexedConst i k =>
    let some family := L.constantFamilies[i]? | throwError "invalid constant family number"
    let indices ← (← tupleEntries family.indexArity k).toArray.mapM (delabTerm names)
    return ⟨← familySyntax false family.name indices none⟩
  | .indexedApp i k args =>
    let some family := L.functionFamilies[i]? | throwError "invalid family number"
    let args ← args.toArray.mapM (termSyntax L names rename · 0 used)
    let indices ← (← tupleEntries family.indexArity k).toArray.mapM (delabTerm names)
    return ⟨← familySyntax false family.name indices (some args)⟩
  | .code _ value arguments => do
    if let some shown ← namedDefinitionSyntax L names rename used false value arguments level then
      return ⟨shown⟩
    return ⟨spliceNode ``termSplice (← codeSyntax L names value) none⟩

/-- Print a formula tree in FOL notation. `used` holds the variable names already visible, and
`level` is the precedence the position requires. -/
partial def formulaSyntax (L : LanguageInfo) (names : Names) (rename : Name → Name)
    (used : List Name) (a : FormulaView) (level : Nat := 0) :
    CommandElabM (TSyntax `folFormula) := do
  let term (t : TermView) := termSyntax L names rename t 0 used
  -- Adjacent quantifiers of one kind are shown with one quantifier symbol.
  let quantified (x : Name) (body : FormulaView) (existential : Bool) := do
    let mut x := x
    let mut body := body
    let mut used := used
    let mut renamed : List (Name × Name) := []
    let mut binders : Array Ident := #[]
    repeat
      let stem := if x.eraseMacroScopes.isAnonymous then `x else x.eraseMacroScopes
      let candidate := freshDisplayName stem used
      used := candidate :: used
      renamed := (x, candidate) :: renamed
      binders := binders.push (mkIdent candidate)
      match existential, body with
      | false, .all y b =>
        x := y
        body := b
      | true, .imp (.all y (.imp b .falsum)) .falsum =>
        x := y
        body := b
      | _, _ => break
    let pairs := renamed
    let inner ← formulaSyntax L names (fun n => (pairs.lookup n).getD (rename n)) used body
    let quantifier ← if existential then `(folFormula| ∃ $binders:ident*, $inner:folFormula)
      else `(folFormula| ∀ $binders:ident*, $inner:folFormula)
    parenthesizedFormula 1 level quantifier
  -- An equivalence is the conjunction of the two implications.
  if let .imp (.imp (.imp b c) (.imp (.imp c' b') .falsum)) .falsum := a then
    if b.equiv b' && c.equiv c' then
      let b ← formulaSyntax L names rename used b 21
      let c ← formulaSyntax L names rename used c 21
      return ← parenthesizedFormula 20 level (← `(folFormula| $b:folFormula ↔ $c:folFormula))
  match a with
  | .falsum => `(folFormula| ⊥)
  | .equal s t =>
    let s ← term s
    let t ← term t
    parenthesizedFormula 50 level (← `(folFormula| $s:folTerm = $t:folTerm))
  | .relation i args =>
    let name := (L.relations[i]?.map (·.1)).getD (Name.num `relation i)
    let args ← args.toArray.mapM term
    `(folFormula| $(mkIdent name):ident($args,*))
  | .indexedRelation i k args =>
    let some family := L.relationFamilies[i]? | throwError "invalid family number"
    let args ← args.toArray.mapM term
    let indices ← (← tupleEntries family.indexArity k).toArray.mapM (delabTerm names)
    return ⟨← familySyntax true family.name indices (some args)⟩
  | .parameter i args =>
    let args ← args.toArray.mapM term
    `(folFormula| $(mkIdent (Name.num `parameter i)):ident($args,*))
  | .imp (.all x (.imp body .falsum)) .falsum => quantified x body true
  | .imp (.imp b (.imp c .falsum)) .falsum =>
    let b ← formulaSyntax L names rename used b 36
    let c ← formulaSyntax L names rename used c 35
    parenthesizedFormula 35 level (← `(folFormula| $b:folFormula ∧ $c:folFormula))
  | .imp (.equal s t) .falsum =>
    let s ← term s
    let t ← term t
    parenthesizedFormula 50 level (← `(folFormula| $s:folTerm ≠ $t:folTerm))
  | .imp b .falsum =>
    let b ← formulaSyntax L names rename used b 40
    parenthesizedFormula 40 level (← `(folFormula| ¬ $b:folFormula))
  | .imp (.imp b .falsum) c =>
    let b ← formulaSyntax L names rename used b 31
    let c ← formulaSyntax L names rename used c 30
    parenthesizedFormula 30 level (← `(folFormula| $b:folFormula ∨ $c:folFormula))
  | .imp b c =>
    let b ← formulaSyntax L names rename used b 26
    let c ← formulaSyntax L names rename used c 25
    parenthesizedFormula 25 level (← `(folFormula| $b:folFormula → $c:folFormula))
  | .all x body => quantified x body false
  | .code _ value arguments =>
    if let some shown ← namedDefinitionSyntax L names rename used true value arguments level then
      return ⟨shown⟩
    -- For a formula with only result slots, skip the surrounding context after those slots.
    let (head, _) := getAppFnArgs value
    let known : Array DefinitionInfo := definitions.getState (← getEnv)
    let arguments : List TermView := match head with
      | .definition name _ =>
        match known.find? (·.name == name) with
        | some d =>
          if d.language == L.name && d.isFormula && d.resultArity > 0 then
            arguments.take d.resultArity
          else arguments
        | none => arguments
      | _ => arguments
    let value ← codeSyntax L names value
    let arguments ← arguments.reverse.toArray.mapM term
    return ⟨spliceNode (if arguments.isEmpty then ``formulaSplice else ``formulaSpliceApplication)
      value (if arguments.isEmpty then none else some (arguments.map (·.raw)))⟩

end

/-- The object variables that have a local name, as pairs of a variable position and the local
name whose value is the code of that variable. -/
def objectVariables (names : Names) : List (Nat × Name) :=
  names.termAliases.filterMap fun (name, value) =>
    match value with
    | .letE `_folBoundVariable value (.bvar 0) =>
      match getAppFnArgs value with
      | (.definition `FOL.Term.var [], [_, index]) => (numeralValue? index).map (·, name)
      | _ => none
    | _ => none

mutual

private partial def termTree (L : LanguageInfo) (t : TSyntax `folTerm) : DelabTree :=
  let children := match t with
    | `(folTerm| ($body:folTerm)) => #[termTree L body]
    | `(folTerm| $head:ident($args:folTerm,*)) =>
      let terms := args.getElems.map (termTree L)
      if L.hasTermSymbol head.getId then
        #[⟨head, .shown s!"function of {args.getElems.size}" `folTerm, #[]⟩] ++ terms
      else terms
    | `(folTerm| ${$p:praExpr}) => #[⟨p, .shown "Nat" `praExpr, #[]⟩]
    | _ => #[]
  ⟨t, .shown "term" `folTerm, children⟩

private partial def formulaTree (L : LanguageInfo) (a : TSyntax `folFormula) : DelabTree :=
  let children := match a with
    | `(folFormula| ($body:folFormula)) | `(folFormula| ¬ $body:folFormula) =>
      #[formulaTree L body]
    | `(folFormula| $a:folFormula → $b:folFormula)
    | `(folFormula| $a:folFormula ∧ $b:folFormula)
    | `(folFormula| $a:folFormula ∨ $b:folFormula)
    | `(folFormula| $a:folFormula ↔ $b:folFormula) => #[formulaTree L a, formulaTree L b]
    | `(folFormula| $a:folTerm = $b:folTerm) | `(folFormula| $a:folTerm ≠ $b:folTerm) =>
      #[termTree L a, termTree L b]
    | `(folFormula| ∀ $xs:ident*, $body:folFormula)
    | `(folFormula| ∃ $xs:ident*, $body:folFormula) =>
      xs.map (fun x => ⟨x, .shown "term" `folTerm, #[]⟩) |>.push (formulaTree L body)
    | `(folFormula| $head:ident($args:folTerm,*)) =>
      let terms := args.getElems.map (termTree L)
      if L.hasRelationSymbol head.getId then
        #[⟨head, .shown s!"relation of {args.getElems.size}" `folFormula, #[]⟩] ++ terms
      else terms
    | `(folFormula| ${$p:praExpr}($args:folTerm,*)) =>
      #[⟨p, .shown "Nat" `praExpr, #[]⟩] ++ args.getElems.map (termTree L)
    | `(folFormula| ${$p:praExpr}) => #[⟨p, .shown "Nat" `praExpr, #[]⟩]
    | _ => #[]
  ⟨a, .shown "formula" `folFormula, children⟩

end

private def displayProvability (names : Names) (predicate : Predicate) (interactive : Bool) :
    CommandElabM (Option DelabTree) := do
  let depth ← Surface.getMaxDepth
  let some (language, theory, conclusion, context) := provabilityParts? depth predicate |
    return none
  let some T ← theoryOfTest? language theory | return none
  let L := T.language
  let context := context.getD emptyList
  let (entries, tail) := listEntries context
  unless tail == emptyList do return none
  let variables := objectVariables names
  let codes := conclusion :: entries.map unmarked
  let codes ← codes.mapM (reduceDisplayCode L)
  let closed ← closedDefinitions
  let count := codes.foldl (fun n c => max n (freePositions closed c (visibleOnly := true)))
    (variables.foldl (fun n (i, _) => max n (i + 1)) 0)
  -- A position without a local name is shown as `#i`.
  let free := (List.range count).map fun i =>
    (variables.lookup i).getD (positionName i)
  let used := free ++ names.used
  let shown (c : Core.Term) : CommandElabM (TSyntax `folFormula) := do
    formulaSyntax L names id used (← readFormulaWith (reduceDisplayCode L) L [] free c)
  let goal ← shown codes.head!
  let mut added := #[]
  for axiomCode in T.addedAxioms do
    let `(praExpr| $ax:ident) ← delabTerm names axiomCode | return none
    let parameters := activeSyntaxParameters.getState (← getEnv)
    unless parameters.any (fun p => p.name == ax.getId && p.isFormula && p.arity == 0) ||
        (← findDefinition ax.getId).any (fun d => d.language == L.name && d.isFormula &&
          d.resultArity == 0) do return none
    added := added.push ax
  let theoryName ← `(folTheoryRef| $(mkIdent T.name):ident $[+ $added:ident]*)
  let mut children := if interactive then #[formulaTree L goal] else #[]
  if entries.isEmpty then
    let stx ← `(praExpr| $theoryName:folTheoryRef ⊢ $goal:folFormula)
    return some ⟨stx, .none, children⟩
  let mut assumptions : Array (TSyntax `folAssumption) := #[]
  for (entry, c) in (entries.zip codes.tail!).reverse do
    let name := ((markedName? entry).map (·.1)).getD `_
    let formula ← shown c
    let assumption ← `(folAssumption| $(mkIdent name):ident : $formula:folFormula)
    assumptions := assumptions.push assumption
    if interactive then
      children := children.push ⟨assumption, .shown "assumption" `folAssumption,
        #[formulaTree L formula]⟩
  let stx ← `(praExpr| $theoryName:folTheoryRef; $assumptions* ⊢ $goal:folFormula)
  return some ⟨stx, .none, children⟩

/-- Format a provability statement of a declared theory as a sequent in FOL notation. -/
@[pra_display FOL.Provable, pra_display FOL.Sequent]
def displayProvable : PredicateDisplay := fun names predicate => do
  return (← displayProvability names predicate false).map (fun tree => ⟨tree.stx⟩)

/-- Format a provability statement of a declared theory as an interactive sequent with subterm
hovers. -/
@[pra_display_tree FOL.Provable, pra_display_tree FOL.Sequent]
def displayProvableTree : PredicateDisplayTree := fun names predicate =>
  displayProvability names predicate true

end PRAProver.Library.FOL.DSL
