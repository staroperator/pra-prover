module

public meta import PRAProver.Library.FOL.DSL.Syntax

/-!
# Parentheses in first-order terms and formulas

The `linter.fol.redundantParens` check warns when a pair of parentheses around a first-order
operator, quantifier, or application `D a₁ … aₘ` can be removed. It reads binding powers from the
active grammar and checks all suggested edits together with one parse of the declaration.
-/

meta section

open Lean Elab Command Linter

/-- Warn about redundant grouping around first-order operators and quantifiers. -/
register_option linter.fol.redundantParens : Bool := {
  defValue := true
  descr := "warn about redundant parentheses in first-order terms and formulas"
}

namespace PRAProver.Library.FOL.DSL

private def isGroup (s : Syntax) : Bool :=
  s.isOfKind ``«folFormula(_)» || s.isOfKind ``«folTerm(_)»

/-- An application `D a₁ … aₘ` written without parentheses of its own. Its arguments are atomic,
so nothing after it can join it. -/
private def isApplication (s : Syntax) : Bool :=
  s.isOfKind ``formulaApplied || s.isOfKind ``termApplied

/-- Binding powers in the parser declaration that introduced an operator. A trailing parser
has a left operand in its own category. A relation starts a formula with two term operands. -/
private structure Operator where
  prec : Nat
  left : Option Nat
  right : Nat
  rightCat : Name

private def operator? (env : Environment) (s : Syntax) : Option Operator := do
  let infixOp := s.getNumArgs == 3 && s[1].isAtom && !s[0].isAtom
  let prefixOp := s.getNumArgs == 2 && s[0].isAtom
  let binder := s.getNumArgs == 4 && s[2].getAtomVal == ","
  guard (infixOp || prefixOp || binder)
  let some (.defnInfo decl) := env.find? s.getKind | none
  let (prec, left, body) ← do
    let_expr ParserDescr.trailingNode _ prec lhs body := decl.value
      | do
        let_expr ParserDescr.node _ prec body := decl.value | none
        pure (← prec.nat?, none, body)
    pure (← prec.nat?, some (← lhs.nat?), body)
  let_expr ParserDescr.binary _ _ rhs := body | none
  let_expr ParserDescr.cat cat right := rhs | none
  let cat ← cat.name?
  guard (cat == `folFormula || cat == `folTerm)
  return ⟨prec, left, ← right.nat?, cat⟩

/-- A quantifier at the right edge can absorb the next connective even when the outer operator
binds tightly, as in `(¬ ∀ x, P) ∧ Q`. Both binding powers matter: in `(∀ x, P ↔ Q) ↔ R`
the second biconditional cannot take the first biconditional as its left operand. -/
private partial def absorbs (env : Environment) (s : Syntax) (cat : Name) (next : Operator) :
    Bool := Id.run do
  let some op := operator? env s | return false
  unless op.rightCat == cat do return false
  let rhs := s.getArgs.back!
  let rhsPrec := (operator? env rhs).map (·.prec) |>.getD Parser.maxPrec
  return (op.right <= next.prec && next.left.any (· <= rhsPrec)) || absorbs env rhs cat next

/-- Visit outer groups first. When a group is dropped, its contents inherit both the minimum
precedence on the left and the next operator on the right. Keeping a group resets both. -/
private partial def collect (env : Environment) (s : Syntax) (minPrec : Nat)
    (next : Option Operator) (groups : Array Syntax) : Array Syntax := Id.run do
  if isGroup s then
    let mut inner := s[1]
    let mut parens := #[s]
    while isGroup inner do
      parens := parens.push inner
      inner := inner[1]
    if isApplication inner then
      -- An application needs its parentheses only where the position is atomic, such as an
      -- argument of another application.
      let redundant := if minPrec <= Parser.leadPrec then parens else parens.pop
      return collect env inner 0 none (groups ++ redundant)
    let some op := operator? env inner | return collect env inner 0 none groups
    let cat := if s.isOfKind ``«folFormula(_)» then `folFormula else `folTerm
    if minPrec <= op.prec && !next.any (absorbs env inner cat) then
      return collect env inner minPrec next (groups ++ parens)
    -- One pair supplies all the grouping this operand needs.
    return collect env inner 0 none (groups ++ parens.pop)
  if s.isOfKind choiceKind then return groups
  if let some op := operator? env s then
    let mut found := groups
    if let some left := op.left then
      found := collect env s[0] left (some op) found
    else if s.getNumArgs == 3 then
      found := collect env s[0] 0 none found
    let following := if op.left.isSome || s.getNumArgs != 3 then next else none
    return collect env s.getArgs.back! op.right following found
  let minChild := if s.isOfKind ``formulaArg || s.isOfKind ``termArg || s.isOfKind ``formulaTerm then
      Parser.maxPrec else 0
  let mut found := groups
  for child in s.getArgs do
    found := collect env child minChild none found
  return found

private def omitParens (source : Substring.Raw) (indent : String)
    (positions : Std.TreeSet String.Pos.Raw) : String := Id.run do
  let mut text := indent
  let mut start := source.startPos
  for pos in positions do
    text := text ++ String.Pos.Raw.extract source.str start pos
    start := pos.inc
  return text ++ String.Pos.Raw.extract source.str start source.stopPos

private def parseEntry (ctx : Parser.ParserModuleContext) (text : String) : Option Syntax := do
  let input := Parser.mkInputContext text "<first-order declaration>"
  let parser := Parser.andthenFn Parser.whitespace (Parser.withPosition
    (Parser.categoryParser `praDecl 0)).fn
  let state := parser.run input ctx (Parser.getTokenTable ctx.env) (Parser.mkParserState text)
  guard (state.allErrors.isEmpty && input.atEnd state.pos)
  return state.stxStack.back

private def checkParentheses : Linter where
  run command := do
    unless command.isOfKind ``PRAProver.Surface.praEntry do return
    unless getLinterValue linter.fol.redundantParens (← getLinterOptions) do return
    let entry := command[0]
    let env ← getEnv
    let groups := collect env entry 0 none #[]
    if groups.isEmpty then return
    let some source := entry.getSubstring? false false | return
    let column := ((← getFileMap).toPosition source.startPos).column
    let indent := String.ofList (List.replicate column ' ')
    let mut positions : Std.TreeSet String.Pos.Raw := {}
    for group in groups do
      let some left := group[0].getPos? | return
      let some right := group[2].getPos? | return
      positions := (positions.insert left).insert right
    let ctx : Parser.ParserModuleContext := {
      env, options := ← getOptions, currNamespace := ← getCurrNamespace,
      openDecls := ← getOpenDecls }
    -- Token boundaries, indentation, and overlapping grammars can also affect the parse.
    let some parsed := parseEntry ctx (omitParens source indent positions) | return
    let expected := entry.rewriteBottomUp fun s =>
      if isGroup s && s[0].getPos?.any positions.contains then s[1] else s
    if parsed == expected then
      for group in groups do
        logLint linter.fol.redundantParens group[0] "Remove these redundant parentheses."

initialize addLinter checkParentheses

end PRAProver.Library.FOL.DSL
