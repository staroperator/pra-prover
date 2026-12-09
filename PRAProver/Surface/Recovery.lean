module

public meta import Lean

/-!
# Recovery of empty PRA expression slots

`recoverPraExpr` and `recoverTacticArgument` insert a `recoveredHole` node when an expected
expression or closing token is missing, so the elaborator can still show goals and completions at
the cursor. Importing this module registers the parser aliases before `PRAProver.Surface.Syntax`
uses them.
-/

public meta section

namespace PRAProver.Surface

private partial def whitespaceStart (c : Lean.Parser.ParserContext)
    (pos : String.Pos.Raw) : String.Pos.Raw :=
  if pos.byteIdx == 0 then pos else
    let previous := c.prev pos
    if (c.get previous).isWhitespace then whitespaceStart c previous else pos

private partial def firstLineEnd (c : Lean.Parser.ParserContext)
    (pos stop : String.Pos.Raw) : String.Pos.Raw :=
  if stop <= pos || c.get pos == '\n' || c.get pos == '\r' then pos
  else firstLineEnd c (c.next pos) stop

private def recoverExpr (p : Lean.Parser.Parser) (sameLine : Bool) : Lean.Parser.Parser := {
  info := p.info
  fn := fun c s =>
    let result := p.fn c s
    if result.hasError && result.pos == s.pos then
      let start := whitespaceStart c s.pos
      let info := if sameLine then
        let stop := firstLineEnd c start s.pos
        -- The tactic separator checks this trailing text for a line break.
        Lean.SourceInfo.original (c.mkEmptySubstringAt start) start (c.substring stop s.pos) stop
      else Lean.SourceInfo.synthetic start s.pos true
      s.pushSyntax (.node info `PRAProver.Surface.recoveredHole #[])
    else result }

/-- Insert `recoveredHole` when `p` fails without consuming input. -/
def recoverPraExpr (p : Lean.Parser.Parser) : Lean.Parser.Parser :=
  recoverExpr p false

/-- Recover a missing tactic argument on the tactic's line so the next tactic stays separate. -/
def recoverTacticArgument (p : Lean.Parser.Parser) : Lean.Parser.Parser :=
  recoverExpr p true

/-- Pass formatting through to `p`. -/
@[combinator_formatter recoverPraExpr] def recoverPraExpr.formatter
    (p : Lean.PrettyPrinter.Formatter) : Lean.PrettyPrinter.Formatter := p

/-- Pass parenthesization through to `p`. -/
@[combinator_parenthesizer recoverPraExpr] def recoverPraExpr.parenthesizer
    (p : Lean.PrettyPrinter.Parenthesizer) : Lean.PrettyPrinter.Parenthesizer := p

@[combinator_formatter recoverTacticArgument] def recoverTacticArgument.formatter
    (p : Lean.PrettyPrinter.Formatter) : Lean.PrettyPrinter.Formatter := p

@[combinator_parenthesizer recoverTacticArgument] def recoverTacticArgument.parenthesizer
    (p : Lean.PrettyPrinter.Parenthesizer) : Lean.PrettyPrinter.Parenthesizer := p

initialize
  register_parser_alias "recoverPraExpr" recoverPraExpr { stackSz? := some 1 }
  register_parser_alias "recoverTacticArgument" recoverTacticArgument { stackSz? := some 1 }

end PRAProver.Surface
