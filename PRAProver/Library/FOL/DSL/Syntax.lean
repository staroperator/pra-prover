module

public meta import PRAProver.Library.FOL.DSL.Declaration
public meta import PRAProver.Library.Tactic.Logic

/-!
# Syntax for first-order declarations and proofs

Language and theory commands live inside the ordinary PRA command scope. Formula quotations have
their own binder and symbol syntax. These parsers only provide frontend input; elaboration emits
ordinary numerical PRA definitions and proofs.

First-order application binds tighter than PRA application. `D(t₁, …, tₖ)` fills the term slots
of `D`; the parentheses follow the name without a space. `(D a₁ … aₘ)` applies `D` to its PRA
parameters, and `(D a₁ … aₘ)(t₁, …, tₖ)` then fills its slots. A member of a symbol family is
written the same way: `(f k)(t₁, …, tₙ)` applies member `k` of the family `f`, and `(d k)` is
member `k` of a constant family. Spaces never apply a first-order value to a term.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean Parser

open PRAProver.Surface
open PRAProver.Library.Tactic

/-! The words `constant`, `function`, and `relation` stay ordinary identifiers outside a symbol
declaration: the category reads a leading identifier as a keyword of its own rules, and the
family forms match the word after the colon without reserving it. -/
declare_syntax_cat folSymbol (behavior := both)

syntax "constant " ident : folSymbol
syntax "function " ident " of " num : folSymbol
syntax "relation " ident " of " num : folSymbol
syntax folFamilyIndex := "(" ident+ " : " &"Nat" ")"
syntax ident folFamilyIndex+ " : " &"constant" : folSymbol
syntax ident folFamilyIndex+ " : " &"function " "of " num : folSymbol
syntax ident folFamilyIndex+ " : " &"relation " "of " num : folSymbol
syntax folSymbolSeq := sepBy1IndentSemicolon(folSymbol)
syntax (name := languageDecl) "fol_language " ident " where" ppIndent(colGt folSymbolSeq) : praDecl

declare_syntax_cat folTerm (behavior := both)
declare_syntax_cat folFormula
declare_syntax_cat folArg

syntax:max ident : folTerm
/-- A free object variable by its zero-based position outside the surrounding binders. -/
syntax:max (name := freeIndex) "#" noWs num : folTerm
syntax:max (name := termSplice) (priority := high) "$" "{" praExpr "}" : folTerm
syntax:max (priority := high) "(" folTerm ")" : folTerm
syntax:max (priority := high) ident noWs "(" folTerm,* ")" : folTerm
syntax:max (name := termApplication) "(" ident (ppSpace folArg)+ ")" : folTerm
syntax:max (name := termApplicationSlots)
  "(" ident (ppSpace folArg)+ ")" noWs "(" folTerm,* ")" : folTerm

/-! A term in a formula position: a term actual of a parameter, or a term argument of the
application form. The second production admits a term of any precedence inside parentheses;
the first keeps an argument of the application form atomic. -/
syntax:max (name := formulaTerm) (priority := low) folTerm:max : folFormula
syntax:lead (name := formulaTermWide) (priority := 1) folTerm : folFormula
syntax:max "⊥" : folFormula
syntax:max "⊤" : folFormula
syntax:max (name := formulaSplice) (priority := high) "$" "{" praExpr "}" : folFormula
syntax:max (name := formulaSpliceApplication) (priority := high)
  "$" "{" praExpr "}" noWs "(" folTerm,* ")" : folFormula
syntax:max ident : folFormula
syntax:max (priority := high) "(" folFormula ")" : folFormula
syntax:max (priority := high) ident noWs "(" folTerm,* ")" : folFormula
syntax:max (name := formulaApplication) "(" ident (ppSpace folArg)+ ")" : folFormula
syntax:max (name := formulaApplicationSlots)
  "(" ident (ppSpace folArg)+ ")" noWs "(" folTerm,* ")" : folFormula
/-! The application form without slots may drop its parentheses where the position accepts a
formula or term of any precedence, as in `isTotal p ∧ q` or `x + num n`. Inside an argument
list each argument is atomic, so there the form keeps its parentheses. The arguments must
start to the right of the head's column, so a declaration on the next line is not read as an
argument. These two productions have low priority, so any other notation that reads the same
text wins: `succ(x)` applies the symbol, and `x + y` is the sum notation of arithmetic. In
parentheses, `(D a)` reads as this form and expands to the application form. -/
syntax:lead (name := formulaApplied) (priority := low)
  withPosition(ident ppIndent((ppSpace colGt folArg)+)) : folFormula
syntax:lead (name := termApplied) (priority := low)
  withPosition(ident ppIndent((ppSpace colGt folArg)+)) : folTerm
/-- The parenthesized application form with the same head and arguments. The node is built
directly: in parentheses the text would parse again as this form. -/
private def parenthesizedApplication (kind : SyntaxNodeKind) (head : Syntax) (args : Syntax) :
    Syntax :=
  mkNode kind #[mkAtom "(", head, args, mkAtom ")"]
macro_rules
  | `(folFormula| $n:ident $args:folArg*) =>
    pure (parenthesizedApplication ``formulaApplication n (mkNullNode args))
macro_rules
  | `(folTerm| $n:ident $args:folArg*) =>
    pure (parenthesizedApplication ``termApplication n (mkNullNode args))
syntax:50 folTerm " = " folTerm : folFormula
syntax:50 folTerm " ≠ " folTerm : folFormula
syntax:40 "¬ " folFormula:40 : folFormula
syntax:35 folFormula:36 " ∧ " folFormula:35 : folFormula
syntax:30 folFormula:31 " ∨ " folFormula:30 : folFormula
syntax:25 folFormula:26 " → " folFormula:25 : folFormula
syntax:20 folFormula:21 " ↔ " folFormula:21 : folFormula
syntax:lead "∀ " ident+ ", " folFormula : folFormula
syntax:lead "∃ " ident+ ", " folFormula : folFormula

/-! An argument of the application form `(D a₁ … aₘ)` is parsed as an atomic first-order
formula, as an atomic first-order term, and as an atomic PRA expression. The parser keeps every
reading that accepts the text in a `choice` node, and the reader selects one by the declared
kind of the parameter the argument fills: the term reading for a term parameter, the formula
reading for a formula parameter, and the PRA reading for a PRA parameter. So `(a * k)` is a
product term where a term is expected and the PRA product where a number is expected. A lambda
`(fun x y => A)` supplies a formula or term with explicit arguments, and a named argument
`(x := a)` fills an implicit parameter. -/
syntax:max (name := formulaArg) folFormula:max : folArg
syntax:max (name := termArg) folTerm:max : folArg
syntax:max (name := praArg) praExpr:max : folArg
syntax:max (name := lambdaArg) "(" "fun " ident+ " => " folFormula ")" : folArg
syntax:max (name := namedArg) atomic("(" ident " := ") folArg ")" : folArg

declare_syntax_cat folAxiom

syntax:max (name := termParameterType) (priority := high) &"term" (" of " num)? : praExpr
syntax:max (name := formulaParameterType) (priority := high) &"formula" (" of " num)? : praExpr
syntax (Lean.Parser.Command.docComment)? "axiom " ident (ppSpace praParam)*
  (" assuming " praExpr)? " := " folFormula : folAxiom
syntax folAxiomSeq := sepBy1IndentSemicolon(folAxiom)
syntax (name := subtheoryDecl) "register_fol_subtheory " ident : praDecl
syntax (name := theoryDecl) "fol_theory " ident " over " ident
  (" extends " ident)? " where" ppIndent(colGt folAxiomSeq) : praDecl
syntax (name := termQuote) "fol_term" "[" ident " | " folTerm "]" : praExpr
syntax (name := formulaQuote) "fol_formula" "[" ident " | " folFormula "]" : praExpr
syntax folTheoryRef := ident (" + " ident)*
syntax:20 (name := provableQuote) atomic(folTheoryRef " ⊢ ") folFormula : praExpr
syntax:20 (name := openProvableQuote) atomic(folTheoryRef " ⊢ ") &"free " ident+ " | "
  folFormula : praExpr
declare_syntax_cat folDefInput

syntax ident (" of " num)? : folDefInput
syntax (name := termDefinition) "fol_def " ident " over " ident (ppSpace praParam)*
  " : " (atomic(folDefInput " → "))* &"term" (" of " num)? " := " ("fun " ident+ " => ")?
  folTerm : praDecl
syntax (name := formulaDefinition) "fol_def " ident " over " ident (ppSpace praParam)*
  " : " (atomic(folDefInput " → "))* &"formula" (" of " num)? " := " ("fun " ident+ " => ")?
  folFormula : praDecl
syntax (name := folTheorem) "fol_theorem " ident (ppSpace praParam)* " : "
  atomic(folTheoryRef " ⊢ ") folFormula " := " praExpr : praDecl
syntax (name := openFolTheorem) "fol_theorem " ident (ppSpace praParam)* " : "
  atomic(folTheoryRef " ⊢ ") &"free " ident+ " | " folFormula " := " praExpr : praDecl

/-! A proof term states one formula and is built from the left.

- An atom is a name of an assumption, an axiom, or a PRA proof; a hole `?_` or `?name`; a splice
  `${e}` of a PRA proof expression; or an application `thm a₁ … aₘ` of a theorem to its PRA
  arguments. The arguments follow after spaces. An application that takes a group is written in
  parentheses.
- `p(t₁, …, tₙ)` supplies object terms for the leading universal quantifiers of `p`. The
  parenthesis follows `p` without a space. An item `_` stands for a term that is found from
  the proofs supplied in brackets and from the statement that the position expects. A last item
  `..` stands for `_` at every remaining leading quantifier.
- `p[q₁, …, qₙ]` supplies proofs of the leading premises of `p`. The bracket follows `p` without
  a space.
- A rule with the name of a PRA proof rule takes its proof in brackets and never its formulas:
  `and_left[p]` and `and_right[p]` are the two sides of the conjunction that `p` proves, and
  the two directions of an equivalence; `eq_symm[p]` is `b = a` for a proof `p` of `a = b`;
  `or_left[p]` and `or_right[p]` prove a disjunction from a proof of one side; `false_elim[p]`
  proves any statement from a proof `p` of `⊥`; and `rfl` proves `t = t`. The last four prove
  the statement that their position expects, like an introduction.
- `⟨a₁, …, aₙ⟩` proves a conjunction or an existential statement. Each item is a proof where
  the statement is a conjunction and a term where it is existential, so an item is parsed both
  ways and the statement selects the reading.

Groups apply from left to right, each to the statement that the groups before it leave. -/
declare_syntax_cat folProof
declare_syntax_cat folItem
declare_syntax_cat folTermItem

syntax:max (name := nameProof) ident : folProof
syntax:max (name := folProofHole) "?" (ident <|> "_") : folProof
syntax:max (name := spliceProof) "$" "{" praExpr "}" : folProof
syntax:max (name := groupedProof) "(" folProof ")" : folProof
syntax:max (name := tupleProof) "⟨" folItem ", " folItem,+ "⟩" : folProof
syntax (name := givenTerm) folTerm : folTermItem
syntax (name := unknownTerm) "_" : folTermItem
syntax (name := remainingTerms) ".." : folTermItem
syntax:max (name := termsProof) folProof:max noWs "(" folTermItem,* ")" : folProof
syntax:max (name := premisesProof) folProof:max noWs "[" folProof,+ recoverTacticArgument("]") :
  folProof
syntax:lead (name := appliedProof) ident (colGt ws folArg)+ : folProof
syntax (name := proofItem) folProof : folItem
syntax (name := termItem) folTerm : folItem
/-- Introduce first-order variables and premises, with optional case patterns. -/
syntax (name := pintroTac) "pintro" (ppSpace colGt praCasesPattern:arg)+ : praTactic
/-- Apply a first-order proof whose conclusion matches the goal and turn its premises into
subgoals. -/
syntax (name := papplyTac) "papply " folProof : praTactic
/-- Close the first-order goal with a matching assumption. -/
syntax (name := passumptionTac) "passumption" : praTactic
/-- Split a first-order conjunction or equivalence into two goals. -/
syntax (name := pconstructorTac) "pconstructor" : praTactic
/-- Prove the left side of a first-order disjunction. -/
syntax (name := pleftTac) "pleft" : praTactic
/-- Prove the right side of a first-order disjunction. -/
syntax (name := prightTac) "pright" : praTactic
/-- Supply first-order existential witnesses. -/
syntax (name := pexistsTac) "pexists " folTerm,+ : praTactic
/-- Split a first-order proof or assumption using a case pattern. -/
syntax (name := pcasesTac) "pcases " folProof " with " praCasesPattern : praTactic
/-- Add a named first-order assumption, using the given proof or opening a subgoal. -/
syntax (name := phaveTac) "phave " ident " : " folFormula (" := " folProof)? : praTactic
/-- Add a named first-order assumption with its formula inferred from the proof. -/
syntax (name := phaveFromTac) "phave " ident " := " folProof : praTactic
/-- Prove `⊥` from contradictory assumptions, or reduce the goal to its double negation. -/
syntax (name := pcontradictionTac) "pcontradiction" : praTactic
/-- Replace the first-order goal with `⊥`. -/
syntax (name := pexfalsoTac) "pexfalso" : praTactic
/-- Close a first-order equality whose sides are the same term. -/
syntax (name := preflTac) "prefl" : praTactic
/-- Split a first-order equality goal through an intermediate term. -/
syntax (name := ptransTac) "ptrans " folTerm : praTactic
/-- Swap the sides of a first-order equality goal. -/
syntax (name := psymmTac) "psymm" : praTactic
/-- Reduce equality of two applications of the same symbol to equalities of their arguments. -/
syntax (name := pcongrTac) "pcongr" : praTactic
syntax folRewriteRule := ("← ")? folProof
/-- Rewrite a first-order goal or assumption using equations, equivalences, or definitions. -/
syntax (name := prwTac) "prw" (" [" folRewriteRule,* "]")? (" at " ident)? : praTactic
/-- Close the first-order goal with the given proof. -/
syntax (name := pexactTac) "pexact " recoverTacticArgument(colGt folProof) : praTactic
/-- Apply first-order induction, optionally using a specified induction theorem. -/
syntax (name := pinductionTac) "pinduction " (colGt ident)+
  (" using " ident (noWs "(" folTerm,* ")")?)? : praTactic

end PRAProver.Library.FOL.DSL
