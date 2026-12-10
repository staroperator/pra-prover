module

public meta import PRAProver.Library.FOL.DSL.Display
public meta import PRAProver.Library.FOL.DSL.Proof.Logic

/-!
# Proof terms of the first-order tactics

A proof term names a proof and applies it to object terms and to proofs of its premises:
`thm(x, y)[hp, hq]`. `proofTerm` turns a proof term into a derivation step for the goal. Each
group adds steps to the object derivation, and the result is checked like any other step.

- `instantiated` supplies object terms for the leading universal quantifiers of a step.
- `proofTerm` reads an atom with `rule` and then applies the groups from left to right: a
  parenthesis group through `instantiated`, and each proof of a bracket group by modus ponens.
  The statement in front of a parenthesis group must start with a universal quantifier, and
  the statement in front of a bracket group with a premise. A definition at the head is opened
  when the group needs its body.
- `ruleStep` reads an atom that names a rule: `and_left[p]`, `and_right[p]`, `eq_symm[p]`,
  `or_left[p]`, `or_right[p]`, `false_elim[p]`, and `rfl`. The rules have the names of the PRA
  proof rules and take their proof in brackets. Their formulas are read from that proof or
  from the statement that the position expects.
- `unknownTerms` finds the terms that a parenthesis group leaves out with `_` or `..`, by
  matching the premises against the statements of the supplied proofs and the result against
  the statement that the position expects. `matchTerm` and `matchFormula` do the matching.
- `provedBy` reads a proof term for a known statement. An introduction `⟨a₁, …, aₙ⟩` needs that
  statement: an item is a term where the statement is existential and a proof where it is a
  conjunction, and a longer list associates to the right.
- `shownFormula` prints a formula for an error message, with the variable names of the goal.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean Elab Command PRAProver.Core
open PRAProver.Surface PRAProver.Surface.Tactic
open PRAProver.Library.Tactic.Construction
open TacticSupport

/-- The formula that a derivation step proves. -/
def stepFormula (step : DeriveM Nat) : TacticM FormulaView := do
  let (root, graph) ← step.run {}
  return graph.nodes[root]!.formula

private def formatFormula (names : Names) (g : ProofGoal) (a : FormulaView) :
    CommandElabM Format := do
  let variables := objectVariables names
  let rename (n : Name) : Name := match g.free.idxOf? n with
    | some i => (variables.lookup i).getD (Name.mkSimple s!"#{i}")
    | none => n
  let shown ← formulaSyntax g.theory.language names rename (g.free.map rename ++ names.used) a
  Surface.formatSyntax `folFormula shown

/-- A formula in the notation of the goal display. -/
def shownFormula (g : ProofGoal) (a : FormulaView) : TacticM MessageData :=
  return indentD (← formatFormula (← getGoal).names g a)

def isExistence : FormulaView → Bool
  | .ex _ _ => true
  | _ => false

def isConjunction : FormulaView → Bool
  | .conj _ _ => true
  | _ => false

def isDisjunction : FormulaView → Bool
  | .disj _ _ => true
  | _ => false

private def isQuantified : FormulaView → Bool
  | .all _ _ => true
  | _ => false

/-- A bracket supplies an implication premise or rules out the left disjunct. -/
private def bracketPremise? : FormulaView → Option (FormulaView × FormulaView)
  | .imp a b => some (a, b)
  | .disj a b => some (a.neg, b)
  | _ => none

private def isEquation : FormulaView → Bool
  | .equal _ _ => true
  | _ => false

/-- Instantiate the leading universal quantifiers of a derived formula with `terms`, each given
with its source for error messages. The statement in front of each term must start with a
universal quantifier, after opening the definition at its head when there is one.

The terms are first supplied one by one on a trial derivation, which opens the definitions in
front of each quantifier and reports a term that meets no quantifier. When the quantifiers stand
directly behind one another, that derivation is replaced by a shorter one: the terms are
collected in one substitution by `Sequent.subst_consSubst_of_all` and
`subst_consSubst_of_subst_all`, and the resulting formula is calculated once. When a definition
stands between two of the quantifiers, the trial derivation is the result. -/
def instantiated (g : ProofGoal) (initial : DeriveM Nat) (terms : List (Syntax × TermView)) :
    TacticM (DeriveM Nat) := do
  if terms.isEmpty then return initial
  let initial ← exposeStep g initial isQuantified
  -- Each step opens the definitions in front of the next quantifier before instantiating it.
  let mut stepwise := initial
  for (ref, t) in terms do
    let exposed ← exposeStep g stepwise isQuantified
    match ← stepFormula exposed with
    | .all _ _ => pure ()
    | .imp a b =>
      throwFinalAt ref m!"the statement at this term starts with the premise{← shownFormula g a}\n\
        Supply its proof in brackets before the term. The statement is\
        {← shownFormula g (.imp a b)}"
    | a =>
      throwFinalAt ref m!"no universal quantifier is left for this term. The statement is\
        {← shownFormula g a}"
    stepwise := do instantiate (← exposed) t
  let (root, graph) ← initial.run {}
  let mut body := graph.nodes[root]!.formula
  for (_, t) in terms do
    let .all x a := body | return stepwise
    body := a.replace x t
  let L := languageTerm g.theory.language
  let theory := g.theory.axiomTest
  let Γ := g.context.code
  let (formula, derived) ← derivedProof g graph root
  let mut code ← formula.encode L [] g.free
  let mut values : List Core.Term := []
  let mut proof := asSequent L theory Γ code derived
  for (_, t) in terms do
    let (.definition `FOL.Formula.all [], [A]) := getAppFnArgs code | return stepwise
    let value ← t.encode L [] g.free
    proof := if values.isEmpty then
        applyTheorem `FOL.Sequent.subst_consSubst_of_all [Γ, A, value] [L, theory] [proof]
      else applyTheorem `FOL.Sequent.subst_consSubst_of_subst_all [Γ, A, value]
        [L, theory, SubstitutionView.encode L ⟨values, 0⟩] [proof]
    values := value :: values
    code := A
  let substituted := applyDefinition `FOL.Formula.subst [L, code]
    [SubstitutionView.encode L ⟨values, 0⟩]
  let result ← transportUnder L theory Γ substituted (← body.encode L [] g.free)
    (ofSequent L theory Γ substituted proof)
  return addNode body (if Γ == emptyList then .proven result else .localProof result)

/-- A formula with the definitions at its head opened, and the way back: `restate` turns a step
that proves `formula` into a step that proves the formula as it was given. -/
private structure Opened where
  formula : FormulaView
  restate : DeriveM Nat → TacticM (DeriveM Nat)

/-- Open the definitions at the head of `target` until it satisfies `wanted` or can no longer
be opened. -/
private def openedFormula (g : ProofGoal) (target : FormulaView)
    (wanted : FormulaView → Bool) : TacticM Opened := do
  if wanted target then return ⟨target, pure⟩
  let L := languageTerm g.theory.language
  let T := g.theory.axiomTest
  let Γ := g.context.code
  let mut formula := target
  let mut code ← target.encode L [] g.free
  -- Each entry holds a code, the code it opens to, and the proof of their equality.
  let mut openings : List (Core.Term × Core.Term × Core.Proof) := []
  for _ in [:32] do
    if wanted formula then break
    let some opened ← openHead code | break
    openings := (code, opened.value, opened.proof) :: openings
    code := opened.value
    formula ← readFormula g.theory.language [] g.free code
  if openings.isEmpty then return ⟨target, pure⟩
  let result := formula
  let last := code
  return ⟨result, fun step => do
    let (root, graph) ← step.run {}
    let mut proof ← transportUnder L T Γ (← result.encode L [] g.free) last
      (← derivedProof g graph root).2
    for (closed, opened, equality) in openings do
      proof := transportAlong L T Γ opened closed (mkEqSymm closed opened equality) proof
    return addNode target (if Γ == emptyList then .proven proof else .localProof proof)⟩

/-- Match the term `pattern` against `target`. The variables in `binders` stand for terms to be
found; `env` holds the terms found so far. -/
partial def matchTerm (binders : List Name) (pattern target : TermView)
    (env : List (Name × TermView)) : Option (List (Name × TermView)) := do
  match pattern, target with
  | .var x, t =>
    if binders.contains x then
      match env.lookup x with
      | some s => if s == t then some env else none
      | none => some ((x, t) :: env)
    else if pattern == target then some env else none
  | .constant i, .constant j => if i == j then some env else none
  | .indexedConst i k, .indexedConst j l => if i == j && k == l then some env else none
  | .app i xs, .app j ys =>
    if i != j || xs.length != ys.length then none else
      (xs.zip ys).foldlM (fun e (a, b) => matchTerm binders a b e) env
  | .indexedApp i k xs, .indexedApp j l ys =>
    if i != j || k != l || xs.length != ys.length then none else
      (xs.zip ys).foldlM (fun e (a, b) => matchTerm binders a b e) env
  | .code L a xs, .code M b ys =>
    if L != M || a != b || xs.length != ys.length then none else
      (xs.zip ys).foldlM (fun e (a, b) => matchTerm binders a b e) env
  | _, _ => none

/-- Match the formula `pattern` against `target`, as `matchTerm` does for terms. -/
partial def matchFormula (binders : List Name) (pattern target : FormulaView)
    (env : List (Name × TermView)) : Option (List (Name × TermView)) :=
  match pattern, target with
  | .falsum, .falsum | .verum, .verum => some env
  | .equal a b, .equal c d => do matchTerm binders b d (← matchTerm binders a c env)
  | .relation i xs, .relation j ys =>
    if i != j || xs.length != ys.length then none else
      (xs.zip ys).foldlM (fun e (a, b) => matchTerm binders a b e) env
  | .indexedRelation i k xs, .indexedRelation j l ys =>
    if i != j || k != l || xs.length != ys.length then none else
      (xs.zip ys).foldlM (fun e (a, b) => matchTerm binders a b e) env
  | .code L a xs, .code M b ys =>
    if L != M || a != b || xs.length != ys.length then none else
      (xs.zip ys).foldlM (fun e (a, b) => matchTerm binders a b e) env
  | .imp a b, .imp c d | .conj a b, .conj c d | .disj a b, .disj c d => do
    matchFormula binders b d (← matchFormula binders a c env)
  | .all x a, .all y b | .ex x a, .ex y b => matchFormula binders a (b.replace y (.var x)) env
  | _, _ => none

/-- The body of the closed definition at the head of `a`, read with the variables `free`. -/
private def openedOnce (g : ProofGoal) (free : List Name) (a : FormulaView) :
    TacticM (Option FormulaView) := do
  unless ← isClosedDefinition a do return none
  let some opened ← openHead (← a.encode (languageTerm g.theory.language) [] free) | return none
  return some (← readFormula g.theory.language [] free opened.value)

/-- The formula `a` after opening definitions at its head until it satisfies `wanted`. Only the
formula is calculated; no proof is transported. -/
private def exposedView (g : ProofGoal) (free : List Name) (a : FormulaView)
    (wanted : FormulaView → Bool) : TacticM FormulaView := do
  let mut a := a
  for _ in [:32] do
    if wanted a then break
    let some opened ← openedOnce g free a | break
    a := opened
  return a

/-- Match `pattern`, whose variables `unknown` stand for terms to be found, against the complete
formula `target`. When the two differ at a closed definition, its head is opened and the match
is tried again. -/
private def matchOpening (g : ProofGoal) (free unknown : List Name)
    (pattern target : FormulaView) : TacticM (Option (List (Name × TermView))) := do
  let mut pattern := pattern
  let mut target := target
  for _ in [:8] do
    if let some found := matchFormula unknown pattern target [] then return some found
    if let some opened ← openedOnce g free pattern then pattern := opened
    else if let some opened ← openedOnce g g.free target then target := opened
    else return none
  return none

/-- A formula and the formulas behind each of its leading premises. -/
private def behindEach : FormulaView → List FormulaView
  | .imp a b => .imp a b :: behindEach b
  | a => [a]

/-- A group of a proof term: object terms in parentheses, or proofs in brackets. -/
inductive Group where
  | terms (items : Array (TSyntax `folTermItem))
  | premises (items : Array (TSyntax `folProof))

/-- A rule with the name of a PRA proof rule. It takes its proof in brackets. Its formulas are
never written: they are read from that proof or from the statement that the position expects. -/
inductive Rule where
  /-- `rfl` proves `t = t`. -/
  | reflexivity
  /-- `lem` proves `A ∨ ¬ A` by excluded middle. -/
  | excludedMiddle
  /-- `eq_symm[p]` proves `b = a` from a proof `p` of `a = b`. -/
  | symmetry
  /-- `and_left[p]` proves `A` from a proof `p` of `A ∧ B`. -/
  | andLeft
  /-- `and_right[p]` proves `B` from a proof `p` of `A ∧ B`. -/
  | andRight
  /-- `or_left[p]` proves `A ∨ B` from a proof `p` of `A`. -/
  | orLeft
  /-- `or_right[p]` proves `A ∨ B` from a proof `p` of `B`. -/
  | orRight
  /-- `false_elim[p]` proves any statement from a proof `p` of `⊥`. -/
  | falseElim

/-- The name of a rule as it is written. -/
def Rule.text : Rule → String
  | .reflexivity => "rfl" | .symmetry => "eq_symm" | .andLeft => "and_left"
  | .andRight => "and_right" | .orLeft => "or_left" | .orRight => "or_right"
  | .falseElim => "false_elim"
  | .excludedMiddle => "lem"

/-- The rule that an atom names. A local assumption of the same name comes first. -/
private def rule? (g : ProofGoal) (atom : TSyntax `folProof) : Option Rule :=
  match atom with
  | `(folProof| $id:ident) =>
    let name := id.getId.eraseMacroScopes
    if g.context.entries.any (·.1 == name) then none else
    match name with
    | `rfl => some .reflexivity
    | `lem => some .excludedMiddle
    | `eq_symm => some .symmetry
    | `and_left => some .andLeft
    | `and_right => some .andRight
    | `or_left => some .orLeft
    | `or_right => some .orRight
    | `false_elim => some .falseElim
    | _ => none
  | _ => none

/-- The atom of a proof term and the groups applied to it, from the left. Parentheses only
group, so `(p)[q]` has the atom and the groups of `p[q]`. -/
private partial def groupsOf (stx : TSyntax `folProof) : TSyntax `folProof × Array Group :=
  match stx with
  | `(folProof| $p:folProof($ts:folTermItem,*)) =>
    let (atom, groups) := groupsOf p
    (atom, groups.push (.terms ts.getElems))
  | `(folProof| $p:folProof[$qs:folProof,*]) =>
    let (atom, groups) := groupsOf p
    (atom, groups.push (.premises qs.getElems))
  | `(folProof| ($p:folProof)) => groupsOf p
  | _ => (stx, #[])

private partial def missingPremiseBracket? (stx : Syntax) : Option Syntax :=
  if stx.isOfKind ``premisesProof then
    if stx[3].isOfKind `PRAProver.Surface.recoveredHole then some stx[3]
    else missingPremiseBracket? stx[0]
  else if stx.isOfKind ``termsProof then missingPremiseBracket? stx[0]
  else if stx.isOfKind ``groupedProof then missingPremiseBracket? stx[1]
  else none

/-- Whether a proof term can only be read against the statement that its position expects: an
introduction `⟨…⟩`, or one of the rules `rfl`, `or_left`, `or_right`, `false_elim`. -/
private def needsExpected (g : ProofGoal) (stx : TSyntax `folProof) : Bool :=
  let (atom, _) := groupsOf stx
  atom.raw.isOfKind ``tupleProof ||
    match rule? g atom with
    | some .reflexivity | some .excludedMiddle | some .orLeft | some .orRight
    | some .falseElim => true
    | _ => false

/-- The reading of an item of an introduction as a proof term or as a term. -/
private def itemReading? (item : TSyntax `folItem) (kind : SyntaxNodeKind) : Option Syntax :=
  let readings := if item.raw.isOfKind choiceKind then item.raw.getArgs else #[item.raw]
  (readings.find? (·.isOfKind kind)).map (·[0])

mutual

/-- Find the terms of the parenthesis groups of a proof term whose items include `_` or `..`.
`statement` is the statement of the atom.

The groups are followed on the statement alone, with a fresh variable for each unknown term.
A proof in brackets whose premise mentions an unknown is read first, and the premise is matched
against the statement of that proof. The statement that the groups leave is then matched
against `hint`, the formula that the position suggests. Every statement that a premise or the
result is matched against is complete, so each match has at most one answer. The result lists
the terms of each parenthesis group; the proof term is then read as if they were written. -/
private partial def unknownTerms (g : ProofGoal) (statement : FormulaView)
    (groups : Array Group) (hint : Option FormulaView) :
    TacticM (Array (List (Syntax × TermView))) := do
  let base := g.free.length
  let mut statement := statement
  -- The fresh variables, each with the item it stands for, and the terms found so far.
  let mut unknown : Array (Name × Syntax) := #[]
  let mut found : List (Name × TermView) := []
  let mut rows : Array (List (Syntax × TermView)) := #[]
  for group in groups do
    match group with
    | .terms items =>
      let mut row := #[]
      for item in items, index in [:items.size] do
        let remaining := item.raw.isOfKind ``remainingTerms
        if remaining && index + 1 != items.size then
          throwFinalAt item m!"`..` stands for all remaining quantifiers and is written last"
        repeat
          let free := g.free ++ unknown.toList.map (·.1)
          let .all x body ← exposedView g free statement isQuantified |
            if remaining then break
            throwFinalAt item m!"no universal quantifier is left for this term. The statement is\
              {← shownFormula g (statement.substitute found)}"
          let term ← if item.raw.isOfKind ``givenTerm then termArgument g ⟨item.raw[0]⟩ else do
            let name := positionName (base + unknown.size)
            unknown := unknown.push (name, item.raw)
            pure (TermView.var name)
          row := row.push (item.raw, term)
          statement := body.replace x term
          unless remaining do break
      rows := rows.push row.toList
    | .premises proofs =>
      for proof in proofs do
        let free := g.free ++ unknown.toList.map (·.1)
        let head ← exposedView g free statement (fun a => (bracketPremise? a).isSome)
        let some (a, b) := bracketPremise? head |
          throwFinalAt proof m!"no premise is left for this proof. The statement is\
            {← shownFormula g (statement.substitute found)}"
        let premise := a.substitute found
        let missing := (unknown.toList.map (·.1)).filter fun name =>
          (found.lookup name).isNone && premise.variables.contains name
        -- A proof that needs its expected statement says nothing about the unknown terms.
        -- They are then found from the other proofs or from the hint.
        unless missing.isEmpty || needsExpected g proof do
          let shown ← stepFormula (← proofTerm g proof)
          let some more ← matchOpening g free missing premise shown |
            throwFinalAt proof m!"this proof shows{← shownFormula g shown}\nwhich does not match \
              the premise at this position"
          found := more ++ found
        statement := b
  let free := g.free ++ unknown.toList.map (·.1)
  let missing := (unknown.toList.map (·.1)).filter fun name => (found.lookup name).isNone
  if let some target := hint then
    unless missing.isEmpty do
      let result := statement.substitute found
      -- The result, or the result behind some of its premises, may state the hint, or the
      -- hint behind some of its premises.
      let mut solved := false
      for candidate in behindEach result do
        for wanted in behindEach target do
          unless solved do
            if let some more ← matchOpening g free missing candidate wanted then
              found := more ++ found
              solved := true
  for (name, ref) in unknown do
    if (found.lookup name).isNone then
      throwFinalAt ref m!"the term for this position cannot be found from the supplied proofs \
        and the expected statement; write it out"
  return rows.map fun row => row.map fun (ref, term) => (ref, term.substitute found)

/-- Turn a proof term into a derivation step for the goal `g`. `expected` is the statement that
the position requires, when it is known; an introduction `⟨…⟩` is read against it. `hint` is a
formula that the result is expected to state, possibly behind premises; unknown terms `_` and
`..` are found from it and from the proofs in brackets. -/
partial def proofTerm (g : ProofGoal) (stx : TSyntax `folProof)
    (expected : Option FormulaView := none) (hint : Option FormulaView := expected) :
    TacticM (DeriveM Nat) := withRef stx do
  if stx.raw.isOfKind `PRAProver.Surface.recoveredHole then
    addNameCompletion stx.raw (g.context.entries.map (·.1))
  if stx.raw.isOfKind ``folProofHole || stx.raw.isOfKind `PRAProver.Surface.recoveredHole then
    if let some expected := expected then
      throwError "unfinished FOL proof\nGoal expects{← shownFormula g expected}"
    throwError "unfinished FOL proof"
  let (atom, written) := groupsOf stx
  if let `(folProof| $id:ident) := atom then
    addNameCompletion id (g.context.entries.map (·.1))
  let (initial, groups) ← do
    if let some rule := rule? g atom then
      if let `(folProof| $id:ident) := atom then
        let type := match rule with
          | .reflexivity => "t = t"
          | .excludedMiddle => "A ∨ ¬ A"
          | .symmetry => "(a = b) → b = a"
          | .andLeft => "(A ∧ B) → A"
          | .andRight => "(A ∧ B) → B"
          | .orLeft => "A → A ∨ B"
          | .orRight => "B → A ∨ B"
          | .falseElim => "⊥ → A"
        addSourceInfo id s!"{rule.text} : {type}"
      ruleStep g rule written expected
    else if written.isEmpty then
      match stx with
      | `(folProof| ($p:folProof)) => return ← proofTerm g p expected hint
      | `(folProof| ⟨$item:folItem, $items:folItem,*⟩) =>
        let some target := expected |
          throwFinal m!"an introduction `⟨…⟩` needs a known statement: use it where a goal, a \
            stated formula, or a premise determines what it proves"
        return ← introduction g target (#[item] ++ items.getElems)
      | _ => return ← rule g stx
    else pure (← proofTerm g atom, written)
  if let `(folProof| $id:ident) := atom then
    if ← editorInfoEnabled then
      let names := (← getGoal).names
      addApplicationSignature stx id do
        let (root, graph) ← initial.run {}
        let shown ← formatFormula names g graph.nodes[root]!.formula
        return s!"{id.getId.eraseMacroScopes} : {shown}"
  let checkBracket : TacticM Unit := do
    if let some bracket := missingPremiseBracket? stx.raw then
      throwFinalAt bracket "missing closing `]` for the proof premises"
  if groups.isEmpty then
    checkBracket
    return initial
  let hasUnknown := groups.any fun
    | .terms items => items.any fun item => !item.raw.isOfKind ``givenTerm
    | _ => false
  let rows ← if hasUnknown then
      unknownTerms g (← stepFormula initial) groups hint
    else groups.filterMapM fun
      | .terms items => return some (← items.toList.mapM fun item =>
          return (item.raw, ← termArgument g ⟨item.raw[0]⟩))
      | _ => return none
  let mut step := initial
  let mut row := 0
  for group in groups do
    match group with
    | .terms _ =>
      step ← instantiated g step rows[row]!
      row := row + 1
    | .premises proofs =>
      for q in proofs do
        step ← withRef q do exposeStep g step (fun a => (bracketPremise? a).isSome)
        let statement ← stepFormula step
        let premise ← withRef q do
          if isConjunction statement || isExistence statement then
            throwFinal m!"the statement at this proof is a conjunction, an equivalence, or an \
              existential statement, so it has no premise to discharge. Take a side or a \
              direction with `and_left[…]` or `and_right[…]`, or take the statement apart \
              with `pcases`. The statement is{← shownFormula g statement}"
          if let some (a, _) := bracketPremise? statement then return a
          match statement with
          | .all x a =>
            throwFinal m!"the statement at this proof starts with a universal quantifier. \
              Supply a term in parentheses before the proof. The statement is\
              {← shownFormula g (.all x a)}"
          | a =>
            throwFinal m!"no premise is left for this proof. The statement is\
              {← shownFormula g a}"
        let proof ← provedBy g q premise
        let previous := step
        step := do
          let h ← previous
          let given ← proof
          if let .disj a b := statement then
            let x ← liftCoreM (mkFreshUserName `_folDisj)
            let ha ← addNode a (.hypothesis x)
            let left ← deduct x a (← falseElim b (← mp given ha))
            disjunctionElim h left (← identity b)
          else
            mp h given
  checkBracket
  return step

/-- Read a rule and the proof in its brackets. The result is the step that the rule gives and
the groups that remain to be applied to it.

`and_left`, `and_right`, and `eq_symm` read the proof on its own and open the definition at the
head of its statement when they need the body; the items after the proof and the groups that
follow apply to the result, so `and_left[e][h]` is `and_left[e, h]`. `or_left`, `or_right`,
`false_elim`, and `rfl` prove the statement that the position expects, and nothing follows
them. -/
private partial def ruleStep (g : ProofGoal) (rule : Rule) (groups : Array Group)
    (expected : Option FormulaView) : TacticM (DeriveM Nat × Array Group) := do
  let name := rule.text
  let needsExpected {α : Type} : TacticM α :=
    throwFinal m!"`{name}` proves the statement that its position expects: use it where a \
      goal, a stated formula, or a premise determines that statement"
  if rule matches .excludedMiddle then
    unless groups.isEmpty do throwFinal "`lem` takes no terms or proofs"
    let some target := expected | needsExpected
    let opened ← openedFormula g target isDisjunction
    if let .disj a b := opened.formula then
      if b.equiv a.neg then
        return (← opened.restate (addNode (.disj a a.neg) (.lemma `FOL.Provable.disj_neg [a])), #[])
    throwFinal m!"`lem` proves `A ∨ ¬ A`, but the statement here is{← shownFormula g target}"
  if rule matches .reflexivity then
    unless groups.isEmpty do throwFinal m!"`rfl` takes no terms or proofs"
    let some target := expected | needsExpected
    let opened ← openedFormula g target isEquation
    let .equal a b := opened.formula |
      throwFinal m!"`rfl` proves an equation `t = t`, but the statement here is\
        {← shownFormula g target}"
    unless a == b do
      throwFinal m!"`rfl` proves an equation `t = t`, but the two sides differ in\
        {← shownFormula g target}"
    return (← opened.restate (eqRefl a), #[])
  let some (Group.premises items) := groups[0]? |
    throwFinal m!"`{name}` takes a proof in brackets, as in `{name}[p]`"
  let q := items[0]!
  let rest := (if items.size == 1 then #[] else #[Group.premises (items.extract 1 items.size)])
    ++ groups.extract 1 groups.size
  match rule with
  | .andLeft | .andRight =>
    let step ← withRef q do exposeStep g (← proofTerm g q) isConjunction
    let shown ← stepFormula step
    unless isConjunction shown do
      throwFinalAt q m!"`{name}` takes a proof of a conjunction or of an equivalence, but \
        this proof shows{← shownFormula g shown}"
    let left := rule matches .andLeft
    return (do if left then conjunctionLeft (← step) else conjunctionRight (← step), rest)
  | .symmetry =>
    let step ← withRef q do exposeStep g (← proofTerm g q) isEquation
    let shown ← stepFormula step
    unless isEquation shown do
      throwFinalAt q m!"`eq_symm` takes a proof of an equation, but this proof shows\
        {← shownFormula g shown}"
    return (do eqSymm (← step), rest)
  | _ =>
    unless rest.isEmpty do
      throwFinal m!"`{name}[p]` proves the statement that its position expects, so it takes \
        one proof and nothing follows it"
    let some target := expected | needsExpected
    if rule matches .falseElim then
      let proof ← provedBy g q .falsum
      return (do falseElim target (← proof), #[])
    let opened ← openedFormula g target isDisjunction
    let .disj a b := opened.formula |
      throwFinal m!"`{name}` proves a disjunction, but the statement here is\
        {← shownFormula g target}"
    if rule matches .orLeft then
      let proof ← provedBy g q a
      return (← opened.restate do disjunctionLeft b (← proof), #[])
    else
      let proof ← provedBy g q b
      return (← opened.restate do disjunctionRight a (← proof), #[])

/-- Read the proof term `stx` as a proof of `target`. The statement of the proof may differ from
`target` by opened or closed definitions. -/
partial def provedBy (g : ProofGoal) (stx : TSyntax `folProof) (target : FormulaView) :
    TacticM (DeriveM Nat) := withRef stx do
  let step ← proofTerm g stx (some target)
  let shown ← stepFormula step
  if shown.equiv target then return step
  if let some converted ← convertStep g step target then return converted
  throwFinal m!"this proof shows{← shownFormula g shown}\nbut the position requires\
    {← shownFormula g target}"

/-- Prove `target` from the items of an introduction. -/
private partial def introduction (g : ProofGoal) (target : FormulaView)
    (items : Array (TSyntax `folItem)) : TacticM (DeriveM Nat) := do
  let opened ← openedFormula g target fun a => isExistence a || isConjunction a
  let proofReading (item : TSyntax `folItem) : TacticM (TSyntax `folProof) := do
    let some reading := itemReading? item ``proofItem |
      throwFinalAt item m!"expected a proof at this position of the introduction"
    return ⟨reading⟩
  -- The items after the first prove `rest`: one proof, or a nested introduction.
  let remaining (rest : FormulaView) : TacticM (DeriveM Nat) := do
    if items.size == 2 then withRef items[1]! do provedBy g (← proofReading items[1]!) rest
    else introduction g rest (items.extract 1 items.size)
  match opened.formula with
  | .ex x body =>
    let some reading := itemReading? items[0]! ``termItem |
      throwFinalAt items[0]! m!"expected a term at this position of the introduction: the \
        statement is existential"
    let witness ← withRef items[0]! do termArgument g ⟨reading⟩
    let proof ← remaining (body.replace x witness)
    opened.restate do existsIntro x body witness (← proof)
  | .conj a b =>
    let left ← withRef items[0]! do provedBy g (← proofReading items[0]!) a
    let right ← remaining b
    opened.restate do conjunctionIntro (← left) (← right)
  | a =>
    throwFinalAt items[0]! m!"an introduction `⟨…⟩` proves a conjunction or an existential \
      statement, but the statement here is{← shownFormula g a}"

end

end PRAProver.Library.FOL.DSL
