module

public meta import PRAProver.Library.FOL.DSL.Quotation
public import PRAProver.Library.FOL.Common.Proof

/-!
# Axiom schemas with syntax and numerical parameters

A declaration `axiom name (p : formula of n) := ...` describes a formula template. Arguments to `p`
fill its `n` substitution slots; additional surrounding positions are allowed. Parameters may
produce terms or formulas, and arity zero allows captured free variables. A `Nat` parameter
supplies a family index or appears in a computation of an index.

- `AxiomInfo` stores the template, its parameters, and its optional numerical guard.
- `Actual` represents one schema argument: a number, or a term or formula with named slots.
- `instantiateSchema` substitutes arguments into a template without capturing variables.
- `axiomBranch` tests whether the witness names the declared axiom, its arguments satisfy the
  optional guard, and the resulting formula has code `A`.
- `proveAxiomBranch` constructs a proof that `axiomBranch` returns `1` for the witness built from
  the given schema arguments when the guard holds.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean hiding Term

open Lean.Elab.Command

open PRAProver.Core

open PRAProver.Library.Tactic.Construction

structure AxiomInfo where
  name : Name
  parameters : Array SyntaxParameter := #[]
  template : FormulaView
  /-- A numerical function of all arguments in declaration order, accepting when it returns `1`. -/
  guard? : Option Term := none
  /-- The docstring of the axiom, ending with the axiom as written in first-order syntax. -/
  doc? : Option String := none
  deriving Inhabited

private def AxiomInfo.sentenceName? (info : AxiomInfo) : Option Name :=
  match info.parameters.isEmpty, info.template with
  | true, .code _ (.definition name []) [] => some name
  | _, _ => none

/-- The PRA declaration used when constructing an axiom instance. A named sentence already
has a declaration of its own. -/
def AxiomInfo.formulaName (info : AxiomInfo) (theory : Name) : Name :=
  info.sentenceName?.getD (theory ++ info.name ++ `formula)

/-- An argument supplied for a schema parameter. The binders of a term or formula name its
explicit slots, outermost first. -/
inductive Actual where
  | number (value : Term)
  | term (body : TermView) (binders : List Name)
  | formula (body : FormulaView) (binders : List Name)
  deriving BEq, Hashable, Repr, Inhabited

def Actual.binders : Actual → List Name
  | .number _ => []
  | .term _ binders | .formula _ binders => binders

def Actual.encode (actual : Actual) (L : Term) (bound free : List Name) : CommandElabM Term :=
  match actual with
  | .number n => pure n
  | .term t binders => t.encode L (binders.reverse ++ bound) free
  | .formula a binders => a.encode L (binders.reverse ++ bound) free

/-- Whether an actual fits a parameter of the given kind. -/
def Actual.fits (actual : Actual) (kind : SyntaxKind) : Bool :=
  match actual, kind with
  | .number _, .nat => true
  | .term _ binders, .term n => binders.length == n
  | .formula _ binders, .formula n => binders.length == n
  | _, _ => false

private partial def instantiateTerm (actuals : Array Actual) (numbers : List Term) :
    TermView → TermView
  | .parameter i args =>
    let values := args.map (instantiateTerm actuals numbers)
    match actuals[i]! with
    | .term t binders => t.substitute (binders.zip values)
    | _ => .constant 0
  | .app i args => .app i (args.map (instantiateTerm actuals numbers))
  | .indexedConst i k => .indexedConst i (k.instantiate numbers)
  | .indexedApp i k args =>
    .indexedApp i (k.instantiate numbers) (args.map (instantiateTerm actuals numbers))
  | t => t

private def instantiateFormula (actuals : Array Actual) (numbers : List Term) :
    FormulaView → FormulaView
  | .parameter i args =>
    match actuals[i]! with
    | .formula a binders => a.substitute (binders.zip (args.map (instantiateTerm actuals numbers)))
    | _ => .falsum
  | .equal t u => .equal (instantiateTerm actuals numbers t) (instantiateTerm actuals numbers u)
  | .relation i args => .relation i (args.map (instantiateTerm actuals numbers))
  | .indexedRelation i k args =>
    .indexedRelation i (k.instantiate numbers) (args.map (instantiateTerm actuals numbers))
  | .imp a b => .imp (instantiateFormula actuals numbers a) (instantiateFormula actuals numbers b)
  | .conj a b => .conj (instantiateFormula actuals numbers a) (instantiateFormula actuals numbers b)
  | .disj a b => .disj (instantiateFormula actuals numbers a) (instantiateFormula actuals numbers b)
  | .all x a => .all x (instantiateFormula actuals numbers a)
  | .ex x a => .ex x (instantiateFormula actuals numbers a)
  | a => a

def instantiateSchema (actuals : Array Actual) (template : FormulaView) : FormulaView :=
  instantiateFormula actuals (actuals.toList.map fun
    | .number n => n
    | _ => .zero) template

def canonicalArguments (bound : List Name) (args : List TermView) : Bool :=
  args == bound.reverse.map TermView.var

partial def encodeTemplateTerm (L : Term) (actuals : Array Term) (bound : List Name) :
    TermView → CommandElabM Term
  | .parameter i args => do
    if canonicalArguments bound args then return actuals[i]!
    let terms ← args.mapM (encodeTemplateTerm L actuals bound)
    return applyDefinition `FOL.Term.subst [L, actuals[i]!]
      [SubstitutionView.encode L ⟨terms.reverse, bound.length⟩]
  | .app i args => do
    return applyDefinition `FOL.Term.app
      [L, ← symbolTerm L .function i,
       tupleCode (← args.mapM (encodeTemplateTerm L actuals bound))]
  | .indexedApp i k args => do
    return applyDefinition `FOL.Term.app
      [L, ← memberTerm L .function i (k.instantiate actuals.toList),
       tupleCode (← args.mapM (encodeTemplateTerm L actuals bound))]
  | .indexedConst i k =>
    return applyDefinition `FOL.Term.const
      [L, ← memberTerm L .constant i (k.instantiate actuals.toList)]
  | t => t.encode L bound []

/-- Encode a template whose parameters take the codes `actuals`. -/
def encodeTemplate (L : Term) (actuals : Array Term) (bound : List Name) :
    FormulaView → CommandElabM Term
  | .parameter i args => do
    let actual := actuals[i]!
    if canonicalArguments bound args then return actual
    let terms ← args.mapM (encodeTemplateTerm L actuals bound)
    return applyDefinition `FOL.Formula.subst [L, actual]
      [SubstitutionView.encode L ⟨terms.reverse, bound.length⟩]
  | .imp a b => do
    return applyDefinition `FOL.Formula.imp
      [← encodeTemplate L actuals bound a, ← encodeTemplate L actuals bound b]
  | .conj a b => do
    return applyDefinition `FOL.Formula.conj
      [← encodeTemplate L actuals bound a, ← encodeTemplate L actuals bound b]
  | .disj a b => do
    return applyDefinition `FOL.Formula.disj
      [← encodeTemplate L actuals bound a, ← encodeTemplate L actuals bound b]
  | .all x a => do
    return applyDefinition `FOL.Formula.all
      [← encodeTemplate L actuals (x :: bound) a]
  | .ex x a => do
    return applyDefinition `FOL.Formula.ex
      [← encodeTemplate L actuals (x :: bound) a]
  | .equal t u => do
    return applyDefinition `FOL.Formula.equal
      [L, ← encodeTemplateTerm L actuals bound t, ← encodeTemplateTerm L actuals bound u]
  | .relation i args => do
    return applyDefinition `FOL.Formula.rel
      [L, ← symbolTerm L .relation i,
       tupleCode (← args.mapM (encodeTemplateTerm L actuals bound))]
  | .indexedRelation i k args => do
    return applyDefinition `FOL.Formula.rel
      [L, ← memberTerm L .relation i (k.instantiate actuals.toList),
       tupleCode (← args.mapM (encodeTemplateTerm L actuals bound))]
  | a => a.encode L bound []

structure RecoveryStep where
  project : Term
  value : Term
  /-- Applying the projection to the preceding value gives this step's value. -/
  equation : Proof

def applyProjection (project value : Term) : Term :=
  match project with
  | .lam _ body => body.subst0 value
  | _ => .app project value

def pairStep (lhs rhs : Term) (takeRight : Bool) : RecoveryStep :=
  if takeRight then
    ⟨applyDefinition `unpairRight, rhs, applyTheorem `unpairRight_pair [lhs, rhs]⟩
  else ⟨applyDefinition `unpairLeft, lhs, applyTheorem `unpairLeft_pair [lhs, rhs]⟩

def tupleSteps (index : Nat) : List Term → List RecoveryStep
  | lhs :: rest@(_ :: _) =>
    let rhs := tupleCode rest
    if index == 0 then [pairStep lhs rhs false]
    else pairStep lhs rhs true :: tupleSteps (index - 1) rest
  | _ => []

def recover (input : Term) (path : List RecoveryStep) : Term :=
  path.foldl (fun value step => applyProjection step.project value) input

def proveRecovery (input : Term) (path : List RecoveryStep) : Proof := Id.run do
  let mut projection := input
  let mut value := input
  let mut proof := Proof.forallElim .eqRefl input
  for step in path do
    let lhs := applyProjection step.project projection
    let rhs := applyProjection step.project value
    proof := mkEqTrans lhs rhs step.value (mkEqCongr step.project projection value proof)
      step.equation
    projection := lhs
    value := step.value
  return proof

/-- Apply the restriction function of a schema to the codes of its parameters. -/
def applyGuard (guard : Term) (actuals : List Term) : Term :=
  actuals.foldl applyProjection guard

def reconstruct (build : List Term → Term) (actuals recovered : Array Term)
    (proofs : Array Proof) : Proof := Id.run do
  let start := build recovered.toList
  let mut current := start
  let mut values := recovered
  let mut equality := Proof.forallElim .eqRefl start
  for i in [:actuals.size] do
    let selector := Term.lam `p (build ((values.map Term.shift).set! i (.bvar 0)).toList)
    values := values.set! i actuals[i]!
    let next := build values.toList
    equality := mkEqTrans start current next equality
      (mkEqCongr selector recovered[i]! actuals[i]! proofs[i]!)
    current := next
  return equality

/-- For a compound axiom `ax` of theory `T`, `compileAxiomFormula` defines `T.ax.formula`
as a function of the schema arguments. An axiom given by a named sentence uses the existing
definition of that sentence. -/
def compileAxiomFormula (theory : Name) (L : Term) (info : AxiomInfo) (source : Syntax) :
    CommandElabM Unit := do
  if info.sentenceName?.isSome then return
  let n := info.parameters.size
  let args := (List.range n).reverse.map Term.bvar
  let body ← encodeTemplate L args.toArray [] info.template
  let body := info.parameters.toList.foldr (fun p body => Term.lam p.name body) body
  publishChecked (.function ⟨info.formulaName theory, [], n, body⟩) source info.doc?

def decodedArgs (payload : Term) : Nat → List Term
  | 0 => []
  | 1 => [payload]
  | n + 2 => applyDefinition `unpairLeft [payload] ::
      decodedArgs (applyDefinition `unpairRight [payload]) (n + 1)

/-- `axiomBranch` returns a boolean term that tests whether the witness `w` carries the tag `index`
(with payload `0` when the axiom takes no parameters) and decodes to arguments whose formula
instance in `theory` equals `A` and satisfies the optional guard in `info`. -/
def axiomBranch (theory : Name) (info : AxiomInfo) (index : Nat) (A w : Term) : Term :=
  let args := decodedArgs (applyDefinition `unpairRight [w]) info.parameters.size
  let variables := (List.range args.length).reverse.map Term.bvar
  let formula := applyDefinition (info.formulaName theory) variables
  let shape := applyDefinition `eqb [A.shift args.length, formula]
  let shape := match info.guard? with
    | none => shape
    | some g => applyDefinition `band
        [shape, applyDefinition `eqb [applyGuard g variables, numeral 1]]
  let shape := (info.parameters.toList.zip args).zipIdx.foldr (fun ((param, value), i) body =>
    Term.letE param.name (value.shift i) body) shape
  let tag := if args.isEmpty then applyDefinition `eqb [w, tupleCode [numeral index, numeral 0]]
    else applyDefinition `eqb [applyDefinition `unpairLeft [w], numeral index]
  applyDefinition `band [tag, shape]

/-- `proveAxiomBranch` returns a proof that `axiomBranch` evaluates to `1` on the formula instance
at `values` and the witness pairing `index` with the tuple code of `values` (under an implication
from the guard when `info` has a guard). -/
def proveAxiomBranch (theory : Name) (info : AxiomInfo) (index : Nat) (values : List Term) :
    CommandElabM Proof := do
  let tag := numeral index
  let args := tupleCode values
  let w := tupleCode [tag, args]
  let paths := (List.range values.length).map fun i => pairStep tag args true :: tupleSteps i values
  let decoded := paths.map (recover w)
  let equations := (paths.map (proveRecovery w)).toArray
  let formula := applyDefinition (info.formulaName theory) values
  let recovered := applyDefinition (info.formulaName theory) decoded
  let equality := reconstruct (applyDefinition (info.formulaName theory) ·) values.toArray
    decoded.toArray equations
  let shape := applyDefinition `eqb [formula, recovered]
  let mut accepts := Proof.impElim (← projectTheorem true `eqb_eq_one [formula, recovered])
    (mkEqSymm recovered formula equality)
  if let some g := info.guard? then
    let check := applyGuard g decoded
    let actual := applyGuard g values
    let guardEq := reconstruct (applyGuard g) values.toArray decoded.toArray equations
    let guardProof := Proof.impElim (← projectTheorem true `eqb_eq_one [check, numeral 1])
      (mkEqTrans check actual (numeral 1) guardEq (.hyp 0))
    accepts := applyTheorem `band_eq_one_of_eq_one [shape, applyDefinition `eqb [check, numeral 1]]
      [] [accepts, guardProof]
  let tagProof ← if values.isEmpty then pure (applyTheorem `eqb_self [w]) else do
    let projected := applyDefinition `unpairLeft [w]
    pure (.impElim (← projectTheorem true `eqb_eq_one [projected, tag])
      (applyTheorem `unpairLeft_pair [tag, args]))
  let branch := axiomBranch theory info index formula w
  return applyTheorem `band_eq_one_of_eq_one (getAppFnArgs branch).2 [] [tagProof, accepts]

end PRAProver.Library.FOL.DSL
