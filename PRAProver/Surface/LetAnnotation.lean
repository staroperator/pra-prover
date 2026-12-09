module

public meta import PRAProver.Core.Substitution

/-!
# Local names in printed PRA declarations

`LetAnnotations` records how to print a definition or theorem statement containing local
definitions. Its expressions use ordinary Core syntax. Extra parameter slots stand for a
written let or a use of its local name. Numerical bindings use the ordinary bound variable.

`LetAnnotations.agrees` expands these slots and compares the result with the checked expression.
The printers use the annotations only when that comparison succeeds.
-/

public meta section
namespace PRAProver.Surface

open Core

/-- An expression in a definition body or theorem statement. -/
inductive LetExpression where
  | term (value : Term)
  | predicate (value : Predicate)
  deriving Inhabited, BEq

/-- A local name or its binding. An absent reference slot indicates a numerical lambda binder.
The optional type records an explicit arity or predicate signature written at the binding. -/
inductive LetSlot where
  | reference
  | binding (name : Lean.Name) (reference : Option Nat)
      (type : Option (Sum Arity PredicateSignature))
      (value body : LetExpression)
  deriving Inhabited

/-- Extra slots start after the declaration's own function or predicate parameters. A binding
can refer to earlier slots, including lets inside its value or body. -/
structure LetAnnotations where
  root : LetExpression
  slots : Array LetSlot
  deriving Inhabited

/-- The local names in scope while printing a validated presentation. -/
structure LetNames where
  useCoreLets : Bool := true
  slots : Array LetSlot := #[]
  references : List (Nat × Lean.Name) := []
  deriving Inhabited

/-- Read a display slot in the parameter space starting at `base`. -/
def LetNames.lookup (s : LetNames) (base i : Nat) : Option LetSlot :=
  if base ≤ i then s.slots[i - base]? else none

/-- Enter the scope of an erased alias using the fresh name chosen by the printer. -/
def LetNames.bind (s : LetNames) (i : Nat) (name : Lean.Name) : LetNames :=
  { s with references := (i, name) :: s.references }

/-- Read the name of a reference in the current binder scope. -/
def LetNames.name (s : LetNames) (base i : Nat) : Lean.Name :=
  ((s.references.find? (·.1 == i - base)).map (·.2)).getD .anonymous

private structure Scope where
  functions : Nat
  predicates : Nat
  limit : Nat
  depth : Nat := 0
  aliases : List (Nat × Nat × LetExpression) := []

namespace LetAnnotations

mutual
private partial def expandTerm (lets : LetAnnotations) (s : Scope) : Term → Option Term
  | .parameter i => do
    if i < s.functions then return .parameter i
    let .term t ← slotValue lets s (i - s.functions) | none
    return t
  | .lam n b => return .lam n (← expandTerm lets { s with depth := s.depth + 1 } b)
  | .app f a => return .app (← expandTerm lets s f) (← expandTerm lets s a)
  | .primrec b step => return .primrec (← expandTerm lets s b) (← expandTerm lets s step)
  | .definition n fs => return .definition n (← fs.mapM (expandTerm lets s))
  | t => some t

private partial def expandPredicate (lets : LetAnnotations) (s : Scope) :
    Predicate → Option Predicate
  | .parameter i => do
    if i < s.predicates then return .parameter i
    let .predicate p ← slotValue lets s (i - s.predicates) | none
    return p
  | .lam n b => return .lam n (← expandPredicate lets { s with depth := s.depth + 1 } b)
  | .app p a => return .app (← expandPredicate lets s p) (← expandTerm lets s a)
  | .equal a b => return .equal (← expandTerm lets s a) (← expandTerm lets s b)
  | .imp a b => return .imp (← expandPredicate lets s a) (← expandPredicate lets s b)
  | .and a b => return .and (← expandPredicate lets s a) (← expandPredicate lets s b)
  | .or a b => return .or (← expandPredicate lets s a) (← expandPredicate lets s b)
  | .all p => return .all (← expandPredicate lets s p)
  | .ex p => return .ex (← expandPredicate lets s p)
  | .definition n fs ps =>
    return .definition n (← fs.mapM (expandTerm lets s)) (← ps.mapM (expandPredicate lets s))
  | p => some p

private partial def expand (lets : LetAnnotations) (s : Scope) :
    LetExpression → Option LetExpression
  | .term t => return .term (← expandTerm lets s t)
  | .predicate p => return .predicate (← expandPredicate lets s p)

private partial def slotValue (lets : LetAnnotations) (s : Scope) (i : Nat) :
    Option LetExpression := do
  guard (i < s.limit)
  match ← lets.slots[i]? with
  | .reference =>
    let (_, depth, value) ← s.aliases.find? (·.1 == i)
    let lift := s.depth - depth
    match value with
    | .term t => return .term (t.shift lift)
    | .predicate p => return .predicate (p.shift lift)
  | .binding name ref type value body =>
    match value, body, type with
    | .predicate _, .term _, _ | .predicate _, _, some (.inl _) | .term _, _, some (.inr _) => none
    | _, _, _ => pure ()
    let s := { s with limit := i }
    let value ← expand lets s value
    if let some r := ref then
      guard (r < i && (lets.slots[r]? matches some .reference))
      return ← expand lets { s with aliases := (r, s.depth, value) :: s.aliases } body
    let .term value := value | none
    match ← expand lets { s with depth := s.depth + 1 } body with
    | .term t => return .term (.letE name value t)
    | .predicate p => return .predicate (.letE name value p)
end

/-- Check that expanding all displayed bindings recovers the checked expression structurally. -/
def agrees (lets : LetAnnotations) (functions predicates : Nat) (checked : LetExpression) : Bool :=
  expand lets { functions, predicates, limit := lets.slots.size } lets.root == some checked

/-- Select the presentation for a checked expression. In a generated expression, the printers
can show a lambda application as a let when its original spelling is unavailable. -/
def presentation (annotations : Option LetAnnotations) (functions predicates : Nat)
    (checked : LetExpression) (authored : Bool) : LetNames × LetExpression :=
  if let some a := annotations then
    if a.agrees functions predicates checked then
      ({ slots := a.slots, useCoreLets := false }, a.root)
    else ({}, checked)
  else ({ useCoreLets := !authored }, checked)

end LetAnnotations
end PRAProver.Surface
