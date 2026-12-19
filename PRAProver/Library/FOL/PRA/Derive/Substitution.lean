module

public import PRAProver.Library.FOL.PRA.Numeral
public meta import PRAProver.Library.Tactic.Construction

/-!
# Substitution in quoted first-order PRA formulas

- `QuotedSubstitution.substitute` replaces the first free variables by a list of terms.
- `QuotedSubstitution.instantiate` instantiates the outermost variable.
- `QuotedSubstitution.shift` raises the free variables of the formula by one.

When the translated formula contains a predicate parameter, the deriver composes the
substitution with the arguments of the predicate. This leaves its formula code arbitrary.
The traversal uses the common substitution equations with PRA's symbol and arity proofs.
The lemmas below combine equalities for already computed parts into an equality for the whole
term or formula. An evaluation symbol keeps its program index when substitution acts on its
argument.
-/

@[expose] public section

pra

namespace FOL

theorem liftSubst_eq_of_shift_eq (f : Nat → Nat) : ∀ L d i j t u,
    j + d = i → f j = t → Term.shift L d t = u → liftSubst f L d i = u := by
  intro L d i j t u h ht hu
  rw [← h, liftSubst_add f, ht, hu]

end FOL

namespace FOL.Term

theorem subst_app_one_eq (f : Nat → Nat) : ∀ L j t u, Language.IsFunction L j →
    Language.functionSymbolArity L j = 1 → subst f L t = u →
    subst f L (app L j t) = app L j u := by
  intro L j t u hj ha h
  rw [subst_app_one f L j t hj ha, h]

theorem subst_app_two_eq (f : Nat → Nat) : ∀ L j t u v w, Language.IsFunction L j →
    Language.functionSymbolArity L j = 2 → subst f L t = v → subst f L u = w →
    subst f L (app L j (pair t u)) = app L j (pair v w) := by
  intro L j t u v w hj ha ht hu
  rw [subst_app_two f L j t u hj ha, ht, hu]

theorem shift_eq_of_subst_eq : ∀ L d t u, subst (shiftSubst L d) L t = u →
    shift L d t = u := fun L d t u h => eq_trans (shift_eq_subst_shiftSubst L d t) h

end FOL.Term

namespace FOL.Formula

theorem substWithDepth_equal_eq (f : Nat → Nat → Nat) : ∀ L t u d v w,
    Term.subst (f d) L t = v → Term.subst (f d) L u = w →
    substWithDepth f L (equal L t u) d = equal L v w := by
  intro L t u d v w ht hu
  rw [substWithDepth_equal f, ht, hu]

theorem substWithDepth_imp_eq (f : Nat → Nat → Nat) : ∀ L A B d C D,
    substWithDepth f L A d = C → substWithDepth f L B d = D →
    substWithDepth f L (imp A B) d = imp C D := by
  intro L A B d C D hA hB
  rw [substWithDepth_imp f, hA, hB]

theorem substWithDepth_conj_eq (f : Nat → Nat → Nat) : ∀ L A B d C D,
    substWithDepth f L A d = C → substWithDepth f L B d = D →
    substWithDepth f L (conj A B) d = conj C D := by
  intro L A B d C D hA hB
  rw [substWithDepth_conj f, hA, hB]

theorem substWithDepth_disj_eq (f : Nat → Nat → Nat) : ∀ L A B d C D,
    substWithDepth f L A d = C → substWithDepth f L B d = D →
    substWithDepth f L (disj A B) d = disj C D := by
  intro L A B d C D hA hB
  rw [substWithDepth_disj f, hA, hB]

theorem substWithDepth_all_eq (f : Nat → Nat → Nat) : ∀ L A d B,
    substWithDepth f L A (S d) = B → substWithDepth f L (all A) d = all B := by
  intro L A d B h
  rw [substWithDepth_all f, h]

theorem substWithDepth_ex_eq (f : Nat → Nat → Nat) : ∀ L A d B,
    substWithDepth f L A (S d) = B → substWithDepth f L (ex A) d = ex B := by
  intro L A d B h
  rw [substWithDepth_ex f, h]

theorem subst_eq_of_substWithDepth_eq (f : Nat → Nat) : ∀ L A B,
    substWithDepth (FOL.liftSubst f L) L A 0 = B → subst f L A = B :=
  fun L A B h => h

end FOL.Formula

namespace FOL.PRA.QuotedSubstitution

open FOL

/-- Equal terms can replace one another in a formula. The equations identify the formulas
obtained by substituting each term for the first free variable of `A`. -/
theorem imp_of_equal : ∀ A x y B C,
    Formula.instantiate language A x = B → Formula.instantiate language A y = C →
    Provable language isAxiomOf (Formula.imp (Formula.equal language x y) (Formula.imp B C)) := by
  intro A x y B C hx hy
  have both := Equality.substitution_congruence language isAxiomOf x y A
  rw [hx, hy] at both
  exact Provable.imp_trans_of_provable language isAxiomOf both
    (Provable.conj_left language isAxiomOf _ _)

/-- Use the first-order induction axiom with given codes for its base and successor instances. -/
theorem induction_instances : ∀ p base step, Formula.isQuantifierFree language p = 1 →
    Formula.subst (consSubst (Term.const language language.zero) (shiftSubst language 0))
      language p = base →
    Formula.subst (consSubst (Term.app language language.succ (Term.var language 0))
      (shiftSubst language 1)) language p = step →
    Provable language isAxiomOf (Formula.imp base
      (Formula.imp (Formula.all (Formula.imp p step)) (Formula.all p))) := by
  intro p base step qf hb hs
  rw [← hb, ← hs]
  exact FOL.PRA.«induction» p qf

end FOL.PRA.QuotedSubstitution

end

end

public meta section

namespace PRAProver.Library.FOL.PRA.QuotedSubstitution

open Lean hiding Term
open Lean.Elab.Command PRAProver.Core PRAProver.Library.Tactic.Construction

private def language := applyDefinition `FOL.PRA.language

private def varTerm (i : Nat) := applyDefinition `FOL.Term.var [language, numeral i]

private abbrev Result := Term × Proof

private def shiftSubst (n : Nat) := applyDefinition `FOL.shiftSubst [] [language, numeral n]

private def cons (t f : Term) := applyDefinition `FOL.consSubst [] [t, f]

/-- A simultaneous substitution replaces an initial segment of variables by terms. The
remaining variables start at `offset` in the new context. -/
def substitution (args : List Term) (offset : Nat) : Term := args.foldr cons (shiftSubst offset)

/-- Recover the argument list and the first remaining variable from a finite substitution. -/
def unpack : Term → Option (List Term × Nat)
  | .definition `FOL.shiftSubst [_, n] => (numeralValue? n).map ([], ·)
  | .definition `FOL.consSubst [x, f] => do
    let (xs, k) ← unpack f
    return (x :: xs, k)
  | _ => none

-- Beyond the listed arguments, the substitution acts by translation of variable indices.
private def tailProof (f : Term) (n : Nat) : CommandElabM (Nat × Proof) := do
  let some (xs, k) := unpack f | throwError "expected a finite substitution"
  unless xs.length ≤ n do throwError "substitution reaches an outer variable"
  let e := n - xs.length + k
  let mut h := applyTheorem `FOL.shiftSubst_tail [language, numeral k, numeral (n - xs.length)]
  let mut rest := shiftSubst k
  let mut d := n - xs.length
  for x in xs.reverse do
    h := applyTheorem `FOL.consSubst_tail [language, numeral d, numeral e] [x, rest] [h]
    rest := cons x rest
    d := d + 1
  return (e, h)

private def shiftTerm (d : Nat) (x : Term) : Term :=
  applyDefinition `FOL.Term.shift [language, numeral d, x]

private def substOuter (f : Term) (n : Nat) (x : Term) : CommandElabM Result := do
  if let .definition `FOL.shiftSubst [_, k] := f then
    let some m := numeralValue? k | throwError "expected a numerical shift"
    if n == 0 then return (shiftTerm m x, .forallElim .eqRefl (shiftTerm m x))
    return (shiftTerm (n + m) x, applyTheorem `FOL.Term.shift_shift [language, k, numeral n, x])
  let (.definition `FOL.liftSubst [g], [_, k]) := getAppFnArgs f |
    throwError "expected a lifted substitution"
  let some d := numeralValue? k | throwError "expected a numerical depth"
  let (e, h) ← tailProof g (n - d)
  let p := applyTheorem `FOL.Term.subst_liftSubst_shift_outer
    [language, numeral (n - d), numeral e] [g] [h]
  let p := Proof.forallElim (.forallElim p k) x
  let subst := applyDefinition `FOL.Term.subst [language] [f]
  let u := shiftTerm (e + d) x
  let zero := applyTheorem `FOL.Term.shift_zero [language, x]
  let (v, proof) := if e + d == 0 then (x, mkEqTrans (.app subst (shiftTerm n x)) u x p zero)
    else (u, p)
  if n != 0 then return (v, proof)
  let hs := mkEqCongr subst x (shiftTerm 0 x) (mkEqSymm (shiftTerm 0 x) x zero)
  return (v, mkEqTrans (.app subst x) (.app subst (shiftTerm 0 x)) v hs proof)

private partial def mapTerm (f : Term) (variableAt : Nat → CommandElabM Result) (t : Term) :
    CommandElabM Result := do
  match getAppFnArgs t with
  | (.definition `FOL.Term.const [], [_, .definition `FOL.PRA.language.zero []]) =>
    return (t, applyTheorem `FOL.Term.subst_const
      [language, .definition `FOL.PRA.language.zero []] [f]
      [applyTheorem `FOL.PRA.isConstant_zero])
  | (.definition `FOL.Term.shift [], [_, k, arg]) =>
    let some n := numeralValue? k | throwError "expected a numerical shift"
    substOuter f n arg
  | (.definition `FOL.PRA.num [], [n]) => return (t, applyTheorem `FOL.PRA.subst_num [n] [f])
  | (.definition `FOL.Term.var [], [_, i]) =>
    let some n := numeralValue? i | throwError "expected a quoted variable index"
    let (u, h) ← variableAt n
    return (u, mkEqTrans (applyDefinition `FOL.Term.subst [language, t] [f]) (.app f i) u
      (applyTheorem `FOL.Term.subst_var [language, i] [f]) h)
  | (.definition `FOL.Term.app [], [_, j, arg]) =>
    let app x := applyDefinition `FOL.Term.app [language, j, x]
    if j == .definition `FOL.PRA.language.pair [] then
      let (.definition `pair [], [x, y]) := getAppFnArgs arg | throwError "expected pair arguments"
      let (u, hu) ← mapTerm f variableAt x
      let (v, hv) ← mapTerm f variableAt y
      return (app (applyDefinition `pair [u, v]), applyTheorem
        `FOL.Term.subst_app_two_eq [language, j, x, y, u, v] [f]
        [applyTheorem `FOL.PRA.isFunction_pair,
          applyTheorem `FOL.PRA.pair_arity, hu, hv])
    let (hj, ha) ← if j == .definition `FOL.PRA.language.succ [] then
        pure (applyTheorem `FOL.PRA.isFunction_succ, applyTheorem `FOL.PRA.succ_arity)
      else do
        let .definition `FOL.PRA.language.eval [e] := j
          | throwError "expected a first-order PRA program symbol"
        pure (applyTheorem `FOL.PRA.isFunction_eval [e],
          applyTheorem `FOL.PRA.eval_arity [e])
    let (u, h) ← mapTerm f variableAt arg
    return (app u, applyTheorem `FOL.Term.subst_app_one_eq [language, j, arg, u] [f] [hj, ha, h])
  | (.bvar .., []) => substOuter f 0 t
  | _ => throwError "expected a quoted first-order PRA term"

private def shiftedArgument (d : Nat) (x : Term) : CommandElabM Result := do
  if d == 0 then return (x, applyTheorem `FOL.Term.shift_zero [language, x])
  if x matches .bvar .. then
    let shifted := applyDefinition `FOL.Term.shift [language, numeral d, x]
    return (shifted, .forallElim .eqRefl shifted)
  let shift := applyDefinition `FOL.shiftSubst [] [language, numeral d]
  let (u, h) ← mapTerm shift (fun j =>
    pure (varTerm (j + d), .forallElim .eqRefl (varTerm (j + d)))) x
  return (u, applyTheorem `FOL.Term.shift_eq_of_subst_eq [language, numeral d, x, u] [] [h])

/-- Look for an object variable among the arguments of quoted applications. Program indices
and numeral values belong to the surrounding PRA context. -/
private partial def usesVariable (i : Nat) (t : Term) : Bool :=
  match getAppFnArgs t with
  | (.definition `FOL.Term.var [], [_, n]) => numeralValue? n == some i
  | (.definition `FOL.Term.app [], [_, j, arg]) =>
    if j == .definition `FOL.PRA.language.pair [] then
      match getAppFnArgs arg with
      | (.definition `pair [], [a, b]) => usesVariable i a || usesVariable i b
      | _ => false
    else usesVariable i arg
  | _ => false

private def liftAt (f : Term) (d : Nat) :=
  applyDefinition `FOL.liftSubst [language, numeral d] [f]

private def lookupProof (args : List Term) (offset i : Nat) (t : Term) : Proof :=
  match args, i with
  | [], j =>
    if offset == 0 then applyTheorem `FOL.shiftSubst_zero [language, numeral j]
    else .forallElim .eqRefl t
  | x :: xs, 0 => applyTheorem `FOL.consSubst_zero [] [x, substitution xs offset]
  | x :: xs, j + 1 =>
    let rest := substitution xs offset
    let h := applyTheorem `FOL.consSubst_succ [numeral j] [x, rest]
    mkEqTrans (.app (cons x rest) (numeral (j + 1))) (.app rest (numeral j)) t h
      (lookupProof xs offset j t)

private def substTerm (args : List Term) (offset d : Nat) (t : Term) : CommandElabM Result := do
  let walk (xs : List Term) (t : Term) (atArg : Nat → CommandElabM Result) := do
    let g := substitution xs offset
    let f := liftAt g d
    mapTerm f (fun i => do
      if i < d then return (varTerm i, applyTheorem `FOL.liftSubst_of_lt
        [language, numeral d, numeral i] [g] [.forallElim .eqRefl .zero])
      let j := i - d
      let (x, u, hu) ← if j < xs.length then do
          let (u, hu) ← atArg j
          pure (xs[j]!, u, hu)
        else do
          let n := j - xs.length + offset
          pure (varTerm n, varTerm (n + d),
            applyTheorem `FOL.Term.shift_var [language, numeral d, numeral n])
      return (u, applyTheorem `FOL.liftSubst_eq_of_shift_eq
        [language, numeral d, numeral i, numeral j, x, u] [g]
        [.forallElim .eqRefl (numeral i), lookupProof xs offset j x, hu])) t
  let compound (a : Term) := (getAppFnArgs a).1 == .definition `FOL.Term.app []
  let n := args.length
  unless args.any compound && (n > 1 || compound t) do
    return ← walk args t (fun i => shiftedArgument d args[i]!)
  let lhs (xs : List Term) (a : Term) :=
    applyDefinition `FOL.Term.subst [language, a] [liftAt (substitution xs offset) d]
  -- Bind the arguments once. Each lookup in the substitution then uses a variable.
  if d == 0 || (n == 1 && !usesVariable d t) then
    let xs := (List.range n).map Term.bvar
    let a := t.shift n
    let (u, h) ← walk xs a (fun i => shiftedArgument d xs[i]!)
    let mut motive := Predicate.equal (lhs xs a) u
    let mut proof := h
    for _ in args do
      let body := Predicate.lam `x motive
      proof := .forallIntro `x body proof
      motive := .all body
    let result := u.subst (fun i => if i < n then args[i]! else .bvar (i - n))
    return (result, args.reverse.foldl Proof.forallElim proof)
  -- Under a binder, occurrences of a single argument can also share its shift proof.
  let [x] := args | return ← walk args t (fun i => shiftedArgument d args[i]!)
  let (u, h) ← walk [.bvar 1] (t.shift 2) (fun _ => pure (.bvar 0, .hyp 0))
  let premise := Predicate.equal (shiftTerm d (.bvar 1)) (.bvar 0)
  let result := Predicate.equal (lhs [.bvar 1] (t.shift 2)) u
  let body := Predicate.lam `y (.imp premise result)
  let proof := Proof.forallIntro `x (.lam `x (.all body))
    (.forallIntro `y body (.impIntro `shifted premise h))
  let (y, hy) ← shiftedArgument d x
  return ((u.subst0 y.shift).subst0 x, .impElim (.forallElim (.forallElim proof x) y) hy)

-- A predicate parameter stands for an arbitrary formula. Substitute into its arguments
-- and compose the two shifts on its remaining free variables.
private def substPredicate (f g : Term) (d : Nat) (p : Term)
    (termAt : Term → CommandElabM Result) : CommandElabM Result := do
  let some (args, n) := unpack g | throwError "expected a predicate substitution"
  let (e, tail) ← tailProof f (n - d)
  let tail := applyTheorem `FOL.Term.subst_liftSubst_shiftSubst
    [language, numeral (n - d), numeral e] [f] [tail]
  let mut h := Proof.forallElim tail (numeral d)
  let mut before := shiftSubst n
  let mut after := shiftSubst (e + d)
  for x in args.reverse do
    let (u, hu) ← termAt x
    h := applyTheorem `FOL.Term.subst_consSubst_congr [language, x, u]
      [liftAt f d, before, after] [hu, h]
    before := cons x before
    after := cons u after
  let eq := applyTheorem `FOL.Formula.substWithDepth_liftSubst_subst
    [language, numeral d] [f, g, after] [h]
  return (applyDefinition `FOL.Formula.subst [language, p] [after], .forallElim eq p)

private partial def mapFormula (f : Term) (termAt : Nat → Term → CommandElabM Result)
    (d : Nat) (a : Term) : CommandElabM Result := do
  let depth := numeral d
  match getAppFnArgs a with
  | (.definition `FOL.Formula.falsum [], []) =>
    return (a, applyTheorem `FOL.Formula.substWithDepth_falsum [language, depth] [f])
  | (.definition `FOL.Formula.verum [], []) =>
    return (a, applyTheorem `FOL.Formula.substWithDepth_verum [language, depth] [f])
  | (.definition `FOL.Formula.equal [], [_, l, r]) =>
    let (u, hu) ← termAt d l
    let (v, hv) ← termAt d r
    return (applyDefinition `FOL.Formula.equal [language, u, v],
      applyTheorem `FOL.Formula.substWithDepth_equal_eq [language, l, r, depth, u, v] [f] [hu, hv])
  | (.definition `FOL.Formula.imp [], [p, q]) =>
    let (u, hu) ← mapFormula f termAt d p
    let (v, hv) ← mapFormula f termAt d q
    return (applyDefinition `FOL.Formula.imp [u, v],
      applyTheorem `FOL.Formula.substWithDepth_imp_eq [language, p, q, depth, u, v] [f] [hu, hv])
  | (.definition `FOL.Formula.conj [], [p, q]) =>
    let (u, hu) ← mapFormula f termAt d p
    let (v, hv) ← mapFormula f termAt d q
    return (applyDefinition `FOL.Formula.conj [u, v],
      applyTheorem `FOL.Formula.substWithDepth_conj_eq [language, p, q, depth, u, v] [f] [hu, hv])
  | (.definition `FOL.Formula.disj [], [p, q]) =>
    let (u, hu) ← mapFormula f termAt d p
    let (v, hv) ← mapFormula f termAt d q
    return (applyDefinition `FOL.Formula.disj [u, v],
      applyTheorem `FOL.Formula.substWithDepth_disj_eq [language, p, q, depth, u, v] [f] [hu, hv])
  | (.definition `FOL.Formula.all [], [p]) =>
    let (u, h) ← mapFormula f termAt (d + 1) p
    return (applyDefinition `FOL.Formula.all [u],
      applyTheorem `FOL.Formula.substWithDepth_all_eq [language, p, depth, u] [f] [h])
  | (.definition `FOL.Formula.ex [], [p]) =>
    let (u, h) ← mapFormula f termAt (d + 1) p
    return (applyDefinition `FOL.Formula.ex [u],
      applyTheorem `FOL.Formula.substWithDepth_ex_eq [language, p, depth, u] [f] [h])
  | (.definition `FOL.Formula.subst [g], [_, p]) =>
    let (.definition `FOL.liftSubst [outer], _) := getAppFnArgs f |
      throwError "expected a lifted formula substitution"
    substPredicate outer g d p (termAt d)
  | _ => throwError "expected a quoted first-order PRA formula"

/-- Apply a translated predicate to the given arguments, innermost variable first. -/
def substitute (a f : Term) : CommandElabM (Term × Proof) := do
  let some (args, offset) := unpack f | throwError "expected a finite substitution"
  if args.isEmpty && offset == 0 then
    return (a, applyTheorem `FOL.Formula.subst_shiftSubst_zero [language, a])
  let lift := applyDefinition `FOL.liftSubst [language] [f]
  let (u, h) ← mapFormula lift (substTerm args offset) 0 a
  return (u, applyTheorem `FOL.Formula.subst_eq_of_substWithDepth_eq [language, a, u] [f] [h])

/-- Instantiate the outer variable and lower the remaining free variables by one. -/
def instantiate (a argument : Term) : CommandElabM (Term × Proof) := do
  let f := substitution [argument] 0
  let (u, h) ← substitute a f
  let source := applyDefinition `FOL.Formula.instantiate [language, a, argument]
  let middle := applyDefinition `FOL.Formula.subst [language, a] [f]
  return (u, mkEqTrans source middle u
    (applyTheorem `FOL.Formula.instantiate_eq_subst [language, a, argument]) h)

/-- Raise each free variable of a quoted formula by one and prove the defining shift equation. -/
def shift (a : Term) : CommandElabM (Term × Proof) := do
  let f := shiftSubst 1
  let (u, h) ← substitute a f
  let source := applyDefinition `FOL.Formula.shift [language, a]
  let middle := applyDefinition `FOL.Formula.subst [language, a] [f]
  return (u, mkEqTrans source middle u (applyTheorem `FOL.Formula.shift_eq_subst [language, a]) h)

end PRAProver.Library.FOL.PRA.QuotedSubstitution
