module

public meta import PRAProver.Library.FOL.DSL.Theory
public import PRAProver.Library.FOL.Common.Theory.Decide

/-!
# Optional formula-only axiom deciders

`derive_fol_axiom_decider T` defines `T.isAxiom : Nat → Nat` and proves
`T.decidedBy_isAxiom : PredDecidedBy (FOL.IsAxiom T.isAxiomOf) T.isAxiom`. For each declared axiom,
the command builds a candidate witness from the input formula and proves that testing those
candidates decides whether any witness satisfies `T.isAxiomOf`. This construction applies when each
schema argument can be read from a known position in the formula. A theory can also define
`T.isAxiom` and prove `T.decidedBy_isAxiom` directly.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open Lean hiding Term
open Lean.Elab.Command
open PRAProver.Core
open PRAProver.Library.Tactic.Construction

private structure IndexProjection where
  theoremName : Name
  builder : Name
  arity : Nat
  argument : Nat
  project : Term
  deriving Inhabited

private initialize indexProjections :
    SimplePersistentEnvExtension IndexProjection (Array IndexProjection) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

private partial def projectionBody (constructorCall : Term) (term : Term) : Option Term := do
  if term == constructorCall then return .bvar 0
  let .app (.definition name []) arg := term | none
  return .app (.definition name []) (← projectionBody constructorCall arg)

/-- Register a checked equation such as `∀ a b, project (build a b) = a`.
The projection may be a composition of named unary functions. Axiom membership uses it to read
the selected argument and checks the entire reconstructed formula. -/
def registerAxiomIndexProjection (builder theoremName : Name) : CommandElabM Unit := do
  let env := PRAProver.Surface.CoreEnvironment.getState (← getEnv)
  let some (.theoremE theoremDecl) := env.lookup theoremName |
    throwError "expected a checked PRA theorem `{theoremName}`"
  unless theoremDecl.parameters.isEmpty do
    throwError "an index projection theorem must use universal quantifiers for its arguments"
  let mut type := Core.betaReducePredicate (← Surface.getMaxDepth) theoremDecl.type
  let mut arity := 0
  while let .all (.lam _ body) := type do
    arity := arity + 1
    type := body
  let .equal lhs (.bvar index) := type |
    throwError "an index projection theorem must equate a projection with a bound variable"
  unless index < arity do throwError "the result must be a builder argument"
  let inputs := (List.range arity).reverse.map Term.bvar
  let constructorCall := applyDefinition builder inputs
  let some body := projectionBody constructorCall lhs |
    throwError "expected a projection of `{builder}` applied to all binders in order"
  let rule : IndexProjection := ⟨theoremName, builder, arity, arity - 1 - index,
    .lam `code body⟩
  modifyEnv (indexProjections.addEntry · rule)

private partial def recoverIndex (rules : Array IndexProjection) (actuals : Array Term)
    (parameter : Nat) (index : Term) : Option (List RecoveryStep) := do
  if index == .parameter parameter then return []
  let (.definition name [], args) := getAppFnArgs index | none
  for rule in rules do
    if rule.builder == name && rule.arity == args.length then
      let arg := args[rule.argument]!
      if let some rest := recoverIndex rules actuals parameter arg then
        let values := args.map (·.instantiate actuals.toList)
        let step : RecoveryStep := ⟨rule.project, values[rule.argument]!,
          applyTheorem rule.theoremName values⟩
        return step :: rest
  none

private def tupleComponents (value : Term) : Nat → List Term
  | n + 2 =>
    match getAppFnArgs value with
    | (.definition `pair [], [lhs, rhs]) => lhs :: tupleComponents rhs (n + 1)
    | _ => []
  | 1 => [value]
  | 0 => []

private structure RecoveryContext where
  language : LanguageInfo
  actuals : Array Term
  parameter : Nat
  bound : List Name := []
  indexProjections : Array IndexProjection := #[]

private def RecoveryContext.term (ctx : RecoveryContext) (t : TermView) : CommandElabM Term :=
  encodeTemplateTerm (languageTerm ctx.language) ctx.actuals ctx.bound t

private def RecoveryContext.formula (ctx : RecoveryContext) (a : FormulaView) :
    CommandElabM Term :=
  encodeTemplate (languageTerm ctx.language) ctx.actuals ctx.bound a

private def RecoveryContext.isCanonical (ctx : RecoveryContext) (i : Nat) (args : List TermView) :
    Bool :=
  i == ctx.parameter && canonicalArguments ctx.bound args

private def familyMemberStep (prefixCount familyCount symbol family member : Term) (bound : Proof) :
    RecoveryStep := Id.run do
  let quotient := Term.lam `j (applyDefinition `div
    [applyDefinition `sub [.bvar 0, prefixCount], familyCount])
  let payload := applyDefinition `add [applyDefinition `mul [familyCount, member], family]
  let subtract := applyDefinition `sub [symbol, prefixCount]
  let division := applyDefinition `div [payload, familyCount]
  let positive := applyTheorem `lt_of_le_of_lt [.zero, family, familyCount] []
    [applyTheorem `zero_le [family], bound]
  let nonzero := applyTheorem `ne_zero_of_pos [familyCount] [] [positive]
  let subtractPrefix := applyTheorem `add_sub_self_left [prefixCount, payload]
  let proof := mkEqTrans (applyProjection quotient symbol) division member
    (mkEqCongr (.lam `n (applyDefinition `div [.bvar 0, familyCount]))
      subtract payload subtractPrefix)
    (applyTheorem `div_mul_add_of_lt [familyCount, member, family] [] [nonzero, bound])
  return ⟨quotient, member, proof⟩

private inductive FamilyKind where
  | constant
  | function
  | relation

private def RecoveryContext.member (ctx : RecoveryContext) (kind : FamilyKind) (i : Nat)
    (packed : Term) (args : List TermView := []) :
    CommandElabM (Option (List RecoveryStep)) := do
  let language := ctx.language
  let L := languageTerm language
  let families := match kind with
    | .constant => language.constantFamilies
    | .function => language.functionFamilies
    | .relation => language.relationFamilies
  let components := tupleComponents packed families[i]!.indexArity
  let recoverComponent (component : Term) :=
    recoverIndex ctx.indexProjections ctx.actuals ctx.parameter component
  let some (position, recovery) := components.zipIdx.findSome? (fun (component, position) =>
    (recoverComponent component).map fun path => (position, path)) | return none
  let family := numeral i
  let values := components.map (·.instantiate ctx.actuals.toList)
  let member := tupleCode values
  let (symbol, prefixCount, familyCount) := match kind with
    | .constant =>
      (`FOL.Language.constantFamilyMember, `FOL.Language.constants,
        `FOL.Language.constantFamilyCount)
    | .function =>
      (`FOL.Language.functionFamilyMember, `FOL.Language.functionCount,
        `FOL.Language.functionFamilyCount)
    | .relation =>
      (`FOL.Language.relationFamilyMember, `FOL.Language.relationCount,
        `FOL.Language.relationFamilyCount)
  let j := applyDefinition symbol [L, family, member]
  let prefixCount := applyDefinition prefixCount [L]
  let familyCount := applyDefinition familyCount [L]
  let arguments := tupleCode (← args.mapM ctx.term)
  unless i < families.size do throwError "invalid family number"
  let bound := language.familyBound (match kind with
    | .constant => .constant
    | .function => .function
    | .relation => .relation) i
  let step := match kind with
    | .constant =>
      ⟨applyDefinition `FOL.Term.constantIndex [L], j,
        applyTheorem `FOL.Term.constantIndex_const_of_le [L, j] []
          [applyTheorem `le_add_right [prefixCount,
            applyDefinition `add [applyDefinition `mul [familyCount, member], family]]]⟩
    | .function =>
      let head := applyDefinition `FOL.Term.head
        [L, applyDefinition `FOL.Term.app [L, j, arguments]]
      let isFunction := applyTheorem `FOL.Language.isFunction_familyMember [L, family, member] []
        [bound]
      let pred := applyDefinition `pred
      let next := Term.app .succ j
      ⟨.lam `t (applyDefinition `pred [applyDefinition `FOL.Term.head [L, .bvar 0]]), j,
        mkEqTrans (.app pred head) (.app pred next) j
          (mkEqCongr pred head next (applyTheorem `FOL.Term.head_app [L, j, arguments] []
            [isFunction]))
          (applyTheorem `pred_succ [j])⟩
    | .relation =>
      let isRelation := applyTheorem `FOL.Language.isRelation_familyMember [L, family, member] []
        [bound]
      ⟨applyDefinition `FOL.Formula.relationIndex [L], j,
        applyTheorem `FOL.Formula.relationIndex_rel [L, j, arguments] [] [isRelation]⟩
  return some (step :: familyMemberStep prefixCount familyCount j family member bound ::
    (tupleSteps position values ++ recovery))

mutual

private partial def RecoveryContext.inTerm (ctx : RecoveryContext) (t : TermView) :
    CommandElabM (Option (List RecoveryStep)) := do
  let L := languageTerm ctx.language
  match t with
  | .parameter i args =>
    return if ctx.isCanonical i args then some [] else none
  | .indexedConst i k => ctx.member .constant i k
  | .app i args =>
    ctx.inSymbolArguments false args (numeral i) do
      let some (name, _) := ctx.language.functions[i]? | throwError "invalid function number"
      return applyTheorem (ctx.language.symbolTheorem "isFunction_" name)
  | .indexedApp i k args =>
    if let some steps ← ctx.member .function i k args then return some steps
    let member := k.instantiate ctx.actuals.toList
    let symbol := applyDefinition `FOL.Language.functionFamilyMember [L, numeral i, member]
    ctx.inSymbolArguments false args symbol do
      let some family := ctx.language.functionFamilies[i]? | throwError "invalid family number"
      return .forallElim
        (applyTheorem (ctx.language.symbolTheorem "isFunction_" family.name)) member
  | _ => return none

private partial def RecoveryContext.inArguments (ctx : RecoveryContext) (args : List TermView) :
    CommandElabM (Option (Nat × List RecoveryStep)) := do
  for (arg, i) in args.zipIdx do
    if let some steps ← ctx.inTerm arg then return some (i, steps)
  return none

private partial def RecoveryContext.inSymbolArguments (ctx : RecoveryContext) (isRelation : Bool)
    (args : List TermView) (symbol : Term) (belongs : CommandElabM Proof) :
    CommandElabM (Option (List RecoveryStep)) := do
  let some (i, path) ← ctx.inArguments args | return none
  let L := languageTerm ctx.language
  let values ← args.mapM ctx.term
  let tuple := tupleCode values
  let (projection, equation) := if isRelation then
    (`FOL.Formula.arg, `FOL.Formula.arg_rel) else (`FOL.Term.arg, `FOL.Term.arg_app)
  let step : RecoveryStep := ⟨applyDefinition projection [L], tuple,
    applyTheorem equation [L, symbol, tuple] [] [← belongs]⟩
  return some (step :: (tupleSteps i values ++ path))

end

private partial def RecoveryContext.inFormula (ctx : RecoveryContext) (a : FormulaView) :
    CommandElabM (Option (List RecoveryStep)) := do
  let L := languageTerm ctx.language
  let arg := applyDefinition `FOL.Formula.arg [L]
  match a with
  | .parameter i args => return if ctx.isCanonical i args then some [] else none
  | .equal t u =>
    let some (i, path) ← ctx.inArguments [t, u] | return none
    let lhs ← ctx.term t
    let rhs ← ctx.term u
    let step : RecoveryStep := ⟨arg, tupleCode [lhs, rhs],
      applyTheorem `FOL.Formula.arg_equal [L, lhs, rhs]⟩
    return some (step :: pairStep lhs rhs (i == 1) :: path)
  | .imp a b =>
    let antecedent ← ctx.inFormula a
    let path ← if antecedent.isSome then pure antecedent else ctx.inFormula b
    let some path := path | return none
    let lhs ← ctx.formula a
    let rhs ← ctx.formula b
    let step : RecoveryStep := ⟨arg, tupleCode [lhs, rhs],
      applyTheorem `FOL.Formula.arg_imp [L, lhs, rhs]⟩
    return some (step :: pairStep lhs rhs antecedent.isNone :: path)
  | .conj a b =>
    let antecedent ← ctx.inFormula a
    let path ← if antecedent.isSome then pure antecedent else ctx.inFormula b
    let some path := path | return none
    let lhs ← ctx.formula a
    let rhs ← ctx.formula b
    let step : RecoveryStep := ⟨arg, tupleCode [lhs, rhs],
      applyTheorem `FOL.Formula.arg_conj [L, lhs, rhs]⟩
    return some (step :: pairStep lhs rhs antecedent.isNone :: path)
  | .disj a b =>
    let antecedent ← ctx.inFormula a
    let path ← if antecedent.isSome then pure antecedent else ctx.inFormula b
    let some path := path | return none
    let lhs ← ctx.formula a
    let rhs ← ctx.formula b
    let step : RecoveryStep := ⟨arg, tupleCode [lhs, rhs],
      applyTheorem `FOL.Formula.arg_disj [L, lhs, rhs]⟩
    return some (step :: pairStep lhs rhs antecedent.isNone :: path)
  | .all x a =>
    let inner := { ctx with bound := x :: ctx.bound }
    let some path ← inner.inFormula a | return none
    let value ← inner.formula a
    let step : RecoveryStep := ⟨arg, value, applyTheorem `FOL.Formula.arg_all [L, value]⟩
    return some (step :: path)
  | .ex x a =>
    let inner := { ctx with bound := x :: ctx.bound }
    let some path ← inner.inFormula a | return none
    let value ← inner.formula a
    let step : RecoveryStep := ⟨arg, value, applyTheorem `FOL.Formula.arg_ex [L, value]⟩
    return some (step :: path)
  | .relation i args =>
    ctx.inSymbolArguments true args (numeral i) do
      let some (name, _) := ctx.language.relations[i]? | throwError "invalid relation number"
      return applyTheorem (ctx.language.symbolTheorem "isRelation_" name)
  | .indexedRelation i k args =>
    if let some steps ← ctx.member .relation i k args then return some steps
    let member := k.instantiate ctx.actuals.toList
    let symbol := applyDefinition `FOL.Language.relationFamilyMember [L, numeral i, member]
    ctx.inSymbolArguments true args symbol do
      let some family := ctx.language.relationFamilies[i]? | throwError "invalid family number"
      return .forallElim
        (applyTheorem (ctx.language.symbolTheorem "isRelation_" family.name)) member
  | _ => return none

private def tupleRoundTrip (payload : Term) : (n : Nat) → Proof
  | 0 | 1 => .forallElim .eqRefl payload
  | n + 2 =>
    let a := applyDefinition `unpairLeft [payload]
    let b := applyDefinition `unpairRight [payload]
    let rest := tupleCode (decodedArgs b (n + 1))
    mkEqTrans (tupleCode [a, rest]) (tupleCode [a, b]) payload
      (mkEqCongr (.lam `v (tupleCode [a.shift, .bvar 0])) rest b (tupleRoundTrip b (n + 1)))
      (applyTheorem `pair_unpair [payload])

/-- `BranchDecision` bundles one axiom branch `matrix` (with the formula `F` at variable `1` and the
witness `w` at variable `0`), a formula-only test `test` in `F`, a proof `boolean` that `matrix`
takes boolean values for every `w`, and a proof `decision` that `test` decides `∃ w, matrix = 1`. -/
private structure BranchDecision where
  matrix : Term
  test : Term
  boolean : Proof
  decision : Proof

private def branchBool (matrix : Term) (proof : Proof) : Proof :=
  .forallIntro `w (.lam `w (.app (.definition `IsBool [] []) matrix)) proof

private def decideBranch (T : TheoryInfo) (index : Nat) : CommandElabM BranchDecision := do
  let info := T.axioms[index]!
  let F := Term.bvar 1
  let w := Term.bvar 0
  let payload := applyDefinition `unpairRight [w]
  let values := (decodedArgs payload info.parameters.size).toArray
  let matrix := axiomBranch T.name info index F w
  let [tag, shape] := (getAppFnArgs matrix).2 | throwError "expected an axiom branch"
  let paths ← (List.range values.size).mapM fun i => do
    let ctx : RecoveryContext := {
      language := T.language, actuals := values, parameter := i
      indexProjections := indexProjections.getState (← getEnv) }
    let some path ← ctx.inFormula info.template |
      throwError "cannot derive a decider for {T.name}.{info.name}: \
        could not recover parameter {info.parameters[i]!.name} from the formula"
    pure path
  let idx := numeral index
  let build := fun args => tupleCode [idx, tupleCode args]
  let candidate := fun a => build (paths.map (recover a))
  let args := (getAppFnArgs tag).2
  let tagEq := applyTheorem `FOL.AxiomDecider.tag_eq (args ++ [shape]) [] [.hyp 0]
  let unique ← if values.isEmpty then pure (mkEqSymm w (candidate F) tagEq) else do
    let instanceCode := applyDefinition (info.formulaName T.name) values.toList
    let equation := match info.guard? with
      | none => applyTheorem `FOL.AxiomDecider.formula_eq [tag, F, instanceCode] [] [.hyp 0]
      | some g => applyTheorem `FOL.AxiomDecider.guarded_formula_eq
          [tag, F, instanceCode, applyDefinition `eqb [applyGuard g values.toList, numeral 1]]
          [] [.hyp 0]
    let argsEq := reconstruct build values (paths.map (recover instanceCode)).toArray
      (paths.map (proveRecovery instanceCode)).toArray
    let packed := tupleCode values.toList
    let roundTrip := mkEqCongr (applyDefinition `pair [idx]) packed payload
      (tupleRoundTrip payload values.size)
    let tagValue := applyDefinition `unpairLeft [w]
    let wEq := mkEqCongr (.lam `t (tupleCode [.bvar 0, payload.shift])) idx tagValue
      (mkEqSymm tagValue idx tagEq)
    pure <| mkEqTrans (candidate F) (candidate instanceCode) w
      (mkEqCongr (.lam `F (candidate (.bvar 0))) F instanceCode equation)
      (mkEqTrans (candidate instanceCode) (build values.toList) w argsEq
        (mkEqTrans (build values.toList) (tupleCode [idx, payload]) w roundTrip
          (mkEqTrans (tupleCode [idx, payload]) (tupleCode [tagValue, payload]) w wEq
            (applyTheorem `pair_unpair [w]))))
  let eqOne := Predicate.equal matrix (numeral 1)
  let motive := Predicate.lam `w (.imp eqOne (.equal (candidate F) w))
  let c := candidate (.bvar 0)
  return ⟨matrix, applyDefinition `eqb [matrix.subst0 c, numeral 1],
    branchBool matrix (applyTheorem `band_bool [tag, shape]),
    applyTheorem `FOL.AxiomDecider.candidate [c] [.lam `w matrix]
      [.forallIntro `w motive (.impIntro `accepted eqOne unique)]⟩

private def unionDecision (a b : BranchDecision) : BranchDecision :=
  let matrix := applyDefinition `bor [a.matrix, b.matrix]
  ⟨matrix, applyDefinition `bor [a.test, b.test],
    branchBool matrix (applyTheorem `bor_bool [a.matrix, b.matrix]),
    applyTheorem `FOL.AxiomDecider.union [a.test, b.test] [.lam `w a.matrix, .lam `w b.matrix]
      [a.boolean, b.boolean, a.decision, b.decision]⟩

private def deriveDecider (name : Ident) : CommandElabM Unit := do
  let T ← findTheory name.getId
  let mut d : BranchDecision := ⟨.zero, .zero,
    branchBool .zero (applyTheorem `FOL.AxiomDecider.zero_bool),
    applyTheorem `FOL.AxiomDecider.empty⟩
  for i in ((List.range T.axioms.size).drop T.inherited).reverse do
    d := unionDecision (← decideBranch T i) d
  if let some parent := T.parent then
    let matrix := applyDefinition (parent ++ `isAxiomOf) [.bvar 1, .bvar 0]
    let env := Surface.CoreEnvironment.getState (← getEnv)
    let some (.function f) := env.lookup (parent ++ `isAxiomOf) | throwError "unknown parent"
    let .lam _ (.lam _ body) := f.body | throwError "expected a binary axiom check"
    let boolean := if body == .zero then applyTheorem `FOL.AxiomDecider.zero_bool
      else applyTheorem `bor_bool (getAppFnArgs body).2
    d := unionDecision ⟨matrix, applyDefinition (parent ++ `isAxiom) [.bvar 0],
      branchBool matrix boolean, applyTheorem (parent ++ `decidedBy_isAxiom) [.bvar 0]⟩ d
  let testName := T.name ++ `isAxiom
  let test := applyDefinition testName
  let membership := Predicate.definition `FOL.IsAxiom [applyDefinition (T.name ++ `isAxiomOf)] []
  let goal := Predicate.definition `PredDecidedBy [test] [membership]
  let motive := Predicate.lam `F (.definition `DecidedBy [.app test (.bvar 0)]
    [.app membership (.bvar 0)])
  publishChecked (.function ⟨testName, [], 1, .lam `F d.test⟩) name
  publishChecked (.theoremE ⟨T.name ++ `decidedBy_isAxiom, [], goal,
    .forallIntro `F motive d.decision⟩) name

syntax (name := deriveAxiomDecider) "derive_fol_axiom_decider " ident : praDecl

@[command_elab PRAProver.Surface.praEntry]
def elaborateAxiomDecider : CommandElab := fun stx => do
  let `(praDecl| derive_fol_axiom_decider $n:ident) := stx[0] | Lean.Elab.throwUnsupportedSyntax
  deriveDecider n

end PRAProver.Library.FOL.DSL
