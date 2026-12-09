module

public import PRAProver.Library.FOL.Common.Theory
public meta import PRAProver.Library.FOL.DSL.Schema

/-!
# Language and theory declarations

Source declarations produce numerical PRA definitions. Frontend metadata records symbol names,
axiom templates, and their syntax parameters for subsequent proof elaboration.
Relation declarations require positive arity; `relation P of 0` is rejected.
A fixed axiom given by a named sentence uses that sentence's PRA code directly. A compound
axiom gets a `.formula` declaration whose body refers to the definitions used in the axiom.
An extension tests the parent's witness checker `Parent.isAxiomOf` together with its new axioms.
`T.isAxiomOf_of_parent` is a checked PRA proof that any formula and witness accepted by the parent
checker are also accepted by `T.isAxiomOf`.
The docstring of an axiom ends with the axiom as written in first-order syntax. It documents the
axiom theorem `T.ax` and, for a compound axiom, the formula constructor `T.ax.formula`.

- `TheoryInfo` stores the language, named axioms, and formula schemas used by the frontend.
- `declareLanguage` elaborates symbol declarations into the numerical language definition and
  proves the symbol counts, memberships, and arities of the language: `constants_language`,
  `functionCount_language`, `relationCount_language`, the three family counts,
  `isConstant_c`, `isFunction_f` with `f_arity`, `isRelation_R` with `R_arity`, and for a
  family `F`, `isFunction_F` and `F_arity` quantified over the member.
- `declareTheory` elaborates axioms and formula schemas into the witness checker `T.isAxiomOf`, and
  proves each axiom `ax` of the theory as the theorem `T.ax : ∀ ps, r → T ⊢ A`, where `ps` are
  the parameters of the axiom and `r` its restriction. Tactics apply axioms through these
  theorems, like any other theorem with first-order parameters.
-/

public meta section

namespace PRAProver.Library.FOL.DSL

open PRAProver.Library.Tactic.Construction

open Lean hiding Term

open Lean.Elab.Command

open Lean.Elab (throwUnsupportedSyntax)

open PRAProver.Core

structure TheoryInfo where
  name : Name
  language : LanguageInfo
  axioms : Array AxiomInfo := #[]
  parent : Option Name := none
  inherited : Nat := 0
  addedAxioms : Array Term := #[]
  deriving Inhabited

initialize theories : SimplePersistentEnvExtension TheoryInfo (Array TheoryInfo) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

/-- Look up the full theory name stored in a parent link or a registered inclusion. -/
def findTheoryByName (name : Name) : CommandElabM TheoryInfo := do
  let some T := (theories.getState (← getEnv)).find? (·.name == name) |
    throwError "unknown first-order theory `{name}`"
  return T

def findTheory (name : Name) : CommandElabM TheoryInfo := do
  let name := name.eraseMacroScopes
  let resolved ← PRAProver.Surface.resolveDeclaration?
    (PRAProver.Surface.CoreEnvironment.getState (← getEnv)) (name ++ `isAxiomOf)
  match (theories.getState (← getEnv)).find? (fun T =>
      resolved.any (·.name == T.name ++ `isAxiomOf)) with
  | some T => pure T
  | none => throwError "unknown first-order theory `{name}`"

/-- Attach hover and definition info for theory `T` at `stx`. -/
def TheoryInfo.addSourceInfo (T : TheoryInfo) (stx : Syntax) : CommandElabM Unit :=
  addFOLNameInfo stx (T.name ++ `isAxiomOf) s!"{T.name} : theory over {T.language.name}"

/-- The numerical axiom test used in a provability goal. -/
def TheoryInfo.axiomTest (T : TheoryInfo) : Term :=
  T.addedAxioms.foldl (fun test a => applyDefinition `FOL.withAxiom [a] [test])
    (applyDefinition (T.name ++ `isAxiomOf))

/-- Read the named theory and its successive additional axioms from a numerical test. -/
partial def theoryOfTest? (L test : Term) : CommandElabM (Option TheoryInfo) := do
  if let (.definition `FOL.withAxiom [base], [a]) := getAppFnArgs test then
    let some T ← theoryOfTest? L base | return none
    return some { T with addedAxioms := T.addedAxioms.push a }
  return (theories.getState (← getEnv)).find? fun T =>
    L == languageTerm T.language && test == T.axiomTest

/-- A checked proof that every theorem of one named theory is provable in another. -/
structure SubtheoryRule where
  source : Name
  target : Name
  theoremName : Name
  deriving Inhabited

initialize subtheoryRules : SimplePersistentEnvExtension SubtheoryRule (Array SubtheoryRule) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun entries => entries.foldl (· ++ ·) #[]
  }

private def registerSubtheory (id : Ident) : CommandElabM Unit := do
  let env := Surface.CoreEnvironment.getState (← getEnv)
  let some (.theoremE thm) ← Surface.resolveDeclaration? env id.getId.eraseMacroScopes |
    throwErrorAt id "expected a checked PRA subtheory theorem"
  let .definition `FOL.Subtheory [L, src, dst] [] := thm.type |
    throwErrorAt id "expected a theorem of the form Subtheory L S.isAxiomOf T.isAxiomOf"
  let some S ← theoryOfTest? L src | throwErrorAt id "unknown source theory"
  let some T ← theoryOfTest? L dst | throwErrorAt id "unknown target theory"
  unless thm.parameters.isEmpty && S.addedAxioms.isEmpty && T.addedAxioms.isEmpty do
    throwErrorAt id "expected an unconditional subtheory theorem between two named theories"
  addFOLDeclarationInfo id thm.name
  modifyEnv (subtheoryRules.addEntry · ⟨S.name, T.name, thm.name⟩)

/-- The names of the index parameters of a family, in declaration order. -/
private def familyIndexNames (indices : Array (TSyntax ``folFamilyIndex)) :
    CommandElabM (List Name) := do
  let mut seen : List Name := []
  for index in indices do
    let `(folFamilyIndex| ($ns:ident* : Nat)) := index | throwUnsupportedSyntax
    for n in ns do
      let name := n.getId.eraseMacroScopes
      if seen.contains name then throwErrorAt n "duplicate index parameter `{name}`"
      seen := name :: seen
  return seen.reverse

private partial def sequenceLength (xs : Term) : Nat × Proof :=
  match getAppFnArgs xs with
  | (.definition `Sequence.cons [], [x, tail]) =>
    let (n, proof) := sequenceLength tail
    let length := applyDefinition `Sequence.length [xs]
    let tailLength := applyDefinition `Sequence.length [tail]
    (n + 1, mkEqTrans length (.app .succ tailLength) (numeral (n + 1))
      (applyTheorem `Sequence.length_cons [x, tail])
      (mkEqCongr .succ tailLength (numeral n) proof))
  | _ => (0, applyTheorem `Sequence.length_nil)

/-- A proof of `Sequence.get xs i = entry` for the entry at index `i` of a cons sequence. -/
private partial def sequenceGet (xs : Term) (i : Nat) (entry : Term) : Proof :=
  match getAppFnArgs xs, i with
  | (.definition `Sequence.cons [], [x, tail]), 0 => applyTheorem `Sequence.get_cons_zero [x, tail]
  | (.definition `Sequence.cons [], [x, tail]), i + 1 =>
    mkEqTrans (applyDefinition `Sequence.get [xs, numeral (i + 1)])
      (applyDefinition `Sequence.get [tail, numeral i]) entry
      (applyTheorem `Sequence.get_cons_succ [x, tail, numeral i]) (sequenceGet tail i entry)
  | _, _ => .forallElim .eqRefl entry

private def ltPredicate (a b : Term) : Predicate :=
  .app (.app (.definition `LT [] []) a) b

/-- From `count = n`, a proof of `i < count` when `i < n` holds for the numerals. -/
private def ltOfCount (i : Nat) (count : Term) (n : Nat) (countEq : Proof) : Proof :=
  let motive := Predicate.lam `n (ltPredicate (numeral i) (.bvar 0))
  let transport := Proof.forallElim (Proof.forallElim (.eqSubst motive) (numeral n)) count
  .impElim (.impElim transport (mkEqSymm count (numeral n) countEq)) (.forallElim .eqRefl .zero)

private def symbolPredicate (name : Name) (L j : Term) : Predicate :=
  .app (.app (.definition name [] []) L) j

/-- Prove the counts, memberships, and arities of a declared language from its definition. -/
private def publishLanguageTheorems (L : LanguageInfo) (fields : List Term) (source : Syntax) :
    CommandElabM Unit := do
  let language := languageTerm L
  let publish (name : Name) (type : Predicate) (proof : Proof) : CommandElabM Unit :=
    publishChecked (.theoremE ⟨L.name ++ name, [], type, proof⟩) source
  let count (name : Name) (count projection : Name) (entry : Term) (equation : Name) :
      CommandElabM (Nat × Proof) := do
    let total := applyDefinition count [language]
    let (n, lengthProof) := sequenceLength entry
    let proof := mkEqTrans total (applyDefinition `Sequence.length [entry]) (numeral n)
      (mkEqCongr (applyDefinition `Sequence.length) (applyDefinition projection [language])
        entry (applyTheorem equation fields)) lengthProof
    publish name (.equal total (numeral n)) proof
    return (n, proof)
  -- Counts.
  let constants := applyDefinition `FOL.Language.constants [language]
  let constantsEq := applyTheorem `FOL.Language.constants_make fields
  publish `constants_language (.equal constants (numeral L.constants.size)) constantsEq
  let (_, functionCountEq) ← count `functionCount_language `FOL.Language.functionCount
    `FOL.Language.functions fields[1]! `FOL.Language.functions_make
  let (_, relationCountEq) ← count `relationCount_language `FOL.Language.relationCount
    `FOL.Language.relations fields[2]! `FOL.Language.relations_make
  let constantFamilyCount := applyDefinition `FOL.Language.constantFamilyCount [language]
  let constantFamilyCountEq := applyTheorem `FOL.Language.constantFamilyCount_make fields
  publish `constantFamilyCount_language
    (.equal constantFamilyCount (numeral L.constantFamilies.size)) constantFamilyCountEq
  let (_, functionFamilyCountEq) ← count `functionFamilyCount_language
    `FOL.Language.functionFamilyCount `FOL.Language.functionFamilies fields[4]!
    `FOL.Language.functionFamilies_make
  let (_, relationFamilyCountEq) ← count `relationFamilyCount_language
    `FOL.Language.relationFamilyCount `FOL.Language.relationFamilies fields[5]!
    `FOL.Language.relationFamilies_make
  -- Ordinary symbols.
  for (name, i) in L.constants.toList.zipIdx do
    let lt := ltOfCount i constants L.constants.size constantsEq
    publish (Name.mkSimple ("isConstant_" ++ name.toString))
      (symbolPredicate `FOL.Language.IsConstant language (L.symbolTerm .constant i))
      (applyTheorem `FOL.Language.isConstant_of_lt [language, numeral i] [] [lt])
  let symbols (kind : SymbolKind) (entries : Array (Name × Nat)) (sequence : Term)
      (countTerm : Name)
      (countEq : Proof) (membership arityDef symbolArity membershipOfLt arityOfLt
        projection projectionEq : Name) (label : String) : CommandElabM Unit := do
    let total := applyDefinition countTerm [language]
    for ((name, arity), i) in entries.toList.zipIdx do
      let lt := ltOfCount i total entries.size countEq
      -- The statements name the symbol; the proofs are about its number, which is its value.
      publish (Name.mkSimple (label ++ name.toString))
        (symbolPredicate membership language (L.symbolTerm kind i))
        (applyTheorem membershipOfLt [language, numeral i] [] [lt])
      -- `symbolArity L i = arityDef L i = S (get sequence i) = arity`.
      let entry := applyDefinition `Sequence.get [applyDefinition projection [language], numeral i]
      let stored := applyDefinition `Sequence.get [sequence, numeral i]
      let getProof := mkEqTrans entry stored (numeral (arity - 1))
        (mkEqCongr (.lam `xs (applyDefinition `Sequence.get [.bvar 0, numeral i]))
          (applyDefinition projection [language]) sequence (applyTheorem projectionEq fields))
        (sequenceGet sequence i (numeral (arity - 1)))
      let arityProof := mkEqCongr .succ entry (numeral (arity - 1)) getProof
      publish (Name.mkSimple (name.toString ++ "_arity"))
        (.equal (applyDefinition symbolArity [language, L.symbolTerm kind i]) (numeral arity))
        (mkEqTrans (applyDefinition symbolArity [language, numeral i])
          (applyDefinition arityDef [language, numeral i]) (numeral arity)
          (applyTheorem arityOfLt [language, numeral i] [] [lt]) arityProof)
  symbols .function L.functions fields[1]! `FOL.Language.functionCount
    functionCountEq `FOL.Language.IsFunction `FOL.Language.functionArity
    `FOL.Language.functionSymbolArity `FOL.Language.isFunction_of_lt
    `FOL.Language.functionSymbolArity_of_lt `FOL.Language.functions `FOL.Language.functions_make
    "isFunction_"
  symbols .relation L.relations fields[2]! `FOL.Language.relationCount
    relationCountEq `FOL.Language.IsRelation `FOL.Language.relationArity
    `FOL.Language.relationSymbolArity `FOL.Language.isRelation_of_lt
    `FOL.Language.relationSymbolArity_of_lt `FOL.Language.relations `FOL.Language.relations_make
    "isRelation_"
  -- Families: membership and arity of every member.
  for (family, i) in L.constantFamilies.toList.zipIdx do
    let pos := ltOfCount 0 constantFamilyCount L.constantFamilies.size constantFamilyCountEq
    let member := applyDefinition `FOL.Language.constantFamilyMember [language, numeral i, .bvar 0]
    let motive := Predicate.lam `k (symbolPredicate `FOL.Language.IsConstant language
      (L.memberTerm .constant i (.bvar 0)))
    publish (Name.mkSimple ("isConstant_" ++ family.name.toString)) (.all motive)
      (.forallIntro `k motive (applyTheorem `FOL.Language.isConstant_of_constantFamilyCount_pos
        [language, member] [] [pos]))
  let families (kind : SymbolKind) (entries : Array FamilyInfo) (sequence : Term)
      (countTerm : Name)
      (countEq : Proof) (memberDef membership familyArity symbolArity membershipOfMember
        arityOfMember projection projectionEq : Name) (label : String) : CommandElabM Unit := do
    let total := applyDefinition countTerm [language]
    for (family, i) in entries.toList.zipIdx do
      let lt := ltOfCount i total entries.size countEq
      let member := applyDefinition memberDef [language, numeral i, .bvar 0]
      -- With one index the statements name the member; several indices stay packed in `k`.
      let named := L.memberTerm kind i (.bvar 0)
      let motive := Predicate.lam `k (symbolPredicate membership language named)
      publish (Name.mkSimple (label ++ family.name.toString)) (.all motive)
        (.forallIntro `k motive
          (applyTheorem membershipOfMember [language, numeral i, .bvar 0] [] [lt]))
      let entry := applyDefinition `Sequence.get [applyDefinition projection [language], numeral i]
      let stored := applyDefinition `Sequence.get [sequence, numeral i]
      let getProof := mkEqTrans entry stored (numeral (family.arity - 1))
        (mkEqCongr (.lam `xs (applyDefinition `Sequence.get [.bvar 0, numeral i]))
          (applyDefinition projection [language]) sequence (applyTheorem projectionEq fields))
        (sequenceGet sequence i (numeral (family.arity - 1)))
      let arityProof := mkEqCongr .succ entry (numeral (family.arity - 1)) getProof
      let arityMotive := Predicate.lam `k
        (.equal (applyDefinition symbolArity [language, named]) (numeral family.arity))
      publish (Name.mkSimple (family.name.toString ++ "_arity")) (.all arityMotive)
        (.forallIntro `k arityMotive
          (mkEqTrans (applyDefinition symbolArity [language, member])
            (applyDefinition familyArity [language, numeral i]) (numeral family.arity)
            (applyTheorem arityOfMember [language, numeral i, .bvar 0] [] [lt]) arityProof))
  families .function L.functionFamilies fields[4]! `FOL.Language.functionFamilyCount
    functionFamilyCountEq
    `FOL.Language.functionFamilyMember `FOL.Language.IsFunction `FOL.Language.functionFamilyArity
    `FOL.Language.functionSymbolArity `FOL.Language.isFunction_familyMember
    `FOL.Language.functionSymbolArity_familyMember `FOL.Language.functionFamilies
    `FOL.Language.functionFamilies_make "isFunction_"
  families .relation L.relationFamilies fields[5]! `FOL.Language.relationFamilyCount
    relationFamilyCountEq
    `FOL.Language.relationFamilyMember `FOL.Language.IsRelation `FOL.Language.relationFamilyArity
    `FOL.Language.relationSymbolArity `FOL.Language.isRelation_familyMember
    `FOL.Language.relationSymbolArity_familyMember `FOL.Language.relationFamilies
    `FOL.Language.relationFamilies_make "isRelation_"

/-- Define the number of every symbol of the language under the symbol's name: a constant
`L.language.c`, `L.language.f`, or `L.language.R` for an ordinary symbol, and a function of the
indices for a family, which returns the number of the member. Terms and formulas refer to a
symbol through its definition, so their codes show the name of the symbol. -/
private def publishSymbolDefinitions (L : LanguageInfo) (sources : Array (Name × Syntax)) :
    CommandElabM Unit := do
  let language := languageTerm L
  for (kind, label) in [(SymbolKind.constant, "constant"), (.function, "function"),
      (.relation, "relation")] do
    let names : Array Name := match kind with
      | .constant => L.constants
      | .function => L.functions.map (·.1)
      | .relation => L.relations.map (·.1)
    for (name, i) in names.toList.zipIdx do
      let source := (sources.find? (·.1 == name)).map (·.2) |>.getD .missing
      publishChecked (.function ⟨L.symbolName name, [], 0, numeral i⟩) source
        (some s!"The number of the {label} symbol `{name}` in `{L.name}.language`.")
      let arity := if kind == .relation then L.relations[i]!.2
        else if kind == .function then L.functions[i]!.2 else 0
      L.addSymbolInfo source name kind arity (isBinder := true)
      PRAProver.Surface.addOutlineInfo source (L.name ++ name)
        (if kind == .constant then .constant else .function)
    for (family, i) in (L.families kind).toList.zipIdx do
      let source := (sources.find? (·.1 == family.name)).map (·.2) |>.getD .missing
      let parameters := family.indexNames.map fun index =>
        (⟨0, ⟨index, false⟩⟩ : Core.FunctionParameter)
      let indices := (List.range family.indexArity).map Term.parameter
      publishChecked (.function ⟨L.symbolName family.name, parameters, 0,
        applyDefinition kind.memberFunction [language, numeral i, tupleCode indices]⟩) source
        (some s!"The number of a member of the {label} family `{family.name}` in \
          `{L.name}.language`, selected by its indices.")
      L.addSymbolInfo source family.name kind family.arity (isBinder := true)
      PRAProver.Surface.addOutlineInfo source (L.name ++ family.name) .function

def declareLanguage (name : Name) (entries : Array Syntax) (source : Syntax)
    (doc? : Option String := none) (head : Syntax := .missing) : CommandElabM Unit := do
  let mut L : LanguageInfo := { name := (← getCurrNamespace) ++ name }
  let mut sources : Array (Name × Syntax) := #[]
  for s in entries do
    let (n, k, isRelation, indexNames) ← match s with
      | `(folSymbol| constant $n:ident) => pure (n, 0, false, [])
      | `(folSymbol| function $n:ident of $k:num) =>
        pure (n, k.getNat, false, [])
      | `(folSymbol| relation $n:ident of $k:num) =>
        pure (n, k.getNat, true, [])
      | `(folSymbol| $n:ident $indices:folFamilyIndex* : constant) =>
        pure (n, 0, false, ← familyIndexNames indices)
      | `(folSymbol| $n:ident $indices:folFamilyIndex* : function of $k:num) =>
        if k.getNat == 0 then throwErrorAt s "function families must have positive arity"
        pure (n, k.getNat, false, ← familyIndexNames indices)
      | `(folSymbol| $n:ident $indices:folFamilyIndex* : relation of $k:num) =>
        pure (n, k.getNat, true, ← familyIndexNames indices)
      | _ => throwError "unexpected symbol syntax {repr s}"
    let ref := n
    let n := ref.getId.eraseMacroScopes
    let indexArity := indexNames.length
    if sources.any (·.1 == n) then throwErrorAt s "duplicate symbol `{n}`"
    sources := sources.push (n, ref)
    if isRelation then
      if k == 0 then throwErrorAt s "relation symbols must have positive arity"
      if indexArity == 0 then L := { L with relations := L.relations.push (n, k) }
      else
        L := { L with relationFamilies := L.relationFamilies.push ⟨n, k, indexArity, indexNames⟩ }
    else if indexArity != 0 && k == 0 then
      L := { L with constantFamilies := L.constantFamilies.push ⟨n, 0, indexArity, indexNames⟩ }
    else if indexArity != 0 then
      L := { L with functionFamilies := L.functionFamilies.push ⟨n, k, indexArity, indexNames⟩ }
    else if k == 0 then L := { L with constants := L.constants.push n }
    else L := { L with functions := L.functions.push (n, k) }
  let fields := [numeral L.constants.size,
    sequenceCode (L.functions.toList.map (fun (_, k) => numeral (k - 1))),
    sequenceCode (L.relations.toList.map (fun (_, k) => numeral (k - 1))),
    numeral L.constantFamilies.size,
    sequenceCode (L.functionFamilies.toList.map (fun f => numeral (f.arity - 1))),
    sequenceCode (L.relationFamilies.toList.map (fun f => numeral (f.arity - 1)))]
  publishChecked (.function ⟨L.name ++ `language, [], 0,
    applyDefinition `FOL.Language.make fields⟩) (if head.isMissing then source else head) doc?
  L.addSourceInfo head
  PRAProver.Surface.addOutlineInfo head L.name .namespace
  publishSymbolDefinitions L sources
  publishLanguageTheorems L fields source
  modifyEnv (languages.addEntry · L)

/-- Publish the theorem `T.ax : ∀ ps, r → T ⊢ A` for an axiom declared by the theory: the
instance of the axiom at its parameters is a member of the axiom set, so it is provable. The
statement writes the instance out as the template at the parameters. An inherited axiom keeps
the theorem of the theory that declared it. -/
private def publishAxiomTheorem (T : TheoryInfo) (index : Nat) (source : Syntax) :
    CommandElabM Unit := do
  let info := T.axioms[index]!
  let L := languageTerm T.language
  let theory := applyDefinition (T.name ++ `isAxiomOf)
  let axiomName := T.name ++ info.name
  let values := (List.range info.parameters.size).map Term.parameter
  let statement ← encodeTemplate L values.toArray [] info.template
  let type : Predicate := .app (.definition `FOL.Provable [L, theory] []) statement
  let instanceCode := applyDefinition (info.formulaName T.name) values
  let witness := tupleCode [numeral index, tupleCode values]
  let membership ← proveAxiomBranch T.name info index values
  let mut branches := (List.range T.axioms.size).drop T.inherited |>.toArray.map fun i =>
    axiomBranch T.name T.axioms[i]! i instanceCode witness
  let mut branchIndex := index - T.inherited
  if let some parent := T.parent then
    branches := #[applyDefinition (parent ++ `isAxiomOf) [instanceCode, witness]] ++ branches
    branchIndex := branchIndex + 1
  let tail (start : Nat) := (branches.toList.drop start).foldr
    (fun a b => applyDefinition `bor [a, b]) (numeral 0)
  let mut accepted := applyTheorem `bor_eq_one_of_left_eq_one
    [branches[branchIndex]!, tail (branchIndex + 1)] [] [membership]
  for j in (List.range branchIndex).reverse do
    accepted := applyTheorem `bor_eq_one_of_right_eq_one [branches[j]!, tail (j + 1)] []
      [accepted]
  let proof := applyTheorem `FOL.Provable.hypothesis [instanceCode, witness] [L, theory] [accepted]
  let (type, proof) := match info.guard? with
    | none => (type, proof)
    | some guard =>
      let premise := Predicate.equal (applyGuard guard values) (numeral 1)
      (.imp premise type, .impIntro `h premise proof)
  let parameters := info.parameters.toList.map fun p => Parameter.function p.name 0
  publishChecked (.theoremE ⟨axiomName, parameters, type, proof⟩) source info.doc?
  modifyEnv (theoremParameters.addEntry · (axiomName, info.parameters))

def declareTheory (name lang : Name) (parent : Option Name) (entries : Array Syntax)
    (source : Syntax) (doc? : Option String := none) (head : Syntax := .missing)
    (languageRef : Syntax := .missing) (parentRef : Syntax := .missing) : CommandElabM Unit := do
  let L ← findLanguage lang
  L.addSourceInfo languageRef
  let mut T : TheoryInfo := { name := (← getCurrNamespace) ++ name, language := L }
  if let some parent := parent then
    let P ← findTheory parent
    P.addSourceInfo parentRef
    unless P.language.name == L.name do throwError "the parent theory uses a different language"
    T := { T with axioms := P.axioms, parent := some P.name, inherited := P.axioms.size }
  let mut sources : Array Syntax := #[]
  for s in entries do
    match s with
    | `(folAxiom| $[$doc:docComment]? axiom $n:ident $ps:praParam* $[assuming $guard:praExpr]?
        := $a:folFormula) =>
      let axiomName := n.getId.eraseMacroScopes
      let doc? ← documentationWithSource (← doc.mapM getDocStringText) axiomName s
      if T.axioms.any (fun entry => entry.name == axiomName) then throwErrorAt n "duplicate axiom"
      let mut parameters : Array SyntaxParameter := #[]
      let mut numericalBinders := #[]
      for p in ps do
        let `(praParam| ($ids:ident* : $type:praExpr)) := p | throwUnsupportedSyntax
        let numeric := match type with | `(praExpr| Nat) => true | _ => false
        let kind ← if numeric then pure SyntaxKind.nat else do
          let some (formula, arity) := syntaxParameterType? type |
            throwErrorAt type "an axiom parameter must have a Nat, term, or formula type"
          pure (.syntax formula arity)
        if numeric then numericalBinders := numericalBinders.push p
        for id in ids do
          let name := id.getId.eraseMacroScopes
          if parameters.any (·.name == name) then throwErrorAt id "duplicate axiom parameter"
          parameters := parameters.push ⟨name, kind⟩
      let sourceBinders := syntaxSourceBinders ps parameters
      for (ref, kind) in sourceBinders do addFOLBinderInfo ref kind (declaration := true)
      let template ← withFOLSourceBinders sourceBinders <|
        parseFormula L [] a parameters.toList (useDefinitions := true)
          (numericalBinders := numericalBinders)
      sources := sources.push n
      let guard? ← elaborateAxiomGuard ps guard
      T := { T with
        axioms := T.axioms.push { name := axiomName, parameters, template, guard?, doc? } }
    | _ => throwUnsupportedSyntax
  let A := Term.bvar 1
  let w := Term.bvar 0
  let indices := (List.range T.axioms.size).drop T.inherited
  for (i, ref) in indices.zip sources.toList do
    compileAxiomFormula T.name (languageTerm L) T.axioms[i]! ref
  let branches := indices.foldr (fun i rest =>
    applyDefinition `bor [axiomBranch T.name T.axioms[i]! i A w, rest]) (numeral 0)
  let body := if let some parent := T.parent then
    applyDefinition `bor [applyDefinition (parent ++ `isAxiomOf) [A, w], branches] else branches
  publishChecked (.function ⟨T.name ++ `isAxiomOf, [], 2, .lam `A (.lam `w body)⟩)
    (if head.isMissing then source else head) doc?
  T.addSourceInfo head
  PRAProver.Surface.addOutlineInfo head T.name .namespace
  if let some parent := T.parent then
    let parentTest := applyDefinition (parent ++ `isAxiomOf) [A, w]
    let premise := Predicate.equal parentTest (numeral 1)
    let conclusion := Predicate.equal (applyDefinition (T.name ++ `isAxiomOf) [A, w]) (numeral 1)
    let proof := applyTheorem `bor_eq_one_of_left_eq_one [parentTest, branches] [] [.hyp 0]
    let inner := Predicate.lam `w (.imp premise conclusion)
    let outer := Predicate.lam `A (.all inner)
    publishChecked (.theoremE ⟨T.name ++ `isAxiomOf_of_parent, [], .all outer,
      .forallIntro `A outer (.forallIntro `w inner (.impIntro `h premise proof))⟩) source
  for (index, ref) in indices.zip sources.toList do publishAxiomTheorem T index ref
  modifyEnv (theories.addEntry · T)
  for (index, ref) in indices.zip sources.toList do
    let name := T.name ++ T.axioms[index]!.name
    addFOLDeclarationInfo ref name (isBinder := true)
    PRAProver.Surface.addOutlineInfo ref name .constant

@[command_elab PRAProver.Surface.praEntry]
def elaborateFOLDeclarations : CommandElab := fun stx => do
  let (doc?, entry) ← match stx[0] with
    | `(praDecl| $doc:docComment $decl:praDecl) =>
      pure (some (← getDocStringText doc), decl.raw)
    | entry => pure (none, entry)
  match entry with
  | `(praDecl| register_fol_subtheory $id:ident) => registerSubtheory id
  | `(praDecl| fol_language $n:ident where $ss:folSymbolSeq) =>
    declareLanguage n.getId.eraseMacroScopes ss.raw[0].getSepArgs entry doc? n
  | `(praDecl| fol_theory $n:ident over $L:ident $[extends $P:ident]?
      where $ss:folAxiomSeq) =>
    declareTheory n.getId.eraseMacroScopes L.getId.eraseMacroScopes
      (P.map (·.getId.eraseMacroScopes)) ss.raw[0].getSepArgs entry doc? n L
      (P.map (·.raw) |>.getD .missing)
  | _ => throwUnsupportedSyntax

end PRAProver.Library.FOL.DSL
