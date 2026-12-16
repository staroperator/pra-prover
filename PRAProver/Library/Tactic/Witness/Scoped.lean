module

public meta import PRAProver.Library.Tactic.Witness.Compiler
public meta import PRAProver.Library.Tactic.Induction

/-!
# Scoped extraction of numerical witnesses

When an induction step uses an existential fact `h : ∃ p, Q p` that does not depend on the
induction variable, `h` can be opened once before the induction so that every step reuses the same
witness `p`. Scoped extraction does this even when `h` appears inside existential helpers called by
the step proof.

- `extract_scoped_witness step` compiles the proof of `step` with additional numerical parameters
  for shared facts. For `step : ∀ x, ∃ y, R x y` and one shared fact `h : ∃ p, Q p`, it publishes
  `step.scopedWitness (p : Nat) : Nat → Nat` and
  `step.scopedWitness_correct (p : Nat) : Q p → ∀ x, R x (step.scopedWitness p x)`.
  Both declarations are checked by the PRA core checker, and the specification holds for any `p`
  satisfying `Q p`.
- `obtain_witness f, hf from step` opens `h` in the current proof and specializes the compiled
  pair. In the resulting goal, `f` is defined as `step.scopedWitness p` and `hf` proves
  `∀ x, R x (f x)`. The completed proof eliminates `h` to bind `p` and discharges `Q p` in
  `step.scopedWitness_correct`. Multiple bindings in one `obtain_witness` call share a single
  opening of each common fact, including across modules.

## Choosing fixed inputs

Scoped extraction reuses any ordinary witnesses already published by `extract_witness`. For other
theorem references in the proof and its existential helpers, it captures facts of the form
`h(t₁, …, tₙ) : ∃ p, Q p` when `Q` is quantifier-free, the reference takes no predicate arguments,
and every `tᵢ` is fixed across steps.

A fixed argument is built from closed terms and the leading numerical declaration parameters of the
step. A helper theorem keeps whichever leading numerical parameters its caller passes unchanged in
the same positions. Variables bound by universal quantifiers in the theorem statement are treated as
varying at each step.

References to the same theorem with structurally equal argument lists share one parameter (for
example, `h 0` and `h 1` receive separate parameters). Captured facts are ordered by first
appearance in the proof traversal, and each helper takes only the parameters it uses.

## Using the commands

Inside a `pra` block:

```lean
extract_scoped_witness left_step right_step

theorem both : ∀ x, ∃ a, R x a := by
  obtain_witness
    leftFn, leftCorrect from left_step
    rightFn, rightCorrect from right_step
  intro x
  exact ⟨leftFn x, leftCorrect x⟩
```

For a step `step (x : Nat) : ∀ y, ∃ p, R x y p`, the command `obtain_witness (t) f, hf from step`
opens the shared facts at `x = t` and binds `hf : ∀ y, R t y (f y)`. The argument `t` applies to
all bindings in the command. For theorems with function or predicate parameters, callers use
`scopedWitness` and `scopedWitness_correct` directly, passing the original parameters before the
fixed witnesses.
-/

public meta section

namespace PRAProver.Library.Tactic.Witness.Scoped

open Lean Elab Command PRAProver.Core PRAProver.Surface
open PRAProver.Library.Tactic.Construction

private structure Ref where
  name : Name
  fs : List PRAProver.Core.Term
  ps : List Predicate
  deriving BEq, Hashable, Inhabited

private partial def fixedTerm (fixed depth : Nat) : PRAProver.Core.Term → Bool
  | .bvar i => i < depth
  | .parameter i => i < fixed
  | .lam _ b => fixedTerm fixed (depth + 1) b
  | .app a b | .primrec a b => fixedTerm fixed depth a && fixedTerm fixed depth b
  | .definition _ fs => fs.all (fixedTerm fixed depth)
  | .zero | .succ => true

private def refs (p : Proof) (acc : List Ref) : List Ref :=
  match p with
  | .theoremE n fs ps => ⟨n, fs, ps⟩ :: acc
  | .impElim p q | .andIntro p q => refs p (refs q acc)
  | .forallElim p _ | .forallIntro _ _ p | .impIntro _ _ p | .ascribe _ p
  | .existsIntro _ _ p => refs p acc
  | _ => acc

private def replaceRefs (use : Nat → Ref → CommandElabM Proof) (d : Nat)
    (p : Proof) : CommandElabM Proof := do
  match p with
  | .theoremE n fs ps => use d ⟨n, fs, ps⟩
  | .impIntro n a p => return .impIntro n a (← replaceRefs use (d + 1) p)
  | .impElim p q => return .impElim (← replaceRefs use d p) (← replaceRefs use d q)
  | .andIntro p q => return .andIntro (← replaceRefs use d p) (← replaceRefs use d q)
  | .forallIntro n a p => return .forallIntro n a (← replaceRefs use d p)
  | .forallElim p a => return .forallElim (← replaceRefs use d p) a
  | .existsIntro a t p => return .existsIntro a t (← replaceRefs use d p)
  | .ascribe a p => return .ascribe a (← replaceRefs use d p)
  | p => return p

private structure Rule where
  root : Name
  inputs : List Ref
  deriving Inhabited

private def Rule.program (r : Rule) := r.root ++ `scopedWitness

private def Rule.specification (r : Rule) := r.root ++ `scopedWitness_correct

-- Only the public rules need to cross module boundaries.
private initialize scopedRules : SimplePersistentEnvExtension Rule (NameMap Rule) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s r => s.insert r.root r
    addImportedFn := fun s => s.foldl (init := {}) fun acc rs =>
      rs.foldl (init := acc) fun acc r => acc.insert r.root r }

private structure Tables where
  eligible : NameMap Bool := {}
  motives : Std.HashMap Ref Predicate := {}
  helpers : Std.HashMap (Name × Nat) (Option Rule) := {}
  deriving Inhabited

private abbrev CompileM := StateRefT Tables CommandElabM

private def env : CommandElabM PRAProver.Core.Environment :=
  return CoreEnvironment.getState (← getEnv)

private def capture (r : Ref) (d : TheoremDefinition) (fixed : Nat) : CompileM Bool := do
  unless r.ps.isEmpty && r.fs.all (fixedTerm fixed 0) do return false
  if (← get).motives.contains r then return true
  let e ← env
  let .ok (.ex motive) := whnfPredicate 1024 e (d.type.instantiate r.fs []) | return false
  let .ok ⟨1, .qf⟩ := inferPredicate 1024 e { functions := List.replicate fixed 0 }
      motive | return false
  modify fun s => { s with motives := s.motives.insert r motive }
  return true

private def eligible (d : TheoremDefinition) : CompileM Bool := do
  if let some ok := (← get).eligible.find? d.name then return ok
  let ok ← Compiler.hasExistentialResult { functions := d.functions, predicates := d.predicates }
    d.type
  modify fun s => { s with eligible := s.eligible.insert d.name ok }
  return ok

-- Helpers can use the initial parameters passed unchanged by the caller. These parameters
-- have the same indices in the helper's fixed facts and in the calling theorem.
private def commonPrefix (fixed : Nat) (args : List Core.Term) : Nat :=
  ((args.take fixed).zipIdx.takeWhile fun (t, i) => t == .parameter i).length

private def fixedCount (source : TheoremDefinition) : Nat :=
  (source.functions.takeWhile (· == 0)).length

-- The same helper can receive fixed numbers in one call and varying arguments in another.
-- Each `(name, fixed)` variant is cached under the first new root of the command.
private partial def compileRule (roots : List Name) (source : TheoremDefinition)
    (fixed : Nat) : CompileM (Option Rule) := do
  if let some rule := (← get).helpers[(source.name, fixed)]? then return rule
  let e ← env
  let mut inputs : List Ref := []
  let mut children : Std.HashMap Ref Rule := {}
  let mut captures : Std.HashSet Ref := {}
  for r in (refs source.body []).eraseDups do
    let some (.theoremE d) := e.lookup r.name | continue
    if ← Compiler.hasPublishedWitness r.name then continue
    unless ← eligible d do continue
    if ← capture r d fixed then
      captures := captures.insert r
      unless inputs.contains r do inputs := inputs ++ [r]
    else if let some child ← compileRule roots d (commonPrefix fixed r.fs) then
      children := children.insert r child
      for fact in child.inputs do unless inputs.contains fact do inputs := inputs ++ [fact]
  -- A helper with no fixed inputs can follow the ordinary compiler's sharing policy.
  let requested := roots.contains source.name && fixed == fixedCount source
  if !requested && inputs.isEmpty then
    modify fun s => { s with helpers := s.helpers.insert (source.name, fixed) none }
    return none
  let helper := roots.head! ++ `scopedWitness ++ source.name
  let root := if requested then source.name else if fixed == 0 then helper else helper.num fixed
  let rule : Rule := ⟨root, inputs⟩
  let motives := (← get).motives
  let number := fun r => PRAProver.Core.Term.parameter (source.functions.length + inputs.idxOf r)
  let hyp := fun depth r => Proof.hyp (depth + (inputs.length - 1 - inputs.idxOf r))
  let rewrite := fun depth r => do
    if captures.contains r then return .existsIntro motives[r]! (number r) (hyp depth r)
    if let some child := children[r]? then
      let some (.theoremE d) := e.lookup r.name | throwError "missing theorem {r.name}"
      let fs := r.fs ++ child.inputs.map number
      let pr := child.inputs.foldl (fun p n => .impElim p (hyp depth n))
        (Proof.theoremE child.specification fs r.ps)
      return ← Compiler.reconstruct (d.type.instantiate r.fs r.ps)
        (applyDefinition child.program [] fs) pr
    return .theoremE r.name r.fs r.ps
  let body ← if inputs.isEmpty then pure source.body else replaceRefs rewrite 0 source.body
  let parameters := source.parameters ++ (List.range inputs.length).map fun i =>
    Parameter.function (Name.mkSimple s!"fixed{i}") 0
  let premises := inputs.map fun r => Predicate.app motives[r]! (number r)
  try
    Compiler.compileWithPremises rule.program rule.specification parameters premises
      source.type body
  catch err => throwError "scoped extraction of `{source.name}`: {err.toMessageData}"
  modify fun s => { s with helpers := s.helpers.insert (source.name, fixed) (some rule) }
  return some rule

/-- Compile each theorem with shared witnesses for facts fixed across the induction. -/
syntax (name := scopedCmd) "extract_scoped_witness" (ppSpace colGt ident)+ : praDecl

private def sourceTheorem (n : Ident) : CommandElabM TheoremDefinition := withRef n do
  let some (.theoremE d) ← resolveDeclaration? (← env) n.getId |
    throwError "expected a PRA theorem, got `{n}`"
  return d

@[command_elab PRAProver.Surface.praEntry] def elabScoped : CommandElab := fun stx => do
  let `(praDecl| extract_scoped_witness $names:ident*) := stx[0] | throwUnsupportedSyntax
  let mut pending : Array (Ident × TheoremDefinition) := #[]
  for n in names do
    let d ← sourceTheorem n
    if (scopedRules.getState (← getEnv)).contains d.name then continue
    unless pending.any (fun (_, t) => t.name == d.name) do pending := pending.push (n, d)
  let roots := pending.toList.map (·.2.name)
  (do
    for ((n : Ident), d) in pending do withRef n.raw do
      let some rule ← compileRule roots d (fixedCount d) |
        throwError "missing scoped rule for `{n}`"
      modifyEnv (scopedRules.addEntry · rule)).run' ({} : Tables)

open PRAProver.Surface.Tactic

declare_syntax_cat scopedBinding
syntax ident ", " ident " from " ident : scopedBinding

/-- Open shared facts once, then bind the specialized programs and their correctness proofs. -/
syntax (name := scopedTac) "obtain_witness" (" (" praExpr,+ ")")?
  (ppLine colGt scopedBinding)+ : praTactic

/-- Instantiate the correctness theorem at the numerical arguments and strip the implications for
its fixed premises, returning the formula proved by the local correctness hypothesis. -/
private def specializedSpec (r : Rule) (type : Predicate) (numbers : List Core.Term) :
    CommandElabM Predicate := do
  let mut p := type.instantiate numbers []
  for _ in r.inputs do
    let .imp _ body := p | throwError "missing fixed premise in `{r.specification}`"
    p := body
  return p

private abbrev MP := Metavariable.Proof
private abbrev MF := Metavariable.Predicate

/-- Wrap `proof` in nested existential eliminations for `facts`. Inside `proof`, the bound witness
variables and their hypotheses appear in reverse `facts` order (innermost at de Bruijn index `0`).
-/
private def openFacts (target : MF) (facts : List (MF × MP)) (proof : MP) : MP :=
  match facts with
  | [] => proof
  | (motive, value) :: rest =>
    let premise : MF := .app motive.shift (.bvar 0)
    let branch := openFacts target.shift rest proof
    .impElim (.impElim (.existsElim motive target) value)
      (.forallIntro `p (.lam `p (.imp premise target.shift)) (.impIntro `hp premise branch))

@[pra_tactic scopedTac] def elabObtain : Tactic := fun stx => do
  let `(praTactic| obtain_witness $[($args:praExpr,*)]? $bs:scopedBinding*) :=
    stx | throwUnsupportedSyntax
  let actuals ← (args.map (·.getElems.toList) |>.getD []).mapM fun arg => do
    let .ok t := Metavariable.Frontend.completeTerm (← elaborateTerm arg) |
      throwErrorAt arg "expected a numerical argument without unknowns"
    return t
  let rules ← bs.mapM fun b => do
    let `(scopedBinding| $w:ident, $h:ident from $n:ident) := b | throwUnsupportedSyntax
    let d ← sourceTheorem n
    let some rule := (scopedRules.getState (← getEnv)).find? d.name |
      throwErrorAt n "no scoped witness for `{d.name}`; use `extract_scoped_witness` first"
    unless d.functions == List.replicate actuals.length 0 && d.predicates.isEmpty do
      throwErrorAt n "the supplied numbers must match the declaration parameters of `{d.name}`"
    return (w, h, rule)
  let reserved := rules.toList.flatMap fun (w, h, _) => [w.getId, h.getId]
  unless reserved.eraseDups.length == reserved.length do
    throwError "give each witness and correctness proof a distinct name"
  let goal ← getGoal
  let inputs := (rules.toList.flatMap (·.2.2.inputs)).eraseDups
  let mut facts : Array (MF × MP) := #[]
  for r in inputs do
    let some (.theoremE d) := goal.environment.lookup r.name | throwError "missing fact `{r.name}`"
    let fs := r.fs.map (fun t => t.instantiate actuals)
    let .ok (.ex motive) := whnfPredicate goal.maxDepth goal.environment
        (d.type.instantiate fs r.ps) | throwError "expected existential fact `{r.name}`"
    -- Each earlier existential introduces one variable before this fact is opened.
    let args := fs.map (fun t => Metavariable.Term.ofCore (t.shift facts.size))
    facts := facts.push (.ofCore (motive.shift facts.size), .theoremE r.name args [])
  let mut bindings := inputs.toArray.map fun _ => Binding.variable .anonymous
  let mut proofs : List MP := []
  for (w, h, rule) in rules do
    let some (.theoremE d) := goal.environment.lookup rule.specification |
      throwError "missing specification"
    let indices := rule.inputs.map fun r => inputs.length - 1 - inputs.idxOf r
    let values := actuals.map (·.shift inputs.length) ++ indices.map Core.Term.bvar
    let numbers := values.map Metavariable.Term.ofCore
    bindings := bindings.push (.definition w.getId (.definition rule.program numbers) w)
    let type ← specializedSpec rule d.type values
    bindings := bindings.push (.hypothesis h.getId (.ofCore type) h)
    proofs := indices.foldl (fun pr i => .impElim pr (.hyp i))
      (Metavariable.Proof.theoremE rule.specification numbers []) :: proofs
  let ctx ← read
  let old ← mainGoal
  let (next, hole) ← ctx.openGoal old goal.target bindings.toList
  -- The new goal already binds the witness definitions. Substitute the specialized correctness
  -- proofs for the new hypotheses and shift outer hypotheses past the existential eliminations.
  let inner := hole.subst Metavariable.Term.bvar
    (fun i => proofs[i]?.getD (.hyp (i - proofs.length + inputs.length)))
  ctx.assign old (openFacts goal.target facts.toList inner)
  modify fun rest => next :: rest.drop 1

end PRAProver.Library.Tactic.Witness.Scoped
