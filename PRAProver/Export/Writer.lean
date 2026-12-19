module

public meta import PRAProver.Surface.Environment
public meta import PRAProver.Export.Specification

/-!
# PRA specifications and object files

`run` reads a module's own elaborated Core declarations from Lean's persistent environment and
writes its specification and object file. Specifications contain definition bodies and theorem
statements. Object files also contain theorem proofs. Each object record lists the nodes
of one declaration in dependency order. A child can appear in several rows by reference.
The last row gives the declaration that the reader checks.
-/

open Lean PRAProver PRAProver.Core PRAProver.Surface

meta section

namespace PRAProver.Export

private partial def varint (n : Nat) (out : ByteArray) : ByteArray :=
  if n < 128 then out.push n.toUInt8
  else varint (n / 128) (out.push ((n % 128 + 128).toUInt8))

-- The object format assigns consecutive bytes starting at 2 in this order.
private inductive Atom where
  | name | binder | sig | qf | prop | funparam | predparam
  | tvar | tparam | zero | succ | tlam | tapp | recursor | tdef
  | falseE | trueE | eq | imp | and | or | all | ex | pparam | plam | papp | pdef
  | hyp | trueIntro | thm | impIntro | impElim | andIntro | andLeft | andRight
  | orLeft | orRight | orElim | falseElim | forallIntro | forallElim | existsIntro | existsElim
  | ascribe | refl | subst | succNeZero | succInj | lem | ind | function | predicate | theoremE

private inductive Field where
  | num (n : Nat)
  | str (s : String)
  | atom (tag : Atom)
  | ref (index : Nat)
  deriving Inhabited

private structure Buffer where
  bytes : ByteArray := {}
  count : Nat := 0
  saved : Std.HashMap (UInt8 × USize) Nat := {}
  deriving Inhabited

private abbrev Emit := StateM Buffer Field

-- Numbers and strings carry their own values. A reference counts rows backwards from
-- the preceding row, so a nearby child usually needs just one byte.
private def row (fields : List Field) : Emit := fun buf =>
  let count := buf.count
  let bytes := fields.foldl (init := varint fields.length buf.bytes) fun out field =>
    match field with
    | .num n => varint n (out.push 0)
    | .str s => varint s.utf8ByteSize (out.push 1) ++ s.toUTF8
    | .atom a => out.push (2 + a.ctorIdx).toUInt8
    | .ref i => varint (64 + (count - (i + 1))) out
  (.ref count, { buf with bytes, count := count + 1 })

private def node (tag : Atom) (fields : List Field) : Emit := row (.atom tag :: fields)

-- The declaration keeps its nodes alive during export. Different types can share the same
-- runtime representation, so each type has a separate key.
private unsafe def shared (kind : UInt8) (x : α) (write : Emit) : Emit := do
  let key := (kind, ptrAddrUnsafe x)
  if let some i := (← get).saved[key]? then return .ref i
  let result ← write
  modify fun buf => { buf with saved := buf.saved.insert key (buf.count - 1) }
  return result

private def nameParts : Name → List Field → List Field
  | .anonymous, parts => parts
  | .str n s, parts => nameParts n (.str s :: parts)
  | .num n i, parts => nameParts n (.num i :: parts)

private unsafe def name (n : Name) : Emit := shared 3 n (node .name (nameParts n []))

private unsafe def binder (b : Core.BinderInfo) : Emit := do
  node .binder [← name b.name, .num (if b.isImplicit then 1 else 0)]

private def sig (s : PredicateSignature) : Emit :=
  node .sig [.num s.arity, .atom (if s.sort == .qf then .qf else .prop)]

private def list (emit : α → Emit) (xs : List α) : Emit := do row (← xs.mapM emit)

private unsafe def params (ps : List Parameter) : Emit := list (fun
  | .function b k => do node .funparam [← binder b, .num k]
  | .predicate b s => do node .predparam [← binder b, ← sig s]) ps

private unsafe def term (x : Core.Term) : Emit := shared 0 x do
  match x with
    | .bvar i => node .tvar [.num i]
    | .parameter i => node .tparam [.num i]
    | .zero => node .zero []
    | .succ => node .succ []
    | .lam n b => node .tlam [← name n, ← term b]
    | .app f a => node .tapp [← term f, ← term a]
    | .primrec b s => node .recursor [← term b, ← term s]
    | .definition n fs => node .tdef [← name n, ← list term fs]

private unsafe def pred (x : Predicate) : Emit := shared 1 x do
  match x with
    | .false => node .falseE []
    | .true => node .trueE []
    | .equal a b => node .eq [← term a, ← term b]
    | .imp a b => node .imp [← pred a, ← pred b]
    | .and a b => node .and [← pred a, ← pred b]
    | .or a b => node .or [← pred a, ← pred b]
    | .all p => node .all [← pred p]
    | .ex p => node .ex [← pred p]
    | .parameter i => node .pparam [.num i]
    | .lam b p => node .plam [← binder b, ← pred p]
    | .app p a => node .papp [← pred p, ← term a]
    | .definition n fs ps => node .pdef [← name n, ← list term fs, ← list pred ps]

private unsafe def proof (x : Proof) : Emit := shared 2 x do
  match x with
    | .hyp i => node .hyp [.num i]
    | .trueIntro => node .trueIntro []
    | .theoremE n fs ps => node .thm [← name n, ← list term fs, ← list pred ps]
    | .impIntro n a b => node .impIntro [← name n, ← pred a, ← proof b]
    | .impElim f a => node .impElim [← proof f, ← proof a]
    | .andIntro a b => node .andIntro [← proof a, ← proof b]
    | .andLeft a b => node .andLeft [← pred a, ← pred b]
    | .andRight a b => node .andRight [← pred a, ← pred b]
    | .orLeft a b => node .orLeft [← pred a, ← pred b]
    | .orRight a b => node .orRight [← pred a, ← pred b]
    | .orElim a b c => node .orElim [← pred a, ← pred b, ← pred c]
    | .falseElim a => node .falseElim [← pred a]
    | .forallIntro n m b => node .forallIntro [← name n, ← pred m, ← proof b]
    | .forallElim p t => node .forallElim [← proof p, ← term t]
    | .existsIntro m w p => node .existsIntro [← pred m, ← term w, ← proof p]
    | .existsElim a b => node .existsElim [← pred a, ← pred b]
    | .ascribe t p => node .ascribe [← pred t, ← proof p]
    | .eqRefl => node .refl []
    | .eqSubst a => node .subst [← pred a]
    | .succNeZero => node .succNeZero []
    | .succInj => node .succInj []
    | .lem p => node .lem [← pred p]
    | .induction a => node .ind [← pred a]

/-- Encode a declaration, including a theorem's proof, as an object record. -/
private unsafe def encodeDeclaration : Core.Declaration → Emit
  | .function d => do
    node .function [← name d.name, ← params d.parameterSignature, .num d.arity, ← term d.body]
  | .predicate d => do
    node .predicate [← name d.name, ← params d.parameters, ← sig d.signature, ← pred d.body]
  | .theoremE d => do
    node .theoremE [← name d.name, ← params d.parameters, ← pred d.type, ← proof d.body]

private unsafe def writeModule (dir : System.FilePath) (owner : Name)
    (decls : Array Core.Declaration) : IO Unit := do
  let specPath := modToFilePath dir owner "pra"
  let objectPath := modToFilePath dir owner "prao"
  if decls.isEmpty then
    for path in [specPath, objectPath] do
      if ← path.pathExists then IO.FS.removeFile path
  else
    if let some parent := specPath.parent then IO.FS.createDirAll parent
    let specTemporary := specPath.addExtension "tmp"
    let objectTemporary := objectPath.addExtension "tmp"
    do
      let spec ← IO.FS.Handle.mk specTemporary .write
      let object ← IO.FS.Handle.mk objectTemporary .write
      object.write "PRAD".toUTF8
      for d in decls do
        spec.putStrLn ((Specification.declaration d).pretty 100)
        spec.putStrLn ""
        let bytes := (encodeDeclaration d {}).2.bytes
        object.write (varint bytes.size {})
        object.write bytes
    IO.FS.rename specTemporary specPath
    IO.FS.rename objectTemporary objectPath

private unsafe def moduleDeclarations (owner : Name) : IO (Array Core.Declaration) := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := owner }] {} (loadExts := false)
  let mut declarations := #[]
  for i in [:env.header.modules.size] do
    for entry in CoreEnvironment.getModuleEntries env i do
      if entry.owner == owner then declarations := declarations ++ entry.declarations
  return declarations

/-- Write a module's specification and object file, and record whether a pair was written.
Lake schedules imported modules separately, including modules reached through private imports. -/
public unsafe def run (args : List String) : IO Unit := do
  let (directory, result, owner, declarations) ← match args with
    | ["module", directory, result, name] => do
      let owner := name.toName
      pure (directory, result, owner, ← moduleDeclarations owner)
    | _ => throw (IO.userError
        "usage: export module DIRECTORY RESULT MODULE")
  writeModule directory owner declarations
  let result := System.FilePath.mk result
  if let some parent := result.parent then IO.FS.createDirAll parent
  let temporary := result.addExtension "tmp"
  IO.FS.writeFile temporary (if declarations.isEmpty then "" else owner.toString ++ "\n")
  IO.FS.rename temporary result

end PRAProver.Export
