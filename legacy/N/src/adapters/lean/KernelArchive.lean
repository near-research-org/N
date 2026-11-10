module
public import Lean
public import Lean.Meta.Sym.ExprPtr

public section

/-! Structural reader for lean-kernel-environment-v1. No mathematical library is
imported. Every expression field, universe, binder annotation and metadata
value is restored; malformed rows and forward DAG references are rejected. -/
namespace N1LeanArchive
open Lean

/-- The installation prefix of the running Lean. `findSysroot` asks whichever `lean` comes
first on `PATH` (often an elan proxy for another toolchain), whose `Init` would not match this
kernel. `LEAN_SYSROOT` still takes precedence. -/
def leanSysroot : IO System.FilePath := do
  if let some root ← IO.getEnv "LEAN_SYSROOT" then
    return root
  let executable ← IO.appPath
  match executable.parent.bind (·.parent) with
  | some root => return root
  | none => throw <| IO.userError s!"Cannot locate the Lean installation of {executable}"

private def array (j : Json) (size : Nat) : Except String (Array Json) := do
  let a ← j.getArr?
  if a.size != size then throw s!"Expected row of size {size}, got {a.size}"
  return a

private def requireSome (value : Option α) (error : String) : Except String α :=
  match value with
  | some value => .ok value
  | none => .error error

private def field (a : Array Json) (i : Nat) : Except String Json :=
  requireSome (a[i]?) s!"Missing field {i}"

private def natAt (a : Array Json) (i : Nat) : Except String Nat := do
  (← field a i).getNat?

private def boolAt (a : Array Json) (i : Nat) : Except String Bool := do
  (← field a i).getBool?

private def refAt (values : Array α) (a : Array Json) (i : Nat) : Except String α := do
  let index ← natAt a i
  requireSome (values[index]?) s!"Invalid or forward reference {index} (table size {values.size})"

private def refs (values : Array α) (j : Json) : Except String (List α) := do
  (← j.getArr?).toList.mapM fun item => do
    let index ← item.getNat?
    requireSome (values[index]?) s!"Invalid reference {index} (table size {values.size})"

def readNames (j : Json) : Except String (Array Name) := do
  let mut names := #[]
  for item in ← j.getArr? do
    let a ← item.getArr?
    let tag ← natAt a 0
    let name ← match tag with
      | 0 => do let _ ← array item 1; pure .anonymous
      | 1 => do let _ ← array item 3; pure <| .str (← refAt names a 1) (← (← field a 2).getStr?)
      | 2 => do let _ ← array item 3; pure <| .num (← refAt names a 1) (← natAt a 2)
      | _ => throw s!"Invalid Name tag {tag}"
    names := names.push name
  return names

def readLevels (names : Array Name) (j : Json) : Except String (Array Level) := do
  let mut levels := #[]
  for item in ← j.getArr? do
    let a ← item.getArr?
    let tag ← natAt a 0
    let level ← match tag with
      | 0 => do let _ ← array item 1; pure .zero
      | 1 => do let _ ← array item 2; pure <| .succ (← refAt levels a 1)
      | 2 => do let _ ← array item 3; pure <| .max (← refAt levels a 1) (← refAt levels a 2)
      | 3 => do let _ ← array item 3; pure <| .imax (← refAt levels a 1) (← refAt levels a 2)
      | 4 => do let _ ← array item 2; pure <| .param (← refAt names a 1)
      | 5 => do let _ ← array item 2; pure <| .mvar ⟨← refAt names a 1⟩
      | _ => throw s!"Invalid Level tag {tag}"
    levels := levels.push level
  return levels

private def readSubstring (j : Json) : Except String Substring.Raw := do
  let a ← array j 3
  return ⟨← (← field a 0).getStr?, ⟨← natAt a 1⟩, ⟨← natAt a 2⟩⟩

private def readSourceInfo (j : Json) : Except String SourceInfo := do
  let a ← j.getArr?
  let tag ← natAt a 0
  match tag with
  | 0 =>
    let _ ← array j 5
    return .original (← readSubstring (← field a 1)) ⟨← natAt a 2⟩
      (← readSubstring (← field a 3)) ⟨← natAt a 4⟩
  | 1 =>
    let _ ← array j 4
    return .synthetic ⟨← natAt a 1⟩ ⟨← natAt a 2⟩ (← boolAt a 3)
  | 2 => let _ ← array j 1; return .none
  | _ => throw s!"Invalid SourceInfo tag {tag}"

private def readPreresolved (names : Array Name) (j : Json) : Except String Syntax.Preresolved := do
  let a ← j.getArr?
  let tag ← natAt a 0
  match tag with
  | 0 => let _ ← array j 2; return .namespace (← refAt names a 1)
  | 1 =>
    let _ ← array j 3
    return .decl (← refAt names a 1) (← (← (← field a 2).getArr?).toList.mapM Json.getStr?)
  | _ => throw s!"Invalid Preresolved tag {tag}"

private partial def readSyntax (names : Array Name) (j : Json) : Except String Syntax := do
  let a ← j.getArr?
  let tag ← natAt a 0
  match tag with
  | 0 => let _ ← array j 1; return .missing
  | 1 =>
    let _ ← array j 4
    return .node (← readSourceInfo (← field a 1)) (← refAt names a 2)
      (← (← (← field a 3).getArr?).mapM (readSyntax names))
  | 2 =>
    let _ ← array j 3
    return .atom (← readSourceInfo (← field a 1)) (← (← field a 2).getStr?)
  | 3 =>
    let _ ← array j 5
    return .ident (← readSourceInfo (← field a 1)) (← readSubstring (← field a 2))
      (← refAt names a 3) (← (← (← field a 4).getArr?).toList.mapM (readPreresolved names))
  | _ => throw s!"Invalid Syntax tag {tag}"

private def readDataValue (names : Array Name) (j : Json) : Except String DataValue := do
  let a ← array j 2
  let tag ← natAt a 0
  let value ← field a 1
  match tag with
  | 0 => return .ofString (← value.getStr?)
  | 1 => return .ofBool (← value.getBool?)
  | 2 => return .ofName (← refAt names a 1)
  | 3 => return .ofNat (← value.getNat?)
  | 4 => return .ofInt (← value.getInt?)
  | 5 => return .ofSyntax (← readSyntax names value)
  | _ => throw s!"Invalid DataValue tag {tag}"

private def readMetadata (names : Array Name) (j : Json) : Except String MData := do
  let entries ← (← j.getArr?).toList.mapM fun item => do
    let a ← array item 2
    return (← refAt names a 0, ← readDataValue names (← field a 1))
  return ⟨entries⟩

private def readBinder (tag : Nat) : Except String BinderInfo :=
  match tag with
  | 0 => .ok .default
  | 1 => .ok .implicit
  | 2 => .ok .strictImplicit
  | 3 => .ok .instImplicit
  | _ => .error s!"Invalid BinderInfo tag {tag}"

def readExpressions (names : Array Name) (levels : Array Level) (j : Json) :
    Except String (Array Expr) := do
  let mut expressions := #[]
  for item in ← j.getArr? do
    let a ← item.getArr?
    let tag ← natAt a 0
    let expression ← match tag with
      | 0 => do let _ ← array item 2; pure <| .bvar (← natAt a 1)
      | 1 => do let _ ← array item 2; pure <| .fvar ⟨← refAt names a 1⟩
      | 2 => do let _ ← array item 2; pure <| .mvar ⟨← refAt names a 1⟩
      | 3 => do let _ ← array item 2; pure <| .sort (← refAt levels a 1)
      | 4 => do let _ ← array item 3; pure <| .const (← refAt names a 1) (← refs levels (← field a 2))
      | 5 => do let _ ← array item 3; pure <| .app (← refAt expressions a 1) (← refAt expressions a 2)
      | 6 => do let _ ← array item 5; pure <| .lam (← refAt names a 1)
                  (← refAt expressions a 2) (← refAt expressions a 3) (← readBinder (← natAt a 4))
      | 7 => do let _ ← array item 5; pure <| .forallE (← refAt names a 1)
                  (← refAt expressions a 2) (← refAt expressions a 3) (← readBinder (← natAt a 4))
      | 8 => do let _ ← array item 6; pure <| .letE (← refAt names a 1)
                  (← refAt expressions a 2) (← refAt expressions a 3) (← refAt expressions a 4) (← boolAt a 5)
      | 9 => do
        let _ ← array item 3
        match ← natAt a 1 with
        | 0 => pure <| .lit (.natVal (← natAt a 2))
        | 1 => pure <| .lit (.strVal (← (← field a 2).getStr?))
        | other => throw s!"Invalid Literal tag {other}"
      | 10 => do let _ ← array item 3; pure <| .mdata (← readMetadata names (← field a 1)) (← refAt expressions a 2)
      | 11 => do let _ ← array item 4; pure <| .proj (← refAt names a 1) (← natAt a 2) (← refAt expressions a 3)
      | _ => throw s!"Invalid Expr tag {tag}"
    expressions := expressions.push expression
  return expressions

private def readHints (j : Json) : Except String ReducibilityHints := do
  let a ← j.getArr?
  match ← natAt a 0 with
  | 0 => let _ ← array j 1; return .opaque
  | 1 => let _ ← array j 1; return .abbrev
  | 2 =>
    let _ ← array j 2
    let height ← natAt a 1
    if height ≥ 4294967296 then throw "Reducibility height does not fit UInt32"
    return .regular height.toUInt32
  | other => throw s!"Invalid ReducibilityHints tag {other}"

private def readSafety (tag : Nat) : Except String DefinitionSafety :=
  match tag with
  | 0 => .ok .unsafe
  | 1 => .ok .safe
  | 2 => .ok .partial
  | _ => .error s!"Invalid DefinitionSafety tag {tag}"

private def readQuotKind (tag : Nat) : Except String QuotKind :=
  match tag with
  | 0 => .ok .type
  | 1 => .ok .ctor
  | 2 => .ok .lift
  | 3 => .ok .ind
  | _ => .error s!"Invalid QuotKind tag {tag}"

def readDeclaration (names : Array Name) (expressions : Array Expr) (j : Json) :
    Except String ConstantInfo := do
  let a ← array j 5
  let tag ← natAt a 0
  let base : ConstantVal := {
    name := ← refAt names a 1
    levelParams := ← refs names (← field a 2)
    type := ← refAt expressions a 3
  }
  let payload ← field a 4
  match tag with
  | 0 =>
    let p ← array payload 1
    return .axiomInfo {
      toConstantVal := base
      isUnsafe := ← boolAt p 0
    }
  | 1 =>
    let p ← array payload 4
    return .defnInfo {
      toConstantVal := base
      value := ← refAt expressions p 0
      hints := ← readHints (← field p 1)
      safety := ← readSafety (← natAt p 2)
      all := ← refs names (← field p 3)
    }
  | 2 =>
    let p ← array payload 2
    return .thmInfo {
      toConstantVal := base
      value := ← refAt expressions p 0
      all := ← refs names (← field p 1)
    }
  | 3 =>
    let p ← array payload 3
    return .opaqueInfo {
      toConstantVal := base
      value := ← refAt expressions p 0
      isUnsafe := ← boolAt p 1
      all := ← refs names (← field p 2)
    }
  | 4 =>
    let p ← array payload 1
    return .quotInfo {
      toConstantVal := base
      kind := ← readQuotKind (← natAt p 0)
    }
  | 5 =>
    let p ← array payload 8
    return .inductInfo {
      toConstantVal := base
      numParams := ← natAt p 0
      numIndices := ← natAt p 1
      all := ← refs names (← field p 2)
      ctors := ← refs names (← field p 3)
      numNested := ← natAt p 4
      isRec := ← boolAt p 5
      isUnsafe := ← boolAt p 6
      isReflexive := ← boolAt p 7
    }
  | 6 =>
    let p ← array payload 5
    return .ctorInfo {
      toConstantVal := base
      induct := ← refAt names p 0
      cidx := ← natAt p 1
      numParams := ← natAt p 2
      numFields := ← natAt p 3
      isUnsafe := ← boolAt p 4
    }
  | 7 =>
    let p ← array payload 8
    let rules ← (← (← field p 5).getArr?).toList.mapM fun item => do
      let r ← array item 3
      return ({
        ctor := ← refAt names r 0
        nfields := ← natAt r 1
        rhs := ← refAt expressions r 2
      } : RecursorRule)
    return .recInfo {
      toConstantVal := base
      all := ← refs names (← field p 0)
      numParams := ← natAt p 1
      numIndices := ← natAt p 2
      numMotives := ← natAt p 3
      numMinors := ← natAt p 4
      rules := rules
      k := ← boolAt p 6
      isUnsafe := ← boolAt p 7
    }
  | _ => throw s!"Invalid ConstantInfo tag {tag}"

structure Archive where
  modules : Array String
  roots : Array Name
  names : Array Name
  levels : Array Level
  expressions : Array Expr
  declarations : Array ConstantInfo
  dependencyEdges : Array (Name × Array Name × Array Name)

def readArchiveData (j : Json) : Except String Archive := do
  if (← (← j.getObjVal? "format").getStr?) != "lean-kernel-environment-v1" then
    throw "Unknown kernel archive format"
  if !(← (← j.getObjVal? "metadata_preserved").getBool?) then
    throw "This reader requires preserved expression metadata"
  let names ← readNames (← j.getObjVal? "names")
  let modules ← (← (← j.getObjVal? "modules").getArr?).mapM Json.getStr?
  let roots := (← refs names (← j.getObjVal? "roots")).toArray
  let levels ← readLevels names (← j.getObjVal? "levels")
  let expressions ← readExpressions names levels (← j.getObjVal? "expressions")
  let declarations ← (← (← j.getObjVal? "declarations").getArr?).mapM (readDeclaration names expressions)
  let dependencyEdges ← (← (← j.getObjVal? "dependency_edges").getArr?).mapM fun item => do
    let row ← array item 3
    return (← refAt names row 0, (← refs names (← field row 1)).toArray,
      (← refs names (← field row 2)).toArray)
  return {modules, roots, names, levels, expressions, declarations, dependencyEdges}

/-- Raw substrings are records, not just the visible substring. Lean's ordinary
`BEq Substring.Raw` compares sliced text and can even repair invalid endpoints. -/
def sameRawSubstring (a b : Substring.Raw) : Bool :=
  a.str == b.str && a.startPos.byteIdx == b.startPos.byteIdx &&
    a.stopPos.byteIdx == b.stopPos.byteIdx

def sameSourceInfo : SourceInfo → SourceInfo → Bool
  | .original al ap atr ae, .original bl bp btr be =>
    sameRawSubstring al bl && ap.byteIdx == bp.byteIdx &&
      sameRawSubstring atr btr && ae.byteIdx == be.byteIdx
  | .synthetic ap ae ac, .synthetic bp be bc =>
    ap.byteIdx == bp.byteIdx && ae.byteIdx == be.byteIdx && ac == bc
  | .none, .none => true
  | _, _ => false

private def samePreresolved : Syntax.Preresolved → Syntax.Preresolved → Bool
  | .namespace a, .namespace b => a == b
  | .decl a af, .decl b bf => a == b && af == bf
  | _, _ => false

/-- `Syntax.structEq` deliberately omits source information. Fidelity must retain it,
including all raw backing strings and offsets, not just rendered syntax. -/
partial def sameSyntax (a b : Syntax) : Bool :=
  match a, b with
  | .missing, .missing => true
  | .node ai ak aa, .node bi bk ba =>
    sameSourceInfo ai bi && ak == bk && aa.size == ba.size &&
      (Array.range aa.size).all fun i => sameSyntax aa[i]! ba[i]!
  | .atom ai av, .atom bi bv => sameSourceInfo ai bi && av == bv
  | .ident ai ar av ap, .ident bi br bv bp =>
    sameSourceInfo ai bi && sameRawSubstring ar br && av == bv &&
      ap.length == bp.length && (ap.zip bp).all fun (a, b) => samePreresolved a b
  | _, _ => false

private def sameDataValue : DataValue → DataValue → Bool
  | .ofString a, .ofString b => a == b
  | .ofBool a, .ofBool b => a == b
  | .ofName a, .ofName b => a == b
  | .ofNat a, .ofNat b => a == b
  | .ofInt a, .ofInt b => a == b
  | .ofSyntax a, .ofSyntax b => sameSyntax a b
  | _, _ => false

/-- Compare the stored sequence, including order and duplicate keys. KVMap's normal
BEq is map equivalence, which is insufficient for a lossless archive. -/
def sameMetadata (a b : MData) : Bool :=
  a.entries.length == b.entries.length &&
    (a.entries.zip b.entries).all fun ((ak, av), (bk, bv)) =>
      ak == bk && sameDataValue av bv

/-- Exact expression data, including binder names, annotations, and complete metadata.
The worklist avoids recursive expression traversal. Pointer pairs only memoize already
visited pairs, making shared DAGs linear rather than expanding them as trees. The cache
is local to a comparison: a failed comparison cannot leave unverified pairs trusted by
later calls, and the entire library's pair cache does not have to stay in memory. -/
def sameExpr (a b : Expr) : Bool := Id.run do
  let mut pending := #[(a, b)]
  let mut seen : Std.HashSet (Lean.Meta.Sym.ExprPtr × Lean.Meta.Sym.ExprPtr) := {}
  while !pending.isEmpty do
    let (a, b) := pending.back!
    pending := pending.pop
    if Lean.Meta.Sym.isSameExpr a b then continue
    let key : Lean.Meta.Sym.ExprPtr × Lean.Meta.Sym.ExprPtr := (⟨a⟩, ⟨b⟩)
    if seen.contains key then continue
    seen := seen.insert key
    match a, b with
    | .bvar a, .bvar b => if a != b then return false
    | .fvar a, .fvar b => if a.name != b.name then return false
    | .mvar a, .mvar b => if a.name != b.name then return false
    | .sort a, .sort b => if a != b then return false
    | .const an al, .const bn bl => if an != bn || al != bl then return false
    | .app af aa, .app bf ba => pending := pending.push (af, bf) |>.push (aa, ba)
    | .lam an aty ab ai, .lam bn bty bb bi
    | .forallE an aty ab ai, .forallE bn bty bb bi =>
      if an != bn || ai != bi then return false
      pending := pending.push (aty, bty) |>.push (ab, bb)
    | .letE an aty av ab ad, .letE bn bty bv bb bd =>
      if an != bn || ad != bd then return false
      pending := pending.push (aty, bty) |>.push (av, bv) |>.push (ab, bb)
    | .lit a, .lit b => if a != b then return false
    | .mdata ad ab, .mdata bd bb =>
      if !sameMetadata ad bd then return false
      pending := pending.push (ab, bb)
    | .proj an ai ab, .proj bn bi bb =>
      if an != bn || ai != bi then return false
      pending := pending.push (ab, bb)
    | _, _ => return false
  return true

private def sameBase (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && sameExpr a.type b.type

private def sameRules : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | a :: as, b :: bs => a.ctor == b.ctor && a.nfields == b.nfields &&
      sameExpr a.rhs b.rhs && sameRules as bs
  | _, _ => false

/-- Full stored declaration data, including syntax/source metadata that Expr.equal ignores. -/
def sameConstant (a b : ConstantInfo) : Bool :=
  sameBase a b && match a, b with
  | .axiomInfo a, .axiomInfo b => a.isUnsafe == b.isUnsafe
  | .defnInfo a, .defnInfo b => sameExpr a.value b.value && a.hints == b.hints &&
      a.safety == b.safety && a.all == b.all
  | .thmInfo a, .thmInfo b => sameExpr a.value b.value && a.all == b.all
  | .opaqueInfo a, .opaqueInfo b => sameExpr a.value b.value && a.isUnsafe == b.isUnsafe && a.all == b.all
  | .quotInfo a, .quotInfo b => match a.kind, b.kind with
    | .type, .type | .ctor, .ctor | .lift, .lift | .ind, .ind => true
    | _, _ => false
  | .inductInfo a, .inductInfo b => a.numParams == b.numParams && a.numIndices == b.numIndices &&
      a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
      a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b => a.induct == b.induct && a.cidx == b.cidx &&
      a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe
  | .recInfo a, .recInfo b => a.all == b.all && a.numParams == b.numParams &&
      a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
      sameRules a.rules b.rules && a.k == b.k && a.isUnsafe == b.isUnsafe
  | _, _ => false

def expressionRoots (info : ConstantInfo) : Array Expr := Id.run do
  let mut roots := #[info.type]
  if let some value := info.value? (allowOpaque := true) then roots := roots.push value
  if let .recInfo value := info then
    for rule in value.rules do roots := roots.push rule.rhs
  return roots

def expressionNames (info : ConstantInfo) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut names := #[]
  for root in expressionRoots info do
    for name in root.getUsedConstants do
      if !seen.contains name then
        seen := seen.insert name
        names := names.push name
  return names

def structuralNames : ConstantInfo → Array Name
  | .defnInfo v => v.all.toArray
  | .thmInfo v => v.all.toArray
  | .opaqueInfo v => v.all.toArray
  | .inductInfo v => v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => #[v.induct]
  | .recInfo v => v.all.toArray ++ v.rules.toArray.map (·.ctor)
  | .quotInfo _ => #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
  | .axiomInfo _ => #[]

/-- Gather source declarations once, with a selectable dependency policy. Export uses
expression and structural edges; axiom reporting uses Lean's collectAxioms edges. -/
def declarationClosure (env : Environment) (roots : Array Name)
    (dependencies : ConstantInfo → Array Name := fun info => expressionNames info ++ structuralNames info) :
    Except String (Array ConstantInfo) := do
  let mut queue := roots
  let mut seen : NameHashSet := roots.foldl (fun s n => s.insert n) {}
  let mut output := #[]
  let mut cursor := 0
  while cursor < queue.size do
    let name := queue[cursor]!
    let some info := env.find? name | throw s!"Missing referenced declaration: {name}"
    output := output.push info
    for dependency in dependencies info do
      if !seen.contains dependency then
        seen := seen.insert dependency
        queue := queue.push dependency
    cursor := cursor + 1
  return output

/-- Recompute all edges from restored expressions and reject missing or surplus
declarations relative to the stated roots and structural completion policy. -/
def checkClosure (archive : Archive) : Except String Unit := do
  let mut table : Std.HashMap Name ConstantInfo := {}
  for info in archive.declarations do
    if table.contains info.name then throw s!"Duplicate declaration {info.name}"
    table := table.insert info.name info
  if archive.dependencyEdges.size != archive.declarations.size then
    throw "Dependency-edge count differs from declaration count"
  for i in [:archive.declarations.size] do
    let info := archive.declarations[i]!
    let edge := archive.dependencyEdges[i]!
    if edge.1 != info.name || edge.2.1 != expressionNames info || edge.2.2 != structuralNames info then
      throw s!"Dependency edges disagree with restored declaration {info.name}"
  let mut queue := #[]
  let mut seen : NameHashSet := {}
  for root in archive.roots do
    if seen.contains root then throw s!"Duplicate root {root}"
    seen := seen.insert root
    queue := queue.push root
  let mut cursor := 0
  while cursor < queue.size do
    let name := queue[cursor]!
    let some info := table[name]? | throw s!"Missing referenced declaration {name}"
    for dependency in expressionNames info ++ structuralNames info do
      if !seen.contains dependency then
        seen := seen.insert dependency
        queue := queue.push dependency
    cursor := cursor + 1
  if queue.size != archive.declarations.size then
    throw s!"Surplus declarations outside root closure: reached {queue.size}/{archive.declarations.size}"

/-- Strongly connected components of a graph on `0 … n-1` (Tarjan, with an explicit stack so
that long dependency chains cannot exhaust the call stack). Components are numbered in the
order they complete, so every edge leads to a component with an equal or smaller number. -/
def components (successors : Array (Array Nat)) : Array Nat × Nat := Id.run do
  let n := successors.size
  let unvisited := n
  let mut index := Array.replicate n unvisited
  let mut low := Array.replicate n 0
  let mut onStack := Array.replicate n false
  let mut component := Array.replicate n 0
  let mut stack : Array Nat := #[]
  let mut counter := 0
  let mut count := 0
  for root in [0:n] do
    if index[root]! != unvisited then continue
    index := index.set! root counter
    low := low.set! root counter
    counter := counter + 1
    stack := stack.push root
    onStack := onStack.set! root true
    let mut calls : Array (Nat × Nat) := #[(root, 0)]
    while !calls.isEmpty do
      let (v, i) := calls.back!
      let next := successors[v]!
      if h : i < next.size then
        calls := calls.set! (calls.size - 1) (v, i + 1)
        let w := next[i]
        if index[w]! == unvisited then
          index := index.set! w counter
          low := low.set! w counter
          counter := counter + 1
          stack := stack.push w
          onStack := onStack.set! w true
          calls := calls.push (w, 0)
        else if onStack[w]! then
          low := low.set! v (min low[v]! index[w]!)
      else
        calls := calls.pop
        if low[v]! == index[v]! then
          let mut done := false
          while !done do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            component := component.set! w count
            done := w == v
          count := count + 1
        if let some (u, _) := calls.back? then
          low := low.set! u (min low[u]! low[v]!)
  return (component, count)

/-- The names `Lean.collectAxioms` follows from a constant (Lean/Util/CollectAxioms.lean):
constants in its type and value, an inductive type's constructors, and nothing from a
quotient. Recursor rules and mutual `all` groups are not followed. -/
def collectedNames : ConstantInfo → Array Name
  | .quotInfo _ => #[]
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | info => info.type.getUsedConstants

/-- The axioms each constant depends on, sorted with `Name.lt`: what `Lean.collectAxioms`
returns for it from a fresh state, where every axiom reachable through `collectedNames`
counts and an axiom counts itself. Computed once over strongly connected components rather
than once per theorem, which is quadratic over a whole library. Names outside `infos` are
ignored, as `collectAxioms` ignores constants it cannot find. -/
def axiomDependencies (infos : Array ConstantInfo) : Array (Array Name) := Id.run do
  let mut ids : Std.HashMap Name Nat := {}
  for i in [:infos.size] do
    ids := ids.insert infos[i]!.name i
  let axioms := ((infos.filter ConstantInfo.isAxiom).map (·.name)).qsort Name.lt
  let mut bits : Std.HashMap Name Nat := {}
  for i in [:axioms.size] do
    bits := bits.insert axioms[i]! i
  let successors := infos.map fun info => (collectedNames info).filterMap (ids[·]?)
  let (component, count) := components successors
  let mut members : Array (Array Nat) := Array.replicate count #[]
  for v in [:infos.size] do
    members := members.modify component[v]! (·.push v)
  let mut masks : Array Nat := #[]
  for c in [:count] do
    let mut mask := 0
    for v in members[c]! do
      if let some bit := bits[infos[v]!.name]? then
        mask := mask ||| (1 <<< bit)
      for w in successors[v]! do
        if component[w]! != c then
          mask := mask ||| masks[component[w]!]!
    masks := masks.push mask
  return (Array.range infos.size).map fun v =>
    let mask := masks[component[v]!]!
    (Array.range axioms.size).filterMap fun bit => if mask.testBit bit then some axioms[bit]! else none

/-- Fresh transitive axiom report for a declaration, without imported cached results.
This is also the hammer verifier's source of axiom provenance. -/
def axiomsForDeclaration (env : Environment) (root : Name) : Except String (Array Name) := do
  let infos ← declarationClosure env #[root] collectedNames
  return (axiomDependencies infos)[0]!

def checkEnvironment (env : Environment) (archive : Archive) : Except String Unit := do
  checkClosure archive
  for info in archive.declarations do
    let some original := env.find? info.name | throw s!"Original declaration missing: {info.name}"
    if !sameConstant info original then throw s!"Structural mismatch: {info.name}"

end N1LeanArchive
