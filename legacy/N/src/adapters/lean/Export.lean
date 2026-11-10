import KernelArchive

open Lean N1LeanArchive

namespace N1LeanExport

structure Request where
  modules : Array String
  roots : Option (Array String)

def request (json : Json) : Except String Request := do
  let modules ← (← (← json.getObjVal? "modules").getArr?).mapM Json.getStr?
  if modules.isEmpty then throw "At least one compiled Lean module is required"
  let roots ← match json.getObjVal? "roots" with
    | .error _ => pure none
    | .ok value => do pure <| some (← (← value.getArr?).mapM Json.getStr?)
  return { modules, roots }

def resolveRoots (env : Environment) (wanted : Option (Array String)) : Except String (Array Name) := do
  let available := env.constants.toList.map Prod.fst |>.toArray.qsort Name.lt
  match wanted with
  | none => return available
  | some wanted =>
    let mut result := #[]
    let mut seen : NameHashSet := {}
    for text in wanted do
      let candidates := available.filter fun name => name.toString == text
      if candidates.size != 1 then
        throw s!"Root must identify exactly one declaration: {text} ({candidates.size} matches)"
      let name := candidates[0]!
      if seen.contains name then throw s!"Duplicate requested root: {text}"
      seen := seen.insert name
      result := result.push name
    return result

/-- Shared by export and fresh axiom reporting; kept as an adapter API alias. -/
def closure (env : Environment) (roots : Array Name) : Except String (Array ConstantInfo) :=
  declarationClosure env roots

structure Tables where
  nameIds : Std.HashMap Name Nat := {}
  names : Array Json := #[]
  levelIds : Std.HashMap Level Nat := {}
  levels : Array Json := #[]
  -- Pointer identity only memoizes traversal of an already visited object. Exact
  -- completed rows determine sharing, including syntax/source data omitted by Expr.equal.
  exprIds : Std.HashMap Lean.Meta.Sym.ExprPtr Nat := {}
  exprRows : Std.HashMap Json Nat := {}
  expressions : Array Json := #[]

abbrev ExportM := StateRefT Tables IO

partial def nameId (name : Name) : ExportM Nat := do
  if let some id := (← get).nameIds[name]? then return id
  let row ← match name with
    | .anonymous => pure <| Json.arr #[toJson (0 : Nat)]
    | .str parent segment => do
      let parent ← nameId parent
      pure <| .arr #[toJson (1 : Nat), toJson parent, toJson segment]
    | .num parent segment => do
      let parent ← nameId parent
      pure <| .arr #[toJson (2 : Nat), toJson parent, toJson segment]
  let id := (← get).names.size
  modify fun s => {s with nameIds := s.nameIds.insert name id, names := s.names.push row}
  return id

def nameIds (names : List Name) : ExportM Json := do
  return toJson (← names.mapM nameId)

partial def levelId (level : Level) : ExportM Nat := do
  if let some id := (← get).levelIds[level]? then return id
  let row ← match level with
    | .zero => pure <| Json.arr #[toJson (0 : Nat)]
    | .succ u => do pure <| .arr #[toJson (1 : Nat), toJson (← levelId u)]
    | .max u v => do pure <| .arr #[toJson (2 : Nat), toJson (← levelId u), toJson (← levelId v)]
    | .imax u v => do pure <| .arr #[toJson (3 : Nat), toJson (← levelId u), toJson (← levelId v)]
    | .param n => do pure <| .arr #[toJson (4 : Nat), toJson (← nameId n)]
    | .mvar n => do pure <| .arr #[toJson (5 : Nat), toJson (← nameId n.name)]
  let id := (← get).levels.size
  modify fun s => {s with levelIds := s.levelIds.insert level id, levels := s.levels.push row}
  return id

def rawSubstring (s : Substring.Raw) : Json :=
  .arr #[toJson s.str, toJson s.startPos.byteIdx, toJson s.stopPos.byteIdx]

def sourceInfo : SourceInfo → Json
  | .original leading pos trailing endPos => .arr #[toJson (0 : Nat), rawSubstring leading,
      toJson pos.byteIdx, rawSubstring trailing, toJson endPos.byteIdx]
  | .synthetic pos endPos canonical => .arr #[toJson (1 : Nat), toJson pos.byteIdx,
      toJson endPos.byteIdx, toJson canonical]
  | .none => .arr #[toJson (2 : Nat)]

def preResolved : Syntax.Preresolved → ExportM Json
  | .namespace name => do pure <| .arr #[toJson (0 : Nat), toJson (← nameId name)]
  | .decl name fields => do pure <| .arr #[toJson (1 : Nat), toJson (← nameId name), toJson fields]

partial def syntaxData : Syntax → ExportM Json
  | .missing => pure <| .arr #[toJson (0 : Nat)]
  | .node info kind args => do pure <| .arr #[toJson (1 : Nat), sourceInfo info,
      toJson (← nameId kind), .arr (← args.mapM syntaxData)]
  | .atom info value => pure <| .arr #[toJson (2 : Nat), sourceInfo info, toJson value]
  | .ident info raw value resolutions => do pure <| .arr #[toJson (3 : Nat), sourceInfo info,
      rawSubstring raw, toJson (← nameId value), toJson (← resolutions.mapM preResolved)]

def dataValue : DataValue → ExportM Json
  | .ofString value => pure <| .arr #[toJson (0 : Nat), toJson value]
  | .ofBool value => pure <| .arr #[toJson (1 : Nat), toJson value]
  | .ofName value => do pure <| .arr #[toJson (2 : Nat), toJson (← nameId value)]
  | .ofNat value => pure <| .arr #[toJson (3 : Nat), toJson value]
  | .ofInt value => pure <| .arr #[toJson (4 : Nat), toJson value]
  | .ofSyntax value => do pure <| .arr #[toJson (5 : Nat), ← syntaxData value]

def metadata (data : MData) : ExportM Json := do
  return toJson (← data.entries.mapM fun (key, value) => do
    pure <| Json.arr #[toJson (← nameId key), ← dataValue value])

def binderTag : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

partial def expressionId (expression : Expr) : ExportM Nat := do
  let key : Lean.Meta.Sym.ExprPtr := ⟨expression⟩
  if let some id := (← get).exprIds[key]? then return id
  let row ← match expression with
    | .bvar index => pure <| Json.arr #[toJson (0 : Nat), toJson index]
    | .fvar id => do pure <| .arr #[toJson (1 : Nat), toJson (← nameId id.name)]
    | .mvar id => do pure <| .arr #[toJson (2 : Nat), toJson (← nameId id.name)]
    | .sort level => do pure <| .arr #[toJson (3 : Nat), toJson (← levelId level)]
    | .const name levels => do pure <| .arr #[toJson (4 : Nat), toJson (← nameId name),
        toJson (← levels.mapM levelId)]
    | .app fn arg => do pure <| .arr #[toJson (5 : Nat), toJson (← expressionId fn),
        toJson (← expressionId arg)]
    | .lam name type body info => do pure <| .arr #[toJson (6 : Nat), toJson (← nameId name),
        toJson (← expressionId type), toJson (← expressionId body), toJson (binderTag info)]
    | .forallE name type body info => do pure <| .arr #[toJson (7 : Nat), toJson (← nameId name),
        toJson (← expressionId type), toJson (← expressionId body), toJson (binderTag info)]
    | .letE name type value body nondep => do pure <| .arr #[toJson (8 : Nat), toJson (← nameId name),
        toJson (← expressionId type), toJson (← expressionId value),
        toJson (← expressionId body), toJson nondep]
    | .lit (.natVal value) => pure <| .arr #[toJson (9 : Nat), toJson (0 : Nat), toJson value]
    | .lit (.strVal value) => pure <| .arr #[toJson (9 : Nat), toJson (1 : Nat), toJson value]
    | .mdata data body => do pure <| .arr #[toJson (10 : Nat), ← metadata data, toJson (← expressionId body)]
    | .proj name index body => do pure <| .arr #[toJson (11 : Nat), toJson (← nameId name),
        toJson index, toJson (← expressionId body)]
  if let some id := (← get).exprRows[row]? then
    modify fun s => {s with exprIds := s.exprIds.insert key id}
    return id
  let id := (← get).expressions.size
  modify fun s => {s with
    exprIds := s.exprIds.insert key id
    exprRows := s.exprRows.insert row id
    expressions := s.expressions.push row}
  return id

def hints : ReducibilityHints → Json
  | .opaque => .arr #[toJson (0 : Nat)]
  | .abbrev => .arr #[toJson (1 : Nat)]
  | .regular height => .arr #[toJson (2 : Nat), toJson height.toNat]

def safety : DefinitionSafety → Nat
  | .unsafe => 0
  | .safe => 1
  | .partial => 2

def quotientKind : QuotKind → Nat
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3

def declaration (info : ConstantInfo) : ExportM Json := do
  let name ← nameId info.name
  let parameters ← nameIds info.levelParams
  let type ← expressionId info.type
  let (kind, payload) ← match info with
    | .axiomInfo value => pure (0, Json.arr #[toJson value.isUnsafe])
    | .defnInfo value => do pure (1, .arr #[toJson (← expressionId value.value), hints value.hints,
        toJson (safety value.safety), ← nameIds value.all])
    | .thmInfo value => do pure (2, .arr #[toJson (← expressionId value.value), ← nameIds value.all])
    | .opaqueInfo value => do pure (3, .arr #[toJson (← expressionId value.value),
        toJson value.isUnsafe, ← nameIds value.all])
    | .quotInfo value => pure (4, .arr #[toJson (quotientKind value.kind)])
    | .inductInfo value => do pure (5, .arr #[toJson value.numParams, toJson value.numIndices,
        ← nameIds value.all, ← nameIds value.ctors, toJson value.numNested,
        toJson value.isRec, toJson value.isUnsafe, toJson value.isReflexive])
    | .ctorInfo value => do pure (6, .arr #[toJson (← nameId value.induct), toJson value.cidx,
        toJson value.numParams, toJson value.numFields, toJson value.isUnsafe])
    | .recInfo value => do
      let rules ← value.rules.mapM fun rule => do pure <| Json.arr #[toJson (← nameId rule.ctor),
        toJson rule.nfields, toJson (← expressionId rule.rhs)]
      pure (7, .arr #[← nameIds value.all, toJson value.numParams, toJson value.numIndices,
        toJson value.numMotives, toJson value.numMinors, toJson rules, toJson value.k,
        toJson value.isUnsafe])
  return .arr #[toJson (kind : Nat), toJson name, parameters, toJson type, payload]

def structuredArchive (modules : Array String) (roots : Array Name)
    (declarations : Array ConstantInfo) : IO Json := do
  let (rows, tables) ← (do
    let mut rows := #[]
    for i in [:declarations.size] do
      rows := rows.push (← declaration declarations[i]!)
      if i % 2000 == 0 then
        IO.eprintln s!"Structured {i}/{declarations.size}; expressions={(← get).expressions.size}"
    return rows).run ({} : Tables)
  let edges := declarations.map fun info => Json.arr #[toJson tables.nameIds[info.name]!,
    toJson ((expressionNames info).map fun name => tables.nameIds[name]!),
    toJson ((structuralNames info).map fun name => tables.nameIds[name]!)]
  return Json.mkObj [
    ("format", toJson "lean-kernel-environment-v1"), ("modules", toJson modules),
    ("roots", toJson (roots.map fun name => tables.nameIds[name]!)),
    ("names", .arr tables.names), ("levels", .arr tables.levels),
    ("expressions", .arr tables.expressions), ("declarations", .arr rows),
    ("dependency_edges", .arr edges), ("metadata_preserved", toJson true)]

private def fromExcept (value : Except String α) : IO α :=
  match value with | .ok a => pure a | .error e => throw (IO.userError e)

def exportEnvironment (input output : String) : IO Unit := do
  let req ← fromExcept <| request (← fromExcept <| Json.parse (← IO.FS.readFile input))
  initSearchPath (← leanSysroot)
  let environment := (← importModules (req.modules.map fun name => { module := name.toName }) {}).setExporting false
  let roots ← fromExcept <| resolveRoots environment req.roots
  let declarations ← fromExcept <| closure environment roots
  let json ← structuredArchive req.modules roots declarations
  IO.FS.writeFile output (json.compress ++ "\n")
  IO.eprintln s!"Exported {declarations.size} declarations from {req.modules}"

end N1LeanExport

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [input, output] =>
    try
      N1LeanExport.exportEnvironment input output
      return 0
    catch error =>
      IO.eprintln s!"{error}"
      return 1
  | _ =>
    IO.eprintln "usage: Export.lean request.json kernel-environment.json"
    return 2
