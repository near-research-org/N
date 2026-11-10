import KernelArchive

open Lean N1LeanArchive

namespace N1LeanAudit

private def fromExcept (value : Except String α) : IO α :=
  match value with | .ok a => pure a | .error e => throw (IO.userError e)

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def sameValue (a b : ConstantInfo) : Bool :=
  match a.value? (allowOpaque := true), b.value? (allowOpaque := true) with
  | none, none => true
  | some a, some b => sameExpr a b
  | _, _ => false

def audit (archive : Archive) : IO Json := do
  fromExcept (checkClosure archive)
  initSearchPath (← leanSysroot)
  -- `loadExts` loads the axiom data each module recorded when its .olean was written: what
  -- `#print axioms` reports downstream. Loading extensions runs the imported modules'
  -- initializers, as Lean's frontend does on every import.
  unsafe enableInitializersExecution
  let env := (← importModules (archive.modules.map fun name => { module := name.toName }) {}
    (loadExts := true)).setExporting false
  let mut failures : Array String := #[]
  let mut rows : Array Json := #[]
  for restored in archive.declarations do
    let original := env.find? restored.name
    let statement := original.any fun value => restored.name == value.name &&
      restored.levelParams == value.levelParams && sameExpr restored.type value.type
    let body := original.any (sameValue restored)
    let exact := original.any (sameConstant restored)
    if !exact then failures := failures.push restored.name.toString
    rows := rows.push <| Json.mkObj [
      ("name", toJson restored.name.toString), ("kind", toJson (kind restored)),
      ("statement_identical", toJson statement), ("proof_or_value_identical", toJson body),
      ("all_metadata_identical", toJson exact), ("unsafe", toJson restored.isUnsafe),
      ("partial", toJson restored.isPartial)]
  -- The axioms each theorem uses: the closure over the source environment's own constants,
  -- which is what `collectAxioms` returns from a fresh state. A missing declaration is
  -- already a failure above, and then no axioms are reported.
  let originals := archive.declarations.filterMap fun info => env.find? info.name
  let found := originals.size == archive.declarations.size
  let dependencies := if found then axiomDependencies originals else #[]
  let theorems := if found then (Array.range originals.size).filter fun i => originals[i]! matches .thmInfo _
    else #[]
  let theoremAxioms := theorems.map fun i =>
    Json.arr #[toJson originals[i]!.name.toString, toJson (dependencies[i]!.map Name.toString)]
  -- Lean's precomputed view may only omit axioms (it caches cycles cut short), never add any.
  let precomputed ← (theorems.mapM fun i => collectAxioms originals[i]!.name : CoreM _).toIO'
    { fileName := "N1LeanAudit", fileMap := FileMap.ofString "", maxRecDepth := 100000,
      maxHeartbeats := 0 }
    {env}
  let mut differences : Array Json := #[]
  for j in [:theorems.size] do
    let i := theorems[j]!
    if precomputed[j]! != dependencies[i]! then
      differences := differences.push <| Json.mkObj [
        ("name", toJson originals[i]!.name.toString),
        ("precomputed", toJson (precomputed[j]!.map Name.toString)),
        ("closure", toJson (dependencies[i]!.map Name.toString)),
        ("precomputed_within_closure", toJson (precomputed[j]!.all dependencies[i]!.contains))]
  let axioms := archive.declarations.filterMap fun info =>
    if info.isAxiom then some info.name.toString else none
  return Json.mkObj [
    ("complete", toJson failures.isEmpty), ("modules", toJson archive.modules),
    ("roots", toJson (archive.roots.map Name.toString)),
    ("declarations_checked", toJson archive.declarations.size),
    ("exact_original_environment_match", toJson failures.isEmpty),
    ("exact_transitive_closure", toJson true),
    ("all_exported_metadata_matches", toJson failures.isEmpty),
    ("declarations", .arr rows), ("failures", toJson failures),
    ("theorem_axioms", .arr theoremAxioms), ("axioms", toJson axioms),
    ("axiom_source", toJson "collectAxioms traversal, closed over the source environment's constants"),
    ("precomputed_axiom_differences", .arr differences),
    ("contains_sorryAx", toJson (axioms.contains "sorryAx"))]

end N1LeanAudit

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [input, output] =>
    try
      let json ← N1LeanAudit.fromExcept <| Json.parse (← IO.FS.readFile input)
      let archive ← N1LeanAudit.fromExcept <| readArchiveData json
      let result ← N1LeanAudit.audit archive
      IO.FS.writeFile output (result.compress ++ "\n")
      return if (result.getObjValAs? Bool "complete").toOption == some true then 0 else 1
    catch error =>
      IO.eprintln s!"{error}"
      IO.FS.writeFile output ((Json.mkObj [("complete", toJson false),
        ("error", toJson error.toString)]).compress ++ "\n")
      return 1
  | _ =>
    IO.eprintln "usage: Audit.lean recovered-kernel-environment.json audit.json"
    return 2
