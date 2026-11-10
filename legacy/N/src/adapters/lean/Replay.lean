import KernelArchive

/-! Recheck a decoded dependency archive in a fresh, trust-level-zero kernel.
The imported reader supplies data types and decoding code only: no declaration
from the running Lean environment is copied into the replay environment. -/
open Lean N1LeanArchive

namespace N1LeanReplay

abbrev Table := Std.HashMap Name ConstantInfo

/-- How many root theorems are also checked with Lean's own `collectAxioms`. -/
def officialRoots : Nat := 64

private def option (value : Option α) (error : String) : Except String α :=
  match value with | some a => pure a | none => throw error

private def require (table : Table) (name : Name) : Except String ConstantInfo :=
  option table[name]? s!"Missing archived declaration: {name}"

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def owner (table : Table) (info : ConstantInfo) : Except String Name := do
  match info with
  | .inductInfo v => option v.all.head? s!"Empty inductive group: {v.name}"
  | .ctorInfo v =>
    match ← require table v.induct with
    | .inductInfo i => option i.all.head? s!"Empty inductive group: {i.name}"
    | _ => throw s!"Constructor owner is not inductive: {v.name}"
  | .recInfo v => option v.all.head? s!"Empty recursor group: {v.name}"
  | .quotInfo _ => pure ``Quot
  | _ => pure info.name

private def declaration (table : Table) (members : Array Name) (name : Name) :
    Except String Declaration := do
  match ← require table name with
  | .axiomInfo v => return .axiomDecl v
  | .defnInfo v =>
    if v.safety == .safe then return .defnDecl v
    let definitions ← members.toList.mapM fun member => do
      let .defnInfo value ← require table member
        | throw s!"Non-definition in runtime recursive group: {member}"
      if value.safety == .safe then throw s!"Safe definition in runtime recursive group: {member}"
      return value
    return .mutualDefnDecl definitions
  | .thmInfo v => return .thmDecl v
  | .opaqueInfo v => return .opaqueDecl v
  | .quotInfo _ => return .quotDecl
  | .inductInfo v =>
    let types ← v.all.mapM fun n => do
      let .inductInfo i ← require table n | throw s!"Non-inductive group member: {n}"
      if i.levelParams != v.levelParams || i.numParams != v.numParams ||
          i.all != v.all || i.isUnsafe != v.isUnsafe then
        throw s!"Inconsistent mutual inductive group: {n}"
      let ctors ← i.ctors.mapM fun c => do
        let .ctorInfo ctor ← require table c | throw s!"Non-constructor: {c}"
        if ctor.induct != n then throw s!"Wrong inductive owner: {c}"
        return ({name := c, type := ctor.type} : Constructor)
      return ({name := n, type := i.type, ctors} : InductiveType)
    return .inductDecl v.levelParams v.numParams types v.isUnsafe
  | _ => throw s!"No declaration-producing owner for {name}"

structure Plan where
  table : Table
  names : Array Name
  members : Std.HashMap Name (Array Name)
  dependencies : Std.HashMap Name (Array Name)
  users : Std.HashMap Name (Array Name)

private def buildPlan (archive : Archive) : Except String Plan := do
  checkClosure archive
  let mut table : Table := {}
  for info in archive.declarations do
    table := table.insert info.name info
  let runtimeNames := archive.declarations.filterMap fun info =>
    match info with
    | .defnInfo value => if value.safety == .safe then none else some value.name
    | _ => none
  let runtimeSet := runtimeNames.foldl (fun (set : NameHashSet) name => set.insert name) {}
  let mut runtimeReferences : Std.HashMap Name (List Name) := {}
  for name in runtimeNames do
    let info ← require table name
    runtimeReferences := runtimeReferences.insert name
      ((expressionNames info).filter runtimeSet.contains).toList
  let mut runtimeOwners : Std.HashMap Name Name := {}
  for component in SCC.scc runtimeNames.toList (fun name => runtimeReferences[name]?.getD []) do
    let key ← option component.head? "Empty runtime recursive group"
    for name in component do
      runtimeOwners := runtimeOwners.insert name key
  let mut members : Std.HashMap Name (Array Name) := {}
  let mut owners : Std.HashMap Name Name := {}
  let mut names := #[]
  for info in archive.declarations do
    let key ← match runtimeOwners[info.name]? with
      | some name => pure name
      | none => owner table info
    let _ ← require table key
    owners := owners.insert info.name key
    if !members.contains key then names := names.push key
    members := members.insert key ((members[key]?.getD #[]).push info.name)
  let mut dependencies : Std.HashMap Name (Array Name) := {}
  let mut users : Std.HashMap Name (Array Name) := {}
  for key in names do
    let mut deps : NameHashSet := {}
    let mut ordered := #[]
    for name in members[key]?.getD #[] do
      let info ← require table name
      let mut referenced := expressionNames info
      -- Literal types are implicit in Expr.lit, rather than Expr.const edges.
      for root in expressionRoots info do
        if (root.find? (fun e => match e with | .lit (.natVal _) => true | _ => false)).isSome then
          referenced := referenced.push ``Nat
        if (root.find? (fun e => match e with | .lit (.strVal _) => true | _ => false)).isSome then
          referenced := referenced.push ``String
      for reference in referenced do
        let dependency ← option owners[reference]? s!"Missing dependency: {name} -> {reference}"
        if dependency != key && !deps.contains dependency then
          deps := deps.insert dependency
          ordered := ordered.push dependency
          users := users.insert dependency ((users[dependency]?.getD #[]).push key)
    dependencies := dependencies.insert key ordered
  return {table, names, members, dependencies, users}

private def kernelError : Kernel.Exception → String
  | .unknownConstant _ n => s!"unknown constant {n}"
  | .alreadyDeclared _ n => s!"already declared {n}"
  | .declTypeMismatch _ d _ => s!"declaration type mismatch {d.getTopLevelNames}"
  | .declHasMVars _ n _ => s!"metavariables in {n}"
  | .declHasFVars _ n _ => s!"free variables in {n}"
  | .funExpected .. => "function expected"
  | .typeExpected .. => "type expected"
  | .letTypeMismatch .. => "let type mismatch"
  | .exprTypeMismatch .. => "expression type mismatch"
  | .appTypeMismatch .. => "application type mismatch"
  | .invalidProj .. => "invalid projection"
  | .thmTypeIsNotProp _ n _ => s!"theorem type is not Prop: {n}"
  | .other message => message
  | .deterministicTimeout => "deterministic timeout"
  | .excessiveMemory => "excessive memory"
  | .deepRecursion => "deep recursion"
  | .interrupted => "interrupted"

private def fromExcept (value : Except String α) : IO α :=
  match value with | .ok a => pure a | .error e => throw (IO.userError e)

private def progress (message : String) : IO Unit := do
  IO.println message
  (← IO.getStdout).flush

def replay (archive : Archive) : IO Json := do
  let plan ← fromExcept (buildPlan archive)
  progress s!"plan ready: {archive.declarations.size} declarations, {plan.names.size} kernel groups"
  let mut queue := #[]
  let mut remaining : Std.HashMap Name Nat := {}
  for name in plan.names do
    let count := (plan.dependencies[name]?.getD #[]).size
    remaining := remaining.insert name count
    if count == 0 then queue := queue.push name
  -- The raw kernel API always checks. The elaborator wrapper normalizes private
  -- names for async lookup, which would conflate private names from many modules.
  let mut environment := (← mkEmptyEnvironment 0).toKernelEnv
  if environment.constants.toList.length != 0 then
    throw (IO.userError "Fresh kernel environment was not empty")
  let mut cursor := 0
  let mut verified := 0
  while cursor < queue.size do
    let name := queue[cursor]!
    let decl ← fromExcept (declaration plan.table (plan.members[name]?.getD #[]) name)
    environment ← match environment.addDeclCore 0 100000 decl none with
      | .ok env => pure env
      | .error error => throw (IO.userError s!"Kernel rejected {name}: {kernelError error}")
    for member in plan.members[name]?.getD #[] do
      let expected ← fromExcept (require plan.table member)
      let some actual := environment.find? member
        | throw (IO.userError s!"Kernel did not generate archived member {member}")
      if !sameConstant expected actual then
        throw (IO.userError s!"Replayed declaration differs from archived data: {member}")
      verified := verified + 1
    for dependent in plan.users[name]?.getD #[] do
      let count := (remaining[dependent]?.getD 0) - 1
      remaining := remaining.insert dependent count
      if count == 0 then queue := queue.push dependent
    cursor := cursor + 1
    if cursor % 500 == 0 then progress s!"checked {cursor}/{plan.names.size} groups; {verified} declarations"
  if cursor != plan.names.size then
    let blocked := plan.names.filter fun n => (remaining[n]?.getD 0) != 0
    throw (IO.userError s!"Dependency cycle: {blocked.size} blocked groups; first {blocked.toList.take 20}")
  if verified != archive.declarations.size then throw (IO.userError "Declaration count mismatch")
  for root in archive.roots do
    let some _ := environment.find? root | throw (IO.userError s!"Root missing after replay: {root}")
  -- Axioms are read from the replayed kernel's own constants, not from the archive.
  let replayed := archive.declarations.filterMap fun info => environment.find? info.name
  if replayed.size != archive.declarations.size then
    throw (IO.userError "A replayed declaration is missing from the kernel environment")
  let dependencies := axiomDependencies replayed
  let theoremAxioms := (Array.range replayed.size).filterMap fun i =>
    match replayed[i]! with
    | .thmInfo value => some <| Json.arr #[toJson value.name.toString,
        toJson (dependencies[i]!.map Name.toString)]
    | _ => none
  -- Lean's own collectAxioms, from a fresh state, must agree for the root theorems. It walks
  -- each theorem's whole closure, so a whole-library package checks only the first few roots.
  let closure : Std.HashMap Name (Array Name) := (Array.range replayed.size).foldl
    (fun map i => map.insert replayed[i]!.name dependencies[i]!) {}
  let rootTheorems := (archive.roots.filter fun root =>
    (environment.find? root).any (· matches .thmInfo _)).extract 0 officialRoots
  let official ← (rootTheorems.mapM fun name => do return (name, ← collectAxioms name) : CoreM _).toIO'
    { fileName := "N1LeanReplay", fileMap := FileMap.ofString "", maxRecDepth := 100000,
      maxHeartbeats := 0 }
    {env := Environment.ofKernelEnv environment}
  for (name, axioms) in official do
    if closure[name]? != some axioms then
      throw (IO.userError s!"collectAxioms disagrees with the axiom closure for {name}: {axioms}")
  let axiomInfos := archive.declarations.filter ConstantInfo.isAxiom
  let axioms := axiomInfos.map fun info => info.name.toString
  let rows := archive.declarations.map fun info => Json.mkObj [
    ("name", toJson info.name.toString), ("kind", toJson (kind info)),
    ("statement_identical", toJson true), ("proof_or_value_identical", toJson true),
    ("all_metadata_identical", toJson true), ("unsafe", toJson info.isUnsafe),
    ("partial", toJson info.isPartial)]
  return Json.mkObj [
    ("complete", toJson true), ("modules", toJson archive.modules),
    ("roots", toJson (archive.roots.map Name.toString)),
    ("declarations_checked", toJson verified), ("kernel_groups_checked", toJson cursor),
    ("trust_level", toJson (0 : Nat)), ("do_check", toJson true),
    ("initial_declarations", toJson (0 : Nat)), ("axioms", toJson axioms),
    ("contains_sorryAx", toJson (axioms.contains "sorryAx")),
    ("axiom_types", toJson (axiomInfos.map fun info => (info.name.toString, reprStr info.type))),
    ("declarations", .arr rows), ("theorem_axioms", .arr theoremAxioms),
    ("axiom_source", toJson "collectAxioms traversal, closed over the replayed kernel's constants"),
    ("root_axioms_official", toJson (official.map fun (name, axioms) =>
      (name.toString, axioms.map Name.toString))),
    ("all_exported_metadata_matches", toJson true)]

end N1LeanReplay

def main (arguments : List String) : IO UInt32 := do
  match arguments with
  | [input, output] =>
    try
      let text ← IO.FS.readFile input
      let json ← N1LeanReplay.fromExcept (Json.parse text)
      let archive ← N1LeanReplay.fromExcept (readArchiveData json)
      N1LeanReplay.progress s!"decoded {archive.declarations.size} declarations"
      let result ← N1LeanReplay.replay archive
      IO.FS.writeFile output (result.pretty ++ "\n")
      IO.println "fresh kernel replay complete"
      return 0
    catch error =>
      IO.eprintln s!"{error}"
      IO.FS.writeFile output ((Json.mkObj [("complete", toJson false),
        ("error", toJson error.toString)]).pretty ++ "\n")
      return 1
  | _ =>
    IO.eprintln "usage: Replay.lean recovered-kernel-environment.json result.json"
    return 2
