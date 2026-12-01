import TonOpt.Prune

namespace TonOpt

open Lean System

structure Counts where
  candidates_tried : Nat := 0
  lifted_to_law : Nat := 0
  lifted_to_ton_prove : Nat := 0
  dead_pruned : Nat := 0
  glue_pruned : Nat := 0
  timeouts : Nat := 0
  deriving ToJson, FromJson

/-- Use the same logical file name during verification. In particular, private
names and file-relative elaboration see the input file's directory. -/
private def checkSource (file : FilePath) (source : String) (strict := true) :
    IO IO.Process.Output := do
  let cwd ← IO.FS.realPath (← IO.currentDir)
  let root := if ((cwd.toString ++ "/").isPrefixOf file.toString) then cwd
    else file.parent.getD cwd
  let args := #["-j1"] ++ (if strict then #["-DwarningAsError=true"] else #[]) ++
    #["-R", root.toString, "--stdin", file.toString]
  IO.Process.output { cmd := ((← findSysroot) / "bin" / "lean").toString, args } (some source)

private def requireChecked (file : FilePath) (source : String) (strict := true) : IO Unit := do
  let check ← checkSource file source strict
  if check.exitCode != 0 then
    throw <| IO.userError s!"verification failed for {file}\n{check.stdout}{check.stderr}"

private def withImports (fileName source : String) (bridge : Option Name) : IO String := do
  let (header, pos) ← headerEnd source fileName
  let mods := (#[`Kernel] ++ bridge.toArray).filter fun n =>
    !(Elab.headerToImports header).any (fun i => i.module == n && !i.isMeta)
  if mods.isEmpty then return source
  let eol := if source.contains "\r\n" then "\r\n" else "\n"
  let before := (0 : String.Pos.Raw).extract source pos
  let sep := if before.isEmpty || before.endsWith "\n" then "" else eol
  let added := mods.foldl (fun acc n => acc ++ "import " ++ n.toString ++ eol) ""
  return before ++ sep ++ added ++ pos.extract source source.rawEndPos

private structure Lift where
  decl : ScannedDecl
  form : TrialMode
  command : String

/-- Sites are in source order, and refer to the same, unmodified input. -/
private def render (source : String) (edits : Array Lift) : String := Id.run do
  let mut result := ""
  let mut cursor : String.Pos.Raw := 0
  for e in edits do
    result := result ++ cursor.extract source e.decl.site.commandStart ++ e.command
    cursor := e.decl.site.commandStop
  return result ++ cursor.extract source source.rawEndPos

/-- Run inside the compiler process whose dynamic header loaded the target's
extensions. The parent publishes only the strict-checked text produced here. -/
def optimize (env : Environment) (file snapshot candidate metrics : String)
    (bridge : Option Name) (lawMode ensureImport : Bool) (cap : Nat) : IO Unit := do
  let original ← IO.FS.readFile snapshot
  let source ← if ensureImport then withImports file original bridge else pure original
  requireChecked file source (strict := false)
  let target ← openTarget source file bridge env
  let timeouts ← IO.mkRef 0
  let verifyGlue := fun proposed => do
    let check ← checkSource file proposed
    if check.exitCode != 0 && (check.stdout ++ check.stderr).contains "(deterministic) timeout" then
      timeouts.modify (· + 1)
    return check.exitCode == 0
  let inspect := fun s => scan target s .index cap (includeLaws := true)
  let cuts ← prune source inspect verifyGlue cap
  let analysis ← scan target cuts.source (if lawMode then .law else .proof) cap
  let mut edits := #[]
  for d in analysis.decls do
    if d.timedOut then timeouts.modify (· + 1)
    let some form := d.lift | continue
    let command := if form == .law then lawCommand cuts.source d.site else proofCommand cuts.source d.site
    if command != d.site.commandStart.extract cuts.source d.site.commandStop then
      edits := edits.push ⟨d, form, command⟩
  let mut rewritten := render cuts.source edits
  -- Succeeding in the pre-command environment is necessary but a later
  -- command can still depend on the old proof or a generated declaration.
  if !edits.isEmpty && (← checkSource file rewritten).exitCode != 0 then
    let mut accepted := #[]
    for edit in edits do
      let next := accepted.push edit
      if (← checkSource file (render cuts.source next)).exitCode == 0 then accepted := next
    edits := accepted
    rewritten := render cuts.source edits
  -- Lifting multiple callers can also make a formerly shared private theorem dead.
  let newLaws := NameSet.ofArray ((edits.filter (·.form == .law)).map (·.decl.name))
  let finalCuts ← if rewritten != cuts.source && analysis.decls.any (fun d => isPrivateName d.name) then
      prune rewritten inspect verifyGlue cap (eligibleLaws := newLaws)
    else pure { source := rewritten }
  requireChecked file finalCuts.source
  let finalEnv ← if finalCuts.deadPruned + finalCuts.gluePruned > 0 then
      pure (← inspect finalCuts.source).env
    else pure analysis.env
  let mut laws : NameSet := {}
  let mut proofs := cuts.rewrittenCallers.union finalCuts.rewrittenCallers
  for edit in edits do
    if edit.form == .law then laws := laws.insert edit.decl.name
    else proofs := proofs.insert edit.decl.name
  let counts : Counts := {
    candidates_tried := cuts.deadPruned + cuts.gluePruned + analysis.decls.size
    lifted_to_law := laws.toList.countP (finalEnv.contains ·)
    lifted_to_ton_prove := proofs.toList.countP fun n => finalEnv.contains n && !laws.contains n
    dead_pruned := cuts.deadPruned + finalCuts.deadPruned
    glue_pruned := cuts.gluePruned + finalCuts.gluePruned
    timeouts := ← timeouts.get }
  IO.FS.writeFile candidate finalCuts.source
  IO.FS.writeFile metrics (toJson counts).compress

end TonOpt
