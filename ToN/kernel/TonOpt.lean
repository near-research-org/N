import Kernel
import TonOpt.Driver
import TonOpt.ReadOnly

open Lean System

namespace TonOpt

private def usage := "ton_opt [--check | --apply] [--mode ton-law|external] [--bridge Mod] [--ensure-import]\n" ++
  "        [--heartbeats N] [--jobs K] [--out PATH] [--json PATH] FILE.lean ...\n" ++
  "ton_opt --index-only [--jobs K] [--json PATH] FILE.lean ...\n" ++
  "Check writes a verified copy (a temporary file by default). With several inputs, --out takes a directory."

private structure Config where
  apply : Bool := false
  check : Bool := false
  indexOnly : Bool := false
  lawMode : Bool := true
  ensureImport : Bool := false
  bridge : Option Name := none
  heartbeats : Nat := 100000
  jobs : Nat := 1
  out : Option FilePath := none
  json : Option FilePath := none
  files : Array FilePath := #[]

private def positive (flag value : String) : Except String Nat := do
  let some n := value.toNat? | throw s!"{flag} expects a positive integer"
  if n == 0 then throw s!"{flag} expects a positive integer"
  return n

private def validate (c : Config) : Except String Config := do
  if c.files.isEmpty then throw "provide at least one Lean file"
  if c.check && c.apply then throw "--check and --apply cannot be combined"
  if c.indexOnly && (c.apply || c.out.isSome || c.ensureImport) then
    throw "--index-only takes input files and an optional JSON destination"
  return c

private def arguments (args : List String) (c : Config := {}) : Except String Config := do
  match args with
  | [] => validate c
  | "--" :: rest => validate { c with files := c.files ++ rest.toArray.map FilePath.mk }
  | "--apply" :: rest => arguments rest { c with apply := true }
  | "--check" :: rest => arguments rest { c with check := true }
  | "--index-only" :: rest => arguments rest { c with indexOnly := true }
  | "--ensure-import" :: rest => arguments rest { c with ensureImport := true }
  | "--mode" :: "ton-law" :: rest => arguments rest { c with lawMode := true }
  | "--mode" :: "external" :: rest => arguments rest { c with lawMode := false }
  | "--bridge" :: mod :: rest =>
    let n := mod.toName
    if n.isAnonymous || n.toString != mod then throw s!"invalid module name {mod}"
    arguments rest { c with bridge := some n }
  | "--heartbeats" :: n :: rest => arguments rest { c with heartbeats := ← positive "--heartbeats" n }
  | "--jobs" :: n :: rest => arguments rest { c with jobs := ← positive "--jobs" n }
  | "--out" :: p :: rest => arguments rest { c with out := some ⟨p⟩ }
  | "--json" :: p :: rest => arguments rest { c with json := some ⟨p⟩ }
  | flag :: rest =>
    if flag.startsWith "-" then throw s!"invalid option or missing value: {flag}"
    arguments rest { c with files := c.files.push ⟨flag⟩ }

private structure Job where
  file : FilePath
  output : Option FilePath
  deriving Inhabited

private def destination (p : FilePath) : IO FilePath := do
  if ← p.pathExists then
    if (← p.metadata).type != .file then throw <| IO.userError s!"expected a file at {p}"
    return ← IO.FS.realPath p
  if let .ok _ ← p.symlinkMetadata.toBaseIO then throw <| IO.userError s!"unresolved link at {p}"
  let some name := p.fileName | throw <| IO.userError s!"missing filename in {p}"
  return (← IO.FS.realPath (p.parent.getD ".")) / name

private def samePath (a b : FilePath) : IO Bool := do
  if a == b then return true
  let existsA ← a.pathExists
  let existsB ← b.pathExists
  if existsA && existsB then
    return (← IO.Process.output { cmd := "test", args := #[a.toString, "-ef", b.toString] }).exitCode == 0
  if existsA || existsB || a.parent != b.parent then return false
  -- Missing destinations can still alias on case-insensitive or normalizing
  -- filesystems. Ask that filesystem how it compares the two basenames.
  let dir := a.withFileName s!".tonopt-names-{← IO.monoNanosNow}-{← IO.rand 0 0x7fffffff}"
  IO.FS.createDir dir
  try
    IO.FS.writeFile (dir / a.fileName.getD "") ""
    return ← (dir / b.fileName.getD "").pathExists
  finally IO.FS.removeDirAll dir

private def plan (cfg : Config) : IO (Array Job × Option FilePath) := do
  let files ← cfg.files.mapM IO.FS.realPath
  let json ← cfg.json.mapM destination
  let mut paths := files ++ json.toArray
  let mut jobs := #[]
  for file in files do
    if (← file.metadata).type != .file then throw <| IO.userError s!"expected an input file at {file}"
    let output ← cfg.out.mapM fun out => do
      let isDir ← out.isDir
      if files.size > 1 && !isDir then throw <| IO.userError "--out requires a directory for several inputs"
      destination (if isDir then out / file.fileName.getD "Candidate.lean" else out)
    paths := paths ++ output.toArray
    jobs := jobs.push { file, output }
  for (p, i) in paths.zipIdx do
    for q in paths.extract 0 i do
      if ← samePath p q then throw <| IO.userError s!"input/output paths overlap: {p}, {q}"
  return (jobs, json)

/-- Stage on the destination filesystem, preserve existing permissions, and rename.
The comparison under a lock prevents another cooperating apply from replacing a
source edited since the original snapshot. -/
private def publish (dest : FilePath) (value : String) (expected : Option String := none) : IO Unit := do
  let nonce ← IO.rand 0 0x7fffffff
  let tmp := dest.withFileName s!".tonopt-{← IO.monoNanosNow}-{nonce}.tmp"
  let create ← IO.FS.Handle.mk tmp .writeNew
  try
    IO.setAccessRights tmp { user := { read := true, write := true } }
    if ← dest.pathExists then
      let copy ← IO.Process.output { cmd := "cp", args := #["-p", dest.toString, tmp.toString] }
      if copy.exitCode != 0 then throw <| IO.userError copy.stderr
    -- Reopen with truncation after copying the destination's metadata.
    IO.FS.writeFile tmp value
    if let some original := expected then
      IO.FS.withFile dest .read fun handle => do
        handle.lock
        try
          if (← IO.FS.readFile dest) != original then
            throw <| IO.userError s!"{dest} changed during optimization"
          IO.FS.rename tmp dest
        finally handle.unlock
    else
      IO.FS.rename tmp dest
  finally
    create.flush
    if ← tmp.pathExists then IO.FS.removeFile tmp

private def measures (source : String) : Json := Id.run do
  let breaks := source.splitOn "\n"
  let lines := if source.isEmpty || source.endsWith "\n" then breaks.length - 1 else breaks.length
  let bytes := source.utf8ByteSize
  return Json.mkObj [("lines", toJson lines), ("bytes", toJson bytes), ("approx_tokens", toJson ((bytes + 3) / 4))]

private def invoke (header body : String) : IO Unit := do
  let result ← IO.Process.output {
    cmd := ((← findSysroot) / "bin" / "lean").toString
    args := #["-j1", "--stdin"] } (some (header ++ "\nrun_cmd do\n  let env ← Lean.getEnv\n  " ++ body ++ "\n"))
  if result.exitCode != 0 then
    throw <| IO.userError s!"Lean worker exited with code {result.exitCode}\n{result.stdout}{result.stderr}"

private def readJson (path : FilePath) : IO Json := do
  IO.ofExcept <| Json.parse (← IO.FS.readFile path)

private def indexFile (cfg : Config) (job : Job) (source : String) (dir : FilePath) : IO Json := do
  let (hdr, pos) ← headerEnd source job.file.toString
  let mods := (Elab.headerToImports hdr).map (·.module) ++ cfg.bridge.toArray
  let mut missing := #[]
  for mod in mods do
    if let .error _ ← (findOLean mod).toBaseIO then missing := missing.push mod
  let snapshot := dir / "input.lean"
  let result := dir / "index.json"
  IO.FS.writeFile snapshot source
  let mut header := ""
  if missing.isEmpty then
    header := (0 : String.Pos.Raw).extract source pos ++ "\n"
    if let some mod := cfg.bridge then header := header ++ s!"import {mod}\n"
    if Elab.HeaderSyntax.isModule hdr then header := header ++ "meta "
  header := header ++ "import TonOpt.ReadOnly\n"
  let file := reprStr job.file.toString
  let index := if missing.isEmpty then "TonOpt.indexInstalled src " ++ file ++ " env"
    else "TonOpt.indexSource " ++ file ++ " src (some env)"
  let body := "let src ← IO.FS.readFile " ++ reprStr snapshot.toString ++
    "\n  let report ← " ++ index ++ "\n  IO.FS.writeFile " ++ reprStr result.toString ++ " report.compress"
  invoke header body
  return (← readJson result).mergeObj <| Json.mkObj [("missing_imports", toJson (missing.map Name.toString))]

private def processFile (cfg : Config) (job : Job) : IO Json := IO.FS.withTempDir fun dir => do
  let source ← IO.FS.readFile job.file
  if cfg.indexOnly then return ← indexFile cfg job source dir
  let snapshot := dir / "input.lean"
  let candidate := dir / "candidate.lean"
  let metrics := dir / "metrics.json"
  IO.FS.writeFile snapshot source
  let header ← workerHeader source job.file.toString cfg.bridge `TonOpt.Driver
  let bridge := cfg.bridge.elim "none" fun mod => "(some (" ++ reprStr mod.toString ++ " : String).toName)"
  let body := "TonOpt.optimize env " ++ String.intercalate " "
    ([job.file, snapshot, candidate, metrics].map (reprStr ·.toString) ++
     [bridge, toString cfg.lawMode, toString cfg.ensureImport, toString cfg.heartbeats])
  invoke header body
  let rewritten ← IO.FS.readFile candidate
  let counts ← readJson metrics
  let dest ← match job.output with
    | some path => publish path rewritten; pure path
    | none =>
      if cfg.apply then pure job.file else do
        let outDir ← IO.FS.createTempDir
        let path := outDir / job.file.fileName.getD "Candidate.lean"
        try publish path rewritten
        catch e =>
          IO.FS.removeDirAll outDir
          throw e
        pure path
  if cfg.apply && rewritten != source then publish job.file rewritten (some source)
  return counts.mergeObj <| Json.mkObj [
    ("file", toJson job.file.toString), ("output", toJson dest.toString),
    ("applied", toJson (cfg.apply && rewritten != source)), ("before", measures source), ("after", measures rewritten)]

private def summary (report : Json) : IO Unit := do
  let file ← IO.ofExcept (report.getObjValAs? String "file")
  let out ← IO.ofExcept (report.getObjValAs? String "output")
  IO.println s!"\n### {file}\n\nVerified output: {out}\n\n| Metric | Before | After |\n|---|---:|---:|"
  let before ← IO.ofExcept (report.getObjVal? "before")
  let after ← IO.ofExcept (report.getObjVal? "after")
  for k in ["lines", "bytes", "approx_tokens"] do
    IO.println s!"| {k} | {← IO.ofExcept (before.getObjVal? k)} | {← IO.ofExcept (after.getObjVal? k)} |"
  IO.println "\n| Metric | Count |\n|---|---:|"
  for k in ["candidates_tried", "lifted_to_law", "lifted_to_ton_prove", "dead_pruned", "glue_pruned", "timeouts"] do
    IO.println s!"| {k} | {← IO.ofExcept (report.getObjVal? k)} |"

def run (args : List String) : IO Unit := do
  if args == ["--help"] || args == ["-h"] then IO.println usage; return
  let cfg ← IO.ofExcept (arguments args)
  initSearchPath (← findSysroot)
  let (jobs, json) ← plan cfg
  let mut reports := #[]
  let mut i := 0
  while i < jobs.size do
    let batch := jobs.extract i (i + cfg.jobs)
    i := i + cfg.jobs
    if batch.size == 1 then
      reports := reports.push (← processFile cfg batch[0]!)
    else
      let tasks ← batch.mapM fun job => IO.asTask (processFile cfg job) .dedicated
      let finished := tasks.map (·.get)
      for result in finished do reports := reports.push (← IO.ofExcept result)
  let result := if reports.size == 1 then reports[0]! else Json.arr reports
  if let some path := json then publish path (result.pretty ++ "\n")
  if cfg.indexOnly then IO.println result.pretty
  else
    for report in reports do summary report
    if json.isNone then IO.println s!"\n```json\n{result.compress}\n```"

end TonOpt

def main (args : List String) : IO UInt32 := do
  try
    TonOpt.run args
    return 0
  catch e =>
    IO.eprintln s!"ton_opt: {e}"
    return 1
