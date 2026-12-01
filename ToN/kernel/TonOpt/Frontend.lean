import Lean
import TonOpt.Syntax

namespace TonOpt

open Lean Elab

inductive TrialMode where
  | index | law | proof
  deriving BEq, Inhabited, Repr

structure TargetContext where
  initialEnv : Environment
  imports : Array Import
  fileName : String

structure ScannedDecl where
  site : DeclSite
  name : Name
  singleTheorem : Bool
  lift : Option TrialMode
  timedOut : Bool

structure ScanResult where
  env : Environment
  decls : Array ScannedDecl

private def input (source fileName : String) :=
  Parser.mkInputContext source fileName

private def checkErrors (messages : MessageLog) : IO Unit := do
  if messages.hasErrors then
    let errors ← (messages.toArray.filter (·.severity == .error)).mapM (·.toString)
    throw <| IO.userError (String.join errors.toList)

private def parseHeader (ctx : Parser.InputContext) : IO (HeaderSyntax × Parser.ModuleParserState) := do
  let (header, ps, messages) ← Parser.parseHeader ctx
  checkErrors messages
  return (header, ps)

/-- Pair the parsed import header with its ending byte offset in the source on disk. -/
def headerEnd (source fileName : String) : IO (HeaderSyntax × String.Pos.Raw) := do
  let ctx := input source fileName
  let (header, ps) ← parseHeader ctx
  let pos := if source == ctx.inputString then ps.pos
    else originalPos (FileMap.ofString source) ctx.fileMap ps.pos
  return (header, pos)

/-- The stock Lean frontend calls `Lean.importModules` on this header, initializing
parser, tactic and attribute extensions before the worker runs in that environment.
Each file gets its own process because extension initialization is process-global. -/
def workerHeader (source fileName : String) (bridge : Option Name) (workerModule : Name) : IO String := do
  let (header, pos) ← headerEnd source fileName
  let mut worker := (0 : String.Pos.Raw).extract source pos ++ "\n"
  for mod in #[`Kernel] ++ bridge.toArray do
    unless header.imports.any (·.module == mod) do
      worker := worker ++ s!"import {mod}\n"
  return worker ++ (if header.isModule then "meta " else "") ++ s!"import {workerModule}\n"

def openTarget (source fileName : String) (bridge : Option Name) (importEnv : Environment) : IO TargetContext := do
  let (header, _) ← parseHeader (input source fileName)
  let imports := header.imports
  for mod in imports.map (·.module) ++ #[`Kernel] ++ bridge.toArray do
    unless (importEnv.getModuleIdx? mod).isSome do
      throw <| IO.userError s!"worker did not load {mod} for {fileName}"
  let file := System.FilePath.mk fileName
  let mainModule ← try moduleNameOfFileName file none catch _ => pure (.mkSimple (file.fileStem.getD "Target"))
  return { fileName, imports, initialEnv := importEnv.setMainModule mainModule }

private def parserContext (state : Command.State) : Parser.ParserModuleContext :=
  let scope := state.scopes.head!
  { env := state.env, options := scope.opts, currNamespace := scope.currNamespace, openDecls := scope.openDecls }

/-- Reuse Lean's declaration elaborator so section variables, scopes, visibility,
attributes and theorem-local hypotheses are available to the actual tactic. -/
private def elaborate (ctx : Parser.InputContext) (pos : String.Pos.Raw) (cmd : Syntax)
    (before : Command.State) : IO Command.State := do
  let context : Command.Context := {
    fileName := ctx.fileName, fileMap := ctx.fileMap, cmdPos := pos, snap? := none, cancelTk? := none }
  let result ← ((Command.elabCommandTopLevel cmd #[] context).run { before with snapshotTasks := #[] }).toBaseIO
  let after ← match result with
    | .ok (_, state) => pure state
    | .error error => throw <| IO.userError (← error.toMessageData.toString)
  let messages := after.snapshotTasks.foldl (init := after.messages) fun log task =>
    task.get.getAll.foldl (init := log) fun msgs snap => msgs ++ snap.diagnostics.msgLog
  return { after with messages, snapshotTasks := #[] }

private def newTheorem? (before after : Command.State) (site : DeclSite) : Option (Name × Bool) := Id.run do
  let written := site.name.eraseMacroScopes
  let expected := if (`_root_).isPrefixOf written then written.replacePrefix `_root_ .anonymous
    else before.scopes.head!.currNamespace ++ written
  let old := before.env.constants.map₂
  let mut added := #[]
  let mut name? := none
  let mut matchingNames := #[]
  for (n, ci) in after.env.constants.map₂.toList do
    if old.contains n then continue
    added := added.push (n, ci)
    if ci matches .thmInfo _ then
      if privateToUserName n == expected then name? := some n
      if (written.replacePrefix `_root_ .anonymous).isSuffixOf (privateToUserName n) then
        matchingNames := matchingNames.push n
  if name?.isNone && matchingNames.size == 1 then name? := matchingNames[0]?
  let some name := name? | return none
  if added.size == 1 then return some (name, true)
  -- Reflection and simplification can generate kernel proof constants beneath
  -- a theorem. Lean's own auxiliary-lemma registry distinguishes them from
  -- declarations written by the author in a mutual block or a `where` clause.
  let aux := (Meta.auxLemmasExt.getState after.env).lemmas
  let auxNames := aux.foldl (init := ({} : NameSet)) fun names _ (n, _) => names.insert n
  let single := added.all fun (n, ci) => n == name ||
    ((ci matches .thmInfo _) && (privateToUserName name).isPrefixOf (privateToUserName n) && auxNames.contains n)
  return some (name, single)

private inductive Outcome where
  | proved (info : ConstantInfo)
  | failed | timedOut

private def hasTimeout (messages : MessageLog) : IO Bool := do
  for m in messages.toArray do
    if m.severity == .error then
      if m.data.stripNestedTags.kind == `runtime.maxHeartbeats then return true
      if (← m.data.toString).contains "(deterministic) timeout" then return true
  return false

/-- A declaration can locally override the file's options via `... in`. Do not
let a source request for unbounded heartbeats disable the trial budget. -/
private partial def limitScopedOptions (cmd : Syntax) (cap : Nat) : Syntax :=
  if cmd.isOfKind ``Parser.Command.in then Id.run do
    let inner := limitScopedOptions cmd[2] cap
    let setting := cmd[0]
    if setting.isOfKind ``Parser.Command.«unlock_limits» then return inner
    if setting.isOfKind ``Parser.Command.«set_option» && setting[1].getId == `maxHeartbeats then
      let limit := setting[3].isNatLit?.getD 0
      if limit == 0 || limit > cap then
        return (cmd.setArg 0 (setting.setArg 3 (Syntax.mkNumLit (toString cap)).raw)).setArg 2 inner
    return cmd.setArg 2 inner
  else cmd

private def tryProof (fileName : String) (before : Command.State) (site : DeclSite)
    (proposed : String) (heartbeats : Nat) : IO Outcome := do
  let scope := before.scopes.head!
  let opts := Elab.async.set (maxHeartbeats.set scope.opts heartbeats) false
  let state := { before with messages := {}, scopes := { scope with opts } :: before.scopes.tail! }
  let ctx := input proposed fileName
  let pm := parserContext state
  let (cmd, ps, errors) := Parser.parseCommand ctx pm {} {}
  let (next, _, errors) := Parser.parseCommand ctx pm ps errors
  if errors.hasErrors || !next.isOfKind ``Parser.Command.eoi then return .failed
  let trial ← elaborate ctx 0 (limitScopedOptions cmd heartbeats) state
  if trial.messages.hasErrors then
    return if ← hasTimeout trial.messages then .timedOut else .failed
  if trial.messages.toArray.any (·.severity == .warning) then return .failed
  let some (n, _) := newTheorem? before trial site | return .failed
  let some ci := trial.env.find? n | return .failed
  return .proved ci

private def trial (fileName source : String) (before : Command.State) (cmd : Syntax) (site : DeclSite)
    (mode : TrialMode) (heartbeats : Nat) : IO (Option (TrialMode × ConstantInfo) × Bool) := do
  let forms := match mode with
    | .index => #[]
    | .law => #[TrialMode.law, .proof]
    | .proof => #[TrialMode.proof]
  for form in forms do
    let replacement := if form == .law then lawCommand source site else proofCommand source site
    let candidate := (cmd.getPos?.getD site.commandStart).extract source site.commandStart ++ replacement ++
      site.commandStop.extract source (cmd.getTailPos?.getD site.commandStop)
    match ← tryProof fileName before site candidate heartbeats with
    | .proved ci => return (some (form, ci), false)
    | .timedOut => return (none, true)
    | .failed => continue
  return (none, false)

/-- Try candidates on the persistent pre-command state. Only the original command
advances the file. A successful trial must produce the same kernel name and type. -/
def scan (target : TargetContext) (source : String) (mode : TrialMode := .index)
    (heartbeats : Nat := 100000) (includeLaws : Bool := false) : IO ScanResult := do
  let ctx := input source target.fileName
  let (_, ps) ← parseHeader ctx
  let rawMap := if source == ctx.inputString then none else some (FileMap.ofString source)
  let mut parser := ps
  let mut state := Command.mkState target.initialEnv {} (Elab.async.set {} false)
  let mut decls := #[]
  repeat
    let (cmd, next, errors) := Parser.parseCommand ctx (parserContext state) parser {}
    checkErrors errors
    if Parser.isTerminalCommand cmd then break
    let before := state
    let sites := if includeLaws && mode == .index then declSites cmd ++ (lawSite? cmd).toArray
      else declSites cmd
    let attempts ← sites.mapM fun site => trial target.fileName ctx.inputString before cmd site mode heartbeats
    state ← elaborate ctx parser.pos cmd before
    checkErrors state.messages
    for site in sites, (attempt, timedOut) in attempts do
      if let some (name, singleTheorem) := newTheorem? before state site then
        let lift := attempt.bind fun (form, proposal) => do
          let original ← state.env.find? name
          guard (proposal.name == name && proposal.type == original.type && proposal.levelParams == original.levelParams)
          return form
        let site := rawMap.elim site fun original => site.toOriginal original ctx.fileMap
        decls := decls.push { site, name, singleTheorem, lift, timedOut }
    parser := next
  return { env := state.env, decls }

end TonOpt
