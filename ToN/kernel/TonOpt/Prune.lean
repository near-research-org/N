import TonOpt.Frontend

namespace TonOpt

open Lean

structure Pruned where
  source : String
  deadPruned : Nat := 0
  gluePruned : Nat := 0
  rewrittenCallers : NameSet := {}

/-- Count distinct direct callers in the checked module, including dependencies in types and
    references from definitions, opaque constants, and generated declarations. -/
private def callerMap (env : Environment) (helpers : NameSet) : NameMap (Array Name) := Id.run do
  let mut callers := {}
  for (caller, info) in env.toKernelEnv.constants.map₂ do
    for dep in info.getUsedConstantsAsSet do
      if helpers.contains dep then
        callers := callers.insert dep (((callers.find? dep).getD #[]).push caller)
  return callers

/-- Consume a newline only for a whole command beginning at the start of its line. In
    particular, leave trailing comments and the indentation of adjacent commands alone. -/
private def deletionEnd (source : String) (site : DeclSite) : String.Pos.Raw := Id.run do
  let start := site.commandStart
  let stop := site.commandStop
  if start != 0 && (start.prev source).get source != '\n' then return stop
  if stop.get source == '\n' then return stop.next source
  if stop.get source == '\r' && (stop.next source).get source == '\n' then
    return (stop.next source).next source
  return stop

private structure Proposal where
  source : String
  helper : Name
  caller : Option Name
  changedCaller : Bool := false
  boundedSource : Option String := none

private def isLaw (source : String) (site : DeclSite) : Bool :=
  site.keywordStart.extract source site.keywordStop == "law"

/-- Scope the heartbeat budget to the attempted declaration, inside any original
    command-scoped options. A tactic-level option does not reset the command budget. -/
private def boundedCommand (source rewritten : String) (site : DeclSite) (cap : Nat) : String :=
  let offset : String.Pos.Raw := ⟨site.declarationStart.byteIdx - site.commandStart.byteIdx⟩
  let column := ((FileMap.ofString source).toPosition site.declarationStart).column
  let indent := String.ofList (List.replicate column ' ')
  String.Pos.Raw.extract rewritten 0 offset ++ s!"set_option maxHeartbeats {cap} in\n" ++
    indent ++ offset.extract rewritten rewritten.rawEndPos

private def propose (source : String) (env : Environment) (helper : ScannedDecl)
    (callers : Array Name) (sites : NameMap ScannedDecl) (cap : Nat) : Option Proposal := do
  let site := helper.site
  let before := String.Pos.Raw.extract source 0 site.commandStart
  let stop := deletionEnd source site
  match callers.toList with
  | [] =>
    return { source := before ++ stop.extract source source.rawEndPos,
             helper := helper.name, caller := none }
  | [name] =>
    -- A single use by a definition, an auxiliary declaration, or in a previous command
    -- is not a source-level glue proof that can be discharged here.
    let caller ← sites.find? name
    let immutableLaw := isLaw source caller.site
    guard ((immutableLaw || caller.singleTheorem) && stop <= caller.site.commandStart)
    let info ← env.find? name
    guard (!info.type.getUsedConstantsAsSet.contains helper.name)
    let original := caller.site.commandStart.extract source caller.site.commandStop
    -- A law already elaborates via ton_prove. Its source can stay verbatim
    -- while checking whether the proof still succeeds without the helper.
    let rewritten := if immutableLaw then original else proofCommand source caller.site
    let between := stop.extract source caller.site.commandStart
    let after := caller.site.commandStop.extract source source.rawEndPos
    let bounded := before ++ between ++ boundedCommand source rewritten caller.site cap ++ after
    return { source := before ++ between ++ rewritten ++ after,
             helper := helper.name, caller := some name, changedCaller := rewritten != original,
             boundedSource := some bounded }
  | _ => none

/-- Analyze before lifting. After every accepted cut, recompute the compiled DAG and byte ranges.
    The caller's new proof is verified in a file from which the helper is already absent. -/
def prune (source : String) (scanSource : String → IO ScanResult)
    (verify : String → IO Bool) (heartbeats : Nat := 100000)
    (eligibleLaws : NameSet := {}) : IO Pruned := do
  let mut state : Pruned := { source }
  let mut analysis ← scanSource source
  for _ in [:analysis.decls.size] do
    -- Module-system declarations can acquire private visibility from their scope.
    let helpers := analysis.decls.filter fun d =>
      isPrivateName d.name && d.singleTheorem &&
        (!isLaw state.source d.site || eligibleLaws.contains d.name)
    if helpers.isEmpty then break
    let calls := callerMap analysis.env (NameSet.ofArray (helpers.map (·.name)))
    let sites := analysis.decls.foldl (fun m d => m.insert d.name d) (mkNameMap ScannedDecl)
    let mut accepted := false
    for helper in helpers do
      let callers := (calls.find? helper.name).getD #[]
      let some candidate := propose state.source analysis.env helper callers sites heartbeats | continue
      if let some bounded := candidate.boundedSource then
        unless ← verify bounded do continue
      unless ← verify candidate.source do continue
      analysis ← scanSource candidate.source
      let mut names := state.rewrittenCallers.erase candidate.helper
      if let some name := candidate.caller then
        if candidate.changedCaller then names := names.insert name
      state := { source := candidate.source,
                 deadPruned := state.deadPruned + candidate.caller.isNone.toNat,
                 gluePruned := state.gluePruned + candidate.caller.isSome.toNat,
                 rewrittenCallers := names }
      accepted := true
      break
    unless accepted do break
  return state

end TonOpt
