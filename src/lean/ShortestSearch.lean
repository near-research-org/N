namespace NSearchReplay
open Lean Meta

private structure ShortestRules where
  globals : Array Name
  banned : NameSet
  occurrences : Nat

private def intrinsicRules : Array Name :=
  #[`Iff.intro, `And.intro, `Exists.intro, `Or.inl, `Or.inr]

-- These generated files use the non-module import mode, which loads private
-- dependency bodies as well. Inspect types and proof/definition bodies.
private partial def usesBanned (env : Environment) (banned : NameSet)
    (todo : List Name) (seen : NameSet := {}) : Bool :=
  match todo with
  | [] => false
  | name :: rest =>
    if banned.contains name then true
    else if seen.contains name then usesBanned env banned rest seen
    else
      let deps := (env.find? name).map (·.getUsedConstantsAsSet.toList) |>.getD []
      usesBanned env banned (deps ++ rest) (seen.insert name)

private def choices (rules : ShortestRules) (goal : MVarId) : MetaM (Array String) :=
  goal.withContext do
    let locals := (← getLCtx).getFVarIds.size
    let mut ops := #["refl:"]
    for i in [:locals] do
      ops := ops.push s!"local:{i}"
    for name in rules.globals do
      ops := ops.push s!"apply:{name}"
    let mut rewrites := #[]
    for i in [:locals] do
      rewrites := rewrites ++ #[s!"localRewrite:{i}", s!"localReverse:{i}"]
    for name in rules.globals do
      rewrites := rewrites ++ #[s!"rewrite:{name}", s!"reverse:{name}"]
    for op in rewrites do
      ops := ops.push op
      for i in [:rules.occurrences] do
        ops := ops.push s!"{i + 1}:{op}"
    return ops

private def restoreSearchState (saved : Meta.SavedState) : MetaM Unit := do
  set saved.meta
  modifyThe Core.State fun _ => saved.core.toState

private def makeRules (names excluded : Array String) (occurrences : Nat) : MetaM ShortestRules := do
  let banned := excluded.foldl (fun set name => set.insert name.toName) ({} : NameSet)
  let mut globals := #[]
  for name in intrinsicRules ++ names.map String.toName do
    if let .str _ "eq_def" := name then executeReservedNameAction name
    let env := (← getEnv).setExporting false
    unless env.contains name do throwError "unknown shortest-search rule {name}"
    if usesBanned env banned [name] then
      throwError "shortest-search rule {name} uses an excluded declaration"
    unless globals.contains name do globals := globals.push name
  return {globals, banned, occurrences}

private def accept (ns : Name) (rules : ShortestRules) (root : Expr) : MetaM Bool := do
  let proof ← instantiateMVars root
  if proof.hasMVar then return false
  let (some statement) := (← getConstInfo (ns ++ `Scope1.statement)).value? | failure
  let env := (← getEnv).setExporting false
  if usesBanned env rules.banned (proof.getUsedConstants.toList ++ statement.getUsedConstants.toList) then
    return false
  return approved (← certify ns root)

private def replayShortest (ns : Name) (rules : ShortestRules) (ops : Array String) : MetaM Unit := do
  let (root, initial) ← start ns
  let mut goals := initial
  for op in ops do
    let first :: _ := goals | throwError "instruction after the last goal"
    unless (← choices rules first).contains op do
      throwError "instruction outside shortest-search rules: {op}"
    goals ← advance goals op
  unless goals.isEmpty do throwError "N derivation has open comparisons"
  unless ← accept ns rules root do throwError "N derivation failed dependency or proof checks"

def checkShortest (ns : Name) (names excluded : Array String) (occurrences : Nat)
    (ops : Array String) : MetaM Unit := do
  replayShortest ns (← makeRules names excluded occurrences) ops

private def tryAdvance (goals : List MVarId) (op : String) : MetaM (Option (List MVarId)) := do
  try
    return some (← advance goals op)
  catch e =>
    if e.isMaxRecDepth || e.isMaxHeartbeat then throw e
    match e with
    | .internal .. => throw e
    | .error .. => return none

private def atDepth (ns : Name) (rules : ShortestRules) (root : Expr) (goals : List MVarId)
    (path : Array String) (remaining : Nat) : MetaM (Option (Array String)) := do
  let first :: _ := goals |
    if remaining == 0 && (← accept ns rules root) then return some path else return none
  match remaining with
  | 0 => return none
  | remaining + 1 =>
    let saved ← Meta.saveState
    for op in ← choices rules first do
      let next ← tryAdvance goals op
      let result ← match next with
        | some pending => atDepth ns rules root pending (path.push op) remaining
        | none => pure none
      restoreSearchState saved
      if result.isSome then return result
    return none

private def progress (info : Json) : MetaM Unit := do
  let out ← IO.getStdout
  out.putStrLn ("NSHORTEST " ++ info.compress)
  out.flush

def shortest (ns : Name) (names excluded : Array String) (occurrences limit : Nat)
    (incumbent : Option (Array String)) : MetaM Unit := do
  let rules ← makeRules names excluded occurrences
  let saved ← Meta.saveState
  if let some ops := incumbent then
    replayShortest ns rules ops
    restoreSearchState saved
    progress (Json.mkObj [("incumbent", toJson ops)])
  progress (Json.mkObj [("started", toJson true)])
  let levels := incumbent.map (·.size) |>.getD (limit + 1)
  for depth in [:levels] do
    let (root, goals) ← start ns
    let result ← atDepth ns rules root goals #[] depth
    restoreSearchState saved
    if let some ops := result then
      replayShortest ns rules ops
      progress (Json.mkObj [("minimal", toJson ops)])
      return
    progress (Json.mkObj [("exhausted", toJson depth)])
  progress (Json.mkObj [("done", toJson true)])

end NSearchReplay
