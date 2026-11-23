namespace NSearchReplay
open Lean Meta

private structure Frame where
  previous : Meta.SavedState
  goals : List MVarId

private def workerReply (stdout : IO.FS.Handle) (message : String) : IO Unit := do
  stdout.putStrLn ("NSHORTSTATE " ++ message)
  stdout.flush

private def workerState (output : IO.FS.Handle) (ns : Name) (rules : ShortestRules) (root : Expr)
    (goals : List MVarId) : MetaM Bool := do
  match goals with
  | first :: _ =>
    workerReply output ("open " ++ toString (← first.withContext do pure (← getLCtx).getFVarIds.size))
    return true
  | [] =>
    let checked ← accept ns rules root
    workerReply output (if checked then "closed" else "invalid")
    return checked

-- Bend controls which operation to try and when to backtrack. Keep the local
-- metavariable context and elaborator snapshots inside Lean.
private partial def serve (input output : IO.FS.Handle) (ns : Name) (rules : ShortestRules) (baseline : Meta.SavedState)
    (root : Expr) (goals : List MVarId) (stack : List Frame) : MetaM Unit := do
  let request ← input.getLine
  if request.isEmpty || request.trimAscii == "quit" then return
  let request := request.trimAsciiEnd.toString
  if request == "start" then
    restoreSearchState baseline
    let (nextRoot, nextGoals) ← start ns
    let _ ← workerState output ns rules nextRoot nextGoals
    serve input output ns rules baseline nextRoot nextGoals []
  else if request == "pop" then
    let frame :: rest := stack | throwError "shortest-search worker stack is empty"
    restoreSearchState frame.previous
    workerReply output "ready"
    serve input output ns rules baseline root frame.goals rest
  else if request.startsWith "push " then
    let previous ← Meta.saveState
    let op := (request.drop 5).toString
    let result ← tryAdvance goals op
    if let some next := result then
      if ← workerState output ns rules root next then
        serve input output ns rules baseline root next ({previous, goals} :: stack)
        return
    else
      workerReply output "invalid"
    restoreSearchState previous
    serve input output ns rules baseline root goals stack
  else
    throwError "invalid shortest-search worker request"

def shortestWorker (ns : Name) (names excluded : Array String) (occurrences : Nat)
    (incumbent : Option (Array String)) : MetaM Unit := do
  let input ← IO.FS.Handle.mk "/dev/stdin" .read
  let output ← IO.FS.Handle.mk "/dev/stdout" .append
  let rules ← makeRules names excluded occurrences
  let baseline ← Meta.saveState
  if let some ops := incumbent then
    replayShortest ns rules ops
    restoreSearchState baseline
  workerReply output "ready"
  let (root, goals) ← start ns
  serve input output ns rules baseline root goals []

end NSearchReplay
