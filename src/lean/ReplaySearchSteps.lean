namespace NSearchReplay
open Lean Meta

-- Each instruction comes from N. Checking an application returns all its
-- remaining premises, including data arguments that unification did not fill.
private def step (g : MVarId) (op : String) : MetaM (List MVarId) := g.withContext do
  let first := (op.splitOn ":").head!
  let occurrence := first.toNat?
  let instruction := if occurrence.isSome then (op.drop (first.length + 1)).toString else op
  let kind := (instruction.splitOn ":").head!
  let arg := (instruction.drop (kind.length + 1)).toString
  if kind == "refl" then
    g.refl
    return []
  let value ← if kind.startsWith "local" then do
      let some i := arg.toNat? | failure
      let some id := (← getLCtx).getFVarIds[i]? | failure
      pure (mkFVar id)
    else do
      let n := arg.toName
      if let .str _ "eq_def" := n then executeReservedNameAction n
      mkConstWithFreshMVarLevels n
  if kind == "apply" || kind == "local" then
    return ← g.apply value {newGoals := .all}
  unless ["rewrite", "reverse", "localRewrite", "localReverse"].contains kind do failure
  let occs := if let some i := occurrence then .pos [i] else .all
  let r ← g.rewrite (← g.getType) value (kind == "reverse" || kind == "localReverse") {occs}
  return (← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds

private def prepare (goals : List MVarId) : MetaM (List MVarId) := do
  let remaining ← goals.filterM fun g => return !(← g.isAssigned)
  match remaining with
  | [] => return []
  | first :: rest => return (← first.intros).2 :: rest

private def advance (goals : List MVarId) (op : String) : MetaM (List MVarId) := do
  let first :: rest := goals | failure
  prepare ((← step first op) ++ rest)

private def start (ns : Name) : MetaM (Expr × List MVarId) := do
  let info ← getConstInfo (ns ++ `Scope1.statement)
  let some statement := info.value? | failure
  let root ← mkFreshExprSyntheticOpaqueMVar statement
  return (root, ← prepare [root.mvarId!])

private def replay (ns : Name) (ops : Array String) : MetaM (Expr × List MVarId) := do
  let (root, goals) ← start ns
  return (root, ← ops.foldlM advance goals)

private def certify (ns : Name) (root : Expr) : MetaM (Array Name) := do
  let proof ← instantiateMVars root
  if proof.hasMVar then throwError "unresolved N proof arguments"
  let info ← getConstInfo (ns ++ `Scope1.statement)
  let some statement := info.value? | failure
  let name := ns ++ `Scope1.by_search
  addDecl (.thmDecl {name, levelParams := info.levelParams, type := statement, value := proof})
  collectAxioms name

private def approved (axioms : Array Name) : Bool :=
  axioms.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·)

def check (ns : Name) (ops : Array String) : MetaM Unit := do
  let (root, goals) ← replay ns ops
  unless goals.isEmpty do throwError "N derivation has open comparisons"
  let axioms ← certify ns root
  unless approved axioms do throwError "unapproved dependencies: {axioms}"

end NSearchReplay
