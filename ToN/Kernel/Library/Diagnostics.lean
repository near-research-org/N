prelude
import ToN.Kernel.Library.Engine

/-!
# Theory of N (`ToN`) — Kernel Library: Zero-Regex Semantic Diagnostics (`ToN/Kernel/Library/Diagnostics.lean`)

Computes exact exergy residues (`Φ(lhs)`, `Φ(rhs)`, `erased = Φ(rhs) - Φ(lhs)`),
4D Hurwitz spin axis differences (`‖Δ‖²`), and missing category rule premises when
an invalid or incomplete `claim` / `rule` / `ton!` fails to discharge.
-/

namespace ToN.Engine

open Lean Meta

private def evalHQ (e : Expr) : MetaM (Option (Array (Int × Nat))) := do
  if e.hasFVar then return none
  let e ← withTransparency .all (whnf e)
  if e.isAppOfArity ``ToN.HQ.mk 4 then
    let args := e.getAppArgs
    match ← evalQ args[0]!, ← evalQ args[1]!, ← evalQ args[2]!, ← evalQ args[3]! with
    | some w, some x, some y, some z => return some #[w, x, y, z]
    | _, _, _, _ => return none
  return none

private def fmtHQ (c : Array (Int × Nat)) : String :=
  s!"{fmtRat c[0]!} + ({fmtRat c[1]!})i + ({fmtRat c[2]!})j + ({fmtRat c[3]!})k"

private def diagnoseExergy (target : Expr) : MetaM (Option MessageData) := do
  let fn := target.getAppFn
  let args := target.getAppArgs
  let mut relKind : String := ""
  let mut phiLhs? : Option (Int × Nat) := none
  let mut phiRhs? : Option (Int × Nat) := none
  let mut lhsExpr : Expr := target
  let mut rhsExpr : Expr := target
  if args.size == 4 &&
     (fn.isConstOf ``ToN.Equilibrium || fn.isConstOf ``ToN.Apart ||
      fn.isConstOf ``ToN.Flow || fn.isConstOf ``ToN.OppFlow ||
      fn.isConstOf ``ToN.StrictFlow || fn.isConstOf ``ToN.StrictOppFlow ||
      fn.isConstOf ``ToN.NoFlow || fn.isConstOf ``ToN.NoOppFlow) then
    let α := args[0]!; let inst := args[1]!
    lhsExpr := args[2]!; rhsExpr := args[3]!
    phiLhs? ← evalQ (mkApp3 (mkConst ``ToN.Governed.phi) α inst lhsExpr)
    phiRhs? ← evalQ (mkApp3 (mkConst ``ToN.Governed.phi) α inst rhsExpr)
    relKind := if fn.isConstOf ``ToN.Equilibrium then "="
      else if fn.isConstOf ``ToN.Apart then "≠"
      else if fn.isConstOf ``ToN.Flow then "≤"
      else if fn.isConstOf ``ToN.OppFlow then "≥"
      else if fn.isConstOf ``ToN.StrictFlow then "<"
      else if fn.isConstOf ``ToN.StrictOppFlow then ">"
      else if fn.isConstOf ``ToN.NoFlow then "≰"
      else "≱"
  else if args.size == 2 &&
          (fn.isConstOf ``ToN.qEq || fn.isConstOf ``ToN.qLe || fn.isConstOf ``ToN.qLt) then
    lhsExpr := args[0]!; rhsExpr := args[1]!
    phiLhs? ← evalQ lhsExpr
    phiRhs? ← evalQ rhsExpr
    relKind := if fn.isConstOf ``ToN.qEq then "qEq"
      else if fn.isConstOf ``ToN.qLe then "qLe" else "qLt"
  else if args.size == 2 &&
          (fn.isConstOf ``ToN.posEq || fn.isConstOf ``ToN.posLe) then
    lhsExpr := args[0]!; rhsExpr := args[1]!
    phiLhs? ← evalQ (mkApp (mkConst ``ToN.qOfPos) lhsExpr)
    phiRhs? ← evalQ (mkApp (mkConst ``ToN.qOfPos) rhsExpr)
    relKind := if fn.isConstOf ``ToN.posEq then "posEq" else "posLe"
  match phiLhs?, phiRhs? with
  | some pL, some pR =>
    let diff := subRat pR pL
    let (dn, _) := diff
    let verdict :=
      if (relKind == "=" || relKind == "qEq" || relKind == "posEq") && dn != 0 then
        s!"Equilibrium violation: net imbalance erased = {fmtRat diff} ≠ 0"
      else if (relKind == "≤" || relKind == "qLe" || relKind == "posLe") && dn < 0 then
        s!"Free-Lunch violation: flowing uphill requires erased = {fmtRat diff} < 0"
      else if relKind == "≥" && dn > 0 then
        s!"Free-Lunch violation: opposite flow requires erased = {fmtRat (subRat pL pR)} < 0"
      else if (relKind == "<" || relKind == "qLt") && dn <= 0 then
        if dn == 0 then "Zero-erasure collapse: erased = 0 (sides are in equilibrium, not strictly ordered)"
        else s!"Arrow-of-Time reversal: erased = {fmtRat diff} < 0"
      else if relKind == ">" && dn >= 0 then
        if dn == 0 then "Zero-erasure collapse: erased = 0 (sides are in equilibrium, not strictly ordered)"
        else s!"Arrow-of-Time reversal: opposite erased = {fmtRat (subRat pL pR)} < 0"
      else if relKind == "≠" && dn == 0 then
        "Zero-erasure collapse: Φ(lhs) = Φ(rhs) (erased = 0; sides are in equilibrium)"
      else if relKind == "≰" && dn >= 0 then
        s!"Valid flow exists: erased = {fmtRat diff} ≥ 0 (cannot prove ≰)"
      else if relKind == "≱" && dn <= 0 then
        s!"Valid opposite flow exists: erased = {fmtRat (subRat pL pR)} ≥ 0 (cannot prove ≱)"
      else
        s!"Residue: erased = Φ(rhs) - Φ(lhs) = {fmtRat diff}"
    let trueRels :=
      if dn > 0 then m!"{lhsExpr} < {rhsExpr},  {lhsExpr} ≤ {rhsExpr},  {lhsExpr} ≠ {rhsExpr},  {lhsExpr} ≱ {rhsExpr}"
      else if dn < 0 then m!"{lhsExpr} > {rhsExpr},  {lhsExpr} ≥ {rhsExpr},  {lhsExpr} ≠ {rhsExpr},  {lhsExpr} ≰ {rhsExpr}"
      else m!"{lhsExpr} = {rhsExpr},  {lhsExpr} ≤ {rhsExpr},  {lhsExpr} ≥ {rhsExpr}"
    return some m!"  Exergy Diagnosis ({relKind}):\n    Φ(lhs) = {fmtRat pL},  Φ(rhs) = {fmtRat pR},  erased = Φ(rhs) - Φ(lhs) = {fmtRat diff}\n    Verdict: {verdict}\n    Holds instead: {trueRels}"
  | _, _ => return none

private def diagnoseHQ (target : Expr) : MetaM (Option MessageData) := do
  if !target.isAppOfArity ``ToN.hEq 2 then return none
  let args := target.getAppArgs
  match ← evalHQ args[0]!, ← evalHQ args[1]! with
  | some a, some b =>
    let dw := subRat a[0]! b[0]!; let dx := subRat a[1]! b[1]!
    let dy := subRat a[2]! b[2]!; let dz := subRat a[3]! b[3]!
    let normSq := addRat (addRat (sqRat dw) (sqRat dx)) (addRat (sqRat dy) (sqRat dz))
    let mut bad : Array String := #[]
    if dw.1 != 0 then bad := bad.push s!"1 (Δw = {fmtRat dw})"
    if dx.1 != 0 then bad := bad.push s!"i (Δx = {fmtRat dx})"
    if dy.1 != 0 then bad := bad.push s!"j (Δy = {fmtRat dy})"
    if dz.1 != 0 then bad := bad.push s!"k (Δz = {fmtRat dz})"
    let badStr := String.intercalate ", " bad.toList
    return some m!"  4D Hurwitz Spin Residue (lhs - rhs):\n    lhs = {fmtHQ a}\n    rhs = {fmtHQ b}\n    Δ   = {fmtHQ #[dw, dx, dy, dz]}   (‖Δ‖² = {fmtRat normSq})\n    Mismatched axes: {badStr}"
  | _, _ => return none

private def diagnoseMissingPremises (target : Expr) : MetaM (Option MessageData) := do
  let env ← getEnv
  let availStructs ← collectAvailStructs target
  let rules ← (tonRulesExt.getState env).forTarget target (some availStructs)
  let mut hints : Array MessageData := #[]
  for idx in [:rules.size] do
    if hints.size >= 3 then break
    let declName := rules[rules.size - 1 - idx]!
    let s ← saveState
    try
      let fn ← mkConstWithFreshMVarLevels declName
      let fnType ← inferType fn
      let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
      if ← safeDefEq concl target then
        for i in [:mvars.size] do
          if binderInfos[i]! == .instImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            match ← trySynthInstance (← instantiateMVars (← mvars[i]!.mvarId!.getType)) with
            | .some inst => mvars[i]!.mvarId!.assign inst
            | _ => pure ()
        let mut propPremises : Array MVarId := #[]
        for mv in mvars do
          let mId := mv.mvarId!
          if !(← mId.isAssigned) then
            if ← isProp (← instantiateMVars (← mId.getType)) then
              propPremises := propPremises.push mId
        match ← matchPropPremisesFromCtx propPremises 0 with
        | some missing =>
          let mut missStrs : Array String := #[]
          for mId in missing do
            let t ← instantiateMVars (← mId.getType)
            let pretty ← try pure (← ppExpr t).pretty catch _ => pure "<premise>"
            missStrs := missStrs.push s!"      • {pretty}"
          if !missStrs.isEmpty then
            let joined := String.intercalate "\n" missStrs.toList
            hints := hints.push m!"    Rule `{declName}` matches your goal, missing premise(s):\n{joined}"
        | none => pure ()
    catch _ => pure ()
    restoreState s
  if hints.isEmpty then return none
  return some (m!"  Closest Category Rules:\n" ++ MessageData.joinSep hints.toList "\n")

def buildFailureDiagnostic (id : Name) (target : Expr) : MetaM MessageData := do
  let mut parts : Array MessageData := #[
    m!"Equilibrium Engine could not discharge `{id}` of type:{indentExpr target}"
  ]
  let (egNodes, satFacts, satRounds) ← satStatsRef.get
  parts := parts.push m!"  Fixed point: {egNodes} E-Graph nodes, {satFacts} facts, {satRounds} rounds"
  let (used, limit, stuck?) ← engineBudgetRef.get
  if used >= limit then
    let stuckMsg := match stuck? with
      | some st => m!"\n    Stalled subgoal: {st}"
      | none => m!""
    parts := parts.push m!"  Interaction Budget Exhausted ({used}/{limit} steps):{stuckMsg}\n    Hint: Genuine category laws resolve in a few interactions — this usually means a missing premise/law or a Kernel engine bug."
  if let some ex ← diagnoseExergy target then parts := parts.push ex
  if let some hq ← diagnoseHQ target then parts := parts.push hq
  if let some mp ← diagnoseMissingPremises target then parts := parts.push mp
  return MessageData.joinSep parts.toList "\n"

end ToN.Engine
