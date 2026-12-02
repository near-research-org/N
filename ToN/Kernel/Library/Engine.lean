prelude
import ToN.Kernel.Library.Engine.Core
import ToN.Kernel.Library.Engine.EGraph
import ToN.Kernel.Library.Engine.Saturate
import ToN.Kernel.Library.Engine.Decisions
import ToN.Kernel.Library.Engine.Rewrite

/-!
# Theory of N (`ToN`) — Kernel Library: Equilibrium Engine (`ToN/Kernel/Library/Engine.lean`)

Clean, 6-stage mathematical orchestrator unifying:
  - **Stage 1:** Structural intro (`∀`, `PNot`, `PTrue`, `PEq.refl`), non-destructive `unpackContext`,
                 `PAnd` (`depth - 1`), `POr`, and `PExists` witness search
  - **Stage 2:** Confluent Mathematical Core (`saturate` = Proof-Carrying E-Graph +
                 Finite Ground Hypergraph Saturation with `gen ≤ 1` + Nelson–Oppen `Poly` Balance Sheet)
  - **Stage 3:** Higher-Order & Constructor Arrows (0-unassigned-var arrows FIRST across `@[ton]` + context)
  - **Stage 4:** Rewriting (`PEq` congruence/trans, `PEq.subst`, `qAdd` congr) & Constructive Splits (`qTri`, `Dec`)
  - **Stage 5:** 1-Step Controlled Wrapper Unfolding (`safeWhnfProp` / `unfoldDefinition?`, ZERO Peano `whnf`)
                 & non-nested Ex-Falso fallback
  - **Stage 6:** Generalized Structural Induction + 2nd-level `N` Split (`solveWithInduction`)
-/

namespace ToN.Engine

open Lean Meta

partial def solveGoal (depth : Nat) (mvarId : MVarId) (allowSat : Bool := true)
    (unpacked : Array FVarId := #[]) (allowExFalso : Bool := true) : MetaM Bool := do
  let (used, limit, stuck?) ← engineBudgetRef.get
  if used >= limit then
    if stuck?.isNone then
      let pretty ← mvarId.withContext do
        try
          let tStuck ← instantiateMVars (← mvarId.getType)
          return (← ppExpr tStuck).pretty
        catch _ => return "<opaque subgoal>"
      engineBudgetRef.set (used, limit, some pretty)
    return false
  if allowSat then
    engineBudgetRef.set (used + 1, limit, stuck?)
  let (mvarId, unpacked) ← unpackContext mvarId unpacked
  let go (d : Nat) (mv : MVarId) : MetaM Bool := solveGoal d mv true unpacked allowExFalso
  mvarId.withContext do
    if depth == 0 then return false
    let target ← instantiateMVars (← mvarId.getType)

    -- ========================================================================
    -- Stage 1: Structural Intro, Unpack & Witness Search
    -- ========================================================================

    -- 1A. Direct local context match / ex falso
    if !(target.hasMVar && target.isAppOf ``ToN.qLt) then
      if ← tryCloseFromContext mvarId target then return true

    -- 1B. Direct `PTrue` / `PEq.refl`
    if ← tryClosePTrue mvarId target then return true
    if ← tryClosePEqRefl mvarId target then return true

    -- 1C. Explicit `∀` / implication / `PNot` introduction (also peel `.reducible` `abbrev`s cleanly!)
    let targetR ← withTransparency .reducible (whnf target)
    if targetR.isForall then
      let mvarId' ← if targetR != target then mvarId.change targetR else pure mvarId
      let (_, mvarId'') ← mvarId'.intro1
      return ← go depth mvarId''
    if targetR.isAppOfArity ``ToN.PNot 1 then
      let mvarId' ← mvarId.change (mkForall `hNot .default targetR.appArg! (mkConst ``ToN.PFalse))
      let (_, mvarId'') ← mvarId'.intro1
      return ← go depth mvarId''

    -- 1D. Direct `kernelLawRules` hit BEFORE splitting `PAnd`
    if targetR.isAppOfArity ``ToN.PAnd 2 then
      for declName in kernelLawRules do
        let s ← saveState
        try
          let fn ← mkConstWithFreshMVarLevels declName
          let fnType ← inferType fn
          match ← tryMatchRuleDeferred target fnType #[] with
          | some (mvars, binderInfos, subgoals) =>
            if subgoals.isEmpty then
              if ← finalizeRuleApp mvarId fn mvars binderInfos then return true
          | none => pure ()
        catch _ => pure ()
        restoreState s

    -- 1E. Structural `PAnd` splitting (strictly decreasing on formula AST — preserves search `depth`!)
    if targetR.isAppOfArity ``ToN.PAnd 2 then
      let args := targetR.getAppArgs
      let s ← saveState
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      if ← go depth m1.mvarId! then
        let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
        if ← go depth m2.mvarId! then
          mvarId.assign (mkApp4 (mkConst ``ToN.PAnd.intro) args[0]! args[1]!
            (← instantiateMVars m1) (← instantiateMVars m2))
          return true
      restoreState s

    -- 1F. `POr` branching
    if targetR.isAppOfArity ``ToN.POr 2 then
      let args := targetR.getAppArgs
      let s ← saveState
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      if ← go (depth - 1) m1.mvarId! then
        mvarId.assign (mkApp3 (mkConst ``ToN.POr.inl) args[0]! args[1]! (← instantiateMVars m1))
        return true
      restoreState s
      let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
      if ← go (depth - 1) m2.mvarId! then
        mvarId.assign (mkApp3 (mkConst ``ToN.POr.inr) args[0]! args[1]! (← instantiateMVars m2))
        return true
      restoreState s
      return false

    -- 1G. `PExists` witness search (local vars + `N.zero` + pairwise `nAdd` sums + `PosQ` `squeeze`)
    if targetR.isAppOfArity ``ToN.PExists 2 then
      let args := targetR.getAppArgs
      let α := args[0]!; let pred := args[1]!
      let lvls := targetR.getAppFn.constLevels!
      let tryWitnessesOn (mv : MVarId) (unp : Array FVarId) (sumsFirst : Bool := false) : MetaM Bool := mv.withContext do
        let mut witnesses : Array Expr := #[]
        let lctx ← getLCtx
        for ldecl in lctx do
          if ldecl.isImplementationDetail then continue
          if ← safeDefEq ldecl.type α then
            witnesses := witnesses.push ldecl.toExpr
        if α.isConstOf ``ToN.N then
          let baseN := witnesses
          let mut sums : Array Expr := #[]
          if baseN.size >= 2 && baseN.size <= 4 then
            for i in [:baseN.size] do
              for j in [i+1:baseN.size] do
                sums := sums.push (mkApp2 (mkConst ``ToN.nAdd) baseN[i]! baseN[j]!)
          witnesses := if sumsFirst && !sums.isEmpty then sums ++ baseN ++ #[mkConst ``ToN.N.zero]
                       else baseN ++ #[mkConst ``ToN.N.zero] ++ sums
        for w in witnesses do
          let s ← saveState
          try
            let bodyTy ← whnfCore (mkApp pred w)
            let mBody ← mkFreshExprSyntheticOpaqueMVar bodyTy
            if ← solveGoal (depth - 1) mBody.mvarId! true unp allowExFalso then
              mv.assign (mkApp4 (mkConst ``ToN.PExists.intro lvls) α pred w (← instantiateMVars mBody))
              return true
          catch _ => pure ()
          restoreState s
        return false
      if ← tryWitnessesOn mvarId unpacked false then return true
      if α.isConstOf ``ToN.N && depth >= 2 then
        let mut posFvars : Array Expr := #[]
        let lctx ← getLCtx
        for ldecl in lctx do
          if !ldecl.isImplementationDetail && (← safeDefEq ldecl.type (mkConst ``ToN.PosQ)) then
            posFvars := posFvars.push ldecl.toExpr
        if !posFvars.isEmpty then
          let sps ← collectStructureProps
          let mut squeezeProps : Array Expr := #[]
          for (sp, spTy) in sps do
            let spTyW ← safeWhnfProp spTy
            if let .forallE _ dom body _ := spTyW then
              if (← safeDefEq dom (mkConst ``ToN.PosQ)) &&
                 body.isAppOfArity ``ToN.PExists 2 &&
                 body.getAppArgs[0]!.isConstOf ``ToN.N then
                squeezeProps := squeezeProps.push sp
          if !squeezeProps.isEmpty then
            let eps0 := posFvars[0]!
            let halfEps := mkApp2 (mkConst ``ToN.posMul) (mkConst ``ToN.posHalf) eps0
            let scaleOpts : Array Expr := if squeezeProps.size >= 2 then #[halfEps, eps0] else #[eps0, halfEps]
            for scaleE in scaleOpts do
              let sSq ← saveState
              try
                let mut mCur := mvarId
                for sp in squeezeProps do
                  let proof := mkApp sp scaleE
                  let proofTy ← inferType proof
                  let (_, mNext) ← (← mCur.assert `hSq proofTy proof).intro1
                  mCur := mNext
                let (mUnpacked, unp') ← unpackContext mCur unpacked
                if ← tryWitnessesOn mUnpacked unp' (squeezeProps.size >= 2) then return true
              catch _ => pure ()
              restoreState sSq

    -- ========================================================================
    -- Stage 2: Confluent Mathematical Core (E-Graph + Saturation + Poly Balance Sheet)
    -- ========================================================================
    let env ← getEnv
    let lctx ← getLCtx
    let ruleIdx := tonRulesExt.getState env
    let extRules ← ruleIdx.forTarget target

    let satState : SatState ←
      if allowSat && !target.hasMVar && !target.isAppOf ``ToN.HeightLe then
        let (closed, st) ← saturate mvarId target
        if closed then return true
        pure st
      else
        if !target.hasMVar then
          if ← tryDirectPolyFolders mvarId target #[] then return true
        pure {}

    let extraFacts := satState.extraFacts
    let structProps := satState.structProps

    -- Early constructive boolean decision split (`nLeDec`/`qLeDec`/`posLeDec`)
    if depth >= 3 && exprHasAnyDec env target && target.hasFVar then
      if ← tryDecisionSplit mvarId target (min (depth - 1) 4) go then return true

    -- ========================================================================
    -- Stage 3: Higher-Order & Constructor Arrows (0-Unassigned FIRST!)
    -- ========================================================================
    let ruleSubDepth := min (depth - 1) 4
    let tryApplyRule (fn fnType : Expr) (goalMVar : MVarId) (goalTy : Expr)
        (subExFalso : Bool := allowExFalso) (maxPFalseSubgoals : Nat := 10)
        (maxUnassigned? : Option Nat := none) (branchCap : Nat := 60) : MetaM Bool := do
      let tryMode (extraFirst : Bool) : MetaM Bool := do
        let s ← saveState
        let (used0, outerLimit, outerStuck) ← engineBudgetRef.get
        try
          match ← tryMatchRuleDeferred goalTy fnType extraFacts extraFirst false maxPFalseSubgoals maxUnassigned? with
          | some (mvars, binderInfos, subgoals) =>
            if !subgoals.isEmpty then
              let cappedLimit := min outerLimit (used0 + branchCap)
              engineBudgetRef.set (used0, cappedLimit, outerStuck)
            let mut allOk := true
            for sg in subgoals do
              if !(← solveGoal ruleSubDepth sg true unpacked subExFalso) then
                allOk := false; break
            let (used1, _, stuck1) ← engineBudgetRef.get
            engineBudgetRef.set (used1, outerLimit, if used1 >= outerLimit then stuck1 else outerStuck)
            if allOk then
              if ← finalizeRuleApp goalMVar fn mvars binderInfos then return true
          | none => pure ()
        catch _ =>
          let (used1, _, _) ← engineBudgetRef.get
          engineBudgetRef.set (used1, outerLimit, outerStuck)
        restoreState s
        return false
      if ← tryMode false then return true
      if goalTy.isConstOf ``ToN.PFalse && !extraFacts.isEmpty then
        if ← tryMode true then return true
      return false

    -- Assemble arrow candidates from local context + `satState.structProps` + `satState.extraFacts` (deduplicated)
    let mut implCandidates : Array (Expr × Expr) := #[]
    let mut seenCand : Std.HashSet Expr := {}
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        let e := ldecl.toExpr
        if !seenCand.contains e then
          seenCand := seenCand.insert e
          implCandidates := implCandidates.push (e, ldecl.type)
    for (sp, spTy) in structProps do
      if !seenCand.contains sp then
        seenCand := seenCand.insert sp
        implCandidates := implCandidates.push (sp, spTy)
    for (ef, efTy) in extraFacts do
      if !seenCand.contains ef then
        seenCand := seenCand.insert ef
        implCandidates := implCandidates.push (ef, efTy)

    let tryImplCandidates (maxUnassigned? : Option Nat := none) : MetaM Bool := do
      for (fn, rawTy) in implCandidates do
        let ltypeW ← safeWhnfProp rawTy
        if ltypeW.isForall || ltypeW.isAppOfArity ``ToN.PNot 1 then
          if ← tryApplyRule fn ltypeW mvarId target allowExFalso 10 maxUnassigned? then return true
      return false

    let tryRuleList (names : Array Name) (rev : Bool) (maxUnassigned? : Option Nat := none) : MetaM Bool := do
      for idx in [:names.size] do
        let declName := if rev then names[names.size - 1 - idx]! else names[idx]!
        try
          let fn ← mkConstWithFreshMVarLevels declName
          let fnType ← inferType fn
          if ← tryApplyRule fn fnType mvarId target allowExFalso 2 maxUnassigned? then return true
        catch _ => pure ()
      return false

    -- Pass A (deterministic, ZERO unassigned scalar guessing!):
    -- Run 0-unassigned local/struct arrows FIRST, then unfold `∀`-defined Prop goals directly
    -- before speculative global backward-chaining, then indexed `@[ton]` and `kernelLawRules`!
    if ← tryImplCandidates (some 0) then return true
    if isUnpackableLogicDef env target then
      let targetU ← safeWhnfProp target
      if targetU != target && targetU.isForall then
        let s ← saveState
        let mvarId' ← mvarId.change targetU
        if ← go (depth - 1) mvarId' then return true
        restoreState s
    if ← tryRuleList extRules true (some 0) then return true
    if ← tryRuleList kernelLawRules false (some 0) then return true

    -- Pass B (general deferred matching with witness unification):
    if target.isConstOf ``ToN.PFalse then
      if ← tryImplCandidates none then return true
    if ← tryRuleList extRules true (if target.isConstOf ``ToN.PFalse then some 1 else none) then return true
    if ← tryRuleList kernelLawRules false (if target.isConstOf ``ToN.PFalse then some 1 else none) then return true
    if target.hasMVar && target.isAppOf ``ToN.qLt then
      if ← tryCloseFromContext mvarId target extraFacts then return true
    if !target.isConstOf ``ToN.PFalse then
      if ← tryImplCandidates none then return true

    -- ========================================================================
    -- Stage 4: Rewriting & Constructive Splits
    -- ========================================================================
    if ← tryPEqGoal mvarId target (min depth 5) extraFacts ruleIdx.peqRules go then return true
    if depth >= 2 then
      if ← tryPEqSubst mvarId target ruleSubDepth extraFacts go then return true
    if target.isAppOfArity ``ToN.qEq 2 then
      let args := target.getAppArgs
      let lhs ← reduceCtorApps (← withTransparency .reducible (whnf args[0]!))
      let rhs ← reduceCtorApps (← withTransparency .reducible (whnf args[1]!))
      if lhs.isAppOfArity ``ToN.qAdd 2 && rhs.isAppOfArity ``ToN.qAdd 2 then
        let s ← saveState
        let lA := lhs.getAppArgs; let rA := rhs.getAppArgs
        let m1 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) lA[0]! rA[0]!)
        if ← go ruleSubDepth m1.mvarId! then
          let m2 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) lA[1]! rA[1]!)
          if ← go ruleSubDepth m2.mvarId! then
            mvarId.assign (← mkQAddCongrM (← instantiateMVars m1) (← instantiateMVars m2))
            return true
        restoreState s
      if depth >= 3 then
        if ← tryQTriSplit mvarId target ruleSubDepth go then return true
    if depth >= 3 then
      if ← tryDecisionSplit mvarId target ruleSubDepth go then return true

    -- ========================================================================
    -- Stage 5: 1-Step Controlled Wrapper Unfolding & Ex-Falso Fallback
    -- ========================================================================
    if isUnfoldableWrapper target then
      let targetW ← peelLawWrapper target
      if targetW != target then
        if ← tryClosePTrue mvarId targetW then return true
        if ← tryClosePEqRefl mvarId targetW then return true
        if targetW.isForall then
          let mvarId' ← mvarId.change targetW
          let (_, mvarId'') ← mvarId'.intro1
          return ← go depth mvarId''
        let s ← saveState
        let mvarId' ← mvarId.change targetW
        if ← go (depth - 1) mvarId' then return true
        restoreState s

    if isUnpackableLogicDef env target then
      let targetU ← safeWhnfProp target
      if targetU != target then
        let s ← saveState
        let mvarId' ← mvarId.change targetU
        if ← go (depth - 1) mvarId' then return true
        restoreState s

    -- Non-nested Ex-Falso fallback (never nest ex-falso inside failed ex-falso!)
    if allowExFalso && !target.isConstOf ``ToN.PFalse && depth >= 2 then
      for maxUn in [some 0, none] do
        for (fn, rawTy) in implCandidates do
          let ltypeW ← safeWhnfProp rawTy
          if ltypeW.isForall || ltypeW.isAppOfArity ``ToN.PNot 1 then
            let s2 ← saveState
            try
              let mFalse ← mkFreshExprSyntheticOpaqueMVar (mkConst ``ToN.PFalse)
              if ← tryApplyRule fn ltypeW mFalse.mvarId! (mkConst ``ToN.PFalse) false 10 maxUn then
                mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target (← instantiateMVars mFalse))
                return true
            catch _ => pure ()
            restoreState s2
      -- Arithmetic contradiction check via Balance Sheet (`0 < 0` or `qOne ≤ qZero`)
      if !target.hasMVar then
        let sContra ← saveState
        try
          let mFalse ← mkFreshExprSyntheticOpaqueMVar (mkConst ``ToN.PFalse)
          if ← tryDirectPolyFolders mFalse.mvarId! (mkConst ``ToN.PFalse) satState.polyFacts then
            mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target (← instantiateMVars mFalse))
            return true
        catch _ => pure ()
        restoreState sContra

    return false

-- ============================================================================
-- Stage 6: Generalized Structural Induction + 2nd-Level `N` Split Fallback
-- ============================================================================

def solveWithInduction (mvarId : MVarId) : MetaM Bool := do
  resetEngineBudget 300
  let s0 ← saveState
  if ← solveGoal 8 mvarId then return true
  let primaryBudget ← engineBudgetRef.get
  let primarySatStats ← satStatsRef.get
  restoreState s0
  let lctx ← mvarId.withContext getLCtx
  let mut candidates : Array (FVarId × Name) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let rawT ← mvarId.withContext (instantiateMVars ldecl.type)
    if ← mvarId.withContext (isProp rawT) then continue
    let t ← mvarId.withContext (withTransparency .reducible (whnf rawT))
    if let some constName := t.getAppFn.constName? then
      let env ← getEnv
      if let some (.inductInfo ind) := env.find? constName then
        if ind.ctors.length >= 2 && ind.ctors.length <= 3 then
          candidates := candidates.push (ldecl.fvarId, mkRecName constName)

  let rec trySecondLevelSplit (sgMVar : MVarId) : MetaM Bool := do
    let s2 ← saveState
    try
      let mut mCur := sgMVar
      while (← mCur.withContext (instantiateMVars (← mCur.getType))).isForall do
        let (_, mNext) ← mCur.intro1
        mCur := mNext
      let lctx2 ← mCur.withContext getLCtx
      let mut nVars : Array FVarId := #[]
      for ldecl in lctx2 do
        if ldecl.isImplementationDetail then continue
        let rawT ← mCur.withContext (instantiateMVars ldecl.type)
        if ← mCur.withContext (isProp rawT) then continue
        let t ← mCur.withContext (withTransparency .reducible (whnf rawT))
        if t.isConstOf ``ToN.N then nVars := nVars.push ldecl.fvarId
      for idx in [:nVars.size] do
        let fv2 := nVars[nVars.size - 1 - idx]!
        let s3 ← saveState
        try
          let mut rev2 : Array FVarId := #[]
          let mut seenFv2 := false
          for ldecl in lctx2 do
            if ldecl.isImplementationDetail then continue
            if ldecl.fvarId == fv2 then seenFv2 := true; continue
            if seenFv2 || (← mCur.withContext (isProp (← instantiateMVars ldecl.type))) then
              rev2 := rev2.push ldecl.fvarId
          let mRev2 ← if rev2.isEmpty then pure mCur else do
            let (_, mR) ← mCur.revert rev2 true
            pure mR
          let subs2 ← mRev2.induction fv2 ``ToN.N.rec
          let mut allOk2 := true
          for sg2 in subs2 do
            let mut sg2Cur := sg2.mvarId
            while (← sg2Cur.withContext (instantiateMVars (← sg2Cur.getType))).isForall do
              let (_, mn) ← sg2Cur.intro1
              sg2Cur := mn
            let sg2MVar ← sg2Cur.withContext do
              let ty ← instantiateMVars (← sg2Cur.getType)
              let tyR ← reduceCtorApps ty
              if tyR != ty then sg2Cur.change tyR else pure sg2Cur
            if !(← solveGoal 6 sg2MVar) then allOk2 := false; break
          if allOk2 then return true
        catch _ => pure ()
        restoreState s3
    catch _ => pure ()
    restoreState s2
    return false

  for idx in [:candidates.size] do
    let (fvId, recName) := candidates[candidates.size - 1 - idx]!
    resetEngineBudget 500
    let s ← saveState
    try
      let fvIsN ← mvarId.withContext do
        let some ldecl := (← getLCtx).find? fvId | pure false
        return (← withTransparency .reducible (whnf (← instantiateMVars ldecl.type))).isConstOf ``ToN.N
      let mut toRevert : Array FVarId := #[]
      let mut seenFv := false
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        if ldecl.fvarId == fvId then seenFv := true; continue
        if seenFv then
          toRevert := toRevert.push ldecl.fvarId
        else if fvIsN then
          let rawT ← mvarId.withContext (instantiateMVars ldecl.type)
          if ← mvarId.withContext (isProp rawT) then
            toRevert := toRevert.push ldecl.fvarId
          else if (← mvarId.withContext (withTransparency .reducible (whnf rawT))).isConstOf ``ToN.N then
            toRevert := toRevert.push ldecl.fvarId
      let mBase ← if toRevert.isEmpty then pure mvarId else do
        let (_, mR) ← mvarId.revert toRevert true
        pure mR
      let subgoals ← mBase.induction fvId recName
      let mut allOk := true
      for sg in subgoals do
        let mut sgCur := sg.mvarId
        while (← sgCur.withContext (instantiateMVars (← sgCur.getType))).isForall do
          let (_, mn) ← sgCur.intro1
          sgCur := mn
        let sgMVar ← sgCur.withContext do
          let ty ← instantiateMVars (← sgCur.getType)
          let tyR ← reduceCtorApps ty
          if tyR != ty then sgCur.change tyR else pure sgCur
        if !(← solveGoal 6 sgMVar) then
          if !(← trySecondLevelSplit sgMVar) then
            allOk := false; break
      if allOk then return true
    catch _ => pure ()
    restoreState s
  if primaryBudget.1 >= primaryBudget.2.1 then
    engineBudgetRef.set primaryBudget
  satStatsRef.set primarySatStats
  return false

end ToN.Engine
