prelude
import ToN.Kernel.Library.Engine.Core
import ToN.Kernel.Library.Engine.EGraph
import ToN.Kernel.Library.Engine.Saturate
import ToN.Kernel.Library.Engine.Decisions

/-!
# Theory of N (`ToN`) — Kernel Library: Equilibrium Engine (`ToN/Kernel/Library/Engine.lean`)

Pure 3-layer mathematical kernel (ZERO speculative Prolog backward-chaining, ZERO stale `Rewrite.lean`):
  - **Layer 1 (Structural Logic):** Strictly AST-decreasing intro (`∀`, `PNot`, `PTrue`, `PEq.refl`),
    non-destructive `unpackContext`, `PAnd`, `POr`, `PExists` witness search, and constructive
    finite case splits (`tryDecisionSplit`, `tryQTriSplit`).
  - **Layer 2 (Confluent Mathematical Core):** `saturate` = Proof-Carrying E-Graph (`PEq`/`qEq`
    congruence closure & `Prop` transport) + Finite Non-Self-Nesting Ground Hypergraph Saturation
    + Nelson–Oppen `Poly` Balance Sheet. Controlled 1-step wrapper/Prop definition unfolding.
  - **Layer 3 (Structural Induction):** Generalized structural induction + 2nd-level `N` split.
-/

namespace ToN.Engine

open Lean Meta

partial def solveGoal (depth : Nat) (mvarId : MVarId) (unpacked : Array FVarId := #[]) : MetaM Bool := do
  let (mvarId, unpacked) ← unpackContext mvarId unpacked
  let go (d : Nat) (mv : MVarId) : MetaM Bool := solveGoal d mv unpacked
  mvarId.withContext do
    if depth == 0 then return false
    let target ← instantiateMVars (← mvarId.getType)

    -- ========================================================================
    -- Layer 1: Pure Structural Logic (Strictly AST-Decreasing)
    -- ========================================================================
    if ← tryCloseFromContext mvarId target then return true
    if ← tryClosePTrue mvarId target then return true
    if ← tryClosePEqRefl mvarId target then return true

    let targetR ← withTransparency .reducible (whnf target)
    if targetR.isForall then
      let mvarId' ← if targetR != target then mvarId.change targetR else pure mvarId
      let (_, mvarId'') ← mvarId'.intro1
      return ← go depth mvarId''
    if targetR.isAppOfArity ``ToN.PNot 1 then
      let mvarId' ← mvarId.change (mkForall `hNot .default targetR.appArg! (mkConst ``ToN.PFalse))
      let (_, mvarId'') ← mvarId'.intro1
      return ← go depth mvarId''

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
            if ← solveGoal (depth - 1) mBody.mvarId! unp then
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

    -- 1E. Single-constructor inductive `Prop` introduction (strictly AST-decreasing, e.g. `NotZeroPred.intro`,
    --     `NotComplexOne.intro`, `IsComplexZero.intro`, excluding `PEq`/`PExists`/`PTrue`/`PAnd`)
    if let some cName := targetR.getAppFn.constName? then
      if cName != ``ToN.PEq && cName != ``ToN.PExists && cName != ``ToN.PTrue && cName != ``ToN.PAnd then
        if let some (.inductInfo ind) := (← getEnv).find? cName then
          if ind.ctors.length == 1 && (← isProp targetR) then
            let s ← saveState
            try
              let ctor ← mkConstWithFreshMVarLevels ind.ctors[0]!
              let ctorTy ← inferType ctor
              let (mvars, binderInfos, concl) ← forallMetaTelescope ctorTy
              if ← safeDefEq concl targetR then
                let mut allOk := true
                for i in [:mvars.size] do
                  let mId := mvars[i]!.mvarId!
                  if !(← mId.isAssigned) then
                    let mTy ← instantiateMVars (← mId.getType)
                    if binderInfos[i]! == .instImplicit then
                      match ← trySynthInstance mTy with
                      | .some inst => mId.assign inst
                      | _ => allOk := false; break
                    else if ← isProp mTy then
                      if !(← go (depth - 1) mId) then allOk := false; break
                    else
                      allOk := false; break
                if allOk then
                  if ← finalizeRuleApp mvarId ctor mvars binderInfos then return true
            catch _ => pure ()
            restoreState s

    -- ========================================================================
    -- Layer 2: Single Confluent Mathematical Core (E-Graph + Saturation + Poly)
    -- ========================================================================
    let env ← getEnv
    if !target.hasMVar then
      let (closed, _) ← saturate mvarId target
      if closed then return true

    -- Constructive finite case splits (`nLeDec`/`qLeDec`/`posLeDec` & `qTri`)
    if depth >= 3 && exprHasAnyDec env target && target.hasFVar then
      if ← tryDecisionSplit mvarId target (min (depth - 1) 4) go then return true
    if target.isAppOfArity ``ToN.qEq 2 && depth >= 3 then
      if ← tryQTriSplit mvarId target (min (depth - 1) 4) go then return true

    -- Controlled 1-step Prop wrapper / logic definition unfolding (strictly finite)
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

    return false

-- ============================================================================
-- Layer 3: Generalized Structural Induction + 2nd-Level `N` Split
-- ============================================================================

def solveWithInduction (mvarId : MVarId) : MetaM Bool := do
  resetEngineBudget 150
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
    resetEngineBudget 200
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
        let sDirect ← saveState
        let mut solvedSg ← solveGoal 6 sgCur
        if !solvedSg then
          restoreState sDirect
          let sgMVar ← sgCur.withContext do
            let ty ← instantiateMVars (← sgCur.getType)
            let tyR ← reduceCtorApps ty
            if tyR != ty then sgCur.change tyR else pure sgCur
          solvedSg ← solveGoal 6 sgMVar
          if !solvedSg then
            solvedSg ← trySecondLevelSplit sgMVar
        if !solvedSg then
          allOk := false; break
      if allOk then return true
    catch _ => pure ()
    restoreState s
  if primaryBudget.1 >= primaryBudget.2.1 then
    engineBudgetRef.set primaryBudget
  satStatsRef.set primarySatStats
  return false

end ToN.Engine
