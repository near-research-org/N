prelude
import ToN.Kernel.Library.Poly
import Lean.Elab.Command

/-!
# Theory of N (`ToN`) — Kernel Library: Equilibrium Engine (`ToN/Kernel/Library/Engine.lean`)

Folders 4 & 5 of the Equilibrium Engine:
  - Persistent `@[ton]` category motion rule registry (`tonRulesExt`)
  - Fast direct-first solving (runs Folders 1–3 on `lctx` BEFORE harvesting structure laws!)
  - `prelude`-native `PAnd`/`PExists` unpacking (`pAnd_left`/`pAnd_right`/`PExists.rec`)
  - Structure-field & quantified law harvester (1-endpoint & 2-endpoint matching)
  - Deferred witness unification (`qHalf_lt_midpoint`, `heightLe_intro`, `S.l_mirror`)
  - Constructive `qTri`, `nLeDec_cases`, `qLeDec_cases` case-splitting
  - Congruence, bidirectional `PEq` / `PEq.subst` rewriting, constructor-app reduction & auto-induction
-/

namespace ToN.Engine

open Lean Elab Command Meta

/-- Persistent global table of category motion rules (`@[ton]` / `rule`). -/
initialize tonRulesExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun arr n => arr.push n
    addImportedFn := fun arrs => arrs.foldl (fun acc a => acc ++ a) #[]
  }

initialize registerBuiltinAttribute {
  name := `ton
  descr := "Register a Theory of N category motion rule in the global Equilibrium Engine"
  add := fun declName _ _ => do
    modifyEnv fun env => tonRulesExt.addEntry env declName
}

def kernelLawRules : Array Name := #[
  ``ToN.equilibrium_of_peq,
  ``ToN.equilibrium_refl,
  ``ToN.flow_refl_law,
  ``ToN.flow_of_phi_dec,
  ``ToN.oppFlow_of_flow,
  ``ToN.strictFlow_of_phi_dec,
  ``ToN.strictOppFlow_of_strictFlow,
  ``ToN.noFlow_of_phi_dec,
  ``ToN.noOppFlow_of_noFlow,
  ``ToN.apart_of_noFlow_left,
  ``ToN.apart_of_noFlow_right,
  ``ToN.lt_half_imp_one_sub_gt_half,
  ``ToN.qNonneg_ofN,
  ``ToN.qNonneg_ofPos,
  ``ToN.qPos_ofPos,
  ``ToN.qSq_nonneg,
  ``ToN.posLe_refl,
  ``ToN.entry_product_formula,
  ``ToN.factored_product_formula,
  ``ToN.heightLe_one,
  ``ToN.heightLe_mul,
  ``ToN.heightLe_pow,
  ``ToN.heightLe_intro,
  ``ToN.heightLe_mono_eq,
  ``ToN.heightLe_mono,
  ``ToN.heightLe_nonneg,
  ``ToN.hecke3_hecke5_commute,
  ``ToN.nAdd_comm
]

def isUnpackableLogicDef (t : Expr) : Bool :=
  !t.isAppOf ``ToN.qLe && !t.isAppOf ``ToN.qLt && !t.isAppOf ``ToN.qNonneg &&
  !t.isAppOf ``ToN.qPos && !t.isAppOf ``ToN.nLe && !t.isAppOf ``ToN.nLt &&
  !t.isAppOf ``ToN.posLe && !t.isAppOf ``ToN.HeightLe && !t.isAppOf ``ToN.qEq &&
  !t.isAppOf ``ToN.posEq && !t.isAppOf ``ToN.PEq && !t.isForall && !isUnfoldableWrapper t

-- ============================================================================
-- 1. Structure-Law Harvester & Subterm Helpers
-- ============================================================================

private partial def harvestStructProps (depth : Nat) (e : Expr) (ty : Expr)
    (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return acc
  let tyW ← withTransparency .instances (whnf ty)
  let some structName := tyW.getAppFn.constName? | return acc
  let env ← getEnv
  if !isStructure env structName then return acc
  if structName == ``ToN.Q || structName == ``ToN.Z || structName == ``ToN.PosQ ||
     structName == ``ToN.CQ || structName == ``ToN.HQ || structName == ``ToN.PAnd ||
     structName == ``ToN.PExists then
    return acc
  let mut out := acc
  for fieldName in getStructureFields env structName do
    try
      let proj ← mkProjection e fieldName
      let projTy ← inferType proj
      if ← isProp projTy then
        out := out.push (proj, projTy)
      else if depth > 1 then
        out ← harvestStructProps (depth - 1) proj projTy out
    catch _ => pure ()
  return out

def collectStructureProps : MetaM (Array (Expr × Expr)) := do
  let lctx ← getLCtx
  let mut out : Array (Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if !(← isProp ty) then
      out ← harvestStructProps 2 ldecl.toExpr ty out
  return out

private partial def unpackGroundFact (depth : Nat) (pf : Expr) (ty : Expr)
    (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return acc.push (pf, ty)
  let ty ← instantiateMVars ty
  let tyW ← if ty.isAppOf ``ToN.PAnd then pure ty
            else if isUnpackableLogicDef ty then whnf ty
            else pure ty
  if tyW.isAppOfArity ``ToN.PAnd 2 then
    let args := tyW.getAppArgs
    let pfL := mkApp3 (mkConst ``ToN.pAnd_left) args[0]! args[1]! pf
    let pfR := mkApp3 (mkConst ``ToN.pAnd_right) args[0]! args[1]! pf
    let acc0 := if ty.isAppOfArity ``ToN.PAnd 2 || acc.any (fun (_, t) => t == ty) then acc else acc.push (pf, ty)
    let acc1 ← unpackGroundFact (depth - 1) pfL args[0]! acc0
    return ← unpackGroundFact (depth - 1) pfR args[1]! acc1
  if acc.any (fun (_, t) => t == ty) then return acc
  return acc.push (pf, ty)

private partial def collectSubterms (e : Expr) (acc : Array Expr) (unfoldFuel : Nat := 3) :
    MetaM (Array Expr) := do
  if acc.size >= 160 || e.hasLooseBVars then return acc
  let mut out := acc
  let eTy ← inferType e
  if !(← isProp eTy) && !e.isSort && !eTy.isSort then
    out := out.push e
  if unfoldFuel > 0 then
    if e.isProj then
      if let some p' ← reduceProj? e then
        if p' != e then
          return ← collectSubterms p' out (unfoldFuel - 1)
    let fn := e.getAppFn
    if fn.isProj then
      let .proj s i v := fn | pure ()
      if !v.isFVar then
        let vW ← withTransparency .instances (whnf v)
        if let some p' ← reduceProj? (Expr.proj s i vW) then
          let e'' ← whnfCore (mkAppN p' e.getAppArgs)
          if e'' != e then
            return ← collectSubterms e'' out (unfoldFuel - 1)
    if e.isAppOfArity ``ToN.posPow 2 && !e.appArg!.isFVar then
      let expW ← whnf e.appArg!
      if expW != e.appArg! then
        return ← collectSubterms (mkApp2 (mkConst ``ToN.posPow) e.getAppArgs[0]! expW) out (unfoldFuel - 1)
    if eTy.isConstOf ``ToN.PosQ && !e.isFVar &&
       !e.isAppOf ``ToN.PosQ.mk && !e.isAppOf ``ToN.posPow &&
       !e.isAppOf ``ToN.posMul && !e.isAppOf ``ToN.posAdd &&
       !e.isAppOf ``ToN.posDiv && !e.isAppOf ``ToN.posInv && !e.isConstOf ``ToN.posOne then
      if let some eU ← unfoldDefinition? e then
        let eU ← whnfCore eU
        if eU != e then
          out ← collectSubterms eU out (unfoldFuel - 1)
  match e with
  | .app f a =>
    out ← collectSubterms f out unfoldFuel
    out ← collectSubterms a out unfoldFuel
  | .proj _ _ s =>
    out ← collectSubterms s out unfoldFuel
  | _ => pure ()
  return out

private def sameHeadQuickM (a b : Expr) : MetaM Bool := do
  let aW ← withTransparency .instances (whnf a)
  let bW ← withTransparency .instances (whnf b)
  let fa := aW.getAppFn
  let fb := bW.getAppFn
  if fa.isMVar || fb.isMVar then return false
  match fa, fb with
  | .const na _, .const nb _ => return na == nb
  | .proj sa ia _, .proj sb ib _ => return sa == sb && ia == ib
  | .fvar faId, .fvar fbId => return faId == fbId
  | _, _ => return false

/-- Reduce constructor-driven recursive calls (`nAdd a (.succ k)`, `iterKatz J (.succ k) v`,
    `primeSumScaled ... (.cons ...)`, `nDivModAux ... (.succ fuel) a`, `match true with ...`)
    WITHOUT unfolding Kernel relation/ring primitives! -/
partial def reduceCtorApps (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
  | .mdata _ b => reduceCtorApps b
  | .app _ _ =>
    let fn := e.getAppFn
    let args ← e.getAppArgs.mapM reduceCtorApps
    let e' := mkAppN fn args
    if let some name := fn.constName? then
      if name != ``ToN.qEq && name != ``ToN.qLe && name != ``ToN.qLt &&
         name != ``ToN.qNonneg && name != ``ToN.qPos && name != ``ToN.posEq &&
         name != ``ToN.posLe && name != ``ToN.PEq && name != ``ToN.PAnd &&
         name != ``ToN.POr && name != ``ToN.PExists && name != ``ToN.PNot &&
         name != ``ToN.qAdd && name != ``ToN.qSub && name != ``ToN.qMul &&
         name != ``ToN.qNeg && name != ``ToN.qSq && name != ``ToN.qDivPos &&
         name != ``ToN.qOfPos && name != ``ToN.qInvPos && name != ``ToN.qOfN &&
         name != ``ToN.qPosPart && name != ``ToN.posMul && name != ``ToN.posAdd &&
         name != ``ToN.posDiv && name != ``ToN.posInv && name != ``ToN.Q.mk &&
         name != ``ToN.Z.mk && name != ``ToN.PosQ.mk && name != ``ToN.qLeDec &&
         name != ``ToN.nLeDec && name != ``ToN.posLeDec && !isUnfoldableWrapper e' then
        let env ← getEnv
        let hasCtorArg := args.any fun a =>
          match a.getAppFn.constName? with
          | some cn => match env.find? cn with | some (.ctorInfo _) => true | _ => false
          | none => false
        if hasCtorArg then
          if let some u ← unfoldDefinition? e' then
            let u ← zetaReduce (← whnfCore u)
            if u != e' then return ← reduceCtorApps u
          else
            let isMatchOrRec := (← isMatcher name) ||
              match env.find? name with | some (.recInfo _) => true | _ => false
            if isMatchOrRec then
              let u ← zetaReduce (← whnfCore e')
              if u != e' then return ← reduceCtorApps u
    return e'
  | .proj s i v =>
    let v' ← reduceCtorApps v
    let vZ ← if v'.isLet then zetaReduce v' else pure v'
    let p := Expr.proj s i vZ
    if let some p' ← reduceProj? p then return ← reduceCtorApps p'
    return p
  | _ => return e

-- ============================================================================
-- 2. Core Closing, Premise Matching, Unpacking & Boolean Decision Detection
-- ============================================================================

private def isDecAppWithFVar (env : Environment) (e : Expr) : Bool :=
  e.hasFVar && (e.isAppOf ``ToN.qLeDec || e.isAppOf ``ToN.nLeDec || e.isAppOf ``ToN.posLeDec ||
    exprMayContainConst env ``ToN.nLeDec 2 e || exprMayContainConst env ``ToN.qLeDec 2 e ||
    exprMayContainConst env ``ToN.posLeDec 2 e)

private def safePEqDefEq (a b : Expr) : MetaM Bool := do
  let env ← getEnv
  if isDecAppWithFVar env a || isDecAppWithFVar env b then
    return false
  if ← withTransparency .instances (isDefEq a b) then return true
  isDefEq a b

private def tryClosePEqRefl (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  if target.isAppOfArity ``ToN.PEq 3 then
    let args := target.getAppArgs
    let u ← getLevel args[0]!
    if args[1]! == args[2]! then
      mvarId.assign (mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!)
      return true
    let env ← getEnv
    if isDecAppWithFVar env args[1]! || isDecAppWithFVar env args[2]! then
      return false
    if ← isDefEq args[1]! args[2]! then
      mvarId.assign (mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!)
      return true
  return false

private def tryClosePTrue (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  if target.isConstOf ``ToN.PTrue then
    mvarId.assign (mkConst ``ToN.PTrue.intro)
    return true
  return false

private def tryCloseFromContext (mvarId : MVarId) (target : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  let targetP ← if isUnfoldableWrapper target then peelLawWrapper target else pure target
  let hasTargetP := targetP != target
  let isPEqTarget := target.isAppOfArity ``ToN.PEq 3
  let matchTy (t : Expr) : MetaM Bool := do
    if ← withTransparency .instances (isDefEq t target) then return true
    if hasTargetP then
      if ← withTransparency .instances (isDefEq t targetP) then return true
    if isPEqTarget && t.isAppOfArity ``ToN.PEq 3 then return ← safePEqDefEq t target
    return false
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ltype ← instantiateMVars ldecl.type
    if ← matchTy ltype then mvarId.assign ldecl.toExpr; return true
    let ltypeP ← peelLawWrapper ltype
    if ltypeP != ltype then
      if ← matchTy ltypeP then mvarId.assign ldecl.toExpr; return true
    if ltypeP.isConstOf ``ToN.PFalse then
      mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target ldecl.toExpr)
      return true
  for (pf, ty) in extraFacts do
    let ty ← instantiateMVars ty
    if ← matchTy ty then mvarId.assign pf; return true
    let tyP ← peelLawWrapper ty
    if tyP != ty then
      if ← matchTy tyP then mvarId.assign pf; return true
    if tyP.isConstOf ``ToN.PFalse then
      mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target pf)
      return true
  return false

partial def matchPropPremisesFromCtx (propMvars : Array MVarId) (idx : Nat)
    (extraFacts : Array (Expr × Expr) := #[]) (extraFirst : Bool := false) (skipArith : Bool := false) :
    MetaM (Option (Array MVarId)) := do
  if idx >= propMvars.size then return some #[]
  let mId := propMvars[idx]!
  if ← mId.isAssigned then
    return ← matchPropPremisesFromCtx propMvars (idx + 1) extraFacts extraFirst skipArith
  let mvType ← instantiateMVars (← mId.getType)
  if skipArith && (mvType.isAppOf ``ToN.qLt || mvType.isAppOf ``ToN.qLe || mvType.isAppOf ``ToN.posLe) then
    match ← matchPropPremisesFromCtx propMvars (idx + 1) extraFacts extraFirst skipArith with
    | some rest => return some (#[mId] ++ rest)
    | none => return none
  let mut cands : Array (Expr × Expr) := #[]
  if extraFirst then cands := extraFacts
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then cands := cands.push (ldecl.toExpr, ldecl.type)
  if !extraFirst then
    for ef in extraFacts do cands := cands.push ef
  for (pf, rawTy) in cands do
    let s ← saveState
    let ltype ← instantiateMVars rawTy
    let mut matched ← withTransparency .instances (isDefEq ltype mvType)
    if !matched && isUnpackableLogicDef ltype then
      if let some ltypeU ← unfoldDefinition? ltype then
        matched ← withTransparency .instances (isDefEq ltypeU mvType)
    if matched then
      mId.assign pf
      match ← matchPropPremisesFromCtx propMvars (idx + 1) extraFacts extraFirst skipArith with
      | some rest => return some rest
      | none => restoreState s
    else
      restoreState s
  match ← matchPropPremisesFromCtx propMvars (idx + 1) extraFacts extraFirst skipArith with
  | some rest => return some (#[mId] ++ rest)
  | none => return none

private def tryMatchRuleDeferred (target : Expr) (fnType : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) (extraFirst : Bool := false) (skipArith : Bool := false) :
    MetaM (Option (Array Expr × Array BinderInfo × Array MVarId)) := do
  let (mvars0, binderInfos0, concl0) ← forallMetaTelescope fnType
  let (mvars, binderInfos, concl) ←
    if concl0.isAppOfArity ``ToN.PNot 1 then
      let mP ← mkFreshExprSyntheticOpaqueMVar concl0.appArg!
      pure (mvars0.push mP, binderInfos0.push .default, mkConst ``ToN.PFalse)
    else
      pure (mvars0, binderInfos0, concl0)
  if !(← withTransparency .instances (isDefEq concl target)) then return none
  for i in [:mvars.size] do
    if binderInfos[i]! == .instImplicit then
      let mv := mvars[i]!
      if !(← mv.mvarId!.isAssigned) then
        match ← trySynthInstance (← instantiateMVars (← mv.mvarId!.getType)) with
        | .some inst => mv.mvarId!.assign inst
        | _ => pure ()
  let mut propPremises : Array MVarId := #[]
  for mv in mvars do
    let mId := mv.mvarId!
    if !(← mId.isAssigned) then
      if ← isProp (← instantiateMVars (← mId.getType)) then
        propPremises := propPremises.push mId
  let some subgoals ← matchPropPremisesFromCtx propPremises 0 extraFacts extraFirst skipArith | return none
  let mut unassignedScalars : Nat := 0
  for i in [:mvars.size] do
    let mId := mvars[i]!.mvarId!
    if !(← mId.isAssigned) then
      let mvType ← instantiateMVars (← mId.getType)
      if binderInfos[i]! == .instImplicit then
        match ← trySynthInstance mvType with
        | .some inst => mId.assign inst
        | _ => pure ()
      else if !(← isProp mvType) then
        if mvType.isForall then return none
        unassignedScalars := unassignedScalars + 1
  let maxUnassigned := if target.isConstOf ``ToN.PFalse && !skipArith then 3 else 1
  if unassignedScalars > maxUnassigned || (unassignedScalars > 0 && target.hasMVar) then
    return none
  return some (mvars, binderInfos, subgoals)

private def finalizeRuleApp (mvarId : MVarId) (fn : Expr) (mvars : Array Expr)
    (binderInfos : Array BinderInfo) : MetaM Bool := do
  for i in [:mvars.size] do
    let mId := mvars[i]!.mvarId!
    if !(← mId.isAssigned) then
      let mvType ← instantiateMVars (← mId.getType)
      if binderInfos[i]! == .instImplicit then
        match ← trySynthInstance mvType with
        | .some inst => mId.assign inst
        | _ => return false
      else
        return false
  mvarId.assign (← instantiateMVars (mkAppN fn mvars))
  return true

/-- Unpack any `PAnd` or `PExists` directly via `pAnd_left`/`pAnd_right` and `PExists.rec` (Folder 5). -/
private partial def unpackContext (mvarId : MVarId) (seen : Array FVarId := #[]) : MetaM MVarId :=
  mvarId.withContext do
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail || seen.contains ldecl.fvarId then continue
      let t ← instantiateMVars ldecl.type
      let tW ←
        if t.isAppOfArity ``ToN.PAnd 2 || t.isAppOfArity ``ToN.PExists 2 then pure t
        else if isUnpackableLogicDef t && (← isProp t) then whnf t
        else pure t
      if tW.isAppOfArity ``ToN.PAnd 2 then
        let s ← saveState
        try
          let args := tW.getAppArgs
          let pA := args[0]!; let pB := args[1]!
          let hL := mkApp3 (mkConst ``ToN.pAnd_left) pA pB ldecl.toExpr
          let hR := mkApp3 (mkConst ``ToN.pAnd_right) pA pB ldecl.toExpr
          let (_, m1) ← (← mvarId.assert `hL pA hL).intro1
          let (_, m2) ← (← m1.assert `hR pB hR).intro1
          let m3 ← m2.tryClear ldecl.fvarId
          return ← unpackContext m3 (seen.push ldecl.fvarId)
        catch _ => restoreState s
      else if tW.isAppOfArity ``ToN.PExists 2 then
        let s ← saveState
        try
          let args := tW.getAppArgs
          let α := args[0]!; let pred := args[1]!
          let lvls := tW.getAppFn.constLevels!
          let target ← instantiateMVars (← mvarId.getType)
          let bodyTy := mkForall `w .default α (mkForall `hw .default (mkApp pred (mkBVar 0)) target)
          let mNew ← mkFreshExprSyntheticOpaqueMVar bodyTy
          let motive := mkLambda `_ .default tW target
          mvarId.assign (mkApp5 (mkConst ``ToN.PExists.rec lvls) α pred motive mNew ldecl.toExpr)
          let (_, m1) ← mNew.mvarId!.intro1
          let (_, m2) ← m1.intro1
          let m3 ← m2.tryClear ldecl.fvarId
          return ← unpackContext m3 (seen.push ldecl.fvarId)
        catch _ => restoreState s
    return mvarId

private inductive DecisionKind where
  | natLe
  | qLe
  | posLe

private def exprHasAnyDec (env : Environment) (e : Expr) : Bool :=
  exprMayContainConst env ``ToN.nLeDec 2 e ||
  exprMayContainConst env ``ToN.qLeDec 2 e ||
  exprMayContainConst env ``ToN.posLeDec 2 e

/-- Find a symbolic `nLeDec a b`, `qLeDec a b`, or `posLeDec a b` inside `e`
    (AST-gated unfolding of wrappers like `cutoffTerm`/`nDivModAux`)
    so the engine can constructively case-split on it! -/
private partial def findDecisionExpr (depth : Nat) (e : Expr) :
    MetaM (Option (DecisionKind × Expr × Expr × Expr)) := do
  if depth == 0 || e.hasLooseBVars then return none
  let e ← instantiateMVars e
  if e.isAppOfArity ``ToN.nLeDec 2 && e.hasFVar then
    let args := e.getAppArgs
    return some (.natLe, e, args[0]!, args[1]!)
  if e.isAppOfArity ``ToN.qLeDec 2 && e.hasFVar then
    let args := e.getAppArgs
    return some (.qLe, e, args[0]!, args[1]!)
  if e.isAppOfArity ``ToN.posLeDec 2 && e.hasFVar then
    let args := e.getAppArgs
    return some (.posLe, e, args[0]!, args[1]!)
  let env ← getEnv
  if !exprHasAnyDec env e then return none
  match e with
  | .mdata _ b =>
    if let some r ← findDecisionExpr depth b then return some r
  | .app f a =>
    if let some r ← findDecisionExpr (depth - 1) f then return some r
    if let some r ← findDecisionExpr (depth - 1) a then return some r
  | .proj _ _ s =>
    if let some r ← findDecisionExpr (depth - 1) s then return some r
  | _ => pure ()
  if !e.isFVar && !e.isAppOf ``ToN.qEq && !e.isAppOf ``ToN.qLe && !e.isAppOf ``ToN.qLt &&
     !e.isAppOf ``ToN.PEq && !e.isAppOf ``ToN.qAdd && !e.isAppOf ``ToN.qSub &&
     !e.isAppOf ``ToN.qMul && !e.isAppOf ``ToN.qNeg && !e.isAppOf ``ToN.qOfPos &&
     !e.isAppOf ``ToN.qInvPos && !e.isAppOf ``ToN.qPosPart && !e.isAppOf ``ToN.Q.mk then
    if let some eU ← unfoldDefinition? e then
      let eU ← whnfCore eU
      if eU != e && !eU.isAppOf ``ToN.Q.mk then
        return ← findDecisionExpr (depth - 1) eU
  return none

/-- Unfold definitions along the path to `decExpr` so `kabstract targetExp decExpr` succeeds. -/
private partial def exposeSubterm (depth : Nat) (e decExpr : Expr) : MetaM Expr := do
  if depth == 0 || e.hasLooseBVars then return e
  let e ← instantiateMVars e
  if e == decExpr then return e
  if (e.find? (· == decExpr)).isSome then return e
  let env ← getEnv
  if !exprHasAnyDec env e then return e
  match e with
  | .mdata _ b => exposeSubterm depth b decExpr
  | .app _ _ =>
    let fn := e.getAppFn
    let args ← e.getAppArgs.mapM (exposeSubterm (depth - 1) · decExpr)
    let e' := mkAppN fn args
    if (e'.find? (· == decExpr)).isSome then return e'
    if let some name := fn.constName? then
      if name != ``ToN.qEq && name != ``ToN.qLe && name != ``ToN.qLt &&
         name != ``ToN.PEq && name != ``ToN.nLeDec && name != ``ToN.qLeDec &&
         name != ``ToN.posLeDec && !isUnfoldableWrapper e' then
        if let some eU ← unfoldDefinition? e' then
          let eU ← whnfCore eU
          if eU != e' then
            return ← exposeSubterm (depth - 1) eU decExpr
    return e'
  | .proj s i v =>
    let v' ← exposeSubterm (depth - 1) v decExpr
    let p := Expr.proj s i v'
    if let some p' ← reduceProj? p then return ← exposeSubterm (depth - 1) p' decExpr
    return p
  | _ => return e

private partial def collectMVarCalls (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.hasLooseBVars || !e.hasMVar then acc
  else
    let acc1 :=
      if e.isApp && !e.getAppFn.isMVar then
        let fn := e.getAppFn
        if fn.isProj then
          acc.push e
        else
          match fn.constName? with
          | some n =>
            if n != ``ToN.qEq && n != ``ToN.qLe && n != ``ToN.qLt &&
               n != ``ToN.posEq && n != ``ToN.posLe && n != ``ToN.PEq &&
               n != ``ToN.Equilibrium && n != ``ToN.Governed &&
               n != ``ToN.PAnd && n != ``ToN.POr && n != ``ToN.PExists && n != ``ToN.PNot &&
               n != ``ToN.qAdd && n != ``ToN.qSub && n != ``ToN.qMul && n != ``ToN.qNeg &&
               n != ``ToN.nAdd && n != ``ToN.nMul && n != ``Prod.fst && n != ``Prod.snd &&
               n != ``HAdd.hAdd && n != ``HSub.hSub && n != ``HMul.hMul && n != ``HDiv.hDiv &&
               n != ``OfNat.ofNat then
              acc.push e
            else acc
          | none => acc
      else acc
    match e with
    | .app _ _ => e.getAppArgs.foldl (fun a arg => collectMVarCalls arg a) acc1
    | .proj _ _ s => collectMVarCalls s acc1
    | _ => acc1

private def collectStructNamesInExpr (env : Environment) (e : Expr) (acc : NameSet) : NameSet :=
  e.foldConsts acc fun c s =>
    if isStructure env c && c != ``ToN.Q && c != ``ToN.Z && c != ``ToN.PosQ &&
       c != ``ToN.CQ && c != ``ToN.HQ && c != ``ToN.PAnd && c != ``ToN.PExists && c != ``Prod then
      s.insert c
    else s

private partial def hasMissingBinderStruct (env : Environment) (avail : NameSet) : Expr → Bool
  | .forallE _ dom body _ =>
    let missing :=
      match dom.getAppFn.constName? with
      | some c =>
        isStructure env c && c != ``ToN.Q && c != ``ToN.Z && c != ``ToN.PosQ &&
        c != ``ToN.CQ && c != ``ToN.HQ && c != ``ToN.PAnd && c != ``ToN.PExists &&
        c != ``Prod && !avail.contains c
      | none => false
    missing || hasMissingBinderStruct env avail body
  | _ => false

def harvestGroundStructFacts (target : Expr) (structProps : Array (Expr × Expr))
    (solvePremise : MVarId → MetaM Bool) : MetaM (Array (Expr × Expr)) := do
  let mut ground : Array (Expr × Expr) := #[]
  let mut subterms ← collectSubterms target #[]
  let mut localQuant : Array (Expr × Expr) := #[]
  let mut nFvars : Array Expr := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let lt ← instantiateMVars ldecl.type
    if lt.isConstOf ``ToN.N then
      nFvars := nFvars.push ldecl.toExpr
    if lt.isAppOf ``ToN.qEq || lt.isAppOf ``ToN.posEq || lt.isAppOf ``ToN.qLe || lt.isAppOf ``ToN.posLe then
      subterms ← collectSubterms lt subterms
    else if ← isProp lt then
      let ltW ← if lt.isForall then pure lt else if isUnpackableLogicDef lt then whnf lt else pure lt
      if ltW.isForall then
        localQuant := localQuant.push (ldecl.toExpr, ltW)
  if !structProps.isEmpty && nFvars.size == 2 then
    subterms := subterms.push (mkApp2 (mkConst ``ToN.nAdd) nFvars[0]! nFvars[1]!)

  let tryInstantiate (fn fnType : Expr) (subs : Array Expr) (acc : Array (Expr × Expr)) :
      MetaM (Array (Expr × Expr)) := do
    let fnType ← instantiateMVars fnType
    if !fnType.isForall then
      return ← unpackGroundFact 4 fn fnType acc
    let mut out := acc
    -- (a) Premise-driven forward chaining
    let s1 ← saveState
    try
      let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
      let mut propMvars : Array MVarId := #[]
      for mv in mvars do
        if ← isProp (← instantiateMVars (← mv.mvarId!.getType)) then
          propMvars := propMvars.push mv.mvarId!
      if !propMvars.isEmpty then
        if let some rem ← matchPropPremisesFromCtx propMvars 0 out then
          if rem.isEmpty then
            let mut allAssigned := true
            for i in [:mvars.size] do
              let mId := mvars[i]!.mvarId!
              if !(← mId.isAssigned) then
                if binderInfos[i]! == .instImplicit then
                  match ← trySynthInstance (← instantiateMVars (← mId.getType)) with
                  | .some inst => mId.assign inst
                  | _ => allAssigned := false; break
                else
                  allAssigned := false; break
            if allAssigned then
              out ← unpackGroundFact 4 (← instantiateMVars (mkAppN fn mvars)) (← instantiateMVars concl) out
    catch _ => pure ()
    restoreState s1

    -- (b) Subterm-driven matching (1-endpoint & 2-endpoint for rules like `real_lo_le_hi x m n`!)
    let extractPair (conclP : Expr) : Option (Expr × Expr) :=
      if conclP.isAppOfArity ``ToN.qEq 2 || conclP.isAppOfArity ``ToN.posEq 2 ||
         conclP.isAppOfArity ``ToN.qLe 2 || conclP.isAppOfArity ``ToN.posLe 2 then
        let a := conclP.getAppArgs; some (a[0]!, a[1]!)
      else if conclP.isAppOfArity ``ToN.PEq 3 then
        let a := conclP.getAppArgs; some (a[1]!, a[2]!)
      else if conclP.getAppArgs.size == 2 && !conclP.isAppOf ``ToN.PAnd && !conclP.isAppOf ``ToN.POr then
        let a := conclP.getAppArgs; some (a[0]!, a[1]!)
      else none

    let finishMatch (mvars : Array Expr) (binderInfos : Array BinderInfo) (concl : Expr)
        (curAcc : Array (Expr × Expr)) : MetaM (Option (Array (Expr × Expr))) := do
      let mut propMvars : Array MVarId := #[]
      for i in [:mvars.size] do
        let mId := mvars[i]!.mvarId!
        if !(← mId.isAssigned) then
          let mt ← instantiateMVars (← mId.getType)
          if binderInfos[i]! == .instImplicit then
            match ← trySynthInstance mt with
            | .some inst => mId.assign inst
            | _ => pure ()
          else if ← isProp mt then
            propMvars := propMvars.push mId
      let some rem ← matchPropPremisesFromCtx propMvars 0 curAcc | return none
      for sg in rem do
        let sgTy ← instantiateMVars (← sg.getType)
        if sgTy.hasMVar then return none
        if sgTy.isAppOf `ToN.ModEq || sgTy.isAppOf `ToN.matEq then return none
        if !(← solvePremise sg) then return none
      for mv in mvars do
        if !(← mv.mvarId!.isAssigned) then return none
      let pf ← instantiateMVars (mkAppN fn mvars)
      let cInst ← instantiateMVars concl
      let conclP ← peelLawWrapper cInst
      if let some (epL, epR) := extractPair conclP then
        if ← withTransparency .instances (isDefEq epL epR) then return none
      return some (← unpackGroundFact 4 pf cInst curAcc)

    let tryMatchSub (onLhs : Bool) (sub : Expr) (curAcc : Array (Expr × Expr)) :
        MetaM (Array (Expr × Expr)) := do
      let s ← saveState
      try
        let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
        let conclP ← peelLawWrapper concl
        if let some (epL, epR) := extractPair conclP then
          let ep := if onLhs then epL else epR
          if ← sameHeadQuickM ep sub then
            if ← withTransparency .instances (isDefEq ep sub) then
              if let some res ← finishMatch mvars binderInfos concl curAcc then
                restoreState s
                return res
              -- If 1 endpoint left an unassigned mvar on the other endpoint (e.g. `real_lo_le_hi x m n`), match the 2nd endpoint too!
              let epOther ← instantiateMVars (if onLhs then epR else epL)
              if epOther.hasMVar then
                for sub2 in subs do
                  let s2 ← saveState
                  try
                    if ← sameHeadQuickM epOther sub2 then
                      if ← withTransparency .instances (isDefEq epOther sub2) then
                        if let some res ← finishMatch mvars binderInfos concl curAcc then
                          restoreState s
                          return res
                  catch _ => pure ()
                  restoreState s2
      catch _ => pure ()
      restoreState s
      return curAcc

    let tryMatchCall (sub : Expr) (curAcc : Array (Expr × Expr)) :
        MetaM (Array (Expr × Expr)) := do
      let s ← saveState
      try
        let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
        let conclP ← peelLawWrapper concl
        let calls := collectMVarCalls conclP #[]
        for call in calls do
          let s2 ← saveState
          try
            if ← sameHeadQuickM call sub then
              if ← withTransparency .instances (isDefEq call sub) then
                if let some res ← finishMatch mvars binderInfos concl curAcc then
                  restoreState s
                  return res
          catch _ => pure ()
          restoreState s2
      catch _ => pure ()
      restoreState s
      return curAcc

    let startSize := out.size
    for sub in subs do
      if out.size >= startSize + 8 || out.size >= 40 then break
      let before := out.size
      out ← tryMatchSub true sub out
      if out.size == before then
        out ← tryMatchSub false sub out
      if out.size == before then
        out ← tryMatchCall sub out
    return out

  for (fn, fnType) in structProps do
    if ground.size >= 20 then break
    ground ← tryInstantiate fn fnType subterms ground
    if nFvars.size == 2 then
      if let .forallE _ dom body _ := fnType then
        if dom.isConstOf ``ToN.N && !body.isForall then
          let nSum := mkApp2 (mkConst ``ToN.nAdd) nFvars[0]! nFvars[1]!
          ground ← unpackGroundFact 4 (mkApp fn nSum) (body.instantiate1 nSum) ground
  for (fn, fnType) in localQuant do
    if ground.size >= 28 then break
    ground ← tryInstantiate fn fnType subterms ground
  let env ← getEnv
  let mut availStructs : NameSet := collectStructNamesInExpr env target {}
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      availStructs := collectStructNamesInExpr env (← instantiateMVars ldecl.type) availStructs
  for sub in subterms do
    availStructs := collectStructNamesInExpr env sub availStructs
    try
      availStructs := collectStructNamesInExpr env (← inferType sub) availStructs
    catch _ => pure ()
  let extRules := tonRulesExt.getState env
  let tryExtRulesOn (avail : NameSet) (subs : Array Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    let mut out := acc
    for idx in [:extRules.size] do
      if out.size >= 40 then break
      let declName := extRules[extRules.size - 1 - idx]!
      try
        let fn ← mkConstWithFreshMVarLevels declName
        let fnType ← inferType fn
        if hasMissingBinderStruct env avail fnType then continue
        let (mvars, _, concl) ← forallMetaTelescope fnType
        let conclP ← peelLawWrapper concl
        if conclP.isAppOfArity ``ToN.posEq 2 || conclP.isAppOfArity ``ToN.qEq 2 ||
           conclP.isAppOfArity ``ToN.PEq 3 then
          out ← tryInstantiate fn fnType subs out
        else
          let mut hasPropPrem := false
          for mv in mvars do
            if ← isProp (← instantiateMVars (← mv.mvarId!.getType)) then
              hasPropPrem := true; break
          if !hasPropPrem && (conclP.isAppOfArity ``ToN.qLe 2 || conclP.isAppOfArity ``ToN.posLe 2) then
            out ← tryInstantiate fn fnType subs out
      catch _ => pure ()
    return out
  let needExtRules :=
    !structProps.isEmpty || !localQuant.isEmpty ||
    target.isAppOf ``ToN.qLe || target.isAppOf ``ToN.qLt ||
    target.isAppOf ``ToN.qNonneg || target.isAppOf ``ToN.qPos ||
    target.isAppOf ``ToN.posLe || target.isAppOf ``ToN.qEq ||
    target.isAppOf ``ToN.posEq || target.isConstOf ``ToN.PFalse
  if needExtRules then
    ground ← tryExtRulesOn availStructs subterms ground
  let mut subterms2 : Array Expr := #[]
  for (_, ty) in ground do
    subterms2 ← collectSubterms ty subterms2
  if !subterms2.isEmpty then
    let mut availStructs2 := availStructs
    for sub in subterms2 do
      availStructs2 := collectStructNamesInExpr env sub availStructs2
      try
        availStructs2 := collectStructNamesInExpr env (← inferType sub) availStructs2
      catch _ => pure ()
    for (fn, fnType) in structProps do
      if ground.size >= 36 then break
      ground ← tryInstantiate fn fnType subterms2 ground
    for (fn, fnType) in localQuant do
      if ground.size >= 40 then break
      ground ← tryInstantiate fn fnType subterms2 ground
    if needExtRules then
      ground ← tryExtRulesOn availStructs2 subterms2 ground
  return ground

-- ============================================================================
-- 3. Recursive Equilibrium Engine (`solveGoal` + `solveWithInduction`)
-- ============================================================================

private def tryDirectPolyFolders (mvarId : MVarId) (target : Expr)
    (extraFacts : Array (Expr × Expr)) : MetaM Bool := do
  if target.isAppOfArity ``ToN.qEq 2 then
    let args := target.getAppArgs
    if ← solveQPolyEq mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.qLe 2 then
    let args := target.getAppArgs
    if ← solveQPolyLe mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.qLt 2 then
    let args := target.getAppArgs
    if ← solveQPolyLt mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.qNonneg 1 then
    if ← solveQPolyLe mvarId (mkConst ``ToN.qZero) target.appArg! extraFacts then return true
  if target.isAppOfArity ``ToN.qPos 1 then
    if ← solveQPolyLt mvarId (mkConst ``ToN.qZero) target.appArg! extraFacts then return true
  if target.isAppOfArity ``ToN.posEq 2 then
    let args := target.getAppArgs
    if ← solvePosQEq mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.posLe 2 then
    let args := target.getAppArgs
    if ← solvePosQLe mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.PEq 3 && target.getAppArgs[0]!.isConstOf ``ToN.N then
    let args := target.getAppArgs
    if ← solveNEq mvarId args[1]! args[2]! extraFacts then return true
  if target.isAppOfArity ``ToN.nLe 2 then
    let args := target.getAppArgs
    if ← solveNLe mvarId args[0]! args[1]! extraFacts then return true
  return false

partial def solveGoal (depth : Nat) (mvarId : MVarId) (allowHarvest : Bool := true) : MetaM Bool := do
  let mvarId ← unpackContext mvarId
  mvarId.withContext do
    if depth == 0 then return false
    let target ← instantiateMVars (← mvarId.getType)

    -- 1. Direct local context match / ex falso
    if !(target.hasMVar && target.isAppOf ``ToN.qLt) then
      if ← tryCloseFromContext mvarId target then return true

    -- 2. Direct PTrue / PEq.refl
    if ← tryClosePTrue mvarId target then return true
    if ← tryClosePEqRefl mvarId target then return true

    -- 3. Explicit forall / implication introduction
    if target.isForall then
      let (_, mvarId') ← mvarId.intro1
      return ← solveGoal depth mvarId'

    -- 3B. Direct kernel law rule hit BEFORE splitting `PAnd` (e.g. `hecke3_hecke5_commute`!)
    if target.isAppOfArity ``ToN.PAnd 2 then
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

    -- 4. PAnd splitting
    if target.isAppOfArity ``ToN.PAnd 2 then
      let args := target.getAppArgs
      let s ← saveState
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      if ← solveGoal (depth - 1) m1.mvarId! then
        let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
        if ← solveGoal (depth - 1) m2.mvarId! then
          mvarId.assign (mkApp4 (mkConst ``ToN.PAnd.intro) args[0]! args[1]! (← instantiateMVars m1) (← instantiateMVars m2))
          return true
      restoreState s

    -- 5. POr branching
    if target.isAppOfArity ``ToN.POr 2 then
      let args := target.getAppArgs
      let s ← saveState
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      if ← solveGoal (depth - 1) m1.mvarId! then
        mvarId.assign (mkApp3 (mkConst ``ToN.POr.inl) args[0]! args[1]! (← instantiateMVars m1))
        return true
      restoreState s
      let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
      if ← solveGoal (depth - 1) m2.mvarId! then
        mvarId.assign (mkApp3 (mkConst ``ToN.POr.inr) args[0]! args[1]! (← instantiateMVars m2))
        return true
      restoreState s
      return false

    -- 5B. PExists witness search (local vars of matching type + `N.zero` + pairwise `nAdd` sums + `squeeze`!)
    if target.isAppOfArity ``ToN.PExists 2 then
      let args := target.getAppArgs
      let α := args[0]!; let pred := args[1]!
      let lvls := target.getAppFn.constLevels!
      let tryWitnessesOn (mv : MVarId) (sumsFirst : Bool := false) : MetaM Bool := mv.withContext do
        let mut witnesses : Array Expr := #[]
        let lctx ← getLCtx
        for ldecl in lctx do
          if ldecl.isImplementationDetail then continue
          if ← withTransparency .instances (isDefEq ldecl.type α) then
            witnesses := witnesses.push ldecl.toExpr
        if α.isConstOf ``ToN.N then
          let baseN := witnesses
          let mut sums : Array Expr := #[]
          if baseN.size >= 2 && baseN.size <= 4 then
            for i in [:baseN.size] do
              for j in [i+1:baseN.size] do
                sums := sums.push (mkApp2 (mkConst ``ToN.nAdd) baseN[i]! baseN[j]!)
          if sumsFirst && !sums.isEmpty then
            witnesses := sums ++ baseN ++ #[mkConst ``ToN.N.zero]
          else
            witnesses := baseN ++ #[mkConst ``ToN.N.zero] ++ sums
        for w in witnesses do
          let s ← saveState
          try
            let bodyTy ← whnfCore (mkApp pred w)
            let mBody ← mkFreshExprSyntheticOpaqueMVar bodyTy
            if ← solveGoal (depth - 1) mBody.mvarId! then
              mv.assign (mkApp4 (mkConst ``ToN.PExists.intro lvls) α pred w (← instantiateMVars mBody))
              return true
          catch _ => pure ()
          restoreState s
        return false
      if ← tryWitnessesOn mvarId false then return true
      if α.isConstOf ``ToN.N && depth >= 2 then
        let mut posFvars : Array Expr := #[]
        let lctx ← getLCtx
        for ldecl in lctx do
          if !ldecl.isImplementationDetail && (← withTransparency .instances (isDefEq ldecl.type (mkConst ``ToN.PosQ))) then
            posFvars := posFvars.push ldecl.toExpr
        if !posFvars.isEmpty then
          let sps ← collectStructureProps
          let mut squeezeProps : Array Expr := #[]
          for (sp, spTy) in sps do
            let spTyW ← withTransparency .instances (whnf (← instantiateMVars spTy))
            if let .forallE _ dom body _ := spTyW then
              if (← withTransparency .instances (isDefEq dom (mkConst ``ToN.PosQ))) &&
                 body.isAppOfArity ``ToN.PExists 2 &&
                 body.getAppArgs[0]!.isConstOf ``ToN.N then
                squeezeProps := squeezeProps.push sp
          if !squeezeProps.isEmpty then
            let eps0 := posFvars[0]!
            let halfEps := mkApp2 (mkConst ``ToN.posMul) (mkConst ``ToN.posHalf) eps0
            let scaleOpts : Array Expr :=
              if squeezeProps.size >= 2 then #[halfEps, eps0] else #[eps0, halfEps]
            for scaleE in scaleOpts do
              let sSq ← saveState
              try
                let mut mCur := mvarId
                for sp in squeezeProps do
                  let proof := mkApp sp scaleE
                  let proofTy ← inferType proof
                  let (_, mNext) ← (← mCur.assert `hSq proofTy proof).intro1
                  mCur := mNext
                let mUnpacked ← unpackContext mCur
                if ← tryWitnessesOn mUnpacked (squeezeProps.size >= 2) then return true
              catch _ => pure ()
              restoreState sSq

    let env ← getEnv
    let lctx ← getLCtx
    let mut hasStructVar := false
    if allowHarvest && depth >= 2 && !target.hasMVar && !target.isAppOf ``ToN.HeightLe then
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        if !(← isProp ty) then
          let tyW ← withTransparency .instances (whnf ty)
          if let some sn := tyW.getAppFn.constName? then
            if isStructure env sn && sn != ``ToN.Q && sn != ``ToN.Z && sn != ``ToN.PosQ &&
               sn != ``ToN.CQ && sn != ``ToN.HQ && sn != ``ToN.PAnd && sn != ``ToN.PExists then
              hasStructVar := true; break

    -- 6A. FAST PATH: Folders 1, 2 & 3 directly on `lctx` (skipped when `hasStructVar` so `harvestGroundStructFacts` runs first!)
    if !hasStructVar then
      if ← tryDirectPolyFolders mvarId target #[] then return true

    -- Fast Step 7 zero-subgoal head-rule pass when `hasStructVar` is true (avoids `harvestGroundStructFacts` on direct `@[ton]` rule matches like `galois_det_mul`)
    if hasStructVar then
      let extRulesFast := tonRulesExt.getState env
      let tryFastZeroSubgoal (names : Array Name) (rev : Bool) : MetaM Bool := do
        for idx in [:names.size] do
          let declName := if rev then names[names.size - 1 - idx]! else names[idx]!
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
        return false
      if ← tryFastZeroSubgoal extRulesFast true then return true
      if ← tryFastZeroSubgoal kernelLawRules false then return true

    -- Harvest structure-field & quantified `Prop` laws ONLY if fast path didn't close (or skipped for `hasStructVar`)
    let structProps ← if allowHarvest && depth >= 2 && !target.hasMVar && !target.isAppOf ``ToN.HeightLe then collectStructureProps else pure #[]
    let groundFacts ←
      if allowHarvest && depth >= 2 && !target.hasMVar && !target.isAppOf ``ToN.HeightLe then
        harvestGroundStructFacts target structProps (fun sg => solveGoal 1 sg false)
      else pure #[]

    if !groundFacts.isEmpty || hasStructVar then
      if !groundFacts.isEmpty then
        if ← tryCloseFromContext mvarId target groundFacts then return true
      -- 6B. Folders 1, 2 & 3 with harvested ground facts (runs at most ONCE for `hasStructVar`)!
      if ← tryDirectPolyFolders mvarId target groundFacts then return true

    -- 6C. Early constructive boolean decision splitting when `target` contains a stuck symbolic `nLeDec`/`qLeDec`/`posLeDec`
    if depth >= 3 && exprHasAnyDec env target && target.hasFVar then
      if let some (kind, decExpr, decA, decB) ← findDecisionExpr 12 target then
        let s ← saveState
        try
          let targetExp ← reduceCtorApps (← exposeSubterm 8 target decExpr)
          let abs ← kabstract targetExp decExpr
          if abs.hasLooseBVars then
            let boolTy := mkConst ``Bool
            let motive := mkLambda `b .default boolTy abs
            let tyT ← reduceCtorApps (abs.instantiate1 (mkConst ``Bool.true))
            let tyF ← reduceCtorApps (abs.instantiate1 (mkConst ``Bool.false))
            let (leProp, ltProp, splitConst) := match kind with
              | .natLe => (mkApp2 (mkConst ``ToN.nLe) decA decB, mkApp2 (mkConst ``ToN.nLt) decB decA, ``ToN.nLeDec_cases)
              | .qLe   => (mkApp2 (mkConst ``ToN.qLe) decA decB, mkApp2 (mkConst ``ToN.qLt) decB decA, ``ToN.qLeDec_cases)
              | .posLe => (mkApp2 (mkConst ``ToN.posLe) decA decB,
                           mkApp2 (mkConst ``ToN.qLt) (mkApp (mkConst ``ToN.qOfPos) decB) (mkApp (mkConst ``ToN.qOfPos) decA),
                           ``ToN.posLeDec_cases)
            let mT ← mkFreshExprSyntheticOpaqueMVar (mkForall `hLe .default leProp tyT)
            if ← solveGoal (depth - 1) mT.mvarId! then
              let mF ← mkFreshExprSyntheticOpaqueMVar (mkForall `hLt .default ltProp tyF)
              if ← solveGoal (depth - 1) mF.mvarId! then
                let pfT ← instantiateMVars mT
                let pfF ← instantiateMVars mF
                let uBool ← getLevel boolTy
                let hCaseT := mkLambda `hb .default (mkApp3 (mkConst ``ToN.PEq [uBool]) boolTy decExpr (mkConst ``Bool.true))
                  (mkLambda `hLe .default leProp
                    (mkApp6 (mkConst ``ToN.PEq.subst [uBool]) boolTy motive (mkConst ``Bool.true) decExpr
                      (mkApp4 (mkConst ``ToN.PEq.symm [uBool]) boolTy decExpr (mkConst ``Bool.true) (mkBVar 1))
                      (mkApp pfT (mkBVar 0))))
                let hCaseF := mkLambda `hb .default (mkApp3 (mkConst ``ToN.PEq [uBool]) boolTy decExpr (mkConst ``Bool.false))
                  (mkLambda `hLt .default ltProp
                    (mkApp6 (mkConst ``ToN.PEq.subst [uBool]) boolTy motive (mkConst ``Bool.false) decExpr
                      (mkApp4 (mkConst ``ToN.PEq.symm [uBool]) boolTy decExpr (mkConst ``Bool.false) (mkBVar 1))
                      (mkApp pfF (mkBVar 0))))
                mvarId.assign (mkApp5 (mkConst splitConst) decA decB target hCaseT hCaseF)
                return true
        catch _ => pure ()
        restoreState s

    let tryApplyRule (fn fnType : Expr) (goalMVar : MVarId) (goalTy : Expr) : MetaM Bool := do
      let tryMode (extraFirst skipArith : Bool) : MetaM Bool := do
        let s ← saveState
        try
          match ← tryMatchRuleDeferred goalTy fnType groundFacts extraFirst skipArith with
          | some (mvars, binderInfos, subgoals) =>
            let mut allOk := true
            for sg in subgoals do
              if !(← solveGoal (depth - 1) sg) then allOk := false; break
            if allOk then
              if ← finalizeRuleApp goalMVar fn mvars binderInfos then return true
          | none => pure ()
        catch _ => pure ()
        restoreState s
        return false
      if ← tryMode false false then return true
      if goalTy.isConstOf ``ToN.PFalse then
        if !groundFacts.isEmpty then
          if ← tryMode true false then return true
        if ← tryMode false true then return true
      return false

    -- 7. Try registered `@[ton]` rules then immutable Kernel Law rules
    let env ← getEnv
    let extRules := tonRulesExt.getState env
    let tryRuleList (names : Array Name) (rev : Bool) : MetaM Bool := do
      for idx in [:names.size] do
        let declName := if rev then names[names.size - 1 - idx]! else names[idx]!
        try
          let fn ← mkConstWithFreshMVarLevels declName
          let fnType ← inferType fn
          if ← tryApplyRule fn fnType mvarId target then return true
        catch _ => pure ()
      return false

    if ← tryRuleList extRules true then return true
    if ← tryRuleList kernelLawRules false then return true
    if target.hasMVar && target.isAppOf ``ToN.qLt then
      if ← tryCloseFromContext mvarId target groundFacts then return true

    -- 8. Try local implication hypotheses + structure-field laws (and `PNot` / `→ PFalse` via `PFalse.elim`!)
    let mut implCandidates : Array (Expr × Expr) := #[]
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then implCandidates := implCandidates.push (ldecl.toExpr, ldecl.type)
    for sp in structProps do implCandidates := implCandidates.push sp
    for gf in groundFacts do implCandidates := implCandidates.push gf

    for (fn, rawTy) in implCandidates do
      let ltype ← instantiateMVars rawTy
      let ltypeW ← whnf ltype
      if ltypeW.isForall then
        if ← tryApplyRule fn ltypeW mvarId target then return true
        if !target.isConstOf ``ToN.PFalse then
          let s2 ← saveState
          try
            let mFalse ← mkFreshExprSyntheticOpaqueMVar (mkConst ``ToN.PFalse)
            if ← tryApplyRule fn ltypeW mFalse.mvarId! (mkConst ``ToN.PFalse) then
              mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target (← instantiateMVars mFalse))
              return true
          catch _ => pure ()
          restoreState s2

    -- 9. FOLDER 4A: Congruence, Bidirectional `PEq` Rewriting, `PEq.subst` & `qTri`
    if target.isAppOfArity ``ToN.PEq 3 then
      let args := target.getAppArgs
      let α := args[0]!
      let lhs ← if isDecAppWithFVar env args[1]! then pure args[1]! else whnf args[1]!
      let rhs ← if isDecAppWithFVar env args[2]! then pure args[2]! else whnf args[2]!
      let u ← getLevel α
      if lhs.isApp && rhs.isApp then
        if ← withTransparency .instances (isDefEq lhs.appFn! rhs.appFn!) then
          let s ← saveState
          try
            let f := lhs.appFn!; let a := lhs.appArg!; let b := rhs.appArg!
            let αA ← inferType a; let βB ← inferType lhs
            let uA ← getLevel αA; let vB ← getLevel βB
            let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [uA]) αA a b)
            if ← solveGoal (depth - 1) mSub.mvarId! then
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.congr [uA, vB]) αA βB f a b (← instantiateMVars mSub))
              return true
          catch _ => pure ()
          restoreState s
      let mut peqFacts : Array (Expr × Expr) := groundFacts
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then peqFacts := peqFacts.push (ldecl.toExpr, ldecl.type)
      for (hPf, hTy) in peqFacts do
        let mut lt ← peelLawWrapper hTy
        if !lt.isAppOfArity ``ToN.PEq 3 && isUnpackableLogicDef lt && (← isProp lt) then
          if let some ltU ← unfoldDefinition? lt then lt := ltU
        if lt.isAppOfArity ``ToN.PEq 3 then
          let la := lt.getAppArgs
          let s1 ← saveState
          if ← safePEqDefEq la[1]! lhs then
            let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [u]) α la[2]! rhs)
            if ← solveGoal (depth - 1) mSub.mvarId! then
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[2]! rhs hPf (← instantiateMVars mSub))
              return true
          restoreState s1
          let s1r ← saveState
          if ← safePEqDefEq la[2]! lhs then
            let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [u]) α la[1]! rhs)
            if ← solveGoal (depth - 1) mSub.mvarId! then
              let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [u]) α la[1]! lhs hPf
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[1]! rhs hSymm (← instantiateMVars mSub))
              return true
          restoreState s1r
          let s2 ← saveState
          if ← safePEqDefEq la[1]! rhs then
            let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [u]) α lhs la[2]! )
            if ← solveGoal (depth - 1) mSub.mvarId! then
              let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [u]) α rhs la[2]! hPf
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[2]! rhs (← instantiateMVars mSub) hSymm)
              return true
          restoreState s2
      if depth >= 2 then
        for idx in [:extRules.size] do
          let declName := extRules[extRules.size - 1 - idx]!
          let tryRewriteSide (onLhs : Bool) : MetaM Bool := do
            let s ← saveState
            try
              let fn ← mkConstWithFreshMVarLevels declName
              let fnType ← inferType fn
              let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
              let conclP ← peelLawWrapper concl
              if conclP.isAppOfArity ``ToN.PEq 3 then
                let ca := conclP.getAppArgs
                if !ca[1]!.isMVar then
                  let side := if onLhs then lhs else rhs
                  let sideOrig := if onLhs then args[1]! else args[2]!
                  let matchedSide ←
                    if ← withTransparency .instances (isDefEq ca[1]! sideOrig) then pure true
                    else safePEqDefEq ca[1]! side
                  if matchedSide then
                    let mut ok := true
                    let mut propSgs : Array MVarId := #[]
                    for i in [:mvars.size] do
                      let mId := mvars[i]!.mvarId!
                      if !(← mId.isAssigned) then
                        let mt ← instantiateMVars (← mId.getType)
                        if binderInfos[i]! == .instImplicit then
                          match ← trySynthInstance mt with
                          | .some inst => mId.assign inst
                          | _ => ok := false; break
                        else if ← isProp mt then propSgs := propSgs.push mId
                        else ok := false; break
                    if ok then
                      let midCheck ← instantiateMVars ca[2]!
                      if midCheck == sideOrig || midCheck == side ||
                         (← withTransparency .instances (isDefEq midCheck sideOrig)) then
                        ok := false
                      else if ← withTransparency .instances (isDefEq midCheck side) then
                        ok := false
                    if ok then
                      let mut allPropOk := true
                      for sg in propSgs do
                        if !(← solveGoal (depth - 1) sg) then allPropOk := false; break
                      if allPropOk then
                        let rulePf ← instantiateMVars (mkAppN fn mvars)
                        let mid ← instantiateMVars ca[2]!
                        let isSym ← sameHeadQuickM ca[1]! ca[2]!
                        let subDepth := if isSym && ca[1]!.getAppArgs.size == ca[2]!.getAppArgs.size then min (depth - 1) 2 else depth - 1
                        let subTy := if onLhs then mkApp3 (mkConst ``ToN.PEq [u]) α mid rhs
                                     else mkApp3 (mkConst ``ToN.PEq [u]) α lhs mid
                        let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
                        if ← solveGoal subDepth mSub.mvarId! then
                          let pfSub ← instantiateMVars mSub
                          if onLhs then
                            mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs mid rhs rulePf pfSub)
                          else
                            let rSymm := mkApp4 (mkConst ``ToN.PEq.symm [u]) α rhs mid rulePf
                            mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs mid rhs pfSub rSymm)
                          return true
            catch _ => pure ()
            restoreState s
            return false
          if ← tryRewriteSide true then return true
          if ← tryRewriteSide false then return true

    -- Generic `PEq.subst` subterm rewriting into ANY goal
    if depth >= 2 then
      let mut peqSources : Array (Expr × Expr) := groundFacts
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then peqSources := peqSources.push (ldecl.toExpr, ldecl.type)
      for (hPf, hTy) in peqSources do
        let lt ← peelLawWrapper hTy
        if lt.isAppOfArity ``ToN.PEq 3 then
          let la := lt.getAppArgs
          let eqAlpha := la[0]!; let eqU := la[1]!; let eqV := la[2]!
          if !(← withTransparency .instances (isDefEq eqU eqV)) then
            let uLvl ← getLevel eqAlpha
            if (eqV.find? (· == eqU)).isNone then
              let s1 ← saveState
              try
                let abs ← kabstract target eqU
                if abs.hasLooseBVars then
                  let newTarget ← reduceCtorApps (abs.instantiate1 eqV)
                  let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
                  if ← solveGoal (depth - 1) mNew.mvarId! then
                    let motive := mkLambda `z .default eqAlpha abs
                    let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [uLvl]) eqAlpha eqU eqV hPf
                    mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uLvl]) eqAlpha motive eqV eqU hSymm (← instantiateMVars mNew))
                    return true
              catch _ => pure ()
              restoreState s1
            if (eqU.find? (· == eqV)).isNone then
              let s2 ← saveState
              try
                let abs ← kabstract target eqV
                if abs.hasLooseBVars then
                  let newTarget ← reduceCtorApps (abs.instantiate1 eqU)
                  let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
                  if ← solveGoal (depth - 1) mNew.mvarId! then
                    let motive := mkLambda `z .default eqAlpha abs
                    mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uLvl]) eqAlpha motive eqU eqV hPf (← instantiateMVars mNew))
                    return true
              catch _ => pure ()
              restoreState s2
      -- Also try commuting `nAdd a b → nAdd b a` via `nAdd_comm` inside `target` (e.g. `real_lo_mono_add_comm`)
      let rec collectNAdd (e : Expr) (acc : Array Expr) : Array Expr :=
        if e.hasLooseBVars || acc.size >= 4 then acc
        else
          let acc1 := if e.isAppOfArity ``ToN.nAdd 2 then acc.push e else acc
          match e with
          | .app f a => collectNAdd a (collectNAdd f acc1)
          | .proj _ _ s => collectNAdd s acc1
          | _ => acc1
      for nAddE in collectNAdd target #[] do
        let a := nAddE.getAppArgs[0]!; let b := nAddE.getAppArgs[1]!
        let eqU := nAddE; let eqV := mkApp2 (mkConst ``ToN.nAdd) b a
        let hPf := mkApp2 (mkConst ``ToN.nAdd_comm) a b
        let s1 ← saveState
        try
          let abs ← kabstract target eqU
          if abs.hasLooseBVars then
            let newTarget ← reduceCtorApps (abs.instantiate1 eqV)
            let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
            if ← solveGoal (depth - 1) mNew.mvarId! then
              let nTy := mkConst ``ToN.N
              let uN ← getLevel nTy
              let motive := mkLambda `z .default nTy abs
              let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [uN]) nTy eqU eqV hPf
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uN]) nTy motive eqV eqU hSymm (← instantiateMVars mNew))
              return true
        catch _ => pure ()
        restoreState s1

    if target.isAppOfArity ``ToN.qEq 2 then
      let args := target.getAppArgs
      let lhs ← reduceCtorApps (← withTransparency .instances (whnf args[0]!))
      let rhs ← reduceCtorApps (← withTransparency .instances (whnf args[1]!))
      if lhs.isAppOfArity ``ToN.qAdd 2 && rhs.isAppOfArity ``ToN.qAdd 2 then
        let s ← saveState
        let lA := lhs.getAppArgs; let rA := rhs.getAppArgs
        let m1 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) lA[0]! rA[0]!)
        if ← solveGoal (depth - 1) m1.mvarId! then
          let m2 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) lA[1]! rA[1]!)
          if ← solveGoal (depth - 1) m2.mvarId! then
            mvarId.assign (← mkQAddCongrM (← instantiateMVars m1) (← instantiateMVars m2))
            return true
        restoreState s
      -- Constructive `qTri` case-split
      if depth >= 3 then
        let mut hasNeg := false
        for ldecl in lctx do
          if !ldecl.isImplementationDetail then
            let lt ← instantiateMVars ldecl.type
            if lt.isAppOf ``ToN.PNot || lt.isForall then hasNeg := true; break
            else if ← isProp lt then
              let ltW ← whnf lt
              if ltW.isAppOf ``ToN.PNot || ltW.isForall then hasNeg := true; break
        if hasNeg then
          let s ← saveState
          try
            let tri := mkApp2 (mkConst ``ToN.qTri) args[0]! args[1]!
            let mLt ← mkFreshExprSyntheticOpaqueMVar (mkForall `_ .default (mkApp2 (mkConst ``ToN.qLt) args[0]! args[1]!) target)
            if ← solveGoal (depth - 1) mLt.mvarId! then
              let mGt ← mkFreshExprSyntheticOpaqueMVar (mkForall `_ .default (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!) target)
              if ← solveGoal (depth - 1) mGt.mvarId! then
              let pEq := mkLambda `h .default target (mkBVar 0)
              let pInner := mkApp5 (mkConst ``ToN.POr.rec)
                target (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!)
                (mkLambda `_ .default (mkApp2 (mkConst ``ToN.POr) target (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!)) target)
                pEq (← instantiateMVars mGt)
              let pFull := mkApp6 (mkConst ``ToN.POr.rec)
                (mkApp2 (mkConst ``ToN.qLt) args[0]! args[1]!)
                (mkApp2 (mkConst ``ToN.POr) target (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!))
                (mkLambda `_ .default (← inferType tri) target)
                (← instantiateMVars mLt) pInner tri
              mvarId.assign pFull
              return true
          catch _ => pure ()
          restoreState s

    -- 9B. Constructive boolean decision splitting (`nLeDec` / `qLeDec` / `posLeDec`) inside `target`!
    if depth >= 3 then
      if let some (kind, decExpr, decA, decB) ← findDecisionExpr 12 target then
        let s ← saveState
        try
          -- Unfold the subterm containing `decExpr` inside `target` so `kabstract` can substitute `true`/`false`!
          let targetExp ← reduceCtorApps (← exposeSubterm 8 target decExpr)
          let abs ← kabstract targetExp decExpr
          if abs.hasLooseBVars then
            let boolTy := mkConst ``Bool
            let motive := mkLambda `b .default boolTy abs
            let tyT ← reduceCtorApps (abs.instantiate1 (mkConst ``Bool.true))
            let tyF ← reduceCtorApps (abs.instantiate1 (mkConst ``Bool.false))
            let (leProp, ltProp, splitConst) := match kind with
              | .natLe => (mkApp2 (mkConst ``ToN.nLe) decA decB, mkApp2 (mkConst ``ToN.nLt) decB decA, ``ToN.nLeDec_cases)
              | .qLe   => (mkApp2 (mkConst ``ToN.qLe) decA decB, mkApp2 (mkConst ``ToN.qLt) decB decA, ``ToN.qLeDec_cases)
              | .posLe => (mkApp2 (mkConst ``ToN.posLe) decA decB,
                           mkApp2 (mkConst ``ToN.qLt) (mkApp (mkConst ``ToN.qOfPos) decB) (mkApp (mkConst ``ToN.qOfPos) decA),
                           ``ToN.posLeDec_cases)
            let mT ← mkFreshExprSyntheticOpaqueMVar (mkForall `hLe .default leProp tyT)
            if ← solveGoal (depth - 1) mT.mvarId! then
              let mF ← mkFreshExprSyntheticOpaqueMVar (mkForall `hLt .default ltProp tyF)
              if ← solveGoal (depth - 1) mF.mvarId! then
              let pfT ← instantiateMVars mT
              let pfF ← instantiateMVars mF
              let uBool ← getLevel boolTy
              let hCaseT := mkLambda `hb .default (mkApp3 (mkConst ``ToN.PEq [uBool]) boolTy decExpr (mkConst ``Bool.true))
                (mkLambda `hLe .default leProp
                  (mkApp6 (mkConst ``ToN.PEq.subst [uBool]) boolTy motive (mkConst ``Bool.true) decExpr
                    (mkApp4 (mkConst ``ToN.PEq.symm [uBool]) boolTy decExpr (mkConst ``Bool.true) (mkBVar 1))
                    (mkApp pfT (mkBVar 0))))
              let hCaseF := mkLambda `hb .default (mkApp3 (mkConst ``ToN.PEq [uBool]) boolTy decExpr (mkConst ``Bool.false))
                (mkLambda `hLt .default ltProp
                  (mkApp6 (mkConst ``ToN.PEq.subst [uBool]) boolTy motive (mkConst ``Bool.false) decExpr
                    (mkApp4 (mkConst ``ToN.PEq.symm [uBool]) boolTy decExpr (mkConst ``Bool.false) (mkBVar 1))
                    (mkApp pfF (mkBVar 0))))
              mvarId.assign (mkApp5 (mkConst splitConst) decA decB target hCaseT hCaseF)
              return true
        catch _ => pure ()
        restoreState s

    -- 10. Unfold thin Kernel Law/logic wrapper ONE step
    if isUnfoldableWrapper target then
      let targetW ← peelLawWrapper target
      if targetW != target then
        if ← tryClosePTrue mvarId targetW then return true
        if ← tryClosePEqRefl mvarId targetW then return true
        if targetW.isForall then
          let mvarId' ← mvarId.change targetW
          let (_, mvarId'') ← mvarId'.intro1
          return ← solveGoal depth mvarId''
        let s ← saveState
        let mvarId' ← mvarId.change targetW
        if ← solveGoal (depth - 1) mvarId' then return true
        restoreState s

    -- 11. Unfold `def` returning a `Prop` wrapper
    if isUnpackableLogicDef target then
      if let some targetU ← unfoldDefinition? target then
        if targetU != target then
          let s ← saveState
          let mvarId' ← mvarId.change targetU
          if ← solveGoal depth mvarId' then return true
          restoreState s
      let targetW ← withTransparency .default (whnf target)
      if targetW != target &&
         (targetW.isAppOf ``ToN.PAnd || targetW.isAppOf ``ToN.PExists ||
          targetW.isAppOf ``ToN.qEq || targetW.isAppOf ``ToN.qLe || targetW.isAppOf ``ToN.qLt ||
          targetW.isAppOf ``ToN.posEq || targetW.isAppOf ``ToN.posLe ||
          targetW.isAppOf ``ToN.PEq || targetW.isForall) then
        let s ← saveState
        let mvarId' ← mvarId.change targetW
        if ← solveGoal (depth - 1) mvarId' then return true
        restoreState s

    -- 12. Contradiction check via `qOne ≤ qZero` -> `PFalse.elim` when inequalities exist in context
    if depth >= 2 && !target.hasMVar then
      let isIneq (ty : Expr) : Bool :=
        ty.isAppOf ``ToN.nLe || ty.isAppOf ``ToN.nLt || ty.isAppOf ``ToN.qLe ||
        ty.isAppOf ``ToN.qLt || ty.isAppOf ``ToN.posLe
      let mut hasIneq := groundFacts.any (fun (_, ty) => isIneq ty)
      if !hasIneq then
        for ldecl in lctx do
          if !ldecl.isImplementationDetail then
            let lt ← peelLawWrapper (← instantiateMVars ldecl.type)
            if isIneq lt then hasIneq := true; break
      if hasIneq then
        let sContra ← saveState
        try
          let mContra ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLe) (mkConst ``ToN.qOne) (mkConst ``ToN.qZero))
          if ← solveQPolyLe mContra.mvarId! (mkConst ``ToN.qOne) (mkConst ``ToN.qZero) groundFacts then
            let hPos1 := mkApp (mkConst ``ToN.qPos_ofPos) (mkConst ``ToN.posOne)
            let hFalse := mkApp4 (mkConst ``ToN.qLt_not_le) (mkConst ``ToN.qZero) (mkConst ``ToN.qOne) hPos1 (← instantiateMVars mContra)
            mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target hFalse)
            return true
          let mContraLt ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLt) (mkConst ``ToN.qZero) (mkConst ``ToN.qZero))
          if ← solveQPolyLt mContraLt.mvarId! (mkConst ``ToN.qZero) (mkConst ``ToN.qZero) groundFacts then
            let hFalse := mkApp2 (mkConst ``ToN.qLt_irrefl) (mkConst ``ToN.qZero) (← instantiateMVars mContraLt)
            mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target hFalse)
            return true
        catch _ => pure ()
        restoreState sContra

    return false

/-- Top-level solver with generalized structural induction + 2nd-level `N` split fallback! -/
def solveWithInduction (mvarId : MVarId) : MetaM Bool := do
  let s0 ← saveState
  if ← solveGoal 5 mvarId then return true
  restoreState s0
  let lctx ← mvarId.withContext getLCtx
  let mut candidates : Array (FVarId × Name) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let t ← mvarId.withContext (whnf (← instantiateMVars ldecl.type))
    if let some constName := t.getAppFn.constName? then
      let env ← getEnv
      if let some (.inductInfo ind) := env.find? constName then
        if !(← mvarId.withContext (isProp t)) && ind.ctors.length >= 2 && ind.ctors.length <= 3 then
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
        let t ← mCur.withContext (whnf (← instantiateMVars ldecl.type))
        if t.isConstOf ``ToN.N then
          nVars := nVars.push ldecl.fvarId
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
            if !(← solveGoal 5 sg2MVar) then allOk2 := false; break
          if allOk2 then return true
        catch _ => pure ()
        restoreState s3
    catch _ => pure ()
    restoreState s2
    return false

  for idx in [:candidates.size] do
    let (fvId, recName) := candidates[candidates.size - 1 - idx]!
    let s ← saveState
    try
      let fvIsN ← mvarId.withContext do
        let some ldecl := (← getLCtx).find? fvId | pure false
        return (← whnf (← instantiateMVars ldecl.type)).isConstOf ``ToN.N
      let mut toRevert : Array FVarId := #[]
      let mut seenFv := false
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        if ldecl.fvarId == fvId then seenFv := true; continue
        if seenFv then
          toRevert := toRevert.push ldecl.fvarId
        else if fvIsN then
          let t ← mvarId.withContext (whnf (← instantiateMVars ldecl.type))
          if (← mvarId.withContext (isProp t)) || t.isConstOf ``ToN.N then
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
        if !(← solveGoal 5 sgMVar) then
          if !(← trySecondLevelSplit sgMVar) then
            allOk := false; break
      if allOk then return true
    catch _ => pure ()
    restoreState s
  return false

end ToN.Engine
