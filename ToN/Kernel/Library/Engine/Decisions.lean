prelude
import ToN.Kernel.Library.Engine.Core

/-!
# Theory of N (`ToN`) — Kernel Engine Decisions (`ToN/Kernel/Library/Engine/Decisions.lean`)

Constructive case-splitting primitives:
  - `tryDecisionSplit`: splits symbolic `nLeDec` / `qLeDec` / `posLeDec` via `nLeDec_cases` / `qLeDec_cases` / `posLeDec_cases`
  - `tryQTriSplit`: splits `qEq a b` via `qTri a b` when negative/implication hypotheses can refute `a < b` and `b < a`
-/

namespace ToN.Engine

open Lean Meta

private inductive DecisionKind where
  | natLe
  | qLe
  | posLe

def exprHasAnyDec (env : Environment) (e : Expr) : Bool :=
  exprMayContainConst env ``ToN.nLeDec 2 e ||
  exprMayContainConst env ``ToN.qLeDec 2 e ||
  exprMayContainConst env ``ToN.posLeDec 2 e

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

def tryDecisionSplit (mvarId : MVarId) (target : Expr) (subDepth : Nat)
    (go : Nat → MVarId → MetaM Bool) : MetaM Bool := do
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
        if ← go subDepth mT.mvarId! then
          let mF ← mkFreshExprSyntheticOpaqueMVar (mkForall `hLt .default ltProp tyF)
          if ← go subDepth mF.mvarId! then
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
  return false

def tryQTriSplit (mvarId : MVarId) (target : Expr) (subDepth : Nat)
    (go : Nat → MVarId → MetaM Bool) : MetaM Bool := do
  if !target.isAppOfArity ``ToN.qEq 2 then return false
  let args := target.getAppArgs
  let lctx ← getLCtx
  let mut hasNeg := false
  let mut alreadySplit := false
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let lt ← instantiateMVars ldecl.type
      if lt.isAppOfArity ``ToN.qLt 2 then
        let la := lt.getAppArgs
        if ((← safeDefEq la[0]! args[0]!) &&
            (← safeDefEq la[1]! args[1]!)) ||
           ((← safeDefEq la[0]! args[1]!) &&
            (← safeDefEq la[1]! args[0]!)) then
          alreadySplit := true
      if lt.isAppOf ``ToN.PNot || lt.isForall then hasNeg := true
      else if ← isProp lt then
        let ltW ← safeWhnfProp lt
        if ltW.isAppOf ``ToN.PNot || ltW.isForall then hasNeg := true
  if !hasNeg || alreadySplit then return false
  let s ← saveState
  try
    let tri := mkApp2 (mkConst ``ToN.qTri) args[0]! args[1]!
    let mLt ← mkFreshExprSyntheticOpaqueMVar (mkForall `_ .default (mkApp2 (mkConst ``ToN.qLt) args[0]! args[1]!) target)
    if ← go subDepth mLt.mvarId! then
      let mGt ← mkFreshExprSyntheticOpaqueMVar (mkForall `_ .default (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!) target)
      if ← go subDepth mGt.mvarId! then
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
  return false

end ToN.Engine
