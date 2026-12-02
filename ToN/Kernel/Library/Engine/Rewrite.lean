prelude
import ToN.Kernel.Library.Engine.Core

/-!
# Theory of N (`ToN`) — Kernel Engine Rewriting (`ToN/Kernel/Library/Engine/Rewrite.lean`)

Congruence, bidirectional `PEq` chaining, `@[ton]` `PEq` rewrites, and `PEq.subst` subterm rewriting.
-/

namespace ToN.Engine

open Lean Meta

def tryPEqGoal (mvarId : MVarId) (target : Expr) (depth : Nat)
    (groundFacts : Array (Expr × Expr)) (extRules : Array Name)
    (go : Nat → MVarId → MetaM Bool) : MetaM Bool := do
  if !target.isAppOfArity ``ToN.PEq 3 then return false
  let env ← getEnv
  let lctx ← getLCtx
  let args := target.getAppArgs
  let α := args[0]!
  let lhs ← if isDecAppWithFVar env args[1]! || hasOpaqueArithConst args[1]! then pure args[1]! else whnf args[1]!
  let rhs ← if isDecAppWithFVar env args[2]! || hasOpaqueArithConst args[2]! then pure args[2]! else whnf args[2]!
  let u ← getLevel α
  if lhs.isApp && rhs.isApp then
    if ← safeDefEq lhs.appFn! rhs.appFn! then
      let s ← saveState
      try
        let f := lhs.appFn!; let a := lhs.appArg!; let b := rhs.appArg!
        let αA ← inferType a; let βB ← inferType lhs
        let uA ← getLevel αA; let vB ← getLevel βB
        let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [uA]) αA a b)
        if ← go (depth - 1) mSub.mvarId! then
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
      lt ← safeWhnfProp lt
    if lt.isAppOfArity ``ToN.PEq 3 then
      let la := lt.getAppArgs
      let s1 ← saveState
      if ← safePEqDefEq la[1]! lhs then
        let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [u]) α la[2]! rhs)
        if ← go (depth - 1) mSub.mvarId! then
          mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[2]! rhs hPf (← instantiateMVars mSub))
          return true
      restoreState s1
      let s1r ← saveState
      if ← safePEqDefEq la[2]! lhs then
        let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [u]) α la[1]! rhs)
        if ← go (depth - 1) mSub.mvarId! then
          let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [u]) α la[1]! lhs hPf
          mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[1]! rhs hSymm (← instantiateMVars mSub))
          return true
      restoreState s1r
      let s2 ← saveState
      if ← safePEqDefEq la[1]! rhs then
        let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp3 (mkConst ``ToN.PEq [u]) α lhs la[2]!)
        if ← go (depth - 1) mSub.mvarId! then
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
                if ← safeDefEq ca[1]! sideOrig then pure true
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
                     (← safeDefEq midCheck sideOrig) then
                    ok := false
                  else if ← safeDefEq midCheck side then
                    ok := false
                if ok then
                  let mut allPropOk := true
                  for sg in propSgs do
                    if !(← go (depth - 1) sg) then allPropOk := false; break
                  if allPropOk then
                    let rulePf ← instantiateMVars (mkAppN fn mvars)
                    let mid ← instantiateMVars ca[2]!
                    let isSym ← sameHeadQuickM ca[1]! ca[2]!
                    let subDepth := if isSym && ca[1]!.getAppArgs.size == ca[2]!.getAppArgs.size then min (depth - 1) 2 else depth - 1
                    let subTy := if onLhs then mkApp3 (mkConst ``ToN.PEq [u]) α mid rhs
                                 else mkApp3 (mkConst ``ToN.PEq [u]) α lhs mid
                    let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
                    if ← go subDepth mSub.mvarId! then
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
  return false

def tryPEqSubst (mvarId : MVarId) (target : Expr) (subDepth : Nat)
    (groundFacts : Array (Expr × Expr)) (go : Nat → MVarId → MetaM Bool) : MetaM Bool := do
  let lctx ← getLCtx
  let mut peqSources : Array (Expr × Expr) := groundFacts
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then peqSources := peqSources.push (ldecl.toExpr, ldecl.type)
  for (hPf, hTy) in peqSources do
    let lt ← peelLawWrapper hTy
    if lt.isAppOfArity ``ToN.PEq 3 then
      let la := lt.getAppArgs
      let eqAlpha := la[0]!; let eqU := la[1]!; let eqV := la[2]!
      if !(← safeDefEq eqU eqV) then
        let uLvl ← getLevel eqAlpha
        if (eqV.find? (· == eqU)).isNone then
          let s1 ← saveState
          try
            let abs ← withTransparency .reducible (kabstract target eqU)
            if abs.hasLooseBVars then
              let newTarget ← reduceCtorApps (abs.instantiate1 eqV)
              let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
              if ← go subDepth mNew.mvarId! then
                let motive := mkLambda `z .default eqAlpha abs
                let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [uLvl]) eqAlpha eqU eqV hPf
                mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uLvl]) eqAlpha motive eqV eqU hSymm (← instantiateMVars mNew))
                return true
          catch _ => pure ()
          restoreState s1
        if (eqU.find? (· == eqV)).isNone then
          let s2 ← saveState
          try
            let abs ← withTransparency .reducible (kabstract target eqV)
            if abs.hasLooseBVars then
              let newTarget ← reduceCtorApps (abs.instantiate1 eqU)
              let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
              if ← go subDepth mNew.mvarId! then
                let motive := mkLambda `z .default eqAlpha abs
                mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uLvl]) eqAlpha motive eqU eqV hPf (← instantiateMVars mNew))
                return true
          catch _ => pure ()
          restoreState s2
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
      let abs ← withTransparency .reducible (kabstract target eqU)
      if abs.hasLooseBVars then
        let newTarget ← reduceCtorApps (abs.instantiate1 eqV)
        let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
        if ← go subDepth mNew.mvarId! then
          let nTy := mkConst ``ToN.N
          let uN ← getLevel nTy
          let motive := mkLambda `z .default nTy abs
          let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [uN]) nTy eqU eqV hPf
          mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uN]) nTy motive eqV eqU hSymm (← instantiateMVars mNew))
          return true
    catch _ => pure ()
    restoreState s1
  return false

end ToN.Engine
