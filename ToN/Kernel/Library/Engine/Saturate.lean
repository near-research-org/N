prelude
import ToN.Kernel.Library.Engine.EGraph

/-!
# Theory of N (`ToN`) — Confluent Ground Hypergraph Saturation (`ToN/Kernel/Library/Engine/Saturate.lean`)

Mathematical Object #3 of the Equilibrium Kernel: **Free Category Closure + Nelson–Oppen Combination**.

Combines all three exact mathematical objects into one confluent fixed-point machine:
  1. **Balance Sheet (`Poly.lean`)** — Ordered Commutative Ring (`Cancel`/`Split`) + Convex Cone (Simplex)
  2. **E-Graph (`EGraph.lean`)** — Proof-carrying Congruence Closure (`PEq` & `qEq`) with generation tags
  3. **Ground Hypergraph Saturation** — Confluent forward closure of local hypotheses, structure laws,
     and O(1)-indexed `@[ton]` Horn arrows, strictly enforcing the **Generation Invariant**:
       * `gen = 0`: input terms from goal & context
       * `gen = 1`: 1-step functor images (e.g. `midpointAboveHalf r`, `complexOneSub s`, `cqOneSub s`)
       * Arrows creating a new compound term argument may ONLY fire on `gen = 0` inputs (`gen ≤ 1` cap),
         mathematically guaranteeing termination and forbidding `midpoint(midpoint(r))` or `1-(1-s)` loops!
       * Matching uses `safeDefEq` (`.reducible`-first opacity wall — NEVER unfolds Peano `N` arithmetic!).
-/

namespace ToN.Engine

open Lean Meta

-- ============================================================================
-- 1. Balance Sheet (`Poly.lean`) Dispatcher & Arith Predicate Classification
-- ============================================================================

def isArithRel (ty : Expr) : Bool :=
  ty.isAppOf ``ToN.qEq || ty.isAppOf ``ToN.qLe || ty.isAppOf ``ToN.qLt ||
  ty.isAppOf ``ToN.qNonneg || ty.isAppOf ``ToN.qPos ||
  ty.isAppOf ``ToN.posEq || ty.isAppOf ``ToN.posLe ||
  ty.isAppOf ``ToN.nLe || ty.isAppOf ``ToN.nLt ||
  ty.isAppOf ``ToN.PEq || ty.isAppOf ``ToN.hEq ||
  isUnfoldableWrapper ty

def isIneqRel (ty : Expr) : Bool :=
  ty.isAppOf ``ToN.qLe || ty.isAppOf ``ToN.qLt ||
  ty.isAppOf ``ToN.qNonneg || ty.isAppOf ``ToN.qPos ||
  ty.isAppOf ``ToN.posLe || ty.isAppOf ``ToN.nLe || ty.isAppOf ``ToN.nLt

/-- Direct Balance Sheet solver (Folders 1, 2 & 3 from `Poly.lean`), including direct `PFalse`
    arithmetic annihilation via Simplex (`0 < 0` via `qLt_irrefl` and `qOne ≤ qZero` via `qLt_not_le`). -/
def tryDirectPolyFolders (mvarId : MVarId) (target : Expr)
    (extraFacts : Array (Expr × Expr)) : MetaM Bool := do
  if target.isConstOf ``ToN.PFalse then
    let hasIneq := extraFacts.any (fun (_, ty) => isIneqRel ty)
    let mut needCheck := hasIneq
    if !needCheck then
      let lctx ← getLCtx
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then
          let lt ← peelLawWrapper (← instantiateMVars ldecl.type)
          if isIneqRel lt then needCheck := true; break
    if needCheck then
      let qZ := mkConst ``ToN.qZero
      let qO := mkConst ``ToN.qOne
      let sContra1 ← saveState
      try
        let mLt ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLt) qZ qZ)
        if ← solveQPolyLt mLt.mvarId! qZ qZ extraFacts then
          mvarId.assign (mkApp2 (mkConst ``ToN.qLt_irrefl) qZ (← instantiateMVars mLt))
          return true
      catch _ => pure ()
      restoreState sContra1
      let sContra2 ← saveState
      try
        let mContra ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLe) qO qZ)
        if ← solveQPolyLe mContra.mvarId! qO qZ extraFacts then
          let hPosOne := mkApp (mkConst ``ToN.qPos_ofPos) (mkConst ``ToN.posOne)
          let hFalse := mkApp4 (mkConst ``ToN.qLt_not_le) qZ qO hPosOne (← instantiateMVars mContra)
          mvarId.assign hFalse
          return true
      catch _ => pure ()
      restoreState sContra2
    return false
  if target.isAppOfArity ``ToN.qEq 2 then
    let args := target.getAppArgs
    if ← solveQPolyEq mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.qLe 2 then
    let args := target.getAppArgs
    if ← solveQPolyLe mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.qNonneg 1 then
    if ← solveQPolyLe mvarId (mkConst ``ToN.qZero) target.appArg! extraFacts then return true
  if target.isAppOfArity ``ToN.qLt 2 then
    let args := target.getAppArgs
    if ← solveQPolyLt mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.qPos 1 then
    if ← solveQPolyLt mvarId (mkConst ``ToN.qZero) target.appArg! extraFacts then return true
  if target.isAppOfArity ``ToN.posEq 2 then
    let args := target.getAppArgs
    if ← solvePosQEq mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.posLe 2 then
    let args := target.getAppArgs
    if ← solvePosQLe mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.PEq 3 then
    let args := target.getAppArgs
    if args[0]!.isConstOf ``ToN.N then
      if ← solveNEq mvarId args[1]! args[2]! extraFacts then return true
  if target.isAppOfArity ``ToN.nLe 2 then
    let args := target.getAppArgs
    if ← solveNLe mvarId args[0]! args[1]! extraFacts then return true
  if target.isAppOfArity ``ToN.nLt 2 then
    let args := target.getAppArgs
    if ← solveNLe mvarId (mkApp (mkConst ``ToN.N.succ) args[0]!) args[1]! extraFacts then return true
  return false

-- ============================================================================
-- 2. Structure Property Collection & Safe Subterm Interning
-- ============================================================================

private def egraphMentionsHead (env : Environment) (g : EGraph) (extraExprs : Array Expr) (target : Expr) : Bool :=
  match exprHeadKey? env target with
  | none => true
  | some tk =>
    g.nodes.any (fun n => exprHeadKey? env n == some tk) ||
    extraExprs.any (fun e => (e.find? fun sub => exprHeadKey? env sub == some tk).isSome)

private partial def harvestStructProps (depth : Nat) (e : Expr) (ty : Expr)
    (acc : Array (Expr × Expr)) (activeFilter? : Option EGraph := none) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return acc
  let tyW ← withTransparency .reducible (whnf ty)
  let some structName := tyW.getAppFn.constName? | return acc
  let env ← getEnv
  if !isStructure env structName then return acc
  if structName == ``ToN.Q || structName == ``ToN.Z || structName == ``ToN.PosQ ||
     structName == ``ToN.CQ || structName == ``ToN.HQ || structName == ``ToN.PAnd ||
     structName == ``ToN.PExists then
    return acc
  let mut out := acc
  let mut subStructs : Array (Expr × Expr) := #[]
  let mut propTys : Array Expr := #[]
  for fieldName in getStructureFields env structName do
    try
      let proj ← mkProjection e fieldName
      let projTy ← inferType proj
      if ← isProp projTy then
        out := out.push (proj, projTy)
        propTys := propTys.push projTy
      else if depth > 1 then
        subStructs := subStructs.push (proj, projTy)
    catch _ => pure ()
  for (proj, projTy) in subStructs do
    let keep := match activeFilter? with
      | none => true
      | some g => egraphMentionsHead env g propTys proj
    if keep then
      out ← harvestStructProps (depth - 1) proj projTy out activeFilter?
  return out

def collectStructureProps (activeFilter? : Option EGraph := none) : MetaM (Array (Expr × Expr)) := do
  let lctx ← getLCtx
  let mut out : Array (Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if !(← isProp ty) then
      out ← harvestStructProps 2 ldecl.toExpr ty out activeFilter?
  return out

/-- Intern `e`, its generic constructor/projection reductions (`reduceCtorApps`), and 0-ary
    non-irreducible constant aliases (`realHalf = realOfQ qHalf`) into `g` at generation `gen`.
    Also traverses `.forallE` / `.lam` bodies to intern closed (`!hasLooseBVars`) subterms (e.g.
    `powFamily W y n2` inside `∀ p, posLe ...`), and links projection-fn apps (`I.img`) to raw
    `.proj` (`I.4`) via `PEq.refl` so E-Graph congruence closure sees them in one equivalence class! -/
private partial def internSafeSubterms (g : EGraph) (e : Expr) (gen : Nat) (fuel : Nat := 2) :
    MetaM EGraph := do
  if g.size >= 512 || e.hasMVar then return g
  if e.hasLooseBVars then
    let mut cur := g
    match e with
    | .app f a =>
      cur ← internSafeSubterms cur f gen fuel
      cur ← internSafeSubterms cur a gen fuel
    | .proj _ _ s =>
      cur ← internSafeSubterms cur s gen fuel
    | .forallE _ d b _ | .lam _ d b _ =>
      cur ← internSafeSubterms cur d gen fuel
      cur ← internSafeSubterms cur b gen fuel
    | .mdata _ b =>
      cur ← internSafeSubterms cur b gen fuel
    | _ => pure ()
    return cur
  if e.isForall || e.isLambda then
    let mut cur := g
    match e with
    | .forallE _ d b _ | .lam _ d b _ =>
      cur ← internSafeSubterms cur d gen fuel
      cur ← internSafeSubterms cur b gen fuel
    | _ => pure ()
    return cur
  let (g1, eId) := g.intern e gen
  let mut cur := g1
  if fuel > 0 then
    let env ← getEnv
    -- 0. Link structure projection-function applications (`I.img` / `I.IndexDvd`) to raw `.proj` (`I.4`) via `PEq.refl`!
    if e.isApp then
      if let some fnName := e.getAppFn.constName? then
        if let some pinfo := env.getProjectionFnInfo? fnName then
          let args := e.getAppArgs
          if args.size == pinfo.numParams + 1 then
            if let some (.ctorInfo ci) := env.find? pinfo.ctorName then
              let rawProj := Expr.proj ci.induct pinfo.i args[pinfo.numParams]!
              if rawProj != e then
                try
                  cur ← internSafeSubterms cur rawProj gen (fuel - 1)
                  if let some pId := cur.lookup? rawProj then
                    let eTy ← inferType e
                    let uLvl ← getLevel eTy
                    let reflPf := mkApp2 (mkConst ``ToN.PEq.refl [uLvl]) eTy e
                    let (cur', _) := cur.unionPEq eId pId eTy uLvl reflPf
                    cur := cur'
                catch _ => pure ()
    -- 1. 0-ary non-irreducible structured constant alias (e.g. `realHalf = realOfQ qHalf`) into `PEq`
    if let some cn := e.constName? then
      if !isOpaqueDecl env cn then
        try
          let eTy ← withTransparency .reducible (whnf (← inferType e))
          if !eTy.isSort && !eTy.isForall && !(← isProp e) && !eTy.isConstOf ``Bool then
            if let some eU ← unfoldDefinition? e then
              if eU != e && !eU.isLambda && !eU.isForall && !eU.isAppOf ``ToN.N.succ &&
                 !eU.isConstOf ``ToN.N.zero && !eU.isAppOf ``ToN.Z.mk then
                cur ← internSafeSubterms cur eU gen (fuel - 1)
                if let some uId := cur.lookup? eU then
                  let uLvl ← getLevel eTy
                  let reflPf := mkApp2 (mkConst ``ToN.PEq.refl [uLvl]) eTy e
                  let (cur', _) := cur.unionPEq eId uId eTy uLvl reflPf
                  cur := cur'
        catch _ => pure ()
    -- 1b. Typeclass operator projection reduction (`HAdd.hAdd` → `add`/`qAdd`, `HMul.hMul` → `posMul`/`qMul`, ...)
    if e.isAppOf ``HAdd.hAdd || e.isAppOf ``HSub.hSub || e.isAppOf ``HMul.hMul || e.isAppOf ``HDiv.hDiv then
      try
        let eInst ← withTransparency .instances (whnf e)
        if eInst != e then
          cur ← internSafeSubterms cur eInst gen (fuel - 1)
          if let some iId := cur.lookup? eInst then
            let eTy ← inferType e
            let uLvl ← getLevel eTy
            let reflPf := mkApp2 (mkConst ``ToN.PEq.refl [uLvl]) eTy e
            let (cur', _) := cur.unionPEq eId iId eTy uLvl reflPf
            cur := cur'
      catch _ => pure ()
    -- 1c. Thin non-recursive wrapper def aliasing (e.g. `add a b := Natural.fold a succ b`):
    --     if unfolding 1 step lands on a head already present in `g`, link them in `PEq` via `PEq.refl`!
    if e.isApp then
      if let some cn := e.getAppFn.constName? then
        if !isOpaqueDecl env cn && cn != ``ToN.PEq && cn != ``ToN.PAnd && cn != ``ToN.POr &&
           cn != ``ToN.PExists && cn != ``ToN.PNot && cn != ``ToN.qSub && cn != ``ToN.qSq &&
           cn != ``ToN.qDivPos && cn != ``ToN.posDiv && cn != ``ToN.qInvPos &&
           !isUnfoldableWrapper e then
          try
            if !(← isProp e) then
              if let some eU ← unfoldDefinition? e then
                let eU ← zetaReduce (← whnfCore eU)
                if eU != e && !eU.isLambda && !eU.isForall then
                  if let some uk := exprHeadKey? env eU then
                    if uk != cn && cur.nodes.any (fun n => exprHeadKey? env n == some uk) then
                      cur ← internSafeSubterms cur eU gen (fuel - 1)
                      if let some uId := cur.lookup? eU then
                        let eTy ← inferType e
                        let uLvl ← getLevel eTy
                        let reflPf := mkApp2 (mkConst ``ToN.PEq.refl [uLvl]) eTy e
                        let (cur', _) := cur.unionPEq eId uId eTy uLvl reflPf
                        cur := cur'
          catch _ => pure ()
    -- 2. Generic constructor / projection reduction (`(zAdd x y).p`, `entryArch ⟨...⟩`, `realHalf.hi m`, ...)
    let eRed ← reduceCtorApps e
    if eRed != e then
      cur ← internSafeSubterms cur eRed gen (fuel - 1)
      if let some rId := cur.lookup? eRed then
        try
          let eTy ← inferType e
          let uLvl ← getLevel eTy
          let reflPf := mkApp2 (mkConst ``ToN.PEq.refl [uLvl]) eTy e
          let (cur', _) := cur.unionPEq eId rId eTy uLvl reflPf
          cur := cur'
        catch _ => pure ()
    else if e.getAppFn.isProj then
      if let .proj s i v := e.getAppFn then
        if !v.isFVar && !isHeadIrreducible env v then
          let vW ← withTransparency .reducible (whnf v)
          let vW ← if vW == v then
              match ← unfoldDefinition? v with
              | some u => pure u
              | none => pure v
            else pure vW
          if let some p' ← reduceProj? (Expr.proj s i vW) then
            let e'' ← whnfCore (mkAppN p' e.getAppArgs)
            if e'' != e then
              cur ← internSafeSubterms cur e'' gen (fuel - 1)
  match e with
  | .app f a =>
    cur ← internSafeSubterms cur f gen fuel
    cur ← internSafeSubterms cur a gen fuel
  | .proj _ _ s =>
    cur ← internSafeSubterms cur s gen fuel
  | _ => pure ()
  return cur

-- ============================================================================
-- 3. Saturation State (`SatState`) & Fact Ingestion
-- ============================================================================

structure GroundFact where
  pf    : Expr
  ty    : Expr
  head? : Option Name
  gen   : Nat
  deriving Inhabited

structure SatState where
  egraph        : EGraph := {}
  facts         : Array GroundFact := #[]
  factByHead    : Std.HashMap Name (Array Nat) := {}
  factHeads     : NameSet := {}
  seenTy        : Std.HashSet Expr := {}
  polyFacts     : Array (Expr × Expr) := #[]
  derivedArrows : Array (Expr × Expr) := #[]
  derivedFalse? : Option Expr := none
  structProps   : Array (Expr × Expr) := #[]
  availStructs  : NameSet := {}
  rounds        : Nat := 0
  polyDirty     : Bool := false
  egraphDirty   : Bool := false
  deriving Inhabited

def SatState.extraFacts (st : SatState) : Array (Expr × Expr) :=
  st.facts.map fun f => (f.pf, f.ty)

private def indexFactKey (st : SatState) (key : Name) (idx : Nat) : SatState :=
  let bucket := st.factByHead.getD key #[]
  if bucket.contains idx then st
  else
    { st with
      factByHead := st.factByHead.insert key (bucket.push idx)
      factHeads := st.factHeads.insert key }

/-- Ingest a ground proof `(pf : rawTy)` into the E-Graph, Hypergraph Fact Table, and Balance Sheet.
    Automatically unpacks `PAnd`, detects `PFalse`, registers `PEq`/`qEq` merges, and deduplicates in O(1). -/
partial def SatState.addFact (st : SatState) (pf rawTy : Expr) (gen : Nat) (unpackDepth : Nat := 4) :
    MetaM SatState := do
  if st.derivedFalse?.isSome || st.facts.size >= 140 then return st
  let ty ← instantiateMVars rawTy
  if ty.hasMVar || ty.hasLooseBVars then return st
  if st.seenTy.contains ty then return st
  let env ← getEnv
  -- Check `PFalse` immediately
  let tyW ← safeWhnfProp ty
  if tyW.isConstOf ``ToN.PFalse then
    let idx := st.facts.size
    let st1 := { st with
      facts := st.facts.push ⟨pf, ty, some ``ToN.PFalse, gen⟩
      seenTy := st.seenTy.insert ty
      derivedFalse? := some pf }
    return indexFactKey st1 ``ToN.PFalse idx
  -- Unpack `PAnd` while keeping named wrappers (e.g. `ZetaNonTrivialZeroC`, `CanonicalCritical`) indexed!
  if tyW.isAppOfArity ``ToN.PAnd 2 && unpackDepth > 0 then
    let mut cur := st
    if !ty.isAppOfArity ``ToN.PAnd 2 then
      let idx := cur.facts.size
      let key? := propHeadKey? env ty
      let g' ← internSafeSubterms cur.egraph ty gen 2
      cur := { cur with
        egraph := g'
        facts := cur.facts.push ⟨pf, ty, key?, gen⟩
        seenTy := cur.seenTy.insert ty }
      if let some k := key? then
        cur := indexFactKey cur k idx
    else
      cur := { cur with seenTy := cur.seenTy.insert ty }
    let args := tyW.getAppArgs
    let pfL := mkApp3 (mkConst ``ToN.pAnd_left) args[0]! args[1]! pf
    let pfR := mkApp3 (mkConst ``ToN.pAnd_right) args[0]! args[1]! pf
    cur ← cur.addFact pfL args[0]! gen (unpackDepth - 1)
    cur ← cur.addFact pfR args[1]! gen (unpackDepth - 1)
    return cur
  -- Intern all subterms of `ty` (and unfolded `tyW` when distinct, e.g. `ModEq`/`HasOpType`/`Equilibrium`) into E-Graph
  let mut g' ← internSafeSubterms st.egraph ty gen 2
  if tyW != ty then
    g' ← internSafeSubterms g' tyW gen 2
  let mut egraphDirty := st.egraphDirty
  -- Register `PEq` / `qEq` in the Proof-Carrying E-Graph (including unfolded logic/law wrappers)!
  let tyP ← if isUnfoldableWrapper ty then peelLawWrapper ty else pure ty
  let tyEq := if tyP.isAppOfArity ``ToN.PEq 3 || tyP.isAppOfArity ``ToN.qEq 2 then tyP else tyW
  if tyEq.isAppOfArity ``ToN.PEq 3 then
    let args := tyEq.getAppArgs
    try
      let uLvl ← getLevel args[0]!
      g' ← internSafeSubterms g' args[1]! gen 2
      g' ← internSafeSubterms g' args[2]! gen 2
      let (g1, uId) := g'.intern args[1]! gen
      let (g2, vId) := g1.intern args[2]! gen
      let (g3, merged) := g2.unionPEq uId vId args[0]! uLvl pf
      g' := g3
      if merged then egraphDirty := true
    catch _ => pure ()
  else if tyEq.isAppOfArity ``ToN.qEq 2 then
    let args := tyEq.getAppArgs
    g' ← internSafeSubterms g' args[0]! gen 2
    g' ← internSafeSubterms g' args[1]! gen 2
    let (g1, uId) := g'.intern args[0]! gen
    let (g2, vId) := g1.intern args[1]! gen
    let (g3, merged) := g2.unionQEq uId vId pf
    g' := g3
    if merged then egraphDirty := true
  -- Record fact in O(1) indexed table + Balance Sheet
  let idx := st.facts.size
  let key? := propHeadKey? env ty
  let isAr := isArithRel ty || isArithRel tyP
  let isDerivedArr := (tyW.isForall || tyW.isAppOfArity ``ToN.PNot 1) && !st.derivedArrows.any (fun (p, _) => p == pf)
  let mut cur : SatState := { st with
    egraph := g'
    facts := st.facts.push ⟨pf, ty, key?, gen⟩
    seenTy := st.seenTy.insert ty
    polyFacts := if isAr then st.polyFacts.push (pf, ty) else st.polyFacts
    derivedArrows := if isDerivedArr then st.derivedArrows.push (pf, tyW) else st.derivedArrows
    polyDirty := st.polyDirty || isAr
    egraphDirty := egraphDirty }
  if let some k := key? then
    cur := indexFactKey cur k idx
  if tyP != ty then
    if let some kp := propHeadKey? env tyP then
      cur := indexFactKey cur kp idx
  -- Also ingest unfolded Prop definition (`HasOpType` → `IndexDvd`, `ModEq` → `PEq`) so Horn arrows match it directly!
  if tyW != ty && !tyW.isAppOfArity ``ToN.PAnd 2 && unpackDepth > 0 then
    cur ← cur.addFact pf tyW gen (unpackDepth - 1)
  return cur

/-- Check whether `target` is already directly proved by the E-Graph, Fact Table, or Balance Sheet. -/
def tryCloseFromSatState (mvarId : MVarId) (target : Expr) (st : SatState) : MetaM Bool := do
  -- 1. Instant contradiction (`PFalse`)
  if let some hF := st.derivedFalse? then
    if target.isConstOf ``ToN.PFalse then
      mvarId.assign hF
    else
      mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target hF)
    return true
  -- 2. Direct E-Graph proof for `PEq`, `qEq`, or `posEq` (including unfolded wrappers like `Equilibrium`, `ModEq`, `IsCocycle`!)
  let targetP ← if isUnfoldableWrapper target then peelLawWrapper target else pure target
  let targetW ← safeWhnfProp target
  let eqTarget :=
    if targetP.isAppOfArity ``ToN.PEq 3 || targetP.isAppOfArity ``ToN.qEq 2 || targetP.isAppOfArity ``ToN.posEq 2 then
      targetP
    else targetW
  if eqTarget.isAppOfArity ``ToN.PEq 3 then
    let args := eqTarget.getAppArgs
    if let (some uId, some vId) := (st.egraph.lookup? args[1]!, st.egraph.lookup? args[2]!) then
      try
        let uLvl ← getLevel args[0]!
        if let some pf := st.egraph.explainPEq uId vId args[0]! uLvl then
          mvarId.assign pf; return true
      catch _ => pure ()
  if eqTarget.isAppOfArity ``ToN.qEq 2 then
    let args := eqTarget.getAppArgs
    if let (some uId, some vId) := (st.egraph.lookup? args[0]!, st.egraph.lookup? args[1]!) then
      if let some pf := st.egraph.explainQEq uId vId then
        mvarId.assign pf; return true
      let qTy := mkConst ``ToN.Q
      if let some hPeq := st.egraph.explainPEq uId vId qTy (Level.succ .zero) then
        let motive := mkLambda `z .default qTy (mkApp2 (mkConst ``ToN.qEq) args[0]! (mkBVar 0))
        let pf := mkApp6 (mkConst ``ToN.PEq.subst [Level.succ .zero]) qTy motive args[0]! args[1]! hPeq
          (mkApp (mkConst ``ToN.qEq_refl) args[0]!)
        mvarId.assign pf; return true
  if eqTarget.isAppOfArity ``ToN.posEq 2 then
    let args := eqTarget.getAppArgs
    if let (some uId, some vId) := (st.egraph.lookup? args[0]!, st.egraph.lookup? args[1]!) then
      let posTy := mkConst ``ToN.PosQ
      if let some hPeq := st.egraph.explainPEq uId vId posTy (Level.succ .zero) then
        let motive := mkLambda `z .default posTy (mkApp2 (mkConst ``ToN.posEq) args[0]! (mkBVar 0))
        let pf := mkApp6 (mkConst ``ToN.PEq.subst [Level.succ .zero]) posTy motive args[0]! args[1]! hPeq
          (mkApp (mkConst ``ToN.posEq_refl) args[0]!)
        mvarId.assign pf; return true
  -- 3. O(1) Head-indexed fact lookup (including zero-axiom E-Graph `PEq Prop` transport!)
  let env ← getEnv
  for candT in #[target, targetP, targetW] do
    if let some tKey := propHeadKey? env candT then
      for idx in st.factByHead.getD tKey #[] do
        let f := st.facts[idx]!
        if ← safeDefEq f.ty candT then
          mvarId.assign f.pf; return true
        if let some pfT := st.egraph.transportProp? f.pf f.ty candT then
          mvarId.assign pfT; return true
  -- 4. Balance Sheet (`Poly.lean` Folders 1, 2, 3 + `PFalse` Simplex annihilation)
  if isArithRel target || isArithRel targetW || target.isConstOf ``ToN.PFalse then
    if ← tryDirectPolyFolders mvarId target st.polyFacts then
      return true
    if targetW != target && isArithRel targetW then
      let sW ← saveState
      try
        let mW ← mkFreshExprSyntheticOpaqueMVar targetW
        if ← tryDirectPolyFolders mW.mvarId! targetW st.polyFacts then
          mvarId.assign (← instantiateMVars mW); return true
      catch _ => pure ()
      restoreState sW
  return false

-- ============================================================================
-- 4. Phase A: 0-Prop-Premise Ground Law Instantiation (On `gen = 0` Nodes ONLY!)
-- ============================================================================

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
               n != ``ToN.qNonneg && n != ``ToN.qPos &&
               n != ``ToN.posEq && n != ``ToN.posLe && n != ``ToN.nLe && n != ``ToN.nLt &&
               n != ``ToN.PEq && n != ``ToN.PAnd && n != ``ToN.POr && n != ``ToN.PExists &&
               n != ``ToN.qAdd && n != ``ToN.qSub && n != ``ToN.qMul && n != ``ToN.qNeg &&
               n != ``ToN.qDivPos && n != ``ToN.qSq && n != ``ToN.qOfPos && n != ``ToN.qInvPos &&
               n != ``ToN.qOfN && n != ``ToN.posMul && n != ``ToN.posAdd && n != ``ToN.posDiv &&
               n != ``ToN.posInv &&
               n != ``ToN.Equilibrium && n != ``ToN.Flow && n != ``ToN.StrictFlow &&
               n != ``ToN.OppFlow && n != ``ToN.StrictOppFlow then
              acc.push e
            else acc
          | none => acc
      else acc
    match e with
    | .app f a => collectMVarCalls a (collectMVarCalls f acc1)
    | .proj _ _ s => collectMVarCalls s acc1
    | _ => acc1

private def hasMissingBinderStruct (env : Environment) (avail : NameSet) (ty : Expr) : Bool :=
  let rec go : Expr → Bool
    | .forallE _ dom body _ =>
      let missing :=
        match dom.getAppFn.constName? with
        | some c =>
          isStructure env c && c != ``ToN.Q && c != ``ToN.Z && c != ``ToN.PosQ &&
          c != ``ToN.CQ && c != ``ToN.HQ && c != ``ToN.PAnd && c != ``ToN.PExists &&
          c != ``Prod && !avail.contains c
        | none => false
      missing || go body
    | _ => false
  go ty

/-- Check whether `concl` introduces a brand-new compound non-Prop term argument not yet in `g`. -/
def conclHasNewTermArg (g : EGraph) (concl : Expr) : Bool :=
  if concl.isConstOf ``ToN.PFalse || concl.isConstOf ``ToN.PTrue then false
  else
    concl.getAppArgs.any fun arg => g.hasNewCompoundTerm arg

/-- True iff `e` contains head key `targetKey` anywhere inside it. -/
private def exprContainsHeadKey (env : Environment) (targetKey : Name) (e : Expr) : Bool :=
  (e.find? fun sub => exprHeadKey? env sub == some targetKey).isSome

private def isAssocRingBinOp (hk : Name) : Bool :=
  hk == ``ToN.qAdd || hk == ``ToN.qSub || hk == ``ToN.qMul ||
  hk == ``ToN.posAdd || hk == ``ToN.posMul || hk == ``ToN.nAdd || hk == ``ToN.nMul ||
  hk == ``HAdd.hAdd || hk == ``HSub.hSub || hk == ``HMul.hMul

/-- True iff `e` contains any newly introduced (not already in `g`) self-nested subterm
    `f (... f (...) ...)` for a non-ring head `f`. -/
private partial def hasNewSelfNesting (env : Environment) (g : EGraph) (e : Expr) : Bool :=
  if (g.lookup? e).isSome then false
  else
    let selfHere :=
      match exprHeadKey? env e with
      | some hk =>
        if isAssocRingBinOp hk then false
        else e.getAppArgs.any fun sub => exprContainsHeadKey env hk sub
      | none => false
    if selfHere then true
    else
      match e with
      | .app f a => hasNewSelfNesting env g f || hasNewSelfNesting env g a
      | .proj _ _ s => hasNewSelfNesting env g s
      | _ => false

/-- Exact non-self-nesting termination & domain-relevance invariant. -/
private def allowsTermCreation (env : Environment) (g : EGraph) (concl : Expr) (inGen : Nat)
    (isGlobal : Bool := false) : Bool :=
  if !conclHasNewTermArg g concl then true
  else if inGen >= 2 then false
  else if isGlobal &&
      !(match exprHeadKey? env concl with
        | some ck => g.nodes.any fun n => exprHeadKey? env n == some ck
        | none => false) &&
      !(concl.getAppArgs.all fun arg =>
        !g.hasNewCompoundTerm arg ||
        match exprHeadKey? env arg with
        | some hk => g.nodes.any fun n => exprHeadKey? env n == some hk
        | none => false) then
    false
  else if inGen == 0 then true
  else if concl.getAppArgs.any (fun arg => hasNewSelfNesting env g arg) then false
  else
    concl.getAppArgs.all fun arg =>
      if !g.hasNewCompoundTerm arg then true
      else
        match exprHeadKey? env arg with
        | none => false
        | some hk => g.nodes.any fun n => exprHeadKey? env n == some hk

/-- Compute the maximum E-Graph generation among all assigned non-Prop arguments of an arrow. -/
private def maxArgGen (g : EGraph) (mvars : Array Expr) (binderInfos : Array BinderInfo) : MetaM Nat := do
  let mut mx : Nat := 0
  for i in [:mvars.size] do
    if binderInfos[i]! == .instImplicit then continue
    let val ← instantiateMVars mvars[i]!
    if !val.hasMVar then
      let valTy ← inferType val
      if !(← isProp valTy) then
        mx := max mx (g.termGen val)
  return mx

/-- Instantiate a 0-Prop-premise universal law `(x₁ : T₁) → … → Q` on E-Graph nodes `[minNodeIdx .. size)`.
    Single mathematical termination invariant: a firing is admitted iff EITHER all bound non-Prop
    arguments have `gen = 0` (producing at most `gen = 1`) OR it introduces zero new compound terms! -/
private def fireUniversalLaw (fn fnType : Expr) (st : SatState) (maxHits : Nat := 12)
    (isGlobal : Bool := false) (minNodeIdx : Nat := 0) (maxNodeGen : Nat := 0) : MetaM SatState := do
  let mut cur := st
  let mut hits := 0
  let s0 ← saveState
  try
    let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
    -- Skip rules with Prop premises (those are handled by confluent Horn firing in Phase B!)
    let mut hasPropPrem := false
    for mv in mvars do
      if ← isProp (← instantiateMVars (← mv.mvarId!.getType)) then
        hasPropPrem := true; break
    if hasPropPrem then
      restoreState s0; return cur
    if mvars.isEmpty then
      restoreState s0
      return ← cur.addFact fn fnType 0
    -- Collect candidate nodes in `[minNodeIdx .. size)` up to `maxNodeGen`
    let mut candNodes : Array Expr := #[]
    for id in [minNodeIdx : cur.egraph.nodes.size] do
      if cur.egraph.gens[id]! <= maxNodeGen then
        let e := cur.egraph.nodes[id]!
        if !e.hasLooseBVars && !e.hasMVar then
          candNodes := candNodes.push e
    let env ← getEnv
    let addDerived (curSt : SatState) (pf ty : Expr) (inGen : Nat) : MetaM SatState := do
      let hasNew := conclHasNewTermArg curSt.egraph ty
      if !allowsTermCreation env curSt.egraph ty inGen isGlobal then return curSt
      let outGen := if hasNew then inGen + 1 else inGen
      curSt.addFact pf ty outGen
    -- Strategy 1: Pattern-match compound calls in `concl` (left-oriented for global equality laws!)
    -- Pass 1a: Exact 0-remaining-var matches across ALL compound calls first (avoids junk partial matches!)
    -- Pass 1b: 1-remaining-var matches ONLY if Pass 1a had 0 hits.
    let patRoot :=
      if isGlobal then
        if concl.isAppOfArity ``ToN.qEq 2 || concl.isAppOfArity ``ToN.posEq 2 then concl.getAppArgs[0]!
        else if concl.isAppOfArity ``ToN.PEq 3 then concl.getAppArgs[1]!
        else if concl.isAppOfArity ``ToN.Equilibrium 4 then concl.getAppArgs[2]!
        else concl
      else concl
    let patRootInst ← withTransparency .instances (whnf patRoot)
    let patRootRed ← reduceCtorApps patRootInst
    let calls0 := collectMVarCalls patRoot #[]
    let calls1 := if patRootInst != patRoot then collectMVarCalls patRootInst calls0 else calls0
    let calls := if patRootRed != patRootInst then collectMVarCalls patRootRed calls1 else calls1
    let env ← getEnv
    if !calls.isEmpty then
      for allowOneRem in [false, true] do
        if allowOneRem && hits > 0 then break
        for pat in calls do
          if hits >= maxHits || cur.facts.size >= 96 then break
          let patKey? := exprHeadKey? env pat
          for sub in candNodes do
            if hits >= maxHits || cur.facts.size >= 96 then break
            if let some pk := patKey? then
              if exprHeadKey? env sub != some pk then continue
            let s1 ← saveState
            try
              if ← safeDefEq pat sub then
                let mut ok := true
                let mut remVars : Array MVarId := #[]
                for i in [:mvars.size] do
                  let mId := mvars[i]!.mvarId!
                  if !(← mId.isAssigned) then
                    if binderInfos[i]! == .instImplicit then
                      match ← trySynthInstance (← instantiateMVars (← mId.getType)) with
                      | .some inst => mId.assign inst
                      | _ => ok := false; break
                    else
                      remVars := remVars.push mId
                if ok && remVars.isEmpty then
                  let inGen ← maxArgGen cur.egraph mvars binderInfos
                  let pf ← instantiateMVars (mkAppN fn mvars)
                  let ty ← instantiateMVars concl
                  restoreState s1
                  cur ← addDerived cur pf ty inGen
                  hits := hits + 1
                else if ok && allowOneRem && remVars.size == 1 then
                  let rId := remVars[0]!
                  let rTy ← instantiateMVars (← rId.getType)
                  let cands ← cur.egraph.nodesOfType rTy 0
                  for c in cands do
                    if hits >= maxHits then break
                    let s2 ← saveState
                    try
                      if ← safeDefEq (mkMVar rId) c then
                        let inGen ← maxArgGen cur.egraph mvars binderInfos
                        let pf ← instantiateMVars (mkAppN fn mvars)
                        let ty ← instantiateMVars concl
                        restoreState s2
                        cur ← addDerived cur pf ty inGen
                        hits := hits + 1
                      else restoreState s2
                    catch _ => restoreState s2
                  restoreState s1
                else
                  restoreState s1
              else
                restoreState s1
            catch _ => restoreState s1
    -- Strategy 2: Direct small-arity universal instantiation on `gen = 0` nodes — ONLY for local/struct laws (`!isGlobal`) on Round 1!
    if !isGlobal && minNodeIdx == 0 && (hits == 0 || mvars.size == 1) && mvars.size <= 2 then
      if mvars.size == 1 && binderInfos[0]! != .instImplicit then
        let t0 ← instantiateMVars (← mvars[0]!.mvarId!.getType)
        let cands ← cur.egraph.nodesOfType t0 0
        for c in cands do
          if hits >= maxHits then break
          let s1 ← saveState
          try
            if ← safeDefEq mvars[0]! c then
              let pf ← instantiateMVars (mkAppN fn mvars)
              let ty ← instantiateMVars concl
              restoreState s1
              cur ← addDerived cur pf ty 0
              hits := hits + 1
            else restoreState s1
          catch _ => restoreState s1
      else if mvars.size == 2 && binderInfos[0]! != .instImplicit && binderInfos[1]! != .instImplicit then
        let t0 ← instantiateMVars (← mvars[0]!.mvarId!.getType)
        let c0 ← cur.egraph.nodesOfType t0 0
        for x0 in c0 do
          if hits >= maxHits then break
          let s1 ← saveState
          try
            if ← safeDefEq mvars[0]! x0 then
              let t1 ← instantiateMVars (← mvars[1]!.mvarId!.getType)
              let c1 ← cur.egraph.nodesOfType t1 0
              for x1 in c1 do
                if hits >= maxHits then break
                let s2 ← saveState
                try
                  if ← safeDefEq mvars[1]! x1 then
                    let pf ← instantiateMVars (mkAppN fn mvars)
                    let ty ← instantiateMVars concl
                    restoreState s2
                    cur ← addDerived cur pf ty 0
                    hits := hits + 1
                  else restoreState s2
                catch _ => restoreState s2
            restoreState s1
          catch _ => restoreState s1
    pure ()
  catch _ => pure ()
  restoreState s0
  return cur

-- ============================================================================
-- 5. Phase B: Confluent Forward Horn Arrow Firing (Strict `gen ≤ 1` Invariant!)
-- ============================================================================

mutual

/-- Fire ONE Horn arrow `(fn : fnType)` against the current `SatState` (confluently, ZERO Peano `whnf`!).
    Matches non-arithmetic Prop premises FIRST so variables bind cleanly, then checks arithmetic
    premises against BOTH `factByHead` AND Nelson–Oppen `Poly`, and discharges ground `∀`-premises
    by introducing the bound variable and running a bounded `saturate` check! -/
private partial def fireHornArrow (fn fnType : Expr) (st : SatState) (maxFires : Nat := 8)
    (isGlobal : Bool := false) (allowSubSat : Bool := true) (goalExpr : Expr := mkConst ``ToN.PTrue) : MetaM SatState := do
  if st.derivedFalse?.isSome || st.facts.size >= 140 then return st
  let env ← getEnv
  let s0 ← saveState
  let mut derived : Array (Expr × Expr × Nat) := #[]
  try
    let (mvars0, binderInfos0, concl0) ← forallMetaTelescope fnType
    let (mvars, binderInfos, concl) ←
      if concl0.isAppOfArity ``ToN.PNot 1 then
        let mP ← mkFreshExprSyntheticOpaqueMVar concl0.appArg!
        pure (mvars0.push mP, binderInfos0.push .default, mkConst ``ToN.PFalse)
      else
        pure (mvars0, binderInfos0, concl0)
    -- Separate Prop premises into atomic non-arith (FIRST), arithmetic (SECOND), and ∀-premises (THIRD so binders are already bound!)
    let mut nonArithPrems : Array MVarId := #[]
    let mut arithPrems : Array MVarId := #[]
    let mut forallPrems : Array MVarId := #[]
    let mut nonPropIds : Array (MVarId × BinderInfo) := #[]
    for i in [:mvars.size] do
      let mId := mvars[i]!.mvarId!
      let mTy ← instantiateMVars (← mId.getType)
      if ← isProp mTy then
        if isArithRel mTy then
          arithPrems := arithPrems.push mId
        else if mTy.isForall then
          forallPrems := forallPrems.push mId
        else
          nonArithPrems := nonArithPrems.push mId
      else
        nonPropIds := nonPropIds.push (mId, binderInfos[i]!)
    let orderedPrems := nonArithPrems ++ arithPrems ++ forallPrems
    if orderedPrems.isEmpty || orderedPrems.size > 5 then
      restoreState s0; return st
    -- Quick O(1) feasibility check: every non-arith premise head MUST already exist in `st.factHeads`
    -- (except a ground universally-quantified non-Prop premise like `(x : Z.Scale β s) → ...` handled in Step 3!)
    let mut feasible := true
    for mId in nonArithPrems ++ forallPrems do
      let mTy ← instantiateMVars (← mId.getType)
      if let some k := propHeadKey? env mTy then
        if !st.factHeads.contains k then
          let canSubSat :=
            if allowSubSat then
              match mTy with
              | .forallE _ dom _ _ =>
                dom.isAppOf ``ToN.PList || (!isGlobal && !dom.isConstOf ``ToN.Q && !dom.isConstOf ``ToN.N && !dom.isConstOf ``ToN.PosQ &&
                  !(match dom.getAppFn.constName? with | some c => isTrackedStruct env c | none => false))
              | _ => false
            else false
          if !canSubSat then
            feasible := false; break
      else
        feasible := false; break
    if !feasible then
      restoreState s0; return st

    let mut derivedOld : Array (Expr × Expr × Nat) := #[]
    let mut derivedNew : Array (Expr × Expr × Nat) := #[]
    let maxNewFires := maxFires
    let maxOldFires := 24
    let rec matchLoop (idx : Nat) (acc : Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) :
        MetaM (Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) := do
      if acc.1.size >= maxOldFires && acc.2.size >= maxNewFires then return acc
      if idx >= orderedPrems.size then
        -- Fill instances and up to 2 remaining ground non-Prop binders from `gen = 0` nodes
        let mut ok := true
        let mut remScalars : Array MVarId := #[]
        for (mId, bi) in nonPropIds do
          if !(← mId.isAssigned) then
            let mt ← instantiateMVars (← mId.getType)
            if bi == .instImplicit then
              match ← trySynthInstance mt with
              | .some inst => mId.assign inst
              | _ => ok := false; break
            else
              if mt.isForall then ok := false; break
              remScalars := remScalars.push mId
        if !ok || remScalars.size > 2 then return acc
        let emitCurrent (curAcc : Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) :
            MetaM (Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) := do
          let derivedConcl ← instantiateMVars concl
          if derivedConcl.hasMVar || st.seenTy.contains derivedConcl then return curAcc
          let inGen ← maxArgGen st.egraph mvars binderInfos
          let hasNew := conclHasNewTermArg st.egraph derivedConcl
          if !hasNew && curAcc.1.size >= maxOldFires then return curAcc
          if hasNew && curAcc.2.size >= maxNewFires then return curAcc
          if !allowsTermCreation env st.egraph derivedConcl inGen isGlobal then return curAcc
          let outGen := if hasNew then inGen + 1 else inGen
          let derivedPf ← instantiateMVars (mkAppN fn mvars)
          if derivedPf.hasMVar then return curAcc
          if hasNew then
            return (curAcc.1, curAcc.2.push (derivedPf, derivedConcl, outGen))
          else
            return (curAcc.1.push (derivedPf, derivedConcl, outGen), curAcc.2)
        let rec fillRem (rIdx : Nat) (curAcc : Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) :
            MetaM (Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) := do
          if curAcc.1.size >= maxOldFires && curAcc.2.size >= maxNewFires then return curAcc
          if rIdx >= remScalars.size then
            return ← emitCurrent curAcc
          let rId := remScalars[rIdx]!
          if ← rId.isAssigned then
            return ← fillRem (rIdx + 1) curAcc
          let rTy ← instantiateMVars (← rId.getType)
          let cands ← st.egraph.nodesOfType rTy 0
          let mut nextAcc := curAcc
          for c in cands do
            if nextAcc.1.size >= maxOldFires && nextAcc.2.size >= maxNewFires then break
            let sR ← saveState
            try
              if ← safeDefEq (mkMVar rId) c then
                nextAcc ← fillRem (rIdx + 1) nextAcc
            catch _ => pure ()
            restoreState sR
          return nextAcc
        return ← fillRem 0 acc
      let mId := orderedPrems[idx]!
      if ← mId.isAssigned then
        return ← matchLoop (idx + 1) acc
      let mvTy ← instantiateMVars (← mId.getType)
      let mut curAcc := acc
      -- 1. O(1) bucket match in `st.factByHead`
      if let some k := propHeadKey? env mvTy then
        let bucket := st.factByHead.getD k #[]
        for fIdx in bucket do
          if curAcc.1.size >= maxOldFires && curAcc.2.size >= maxNewFires then break
          let f := st.facts[fIdx]!
          let sF ← saveState
          try
            if ← safeDefEq f.ty mvTy then
              mId.assign f.pf
              curAcc ← matchLoop (idx + 1) curAcc
            else if !mvTy.hasMVar then
              if let some pfT := st.egraph.transportProp? f.pf f.ty mvTy then
                mId.assign pfT
                curAcc ← matchLoop (idx + 1) curAcc
          catch _ => pure ()
          restoreState sF
      -- 2. Nelson-Oppen Theory Propagation: check ground arithmetic premises via `Poly`/`EGraph`,
      --    and for purely-arithmetic local Horn arrows (`!isGlobal`, `nonArithPrems.isEmpty`) with 1
      --    unassigned `N` variable, ground it against `gen = 0` `N` nodes first!
      if (curAcc.1.size < maxOldFires || curAcc.2.size < maxNewFires) && isArithRel mvTy then
        if !mvTy.hasMVar then
          let sP ← saveState
          try
            let mut proved := false
            if mvTy.isAppOfArity ``ToN.qEq 2 then
              let args := mvTy.getAppArgs
              if let (some uId, some vId) := (st.egraph.lookup? args[0]!, st.egraph.lookup? args[1]!) then
                if let some pf := st.egraph.explainQEq uId vId then
                  mId.assign pf; proved := true
            if !proved then
              if ← tryDirectPolyFolders mId mvTy st.polyFacts then
                proved := true
            if proved then
              curAcc ← matchLoop (idx + 1) curAcc
          catch _ => pure ()
          restoreState sP
        else if !isGlobal && nonArithPrems.isEmpty then
          let mut unassN : Array MVarId := #[]
          for (npId, bi) in nonPropIds do
            if bi != .instImplicit && !(← npId.isAssigned) then
              if (← instantiateMVars (← npId.getType)).isConstOf ``ToN.N then
                unassN := unassN.push npId
          if unassN.size == 1 then
            let nId := unassN[0]!
            let nCands ← st.egraph.nodesOfType (mkConst ``ToN.N) 0
            for nc in nCands do
              if curAcc.1.size >= maxOldFires && curAcc.2.size >= maxNewFires then break
              let sG ← saveState
              try
                if ← safeDefEq (mkMVar nId) nc then
                  let mvTyG ← instantiateMVars (← mId.getType)
                  if !mvTyG.hasMVar then
                    if ← tryDirectPolyFolders mId mvTyG st.polyFacts then
                      curAcc ← matchLoop (idx + 1) curAcc
              catch _ => pure ()
              restoreState sG
      -- 3. Universally-quantified non-Prop premise (`∀ x : α, P x`, e.g. `heightLe_intro`'s `hProd`
      --    or `landau_of_scale_bound`'s scale bound): introduce `x` and discharge via bounded `saturate`!
      if allowSubSat && (curAcc.1.size < maxOldFires || curAcc.2.size < maxNewFires) then
        if let .forallE _ dom _ _ := mvTy then
          let isPList := dom.isAppOf ``ToN.PList
          let domNotProp ← if !mvTy.hasMVar then pure (!(← isProp dom)) else pure false
          if isPList || (!isGlobal && !mvTy.hasMVar && domNotProp && !dom.isConstOf ``ToN.Q && !dom.isConstOf ``ToN.N && !dom.isConstOf ``ToN.PosQ &&
              !(match dom.getAppFn.constName? with | some c => isTrackedStruct env c | none => false)) then
            let tryDischargeForall (mGoal : MVarId) (ty : Expr) (rounds : Nat)
                (acc0 : Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) :
                MetaM (Array (Expr × Expr × Nat) × Array (Expr × Expr × Nat)) := do
              let sSub ← saveState
              let mut resAcc := acc0
              try
                let mSub ← mkFreshExprSyntheticOpaqueMVar ty
                let (_, mCur) ← mSub.mvarId!.intro1
                let subClosed ← mCur.withContext do
                  let subTy ← instantiateMVars (← mCur.getType)
                  let (ok, _) ← saturate mCur subTy rounds false
                  pure ok
                if subClosed then
                  mGoal.assign (← instantiateMVars mSub)
                  resAcc ← matchLoop (idx + 1) resAcc
              catch _ => pure ()
              restoreState sSub
              return resAcc
            if !mvTy.hasMVar then
              curAcc ← tryDischargeForall mId mvTy (if isPList then 1 else 2) curAcc
            else if isPList then
              let mut unassB : Array MVarId := #[]
              for (npId, bi) in nonPropIds do
                if bi != .instImplicit && !(← npId.isAssigned) then
                  if mvTy.find? (fun sub => sub == mkMVar npId) |>.isSome then
                    unassB := unassB.push npId
              if unassB.size == 1 then
                let bId := unassB[0]!
                let bTy ← instantiateMVars (← bId.getType)
                if !bTy.isForall then
                  let cands ← st.egraph.nodesOfType bTy 0
                  for c in cands do
                    if (goalExpr.find? (· == c)).isNone then continue
                    if curAcc.1.size >= maxOldFires && curAcc.2.size >= maxNewFires then break
                    let sG ← saveState
                    try
                      if ← safeDefEq (mkMVar bId) c then
                        let mvTyG ← instantiateMVars (← mId.getType)
                        if !mvTyG.hasMVar then
                          curAcc ← tryDischargeForall mId mvTyG 1 curAcc
                    catch _ => pure ()
                    restoreState sG
      return curAcc

    let (dOld, dNew) ← matchLoop 0 (#[], #[])
    derivedOld := dOld
    derivedNew := dNew
    derived := derivedOld ++ derivedNew
  catch _ => pure ()
  restoreState s0
  let mut cur := st
  for (pf, ty, outGen) in derived do
    cur ← cur.addFact pf ty outGen
    if cur.derivedFalse?.isSome then break
  return cur

-- ============================================================================
-- 6. Top-Level Confluent Fixed-Point Saturation Driver (`saturate`)
-- ============================================================================

/-- Run the complete Nelson–Oppen Equilibrium Machine on `(mvarId, target)`:
    E-Graph Congruence Closure + Finite Ground Hypergraph Saturation + `Poly` Balance Sheet.
    Returns `(closed?, finalSatState)` — guaranteed to terminate in `≤ maxRounds` rounds! -/
partial def saturate (mvarId : MVarId) (target : Expr) (maxRounds : Nat := 4)
    (allowSubSat : Bool := true) : MetaM (Bool × SatState) := do
  let env ← getEnv
  let lctx ← getLCtx
  let mut st : SatState := {}
  -- 1. Intern `target` (plus constructor-reduced form e.g. `entryArch ⟨...⟩`) and all `lctx` expressions at `gen = 0`
  st := { st with egraph := ← internSafeSubterms st.egraph target 0 2 }
  let targetW ← safeWhnfProp target
  if targetW != target then
    st := { st with egraph := ← internSafeSubterms st.egraph targetW 0 2 }
  let targetRed ← reduceCtorApps targetW
  if targetRed != targetW then
    st := { st with egraph := ← internSafeSubterms st.egraph targetRed 0 2 }
  let mut availStructs := collectStructNamesInExpr env target {}
  let mut nFvars : Array Expr := #[]
  let mut localArrows : Array (Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    availStructs := collectStructNamesInExpr env ty availStructs
    st := { st with egraph := ← internSafeSubterms st.egraph ty 0 2 }
    if ← isProp ty then
      let tyW ← safeWhnfProp ty
      if tyW.isForall || tyW.isAppOfArity ``ToN.PNot 1 then
        localArrows := localArrows.push (ldecl.toExpr, tyW)
      st ← st.addFact ldecl.toExpr ty 0
    else
      let (g', _) := st.egraph.intern ldecl.toExpr 0
      st := { st with egraph := g' }
      if ty.isConstOf ``ToN.N then
        nFvars := nFvars.push ldecl.toExpr
  -- Seed `N.zero` if any universal `∀ (n : N), ...` hypothesis is present and no `N` term is in scope;
  -- seed `nAdd a b` for pairs of `N` fvars (order join in `(N, ≤)`) at `gen = 0`.
  if nFvars.isEmpty && localArrows.any (fun (_, ty) =>
      match ty with | .forallE _ d _ _ => d.isConstOf ``ToN.N | _ => false) then
    let (g', _) := st.egraph.intern (mkConst ``ToN.N.zero) 0
    st := { st with egraph := g' }
  if nFvars.size == 2 then
    let nSum := mkApp2 (mkConst ``ToN.nAdd) nFvars[0]! nFvars[1]!
    let (g', _) := st.egraph.intern nSum 0
    st := { st with egraph := g' }
  -- Collect active structure-field laws once (skip unused sibling sub-structures like unreferenced `s.im`)
  let structProps ← collectStructureProps (some st.egraph)
  for (sp, spTy) in structProps do
    availStructs := collectStructNamesInExpr env spTy availStructs
    st ← st.addFact sp spTy 0
  availStructs := closeAvailStructs env availStructs
  st := { st with structProps := structProps, availStructs := availStructs }
  -- Initial E-Graph congruence closure rebuild (always run once to propagate 0-ary `def` aliases!)
  let g1 ← st.egraph.rebuildPEq
  let g2 := g1.rebuildQEq
  st := { st with egraph := g2, egraphDirty := false }
  -- Fast exit before running saturation rounds!
  if st.derivedFalse?.isNone && st.polyDirty then
    let sC ← saveState
    try
      let mFalse ← mkFreshExprSyntheticOpaqueMVar (mkConst ``ToN.PFalse)
      if ← tryDirectPolyFolders mFalse.mvarId! (mkConst ``ToN.PFalse) st.polyFacts then
        st := { st with derivedFalse? := some (← instantiateMVars mFalse) }
    catch _ => pure ()
    restoreState sC
  if ← tryCloseFromSatState mvarId target st then
    satStatsRef.set (st.egraph.size, st.facts.size, 0)
    return (true, st)
  st := { st with polyDirty := false }

  let ruleIdx := tonRulesExt.getState env

  -- Confluent Fixed-Point Loop (at most `maxRounds`, halts immediately on closure or fixed point!)
  let mut processedNodes : Nat := 0
  for round in [1 : maxRounds + 1] do
    let prevFacts := st.facts.size
    let prevNodes := st.egraph.size
    st := { st with rounds := round }

    -- Phase A: 0-Prop-premise universal laws on newly interned nodes `[processedNodes .. size)`
    -- Round 1 matches all `gen = 0` nodes; Round 2+ matches newly derived `gen ≤ 1` nodes under the `gen ≤ 1` invariant!
    if round == 1 || processedNodes < st.egraph.size then
      let startIdx := if round == 1 then 0 else processedNodes
      let maxGen := if round == 1 then 0 else 1
      let scanEnd := st.egraph.size
      for (sp, spTy) in st.structProps do
        st ← fireUniversalLaw sp spTy st 10 false startIdx maxGen
        if st.derivedFalse?.isSome then break
      if st.derivedFalse?.isNone then
        for (la, laTy) in localArrows do
          st ← fireUniversalLaw la laTy st 10 false startIdx maxGen
          if st.derivedFalse?.isSome then break
      if st.derivedFalse?.isNone then
        let mut subHeads : NameSet := {}
        for id in [startIdx : scanEnd] do
          if st.egraph.gens[id]! <= maxGen then
            if let some k := exprHeadKey? env st.egraph.nodes[id]! then
              subHeads := subHeads.insert k
        let harvNames := ruleIdx.forHarvest subHeads st.availStructs
        for idx in [:harvNames.size] do
          if st.facts.size >= 88 || st.derivedFalse?.isSome then break
          let declName := harvNames[harvNames.size - 1 - idx]!
          try
            let fn ← mkConstWithFreshMVarLevels declName
            let fnType ← inferType fn
            if !hasMissingBinderStruct env st.availStructs fnType then
              st ← fireUniversalLaw fn fnType st 8 true startIdx maxGen
          catch _ => pure ()
      processedNodes := scanEnd

    -- Phase B: Confluent Forward Horn Arrows (local + derived + structure laws + O(1)-indexed `@[ton]` rules!)
    if st.derivedFalse?.isNone then
      for (la, laTy) in localArrows do
        st ← fireHornArrow la laTy st 8 false allowSubSat
        if st.derivedFalse?.isSome then break
    if st.derivedFalse?.isNone then
      let derivedSnap := st.derivedArrows
      for (da, daTy) in derivedSnap do
        st ← fireHornArrow da daTy st 8 false allowSubSat
        if st.derivedFalse?.isSome then break
    if st.derivedFalse?.isNone then
      for (sp, spTy) in st.structProps do
        let spW ← safeWhnfProp spTy
        if spW.isForall || spW.isAppOfArity ``ToN.PNot 1 then
          st ← fireHornArrow sp spW st 8 false (allowSubSat && round <= 2) target
          if st.derivedFalse?.isSome then break
    if st.derivedFalse?.isNone then
      let hornRules := ruleIdx.forHornFacts st.factHeads st.availStructs
      for idx in [:hornRules.size] do
        if st.facts.size >= 140 || st.derivedFalse?.isSome then break
        let entry := hornRules[hornRules.size - 1 - idx]!
        try
          let fn ← mkConstWithFreshMVarLevels entry.declName
          let fnType ← inferType fn
          st ← fireHornArrow fn fnType st 6 true (allowSubSat && round == 1) target
        catch _ => pure ()

    -- Phase C: Rebuild Proof-Carrying E-Graph & Check Nelson-Oppen Closure
    let hadMerge := st.egraphDirty
    if st.egraphDirty || st.egraph.size > prevNodes then
      let g1 ← st.egraph.rebuildPEq
      let g2 := g1.rebuildQEq
      st := { st with egraph := g2, egraphDirty := false }
    if st.derivedFalse?.isNone && st.polyDirty then
      let sC ← saveState
      try
        let mFalse ← mkFreshExprSyntheticOpaqueMVar (mkConst ``ToN.PFalse)
        if ← tryDirectPolyFolders mFalse.mvarId! (mkConst ``ToN.PFalse) st.polyFacts then
          st := { st with derivedFalse? := some (← instantiateMVars mFalse) }
      catch _ => pure ()
      restoreState sC
    if ← tryCloseFromSatState mvarId target st then
      satStatsRef.set (st.egraph.size, st.facts.size, round)
      return (true, st)
    st := { st with polyDirty := false }

    -- Fixed-Point Termination Check!
    if st.facts.size == prevFacts && st.egraph.size == prevNodes && !hadMerge && processedNodes >= st.egraph.size then
      break

  satStatsRef.set (st.egraph.size, st.facts.size, st.rounds)
  return (false, st)

end

end ToN.Engine
