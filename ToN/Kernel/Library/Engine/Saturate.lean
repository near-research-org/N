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

private partial def collectStructNamesInExpr (env : Environment) (e : Expr) (acc : NameSet) : NameSet :=
  let acc1 :=
    match e.getAppFn.constName? with
    | some c =>
      if isStructure env c && c != ``ToN.Q && c != ``ToN.Z && c != ``ToN.PosQ &&
         c != ``ToN.CQ && c != ``ToN.HQ && c != ``ToN.PAnd && c != ``ToN.PExists && c != ``Prod then
        acc.insert c
      else acc
    | none => acc
  match e with
  | .app _ _ => e.getAppArgs.foldl (fun a arg => collectStructNamesInExpr env arg a) acc1
  | .proj _ _ s => collectStructNamesInExpr env s acc1
  | .forallE _ d b _ => collectStructNamesInExpr env b (collectStructNamesInExpr env d acc1)
  | _ => acc1

/-- Intern `e`, its generic constructor/projection reductions (`reduceCtorApps`), and 0-ary
    non-irreducible constant aliases (`realHalf = realOfQ qHalf`) into `g` at generation `gen`.
    Zero type-specific cases; arithmetic primitives are natively `@[irreducible]` (`Opacity.lean`). -/
private partial def internSafeSubterms (g : EGraph) (e : Expr) (gen : Nat) (fuel : Nat := 2) :
    MetaM EGraph := do
  if g.size >= 240 || e.hasLooseBVars || e.hasMVar then return g
  let (g1, eId) := g.intern e gen
  let mut cur := g1
  if fuel > 0 then
    let env ← getEnv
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
  if st.derivedFalse?.isSome || st.facts.size >= 96 then return st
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
  -- Intern all subterms of `ty` into E-Graph
  let mut g' ← internSafeSubterms st.egraph ty gen 2
  let mut egraphDirty := st.egraphDirty
  -- Register `PEq` / `qEq` in the Proof-Carrying E-Graph!
  let tyP ← if isUnfoldableWrapper ty then peelLawWrapper ty else pure ty
  if tyP.isAppOfArity ``ToN.PEq 3 then
    let args := tyP.getAppArgs
    try
      let uLvl ← getLevel args[0]!
      let (g1, uId) := g'.intern args[1]! gen
      let (g2, vId) := g1.intern args[2]! gen
      let (g3, merged) := g2.unionPEq uId vId args[0]! uLvl pf
      g' := g3
      if merged then egraphDirty := true
    catch _ => pure ()
  else if tyP.isAppOfArity ``ToN.qEq 2 then
    let args := tyP.getAppArgs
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
  -- Also index `abbrev`-reduced head if different (e.g. `realLeQ` → `qLe.forall`)
  if tyW != ty && !tyW.isAppOfArity ``ToN.PAnd 2 then
    if let some kw := propHeadKey? env tyW then
      cur := indexFactKey cur kw idx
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
  -- 2. Direct E-Graph proof for `PEq` or `qEq` (`O(height)` via Nieuwenhuis-Oliveras forest!)
  let targetP ← if isUnfoldableWrapper target then peelLawWrapper target else pure target
  if targetP.isAppOfArity ``ToN.PEq 3 then
    let args := targetP.getAppArgs
    if let (some uId, some vId) := (st.egraph.lookup? args[1]!, st.egraph.lookup? args[2]!) then
      try
        let uLvl ← getLevel args[0]!
        if let some pf := st.egraph.explainPEq uId vId args[0]! uLvl then
          if target == targetP then
            mvarId.assign pf; return true
      catch _ => pure ()
  if targetP.isAppOfArity ``ToN.qEq 2 then
    let args := targetP.getAppArgs
    if let (some uId, some vId) := (st.egraph.lookup? args[0]!, st.egraph.lookup? args[1]!) then
      if let some pf := st.egraph.explainQEq uId vId then
        if target == targetP then
          mvarId.assign pf; return true
  -- 3. O(1) Head-indexed fact lookup (including zero-axiom E-Graph `PEq Prop` transport!)
  let env ← getEnv
  if let some tKey := propHeadKey? env target then
    for idx in st.factByHead.getD tKey #[] do
      let f := st.facts[idx]!
      if ← safeDefEq f.ty target then
        mvarId.assign f.pf; return true
      if let some pfT := st.egraph.transportProp? f.pf f.ty target then
        mvarId.assign pfT; return true
  if targetP != target then
    if let some tKeyP := propHeadKey? env targetP then
      for idx in st.factByHead.getD tKeyP #[] do
        let f := st.facts[idx]!
        if ← safeDefEq f.ty targetP then
          mvarId.assign f.pf; return true
        if let some pfT := st.egraph.transportProp? f.pf f.ty targetP then
          mvarId.assign pfT; return true
  -- 4. Balance Sheet (`Poly.lean` Folders 1, 2, 3 + `PFalse` Simplex annihilation)
  if isArithRel target || target.isConstOf ``ToN.PFalse then
    if ← tryDirectPolyFolders mvarId target st.polyFacts then
      return true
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
               n != ``HAdd.hAdd && n != ``HSub.hSub && n != ``HMul.hMul && n != ``HDiv.hDiv &&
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
private def conclHasNewTermArg (g : EGraph) (concl : Expr) : Bool :=
  if concl.isConstOf ``ToN.PFalse || concl.isConstOf ``ToN.PTrue then false
  else
    concl.getAppArgs.any fun arg => g.hasNewCompoundTerm arg

/-- True iff `e` contains head key `targetKey` anywhere inside it. -/
private def exprContainsHeadKey (env : Environment) (targetKey : Name) (e : Expr) : Bool :=
  (e.find? fun sub => exprHeadKey? env sub == some targetKey).isSome

/-- Exact non-self-nesting termination invariant:
    - Zero new compound terms: always allowed.
    - `inGen == 0`: always allowed (produces `gen = 1`).
    - `inGen == 1`: allowed iff every newly introduced compound term's head already appears in `g`
      and does NOT nest inside its own arguments (allows `matDet (R.rho g * R.rho h)`, forbids `f (f x)`).
    - `inGen >= 2`: forbidden for term creation. -/
private def allowsTermCreation (env : Environment) (g : EGraph) (concl : Expr) (inGen : Nat) : Bool :=
  if !conclHasNewTermArg g concl then true
  else if inGen == 0 then true
  else if inGen >= 2 then false
  else
    concl.getAppArgs.all fun arg =>
      if !g.hasNewCompoundTerm arg then true
      else
        match exprHeadKey? env arg with
        | none => false
        | some hk =>
          let alreadyInGraph := g.nodes.any fun n => exprHeadKey? env n == some hk
          let selfNested := arg.getAppArgs.any fun sub => exprContainsHeadKey env hk sub
          alreadyInGraph && !selfNested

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
      if !allowsTermCreation env curSt.egraph ty inGen then return curSt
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
    let calls := collectMVarCalls patRoot #[]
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

/-- Fire ONE Horn arrow `(fn : fnType)` against the current `SatState` (confluently, ZERO Peano `whnf`!).
    Matches non-arithmetic Prop premises FIRST so variables bind cleanly, then checks arithmetic
    premises against BOTH `factByHead` AND Nelson–Oppen `Poly`! -/
private def fireHornArrow (fn fnType : Expr) (st : SatState) (maxFires : Nat := 8) : MetaM SatState := do
  if st.derivedFalse?.isSome || st.facts.size >= 96 then return st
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
    -- Separate Prop premises into non-arithmetic (matched FIRST!) and arithmetic (matched SECOND + Nelson-Oppen Poly!)
    let mut nonArithPrems : Array MVarId := #[]
    let mut arithPrems : Array MVarId := #[]
    let mut nonPropIds : Array (MVarId × BinderInfo) := #[]
    for i in [:mvars.size] do
      let mId := mvars[i]!.mvarId!
      let mTy ← instantiateMVars (← mId.getType)
      if ← isProp mTy then
        if isArithRel mTy then
          arithPrems := arithPrems.push mId
        else
          nonArithPrems := nonArithPrems.push mId
      else
        nonPropIds := nonPropIds.push (mId, binderInfos[i]!)
    let orderedPrems := nonArithPrems ++ arithPrems
    if orderedPrems.isEmpty || orderedPrems.size > 5 then
      restoreState s0; return st
    -- Quick O(1) feasibility check: every non-arith premise head MUST already exist in `st.factHeads`!
    let mut feasible := true
    for mId in nonArithPrems do
      let mTy ← instantiateMVars (← mId.getType)
      if let some k := propHeadKey? env mTy then
        if !st.factHeads.contains k then
          feasible := false; break
      else
        -- Higher-order or bare-variable premise (handled in Stage 3 if needed)
        feasible := false; break
    if !feasible then
      restoreState s0; return st

    let rec matchLoop (idx : Nat) (acc : Array (Expr × Expr × Nat)) :
        MetaM (Array (Expr × Expr × Nat)) := do
      if acc.size >= maxFires then return acc
      if idx >= orderedPrems.size then
        -- Fill instances and up to 1 remaining ground non-Prop binder from `gen = 0` nodes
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
        let emitCurrent (curAcc : Array (Expr × Expr × Nat)) : MetaM (Array (Expr × Expr × Nat)) := do
          let derivedConcl ← instantiateMVars concl
          if derivedConcl.hasMVar || st.seenTy.contains derivedConcl then return curAcc
          let inGen ← maxArgGen st.egraph mvars binderInfos
          let hasNew := conclHasNewTermArg st.egraph derivedConcl
          -- HARD TERMINATION INVARIANT: non-self-nesting finite generation bound!
          if !allowsTermCreation env st.egraph derivedConcl inGen then return curAcc
          let conclGen := st.egraph.termGen derivedConcl
          let outGen := max (if hasNew then inGen + 1 else inGen) conclGen
          let derivedPf ← instantiateMVars (mkAppN fn mvars)
          if derivedPf.hasMVar then return curAcc
          return curAcc.push (derivedPf, derivedConcl, outGen)
        let rec fillRem (rIdx : Nat) (curAcc : Array (Expr × Expr × Nat)) :
            MetaM (Array (Expr × Expr × Nat)) := do
          if curAcc.size >= maxFires then return curAcc
          if rIdx >= remScalars.size then
            return ← emitCurrent curAcc
          let rId := remScalars[rIdx]!
          if ← rId.isAssigned then
            return ← fillRem (rIdx + 1) curAcc
          let rTy ← instantiateMVars (← rId.getType)
          let cands ← st.egraph.nodesOfType rTy 0
          let mut nextAcc := curAcc
          for c in cands do
            if nextAcc.size >= maxFires then break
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
          if curAcc.size >= maxFires then break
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
      -- 2. Nelson-Oppen Theory Propagation: if premise is ALREADY ground & arithmetic, ask `Poly` / `EGraph`!
      if curAcc.size < maxFires && !mvTy.hasMVar && isArithRel mvTy then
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
      return curAcc

    derived ← matchLoop 0 #[]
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
def saturate (mvarId : MVarId) (target : Expr) (maxRounds : Nat := 4) : MetaM (Bool × SatState) := do
  let env ← getEnv
  let lctx ← getLCtx
  let mut st : SatState := {}
  -- 1. Intern `target` (plus constructor-reduced form e.g. `entryArch ⟨...⟩`) and all `lctx` expressions at `gen = 0`
  st := { st with egraph := ← internSafeSubterms st.egraph target 0 2 }
  let targetRed ← reduceCtorApps target
  if targetRed != target then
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
  for (_, spTy) in structProps do
    availStructs := collectStructNamesInExpr env spTy availStructs
  st := { st with structProps := structProps, availStructs := availStructs }
  -- Initial E-Graph congruence closure rebuild (always run once to propagate 0-ary `def` aliases!)
  let g1 ← st.egraph.rebuildPEq
  let g2 := g1.rebuildQEq
  st := { st with egraph := g2, egraphDirty := false }
  -- Fast exit before running saturation rounds!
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
      let maxGen := if round == 1 then 0 else 2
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
        st ← fireHornArrow la laTy st 8
        if st.derivedFalse?.isSome then break
    if st.derivedFalse?.isNone then
      let derivedSnap := st.derivedArrows
      for (da, daTy) in derivedSnap do
        st ← fireHornArrow da daTy st 8
        if st.derivedFalse?.isSome then break
    if st.derivedFalse?.isNone then
      for (sp, spTy) in st.structProps do
        let spW ← safeWhnfProp spTy
        if spW.isForall || spW.isAppOfArity ``ToN.PNot 1 then
          st ← fireHornArrow sp spW st 8
          if st.derivedFalse?.isSome then break
    if st.derivedFalse?.isNone then
      let hornRules := ruleIdx.forHornFacts st.factHeads st.availStructs
      for idx in [:hornRules.size] do
        if st.facts.size >= 96 || st.derivedFalse?.isSome then break
        let entry := hornRules[hornRules.size - 1 - idx]!
        try
          let fn ← mkConstWithFreshMVarLevels entry.declName
          let fnType ← inferType fn
          st ← fireHornArrow fn fnType st 6
        catch _ => pure ()

    -- Phase C: Rebuild Proof-Carrying E-Graph & Check Nelson-Oppen Closure
    let hadMerge := st.egraphDirty
    if st.egraphDirty || st.egraph.size > prevNodes then
      let g1 ← st.egraph.rebuildPEq
      let g2 := g1.rebuildQEq
      st := { st with egraph := g2, egraphDirty := false }
    if ← tryCloseFromSatState mvarId target st then
      satStatsRef.set (st.egraph.size, st.facts.size, round)
      return (true, st)
    st := { st with polyDirty := false }

    -- Fixed-Point Termination Check!
    if st.facts.size == prevFacts && st.egraph.size == prevNodes && !hadMerge && processedNodes >= st.egraph.size then
      break

  satStatsRef.set (st.egraph.size, st.facts.size, st.rounds)
  return (false, st)

end ToN.Engine
