prelude
import ToN.Kernel.Library.Poly
import Lean.Elab.Command

/-!
# Theory of N (`ToN`) — Kernel Engine Core (`ToN/Kernel/Library/Engine/Core.lean`)

Foundational primitives of the Equilibrium Engine:
  - Persistent `@[ton]` category motion rule registry (`tonRulesExt`) & `kernelLawRules`
  - Fast-fail interaction step budget (`engineBudgetRef`, `resetEngineBudget`)
  - Constructor-app reduction (`reduceCtorApps`) & non-destructive `PAnd`/`PExists` unpacking (`unpackContext`)
  - Context closing (`tryClosePTrue`, `tryClosePEqRefl`, `tryCloseFromContext`)
  - Conclusion-head filtered deferred rule matching (`tryMatchRuleDeferred`, `finalizeRuleApp`)
-/

namespace ToN.Engine

open Lean Elab Command Meta

/-- Canonical head key for an expression, unifying structure projection functions
    (`BracketReal.lo`) and raw `.proj` expressions (`r.0`) under one O(1) key. -/
def exprHeadKey? (env : Environment) (e : Expr) : Option Name :=
  match e.getAppFn with
  | .const n _ =>
    match env.getProjectionFnInfo? n with
    | some pinfo =>
      match env.find? pinfo.ctorName with
      | some (.ctorInfo ci) => some (Name.mkNum ci.induct pinfo.i)
      | _ => some n
    | none => some n
  | .proj s i _ => some (Name.mkNum s i)
  | _ => none

/-- Canonical head key for a `Prop` (handling projections AND quantified `∀`-propositions). -/
private partial def getForallBodyCore : Expr → Expr
  | .forallE _ _ b _ => getForallBodyCore b
  | e => e

def propHeadKey? (env : Environment) (e : Expr) : Option Name :=
  match e with
  | .forallE _ _ b _ =>
    match exprHeadKey? env (getForallBodyCore b) with
    | some k => some (Name.mkStr k "forall")
    | none => none
  | _ => exprHeadKey? env e

/-- Hard Opacity Wall: structural/reducible definitional equality ONLY.
    Unfolds `abbrev`s and struct projections, NEVER unfolds `def`s like `qLt`/`qLe`/`qEq`/`qMul`/`midpointAboveHalf`
    into exponential unary Peano `N` trees! -/
def reducibleDefEq (a b : Expr) : MetaM Bool :=
  withTransparency .reducible (isDefEq a b)

/-- Indexed metadata for a registered `@[ton]` / `rule` arrow, computed ONCE at registration. -/
structure RuleEntry where
  declName    : Name
  conclHeads  : Array Name
  isPeq       : Bool
  isHarvest   : Bool
  harvHeads   : Array Name
  hornPrems   : Array Name  -- canonical `propHeadKey?` of ALL Prop premises (incl. `X` if concl is `PNot X`)
  isHorn      : Bool        -- true iff 1 <= hornPrems.size <= 5 and all Prop premises have concrete keys
  reqStructs  : Array Name
  deriving Inhabited

/-- Directed-graph head-indexed rule table (O(1) lookup by conclusion head, harvest head, or Horn premise heads). -/
structure RuleIndex where
  all         : Array Name := #[]
  byConcl     : Std.HashMap Name (Array Name) := {}
  wildConcl   : Array Name := #[]
  byHarv      : Std.HashMap Name (Array RuleEntry) := {}
  wildHarv    : Array RuleEntry := #[]
  byHornPrem  : Std.HashMap Name (Array RuleEntry) := {}
  peqRules    : Array Name := #[]
  deriving Inhabited

private def isArithHeadKey (k : Name) : Bool :=
  k == ``ToN.qEq || k == ``ToN.qLe || k == ``ToN.qLt || k == ``ToN.qNonneg || k == ``ToN.qPos ||
  k == ``ToN.posEq || k == ``ToN.posLe || k == ``ToN.nLe || k == ``ToN.nLt || k == ``ToN.PEq

private def RuleIndex.insert (idx : RuleIndex) (entry : RuleEntry) : RuleIndex := Id.run do
  let mut idx := { idx with all := idx.all.push entry.declName }
  if entry.conclHeads.isEmpty then
    idx := { idx with wildConcl := idx.wildConcl.push entry.declName }
  else
    let mut bc := idx.byConcl
    for h in entry.conclHeads do
      bc := bc.insert h ((bc.getD h #[]).push entry.declName)
    idx := { idx with byConcl := bc }
  if entry.isPeq then
    idx := { idx with peqRules := idx.peqRules.push entry.declName }
  if entry.isHarvest then
    if entry.harvHeads.isEmpty then
      idx := { idx with wildHarv := idx.wildHarv.push entry }
    else
      let mut bh := idx.byHarv
      for h in entry.harvHeads do
        bh := bh.insert h ((bh.getD h #[]).push entry)
      idx := { idx with byHarv := bh }
  if entry.isHorn && !entry.hornPrems.isEmpty then
    -- Index under the first non-arithmetic premise head when available so Nelson-Oppen
    -- arithmetic propagation is never blocked by a missing syntactic `qLt`/`qLe` key!
    let idxKey := (entry.hornPrems.find? (fun k => !isArithHeadKey k)).getD entry.hornPrems[0]!
    let bh := idx.byHornPrem.insert idxKey ((idx.byHornPrem.getD idxKey #[]).push entry)
    idx := { idx with byHornPrem := bh }
  return idx

private def isTrackedStruct (env : Environment) (c : Name) : Bool :=
  isStructure env c && c != ``ToN.Q && c != ``ToN.Z && c != ``ToN.PosQ &&
  c != ``ToN.CQ && c != ``ToN.HQ && c != ``ToN.PAnd && c != ``ToN.PExists && c != ``Prod

private def isAbbrevConst (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.defnInfo info) =>
    match info.hints with
    | .abbrev => true
    | _ => false
  | _ => false

private partial def collectEndpointHeads (env : Environment) (e : Expr) (acc : Array Name) : Array Name :=
  let acc1 :=
    match exprHeadKey? env e with
    | some k =>
      if k != ``ToN.qAdd && k != ``ToN.qSub && k != ``ToN.qMul && k != ``ToN.qNeg &&
         k != ``ToN.qZero && k != ``ToN.qOne && k != ``ToN.nAdd && k != ``ToN.nMul &&
         k != ``ToN.posMul && k != ``ToN.posAdd && k != ``ToN.posInv && k != ``ToN.posDiv &&
         k != ``ToN.qOfPos && k != ``ToN.qInvPos && k != ``ToN.qOfN &&
         k != ``HAdd.hAdd && k != ``HSub.hSub && k != ``HMul.hMul && k != ``HDiv.hDiv &&
         !acc.contains k then
        acc.push k
      else acc
    | none => acc
  match e with
  | .app _ _ => e.getAppArgs.foldl (fun a arg => collectEndpointHeads env arg a) acc1
  | .proj _ _ s => collectEndpointHeads env s acc1
  | _ => acc1

private def isPropDomQuick (env : Environment) (dom : Expr) : Bool :=
  let rec retSort : Expr → Bool
    | .forallE _ _ b _ => retSort b
    | .sort .zero => true
    | _ => false
  match dom.getAppFn.constName? with
  | some c =>
    c == ``ToN.qEq || c == ``ToN.qLe || c == ``ToN.qLt || c == ``ToN.qNonneg || c == ``ToN.qPos ||
    c == ``ToN.posEq || c == ``ToN.posLe || c == ``ToN.nLe || c == ``ToN.nLt || c == ``ToN.PEq ||
    c == ``ToN.PAnd || c == ``ToN.POr || c == ``ToN.PNot || c == ``ToN.PExists || c == ``ToN.PFalse ||
    c == ``ToN.Equilibrium || c == ``ToN.Flow || c == ``ToN.StrictFlow || c == ``ToN.HeightLe ||
    match env.find? c with
    | some ci => retSort ci.type
    | none => false
  | none =>
    match dom.getAppFn with
    | .proj s i _ =>
      let fields := getStructureFields env s
      if h : i < fields.size then
        match getProjFnForField? env s fields[i] with
        | some fn =>
          match env.find? fn with
          | some ci => retSort ci.type
          | none => false
        | none => false
      else false
    | _ =>
      match dom with
      | .forallE _ _ _ _ => true
      | _ => false

private def buildRuleEntry (env : Environment) (declName : Name) : RuleEntry := Id.run do
  let some ci := env.find? declName | return ⟨declName, #[], false, false, #[], #[], false, #[]⟩
  let mut ty := ci.type
  let mut reqStructs : Array Name := #[]
  let mut propPremKeys : Array (Option Name) := #[]
  while ty.isForall do
    let .forallE _ dom body _ := ty | break
    if let some c := dom.getAppFn.constName? then
      if isTrackedStruct env c && !reqStructs.contains c then
        reqStructs := reqStructs.push c
    if isPropDomQuick env dom then
      propPremKeys := propPremKeys.push (propHeadKey? env dom)
    ty := body
  let hasPropBinder := !propPremKeys.isEmpty
  let mut conclHeads : Array Name := #[]
  let mut isPeq := false
  let mut isHarvest := false
  let mut harvHeads : Array Name := #[]
  let mut extraNotKey? : Option (Option Name) := none
  if let some cName := ty.getAppFn.constName? then
    if isAbbrevConst env cName then
      conclHeads := #[]
    else if cName == ``ToN.PNot then
      conclHeads := #[``ToN.PNot, ``ToN.PFalse]
      if ty.isAppOfArity ``ToN.PNot 1 then
        extraNotKey? := some (propHeadKey? env ty.appArg!)
    else if cName == ``ToN.PFalse then
      conclHeads := #[``ToN.PFalse]
    else if cName == ``ToN.Apart || cName == ``ToN.NoFlow || cName == ``ToN.NoOppFlow then
      conclHeads := #[cName, ``ToN.PNot, ``ToN.PFalse]
    else if cName == ``ToN.Equilibrium then
      conclHeads := #[``ToN.Equilibrium, ``ToN.qEq, ``ToN.posEq, ``ToN.PEq]
      isPeq := true
      isHarvest := true
      let args := ty.getAppArgs
      if args.size == 4 then
        harvHeads := collectEndpointHeads env args[2]! (collectEndpointHeads env args[3]! #[])
    else if cName == ``ToN.Flow || cName == ``ToN.OppFlow then
      conclHeads := #[cName, ``ToN.Flow, ``ToN.qLe, ``ToN.posLe, ``ToN.nLe]
      if !hasPropBinder then
        isHarvest := true
        let args := ty.getAppArgs
        if args.size == 4 then
          harvHeads := collectEndpointHeads env args[2]! (collectEndpointHeads env args[3]! #[])
    else if cName == ``ToN.StrictFlow || cName == ``ToN.StrictOppFlow then
      conclHeads := #[cName, ``ToN.StrictFlow, ``ToN.qLt, ``ToN.nLt]
    else
      let key := (exprHeadKey? env ty).getD cName
      conclHeads := if key == cName then #[cName] else #[cName, key]
      if cName == ``ToN.PEq then
        isPeq := true
        isHarvest := true
        let args := ty.getAppArgs
        if args.size == 3 then
          harvHeads := collectEndpointHeads env args[1]! (collectEndpointHeads env args[2]! #[])
      else if cName == ``ToN.qEq || cName == ``ToN.posEq then
        isHarvest := true
        let args := ty.getAppArgs
        if args.size == 2 then
          harvHeads := collectEndpointHeads env args[0]! (collectEndpointHeads env args[1]! #[])
      else if !hasPropBinder && (cName == ``ToN.qLe || cName == ``ToN.posLe) then
        isHarvest := true
        let args := ty.getAppArgs
        if args.size == 2 then
          harvHeads := collectEndpointHeads env args[0]! (collectEndpointHeads env args[1]! #[])
  -- Horn arrow indexing for confluent forward saturation:
  -- collect ALL concrete Prop premise head keys (including peeled `PNot X`).
  let mut allKeys := propPremKeys
  if let some nk := extraNotKey? then
    allKeys := allKeys.push nk
  let mut hornPrems : Array Name := #[]
  let mut allConcrete := !allKeys.isEmpty && allKeys.size <= 5
  for k? in allKeys do
    match k? with
    | some k =>
      if !hornPrems.contains k then hornPrems := hornPrems.push k
    | none => allConcrete := false
  -- Skip trivial reflexivity/symmetry rules from forward saturation (E-Graph owns symmetry/transitivity!)
  let isRedundantEqRule :=
    declName == `ToN.modEq_symm || declName == `ToN.modEq_trans ||
    declName == `ToN.realEq_symm || declName == `ToN.complexEq_symm ||
    declName == `ToN.real_bracket_narrow
  let isHorn := allConcrete && !hornPrems.isEmpty && !isRedundantEqRule
  return ⟨declName, conclHeads, isPeq, isHarvest, harvHeads, hornPrems, isHorn, reqStructs⟩

/-- Persistent head-indexed graph of category motion rules (`@[ton]` / `rule`). -/
initialize tonRulesExt : SimplePersistentEnvExtension RuleEntry RuleIndex ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun idx e => idx.insert e
    addImportedFn := fun arrs =>
      arrs.foldl (fun idx a => a.foldl (fun acc e => acc.insert e) idx) {}
  }

def registerTonRule (declName : Name) : CoreM Unit := do
  let env ← getEnv
  let entry := buildRuleEntry env declName
  modifyEnv fun env => tonRulesExt.addEntry env entry

initialize registerBuiltinAttribute {
  name := `ton
  descr := "Register a Theory of N category motion rule in the global Equilibrium Engine"
  add := fun declName _ _ => registerTonRule declName
}

/-- O(1) lookup of `@[ton]` rules whose conclusion head can match `target`. -/
def RuleIndex.forTarget (idx : RuleIndex) (target : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  match exprHeadKey? env target with
  | none => return idx.all
  | some tKey =>
    if let some cName := target.getAppFn.constName? then
      if ← isReducible cName then return idx.all
    let bucket := idx.byConcl.getD tKey #[]
    if idx.wildConcl.isEmpty then return bucket
    return idx.wildConcl ++ bucket

/-- O(1) lookup of harvest-eligible `@[ton]` rules matching active subterm heads & available structures. -/
def RuleIndex.forHarvest (idx : RuleIndex) (subHeads : NameSet) (availStructs : NameSet) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let pushEntry (e : RuleEntry) (s : NameSet) (arr : Array Name) : NameSet × Array Name :=
    if s.contains e.declName then (s, arr)
    else if e.reqStructs.all availStructs.contains then
      (s.insert e.declName, arr.push e.declName)
    else (s, arr)
  for h in subHeads do
    for e in idx.byHarv.getD h #[] do
      let (s', a') := pushEntry e seen out
      seen := s'; out := a'
  for e in idx.wildHarv do
    let (s', a') := pushEntry e seen out
    seen := s'; out := a'
  return out

/-- O(1) lookup of `@[ton]` Horn arrows whose non-arithmetic Prop-premise heads ALL currently exist
    in `factHeads` (or all premise heads if purely arithmetic) and whose required structures exist in `availStructs`. -/
def RuleIndex.forHornFacts (idx : RuleIndex) (factHeads : NameSet) (availStructs : NameSet) :
    Array RuleEntry := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array RuleEntry := #[]
  for h in factHeads do
    for e in idx.byHornPrem.getD h #[] do
      if !seen.contains e.declName then
        if e.reqStructs.all availStructs.contains then
          let hasNonArith := e.hornPrems.any (fun k => !isArithHeadKey k)
          let premsReady :=
            if hasNonArith then e.hornPrems.all (fun k => isArithHeadKey k || factHeads.contains k)
            else e.hornPrems.all factHeads.contains
          if premsReady then
            seen := seen.insert e.declName
            out := out.push e
  return out

/-- Fast-fail interaction step budget (`(used, limit, firstStalledGoalPretty)`).
    Genuine laws resolve in a handful of interactions; hitting the budget halts
    backtracking immediately and surfaces a diagnostic pointing to the stalled subgoal. -/
initialize engineBudgetRef : IO.Ref (Nat × Nat × Option String) ← IO.mkRef (0, 600, none)

/-- Snapshot of the last Saturation fixed point (`(egraphNodes, factsDerived, rounds)`). -/
initialize satStatsRef : IO.Ref (Nat × Nat × Nat) ← IO.mkRef (0, 0, 0)

def resetEngineBudget (limit : Nat := 600) : IO Unit := do
  engineBudgetRef.set (0, limit, none)
  satStatsRef.set (0, 0, 0)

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

/-- Safely unfold ONLY `abbrev`s and 1-step logic `Prop` wrappers (`realLt`, `NonvanishingRightOfHalf`,
    `HasZetaScaleWitness`, etc.) — NEVER calling default `whnf` on `qLt`/`qLe`/`qEq`/Peano `N`! -/
def safeWhnfProp (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.isForall then return e
  if isUnfoldableWrapper e then return ← peelLawWrapper e
  let eR ← withTransparency .reducible (whnf e)
  if eR.isForall || eR.isAppOfArity ``ToN.PAnd 2 || eR.isAppOfArity ``ToN.PExists 2 ||
     eR.isAppOfArity ``ToN.PNot 1 then
    return eR
  if isUnpackableLogicDef eR then
    if let some eU ← unfoldDefinition? eR then
      return ← withTransparency .reducible (whnf eU)
  return eR

/-- True iff `e` contains arithmetic operator/relation constants that could explode under default `isDefEq`. -/
def hasOpaqueArithConst (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isConstOf ``ToN.qAdd || sub.isConstOf ``ToN.qSub || sub.isConstOf ``ToN.qMul ||
    sub.isConstOf ``ToN.qNeg || sub.isConstOf ``ToN.qLt || sub.isConstOf ``ToN.qLe ||
    sub.isConstOf ``ToN.qEq || sub.isConstOf ``ToN.qDivPos || sub.isConstOf ``ToN.qSq ||
    sub.isConstOf ``ToN.posMul || sub.isConstOf ``ToN.posAdd || sub.isConstOf ``ToN.posPow).isSome

/-- True iff `e` uses typeclass notation (`+`, `-`, `*`, `/`, `≤`, `=`, `Governed`) needing `.instances`. -/
def hasTypeclassNotation (e : Expr) : Bool :=
  (e.find? fun sub =>
    sub.isConstOf ``HAdd.hAdd || sub.isConstOf ``HSub.hSub || sub.isConstOf ``HMul.hMul ||
    sub.isConstOf ``HDiv.hDiv || sub.isConstOf ``Neg.neg || sub.isConstOf ``ToN.Governed.phi ||
    sub.isConstOf ``ToN.Equilibrium || sub.isConstOf ``ToN.Flow || sub.isConstOf ``ToN.StrictFlow ||
    sub.isConstOf ``ToN.OppFlow || sub.isConstOf ``ToN.StrictOppFlow ||
    sub.isConstOf ``ToN.Apart || sub.isConstOf ``ToN.NoFlow || sub.isConstOf ``ToN.NoOppFlow).isSome

/-- Opacity-safe definitional equality: `.reducible` first (zero Peano unfolding!),
    allowing `.instances` ONLY when typeclass notation (`+`, `*`, `≤`, `=`) is present. -/
def safeDefEq (a b : Expr) : MetaM Bool := do
  if ← reducibleDefEq a b then return true
  if hasTypeclassNotation a || hasTypeclassNotation b then
    return ← withTransparency .instances (isDefEq a b)
  return false

def sameHeadQuickM (a b : Expr) : MetaM Bool := do
  let aW ← withTransparency .reducible (whnf a)
  let bW ← withTransparency .reducible (whnf b)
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

def isDecAppWithFVar (env : Environment) (e : Expr) : Bool :=
  e.hasFVar && (e.isAppOf ``ToN.qLeDec || e.isAppOf ``ToN.nLeDec || e.isAppOf ``ToN.posLeDec ||
    exprMayContainConst env ``ToN.nLeDec 2 e || exprMayContainConst env ``ToN.qLeDec 2 e ||
    exprMayContainConst env ``ToN.posLeDec 2 e)

def safePEqDefEq (a b : Expr) : MetaM Bool := do
  let env ← getEnv
  if isDecAppWithFVar env a || isDecAppWithFVar env b then
    return false
  if ← safeDefEq a b then return true
  if hasOpaqueArithConst a || hasOpaqueArithConst b then
    return false
  isDefEq a b

def tryClosePEqRefl (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  if target.isAppOfArity ``ToN.PEq 3 then
    let args := target.getAppArgs
    let u ← getLevel args[0]!
    if args[1]! == args[2]! then
      mvarId.assign (mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!)
      return true
    if ← safeDefEq args[1]! args[2]! then
      mvarId.assign (mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!)
      return true
    let env ← getEnv
    if isDecAppWithFVar env args[1]! || isDecAppWithFVar env args[2]! ||
       hasOpaqueArithConst args[1]! || hasOpaqueArithConst args[2]! then
      return false
    if ← isDefEq args[1]! args[2]! then
      mvarId.assign (mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!)
      return true
  return false

def tryClosePTrue (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  if target.isConstOf ``ToN.PTrue then
    mvarId.assign (mkConst ``ToN.PTrue.intro)
    return true
  return false

def tryCloseFromContext (mvarId : MVarId) (target : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  let targetP ← if isUnfoldableWrapper target then peelLawWrapper target else pure target
  let hasTargetP := targetP != target
  let isPEqTarget := target.isAppOfArity ``ToN.PEq 3
  let matchTy (t : Expr) : MetaM Bool := do
    if ← safeDefEq t target then return true
    if hasTargetP then
      if ← safeDefEq t targetP then return true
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
    let mut matched ← safeDefEq ltype mvType
    if !matched && isUnpackableLogicDef ltype then
      if let some ltypeU ← unfoldDefinition? ltype then
        matched ← safeDefEq ltypeU mvType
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

private partial def getForallBody : Expr → Expr
  | .forallE _ _ b _ => getForallBody b
  | e => e

private def conclCouldMatchTarget (fnType target : Expr) : MetaM Bool := do
  let tFn := target.getAppFn
  match tFn.constName? with
  | none => return true
  | some tName =>
    if ← isReducible tName then return true
    else
      let concl0 := getForallBody fnType
      let isPNot := concl0.isAppOfArity ``ToN.PNot 1
      match concl0.getAppFn.constName? with
      | none => return true
      | some cName =>
        if cName == tName || (isPNot && tName == ``ToN.PFalse) then return true
        isReducible cName

def tryMatchRuleDeferred (target : Expr) (fnType : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) (extraFirst : Bool := false) (skipArith : Bool := false)
    (maxPFalseSubgoals : Nat := 10) (maxUnassignedOverride? : Option Nat := none) :
    MetaM (Option (Array Expr × Array BinderInfo × Array MVarId)) := do
  if !(← conclCouldMatchTarget fnType target) then return none
  let (mvars0, binderInfos0, concl0) ← forallMetaTelescope fnType
  let (mvars, binderInfos, concl) ←
    if concl0.isAppOfArity ``ToN.PNot 1 then
      let mP ← mkFreshExprSyntheticOpaqueMVar concl0.appArg!
      pure (mvars0.push mP, binderInfos0.push .default, mkConst ``ToN.PFalse)
    else
      pure (mvars0, binderInfos0, concl0)
  if !(← safeDefEq concl target) then return none
  for i in [:mvars.size] do
    if binderInfos[i]! == .instImplicit then
      let mv := mvars[i]!
      if !(← mv.mvarId!.isAssigned) then
        match ← trySynthInstance (← instantiateMVars (← mv.mvarId!.getType)) with
        | .some inst => mv.mvarId!.assign inst
        | _ => pure ()
  let mut propPremises : Array MVarId := #[]
  if concl0.isAppOfArity ``ToN.PNot 1 then
    let mPId := mvars.back!.mvarId!
    if !(← mPId.isAssigned) then
      propPremises := propPremises.push mPId
  for i in [:mvars0.size] do
    let mId := mvars0[i]!.mvarId!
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
  let maxUnassigned := match maxUnassignedOverride? with
    | some n => n
    | none => if target.isConstOf ``ToN.PFalse && !skipArith then 3 else 1
  if unassignedScalars > maxUnassigned || (unassignedScalars > 0 && target.hasMVar) then
    return none
  if target.isConstOf ``ToN.PFalse && subgoals.size > maxPFalseSubgoals then
    return none
  return some (mvars, binderInfos, subgoals)

def finalizeRuleApp (mvarId : MVarId) (fn : Expr) (mvars : Array Expr)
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

/-- Unpack any `PAnd` or `PExists` directly via `pAnd_left`/`pAnd_right` and `PExists.rec`,
    KEEPING the original packed hypothesis in context so downstream rules expecting it match in 1 step! -/
partial def unpackContext (mvarId : MVarId) (seen : Array FVarId := #[]) :
    MetaM (MVarId × Array FVarId) :=
  mvarId.withContext do
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail || seen.contains ldecl.fvarId then continue
      let t ← instantiateMVars ldecl.type
      let tW ←
        if t.isAppOfArity ``ToN.PAnd 2 || t.isAppOfArity ``ToN.PExists 2 then pure t
        else if isUnpackableLogicDef t && (← isProp t) then safeWhnfProp t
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
          return ← unpackContext m2 (seen.push ldecl.fvarId)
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
          return ← unpackContext m2 (seen.push ldecl.fvarId)
        catch _ => restoreState s
    return (mvarId, seen)

end ToN.Engine
