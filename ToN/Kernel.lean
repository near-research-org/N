prelude
import ToN.Kernel.Primes
import ToN.Kernel.Time
import ToN.Kernel.Category
import Lean.Elab.Command

/-!
# Theory of N (`ToN`) — The Unified Kernel (`ToN/Kernel.lean`)

Unifies the three pure-math pillars of Theory of N and provides the **domain-agnostic
Equilibrium Engine** (`@[ton]`, `claim`, `rule`):

  1. **`ToN.Kernel.Primes` (Matter / Atoms):**
     4D Hurwitz Quaternions (`HQ`), Euler's 4-Square Identity, Wilson Action, 24-cell
     half-integer unit `h = ½(1 + i + j + k)`, Hurwitz primes at `p = 3` (`α₁..₄`) and
     `p = 5` (`β₁..₆`), non-commutativity (`α₁ * β₁ ≠ β₁ * α₁`), and `PrimeWave`.

  2. **`ToN.Kernel.Time` (Time Equidynamics):**
     `dt² = 0` dual calculus (`DualQ`, `DualHQ`), unitary spin precession & the **Compass of
     Time** (`Ω · V = -⟨Ω, V⟩ + ½[Ω, V]`), Squeeze-to-0 (`BracketLimit`), `EquiCalculus ⇒
     LogSystem`, Proof by Entropy, Exact Erasure Conservation, Spin Modular Clock & Continuous
     Log-Sobolev, and Spin-Ball Alignment.

  3. **`ToN.Kernel.Category` (Force / Exchange):**
     `EquiCat`, Categorical Arrow of Time (`iso ⇒ Erased = 0`, `Erased > 0 ⇒ no inverse`),
     `EquiFunctor`, continuous `SU(2)` Dagger Category & `dt² = 0` Tangent Functor Chain Rule,
     arbitrary-length Loop Gauge Invariance (`GaugePath`), Hurwitz-prime Hecke channels
     (`T₃`, `T₅`), 2D Monoidal Web (`interchange_law`) + Coupled 2-Agent Bilateral Trade,
     and the Adelic Prime-Place Wallet (`ℍ(𝔸)`, Product Formula, `WalletSystem`, `HeightLe`).

  4. **The Equilibrium Engine (`@[ton]`, `claim`, `rule`):**
     Domain-agnostic, globally extensible across `.olean` imports. Standard library categories
     (`Equidynamics`, `Naturals`, `Addition`, `RiemannHypothesis`, ...) register their own
     Flow / Equilibrium / Obstruction rules via `@[ton]` or `rule`. Every `claim` compiles
     with **zero manual proof body** to a real kernel-checked proof with `#print axioms = []`.
-/

namespace ToN

-- ============================================================================
-- 1. Core Concept Aliases
-- ============================================================================

abbrev Spin := SpinState
abbrev Exchange := EquiCat
abbrev Wallet := WalletSystem

-- ============================================================================
-- 2. Pillar 1 × Pillar 2 × Pillar 3: The 24-Cell Hurwitz Spin Frame
-- ============================================================================

/-- The canonical 24-cell Hurwitz half-spin `h = ½(1 + i + j + k)` as an `SU(2)` Dagger morphism. -/
def hurwitzFrame : SpinFrame :=
  ⟨hurwitzHalf, hurwitz_half_spin_is_unit⟩

/-- The 24-cell Hurwitz frame cyclically permutes the three spatial spin axes `i → j → k → i`. -/
theorem hurwitz_frame_cycles_axes :
    PAnd (hEq (spinFrame_act hurwitzFrame hI) hJ)
         (PAnd (hEq (spinFrame_act hurwitzFrame hJ) hK)
               (hEq (spinFrame_act hurwitzFrame hK) hI)) :=
  PAnd.intro hurwitz_cycles_i_to_j
    (PAnd.intro hurwitz_cycles_j_to_k hurwitz_cycles_k_to_i)

/-- Applying the 24-cell Hurwitz frame in `spinExchCat` is lossless (`Erased = 0`). -/
theorem hurwitz_frame_zero_erasure (L : LogSystem) (s : SpinState) :
    qEq (catErased (spinExchCat L) (A := OneObj.star) (B := OneObj.star)
          (spinRotMorph L hurwitzFrame) s) qZero :=
  qAdd_neg_self (spinNegentropy L s)

/-- The 24-cell Hurwitz frame transforms the modular time clock covariantly. -/
theorem hurwitz_frame_preserves_spin_clock (L : LogSystem) (s : SpinState) :
    hEq (modularGenerator L (rotateSpinState hurwitzFrame.g hurwitzFrame.unit s))
        (spinFrame_act hurwitzFrame (modularGenerator L s)) :=
  su2_gauge_covariance_of_spin_clock L hurwitzFrame.g hurwitzFrame.unit s

-- ============================================================================
-- 3. End-to-End Deduction Purely from `EquiCalculus` (`∫₁ᵘ ds/s` — ZERO assumed `ln`!)
-- ============================================================================

/-- From pure `EquiCalculus` alone, the `p = 3` Hurwitz-prime Hecke channel has NO inverse. -/
theorem equicalculus_hecke3_irreversible (C : EquiCalculus) :
    PNot (PExists fun g : (spinExchCat (logSystem_of_calculus C)).Hom OneObj.star OneObj.star =>
          (x : SpinState) →
            PEq ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star) g
                  ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star)
                    (heckeMorph (logSystem_of_calculus C) hecke3Contraction) x)) x) :=
  hecke3_not_iso_in_spinExch (logSystem_of_calculus C)

/-- From pure `EquiCalculus` alone, the `p = 5` Hurwitz-prime Hecke channel has NO inverse. -/
theorem equicalculus_hecke5_irreversible (C : EquiCalculus) :
    PNot (PExists fun g : (spinExchCat (logSystem_of_calculus C)).Hom OneObj.star OneObj.star =>
          (x : SpinState) →
            PEq ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star) g
                  ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star)
                    (heckeMorph (logSystem_of_calculus C) hecke5Contraction) x)) x) :=
  hecke5_not_iso_in_spinExch (logSystem_of_calculus C)

/-- From pure `EquiCalculus` alone, coupled 2-agent bilateral trade has NO inverse. -/
theorem equicalculus_bilateral_trade_irreversible (C : EquiCalculus) (W : TradeWeight) :
    PNot (PExists fun g : (twoSpinExchCat (logSystem_of_calculus C)).Hom OneObj.star OneObj.star =>
          (x : TwoSpin) →
            PEq ((twoSpinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star) g
                  ((twoSpinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star)
                    (bilateralTradeMorph (logSystem_of_calculus C) W) x)) x) :=
  bilateral_trade_not_iso (logSystem_of_calculus C) W

/-- From pure `EquiCalculus` alone, Hurwitz primes `p = 3` and `p = 5` satisfy Adelic log-norm balance. -/
theorem equicalculus_adelic_prime_balance (C : EquiCalculus) :
    PAnd (qEq (sumLnPos (logSystem_of_calculus C) (.cons posThree (.cons posThird .nil))) qZero)
         (qEq (sumLnPos (logSystem_of_calculus C) (.cons posFive (.cons posFifth .nil))) qZero) :=
  PAnd.intro
    (hurwitz_prime3_adelic_balance (logSystem_of_calculus C))
    (hurwitz_prime5_adelic_balance (logSystem_of_calculus C))

/-- From pure `EquiCalculus` alone, the Global Adelic Spin Wallet satisfies the Log-Sobolev bound. -/
theorem equicalculus_adelic_global_log_sobolev (C : EquiCalculus) (γMin : Q) (hG0 : qNonneg γMin)
    (ws : PList PlaceSpin) (hGamma : AllGammaGe γMin ws) :
    qLe (qAdd (qMul γMin (adelicNegentropy (logSystem_of_calculus C) ws))
              (qMul γMin (qMul qHalf (adelicRadiusSqSum ws))))
        (adelicDissipation (logSystem_of_calculus C) ws) :=
  adelic_wallet_global_log_sobolev (logSystem_of_calculus C) γMin hG0 ws hGamma

-- ============================================================================
-- 4. Unified Kernel Receipt: Matter × Time × Category in One Theorem
-- ============================================================================

theorem ton_kernel_unified (C : EquiCalculus) :
    PAnd (PNot (hEq (hMul alpha1 beta1) (hMul beta1 alpha1)))
    (PAnd ((v : HQ) → IsPureSpin v →
            PAnd (hEq (hecke3 (hecke5 v)) (hScale qFortyFifth v))
                 (hEq (hecke5 (hecke3 v)) (hScale qFortyFifth v)))
    (PAnd (PNot (PExists fun g : (spinExchCat (logSystem_of_calculus C)).Hom OneObj.star OneObj.star =>
                  (x : SpinState) →
                    PEq ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star) g
                          ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star)
                            (heckeMorph (logSystem_of_calculus C) hecke3Contraction) x)) x))
    (PAnd ({x : SpinFrame} → (loop : GaugePath x x) →
            qEq (wilsonAction (pathProdTrans loop)) (wilsonAction (pathProdOrig loop)))
          ((W : WalletSystem) → {c : PosQ} → HeightLe W c (unitFamily W) → posLe posOne c)))) :=
  PAnd.intro hurwitz_primes_do_not_commute
    (PAnd.intro (fun v hv => hecke3_hecke5_commute v hv)
      (PAnd.intro (equicalculus_hecke3_irreversible C)
        (PAnd.intro (fun loop => natural_iso_preserves_wilson_action loop)
          (fun W {_} h => heightLe_nonneg W h))))

-- ============================================================================
-- 5. Domain-Agnostic Equilibrium Engine (`@[ton]`, `claim`, `rule`)
--    - Zero hardcoded stdlib rules: standard library categories wire themselves
--      into the global persistent rule table via `@[ton]` or `rule`.
--    - Every `claim` and `rule` produces a real Lean kernel proof term with
--      ZERO axioms (`#print axioms = []`) and ZERO manual proof body!
-- ============================================================================

namespace Engine

open Lean Elab Command Meta

/-- Persistent global table of category rules (`Flow`, `Equilibrium`, `Obstruction`). -/
initialize tonRulesExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun arr n => arr.push n
    addImportedFn := fun arrs => arrs.foldl (fun acc a => acc ++ a) #[]
  }

/-- Register a theorem/definition as a global Equilibrium Engine rule across `.olean` imports. -/
initialize registerBuiltinAttribute {
  name := `ton
  descr := "Register a Theory of N category rule (Flow / Equilibrium / Obstruction) in the global Equilibrium Engine"
  add := fun declName _ _ => do
    modifyEnv fun env => tonRulesExt.addEntry env declName
}

private def tryClosePEqRefl (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  if target.isAppOfArity ``ToN.PEq 3 then
    let args := target.getAppArgs
    -- Never waste heartbeats trying to reduce symbolic `qLeDec` to a `Bool` literal
    if (args[1]!.isAppOf ``ToN.qLeDec || args[2]!.isAppOf ``ToN.qLeDec) &&
       (args[1]!.hasFVar || args[2]!.hasFVar) then
      return false
    if ← isDefEq args[1]! args[2]! then
      let u ← getLevel args[0]!
      let pf := mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!
      mvarId.assign pf
      return true
  return false

private def tryClosePTrue (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  if target.isConstOf ``ToN.PTrue then
    mvarId.assign (mkConst ``ToN.PTrue.intro)
    return true
  return false

private def tryCloseFromContext (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ltype ← instantiateMVars ldecl.type
    if ← withTransparency .instances (isDefEq ltype target) then
      mvarId.assign ldecl.toExpr
      return true
    if ltype.isConstOf ``ToN.PFalse then
      mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target ldecl.toExpr)
      return true
  return false

/-- Match remaining `Prop` metavariables against local hypotheses (backtracking),
    which resolves intermediate non-`Prop` parameters (e.g. `d`, `h_main`, `detG0`, `y`)
    automatically from hypotheses in scope! -/
private partial def matchPropPremisesFromCtx (propMvars : Array MVarId) (idx : Nat) :
    MetaM (Option (Array MVarId)) := do
  if idx >= propMvars.size then
    return some #[]
  let mId := propMvars[idx]!
  if ← mId.isAssigned then
    return ← matchPropPremisesFromCtx propMvars (idx + 1)
  let mvType ← instantiateMVars (← mId.getType)
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let s ← saveState
    let ltype ← instantiateMVars ldecl.type
    if ← withTransparency .instances (isDefEq ltype mvType) then
      mId.assign ldecl.toExpr
      match ← matchPropPremisesFromCtx propMvars (idx + 1) with
      | some rest => return some rest
      | none => restoreState s
    else
      restoreState s
  match ← matchPropPremisesFromCtx propMvars (idx + 1) with
  | some rest => return some (#[mId] ++ rest)
  | none => return none

/-- Apply a candidate rule expression (`fn : ∀ ..., concl`) to `mvarId`, matching
    `Prop` premises against local hypotheses to pin intermediate variables, and returning
    any remaining unassigned `Prop` subgoals. -/
private def tryMatchRule (mvarId : MVarId) (target : Expr) (fn : Expr) (fnType : Expr) :
    MetaM (Option (Array MVarId)) := do
  let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
  if !(← withTransparency .instances (isDefEq concl target)) then
    return none
  for i in [:mvars.size] do
    if binderInfos[i]! == .instImplicit then
      let mv := mvars[i]!
      if !(← mv.mvarId!.isAssigned) then
        let mvType ← instantiateMVars (← mv.mvarId!.getType)
        match ← trySynthInstance mvType with
        | .some inst => mv.mvarId!.assign inst
        | _ => return none
  let mut propPremises : Array MVarId := #[]
  for mv in mvars do
    let mId := mv.mvarId!
    if !(← mId.isAssigned) then
      let mvType ← instantiateMVars (← mId.getType)
      if ← isProp mvType then
        propPremises := propPremises.push mId
  let some subgoals ← matchPropPremisesFromCtx propPremises 0 | return none
  for i in [:mvars.size] do
    let mId := mvars[i]!.mvarId!
    if !(← mId.isAssigned) then
      let mvType ← instantiateMVars (← mId.getType)
      if binderInfos[i]! == .instImplicit then
        match ← trySynthInstance mvType with
        | .some inst => mId.assign inst
        | _ => return none
      else if !(← isProp mvType) then
        return none
  let pf ← instantiateMVars (mkAppN fn mvars)
  mvarId.assign pf
  return some subgoals

/-- Only unfold thin Kernel Law/logic wrappers in step 8 (never explode symbolic `Q`/`N` algebra). -/
private def isUnfoldableWrapper (e : Expr) : Bool :=
  e.isAppOf ``ToN.PNot || e.isAppOf ``ToN.Equilibrium || e.isAppOf ``ToN.Flow ||
  e.isAppOf ``ToN.OppFlow || e.isAppOf ``ToN.StrictFlow || e.isAppOf ``ToN.StrictOppFlow ||
  e.isAppOf ``ToN.NoFlow || e.isAppOf ``ToN.NoOppFlow || e.isAppOf ``ToN.Apart

/-- Built-in immutable rules of the Law of Time (`ToN/Kernel/Time.lean`).
    No stdlib category can override or tamper with these governing laws. -/
private def kernelLawRules : Array Name := #[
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
  ``ToN.apart_of_noFlow_right
]

/-- Recursive 3-mode Equilibrium Engine (`Flow` / `Equilibrium` / `Obstruction`). -/
partial def solveGoal (depth : Nat) (mvarId : MVarId) : MetaM Bool :=
  mvarId.withContext do
    if depth == 0 then return false
    let target ← instantiateMVars (← mvarId.getType)

    -- 1. Direct local context match / ex falso
    if ← tryCloseFromContext mvarId target then return true

    -- 2. Direct PTrue / PEq.refl (before unfolding)
    if ← tryClosePTrue mvarId target then return true
    if ← tryClosePEqRefl mvarId target then return true

    -- 3. Explicit forall / implication introduction
    if target.isForall then
      let (_, mvarId') ← mvarId.intro1
      return ← solveGoal depth mvarId'

    -- 4. PAnd splitting (fall through to `@[ton]` rules if splitting doesn't close both halves)
    if target.isAppOfArity ``ToN.PAnd 2 then
      let args := target.getAppArgs
      let s ← saveState
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
      if (← solveGoal (depth - 1) m1.mvarId!) && (← solveGoal (depth - 1) m2.mvarId!) then
        let p1 ← instantiateMVars m1
        let p2 ← instantiateMVars m2
        mvarId.assign (mkApp4 (mkConst ``ToN.PAnd.intro) args[0]! args[1]! p1 p2)
        return true
      restoreState s

    -- 5. POr branching with backtracking
    if target.isAppOfArity ``ToN.POr 2 then
      let args := target.getAppArgs
      let s ← saveState
      let m1 ← mkFreshExprSyntheticOpaqueMVar args[0]!
      if ← solveGoal (depth - 1) m1.mvarId! then
        let p1 ← instantiateMVars m1
        mvarId.assign (mkApp3 (mkConst ``ToN.POr.inl) args[0]! args[1]! p1)
        return true
      restoreState s
      let m2 ← mkFreshExprSyntheticOpaqueMVar args[1]!
      if ← solveGoal (depth - 1) m2.mvarId! then
        let p2 ← instantiateMVars m2
        mvarId.assign (mkApp3 (mkConst ``ToN.POr.inr) args[0]! args[1]! p2)
        return true
      restoreState s
      return false

    -- 6. Try registered category motion rules (`@[ton]` newest first) then Kernel Law rules
    let env ← getEnv
    let extRules := tonRulesExt.getState env
    let tryRuleList (names : Array Name) (rev : Bool) : MetaM Bool := do
      for idx in [:names.size] do
        let declName := if rev then names[names.size - 1 - idx]! else names[idx]!
        let s ← saveState
        try
          let fn ← mkConstWithFreshMVarLevels declName
          let fnType ← inferType fn
          match ← tryMatchRule mvarId target fn fnType with
          | some subgoals =>
            let mut allOk := true
            for sg in subgoals do
              if !(← solveGoal (depth - 1) sg) then
                allOk := false
                break
            if allOk then return true
          | none => pure ()
        catch _ => pure ()
        restoreState s
      return false

    if ← tryRuleList extRules true then return true
    if ← tryRuleList kernelLawRules false then return true

    -- 7. Try local implication hypotheses in context (e.g. `h : P → PFalse` or `h : A → B`)
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let ltype ← instantiateMVars ldecl.type
      let ltypeW ← whnf ltype
      if ltypeW.isForall then
        let s ← saveState
        try
          match ← tryMatchRule mvarId target ldecl.toExpr ltypeW with
          | some subgoals =>
            let mut allOk := true
            for sg in subgoals do
              if !(← solveGoal (depth - 1) sg) then
                allOk := false
                break
            if allOk then return true
          | none => pure ()
        catch _ => pure ()
        restoreState s

    -- 8. Unfold thin Kernel Law/logic wrapper (`whnf`) once and retry
    if isUnfoldableWrapper target then
      let targetW ← whnf target
      if targetW != target then
        if ← tryClosePTrue mvarId targetW then return true
        if ← tryClosePEqRefl mvarId targetW then return true
        if targetW.isForall then
          let mvarId' ← mvarId.change targetW
          let (_, mvarId'') ← mvarId'.intro1
          return ← solveGoal (depth - 1) mvarId''
        let s ← saveState
        let mvarId' ← mvarId.change targetW
        if ← solveGoal (depth - 1) mvarId' then return true
        restoreState s

    return false

-- ============================================================================
-- 5B. Zero-Regex Semantic Diagnostics (Exergy Residue, 4D Spin Diff, Missing Premises)
-- ============================================================================

private partial def evalN (e : Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if e.isConstOf ``ToN.N.zero then return some 0
  if e.isAppOfArity ``ToN.N.succ 1 then
    match ← evalN e.appArg! with
    | some k => return some (k + 1)
    | none => return none
  return none

private def evalZ (e : Expr) : MetaM (Option Int) := do
  let e ← whnf e
  if e.isAppOfArity ``ToN.Z.mk 2 then
    let args := e.getAppArgs
    match ← evalN args[0]!, ← evalN args[1]! with
    | some p, some n => return some ((p : Int) - (n : Int))
    | _, _ => return none
  return none

private def evalQ (e : Expr) : MetaM (Option (Int × Nat)) := do
  if e.hasFVar then return none
  let e ← whnf e
  if e.isAppOfArity ``ToN.Q.mk 2 then
    let args := e.getAppArgs
    match ← evalZ args[0]!, ← evalN args[1]! with
    | some num, some denM1 =>
      let den := denM1 + 1
      let g := Nat.gcd num.natAbs den
      return some (num / (g : Int), den / g)
    | _, _ => return none
  return none

private def fmtRat (r : Int × Nat) : String :=
  let (n, d) := r
  if d == 1 then s!"{n}" else s!"{n}/{d}"

private def subRat (b a : Int × Nat) : Int × Nat :=
  let (nb, db) := b
  let (na, da) := a
  let num := nb * (da : Int) - na * (db : Int)
  let den := db * da
  let g := Nat.gcd num.natAbs den
  (num / (g : Int), den / g)

private def sqRat (r : Int × Nat) : Int × Nat :=
  let (n, d) := r
  (n * n, d * d)

private def addRat (a b : Int × Nat) : Int × Nat :=
  let (na, da) := a
  let (nb, db) := b
  let num := na * (db : Int) + nb * (da : Int)
  let den := da * db
  let g := Nat.gcd num.natAbs den
  (num / (g : Int), den / g)

private def evalHQ (e : Expr) : MetaM (Option (Array (Int × Nat))) := do
  if e.hasFVar then return none
  let e ← whnf e
  if e.isAppOfArity ``ToN.HQ.mk 4 then
    let args := e.getAppArgs
    match ← evalQ args[0]!, ← evalQ args[1]!, ← evalQ args[2]!, ← evalQ args[3]! with
    | some w, some x, some y, some z => return some #[w, x, y, z]
    | _, _, _, _ => return none
  return none

private def fmtHQ (c : Array (Int × Nat)) : String :=
  s!"{fmtRat c[0]!} + ({fmtRat c[1]!})i + ({fmtRat c[2]!})j + ({fmtRat c[3]!})k"

/-- Diagnose any closed `Governed α` Law relation (`=`, `≤`, `<`, `≥`, `>`, `≠`, `≰`, `≱`)
    or kernel `Q`/`PosQ` relation by computing exact `Φ(lhs)`, `Φ(rhs)`, and `erased = Φ(rhs) - Φ(lhs)`. -/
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
    let pL := mkApp3 (mkConst ``ToN.Governed.phi) α inst lhsExpr
    let pR := mkApp3 (mkConst ``ToN.Governed.phi) α inst rhsExpr
    phiLhs? ← evalQ pL
    phiRhs? ← evalQ pR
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
    let diff := subRat pR pL   -- erased(rhs, lhs) = Φ(rhs) - Φ(lhs)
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

/-- Diagnose any failed closed 4D Hurwitz quaternion equality `hEq a b` axis-by-axis. -/
private def diagnoseHQ (target : Expr) : MetaM (Option MessageData) := do
  if !target.isAppOfArity ``ToN.hEq 2 then return none
  let args := target.getAppArgs
  match ← evalHQ args[0]!, ← evalHQ args[1]! with
  | some a, some b =>
    let dw := subRat a[0]! b[0]!
    let dx := subRat a[1]! b[1]!
    let dy := subRat a[2]! b[2]!
    let dz := subRat a[3]! b[3]!
    let normSq := addRat (addRat (sqRat dw) (sqRat dx)) (addRat (sqRat dy) (sqRat dz))
    let mut bad : Array String := #[]
    if dw.1 != 0 then bad := bad.push s!"1 (Δw = {fmtRat dw})"
    if dx.1 != 0 then bad := bad.push s!"i (Δx = {fmtRat dx})"
    if dy.1 != 0 then bad := bad.push s!"j (Δy = {fmtRat dy})"
    if dz.1 != 0 then bad := bad.push s!"k (Δz = {fmtRat dz})"
    let badStr := String.intercalate ", " bad.toList
    return some m!"  4D Hurwitz Spin Residue (lhs - rhs):\n    lhs = {fmtHQ a}\n    rhs = {fmtHQ b}\n    Δ   = {fmtHQ #[dw, dx, dy, dz]}   (‖Δ‖² = {fmtRat normSq})\n    Mismatched axes: {badStr}"
  | _, _ => return none

/-- For symbolic goals, find `@[ton]` rules whose conclusion matches `target` and list the
    exact missing premise(s) that were not in scope or could not be discharged. -/
private def diagnoseMissingPremises (target : Expr) : MetaM (Option MessageData) := do
  let env ← getEnv
  let rules := tonRulesExt.getState env
  let mut hints : Array MessageData := #[]
  for idx in [:rules.size] do
    if hints.size >= 3 then break
    let declName := rules[rules.size - 1 - idx]!
    let s ← saveState
    try
      let fn ← mkConstWithFreshMVarLevels declName
      let fnType ← inferType fn
      let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
      if ← withTransparency .instances (isDefEq concl target) then
        -- Synthesize instances and match available Prop hypotheses from context
        for i in [:mvars.size] do
          if binderInfos[i]! == .instImplicit && !(← mvars[i]!.mvarId!.isAssigned) then
            let mvType ← instantiateMVars (← mvars[i]!.mvarId!.getType)
            match ← trySynthInstance mvType with
            | .some inst => mvars[i]!.mvarId!.assign inst
            | _ => pure ()
        let mut propPremises : Array MVarId := #[]
        for mv in mvars do
          let mId := mv.mvarId!
          if !(← mId.isAssigned) then
            let mvType ← instantiateMVars (← mId.getType)
            if ← isProp mvType then
              propPremises := propPremises.push mId
        match ← matchPropPremisesFromCtx propPremises 0 with
        | some missing =>
          let mut missMsgs : Array MessageData := #[]
          for mId in missing do
            let t ← instantiateMVars (← mId.getType)
            missMsgs := missMsgs.push m!"      • {t}"
          if !missMsgs.isEmpty then
            let joined := MessageData.joinSep missMsgs.toList "\n"
            hints := hints.push m!"    Rule `{declName}` matches your goal, missing premise(s):\n{joined}"
        | none => pure ()
    catch _ => pure ()
    restoreState s
  if hints.isEmpty then return none
  return some (m!"  Closest Category Rules:\n" ++ MessageData.joinSep hints.toList "\n")

private def buildFailureDiagnostic (id : Name) (target : Expr) : MetaM MessageData := do
  let mut parts : Array MessageData := #[
    m!"Equilibrium Engine could not discharge `{id}` of type:{indentExpr target}"
  ]
  if let some ex ← diagnoseExergy target then
    parts := parts.push ex
  if let some hq ← diagnoseHQ target then
    parts := parts.push hq
  if let some mp ← diagnoseMissingPremises target then
    parts := parts.push mp
  return MessageData.joinSep parts.toList "\n"

private def elabTonClaim (id : Ident) (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder))
    (ty : Term) (registerRule : Bool) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    Term.elabBinders binders fun fvars => do
      let target ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let target ← instantiateMVars target
      let mvar ← mkFreshExprSyntheticOpaqueMVar target
      let solved ← solveGoal 5 mvar.mvarId!
      if !solved then
        let msg ← buildFailureDiagnostic id.getId target
        throwError msg
      let pf ← instantiateMVars mvar
      let fullType ← mkForallFVars fvars target
      let fullVal ← mkLambdaFVars fvars pf
      let fullType ← instantiateMVars fullType
      let fullVal ← instantiateMVars fullVal
      let levelParams := (collectLevelParams {} fullType).params.toList
      addDecl <| Declaration.thmDecl {
        name := declName
        levelParams := levelParams
        type := fullType
        value := fullVal
      }
      -- Record each hypothesis actually used in the synthesized proof so Lean's linter stays exact
      for fv in fvars do
        if pf.containsFVar fv.fvarId! then
          Term.addTermInfo' id fv
      if registerRule then
        modifyEnv fun env => tonRulesExt.addEntry env declName

/-- State and auto-prove a Theory of N claim with ZERO proof body and ZERO axioms (`[]`). -/
elab "claim " id:ident binders:bracketedBinder* " : " ty:term : command =>
  elabTonClaim id binders ty false

/-- State, auto-prove (ZERO proof body, ZERO axioms), and globally register a `@[ton]` rule. -/
elab "rule " id:ident binders:bracketedBinder* " : " ty:term : command =>
  elabTonClaim id binders ty true

end Engine

end ToN

-- ============================================================================
-- 6. Kernel-Owned Law Notations (Automatically Available Upon `import ToN.Kernel`)
--    Strictly governed by the Kernel's Law of Time (`ToN/Kernel/Time.lean`).
-- ============================================================================

infix:50 (priority := high) " = " => ToN.Equilibrium
infix:50 (priority := high) " ≠ " => ToN.Apart
infix:50 (priority := high) " ≤ " => ToN.Flow
infix:50 (priority := high) " ≥ " => ToN.OppFlow
infix:50 (priority := high) " < " => ToN.StrictFlow
infix:50 (priority := high) " > " => ToN.StrictOppFlow
infix:50 (priority := high) " ≰ " => ToN.NoFlow
infix:50 (priority := high) " ≱ " => ToN.NoOppFlow
