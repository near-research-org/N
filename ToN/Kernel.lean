prelude
import ToN.Kernel.Primes
import ToN.Kernel.Time
import ToN.Kernel.Category
import ToN.Kernel.NearsHypothesis
import ToN.Kernel.Library.Combinators
import ToN.Kernel.Library.Poly
import ToN.Kernel.Library.Engine
import ToN.Kernel.Library.Diagnostics

/-!
# Theory of N (`ToN`) — The Unified Kernel (`ToN/Kernel.lean`)

Clean, modular entrypoint unifying the four pure-math pillars and the Kernel Library:
  1. `ToN.Kernel.Primes`          — Matter / Atoms (4D Hurwitz quaternions, `N`, `Z`, `Q`, `PosQ`, `CQ`, `HQ`)
  2. `ToN.Kernel.Time`            — Law of Time (`Governed`, `erased`, `=`, `≤`, `<`, `≠`, `≥`, `>`, `≰`, `≱`)
  3. `ToN.Kernel.Category`        — Force / Exchange (`EquiCat`, `EquiIso`, `WalletSystem`, `HeightLe`)
  4. `ToN.Kernel.NearsHypothesis` — Emergent Multi-Scale Law (`Near.NearsHypothesis`, `EmergentTower`,
                                    `LadderBridge`, 3 shared necessity barriers, core sufficiency theorems)
  5. `ToN.Kernel.Library.*`       — Zero-axiom Equilibrium Engine (`claim`, `rule`, `ton!`) & Diagnostics

Every `claim`, `rule`, and `ton!` produces a real kernel-checked proof term with `#print axioms = []`.
-/

namespace ToN

-- ============================================================================
-- 1. Core Concept Aliases & Pillar Unification Theorems
-- ============================================================================

abbrev Spin := SpinState
abbrev Exchange := EquiCat
abbrev Wallet := WalletSystem
abbrev EmergentTower := Near.EmergentTower
abbrev NearsHypothesis := Near.NearsHypothesis
abbrev LadderBridge := Near.LadderBridge

def hurwitzFrame : SpinFrame :=
  ⟨hurwitzHalf, hurwitz_half_spin_is_unit⟩

theorem hurwitz_frame_cycles_axes :
    PAnd (hEq (spinFrame_act hurwitzFrame hI) hJ)
         (PAnd (hEq (spinFrame_act hurwitzFrame hJ) hK)
               (hEq (spinFrame_act hurwitzFrame hK) hI)) :=
  PAnd.intro hurwitz_cycles_i_to_j
    (PAnd.intro hurwitz_cycles_j_to_k hurwitz_cycles_k_to_i)

theorem hurwitz_frame_zero_erasure (L : LogSystem) (s : SpinState) :
    qEq (catErased (spinExchCat L) (A := OneObj.star) (B := OneObj.star)
          (spinRotMorph L hurwitzFrame) s) qZero :=
  qAdd_neg_self (spinNegentropy L s)

theorem hurwitz_frame_preserves_spin_clock (L : LogSystem) (s : SpinState) :
    hEq (modularGenerator L (rotateSpinState hurwitzFrame.g hurwitzFrame.unit s))
        (spinFrame_act hurwitzFrame (modularGenerator L s)) :=
  su2_gauge_covariance_of_spin_clock L hurwitzFrame.g hurwitzFrame.unit s

theorem equicalculus_hecke3_irreversible (C : EquiCalculus) :
    PNot (PExists fun g : (spinExchCat (logSystem_of_calculus C)).Hom OneObj.star OneObj.star =>
          (x : SpinState) →
            PEq ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star) g
                  ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star)
                    (heckeMorph (logSystem_of_calculus C) hecke3Contraction) x)) x) :=
  hecke3_not_iso_in_spinExch (logSystem_of_calculus C)

theorem equicalculus_hecke5_irreversible (C : EquiCalculus) :
    PNot (PExists fun g : (spinExchCat (logSystem_of_calculus C)).Hom OneObj.star OneObj.star =>
          (x : SpinState) →
            PEq ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star) g
                  ((spinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star)
                    (heckeMorph (logSystem_of_calculus C) hecke5Contraction) x)) x) :=
  hecke5_not_iso_in_spinExch (logSystem_of_calculus C)

theorem equicalculus_bilateral_trade_irreversible (C : EquiCalculus) (W : TradeWeight) :
    PNot (PExists fun g : (twoSpinExchCat (logSystem_of_calculus C)).Hom OneObj.star OneObj.star =>
          (x : TwoSpin) →
            PEq ((twoSpinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star) g
                  ((twoSpinExchCat (logSystem_of_calculus C)).apply (A := OneObj.star) (B := OneObj.star)
                    (bilateralTradeMorph (logSystem_of_calculus C) W) x)) x) :=
  bilateral_trade_not_iso (logSystem_of_calculus C) W

theorem equicalculus_adelic_prime_balance (C : EquiCalculus) :
    PAnd (qEq (sumLnPos (logSystem_of_calculus C) (.cons posThree (.cons posThird .nil))) qZero)
         (qEq (sumLnPos (logSystem_of_calculus C) (.cons posFive (.cons posFifth .nil))) qZero) :=
  PAnd.intro
    (hurwitz_prime3_adelic_balance (logSystem_of_calculus C))
    (hurwitz_prime5_adelic_balance (logSystem_of_calculus C))

theorem equicalculus_adelic_global_log_sobolev (C : EquiCalculus) (γMin : Q) (hG0 : qNonneg γMin)
    (ws : PList PlaceSpin) (hGamma : AllGammaGe γMin ws) :
    qLe (qAdd (qMul γMin (adelicNegentropy (logSystem_of_calculus C) ws))
              (qMul γMin (qMul qHalf (adelicRadiusSqSum ws))))
        (adelicDissipation (logSystem_of_calculus C) ws) :=
  adelic_wallet_global_log_sobolev (logSystem_of_calculus C) γMin hG0 ws hGamma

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

theorem equicalculus_nears_hypothesis_barriers (C : EquiCalculus) :
    PAnd ((a b : SpinFrame) → Near.IsU1Slice a.g → Near.IsU1Slice b.g →
            qEq (Near.commPlaquette a b).action qZero)
    (PAnd ((T : Near.Rank1Trajectory) → (u v : HQ) → IsPureSpin u → IsPureSpin v → (t : N) →
            qEq (alignPhi (Near.rank1Evolve T t u) (Near.rank1Evolve T t v)) (alignPhi u v))
          (PNot (Near.HasUniformContinuumGap (Near.vanishingGapTower (logSystem_of_calculus C))))) :=
  PAnd.intro
    (fun a b ha hb => match Near.barrier1_abelian_commutator_flat a b ha hb with | .intro _ hAct => hAct)
  (PAnd.intro
    (fun T u v hu hv t => Near.barrier2_rank1_rigid_crystal T u v hu hv t)
    (match Near.barrier3_finite_gaps_do_not_imply_continuum_gap (logSystem_of_calculus C) with
     | .intro _ hNoUnif => hNoUnif))

-- ============================================================================
-- 2. Caller Commands (`claim`, `rule`) & Term Hook (`ton!`)
-- ============================================================================

namespace Engine

open Lean Elab Command Meta

private def elabTonClaim (id : Ident) (binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder))
    (ty : Term) (registerRule : Bool) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    Term.elabBinders binders fun fvars => do
      let target ← Term.elabType ty
      Term.synthesizeSyntheticMVarsNoPostponing
      let target ← instantiateMVars target
      let mvar ← mkFreshExprSyntheticOpaqueMVar target
      let solved ← solveWithInduction mvar.mvarId!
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
      for fv in fvars do
        if pf.containsFVar fv.fvarId! then
          Term.addTermInfo' id fv
      if registerRule then
        registerTonRule declName

/-- State and auto-prove a Theory of N claim with ZERO proof body and ZERO axioms (`[]`). -/
elab (docComment)? "claim " id:ident binders:bracketedBinder* " : " ty:term : command =>
  elabTonClaim id binders ty false

/-- State, auto-prove (ZERO proof body, ZERO axioms), and globally register a `@[ton]` rule. -/
elab (docComment)? "rule " id:ident binders:bracketedBinder* " : " ty:term : command =>
  elabTonClaim id binders ty true

/-- Term-level Equilibrium Engine hook (for structure/instance proof fields, ZERO axioms `[]`). -/
elab "ton!" : term <= expectedType => do
  let target ← instantiateMVars expectedType
  let mvar ← mkFreshExprSyntheticOpaqueMVar target
  let solved ← solveWithInduction mvar.mvarId!
  if !solved then
    let msg ← buildFailureDiagnostic `ton! target
    throwError msg
  instantiateMVars mvar

end Engine

end ToN

-- Foundational kernel motion laws registered directly into the unified `@[ton]` graph
attribute [ton]
  ToN.lt_half_imp_one_sub_gt_half
  ToN.entry_product_formula
  ToN.factored_product_formula
  ToN.heightLe_one
  ToN.heightLe_mul
  ToN.heightLe_pow
  ToN.heightLe_intro
  ToN.heightLe_mono_eq
  ToN.heightLe_mono
  ToN.heightLe_nonneg
  ToN.hecke3_hecke5_commute
  ToN.nAdd_comm
  ToN.posPow_zero
  ToN.posPow_succ

-- ============================================================================
-- 3. Kernel-Owned Law Notations (Automatically Available Upon `import ToN.Kernel`)
-- ============================================================================

infix:50 (priority := high) " = " => ToN.Equilibrium
infix:50 (priority := high) " ≠ " => ToN.Apart
infix:50 (priority := high) " ≤ " => ToN.Flow
infix:50 (priority := high) " ≥ " => ToN.OppFlow
infix:50 (priority := high) " < " => ToN.StrictFlow
infix:50 (priority := high) " > " => ToN.StrictOppFlow
infix:50 (priority := high) " ≰ " => ToN.NoFlow
infix:50 (priority := high) " ≱ " => ToN.NoOppFlow
