prelude
import ToN.Kernel.Primes
import ToN.Kernel.Time
import ToN.Kernel.Category
import Lean.Elab.Command

/-!
# Theory of N (`ToN`) — The Unified Kernel (`ToN/Kernel.lean`)

Unifies the three pure-math pillars of Theory of N and provides the **universal
zero-axiom Equilibrium Engine** (`@[ton]`, `claim`, `rule`, `ton!`):

  1. **`ToN.Kernel.Primes` (Matter / Atoms)**
  2. **`ToN.Kernel.Time` (The Law of Time — `Governed`, `erased`, `=`, `≤`, `<`, `≠`)**
  3. **`ToN.Kernel.Category` (Force / Exchange — `EquiCat`, `EquiIso`, `WalletSystem`)**
  4. **Universal Equilibrium Engine (5 zero-axiom folders, strictly inside the Kernel):**
     - Folder 1: Certified `Q` Polynomial Balance-Sheet Annihilator (`qEq`, `hEq`, `matEq`, ...)
     - Folder 2: Certified `Q` Positive-Cone Inequality Folder (`qLe` / `qLt` from hypotheses)
     - Folder 3: Certified `PosQ` Multiplicative / Congruence Normalizer (`posEq`, `posLe`)
     - Folder 4: Universal Structural Induction + Congruence (`PEq.congr`, `qAdd_congr`, `trans`)
     - Folder 5: `PAnd` / `PExists` Unpacking + Constructive `qTri` Case-Split
     - Plus zero-regex Semantic Diagnostics (Exergy Residue, 4D Spin Diff, Missing Premises)

Every `claim`, `rule`, and `ton!` produces a real kernel-checked proof term with `#print axioms = []`.
-/

namespace ToN

-- ============================================================================
-- 1. Core Concept Aliases & Pillar Unification Theorems
-- ============================================================================

abbrev Spin := SpinState
abbrev Exchange := EquiCat
abbrev Wallet := WalletSystem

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

-- ============================================================================
-- 2. Kernel Certificate Combinators (Pure 0-Axiom Helpers Emitted by the Engine)
-- ============================================================================

theorem qNonneg_of_qPos {a : Q} (h : qPos a) : qNonneg a :=
  match h with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)

theorem qNonneg_of_eq {a b : Q} (h : qEq a b) (ha : qNonneg a) : qNonneg b :=
  qLe_trans ha (qLe_of_eq h)

theorem qMul_nonneg_both {a b : Q} (ha : qNonneg a) (hb : qNonneg b) : qNonneg (qMul a b) :=
  qLe_trans (qLe_of_eq (qEq_symm (qMul_zero_left b))) (qLe_mul_nonneg ha hb)

theorem qMul_scalar_le {c a b : Q} (hc : qNonneg c) (hab : qLe a b) : qLe (qMul c a) (qMul c b) :=
  qLe_trans (qLe_of_eq (qMul_comm c a))
    (qLe_trans (qLe_mul_nonneg hab hc) (qLe_of_eq (qMul_comm b c)))

theorem qTerm_mul_comb (c1 m1 c2 m2 : Q) :
    qEq (qMul (qMul c1 m1) (qMul c2 m2)) (qMul (qMul c1 c2) (qMul m1 m2)) :=
  qEq_trans (qMul_assoc c1 m1 (qMul c2 m2))
    (qEq_trans (qMul_congr (qEq_refl c1)
      (qEq_trans (qEq_symm (qMul_assoc m1 c2 m2))
        (qEq_trans (qMul_congr (qMul_comm m1 c2) (qEq_refl m2)) (qMul_assoc c2 m1 m2))))
      (qEq_symm (qMul_assoc c1 c2 (qMul m1 m2))))

theorem qAdd_term_cancel {c1 c2 m : Q} (h0 : qEq (qAdd c1 c2) qZero) :
    qEq (qAdd (qMul c1 m) (qMul c2 m)) qZero :=
  qEq_trans (qEq_symm (qAdd_mul_r c1 c2 m))
    (qEq_trans (qMul_congr h0 (qEq_refl m)) (qMul_zero_left m))

theorem qAdd_term_merge {c1 c2 c3 m : Q} (hc : qEq (qAdd c1 c2) c3) :
    qEq (qAdd (qMul c1 m) (qMul c2 m)) (qMul c3 m) :=
  qEq_trans (qEq_symm (qAdd_mul_r c1 c2 m)) (qMul_congr hc (qEq_refl m))

theorem qNeg_term {c cn m : Q} (hc : qEq (qNeg c) cn) :
    qEq (qNeg (qMul c m)) (qMul cn m) :=
  qEq_trans (qEq_symm (qMul_neg_left c m)) (qMul_congr hc (qEq_refl m))

theorem qEq_of_sub_eq_zero {a b : Q} (h : qEq (qSub b a) qZero) : qEq a b :=
  qEq_symm (qEq_trans (qEq_symm (qSub_add_cancel b a)) (qEq_trans (qAdd_congr h (qEq_refl a)) (qAdd_zero_left a)))

theorem qSub_eq_zero_of_qEq {a b : Q} (h : qEq a b) : qEq (qSub b a) qZero :=
  qEq_trans (qAdd_congr (qEq_refl b) (qNeg_congr h)) (qAdd_neg_self b)

theorem qEq_mul_zero_right {c z : Q} (hz : qEq z qZero) : qEq (qMul c z) qZero :=
  qEq_trans (qMul_congr (qEq_refl c) hz) (qMul_zero_right c)

theorem qEq_add_zero_zero {z1 z2 : Q} (h1 : qEq z1 qZero) (h2 : qEq z2 qZero) : qEq (qAdd z1 z2) qZero :=
  qEq_trans (qAdd_congr h1 h2) (qAdd_zero_right qZero)

theorem qLt_of_qPos_sub {a b : Q} (h : qPos (qSub b a)) : qLt a b :=
  qLt_rw (qEq_refl a) (qEq_trans (qAdd_comm a (qSub b a)) (qSub_add_cancel b a)) (qLt_add_pos_right h)

theorem qPos_of_eq {a b : Q} (h : qEq a b) (ha : qPos a) : qPos b :=
  qLt_rw (qEq_refl qZero) h ha

theorem qPos_of_dec {a : Q} (h : PEq (qLeDec a qZero) false) : qPos a :=
  qLt_of_dec h

theorem qPos_add_nonneg {a b : Q} (ha : qPos a) (hb : qNonneg b) : qPos (qAdd a b) :=
  qLt_of_le_ne (qAdd_nonneg (qNonneg_of_qPos ha) hb) fun hEq =>
    qLt_not_le ha (qLe_of_eq (qAdd_nonneg_eq_zero_left (qNonneg_of_qPos ha) hb (qEq_symm hEq)))

theorem qLe_of_posLe {x y : PosQ} (h : posLe x y) : qLe (qOfPos x) (qOfPos y) :=
  nLe_rw (PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den)).symm
         (PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)).symm h

theorem posLe_of_qLe {x y : PosQ} (h : qLe (qOfPos x) (qOfPos y)) : posLe x y :=
  nLe_rw (PEq.congr (nAdd (nMul x.num y.den)) (nZero_mul x.den))
         (PEq.congr (nAdd (nMul y.num x.den)) (nZero_mul y.den)) h

theorem qOfPos_inv_cancel (x : PosQ) : qEq (qMul (qOfPos x) (qInvPos x)) qOne :=
  qEq_trans (qEq_symm (qOfPos_mul x (posInv x))) (qEq_of_posEq (posInv_cancel x))

theorem pAnd_left {P Q : Prop} (h : PAnd P Q) : P := match h with | .intro a _ => a
theorem pAnd_right {P Q : Prop} (h : PAnd P Q) : Q := match h with | .intro _ b => b

theorem heightLe_intro (W : WalletSystem) (detG0 : W.Coin) (A B : PosQ) (bound : W.Place → PosQ)
    {y : W.Place → W.Coin}
    (hA : posLe (W.archNorm detG0) A)
    (hLoc : (p : W.Place) → posLe (W.localNorm p (W.mulC detG0 (y p))) (bound p))
    (hProd : (L : PList W.Place) → posLe (prodPosQ (mapPosQ bound L)) B) :
    HeightLe W (posMul A B) y :=
  PExists.intro detG0 (PExists.intro A (PExists.intro bound
    (PAnd.intro hA (PAnd.intro hLoc (fun L => posLe_mul_le (posLe_refl A) (hProd L))))))

theorem heightLe_mono_eq (W : WalletSystem) {C : PosQ} {y y' : W.Place → W.Coin}
    (h : HeightLe W C y)
    (hLoc : (p : W.Place) → posLe (W.localNorm p (y' p)) (W.localNorm p (y p))) :
    HeightLe W C y' :=
  heightLe_mono W h (posLe_refl C) hLoc

theorem qNonneg_ofN (n : N) : qNonneg (qOfN n) :=
  have h0 : PEq (nAdd (nMul .zero n1) (nMul .zero n1)) .zero := .refl
  have h1 : PEq (nAdd (nMul n n1) (nMul .zero n1)) n := nMul_one n
  nLe_rw h0.symm h1.symm (PExists.intro n (nZero_add n))

theorem posEq_trans {a b c : PosQ} (h1 : posEq a b) (h2 : posEq b c) : posEq a c :=
  nLe_antisymm
    (posLe_trans (posLe_of_eq h1) (posLe_of_eq h2))
    (posLe_trans (posLe_of_eq (posEq_symm h2)) (posLe_of_eq (posEq_symm h1)))

theorem posMul_congr {a a' b b' : PosQ} (ha : posEq a a') (hb : posEq b b') :
    posEq (posMul a b) (posMul a' b') :=
  nLe_antisymm
    (posLe_mul_le (posLe_of_eq ha) (posLe_of_eq hb))
    (posLe_mul_le (posLe_of_eq (posEq_symm ha)) (posLe_of_eq (posEq_symm hb)))

theorem posMul_one_left (a : PosQ) : posEq (posMul posOne a) a :=
  posEq_trans (posMul_comm posOne a) (posMul_one_right a)

-- ============================================================================
-- 3. Universal Zero-Axiom Equilibrium Engine (`@[ton]`, `claim`, `rule`, `ton!`)
-- ============================================================================

namespace Engine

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

-- ----------------------------------------------------------------------------
-- 3A. Exact Rational Literal Evaluation & Formatting (0-Regex)
-- ----------------------------------------------------------------------------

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

private def normRat (n : Int) (d : Nat) : Int × Nat :=
  let g := Nat.gcd n.natAbs d
  if g == 0 then (0, 1) else (n / (g : Int), d / g)

private def addRat (a b : Int × Nat) : Int × Nat :=
  normRat (a.1 * (b.2 : Int) + b.1 * (a.2 : Int)) (a.2 * b.2)

private def subRat (b a : Int × Nat) : Int × Nat :=
  normRat (b.1 * (a.2 : Int) - a.1 * (b.2 : Int)) (b.2 * a.2)

private def mulRat (a b : Int × Nat) : Int × Nat :=
  normRat (a.1 * b.1) (a.2 * b.2)

private def negRat (a : Int × Nat) : Int × Nat := (-a.1, a.2)

private def divRat (a b : Int × Nat) : Option (Int × Nat) :=
  if b.1 == 0 then none
  else if b.1 > 0 then some (normRat (a.1 * (b.2 : Int)) (a.2 * b.1.natAbs))
  else some (normRat (-a.1 * (b.2 : Int)) (a.2 * b.1.natAbs))

private def sqRat (r : Int × Nat) : Int × Nat := (r.1 * r.1, r.2 * r.2)

private def fmtRat (r : Int × Nat) : String :=
  if r.2 == 1 then s!"{r.1}" else s!"{r.1}/{r.2}"

private def natToNExpr : Nat → Expr
  | 0 => mkConst ``ToN.N.zero
  | k + 1 => mkApp (mkConst ``ToN.N.succ) (natToNExpr k)

private def ratToQExpr (r : Int × Nat) : Expr :=
  let (n, d) := r
  let zExpr :=
    if n >= 0 then mkApp2 (mkConst ``ToN.Z.mk) (natToNExpr n.natAbs) (mkConst ``ToN.N.zero)
    else mkApp2 (mkConst ``ToN.Z.mk) (mkConst ``ToN.N.zero) (natToNExpr n.natAbs)
  mkApp2 (mkConst ``ToN.Q.mk) zExpr (natToNExpr (d - 1))

private def isUnfoldableWrapper (e : Expr) : Bool :=
  e.isAppOf ``ToN.PNot || e.isAppOf ``ToN.Equilibrium || e.isAppOf ``ToN.Flow ||
  e.isAppOf ``ToN.OppFlow || e.isAppOf ``ToN.StrictFlow || e.isAppOf ``ToN.StrictOppFlow ||
  e.isAppOf ``ToN.NoFlow || e.isAppOf ``ToN.NoOppFlow || e.isAppOf ``ToN.Apart

private def peelLawWrapper (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if isUnfoldableWrapper e then
    if let some eU ← unfoldDefinition? e then
      return ← withTransparency .instances (whnf eU)
    return ← whnf e
  else
    withTransparency .instances (whnf e)

-- ----------------------------------------------------------------------------
-- 3B. FOLDER 1: Certified Zero-Axiom `Q` Polynomial Balance-Sheet Annihilator
--     Automatically proves ANY polynomial identity `qEq lhs rhs` over `Q`
--     (plus local `qEq`/`posEq` zero-ideal consequences!) with ZERO hardcoded
--     stdlib names and ZERO axioms (`[]`)!
-- ----------------------------------------------------------------------------

private abbrev QMono := List Nat
private abbrev QPoly := List ((Int × Nat) × QMono)

private def cmpMono : QMono → QMono → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | i :: r1, j :: r2 =>
    if i < j then .lt else if j < i then .gt else cmpMono r1 r2

private def monoToExpr (atoms : Array Expr) : QMono → Expr
  | [] => mkConst ``ToN.qOne
  | [i] => atoms[i]!
  | i :: rest => mkApp2 (mkConst ``ToN.qMul) atoms[i]! (monoToExpr atoms rest)

private def termToExpr (atoms : Array Expr) (c : Int × Nat) (m : QMono) : Expr :=
  mkApp2 (mkConst ``ToN.qMul) (ratToQExpr c) (monoToExpr atoms m)

private def polyToExpr (atoms : Array Expr) : QPoly → Expr
  | [] => mkConst ``ToN.qZero
  | [(c, m)] => termToExpr atoms c m
  | (c, m) :: rest => mkApp2 (mkConst ``ToN.qAdd) (termToExpr atoms c m) (polyToExpr atoms rest)

private def mkQEqRefl (e : Expr) : Expr := mkApp (mkConst ``ToN.qEq_refl) e
private def mkQEqSymmM (pf : Expr) : MetaM Expr := mkAppM ``ToN.qEq_symm #[pf]
private def mkQEqTransM (p1 p2 : Expr) : MetaM Expr := mkAppM ``ToN.qEq_trans #[p1, p2]
private def mkQAddCongrM (pa pb : Expr) : MetaM Expr := mkAppM ``ToN.qAdd_congr #[pa, pb]
private def mkQMulCongrM (pa pb : Expr) : MetaM Expr := mkAppM ``ToN.qMul_congr #[pa, pb]
private def mkQNegCongrM (pf : Expr) : MetaM Expr := mkAppM ``ToN.qNeg_congr #[pf]
private def mkQAdd (a b : Expr) : Expr := mkApp2 (mkConst ``ToN.qAdd) a b
private def mkQMul (a b : Expr) : Expr := mkApp2 (mkConst ``ToN.qMul) a b
private def mkQNeg (a : Expr) : Expr := mkApp (mkConst ``ToN.qNeg) a
private def mkQSub (a b : Expr) : Expr := mkApp2 (mkConst ``ToN.qSub) a b

/-- `PEq.refl` proof of `qEq lhs rhs` for two closed equal `Q` literals. -/
private def mkClosedQEq (lhs rhs : Expr) : MetaM Expr := do
  let ty := mkApp2 (mkConst ``ToN.qEq) lhs rhs
  let tyW ← whnf ty
  if tyW.isAppOfArity ``ToN.PEq 3 then
    let args := tyW.getAppArgs
    if ← isDefEq args[1]! args[2]! then
      let u ← getLevel args[0]!
      return mkApp2 (mkConst ``ToN.PEq.refl [u]) args[0]! args[1]!
  throwError "closed Q literal mismatch: {lhs} vs {rhs}"

/-- `PEq.refl` proof of `PEq lhs rhs` for closed `Bool` / `N` literals. -/
private def mkClosedPEq (lhs rhs : Expr) : MetaM Expr := do
  if ← isDefEq lhs rhs then
    let α ← inferType lhs
    let u ← getLevel α
    return mkApp2 (mkConst ``ToN.PEq.refl [u]) α lhs
  throwError "closed PEq mismatch: {lhs} vs {rhs}"

/-- Certified monomial multiplication (pure sort, before inverse cancellation). -/
private partial def certMulMonoRaw (atoms : Array Expr) (m1 m2 : QMono) : MetaM (QMono × Expr) := do
  match m1, m2 with
  | [], m2 => return (m2, mkApp (mkConst ``ToN.qMul_one_left) (monoToExpr atoms m2))
  | m1, [] => return (m1, mkApp (mkConst ``ToN.qMul_one_right) (monoToExpr atoms m1))
  | [i], j :: r2 =>
    let ai := atoms[i]!; let e2 := monoToExpr atoms (j :: r2)
    if i <= j then
      return (i :: j :: r2, mkQEqRefl (mkQMul ai e2))
    else
      let aj := atoms[j]!; let er2 := monoToExpr atoms r2
      match r2 with
      | [] =>
        return ([j, i], mkApp2 (mkConst ``ToN.qMul_comm) ai aj)
      | _ :: _ =>
        let (mSub, pfSub) ← certMulMonoRaw atoms [i] r2
        let s1 ← mkQEqSymmM (mkApp3 (mkConst ``ToN.qMul_assoc) ai aj er2)
        let s2 ← mkQMulCongrM (mkApp2 (mkConst ``ToN.qMul_comm) ai aj) (mkQEqRefl er2)
        let s3 := mkApp3 (mkConst ``ToN.qMul_assoc) aj ai er2
        let s4 ← mkQMulCongrM (mkQEqRefl aj) pfSub
        let pf ← mkQEqTransM s1 (← mkQEqTransM s2 (← mkQEqTransM s3 s4))
        return (j :: mSub, pf)
  | i :: r1, m2 =>
    let ai := atoms[i]!; let er1 := monoToExpr atoms r1; let e2 := monoToExpr atoms m2
    let (mRest, pfRest) ← certMulMonoRaw atoms r1 m2
    let (mFinal, pfFinal) ← certMulMonoRaw atoms [i] mRest
    let s1 := mkApp3 (mkConst ``ToN.qMul_assoc) ai er1 e2
    let s2 ← mkQMulCongrM (mkQEqRefl ai) pfRest
    return (mFinal, ← mkQEqTransM s1 (← mkQEqTransM s2 pfFinal))

private def removeOne : Nat → QMono → QMono
  | _, [] => []
  | k, x :: xs => if x == k then xs else x :: removeOne k xs

/-- Certified `qOfPos x * qInvPos x = 1` cancellation inside any sorted monomial! -/
private partial def certCancelPosInvs (atoms : Array Expr) (m : QMono) : MetaM (QMono × Expr) := do
  -- Search for a pair `(i, j)` in `m` with `atoms[i] = qOfPos x` and `atoms[j] = qInvPos x`
  for i in m do
    let ai := atoms[i]!
    if ai.isAppOfArity ``ToN.qOfPos 1 then
      let x := ai.appArg!
      for j in m do
        if i == j then continue
        let aj := atoms[j]!
        if aj.isAppOfArity ``ToN.qInvPos 1 then
          if ← withTransparency .instances (isDefEq x aj.appArg!) then
            let rest := removeOne j (removeOne i m)
            let hCanc := mkApp (mkConst ``ToN.qOfPos_inv_cancel) x
            let (mIJ, pfIJ) ← certMulMonoRaw atoms [i] [j]
            if rest.isEmpty then
              let pf ← mkQEqTransM (← mkQEqSymmM pfIJ) hCanc
              return ([], pf)
            else
              let restE := monoToExpr atoms rest
              let (mBack, pfBack) ← certMulMonoRaw atoms mIJ rest
              if mBack == m then
                let s1 ← mkQEqSymmM pfBack
                let s2 ← mkQMulCongrM (← mkQEqSymmM pfIJ) (mkQEqRefl restE)
                let s3 ← mkQMulCongrM hCanc (mkQEqRefl restE)
                let s4 := mkApp (mkConst ``ToN.qMul_one_left) restE
                let pfStep ← mkQEqTransM s1 (← mkQEqTransM s2 (← mkQEqTransM s3 s4))
                let (mRec, pfRec) ← certCancelPosInvs atoms rest
                return (mRec, ← mkQEqTransM pfStep pfRec)
  return (m, mkQEqRefl (monoToExpr atoms m))

/-- Certified monomial multiplication with automatic `qOfPos x * qInvPos x = 1` cancellation! -/
private def certMulMono (atoms : Array Expr) (m1 m2 : QMono) : MetaM (QMono × Expr) := do
  let (mRaw, pfRaw) ← certMulMonoRaw atoms m1 m2
  let (mCanc, pfCanc) ← certCancelPosInvs atoms mRaw
  if mCanc == mRaw then
    return (mRaw, pfRaw)
  return (mCanc, ← mkQEqTransM pfRaw pfCanc)

/-- Certified negation of a canonical polynomial: `qEq (qNeg (poly P)) (poly (negP P))`. -/
private partial def certNegPoly (atoms : Array Expr) (P : QPoly) : MetaM (QPoly × Expr) := do
  match P with
  | [] => return ([], mkQEqRefl (mkConst ``ToN.qZero))
  | [(c, m)] =>
    let cn := negRat c
    let cE := ratToQExpr c; let cnE := ratToQExpr cn; let mE := monoToExpr atoms m
    let hc ← mkClosedQEq (mkQNeg cE) cnE
    let pf := mkApp4 (mkConst ``ToN.qNeg_term) cE cnE mE hc
    return ([(cn, m)], pf)
  | (c, m) :: rest =>
    let cn := negRat c
    let cE := ratToQExpr c; let cnE := ratToQExpr cn; let mE := monoToExpr atoms m
    let hc ← mkClosedQEq (mkQNeg cE) cnE
    let pfHead := mkApp4 (mkConst ``ToN.qNeg_term) cE cnE mE hc
    let (restN, pfRest) ← certNegPoly atoms rest
    let tE := termToExpr atoms c m; let rE := polyToExpr atoms rest
    let s1 := mkApp2 (mkConst ``ToN.qNeg_add) tE rE
    let s2 ← mkQAddCongrM pfHead pfRest
    return ((cn, m) :: restN, ← mkQEqTransM s1 s2)

/-- Certified insertion of a single non-zero term `(c, m)` into a canonical polynomial `P`:
    returns `(P', pf : qEq (qAdd (term c m) (poly P)) (poly P'))`. -/
private partial def certInsertTerm (atoms : Array Expr) (c : Int × Nat) (m : QMono) (P : QPoly) :
    MetaM (QPoly × Expr) := do
  let tE := termToExpr atoms c m
  match P with
  | [] => return ([(c, m)], mkApp (mkConst ``ToN.qAdd_zero_right) tE)
  | [(c2, m2)] =>
    let t2E := termToExpr atoms c2 m2
    match cmpMono m m2 with
    | .lt => return ([(c, m), (c2, m2)], mkQEqRefl (mkQAdd tE t2E))
    | .gt => return ([(c2, m2), (c, m)], mkApp2 (mkConst ``ToN.qAdd_comm) tE t2E)
    | .eq =>
      let c3 := addRat c c2
      let cE := ratToQExpr c; let c2E := ratToQExpr c2; let mE := monoToExpr atoms m
      if c3.1 == 0 then
        let h0 ← mkClosedQEq (mkQAdd cE c2E) (mkConst ``ToN.qZero)
        return ([], mkApp4 (mkConst ``ToN.qAdd_term_cancel) cE c2E mE h0)
      else
        let c3E := ratToQExpr c3
        let hc ← mkClosedQEq (mkQAdd cE c2E) c3E
        return ([(c3, m)], mkApp5 (mkConst ``ToN.qAdd_term_merge) cE c2E c3E mE hc)
  | (c2, m2) :: rest =>
    let t2E := termToExpr atoms c2 m2; let rE := polyToExpr atoms rest
    match cmpMono m m2 with
    | .lt => return ((c, m) :: (c2, m2) :: rest, mkQEqRefl (mkQAdd tE (mkQAdd t2E rE)))
    | .gt =>
      let (rest', pfRest) ← certInsertTerm atoms c m rest
      let s1 ← mkQEqSymmM (mkApp3 (mkConst ``ToN.qAdd_assoc) tE t2E rE)
      let s2 ← mkQAddCongrM (mkApp2 (mkConst ``ToN.qAdd_comm) tE t2E) (mkQEqRefl rE)
      let s3 := mkApp3 (mkConst ``ToN.qAdd_assoc) t2E tE rE
      let s4 ← mkQAddCongrM (mkQEqRefl t2E) pfRest
      let pf0 ← mkQEqTransM s1 (← mkQEqTransM s2 (← mkQEqTransM s3 s4))
      if rest'.isEmpty then
        let pf ← mkQEqTransM pf0 (mkApp (mkConst ``ToN.qAdd_zero_right) t2E)
        return ([(c2, m2)], pf)
      else
        return ((c2, m2) :: rest', pf0)
    | .eq =>
      let c3 := addRat c c2
      let cE := ratToQExpr c; let c2E := ratToQExpr c2; let mE := monoToExpr atoms m
      let s1 ← mkQEqSymmM (mkApp3 (mkConst ``ToN.qAdd_assoc) tE t2E rE)
      if c3.1 == 0 then
        let h0 ← mkClosedQEq (mkQAdd cE c2E) (mkConst ``ToN.qZero)
        let s2 ← mkQAddCongrM (mkApp4 (mkConst ``ToN.qAdd_term_cancel) cE c2E mE h0) (mkQEqRefl rE)
        let s3 := mkApp (mkConst ``ToN.qAdd_zero_left) rE
        return (rest, ← mkQEqTransM s1 (← mkQEqTransM s2 s3))
      else
        let c3E := ratToQExpr c3
        let hc ← mkClosedQEq (mkQAdd cE c2E) c3E
        let s2 ← mkQAddCongrM (mkApp5 (mkConst ``ToN.qAdd_term_merge) cE c2E c3E mE hc) (mkQEqRefl rE)
        return ((c3, m) :: rest, ← mkQEqTransM s1 s2)

/-- Certified addition of two canonical polynomials: `qEq (qAdd (poly P1) (poly P2)) (poly P3)`. -/
private partial def certAddPoly (atoms : Array Expr) (P1 P2 : QPoly) : MetaM (QPoly × Expr) := do
  match P1 with
  | [] => return (P2, mkApp (mkConst ``ToN.qAdd_zero_left) (polyToExpr atoms P2))
  | [(c, m)] => certInsertTerm atoms c m P2
  | (c, m) :: rest =>
    let tE := termToExpr atoms c m; let rE := polyToExpr atoms rest; let p2E := polyToExpr atoms P2
    let (mid, pfMid) ← certAddPoly atoms rest P2
    let (res, pfRes) ← certInsertTerm atoms c m mid
    let s1 := mkApp3 (mkConst ``ToN.qAdd_assoc) tE rE p2E
    let s2 ← mkQAddCongrM (mkQEqRefl tE) pfMid
    return (res, ← mkQEqTransM s1 (← mkQEqTransM s2 pfRes))

/-- Certified multiplication of a single term `(c, m)` by a polynomial `P`. -/
private partial def certMulTermPoly (atoms : Array Expr) (c : Int × Nat) (m : QMono) (P : QPoly) :
    MetaM (QPoly × Expr) := do
  let tE := termToExpr atoms c m
  let cE := ratToQExpr c; let mE := monoToExpr atoms m
  match P with
  | [] => return ([], mkApp (mkConst ``ToN.qMul_zero_right) tE)
  | [(c2, m2)] =>
    let c3 := mulRat c c2
    let c2E := ratToQExpr c2; let m2E := monoToExpr atoms m2
    let (m3, pfM) ← certMulMono atoms m m2
    let s1 := mkApp4 (mkConst ``ToN.qTerm_mul_comb) cE mE c2E m2E
    let c3E := ratToQExpr c3
    let hc ← mkClosedQEq (mkQMul cE c2E) c3E
    let s2 ← mkQMulCongrM hc pfM
    return ([(c3, m3)], ← mkQEqTransM s1 s2)
  | (c2, m2) :: rest =>
    let t2E := termToExpr atoms c2 m2; let rE := polyToExpr atoms rest
    let (pHead, pfHead) ← certMulTermPoly atoms c m [(c2, m2)]
    let (pRest, pfRest) ← certMulTermPoly atoms c m rest
    let (pSum, pfSum) ← certAddPoly atoms pHead pRest
    let s1 := mkApp3 (mkConst ``ToN.qMul_add) tE t2E rE
    let s2 ← mkQAddCongrM pfHead pfRest
    return (pSum, ← mkQEqTransM s1 (← mkQEqTransM s2 pfSum))

/-- Certified multiplication of two canonical polynomials: `qEq (qMul (poly P1) (poly P2)) (poly P3)`. -/
private partial def certMulPoly (atoms : Array Expr) (P1 P2 : QPoly) : MetaM (QPoly × Expr) := do
  match P1 with
  | [] => return ([], mkApp (mkConst ``ToN.qMul_zero_left) (polyToExpr atoms P2))
  | [(c, m)] => certMulTermPoly atoms c m P2
  | (c, m) :: rest =>
    let tE := termToExpr atoms c m; let rE := polyToExpr atoms rest; let p2E := polyToExpr atoms P2
    let (pHead, pfHead) ← certMulTermPoly atoms c m P2
    let (pRest, pfRest) ← certMulPoly atoms rest P2
    let (pSum, pfSum) ← certAddPoly atoms pHead pRest
    let s1 := mkApp3 (mkConst ``ToN.qAdd_mul_r) tE rE p2E
    let s2 ← mkQAddCongrM pfHead pfRest
    return (pSum, ← mkQEqTransM s1 (← mkQEqTransM s2 pfSum))

/-- Intern an opaque `Q` atom in the atom table (`withTransparency .instances` equality). -/
private def internAtom (atomsRef : IO.Ref (Array Expr)) (e : Expr) : MetaM Nat := do
  let atoms ← atomsRef.get
  for i in [:atoms.size] do
    if ← withTransparency .instances (isDefEq atoms[i]! e) then
      return i
  let idx := atoms.size
  atomsRef.set (atoms.push e)
  return idx

/-- Parse ANY `Q` expression (transparently unfolding stdlib wrappers like `matDet`, `cqNormSq`,
    `HAdd`, `HMul`, `qSq`, `qDivPos`, `qOfPos (posMul/posAdd/posDiv/posPow ...)`, etc.,
    and applying certified `qEq` atom substitutions!) and return its certified canonical
    polynomial `(P, pf : qEq e (poly P))`! -/
private partial def normQExpr (atomsRef : IO.Ref (Array Expr)) (e : Expr)
    (subst : Array (Expr × Expr × Expr) := #[]) (fuel : Nat := 8) :
    MetaM (QPoly × Expr) := do
  let e ← instantiateMVars e
  let e ← whnfCore (← withTransparency .instances (whnf e))
  if e.isConstOf ``ToN.qZero then
    return ([], mkQEqRefl e)
  if e.isConstOf ``ToN.qOne then
    let c := (1, 1)
    let cE := ratToQExpr c
    let hc ← mkClosedQEq (mkQMul cE (mkConst ``ToN.qOne)) (mkConst ``ToN.qOne)
    return ([(c, [])], ← mkQEqSymmM hc)
  if e.isAppOfArity ``ToN.qSq 1 then
    let x := e.appArg!
    return ← normQExpr atomsRef (mkQMul x x) subst fuel
  if e.isAppOfArity ``ToN.qDivPos 2 then
    let args := e.getAppArgs
    return ← normQExpr atomsRef (mkQMul args[0]! (mkApp (mkConst ``ToN.qInvPos) args[1]!)) subst fuel
  -- Check certified atom substitutions BEFORE unfolding `qOfPos` or interning opaque atoms!
  if fuel > 0 && !subst.isEmpty &&
     !e.isAppOf ``ToN.qAdd && !e.isAppOf ``ToN.qSub && !e.isAppOf ``ToN.qMul && !e.isAppOf ``ToN.qNeg then
    for (aE, bE, pfAB) in subst do
      if ← withTransparency .instances (isDefEq aE e) then
        let (pSub, pfSub) ← normQExpr atomsRef bE subst (fuel - 1)
        return (pSub, ← mkQEqTransM pfAB pfSub)
  if e.isAppOfArity ``ToN.qOfPos 1 then
    let inner ← withTransparency .instances (whnf e.appArg!)
    if inner.isConstOf ``ToN.posOne then
      let c := (1, 1)
      let pf ← mkClosedQEq e (mkQMul (ratToQExpr c) (mkConst ``ToN.qOne))
      return ([(c, [])], pf)
    if inner.isAppOfArity ``ToN.posMul 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let pfStep := mkApp2 (mkConst ``ToN.qOfPos_mul) a b
      let (pSub, pfSub) ← normQExpr atomsRef (mkQMul (mkApp (mkConst ``ToN.qOfPos) a) (mkApp (mkConst ``ToN.qOfPos) b)) subst fuel
      return (pSub, ← mkQEqTransM pfStep pfSub)
    if inner.isAppOfArity ``ToN.posAdd 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let pfStep := mkApp2 (mkConst ``ToN.qOfPos_add) a b
      let (pSub, pfSub) ← normQExpr atomsRef (mkQAdd (mkApp (mkConst ``ToN.qOfPos) a) (mkApp (mkConst ``ToN.qOfPos) b)) subst fuel
      return (pSub, ← mkQEqTransM pfStep pfSub)
    if inner.isAppOfArity ``ToN.posInv 1 then
      let b := inner.appArg!
      return ← normQExpr atomsRef (mkApp (mkConst ``ToN.qInvPos) b) subst fuel
    if inner.isAppOfArity ``ToN.posDiv 2 then
      let a := inner.getAppArgs[0]!; let b := inner.getAppArgs[1]!
      let bInv := mkApp (mkConst ``ToN.posInv) b
      let pfStep := mkApp2 (mkConst ``ToN.qOfPos_mul) a bInv
      let (pSub, pfSub) ← normQExpr atomsRef (mkQMul (mkApp (mkConst ``ToN.qOfPos) a) (mkApp (mkConst ``ToN.qInvPos) b)) subst fuel
      return (pSub, ← mkQEqTransM pfStep pfSub)
    if inner.isAppOfArity ``ToN.posPow 2 then
      let base := inner.getAppArgs[0]!
      let exp ← whnf inner.getAppArgs[1]!
      if exp.isConstOf ``ToN.N.zero then
        return ← normQExpr atomsRef (mkConst ``ToN.qOne) subst fuel
      if exp.isAppOfArity ``ToN.N.succ 1 then
        let k := exp.appArg!
        let next := mkApp (mkConst ``ToN.qOfPos) (mkApp2 (mkConst ``ToN.posMul) (mkApp2 (mkConst ``ToN.posPow) base k) base)
        return ← normQExpr atomsRef next subst fuel
    -- Also unfold one-step `PosQ` wrapper definitions (e.g. `prodPosQ (.cons p ps)` → `posMul ...`)!
    if !inner.isFVar && !inner.isAppOf ``ToN.PosQ.mk && !inner.isAppOf ``ToN.posPow then
      if let some innerU ← unfoldDefinition? inner then
        let innerU ← whnfCore innerU
        if innerU != inner &&
           (innerU.isAppOf ``ToN.posMul || innerU.isAppOf ``ToN.posAdd ||
            innerU.isAppOf ``ToN.posDiv || innerU.isAppOf ``ToN.posInv ||
            innerU.isAppOf ``ToN.posPow || innerU.isConstOf ``ToN.posOne) then
          return ← normQExpr atomsRef (mkApp (mkConst ``ToN.qOfPos) innerU) subst fuel
  if e.isAppOfArity ``ToN.qAdd 2 then
    let args := e.getAppArgs
    let (p1, pf1) ← normQExpr atomsRef args[0]! subst fuel
    let (p2, pf2) ← normQExpr atomsRef args[1]! subst fuel
    let atoms ← atomsRef.get
    let (p3, pf3) ← certAddPoly atoms p1 p2
    return (p3, ← mkQEqTransM (← mkQAddCongrM pf1 pf2) pf3)
  if e.isAppOfArity ``ToN.qSub 2 then
    let args := e.getAppArgs
    let (p1, pf1) ← normQExpr atomsRef args[0]! subst fuel
    let (p2, pf2) ← normQExpr atomsRef args[1]! subst fuel
    let atoms ← atomsRef.get
    let (p2n, pfNeg) ← certNegPoly atoms p2
    let (p3, pf3) ← certAddPoly atoms p1 p2n
    let pf2Full ← mkQEqTransM (← mkQNegCongrM pf2) pfNeg
    return (p3, ← mkQEqTransM (← mkQAddCongrM pf1 pf2Full) pf3)
  if e.isAppOfArity ``ToN.qNeg 1 then
    let (p1, pf1) ← normQExpr atomsRef e.appArg! subst fuel
    let atoms ← atomsRef.get
    let (p1n, pfNeg) ← certNegPoly atoms p1
    return (p1n, ← mkQEqTransM (← mkQNegCongrM pf1) pfNeg)
  if e.isAppOfArity ``ToN.qMul 2 then
    let args := e.getAppArgs
    let (p1, pf1) ← normQExpr atomsRef args[0]! subst fuel
    let (p2, pf2) ← normQExpr atomsRef args[1]! subst fuel
    let atoms ← atomsRef.get
    let (p3, pf3) ← certMulPoly atoms p1 p2
    return (p3, ← mkQEqTransM (← mkQMulCongrM pf1 pf2) pf3)
  -- Closed rational constant?
  if !e.hasFVar then
    if let some r ← evalQ e then
      if r.1 == 0 then
        let pf ← mkClosedQEq e (mkConst ``ToN.qZero)
        return ([], pf)
      else
        let cE := ratToQExpr r
        let pf ← mkClosedQEq e (mkQMul cE (mkConst ``ToN.qOne))
        return ([(r, [])], pf)
  -- Non-atom stdlib wrapper (like `matDet`, `matTrace`, `cqNormSq`, `hNormSq`, `(matMul A B).a`)?
  if !e.isFVar && !e.isAppOf ``ToN.qInvPos && !e.isAppOf ``ToN.qOfPos && !e.isAppOf ``ToN.Q.mk then
    if e.isProj then
      if let some eP ← reduceProj? e then
        if eP != e then
          return ← normQExpr atomsRef eP subst fuel
    else if let some eU ← unfoldDefinition? e then
      if eU != e && !eU.isAppOf ``ToN.Q.mk then
        return ← normQExpr atomsRef eU subst fuel
  -- Opaque atom `v_i`: `v_i = 1 * v_i`
  let idx ← internAtom atomsRef e
  let atoms ← atomsRef.get
  let aE := atoms[idx]!
  let pf ← mkQEqSymmM (mkApp (mkConst ``ToN.qMul_one_left) aE)
  return ([((1, 1), [idx])], pf)

/-- Check if `pGoal` is a rational scalar multiple `r * pS` with `r > 0` (if `requirePos`) or `r ≠ 0`. -/
private def findRatRatio (pGoal pS : QPoly) (requirePos : Bool) : Option (Int × Nat) :=
  match pGoal, pS with
  | (cG, mG) :: _, (cS, mS) :: _ =>
    if mG == mS then
      match divRat cG cS with
      | some r => if !requirePos || r.1 > 0 then some r else none
      | none => none
    else none
  | _, _ => none

private def isQAtomExpr (e : Expr) : Bool :=
  !e.isAppOf ``ToN.qAdd && !e.isAppOf ``ToN.qSub && !e.isAppOf ``ToN.qMul &&
  !e.isAppOf ``ToN.qNeg && !e.isAppOf ``ToN.qSq && !e.isAppOf ``ToN.qDivPos &&
  !e.isConstOf ``ToN.qZero && !e.isConstOf ``ToN.qOne

/-- Extract orientable `qEq` atom-substitution rules `(atomE, rhsE, pf)` from local & extra facts. -/
private def extractQSubsts (extraFacts : Array (Expr × Expr)) : MetaM (Array (Expr × Expr × Expr)) := do
  let mut allFacts : Array (Expr × Expr) := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    allFacts := allFacts.push (ldecl.toExpr, ldecl.type)
  for ef in extraFacts do
    allFacts := allFacts.push ef
  let mut constSubst : Array (Expr × Expr × Expr) := #[]
  let mut otherSubst : Array (Expr × Expr × Expr) := #[]
  let isSimpleRHS (e : Expr) : Bool :=
    e.isConstOf ``ToN.qZero || e.isConstOf ``ToN.qOne ||
    (e.isAppOfArity ``ToN.qOfPos 1 && e.appArg!.isConstOf ``ToN.posOne)
  for (pf, ty) in allFacts do
    let lt ← peelLawWrapper ty
    if lt.isAppOfArity ``ToN.qEq 2 then
      let args := lt.getAppArgs
      let a ← withTransparency .instances (whnf args[0]!)
      let b ← withTransparency .instances (whnf args[1]!)
      if isQAtomExpr a && !(← withTransparency .instances (isDefEq a b)) then
        if isSimpleRHS b then constSubst := constSubst.push (a, b, pf)
        else otherSubst := otherSubst.push (a, b, pf)
      else if isQAtomExpr b && !(← withTransparency .instances (isDefEq a b)) then
        let pfS ← mkQEqSymmM pf
        if isSimpleRHS a then constSubst := constSubst.push (b, a, pfS)
        else otherSubst := otherSubst.push (b, a, pfS)
    else if lt.isAppOfArity ``ToN.posEq 2 then
      let args := lt.getAppArgs
      let a := mkApp (mkConst ``ToN.qOfPos) args[0]!
      let b := mkApp (mkConst ``ToN.qOfPos) args[1]!
      let qh ← mkAppM ``ToN.qEq_of_posEq #[pf]
      if !(← withTransparency .instances (isDefEq a b)) then
        if isSimpleRHS b then constSubst := constSubst.push (a, b, qh)
        else otherSubst := otherSubst.push (a, b, qh)
  return constSubst ++ otherSubst

/-- Folder 1 entry point: prove `qEq lhs rhs` by certified balance-sheet polynomial annihilation
    (pure ring identity, certified atom substitution, OR linear combination of zero-ideal facts!). -/
private def solveQPolyEq (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  try
    let atomsRef ← IO.mkRef (#[] : Array Expr)
    let (p1, pf1) ← normQExpr atomsRef lhs
    let (p2, pf2) ← normQExpr atomsRef rhs
    if p1 == p2 then
      let pf ← mkQEqTransM pf1 (← mkQEqSymmM pf2)
      mvarId.assign pf
      return true
    -- Pass 2: normalize with certified atom substitutions from local & structure `qEq`/`posEq` facts!
    let subst ← extractQSubsts extraFacts
    if !subst.isEmpty then
      let atomsRef2 ← IO.mkRef (#[] : Array Expr)
      let (p1s, pf1s) ← normQExpr atomsRef2 lhs subst
      let (p2s, pf2s) ← normQExpr atomsRef2 rhs subst
      if p1s == p2s then
        let pf ← mkQEqTransM pf1s (← mkQEqSymmM pf2s)
        mvarId.assign pf
        return true
    -- Pass 3: Check zero-ideal from local & extra `qEq` / `posEq` facts
    let goalDiff := mkQSub rhs lhs
    let (pGoal, pfGoal) ← normQExpr atomsRef goalDiff
    if pGoal.isEmpty then
      mvarId.assign (← mkAppM ``ToN.qEq_of_sub_eq_zero #[pfGoal])
      return true
    let mut allFacts : Array (Expr × Expr) := extraFacts
    let lctx ← getLCtx
    for ldecl in lctx do
      if !ldecl.isImplementationDetail then
        allFacts := allFacts.push (ldecl.toExpr, ldecl.type)
    let mut zeroPool : Array (Expr × Expr × QPoly × Expr) := #[]
    let addZero (zE zPf : Expr) (pool : Array (Expr × Expr × QPoly × Expr)) :
        MetaM (Array (Expr × Expr × QPoly × Expr)) := do
      let (pZ, pfZ) ← normQExpr atomsRef zE
      if pZ.isEmpty then return pool
      return pool.push (zE, zPf, pZ, pfZ)
    for (fv, rawTy) in allFacts do
      let lt ← peelLawWrapper rawTy
      if lt.isAppOfArity ``ToN.qEq 2 then
        let args := lt.getAppArgs
        let z1E := mkQSub args[1]! args[0]!
        let z1Pf ← mkAppM ``ToN.qSub_eq_zero_of_qEq #[fv]
        zeroPool ← addZero z1E z1Pf zeroPool
        let z2E := mkQSub args[0]! args[1]!
        let z2Pf ← mkAppM ``ToN.qSub_eq_zero_of_qEq #[← mkQEqSymmM fv]
        zeroPool ← addZero z2E z2Pf zeroPool
      else if lt.isAppOfArity ``ToN.posEq 2 then
        let args := lt.getAppArgs
        let qh ← mkAppM ``ToN.qEq_of_posEq #[fv]
        let qa := mkApp (mkConst ``ToN.qOfPos) args[0]!
        let qb := mkApp (mkConst ``ToN.qOfPos) args[1]!
        zeroPool ← addZero (mkQSub qb qa) (← mkAppM ``ToN.qSub_eq_zero_of_qEq #[qh]) zeroPool
        zeroPool ← addZero (mkQSub qa qb) (← mkAppM ``ToN.qSub_eq_zero_of_qEq #[← mkQEqSymmM qh]) zeroPool
    if zeroPool.isEmpty then return false
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let lt ← instantiateMVars ldecl.type
      if lt.isConstOf ``ToN.PosQ then
        let fv := ldecl.toExpr
        let hCanc := mkApp (mkConst ``ToN.qOfPos_inv_cancel) fv
        let zE := mkQSub (mkConst ``ToN.qOne) (mkQMul (mkApp (mkConst ``ToN.qOfPos) fv) (mkApp (mkConst ``ToN.qInvPos) fv))
        zeroPool ← addZero zE (← mkAppM ``ToN.qSub_eq_zero_of_qEq #[hCanc]) zeroPool
    let atoms ← atomsRef.get
    let closeFromZero (zPf normZ : Expr) : MetaM Bool := do
      let pfGoalZero ← mkQEqTransM pfGoal (← mkQEqTransM (← mkQEqSymmM normZ) zPf)
      mvarId.assign (← mkAppM ``ToN.qEq_of_sub_eq_zero #[pfGoalZero])
      return true
    for (zE, zPf, pZ, normZ) in zeroPool do
      if pZ == pGoal then
        return ← closeFromZero zPf normZ
      if let some r := findRatRatio pGoal pZ false then
        let (pScaled, pfScaled) ← certMulTermPoly atoms r [] pZ
        if pScaled == pGoal then
          let rE := mkQMul (ratToQExpr r) (mkConst ``ToN.qOne)
          let zScaledPf' := mkApp3 (mkConst ``ToN.qEq_mul_zero_right) rE zE zPf
          let normScaled ← mkQEqTransM (← mkQMulCongrM (mkQEqRefl rE) normZ) pfScaled
          return ← closeFromZero zScaledPf' normScaled
    for i in [:zeroPool.size] do
      let (_, z1Pf, p1Z, n1Z) := zeroPool[i]!
      for j in [i:zeroPool.size] do
        let (_, z2Pf, p2Z, n2Z) := zeroPool[j]!
        let (p12, pf12) ← certAddPoly atoms p1Z p2Z
        if p12 == pGoal then
          let sumPf ← mkAppM ``ToN.qEq_add_zero_zero #[z1Pf, z2Pf]
          let normSum ← mkQEqTransM (← mkQAddCongrM n1Z n2Z) pf12
          return ← closeFromZero sumPf normSum
    return false
  catch _ => return false

-- ----------------------------------------------------------------------------
-- 3C. FOLDER 2: Certified Zero-Axiom `Q` Positive-Cone Inequality Folder
--     Automatically solves `qLe lhs rhs` AND `qLt lhs rhs` from linear/scaled
--     combinations of local hypotheses (`star_annihilation_squeeze`,
--     `level_pays_excess`, `height_per_row`, `window_squeeze`,
--     `prime_error_from_star_and_window`, `qHalf_lt_midpoint`, etc.)
-- ----------------------------------------------------------------------------

private structure NonnegSlack where
  expr : Expr
  proof : Expr   -- `qNonneg expr` (or `qPos expr` when `isStrict = true`)
  poly : QPoly
  normPf : Expr  -- `qEq expr (polyToExpr poly)`
  isStrict : Bool
  deriving Inhabited

private def collectSlackPools (atomsRef : IO.Ref (Array Expr)) (pGoal : QPoly)
    (extraFacts : Array (Expr × Expr) := #[]) :
    MetaM (Array NonnegSlack) := do
  let lctx ← getLCtx
  let mut nonnegScalars : Array (Expr × Expr × Bool) := #[]  -- `(c, qNonneg/qPos c, isPos)`
  let mut posScalars : Array (Expr × Expr) := #[]            -- `(d, qPos d)`
  let mut baseSlacks : Array (Expr × Expr × Bool) := #[]     -- `(S, pf, isStrict)`

  -- Add `qSq_nonneg v_i` for any squared atom appearing in `pGoal` (e.g. `cqNormSq z = z.re² + z.im² ≥ 0`!)
  let atoms0 ← atomsRef.get
  for (c, m) in pGoal do
    if c.1 > 0 then
      match m with
      | [i, j] =>
        if i == j then
          let aE := atoms0[i]!
          baseSlacks := baseSlacks.push (mkApp (mkConst ``ToN.qSq) aE, mkApp (mkConst ``ToN.qSq_nonneg) aE, false)
      | _ => pure ()

  let mut allFacts : Array (Expr × Expr) := #[]
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      allFacts := allFacts.push (ldecl.toExpr, ldecl.type)
  for ef in extraFacts do
    allFacts := allFacts.push ef

  for (fv, rawTy) in allFacts do
    let ltype ← peelLawWrapper rawTy
    if ltype.isAppOfArity ``ToN.qNonneg 1 then
      let c := ltype.appArg!
      nonnegScalars := nonnegScalars.push (c, fv, false)
      baseSlacks := baseSlacks.push (c, fv, false)
    else if ltype.isAppOfArity ``ToN.qPos 1 then
      let d := ltype.appArg!
      posScalars := posScalars.push (d, fv)
      nonnegScalars := nonnegScalars.push (d, fv, true)
      baseSlacks := baseSlacks.push (d, fv, true)
    else if ltype.isAppOfArity ``ToN.qLe 2 then
      let args := ltype.getAppArgs
      let a := args[0]!; let b := args[1]!
      if a.isConstOf ``ToN.qZero then
        nonnegScalars := nonnegScalars.push (b, fv, false)
        baseSlacks := baseSlacks.push (b, fv, false)
      else
        baseSlacks := baseSlacks.push (mkQSub b a, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[fv], false)
    else if ltype.isAppOfArity ``ToN.qLt 2 then
      let args := ltype.getAppArgs
      let a := args[0]!; let b := args[1]!
      if a.isConstOf ``ToN.qZero then
        posScalars := posScalars.push (b, fv)
        nonnegScalars := nonnegScalars.push (b, fv, true)
        baseSlacks := baseSlacks.push (b, fv, true)
      else
        baseSlacks := baseSlacks.push (mkQSub b a, ← mkAppM ``ToN.qPos_sub_of_qLt #[fv], true)
    else if ltype.isAppOfArity ``ToN.qEq 2 then
      let args := ltype.getAppArgs
      let a := args[0]!; let b := args[1]!
      let h1 ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[fv]]
      let h2 ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[← mkQEqSymmM fv]]
      baseSlacks := baseSlacks.push (mkQSub b a, h1, false)
      baseSlacks := baseSlacks.push (mkQSub a b, h2, false)
    else if ltype.isAppOfArity ``ToN.posLe 2 then
      let args := ltype.getAppArgs
      let qa := mkApp (mkConst ``ToN.qOfPos) args[0]!
      let qb := mkApp (mkConst ``ToN.qOfPos) args[1]!
      let hLe ← mkAppM ``ToN.qLe_of_posLe #[fv]
      baseSlacks := baseSlacks.push (mkQSub qb qa, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[hLe], false)
    else if ltype.isAppOfArity ``ToN.posEq 2 then
      let args := ltype.getAppArgs
      let qa := mkApp (mkConst ``ToN.qOfPos) args[0]!
      let qb := mkApp (mkConst ``ToN.qOfPos) args[1]!
      let qh ← mkAppM ``ToN.qEq_of_posEq #[fv]
      baseSlacks := baseSlacks.push (mkQSub qb qa, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[qh]], false)
      baseSlacks := baseSlacks.push (mkQSub qa qb, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[← mkAppM ``ToN.qLe_of_eq #[← mkQEqSymmM qh]], false)
    if ltype.isConstOf ``ToN.PosQ then
      let qPosE := mkApp (mkConst ``ToN.qOfPos) fv
      let qPosPf := mkApp (mkConst ``ToN.qPos_ofPos) fv
      let qInvE := mkApp (mkConst ``ToN.qInvPos) fv
      let qInvPf := mkApp (mkConst ``ToN.qPos_ofPos) (mkApp (mkConst ``ToN.posInv) fv)
      nonnegScalars := nonnegScalars.push (qPosE, qPosPf, true)
      nonnegScalars := nonnegScalars.push (qInvE, qInvPf, true)
      baseSlacks := baseSlacks.push (qPosE, qPosPf, true)
      baseSlacks := baseSlacks.push (qInvE, qInvPf, true)

  -- Also extract positive `qOfPos p` scalars for any `qOfPos p` atom already in `atoms0`!
  for aE in atoms0 do
    if aE.isAppOfArity ``ToN.qOfPos 1 then
      let p := aE.appArg!
      nonnegScalars := nonnegScalars.push (aE, mkApp (mkConst ``ToN.qPos_ofPos) p, true)

  -- Positive-factor cancellation (`qLe (d * A) (d * B)` + `qPos d` ⇒ `qLe A B`)!
  for (fv, rawTy) in allFacts do
    let ltype ← peelLawWrapper rawTy
    if ltype.isAppOfArity ``ToN.qLe 2 then
      let args := ltype.getAppArgs
      let aW ← withTransparency .instances (whnf args[0]!)
      let bW ← withTransparency .instances (whnf args[1]!)
      if aW.isAppOfArity ``ToN.qMul 2 && bW.isAppOfArity ``ToN.qMul 2 then
        let aArgs := aW.getAppArgs; let bArgs := bW.getAppArgs
        for (d, hd) in posScalars do
          if (← withTransparency .instances (isDefEq aArgs[0]! d)) &&
             (← withTransparency .instances (isDefEq bArgs[0]! d)) then
            let hCanc ← mkAppM ``ToN.qLe_mul_pos_cancel_left #[hd, fv]
            baseSlacks := baseSlacks.push (mkQSub bArgs[1]! aArgs[1]!, ← mkAppM ``ToN.qNonneg_sub_of_qLe #[hCanc], false)

  let toNonnegPf (pf : Expr) (isStrict : Bool) : MetaM Expr :=
    if isStrict then mkAppM ``ToN.qNonneg_of_qPos #[pf] else return pf

  -- Add pairwise products of non-negative scalars (e.g. `tops * m`, `tops * a`)
  let baseScalarCount := nonnegScalars.size
  if baseScalarCount <= 6 then
    for i in [:baseScalarCount] do
      for j in [i:baseScalarCount] do
        let (c1, h1, s1) := nonnegScalars[i]!
        let (c2, h2, s2) := nonnegScalars[j]!
        if s1 && s2 then
          nonnegScalars := nonnegScalars.push (mkQMul c1 c2, ← mkAppM ``ToN.qPos_mul_pos #[h1, h2], true)
        else
          let h1n ← toNonnegPf h1 s1; let h2n ← toNonnegPf h2 s2
          nonnegScalars := nonnegScalars.push (mkQMul c1 c2, ← mkAppM ``ToN.qMul_nonneg_both #[h1n, h2n], false)

  let mut pool : Array NonnegSlack := #[]
  for (sE, sPf, isSt) in baseSlacks do
    let sE ← zetaReduce sE
    let (p, pf) ← normQExpr atomsRef sE
    if !p.isEmpty then
      pool := pool.push ⟨sE, sPf, p, pf, isSt⟩
  let basePoolSize := pool.size
  for i in [:basePoolSize] do
    let base := pool[i]!
    for (c, hc, cPos) in nonnegScalars do
      let scaledE := mkQMul c base.expr
      let (scaledPf, isSt) ←
        if cPos && base.isStrict then
          pure (← mkAppM ``ToN.qPos_mul_pos #[hc, base.proof], true)
        else
          pure (← mkAppM ``ToN.qMul_nonneg_both #[← toNonnegPf hc cPos, ← toNonnegPf base.proof base.isStrict], false)
      let (p, pf) ← normQExpr atomsRef scaledE
      if !p.isEmpty then
        pool := pool.push ⟨scaledE, scaledPf, p, pf, isSt⟩
  return pool

private def slackNonnegPf (s : NonnegSlack) : MetaM Expr :=
  if s.isStrict then mkAppM ``ToN.qNonneg_of_qPos #[s.proof] else return s.proof

private def solveQPolyLe (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  try
    let lhs ← zetaReduce lhs
    let rhs ← zetaReduce rhs
    let subst ← extractQSubsts extraFacts
    let atomsRef ← IO.mkRef (#[] : Array Expr)
    let goalSlack := mkQSub rhs lhs
    let (pGoal, pfGoal) ← normQExpr atomsRef goalSlack subst
    -- Case 0: `rhs - lhs = 0` or closed constant `≥ 0`
    if pGoal.isEmpty then
      let pfNonneg ← mkAppM ``ToN.qNonneg_of_eq #[← mkQEqSymmM pfGoal, mkApp (mkConst ``ToN.qLe_refl) (mkConst ``ToN.qZero)]
      mvarId.assign (← mkAppM ``ToN.qLe_of_qNonneg_sub #[pfNonneg])
      return true
    match pGoal with
    | [(c, [])] =>
      if c.1 >= 0 then
        let cE := mkQMul (ratToQExpr c) (mkConst ``ToN.qOne)
        let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) (mkConst ``ToN.qZero) cE) (mkConst ``Bool.true)
        let hC ← mkAppM ``ToN.qLe_of_dec #[hDec]
        let pfNonneg ← mkAppM ``ToN.qNonneg_of_eq #[← mkQEqSymmM pfGoal, hC]
        mvarId.assign (← mkAppM ``ToN.qLe_of_qNonneg_sub #[pfNonneg])
        return true
    | _ => pure ()

    let pool ← collectSlackPools atomsRef pGoal extraFacts
    let atoms ← atomsRef.get
    let closeFromSum (sPf pfS : Expr) : MetaM Bool := do
      let pfEq ← mkQEqTransM pfS (← mkQEqSymmM pfGoal)
      let pfGoalNn ← mkAppM ``ToN.qNonneg_of_eq #[pfEq, sPf]
      mvarId.assign (← mkAppM ``ToN.qLe_of_qNonneg_sub #[pfGoalNn])
      return true

    -- 1-slack match OR positive rational scalar multiple (`r * s = goal`)
    for s1 in pool do
      if s1.poly == pGoal then
        return ← closeFromSum (← slackNonnegPf s1) s1.normPf
      if let some r := findRatRatio pGoal s1.poly true then
        let (pScaled, pfScaled) ← certMulTermPoly atoms r [] s1.poly
        if pScaled == pGoal then
          let rE := mkQMul (ratToQExpr r) (mkConst ``ToN.qOne)
          let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) (mkConst ``ToN.qZero) rE) (mkConst ``Bool.true)
          let hrNn ← mkAppM ``ToN.qLe_of_dec #[hDec]
          let sPf ← mkAppM ``ToN.qMul_nonneg_both #[hrNn, ← slackNonnegPf s1]
          let normS ← mkQEqTransM (← mkQMulCongrM (mkQEqRefl rE) s1.normPf) pfScaled
          return ← closeFromSum sPf normS

    -- 2-slack sum (`level_pays_excess`, `height_per_row`, `cqNormSq_nonneg`, `katz_iter_jet_bound`!)
    for i in [:pool.size] do
      let s1 := pool[i]!
      for j in [i:pool.size] do
        let s2 := pool[j]!
        let (p12, pf12) ← certAddPoly atoms s1.poly s2.poly
        if p12 == pGoal then
          let sumPf ← mkAppM ``ToN.qAdd_nonneg #[← slackNonnegPf s1, ← slackNonnegPf s2]
          let normSum ← mkQEqTransM (← mkQAddCongrM s1.normPf s2.normPf) pf12
          return ← closeFromSum sumPf normSum

    -- 3-slack sum (`window_squeeze`, `prime_error_from_star_and_window`!)
    let mut rel : Array NonnegSlack := #[]
    for s in pool do
      if rel.size < 24 then rel := rel.push s
    for i in [:rel.size] do
      let s1 := rel[i]!
      for j in [i+1:rel.size] do
        let s2 := rel[j]!
        let (p12, pf12) ← certAddPoly atoms s1.poly s2.poly
        for k in [j+1:rel.size] do
          let s3 := rel[k]!
          let (p123, pf123) ← certAddPoly atoms p12 s3.poly
          if p123 == pGoal then
            let sum12Pf ← mkAppM ``ToN.qAdd_nonneg #[← slackNonnegPf s1, ← slackNonnegPf s2]
            let sum123Pf ← mkAppM ``ToN.qAdd_nonneg #[sum12Pf, ← slackNonnegPf s3]
            let norm12 ← mkQEqTransM (← mkQAddCongrM s1.normPf s2.normPf) pf12
            let norm123 ← mkQEqTransM (← mkQAddCongrM norm12 s3.normPf) pf123
            return ← closeFromSum sum123Pf norm123

    return false
  catch _ => return false

/-- Folder 2B: Certified strict inequality solver (`qLt lhs rhs` ⇔ `qPos (rhs - lhs)`). -/
private def solveQPolyLt (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  try
    let atomsRef ← IO.mkRef (#[] : Array Expr)
    let goalSlack := mkQSub rhs lhs
    let (pGoal, pfGoal) ← normQExpr atomsRef goalSlack
    match pGoal with
    | [(c, [])] =>
      if c.1 > 0 then
        let cE := mkQMul (ratToQExpr c) (mkConst ``ToN.qOne)
        let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) cE (mkConst ``ToN.qZero)) (mkConst ``Bool.false)
        let hPos ← mkAppM ``ToN.qPos_of_dec #[hDec]
        let pfGoalPos ← mkAppM ``ToN.qPos_of_eq #[← mkQEqSymmM pfGoal, hPos]
        mvarId.assign (← mkAppM ``ToN.qLt_of_qPos_sub #[pfGoalPos])
        return true
    | _ => pure ()

    let pool ← collectSlackPools atomsRef pGoal extraFacts
    let atoms ← atomsRef.get
    let closeFromPos (sPosPf pfS : Expr) : MetaM Bool := do
      let pfEq ← mkQEqTransM pfS (← mkQEqSymmM pfGoal)
      let pfGoalPos ← mkAppM ``ToN.qPos_of_eq #[pfEq, sPosPf]
      mvarId.assign (← mkAppM ``ToN.qLt_of_qPos_sub #[pfGoalPos])
      return true

    for s1 in pool do
      if !s1.isStrict then continue
      if s1.poly == pGoal then
        return ← closeFromPos s1.proof s1.normPf
      if let some r := findRatRatio pGoal s1.poly true then
        let (pScaled, pfScaled) ← certMulTermPoly atoms r [] s1.poly
        if pScaled == pGoal then
          let rE := mkQMul (ratToQExpr r) (mkConst ``ToN.qOne)
          let hDec ← mkClosedPEq (mkApp2 (mkConst ``ToN.qLeDec) rE (mkConst ``ToN.qZero)) (mkConst ``Bool.false)
          let hrPos ← mkAppM ``ToN.qPos_of_dec #[hDec]
          let sPf ← mkAppM ``ToN.qPos_mul_pos #[hrPos, s1.proof]
          let normS ← mkQEqTransM (← mkQMulCongrM (mkQEqRefl rE) s1.normPf) pfScaled
          return ← closeFromPos sPf normS

    for i in [:pool.size] do
      let s1 := pool[i]!
      if !s1.isStrict then continue
      for j in [:pool.size] do
        let s2 := pool[j]!
        let (p12, pf12) ← certAddPoly atoms s1.poly s2.poly
        if p12 == pGoal then
          let sumPf ← mkAppM ``ToN.qPos_add_nonneg #[s1.proof, ← slackNonnegPf s2]
          let normSum ← mkQEqTransM (← mkQAddCongrM s1.normPf s2.normPf) pf12
          return ← closeFromPos sumPf normSum

    return false
  catch _ => return false

-- ----------------------------------------------------------------------------
-- 3D. FOLDER 3: Certified `PosQ` Multiplicative / Order Normalizer
--     Reduces `posEq`/`posLe` directly to Folders 1 & 2 via `qOfPos`!
-- ----------------------------------------------------------------------------

private def solvePosQEq (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  let qa := mkApp (mkConst ``ToN.qOfPos) lhs
  let qb := mkApp (mkConst ``ToN.qOfPos) rhs
  let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) qa qb)
  if ← solveQPolyEq mSub.mvarId! qa qb extraFacts then
    let pfSub ← instantiateMVars mSub
    mvarId.assign (← mkAppM ``ToN.posEq_of_qEq #[pfSub])
    return true
  return false

private def solvePosQLe (mvarId : MVarId) (lhs rhs : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  if lhs.hasMVar || rhs.hasMVar then return false
  let qa := mkApp (mkConst ``ToN.qOfPos) lhs
  let qb := mkApp (mkConst ``ToN.qOfPos) rhs
  let mSub ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qLe) qa qb)
  if ← solveQPolyLe mSub.mvarId! qa qb extraFacts then
    let pfSub ← instantiateMVars mSub
    mvarId.assign (← mkAppM ``ToN.posLe_of_qLe #[pfSub])
    return true
  return false

-- ----------------------------------------------------------------------------
-- 3E. Structure-Law Harvester, Core Matching, Rules, Congruence, Unpacking & Induction
-- ----------------------------------------------------------------------------

/-- Recursively harvest `Prop`-typed fields of any structure variable in scope (depth ≤ 2). -/
private partial def harvestStructProps (depth : Nat) (e : Expr) (ty : Expr)
    (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return acc
  let tyW ← withTransparency .instances (whnf ty)
  let some structName := tyW.getAppFn.constName? | return acc
  let env ← getEnv
  if !isStructure env structName then return acc
  -- Skip low-level arithmetic/logic structures (`Q`, `Z`, `PosQ`, `CQ`, `HQ`, `PAnd`, `PExists`)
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

/-- Collect all `Prop`-typed fields from structure variables in the current local context. -/
private def collectStructureProps : MetaM (Array (Expr × Expr)) := do
  let lctx ← getLCtx
  let mut out : Array (Expr × Expr) := #[]
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if !(← isProp ty) then
      out ← harvestStructProps 2 ldecl.toExpr ty out
  return out

/-- Recursively unpack `PAnd` (and `def`s unfolding to `PAnd` like `matEq`, `cqEq`, `realEq`)
    inside an array of ground `(pf, ty)` facts. -/
private partial def unpackGroundFact (depth : Nat) (pf : Expr) (ty : Expr)
    (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  if depth == 0 then return acc.push (pf, ty)
  let ty ← instantiateMVars ty
  let tyW ← if ty.isAppOf ``ToN.PAnd then pure ty
            else if !ty.isAppOf ``ToN.qEq && !ty.isAppOf ``ToN.qLe && !ty.isAppOf ``ToN.qLt &&
                    !ty.isAppOf ``ToN.posEq && !ty.isAppOf ``ToN.posLe && !ty.isAppOf ``ToN.PEq &&
                    !ty.isAppOf ``ToN.HeightLe && !ty.isForall then
              whnf ty
            else pure ty
  if tyW.isAppOfArity ``ToN.PAnd 2 then
    let args := tyW.getAppArgs
    let pfL := mkApp3 (mkConst ``ToN.pAnd_left) args[0]! args[1]! pf
    let pfR := mkApp3 (mkConst ``ToN.pAnd_right) args[0]! args[1]! pf
    let acc1 ← unpackGroundFact (depth - 1) pfL args[0]! acc
    return ← unpackGroundFact (depth - 1) pfR args[1]! acc1
  return acc.push (pf, ty)

/-- Collect non-prop, non-sort subterms of an expression (for subterm-driven structure law matching). -/
private partial def collectSubterms (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  if acc.size >= 160 || e.hasLooseBVars then return acc
  let mut out := acc
  let eTy ← inferType e
  if !(← isProp eTy) && !e.isSort && !eTy.isSort then
    out := out.push e
  match e with
  | .app f a =>
    out ← collectSubterms f out
    out ← collectSubterms a out
  | .proj _ _ s =>
    out ← collectSubterms s out
  | _ => pure ()
  return out

private def tryClosePEqRefl (mvarId : MVarId) (target : Expr) : MetaM Bool := do
  if target.isAppOfArity ``ToN.PEq 3 then
    let args := target.getAppArgs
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

private def safePEqDefEq (a b : Expr) : MetaM Bool := do
  if (a.isAppOf ``ToN.qLeDec || b.isAppOf ``ToN.qLeDec) && (a.hasFVar || b.hasFVar) then
    return false
  if ← withTransparency .instances (isDefEq a b) then return true
  isDefEq a b

private def tryCloseFromContext (mvarId : MVarId) (target : Expr)
    (extraFacts : Array (Expr × Expr) := #[]) : MetaM Bool := do
  let isPEqTarget := target.isAppOfArity ``ToN.PEq 3
  let matchTy (t : Expr) : MetaM Bool := do
    if ← withTransparency .instances (isDefEq t target) then return true
    if isPEqTarget && t.isAppOfArity ``ToN.PEq 3 then
      return ← safePEqDefEq t target
    return false
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ltype ← instantiateMVars ldecl.type
    if ← matchTy ltype then
      mvarId.assign ldecl.toExpr
      return true
    let ltypeP ← peelLawWrapper ltype
    if ltypeP != ltype then
      if ← matchTy ltypeP then
        mvarId.assign ldecl.toExpr
        return true
    if ltypeP.isConstOf ``ToN.PFalse then
      mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target ldecl.toExpr)
      return true
  for (pf, ty) in extraFacts do
    let ty ← instantiateMVars ty
    if ← matchTy ty then
      mvarId.assign pf
      return true
    let tyP ← peelLawWrapper ty
    if tyP != ty then
      if ← matchTy tyP then
        mvarId.assign pf
        return true
    if tyP.isConstOf ``ToN.PFalse then
      mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target pf)
      return true
  return false

private def isUnpackableLogicDef (t : Expr) : Bool :=
  !t.isAppOf ``ToN.qLe && !t.isAppOf ``ToN.qLt && !t.isAppOf ``ToN.qNonneg &&
  !t.isAppOf ``ToN.qPos && !t.isAppOf ``ToN.nLe && !t.isAppOf ``ToN.nLt &&
  !t.isAppOf ``ToN.posLe && !t.isAppOf ``ToN.HeightLe && !t.isAppOf ``ToN.qEq &&
  !t.isAppOf ``ToN.posEq && !t.isAppOf ``ToN.PEq && !t.isForall && !isUnfoldableWrapper t

private partial def matchPropPremisesFromCtx (propMvars : Array MVarId) (idx : Nat)
    (extraFacts : Array (Expr × Expr) := #[]) (extraFirst : Bool := false) (skipArith : Bool := false) :
    MetaM (Option (Array MVarId)) := do
  if idx >= propMvars.size then
    return some #[]
  let mId := propMvars[idx]!
  if ← mId.isAssigned then
    return ← matchPropPremisesFromCtx propMvars (idx + 1) extraFacts extraFirst skipArith
  let mvType ← instantiateMVars (← mId.getType)
  if skipArith && (mvType.isAppOf ``ToN.qLt || mvType.isAppOf ``ToN.qLe || mvType.isAppOf ``ToN.posLe) then
    match ← matchPropPremisesFromCtx propMvars (idx + 1) extraFacts extraFirst skipArith with
    | some rest => return some (#[mId] ++ rest)
    | none => return none
  let mut cands : Array (Expr × Expr) := #[]
  if extraFirst then
    cands := extraFacts
  let lctx ← getLCtx
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      cands := cands.push (ldecl.toExpr, ldecl.type)
  if !extraFirst then
    for ef in extraFacts do
      cands := cands.push ef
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

/-- Match rule conclusion against `target` and match obvious `Prop` premises from context,
    deferring final check of remaining non-`Prop` mvars until AFTER subgoals are solved
    (so rules like `qHalf_lt_midpoint`, `midpoint_lt_self`, `heightLe_mul` unify witnesses!). -/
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
  if !(← withTransparency .instances (isDefEq concl target)) then
    return none
  for i in [:mvars.size] do
    if binderInfos[i]! == .instImplicit then
      let mv := mvars[i]!
      if !(← mv.mvarId!.isAssigned) then
        let mvType ← instantiateMVars (← mv.mvarId!.getType)
        match ← trySynthInstance mvType with
        | .some inst => mv.mvarId!.assign inst
        | _ => pure ()
  let mut propPremises : Array MVarId := #[]
  for mv in mvars do
    let mId := mv.mvarId!
    if !(← mId.isAssigned) then
      let mvType ← instantiateMVars (← mId.getType)
      if ← isProp mvType then
        propPremises := propPremises.push mId
  let some subgoals ← matchPropPremisesFromCtx propPremises 0 extraFacts extraFirst skipArith | return none
  -- Bound deferred witness search: never leave unassigned function-typed mvars,
  -- at most 1 unassigned scalar non-Prop mvar (or up to 3 for `PFalse` contradiction rules!),
  -- and never introduce new unassigned mvars when `target.hasMVar`!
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
  let pf ← instantiateMVars (mkAppN fn mvars)
  mvarId.assign pf
  return true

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
  ``ToN.hecke3_hecke5_commute
]

/-- Unpack any `PAnd` or `PExists` (including wrappers like `matEq`, `cqEq`, `realEq`,
    `realLt`, `IsCoboundary`) directly via `pAnd_left`/`pAnd_right` and `PExists.rec` (Folder 5)! -/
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
          let recApp := mkApp5 (mkConst ``ToN.PExists.rec lvls) α pred motive mNew ldecl.toExpr
          mvarId.assign recApp
          let (_, m1) ← mNew.mvarId!.intro1
          let (_, m2) ← m1.intro1
          let m3 ← m2.tryClear ldecl.fvarId
          return ← unpackContext m3 (seen.push ldecl.fvarId)
        catch _ => restoreState s
    return mvarId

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

/-- Reduce constructor-driven recursive applications inside a term (e.g., `nAdd a (.succ k)` → `.succ (nAdd a k)`,
    `iterKatz J (.succ k) v` → `J.katzD (iterKatz J k v)`, `primeSumScaled ... (.cons ...)` → `qAdd ...`)
    WITHOUT unfolding Kernel relation/ring primitives! -/
private partial def reduceCtorApps (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e with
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
         name != ``ToN.posMul && name != ``ToN.posAdd && name != ``ToN.posDiv &&
         name != ``ToN.posInv && name != ``ToN.Q.mk && name != ``ToN.Z.mk &&
         name != ``ToN.PosQ.mk && name != ``ToN.qLeDec && name != ``ToN.nLeDec &&
         !isUnfoldableWrapper e' then
        let env ← getEnv
        let hasCtorArg := args.any fun a =>
          match a.getAppFn.constName? with
          | some cn => match env.find? cn with | some (.ctorInfo _) => true | _ => false
          | none => false
        if hasCtorArg then
          if let some u ← unfoldDefinition? e' then
            let u ← whnfCore u
            if u != e' then
              return ← reduceCtorApps u
    return e'
  | .proj s i v =>
    let v' ← reduceCtorApps v
    let p := Expr.proj s i v'
    if let some p' ← reduceProj? p then return ← reduceCtorApps p'
    return p
  | _ => return e

/-- Instantiate structure-field `Prop` laws (and local quantified hyps / `@[ton]` ground eqs) relevant to `target`
    via premise matching (`S.zeta_to_principal s hZ`) or head-filtered subterm matching (`D.seesaw_adjoint`,
    `A.embed_vol`, `A.wallet.product_formula`, `R.rho_mul`, `I.img_comp`, `J.katzD_divisibility`, `hEProd`),
    unpacking any `PAnd` results into ground `(pf, ty)` facts! -/
private def harvestGroundStructFacts (target : Expr) (structProps : Array (Expr × Expr))
    (solvePremise : MVarId → MetaM Bool) : MetaM (Array (Expr × Expr)) := do
  let mut ground : Array (Expr × Expr) := #[]
  let mut subterms ← collectSubterms target #[]
  -- Also include subterms of any `qEq`/`posEq`/`qLe`/`posLe` local hypotheses,
  -- and collect local quantified hypotheses (e.g. `hEProd : (L : PList ...) → posLe ...`)
  let mut localQuant : Array (Expr × Expr) := #[]
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let lt ← instantiateMVars ldecl.type
    if lt.isAppOf ``ToN.qEq || lt.isAppOf ``ToN.posEq || lt.isAppOf ``ToN.qLe || lt.isAppOf ``ToN.posLe then
      subterms ← collectSubterms lt subterms
    else if ← isProp lt then
      let ltW ← if lt.isForall then pure lt else if isUnpackableLogicDef lt then whnf lt else pure lt
      if ltW.isForall then
        localQuant := localQuant.push (ldecl.toExpr, ltW)

  let tryInstantiate (fn fnType : Expr) (subs : Array Expr) (acc : Array (Expr × Expr)) :
      MetaM (Array (Expr × Expr)) := do
    let fnType ← instantiateMVars fnType
    if !fnType.isForall then
      return ← unpackGroundFact 4 fn fnType acc
    let mut out := acc
    -- (a) Premise-driven forward chaining (e.g. `S.zeta_to_principal s hZ`, `P.patching_bound d hFree`)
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
              let pf ← instantiateMVars (mkAppN fn mvars)
              let cInst ← instantiateMVars concl
              out ← unpackGroundFact 4 pf cInst out
    catch _ => pure ()
    restoreState s1

    -- (b) Subterm-driven matching on binary relation conclusions (`qEq`, `posEq`, `qLe`, `posLe`, `PEq`, `matEq`, `cqEq`)
    let tryMatchEndpoint (onLhs : Bool) (sub : Expr) (curAcc : Array (Expr × Expr)) :
        MetaM (Array (Expr × Expr)) := do
      let s ← saveState
      try
        let (mvars, binderInfos, concl) ← forallMetaTelescope fnType
        let conclP ← peelLawWrapper concl
        let mut endpoint? : Option Expr := none
        if conclP.isAppOfArity ``ToN.qEq 2 || conclP.isAppOfArity ``ToN.posEq 2 ||
           conclP.isAppOfArity ``ToN.qLe 2 || conclP.isAppOfArity ``ToN.posLe 2 then
          let a := conclP.getAppArgs
          endpoint? := some (if onLhs then a[0]! else a[1]!)
        else if conclP.isAppOfArity ``ToN.PEq 3 then
          let a := conclP.getAppArgs
          endpoint? := some (if onLhs then a[1]! else a[2]!)
        else if conclP.getAppArgs.size == 2 && !conclP.isAppOf ``ToN.PAnd && !conclP.isAppOf ``ToN.POr then
          let a := conclP.getAppArgs
          endpoint? := some (if onLhs then a[0]! else a[1]!)
        if let some ep := endpoint? then
          if (← sameHeadQuickM ep sub) && (← withTransparency .instances (isDefEq ep sub)) then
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
            if let some rem ← matchPropPremisesFromCtx propMvars 0 curAcc then
              let mut allPropsOk := true
              for sg in rem do
                if !(← solvePremise sg) then allPropsOk := false; break
              if allPropsOk then
                let mut allOk := true
                for mv in mvars do
                  if !(← mv.mvarId!.isAssigned) then allOk := false; break
                if allOk then
                  let pf ← instantiateMVars (mkAppN fn mvars)
                  let cInst ← instantiateMVars concl
                  let res ← unpackGroundFact 4 pf cInst curAcc
                  restoreState s
                  return res
      catch _ => pure ()
      restoreState s
      return curAcc

    for sub in subs do
      if out.size >= 24 then break
      let before := out.size
      out ← tryMatchEndpoint true sub out
      if out.size == before then
        out ← tryMatchEndpoint false sub out
    return out

  -- Pass 1: match against subterms of `target`
  for (fn, fnType) in structProps do
    if ground.size >= 24 then break
    ground ← tryInstantiate fn fnType subterms ground
  for (fn, fnType) in localQuant do
    if ground.size >= 26 then break
    ground ← tryInstantiate fn fnType subterms ground
  -- Also match registered `@[ton]` equality rules (and premise-free `qLe`/`posLe` rules like `realLe_refl`!)
  let env ← getEnv
  let extRules := tonRulesExt.getState env
  let tryExtRulesOn (subs : Array Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
    let mut out := acc
    for idx in [:extRules.size] do
      if out.size >= 38 then break
      let declName := extRules[extRules.size - 1 - idx]!
      try
        let fn ← mkConstWithFreshMVarLevels declName
        let fnType ← inferType fn
        let (mvars, _, concl) ← forallMetaTelescope fnType
        let conclP ← peelLawWrapper concl
        if conclP.isAppOfArity ``ToN.posEq 2 || conclP.isAppOfArity ``ToN.qEq 2 then
          out ← tryInstantiate fn fnType subs out
        else
          -- Only harvest `qLe`/`posLe` `@[ton]` rules that have ZERO `Prop` premises (e.g. `realLe_refl`!)
          let mut hasPropPrem := false
          for mv in mvars do
            if ← isProp (← instantiateMVars (← mv.mvarId!.getType)) then
              hasPropPrem := true; break
          if !hasPropPrem then
            if conclP.isAppOfArity ``ToN.qLe 2 || conclP.isAppOfArity ``ToN.posLe 2 then
              out ← tryInstantiate fn fnType subs out
            else if isUnpackableLogicDef conclP && (← isProp conclP) then
              if let some conclU ← unfoldDefinition? conclP then
                let (_, _, innerC) ← forallMetaTelescope conclU
                if innerC.isAppOfArity ``ToN.qLe 2 || innerC.isAppOfArity ``ToN.posLe 2 then
                  out ← tryInstantiate fn (← whnf fnType) subs out
      catch _ => pure ()
    return out
  ground ← tryExtRulesOn subterms ground
  -- Pass 2: 1 transitive hop using subterms of Pass 1 facts (`embed_vol` → `product_formula`, `vol_mul` → `idele_principal_volume_one`, `seesaw` → `siegel_weil`, `prodPosQ_sq` → `hEProd`!)
  let mut subterms2 : Array Expr := #[]
  for (_, ty) in ground do
    subterms2 ← collectSubterms ty subterms2
  if !subterms2.isEmpty then
    for (fn, fnType) in structProps do
      if ground.size >= 36 then break
      ground ← tryInstantiate fn fnType subterms2 ground
    for (fn, fnType) in localQuant do
      if ground.size >= 40 then break
      ground ← tryInstantiate fn fnType subterms2 ground
    ground ← tryExtRulesOn subterms2 ground
  return ground

/-- Recursive Universal Equilibrium Engine (Folders 1–5). -/
partial def solveGoal (depth : Nat) (mvarId : MVarId) : MetaM Bool := do
  let mvarId ← unpackContext mvarId
  mvarId.withContext do
    if depth == 0 then return false
    let target ← instantiateMVars (← mvarId.getType)

    -- 1. Direct local context match / ex falso
    --    (For `qLt` with unresolved witness mvar like `qLt qHalf ?β`, let `@[ton]` witness rules try first!)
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
              if ← finalizeRuleApp mvarId fn mvars binderInfos then
                return true
          | none => pure ()
        catch _ => pure ()
        restoreState s

    -- 4. PAnd splitting (fall through to `@[ton]` rules if splitting fails)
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

    -- 5B. PExists witness search (try local vars of matching type, plus `N.zero` for `N`!)
    if target.isAppOfArity ``ToN.PExists 2 then
      let args := target.getAppArgs
      let α := args[0]!; let pred := args[1]!
      let lvls := target.getAppFn.constLevels!
      let mut witnesses : Array Expr := #[]
      let lctx ← getLCtx
      for ldecl in lctx do
        if ldecl.isImplementationDetail then continue
        if ← withTransparency .instances (isDefEq ldecl.type α) then
          witnesses := witnesses.push ldecl.toExpr
      if α.isConstOf ``ToN.N then
        witnesses := witnesses.push (mkConst ``ToN.N.zero)
      for w in witnesses do
        let s ← saveState
        try
          let bodyTy ← whnfCore (mkApp pred w)
          let mBody ← mkFreshExprSyntheticOpaqueMVar bodyTy
          if ← solveGoal (depth - 1) mBody.mvarId! then
            let pfBody ← instantiateMVars mBody
            mvarId.assign (mkApp4 (mkConst ``ToN.PExists.intro lvls) α pred w pfBody)
            return true
        catch _ => pure ()
        restoreState s

    -- Harvest structure-field & quantified `Prop` laws once at top levels (`depth >= 2`, no unresolved mvars, skip `HeightLe`)
    let structProps ← if depth >= 2 && !target.hasMVar && !target.isAppOf ``ToN.HeightLe then collectStructureProps else pure #[]
    let groundFacts ←
      if depth >= 2 && !target.hasMVar && !target.isAppOf ``ToN.HeightLe then
        harvestGroundStructFacts target structProps (fun sg => solveGoal (depth - 2) sg)
      else pure #[]

    if !groundFacts.isEmpty then
      if ← tryCloseFromContext mvarId target groundFacts then return true

    -- 6. FOLDERS 1, 2 & 3: Certified `Q` & `PosQ` Polynomial / Positive-Cone Folders
    if target.isAppOfArity ``ToN.qEq 2 then
      let args := target.getAppArgs
      if ← solveQPolyEq mvarId args[0]! args[1]! groundFacts then return true
    if target.isAppOfArity ``ToN.qLe 2 then
      let args := target.getAppArgs
      if ← solveQPolyLe mvarId args[0]! args[1]! groundFacts then return true
    if target.isAppOfArity ``ToN.qLt 2 then
      let args := target.getAppArgs
      if ← solveQPolyLt mvarId args[0]! args[1]! groundFacts then return true
    if target.isAppOfArity ``ToN.qNonneg 1 then
      if ← solveQPolyLe mvarId (mkConst ``ToN.qZero) target.appArg! groundFacts then return true
    if target.isAppOfArity ``ToN.qPos 1 then
      if ← solveQPolyLt mvarId (mkConst ``ToN.qZero) target.appArg! groundFacts then return true
    if target.isAppOfArity ``ToN.posEq 2 then
      let args := target.getAppArgs
      if ← solvePosQEq mvarId args[0]! args[1]! groundFacts then return true
    if target.isAppOfArity ``ToN.posLe 2 then
      let args := target.getAppArgs
      if ← solvePosQLe mvarId args[0]! args[1]! groundFacts then return true

    -- Shared helper to apply a rule `(fn, fnType)` with deferred witness unification!
    -- For `PFalse` contradiction rules, also tries `groundFacts` first (`Z (cqOneSub s)`)
    -- and skipping arithmetic premises (`qLt qHalf ?β` solved by `qHalf_lt_midpoint`)!
    let tryApplyRule (fn fnType : Expr) (goalMVar : MVarId) (goalTy : Expr) : MetaM Bool := do
      let tryMode (extraFirst skipArith revOrder : Bool) : MetaM Bool := do
        let s ← saveState
        try
          match ← tryMatchRuleDeferred goalTy fnType groundFacts extraFirst skipArith with
          | some (mvars, binderInfos, subgoals) =>
            let order := if revOrder then subgoals.reverse else subgoals
            let mut allOk := true
            for sg in order do
              if !(← solveGoal (depth - 1) sg) then
                allOk := false
                break
            if allOk then
              if ← finalizeRuleApp goalMVar fn mvars binderInfos then
                return true
          | none => pure ()
        catch _ => pure ()
        restoreState s
        return false
      if ← tryMode false false false then return true
      if goalTy.isConstOf ``ToN.PFalse then
        if !groundFacts.isEmpty then
          if ← tryMode true false false then return true
        if ← tryMode false true false then return true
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
      if !ldecl.isImplementationDetail then
        implCandidates := implCandidates.push (ldecl.toExpr, ldecl.type)
    for sp in structProps do
      implCandidates := implCandidates.push sp
    for gf in groundFacts do
      implCandidates := implCandidates.push gf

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
              let pfFalse ← instantiateMVars mFalse
              mvarId.assign (mkApp2 (mkConst ``ToN.PFalse.elim) target pfFalse)
              return true
          catch _ => pure ()
          restoreState s2

    -- 9. FOLDER 4A: Congruence, Bidirectional `PEq` Rewriting, and `PEq.subst` Subterm Rewriting!
    if target.isAppOfArity ``ToN.PEq 3 then
      let args := target.getAppArgs
      let α := args[0]!
      let lhs ← if args[1]!.isAppOf ``ToN.qLeDec && args[1]!.hasFVar then pure args[1]! else whnf args[1]!
      let rhs ← if args[2]!.isAppOf ``ToN.qLeDec && args[2]!.hasFVar then pure args[2]! else whnf args[2]!
      let u ← getLevel α
      -- (a) `PEq (f a) (f b)` ⇒ `PEq.congr f (PEq a b)`
      if lhs.isApp && rhs.isApp then
        if ← withTransparency .instances (isDefEq lhs.appFn! rhs.appFn!) then
          let s ← saveState
          try
            let f := lhs.appFn!; let a := lhs.appArg!; let b := rhs.appArg!
            let αA ← inferType a; let βB ← inferType lhs
            let uA ← getLevel αA; let vB ← getLevel βB
            let subTy := mkApp3 (mkConst ``ToN.PEq [uA]) αA a b
            let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
            if ← solveGoal (depth - 1) mSub.mvarId! then
              let pfSub ← instantiateMVars mSub
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.congr [uA, vB]) αA βB f a b pfSub)
              return true
          catch _ => pure ()
          restoreState s
      -- (b) Local & harvested `PEq` / `Equilibrium` rewrite (both sides, both directions!)
      let mut peqFacts : Array (Expr × Expr) := groundFacts
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then
          peqFacts := peqFacts.push (ldecl.toExpr, ldecl.type)
      for (hPf, hTy) in peqFacts do
        let mut lt ← peelLawWrapper hTy
        if !lt.isAppOfArity ``ToN.PEq 3 && isUnpackableLogicDef lt && (← isProp lt) then
          if let some ltU ← unfoldDefinition? lt then lt := ltU
        if lt.isAppOfArity ``ToN.PEq 3 then
          let la := lt.getAppArgs
          let s1 ← saveState
          if ← safePEqDefEq la[1]! lhs then
            let subTy := mkApp3 (mkConst ``ToN.PEq [u]) α la[2]! rhs
            let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
            if ← solveGoal (depth - 1) mSub.mvarId! then
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[2]! rhs hPf (← instantiateMVars mSub))
              return true
          restoreState s1
          let s1r ← saveState
          if ← safePEqDefEq la[2]! lhs then
            let subTy := mkApp3 (mkConst ``ToN.PEq [u]) α la[1]! rhs
            let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
            if ← solveGoal (depth - 1) mSub.mvarId! then
              let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [u]) α la[1]! lhs hPf
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[1]! rhs hSymm (← instantiateMVars mSub))
              return true
          restoreState s1r
          let s2 ← saveState
          if ← safePEqDefEq la[1]! rhs then
            let subTy := mkApp3 (mkConst ``ToN.PEq [u]) α lhs la[2]!
            let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
            if ← solveGoal (depth - 1) mSub.mvarId! then
              let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [u]) α rhs la[2]! hPf
              mvarId.assign (mkApp6 (mkConst ``ToN.PEq.trans [u]) α lhs la[2]! rhs (← instantiateMVars mSub) hSymm)
              return true
          restoreState s2
      -- (c) Registered `@[ton]` equality rule rewrite on `lhs` or `rhs` (`add_comm` uses `zero_add` & `succ_add`!)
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
                  if (← withTransparency .instances (isDefEq ca[1]! sideOrig)) || (← safePEqDefEq ca[1]! side) then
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
                        else if ← isProp mt then
                          propSgs := propSgs.push mId
                        else
                          ok := false; break
                    if ok then
                      let mut allPropOk := true
                      for sg in propSgs do
                        if !(← solveGoal (depth - 1) sg) then allPropOk := false; break
                      if allPropOk then
                        let rulePf ← instantiateMVars (mkAppN fn mvars)
                        let mid ← instantiateMVars ca[2]!
                        let subTy := if onLhs then mkApp3 (mkConst ``ToN.PEq [u]) α mid rhs
                                     else mkApp3 (mkConst ``ToN.PEq [u]) α lhs mid
                        let mSub ← mkFreshExprSyntheticOpaqueMVar subTy
                        if ← solveGoal (depth - 1) mSub.mvarId! then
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

    -- (d) Generic `PEq.subst` subterm rewriting into ANY goal (`coboundary_is_cocycle`, `hasOpType_comp`!)
    if depth >= 2 then
      let mut peqSources : Array (Expr × Expr) := groundFacts
      for ldecl in lctx do
        if !ldecl.isImplementationDetail then
          peqSources := peqSources.push (ldecl.toExpr, ldecl.type)
      for (hPf, hTy) in peqSources do
        let lt ← peelLawWrapper hTy
        if lt.isAppOfArity ``ToN.PEq 3 then
          let la := lt.getAppArgs
          let eqAlpha := la[0]!; let eqU := la[1]!; let eqV := la[2]!
          if !(← withTransparency .instances (isDefEq eqU eqV)) then
            let uLvl ← getLevel eqAlpha
            -- Rewrite `eqU → eqV` inside `target`
            let s1 ← saveState
            try
              let abs ← kabstract target eqU
              if abs.hasLooseBVars then
                let newTarget := abs.instantiate1 eqV
                let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
                if ← solveGoal (depth - 1) mNew.mvarId! then
                  let pfNew ← instantiateMVars mNew
                  let motive := mkLambda `z .default eqAlpha abs
                  let hSymm := mkApp4 (mkConst ``ToN.PEq.symm [uLvl]) eqAlpha eqU eqV hPf
                  mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uLvl]) eqAlpha motive eqV eqU hSymm pfNew)
                  return true
            catch _ => pure ()
            restoreState s1
            -- Rewrite `eqV → eqU` inside `target`
            let s2 ← saveState
            try
              let abs ← kabstract target eqV
              if abs.hasLooseBVars then
                let newTarget := abs.instantiate1 eqU
                let mNew ← mkFreshExprSyntheticOpaqueMVar newTarget
                if ← solveGoal (depth - 1) mNew.mvarId! then
                  let pfNew ← instantiateMVars mNew
                  let motive := mkLambda `z .default eqAlpha abs
                  mvarId.assign (mkApp6 (mkConst ``ToN.PEq.subst [uLvl]) eqAlpha motive eqU eqV hPf pfNew)
                  return true
            catch _ => pure ()
            restoreState s2

    if target.isAppOfArity ``ToN.qEq 2 then
      let args := target.getAppArgs
      let lhs ← reduceCtorApps (← withTransparency .instances (whnf args[0]!))
      let rhs ← reduceCtorApps (← withTransparency .instances (whnf args[1]!))
      if lhs.isAppOfArity ``ToN.qAdd 2 && rhs.isAppOfArity ``ToN.qAdd 2 then
        let s ← saveState
        let lA := lhs.getAppArgs; let rA := rhs.getAppArgs
        let m1 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) lA[0]! rA[0]!)
        let m2 ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``ToN.qEq) lA[1]! rA[1]!)
        if (← solveGoal (depth - 1) m1.mvarId!) && (← solveGoal (depth - 1) m2.mvarId!) then
          mvarId.assign (← mkQAddCongrM (← instantiateMVars m1) (← instantiateMVars m2))
          return true
        restoreState s
      -- FOLDER 5B: Constructive `qTri` case-split for `qEq a b` when a negative/implication hyp is in scope!
      if depth >= 3 then
        let mut hasNeg := false
        for ldecl in lctx do
          if !ldecl.isImplementationDetail then
            let lt ← instantiateMVars ldecl.type
            if lt.isAppOf ``ToN.PNot || lt.isForall then
              hasNeg := true; break
            else if ← isProp lt then
              let ltW ← whnf lt
              if ltW.isAppOf ``ToN.PNot || ltW.isForall then
                hasNeg := true; break
        if hasNeg then
          let s ← saveState
          try
            let tri := mkApp2 (mkConst ``ToN.qTri) args[0]! args[1]!
            let mLt ← mkFreshExprSyntheticOpaqueMVar (mkForall `_ .default (mkApp2 (mkConst ``ToN.qLt) args[0]! args[1]!) target)
            let mGt ← mkFreshExprSyntheticOpaqueMVar (mkForall `_ .default (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!) target)
            if (← solveGoal (depth - 1) mLt.mvarId!) && (← solveGoal (depth - 1) mGt.mvarId!) then
              let pLt ← instantiateMVars mLt
              let pGt ← instantiateMVars mGt
              let pEq := mkLambda `h .default target (mkBVar 0)
              let pInner := mkApp5 (mkConst ``ToN.POr.rec)
                target (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!)
                (mkLambda `_ .default (mkApp2 (mkConst ``ToN.POr) target (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!)) target)
                pEq pGt
              let pFull := mkApp6 (mkConst ``ToN.POr.rec)
                (mkApp2 (mkConst ``ToN.qLt) args[0]! args[1]!)
                (mkApp2 (mkConst ``ToN.POr) target (mkApp2 (mkConst ``ToN.qLt) args[1]! args[0]!))
                (mkLambda `_ .default (← inferType tri) target)
                pLt pInner tri
              mvarId.assign pFull
              return true
          catch _ => pure ()
          restoreState s

    -- 10. Unfold thin Kernel Law/logic wrapper ONE step (keeping `qNonneg`/`qPos`/`posEq`/`PEq` intact!)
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

    -- 11. Unfold `def` returning a `Prop` wrapper (e.g. `HasOpType`, `IsCocycle`, `cqEq`, `matEq`, `realEq`)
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

    return false

/-- FOLDER 4B: Top-level solver with automatic structural induction fallback!
    First tries direct `solveGoal`; if that fails, tries structural induction on each
    inductive variable in scope (`N`, `Natural`, `PList`, `SeesawChain`, etc.), simplifying
    constructor-driven recursive calls on each subgoal! -/
private def solveWithInduction (mvarId : MVarId) : MetaM Bool := do
  let s0 ← saveState
  if ← solveGoal 5 mvarId then return true
  restoreState s0
  -- Try structural induction on inductive variables in reverse order (last arg is usually recursion target!)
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
  for idx in [:candidates.size] do
    let (fvId, recName) := candidates[candidates.size - 1 - idx]!
    let s ← saveState
    try
      let subgoals ← mvarId.induction fvId recName
      let mut allOk := true
      for sg in subgoals do
        let sgMVar ← sg.mvarId.withContext do
          let ty ← instantiateMVars (← sg.mvarId.getType)
          let tyR ← reduceCtorApps ty
          if tyR != ty then sg.mvarId.change tyR else pure sg.mvarId
        if !(← solveGoal 5 sgMVar) then
          allOk := false
          break
      if allOk then return true
    catch _ => pure ()
    restoreState s
  return false

-- ----------------------------------------------------------------------------
-- 3E. Zero-Regex Semantic Diagnostics (Exergy Residue, 4D Spin Diff, Missing Premises)
-- ----------------------------------------------------------------------------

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
    let diff := subRat pR pL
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

private def diagnoseHQ (target : Expr) : MetaM (Option MessageData) := do
  if !target.isAppOfArity ``ToN.hEq 2 then return none
  let args := target.getAppArgs
  match ← evalHQ args[0]!, ← evalHQ args[1]! with
  | some a, some b =>
    let dw := subRat a[0]! b[0]!; let dx := subRat a[1]! b[1]!
    let dy := subRat a[2]! b[2]!; let dz := subRat a[3]! b[3]!
    let normSq := addRat (addRat (sqRat dw) (sqRat dx)) (addRat (sqRat dy) (sqRat dz))
    let mut bad : Array String := #[]
    if dw.1 != 0 then bad := bad.push s!"1 (Δw = {fmtRat dw})"
    if dx.1 != 0 then bad := bad.push s!"i (Δx = {fmtRat dx})"
    if dy.1 != 0 then bad := bad.push s!"j (Δy = {fmtRat dy})"
    if dz.1 != 0 then bad := bad.push s!"k (Δz = {fmtRat dz})"
    let badStr := String.intercalate ", " bad.toList
    return some m!"  4D Hurwitz Spin Residue (lhs - rhs):\n    lhs = {fmtHQ a}\n    rhs = {fmtHQ b}\n    Δ   = {fmtHQ #[dw, dx, dy, dz]}   (‖Δ‖² = {fmtRat normSq})\n    Mismatched axes: {badStr}"
  | _, _ => return none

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
  if let some ex ← diagnoseExergy target then parts := parts.push ex
  if let some hq ← diagnoseHQ target then parts := parts.push hq
  if let some mp ← diagnoseMissingPremises target then parts := parts.push mp
  return MessageData.joinSep parts.toList "\n"

-- ----------------------------------------------------------------------------
-- 3F. Commands (`claim`, `rule`) & Term Hook (`ton!`)
-- ----------------------------------------------------------------------------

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
        modifyEnv fun env => tonRulesExt.addEntry env declName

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

-- ============================================================================
-- 4. Kernel-Owned Law Notations (Automatically Available Upon `import ToN.Kernel`)
-- ============================================================================

infix:50 (priority := high) " = " => ToN.Equilibrium
infix:50 (priority := high) " ≠ " => ToN.Apart
infix:50 (priority := high) " ≤ " => ToN.Flow
infix:50 (priority := high) " ≥ " => ToN.OppFlow
infix:50 (priority := high) " < " => ToN.StrictFlow
infix:50 (priority := high) " > " => ToN.StrictOppFlow
infix:50 (priority := high) " ≰ " => ToN.NoFlow
infix:50 (priority := high) " ≱ " => ToN.NoOppFlow
