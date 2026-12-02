prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.OSTransfer

/-!
# Theory of N (`ToN`) — Standard Library: `FreeMaxwell` (`ToN/FreeMaxwell.lean`)

Rational Free-Maxwell Wick Algebra, Hurwitz-to-`SO(4)` Ward Identity Restoration, and
Asymptotic-Freedom Trace-Anomaly Non-Freeness Exclusion:

1. **Rational Free-Maxwell Wick Algebra (`FreeMaxwellSystem G`)**:
   - Models `dim g` free Maxwell fields (`G.lieDim`), symmetric positive two-point Wick pairing
     `wick2`, and exact 4-point Gaussian Wick factorization:
     `wick4 a b c d = wick2 a b · wick2 c d + wick2 a c · wick2 b d + wick2 a d · wick2 b c`.
   - Proves pair symmetries (`wick4_symm_12`, `wick4_symm_34`) and diagonal positivity
     `wick4 a a b b ≥ 0`!

2. **Hurwitz-to-`SO(4)` Ward Identity Upgrade (`WardSO4System T`)**:
   - Models the scale-indexed Ward rotational defect `wardErr k` bounding
     `(T.corr s (T.rotObs u v F) - T.corr s F)² ≤ wardErr k` (`Near.DiffSqBoundedBy`).
   - Proves `ward_contraction_implies_so4`: exponential Ward defect decay (`wardErr k ≤ η^k`)
     forces exact continuous `SO(4) = SU(2)_L × SU(2)_R` invariance!

3. **Trace-Anomaly Non-Freeness Test (`TraceAnomalySystem T`)**:
   - Formalizes the exact asymptotic-freedom separation: the centered stress-tensor trace
     obeys a strictly positive dyadic floor `0 < T.traceAmp ≤ rescaledTrace n` (modeling
     `r_n⁸ log²(1/r_n) G_Θ(r_n) → 3 dim g / π⁴ > 0`), whereas any finite free Wick profile
     decays exponentially along `r_n = 2⁻ⁿ` (`(rescaledTrace n)² ≤ η^n`).
   - Proves `trace_anomaly_refutes_wick_free` (`qPos T.traceAmp → PNot T.matchesWickFree`)
     and `trace_anomaly_proves_nonfree` (`qPos T.traceAmp → NonFreeTraceTest T`) via Kernel
     Bernoulli annihilation (`Near.sqBoundedBy_decay_forces_zero`)!

ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Rational Free-Maxwell Wick Algebra (`FreeMaxwellSystem`)
-- ============================================================================

/-- Non-negative product preserves non-negativity for Wick diagonal positivity — ZERO proof body! -/
rule wick_nonneg_mul (a b : Q) (ha : qNonneg a) (hb : qNonneg b) :
    qNonneg (a * b)

/-- Rational free-Maxwell comparison system for `dim g` free curvature-jet fields. -/
structure FreeMaxwellSystem (G : CompactGaugeGroup) : Type 1 where
  Jet : Type
  wick2 : Jet → Jet → Q
  wick2_symm : (a b : Jet) → qEq (wick2 a b) (wick2 b a)
  wick2_diag_nonneg : (a : Jet) → qNonneg (wick2 a a)

/-- Exact Gaussian 4-point Wick factorization `⟨ab⟩⟨cd⟩ + ⟨ac⟩⟨bd⟩ + ⟨ad⟩⟨bc⟩`. -/
abbrev wick4 {G : CompactGaugeGroup} (M : FreeMaxwellSystem G) (a b c d : M.Jet) : Q :=
  M.wick2 a b * M.wick2 c d + M.wick2 a c * M.wick2 b d + M.wick2 a d * M.wick2 b c

/-- Symmetry of 4-point Wick correlator under swapping the first pair `(a, b)` — ZERO proof body! -/
rule wick4_symm_12 {G : CompactGaugeGroup} (M : FreeMaxwellSystem G) (a b c d : M.Jet) :
    qEq (wick4 M a b c d) (wick4 M b a c d)

/-- Pair-exchange symmetry of 4-point Wick correlator `(a, b) ↔ (c, d)` — ZERO proof body! -/
rule wick4_swap_pairs {G : CompactGaugeGroup} (M : FreeMaxwellSystem G) (a b c d : M.Jet) :
    qEq (wick4 M a b c d) (wick4 M c d a b)

/-- Symmetry of 4-point Wick correlator under swapping the second pair `(c, d)` — ZERO proof body! -/
claim wick4_symm_34 {G : CompactGaugeGroup} (M : FreeMaxwellSystem G) (a b c d : M.Jet) :
    qEq (wick4 M a b c d) (wick4 M a b d c)

/-- Diagonal positivity of the 4-point free Maxwell Wick function `wick4 M a a b b ≥ 0` — ZERO proof body! -/
rule wick4_diag_nonneg {G : CompactGaugeGroup} (M : FreeMaxwellSystem G) (a b : M.Jet) :
    qNonneg (wick4 M a a b b)

-- ============================================================================
-- 2. Hurwitz-to-`SO(4)` Ward Identity Restoration (`WardSO4System`)
-- ============================================================================

/-- Ward-identity rotational upgrade system on a `ContinuumYMTheory G`:
    bounds the squared `SO(4)` rotation defect `(corr s (rotObs u v F) - corr s F)²` by a
    scale-indexed Ward shell error `wardErr k`. -/
structure WardSO4System {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Type 1 where
  wardErr : N → Q
  wardErr_nonneg : (k : N) → qNonneg (wardErr k)
  ward_defect_bounded : (s : T.Phase) → (u v : SpinFrame) → (F : T.lattice.Obs) →
    Near.DiffSqBoundedBy (T.corr s (T.rotObs u v F)) (T.corr s F) wardErr

/-- Exponential suppression of the Ward rotational defect across RG scales `k`. -/
def HasWardContraction {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (W : WardSO4System T) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((k : N) → qLe (W.wardErr k) (qOfPos (posPow η k)))

/-- **Ward-Identity `SO(4)` Restoration Theorem**: contractive Ward shell defects force exact
    continuous `SO(4) = SU(2)_L × SU(2)_R` rotational invariance — ZERO proof body! -/
rule ward_contraction_implies_so4 {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (W : WardSO4System T) (hCon : HasWardContraction W)
    (s : T.Phase) (u v : SpinFrame) (F : T.lattice.Obs) :
    qEq (T.corr s (T.rotObs u v F)) (T.corr s F)

-- ============================================================================
-- 3. Trace-Anomaly Non-Freeness Exclusion (`TraceAnomalySystem`)
-- ============================================================================

/-- Exponential decay of a squared rescaled trace correlator along dyadic short distances `r_n = 2⁻ⁿ`. -/
def HasWickProfileDecay (f : N → Q) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((n : N) → qLe (f n) (qOfPos (posPow η n)))

/-- Centered stress-tensor trace-anomaly test on a `ContinuumYMTheory G`:
    models the dyadic short-distance rescaled trace correlator `rescaledTrace n`
    (`r_n⁸ log²(1/r_n) G_Θ(r_n)` at `r_n = 2⁻ⁿ`), whose positive asymptotic-freedom floor
    `T.traceAmp ≤ rescaledTrace n` strictly rules out any exponentially decaying finite Wick profile. -/
structure TraceAnomalySystem {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Type 1 where
  rescaledTrace : N → Q
  rescaledTraceSq : N → Q
  trace_asymptotic_floor : (n : N) → qLe T.traceAmp (rescaledTrace n)
  traceAmp_sq_le_rescaled_sq : Near.SqBoundedBy T.traceAmp rescaledTraceSq
  wick_free_implies_decay : T.matchesWickFree → HasWickProfileDecay rescaledTraceSq

/-- Exponential Wick-profile decay forces `T.traceAmp = 0` via Kernel Bernoulli annihilation — ZERO proof body! -/
rule trace_anomaly_decay_forces_zero {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (A : TraceAnomalySystem T) (hDecay : HasWickProfileDecay A.rescaledTraceSq) :
    qEq T.traceAmp qZero

/-- **Non-Freeness Exclusion Theorem**: positive trace-anomaly amplitude `T.traceAmp > 0`
    refutes exponential Wick-profile decay (`PNot (HasWickProfileDecay A.rescaledTraceSq)`) — ZERO proof body! -/
claim trace_anomaly_refutes_wick_decay {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (A : TraceAnomalySystem T) (hPos : qPos T.traceAmp) :
    PNot (HasWickProfileDecay A.rescaledTraceSq)

/-- **Wick-Free Exclusion Theorem**: positive trace-anomaly amplitude `T.traceAmp > 0`
    refutes `T.matchesWickFree` — ZERO proof body! -/
claim trace_anomaly_refutes_wick_free {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (A : TraceAnomalySystem T) (hPos : qPos T.traceAmp) :
    PNot T.matchesWickFree

/-- **Complete `NonFreeTraceTest` Discharge**: `qPos T.traceAmp` + `TraceAnomalySystem T`
    refutes `T.matchesWickFree` and discharges `NonFreeTraceTest T` — ZERO proof body! -/
rule trace_anomaly_proves_nonfree {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (A : TraceAnomalySystem T) (hPos : qPos T.traceAmp) :
    NonFreeTraceTest T

-- ============================================================================
-- 4. Concrete Non-Vacuous Witnesses
-- ============================================================================

/-- Concrete non-vacuous `FreeMaxwellSystem` witness on `SU2GaugeGroup` (pure-spin dot pairing). -/
def CanonicalFreeMaxwell : FreeMaxwellSystem SU2GaugeGroup :=
  { Jet := HQ
    wick2 := fun a b => a.x * b.x + a.y * b.y + a.z * b.z
    wick2_symm := fun _ _ => ton!
    wick2_diag_nonneg := fun _ => ton! }

/-- Concrete non-vacuous `WardSO4System` witness on `HiggsPerimeterModel`. -/
def CanonicalWardSO4 : WardSO4System HiggsPerimeterModel :=
  { wardErr := fun k => qOfPos (posPow posHalf k)
    wardErr_nonneg := fun k => qNonneg_ofPos (posPow posHalf k)
    ward_defect_bounded := fun s _ _ F =>
      Near.DiffSqBoundedBy.intro (fun k =>
        qLe_trans (qLe_of_eq (qMul_congr (qAdd_neg_self (HiggsPerimeterModel.corr s F))
                                         (qAdd_neg_self (HiggsPerimeterModel.corr s F))))
          (qLe_trans (qLe_of_eq (qMul_zero_left qZero)) (qNonneg_ofPos (posPow posHalf k)))) }

/-- Concrete non-vacuous `TraceAnomalySystem` witness on `HiggsPerimeterModel`. -/
def CanonicalTraceAnomaly : TraceAnomalySystem HiggsPerimeterModel :=
  { rescaledTrace := fun _ => qOne
    rescaledTraceSq := fun _ => qOne
    trace_asymptotic_floor := fun _ => ton!
    traceAmp_sq_le_rescaled_sq := Near.SqBoundedBy.intro (fun _ => ton!)
    wick_free_implies_decay := fun h => PFalse.elim h }

end ToN
