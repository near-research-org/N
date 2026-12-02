prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.OSTransfer

/-!
# Theory of N (`ToN`) — Standard Library: `RGBlocking` (`ToN/RGBlocking.lean`)

Multi-Scale Renormalization-Group (RG) Blocking, Constructive `BracketReal` Continuum Limits,
and UV Lattice-Action Universality for 4D Euclidean Gauge Theories:

1. **Multi-Scale RG Observable Brackets (`RGBlockingSystem T`)**:
   - Models monotone shrinking rational RG envelopes `[lo s F k, hi s F k]` across blocking
     scales `k : N`, controlled by a scale error envelope `rgStepErr k`.
   - Under exponential RG contraction (`HasRGContraction R`: `rgStepErr k ≤ η^k`, `0 < η < 1`),
     constructively builds a genuine `BracketReal` (`rgBracketLimit`) for every continuum
     correlator `T.corr s F` via the Kernel's Archimedean exponential decay `Near.posPow_lt_pos`,
     and proves exact bracket equality `realEq (rgBracketLimit ...) (realOfQ (T.corr s F))`!

2. **UV Lattice-Discretization Universality (`UVActionComparison T1 T2`)**:
   - Compares two distinct UV lattice actions (e.g., Wilson plaquette vs Symanzik/heat-kernel)
     through an observable correspondence `obsMap : T1.lattice.Obs → T2.lattice.Obs` and
     irrelevant-operator discrepancy `irrelErr k` after `k` RG blocking steps.
   - Proves `uv_contraction_forces_universality`: exponential suppression of irrelevant UV
     operators (`irrelErr k ≤ η^k`, `0 < η < 1`) forces IDENTICAL continuum correlators
     `T1.corr s1 F = T2.corr s2 (obsMap F)` across both discretizations!

3. **RG Continuum & Universality Bridge (`RGContinuumBridge T`)**:
   - Connects RG contraction to Rung 1 (`SatisfiesRung1 T`) and, paired with `OSClusterSystem`
     and `HasContinuumMassGap`, upgrades to full Rung 2 (`SatisfiesRung2 T`: unique vacuum +
     lattice universality).

ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Multi-Scale RG Blocking & Constructive `BracketReal` Continuum Limit
-- ============================================================================

/-- Multi-scale renormalization-group blocking system on a 4D gauge theory `T`:
    tracks monotone shrinking rational brackets `[lo s F k, hi s F k]` across blocking
    scales `k : N`, bounded by a uniform RG step error `rgStepErr k`. -/
structure RGBlockingSystem {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Type 1 where
  lo : T.Phase → T.lattice.Obs → N → Q
  hi : T.Phase → T.lattice.Obs → N → Q
  ordered : (s : T.Phase) → (F : T.lattice.Obs) → (k : N) → qLe (lo s F k) (hi s F k)
  lo_mono : (s : T.Phase) → (F : T.lattice.Obs) → (k : N) → qLe (lo s F k) (lo s F (.succ k))
  hi_anti : (s : T.Phase) → (F : T.lattice.Obs) → (k : N) → qLe (hi s F (.succ k)) (hi s F k)
  rgStepErr : N → Q
  rgStepErr_nonneg : (k : N) → qNonneg (rgStepErr k)
  width_le_err : (s : T.Phase) → (F : T.lattice.Obs) → (k : N) →
    qLe (qSub (hi s F k) (lo s F k)) (rgStepErr k)
  corr_ge_lo : (s : T.Phase) → (F : T.lattice.Obs) → (k : N) → qLe (lo s F k) (T.corr s F)
  corr_le_hi : (s : T.Phase) → (F : T.lattice.Obs) → (k : N) → qLe (T.corr s F) (hi s F k)

/-- Exponential RG contraction predicate: the blocking error contracts as `rgStepErr k ≤ η^k` (`0 < η < 1`). -/
def HasRGContraction {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((k : N) → qLe (R.rgStepErr k) (qOfPos (posPow η k)))

/-- Every RG bracket width `hi - lo` is non-negative — ZERO proof body! -/
rule rg_width_nonneg {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (s : T.Phase) (F : T.lattice.Obs) (k : N) :
    qNonneg (qSub (R.hi s F k) (R.lo s F k))

/-- Each RG blocking step monotonically shrinks (or preserves) bracket width — ZERO proof body! -/
rule rg_width_monotone_step {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (s : T.Phase) (F : T.lattice.Obs) (k : N) :
    qLe (qSub (R.hi s F (.succ k)) (R.lo s F (.succ k)))
        (qSub (R.hi s F k) (R.lo s F k))

/-- Continuum correlator distance from lower RG bracket is bounded by `rgStepErr k` — ZERO proof body! -/
rule rg_corr_above_lo_le_err {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (s : T.Phase) (F : T.lattice.Obs) (k : N) :
    qLe (qSub (T.corr s F) (R.lo s F k)) (R.rgStepErr k)

/-- Continuum correlator distance from upper RG bracket is bounded by `rgStepErr k` — ZERO proof body! -/
rule rg_hi_above_corr_le_err {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (s : T.Phase) (F : T.lattice.Obs) (k : N) :
    qLe (qSub (R.hi s F k) (T.corr s F)) (R.rgStepErr k)

/-- Exponential RG contraction `rgStepErr k ≤ η^k` bounds every observable bracket width by `η^k` — ZERO proof body! -/
rule rg_contraction_bounds_width {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (η : PosQ)
    (hErr : (k : N) → qLe (R.rgStepErr k) (qOfPos (posPow η k)))
    (s : T.Phase) (F : T.lattice.Obs) (k : N) :
    qLe (qSub (R.hi s F k) (R.lo s F k)) (qOfPos (posPow η k))

/-- Constructive `BracketReal` continuum correlator built directly from exponential RG contraction
    and the Kernel's Archimedean decay `Near.posPow_lt_pos` (no compactness detour!). -/
def rgBracketLimit {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (η : PosQ) (hLt : qLt (qOfPos η) qOne)
    (hErr : (k : N) → qLe (R.rgStepErr k) (qOfPos (posPow η k)))
    (s : T.Phase) (F : T.lattice.Obs) : BracketReal :=
  { lo := R.lo s F
    hi := R.hi s F
    ordered := R.ordered s F
    lo_mono := R.lo_mono s F
    hi_anti := R.hi_anti s F
    squeeze := fun eps =>
      match Near.posPow_lt_pos η eps hLt with
      | .intro tM1 hLtEps =>
        PExists.intro (.succ tM1)
          (qLe_trans (R.width_le_err s F (.succ tM1))
            (qLe_trans (hErr (.succ tM1)) (Near.qLe_of_lt hLtEps))) }

/-- Every constructive RG `BracketReal` limit equals the exact continuum correlator `T.corr s F` — ZERO proof body! -/
rule rg_bracket_equals_corr {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (η : PosQ) (hLt : qLt (qOfPos η) qOne)
    (hErr : (k : N) → qLe (R.rgStepErr k) (qOfPos (posPow η k)))
    (s : T.Phase) (F : T.lattice.Obs) :
    realEq (rgBracketLimit R η hLt hErr s F) (realOfQ (T.corr s F))

/-- Any `RGBlockingSystem` with an explicit contraction rate `η < 1` satisfies `HasRGContraction` — ZERO proof body! -/
rule rg_contraction_of_rate {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (R : RGBlockingSystem T) (η : PosQ)
    (hLt : qLt (qOfPos η) qOne)
    (hErr : (k : N) → qLe (R.rgStepErr k) (qOfPos (posPow η k))) :
    HasRGContraction R

-- ============================================================================
-- 2. UV Lattice-Discretization Universality (`UVActionComparison`: Rung 2)
-- ============================================================================

/-- Comparison between two UV lattice discretizations `T1, T2` of the same gauge group `G`
    (e.g., Wilson plaquette vs Symanzik or heat-kernel improved actions): tracks the bare
    irrelevant-operator discrepancy `irrelErr k` after `k` RG blocking steps. -/
structure UVActionComparison {G : CompactGaugeGroup} (T1 T2 : ContinuumYMTheory G) : Type 1 where
  obsMap : T1.lattice.Obs → T2.lattice.Obs
  irrelErr : N → Q
  irrelErr_nonneg : (k : N) → qNonneg (irrelErr k)
  uv_diff_bounded : (s1 : T1.Phase) → (s2 : T2.Phase) → (F : T1.lattice.Obs) →
    Near.DiffSqBoundedBy (T1.corr s1 F) (T2.corr s2 (obsMap F)) irrelErr

/-- Exponential UV contraction predicate: irrelevant-operator difference decays as `irrelErr k ≤ η^k` (`0 < η < 1`). -/
def HasUVContraction {G : CompactGaugeGroup} {T1 T2 : ContinuumYMTheory G}
    (U : UVActionComparison T1 T2) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((k : N) → qLe (U.irrelErr k) (qOfPos (posPow η k)))

/-- Pointwise UV universality: exponential RG suppression of irrelevant operators forces
    `T1.corr s1 F = T2.corr s2 (U.obsMap F)` identically via Bernoulli annihilation — ZERO proof body! -/
rule uv_contraction_rate_forces_equal_corr {G : CompactGaugeGroup} {T1 T2 : ContinuumYMTheory G}
    (U : UVActionComparison T1 T2) (η : PosQ)
    (hLt : qLt (qOfPos η) qOne)
    (hErr : (k : N) → qLe (U.irrelErr k) (qOfPos (posPow η k)))
    (s1 : T1.Phase) (s2 : T2.Phase) (F : T1.lattice.Obs) :
    qEq (T1.corr s1 F) (T2.corr s2 (U.obsMap F))

/-- **UV Lattice Universality Theorem**: `HasUVContraction U` forces every correlator of `T1`
    and `T2` to agree across all phases and observables — ZERO proof body! -/
rule uv_contraction_forces_universality {G : CompactGaugeGroup} {T1 T2 : ContinuumYMTheory G}
    (U : UVActionComparison T1 T2) (hUV : HasUVContraction U)
    (s1 : T1.Phase) (s2 : T2.Phase) (F : T1.lattice.Obs) :
    qEq (T1.corr s1 F) (T2.corr s2 (U.obsMap F))

/-- Any UV comparison with an explicit contraction rate `η < 1` satisfies `HasUVContraction` — ZERO proof body! -/
rule uv_contraction_of_rate {G : CompactGaugeGroup} {T1 T2 : ContinuumYMTheory G}
    (U : UVActionComparison T1 T2) (η : PosQ)
    (hLt : qLt (qOfPos η) qOne)
    (hErr : (k : N) → qLe (U.irrelErr k) (qOfPos (posPow η k))) :
    HasUVContraction U

-- ============================================================================
-- 3. RG Continuum & Universality Bridge (`RGContinuumBridge`: Rung 1 & Rung 2)
-- ============================================================================

/-- Bridge connecting a contractive `RGBlockingSystem T` to Rung 1 (`SatisfiesRung1 T`)
    and Rung 2 (`SatisfiesRung2 T`: unique pure vacuum + full lattice universality). -/
structure RGContinuumBridge {G : CompactGaugeGroup} (T : ContinuumYMTheory G) : Type 1 where
  blocking : RGBlockingSystem T
  rg_gives_wilson : HasRGContraction blocking → T.wilsonConverges
  rg_gives_stencil : HasRGContraction blocking → T.lattice.localStencil
  rg_gives_af : HasRGContraction blocking → qLt T.lattice.runningMargin T.lattice.runningSlope
  rg_gives_ope : HasRGContraction blocking → T.hasOPE
  rg_gives_trace_pos : HasRGContraction blocking → qPos T.traceAmp
  rg_gives_nonfree : HasRGContraction blocking → PNot T.matchesWickFree
  rg_gives_universal : HasRGContraction blocking → T.fullLimitUniversal

/-- Contractive RG blocking yields full Rung 1 (`SatisfiesRung1 T`) — ZERO proof body! -/
rule rg_bridge_contraction_implies_rung1 {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (B : RGContinuumBridge T) (hRG : HasRGContraction B.blocking) :
    SatisfiesRung1 T

/-- Contractive RG blocking + `OSClusterSystem` + `HasContinuumMassGap` yields full Rung 2
    (`SatisfiesRung2 T`: Rung 1 + Unique Pure Vacuum + Lattice Universality) — ZERO proof body! -/
rule rg_bridge_and_gap_implies_rung2 {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (B : RGContinuumBridge T) (C : OSClusterSystem T)
    (hRG : HasRGContraction B.blocking) (hGap : HasContinuumMassGap T) :
    SatisfiesRung2 T

-- ============================================================================
-- 4. Concrete Non-Vacuous Witnesses (`CanonicalRGBlocking`, `CanonicalUVSelfComparison`)
-- ============================================================================

/-- Concrete non-vacuous `RGBlockingSystem` witness on `HiggsPerimeterModel`. -/
def CanonicalRGBlocking : RGBlockingSystem HiggsPerimeterModel :=
  { lo := fun s F _ => HiggsPerimeterModel.corr s F
    hi := fun s F _ => HiggsPerimeterModel.corr s F
    ordered := fun _ _ _ => ton!
    lo_mono := fun _ _ _ => ton!
    hi_anti := fun _ _ _ => ton!
    rgStepErr := fun k => qOfPos (posPow posHalf k)
    rgStepErr_nonneg := fun k => qNonneg_ofPos (posPow posHalf k)
    width_le_err := fun s F k =>
      qLe_trans (qLe_of_eq (qAdd_neg_self (HiggsPerimeterModel.corr s F)))
        (qNonneg_ofPos (posPow posHalf k))
    corr_ge_lo := fun _ _ _ => ton!
    corr_le_hi := fun _ _ _ => ton! }

/-- Concrete non-vacuous `UVActionComparison` witness (self-comparison on `HiggsPerimeterModel`). -/
def CanonicalUVSelfComparison : UVActionComparison HiggsPerimeterModel HiggsPerimeterModel :=
  { obsMap := fun F => F
    irrelErr := fun k => qOfPos (posPow posHalf k)
    irrelErr_nonneg := fun k => qNonneg_ofPos (posPow posHalf k)
    uv_diff_bounded := fun s1 s2 F =>
      Near.DiffSqBoundedBy.intro (fun k =>
        match s1, s2 with
        | .star, .star =>
          qLe_trans (qLe_of_eq (qMul_congr (qAdd_neg_self (HiggsPerimeterModel.corr .star F))
                                           (qAdd_neg_self (HiggsPerimeterModel.corr .star F))))
            (qLe_trans (qLe_of_eq (qMul_zero_left qZero)) (qNonneg_ofPos (posPow posHalf k)))) }

claim canonical_rg_width_nonneg (s : HiggsPerimeterModel.Phase) (F : HiggsPerimeterModel.lattice.Obs) (k : N) :
    qNonneg (qSub (CanonicalRGBlocking.hi s F k) (CanonicalRGBlocking.lo s F k))

claim canonical_uv_self_agrees (s1 s2 : HiggsPerimeterModel.Phase) (F : HiggsPerimeterModel.lattice.Obs) :
    qEq (HiggsPerimeterModel.corr s1 F) (HiggsPerimeterModel.corr s2 (CanonicalUVSelfComparison.obsMap F))

end ToN
