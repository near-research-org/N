prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG

/-!
# Theory of N (`ToN`) — Standard Library: `QuatFermions` (`ToN/QuatFermions.lean`)

4D Quaternionic Dirac Spinors, Chiral Symmetry (`γ₅`), and Full QCD Conjectures (Rung 5):
  - `QuatDiracSpinor`: 4D Euclidean Dirac spinor `(ψ_L, ψ_R) ∈ HQ × HQ` transforming natively
    under `SO(4) = SU(2)_L × SU(2)_R` (`spinorRot4 qL qR (ψ_L, ψ_R) = (qL · ψ_L, qR · ψ_R)`).
  - `chiralGamma5`: exact 4D Euclidean chirality operator `γ₅(ψ_L, ψ_R) = (ψ_L, -ψ_R)`,
    involutive, norm-preserving, and commuting with every `SO(4)` rotation!
  - `FullQCDTheory G`: couples `ContinuumYMTheory G` with dynamical Dirac quarks, carrying
    chiral condensate `|⟨ψ̄ψ⟩|`, baryon/proton correlator `baryonCorr(t)`, colored asymptotic
    state norm `coloredStateNorm`, and string-breaking perimeter screening (`staticLoopPerimeter`).
  - **Rung 5 (`FullQCDConjecture`)**: coupled continuum QCD existence + fermion determinant
    positivity + spontaneous chiral symmetry breaking (`|⟨ψ̄ψ⟩| > 0`) + color confinement
    (`coloredStateNorm = 0`) + positive proton/baryon mass gap (`baryonCorr(t) ≤ η^t`, `η < 1`).
  - Anti-cheat countermodel `FreeQuarkCountermodel` (`coloredStateNorm = 1 > 0` fails Rung 5!).
  - ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. 4D Quaternionic Dirac Spinors & Chiral Operator `γ₅`
-- ============================================================================

/-- 4D Euclidean Dirac spinor split into left- and right-handed quaternionic Weyl spinors. -/
structure QuatDiracSpinor : Type where
  psiL : HQ
  psiR : HQ

/-- Componentwise spinor equality on `HQ × HQ`. -/
abbrev spinorEq (a b : QuatDiracSpinor) : Prop :=
  PAnd (hEq a.psiL b.psiL) (hEq a.psiR b.psiR)

/-- Euclidean 4D chirality operator `γ₅(ψ_L, ψ_R) = (ψ_L, -ψ_R)`. -/
abbrev chiralGamma5 (ψ : QuatDiracSpinor) : QuatDiracSpinor :=
  ⟨ψ.psiL, hNeg ψ.psiR⟩

/-- Euclidean spinor norm squared `‖ψ_L‖² + ‖ψ_R‖²`. -/
abbrev spinorNormSq (ψ : QuatDiracSpinor) : Q :=
  hNormSq ψ.psiL + hNormSq ψ.psiR

/-- `SO(4) = SU(2)_L × SU(2)_R` spinor action `(ψ_L, ψ_R) ↦ (qL · ψ_L, qR · ψ_R)`. -/
abbrev spinorRot4 (qL qR : SpinFrame) (ψ : QuatDiracSpinor) : QuatDiracSpinor :=
  ⟨hMul qL.g ψ.psiL, hMul qR.g ψ.psiR⟩

/-- `γ₅` is an exact involution (`γ₅(γ₅(ψ)) = ψ`) — ZERO proof body! -/
rule chiralGamma5_involutive (ψ : QuatDiracSpinor) :
    spinorEq (chiralGamma5 (chiralGamma5 ψ)) ψ

/-- Spinor norm squared is non-negative everywhere — ZERO proof body! -/
rule spinorNormSq_nonneg (ψ : QuatDiracSpinor) :
    qNonneg (spinorNormSq ψ)

/-- `γ₅` preserves spinor norm squared (`‖γ₅ ψ‖² = ‖ψ‖²`) — ZERO proof body! -/
rule chiralGamma5_preserves_norm (ψ : QuatDiracSpinor) :
    qEq (spinorNormSq (chiralGamma5 ψ)) (spinorNormSq ψ)

/-- Left-chiral `SU(2)_L` spinor rotation preserves norm squared — ZERO proof body! -/
rule spinorRotL_preserves_norm (u : HQ) (hu : qEq (hNormSq u) qOne) (ψ : QuatDiracSpinor) :
    qEq (spinorNormSq ⟨hMul u ψ.psiL, ψ.psiR⟩) (spinorNormSq ψ)

/-- Right-chiral `SU(2)_R` spinor rotation preserves norm squared — ZERO proof body! -/
rule spinorRotR_preserves_norm (v : HQ) (hv : qEq (hNormSq v) qOne) (ψ : QuatDiracSpinor) :
    qEq (spinorNormSq ⟨ψ.psiL, hMul v ψ.psiR⟩) (spinorNormSq ψ)

/-- `γ₅` commutes identically with every `SO(4)` spinor rotation (`γ₅ ∘ R = R ∘ γ₅`) — ZERO proof body! -/
rule chiralGamma5_commutes_rot4 (qL qR : SpinFrame) (ψ : QuatDiracSpinor) :
    spinorEq (chiralGamma5 (spinorRot4 qL qR ψ)) (spinorRot4 qL qR (chiralGamma5 ψ))

-- ============================================================================
-- 2. Full QCD Theory Category & Rung 5 (`FullQCDConjecture`)
-- ============================================================================

/-- Coupled 4D Euclidean QCD theory (gauge sector + dynamical Dirac fermions).
    Notice that with dynamical quarks, static Wilson loops screen back to a perimeter law
    (`staticLoopPerimeter`), so the physical confinement claims move to spontaneous chiral
    symmetry breaking, vanishing colored asymptotic states, and the proton/baryon mass gap. -/
structure FullQCDTheory (G : CompactGaugeGroup) : Type 1 where
  gaugeSector : ContinuumYMTheory G
  quarkMass : Q
  quarkMass_nonneg : qNonneg quarkMass
  fermionDetNonneg : Prop
  qcdExists : Prop
  staticLoopPerimeter : Prop
  chiralCondensate : Q
  baryonCorr : N → Q
  baryonCorr_nonneg : (t : N) → qNonneg (baryonCorr t)
  coloredStateNorm : Q
  coloredStateNorm_nonneg : qNonneg coloredStateNorm

/-- Spontaneous chiral symmetry breaking (`|⟨ψ̄ψ⟩| > 0` in the chiral limit). -/
abbrev HasChiralBreaking {G : CompactGaugeGroup} (Q : FullQCDTheory G) : Prop :=
  qPos Q.chiralCondensate

/-- Color confinement: every color-non-singlet asymptotic state has zero physical norm. -/
abbrev HasColorConfinement {G : CompactGaugeGroup} (Q : FullQCDTheory G) : Prop :=
  qEq Q.coloredStateNorm qZero

/-- Positive proton / baryon mass gap (`baryonCorr(t) ≤ η^t` with `0 < η < 1`). -/
abbrev HasBaryonMassGap {G : CompactGaugeGroup} (Q : FullQCDTheory G) : Prop :=
  PExists fun η : PosQ =>
    PAnd (qLt (qOfPos η) qOne)
         ((t : N) → qLe (Q.baryonCorr t) (qOfPos (posPow η t)))

/-- Rung 5 condition on a coupled QCD theory `Q`. -/
abbrev SatisfiesRung5 {G : CompactGaugeGroup} (Q : FullQCDTheory G) : Prop :=
  PAnd Q.qcdExists
    (PAnd Q.fermionDetNonneg
      (PAnd (HasChiralBreaking Q)
        (PAnd (HasColorConfinement Q) (HasBaryonMassGap Q))))

/-- Per-group Rung 5 statement. -/
abbrev FullQCDConjectureFor (G : CompactGaugeGroup) : Prop :=
  PExists fun Q : FullQCDTheory G => SatisfiesRung5 Q

/-- **Rung 5 — Full QCD Conjecture** (OPEN beyond existence): for every compact simple gauge
    group `G`, a coupled 4D continuum gauge-fermion theory exists with positive fermion
    determinant, spontaneous chiral symmetry breaking, color confinement, and a positive
    baryon/proton mass gap. -/
abbrev FullQCDConjecture : Prop :=
  (G : CompactGaugeGroup) → G.IsSimple → FullQCDConjectureFor G

-- ============================================================================
-- 3. Rung 5 Motion Rules & Anti-Cheat Countermodel (`FreeQuarkCountermodel`)
-- ============================================================================

/-- Direct introduction of `HasBaryonMassGap` from an explicit baryon decay rate `η < 1` — ZERO proof body! -/
rule qcd_baryon_gap_of_rate {G : CompactGaugeGroup} (Q : FullQCDTheory G) (η : PosQ)
    (hDecay : (t : N) → qLe (Q.baryonCorr t) (qOfPos (posPow η t)))
    (hLt : qLt (qOfPos η) qOne) :
    HasBaryonMassGap Q

/-- Rung 5 forces spontaneous chiral symmetry breaking — ZERO proof body! -/
rule qcd_rung5_implies_chiral_breaking {G : CompactGaugeGroup} (Q : FullQCDTheory G)
    (h5 : SatisfiesRung5 Q) : HasChiralBreaking Q

/-- Rung 5 forces color confinement (`coloredStateNorm = 0`) — ZERO proof body! -/
rule qcd_rung5_implies_color_confinement {G : CompactGaugeGroup} (Q : FullQCDTheory G)
    (h5 : SatisfiesRung5 Q) : HasColorConfinement Q

/-- Rung 5 forces a strictly positive baryon/proton mass gap — ZERO proof body! -/
rule qcd_rung5_implies_baryon_mass_gap {G : CompactGaugeGroup} (Q : FullQCDTheory G)
    (h5 : SatisfiesRung5 Q) : HasBaryonMassGap Q

/-- Color confinement provably forbids any strictly positive colored asymptotic state norm — ZERO proof body! -/
rule qcd_confinement_forbids_free_quarks {G : CompactGaugeGroup} (Q : FullQCDTheory G)
    (hConf : HasColorConfinement Q) : PNot (qPos Q.coloredStateNorm)

/-- **Anti-Cheat Countermodel (`FreeQuarkCountermodel`)**: unconfined quark theory with
    `coloredStateNorm = 1 > 0` is provably rejected by Rung 5 (`¬ SatisfiesRung5`)! -/
def FreeQuarkCountermodel : FullQCDTheory SU2GaugeGroup :=
  { gaugeSector := HiggsPerimeterModel
    quarkMass := qZero
    quarkMass_nonneg := ton!
    fermionDetNonneg := PTrue
    qcdExists := PTrue
    staticLoopPerimeter := PTrue
    chiralCondensate := qOne
    baryonCorr := fun t => qOfPos (posPow posHalf t)
    baryonCorr_nonneg := fun t => qNonneg_ofPos (posPow posHalf t)
    coloredStateNorm := qOne
    coloredStateNorm_nonneg := ton! }

/-- Unconfined free-quark states are provably rejected by Rung 5 — ZERO proof body! -/
claim free_quark_fails_rung5 : PNot (SatisfiesRung5 FreeQuarkCountermodel)

/-- Concrete non-vacuous 4D quaternionic Dirac spinor witness `(hI, hJ)`. -/
def CanonicalQuatSpinor : QuatDiracSpinor := ⟨hI, hJ⟩

claim canonical_spinor_gamma5_involutive :
    spinorEq (chiralGamma5 (chiralGamma5 CanonicalQuatSpinor)) CanonicalQuatSpinor

end ToN
