prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.QuatFermions

/-!
# Yang–Mills Rung 5: Full QCD with Dynamical Quarks (`yang_mills/full_qcd/Main.lean`)

Status: OPEN beyond existence (OpenAI's Massive QCD and chiral gauge existence packages remain
under committee review; chiral symmetry breaking, color confinement, and hadron/proton mass
generation are completely open).

With dynamical quarks, static Wilson loops screen back to a perimeter law (string breaking), so
Rung 5 states the three real-world QCD phenomena on a coupled 4D Euclidean gauge-fermion theory:
  1. Spontaneous chiral symmetry breaking (`|⟨ψ̄ψ⟩| > 0`),
  2. Color confinement (`coloredStateNorm = 0`, no free colored asymptotic states),
  3. Positive proton / baryon mass gap (`baryonCorr(t) ≤ η^t`, `0 < η < 1`).
-/

open ToN

-- Verified anti-cheat checks (discharged by the Equilibrium Engine, 0 axioms)
claim free_quark_rejected :
    PNot (SatisfiesRung5 FreeQuarkCountermodel)

claim rung5_forbids_free_quarks {G : CompactGaugeGroup} (Q : FullQCDTheory G)
    (h5 : SatisfiesRung5 Q) :
    PNot (qPos Q.coloredStateNorm)

-- ============================================================================
-- OPEN TARGET — Rung 5 (`FullQCDConjecture`)
-- ============================================================================

/-- **Rung 5 Conjecture (`FullQCDConjecture`)**: every compact simple gauge group `G` admits a
    coupled 4D continuum QCD theory with positive fermion determinant, spontaneous chiral
    symmetry breaking, color confinement, and a strictly positive baryon/proton mass gap. -/
claim full_qcd :
    (G : CompactGaugeGroup) → G.IsSimple →
      PExists fun Q : FullQCDTheory G =>
        PAnd Q.qcdExists
          (PAnd Q.fermionDetNonneg
            (PAnd (HasChiralBreaking Q)
              (PAnd (HasColorConfinement Q) (HasBaryonMassGap Q))))
