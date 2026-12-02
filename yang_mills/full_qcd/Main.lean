prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.QuatFermions
import ToN.OSTransfer

/-!
# Yang–Mills Rung 5: Full QCD with Dynamical Quarks (`yang_mills/full_qcd/Main.lean`)

Status: OPEN beyond existence (OpenAI's Massive QCD and chiral gauge existence packages remain
under committee review; chiral symmetry breaking, color confinement, and hadron/proton mass
generation are completely open).

With dynamical quarks, static Wilson loops screen back to a perimeter law (string breaking), so
Rung 5 connects back to Pure Yang–Mills (Rungs 1–3 + Unique Vacuum) through the heavy-quark
decoupling limit `m_q → ∞` (`HeavyQuarkDecoupling` in `ToN.OSTransfer`)!
-/

open ToN

-- Verified anti-cheat checks & heavy-quark decoupling bridge back to Pure Yang–Mills (0 axioms)
claim free_quark_rejected :
    PNot (SatisfiesRung5 FreeQuarkCountermodel)

claim rung5_forbids_free_quarks {G : CompactGaugeGroup} (Q : FullQCDTheory G)
    (h5 : SatisfiesRung5 Q) :
    PNot (qPos Q.coloredStateNorm)

claim heavy_quark_decoupling_bridge {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (D : HeavyQuarkDecoupling T) (C : OSClusterSystem T)
    (hQCD : (m : N) → SatisfiesRung5 (D.qcdFamily m)) :
    PAnd (SatisfiesRung3 T) (UniqueVacuum T)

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
