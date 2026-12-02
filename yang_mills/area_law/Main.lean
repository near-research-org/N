prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG

/-!
# Yang–Mills Rung 4: Continuum Wilson-Loop Area Law (`yang_mills/area_law/Main.lean`)

Status: OPEN (top rung of pure non-Abelian Yang–Mills; strictly stronger than bare Mass Gap,
since Higgs / screened perimeter-law models have a Mass Gap without an Area Law).

Strengthens Rung 3 with permanent confinement of static color sources: rectangular `R × T`
Wilson loops decay exponentially in 2D interior area `W(R, T) ≤ η^(R · T)` (`σ = -ln(η) > 0`),
surviving the weak-coupling continuum limit `a → 0`.
-/

open ToN

-- Verified downward ladder link, Higgs witness & Near's Hypothesis SDPI trigger (0 axioms)
claim area_law_implies_mass_gap :
    YMConfinement → ClayYMMassGap

claim higgs_perimeter_has_mass_gap :
    PAnd (qLt (qOfPos posHalf) qOne)
         ((t : N) → qLe (HiggsPerimeterModel.conn2 t) (qOfPos (posPow posHalf t)))

claim nears_sdpi_envelope_drives_area_law {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (ηMax : PosQ) (probe : Q)
    (hLt : qLt (qOfPos ηMax) qOne)
    (hp : qLe probe qOne)
    (hDom : (R Tt : N) → qLe (T.wilsonLoop R Tt) (qMul (qOfPos (posPow ηMax (nMul R Tt))) probe)) :
    PAnd (HasContinuumAreaLaw T) (HasContinuumMassGap T)

-- ============================================================================
-- OPEN TARGET — Rung 4 (`YMConfinement`)
-- ============================================================================

/-- **Rung 4 Conjecture (`YMConfinement`)**: every compact simple gauge group `G` admits a
    4D continuum Yang–Mills theory obeying a strict Wilson-loop Area Law `W(R, T) ≤ η^(R · T)`
    with `0 < η < 1` (`σ > 0`). -/
claim yang_mills_area_law :
    (G : CompactGaugeGroup) → G.IsSimple →
      PExists fun T : ContinuumYMTheory G =>
        PAnd (SatisfiesRung3 T)
          (PExists fun η : PosQ =>
            PAnd (qLt (qOfPos η) qOne)
                 ((R Tt : N) → qLe (T.wilsonLoop R Tt) (qOfPos (posPow η (nMul R Tt)))))
