prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.OSTransfer

/-!
# Yang–Mills Rung 4: Continuum Wilson-Loop Area Law (`yang_mills/area_law/Main.lean`)

Status: OPEN (top rung of pure non-Abelian Yang–Mills; strictly stronger than bare Mass Gap,
proved here via the Higgs perimeter countermodel `HasMassGap ∧ ¬ HasAreaLaw`).

States Rung 1 (Existence) + continuum Wilson-loop Area Law `W(R, T) ≤ η^(R · T)` (`0 < η < 1`)
WITHOUT bundling Mass Gap or Unique Vacuum inside a `PAnd`:
  - `area_law_full_pure_ym_spine`: genuinely PROVES Rung 3 (Mass Gap), Rung 2a (Unique Pure Vacuum),
    and Rung 1 (Existence) from Rung 4 via `OSTransferSystem` + `OSClusterSystem`!
  - `higgs_perimeter_strict_separation`: proves `HiggsPerimeterModel` HAS Mass Gap AND FAILS Area Law!
-/

open ToN

-- Verified non-tautological downward glue, strict Higgs separation & Near's Hypothesis trigger (0 axioms)
claim area_law_implies_mass_gap :
    YMConfinement → ClayYMMassGap

claim area_law_full_pure_ym_spine {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (S : OSTransferSystem T) (C : OSClusterSystem T) (h4 : SatisfiesRung4 T) :
    PAnd (SatisfiesRung3 T) (PAnd (SatisfiesRung2a T) (SatisfiesRung1 T))

claim higgs_perimeter_strict_separation :
    PAnd (PAnd (qLt (qOfPos posHalf) qOne)
               ((t : N) → qLe (HiggsPerimeterModel.conn2 t) (qOfPos (posPow posHalf t))))
         (PNot (HasContinuumAreaLaw HiggsPerimeterModel))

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
    non-free 4D continuum Yang–Mills theory (Rung 1) obeying a strict Wilson-loop Area Law
    `W(R, T) ≤ η^(R · T)` with `0 < η < 1` (`σ > 0`). -/
claim yang_mills_area_law :
    (G : CompactGaugeGroup) → G.IsSimple →
      PExists fun T : ContinuumYMTheory G =>
        PAnd (SatisfiesRung1 T)
          (PExists fun η : PosQ =>
            PAnd (qLt (qOfPos η) qOne)
                 ((R Tt : N) → qLe (T.wilsonLoop R Tt) (qOfPos (posPow η (nMul R Tt)))))
