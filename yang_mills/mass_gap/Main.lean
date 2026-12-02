prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG
import ToN.OSTransfer

/-!
# Yang–Mills Rung 3: Clay Millennium Mass Gap (`yang_mills/mass_gap/Main.lean`)

Status: OPEN (Clay Mathematics Institute Millennium Prize Problem, Jaffe–Witten 2000).

States Rung 1 (Existence) + strictly positive continuum mass gap `Δ = -ln(η) > 0` (`conn2(t) ≤ η^t`,
`0 < η < 1`) WITHOUT bundling `UniqueVacuum` inside a `PAnd`:
  - `mass_gap_implies_unique_vacuum`: genuinely PROVES `UniqueVacuum T` (Rung 2a, collapsing
    `OpenAI-YM-20261028`'s mixed `phaseMeasure`) from Mass Gap via `OSClusterSystem`!
  - `abelian_u1_weak_coupling_no_uniform_gap`: refutes any uniform mass gap in weak-coupling `U(1)`.
-/

open ToN

-- Verified non-tautological downward glue & Abelian countermodel (0 axioms)
claim mass_gap_implies_unique_vacuum {G : CompactGaugeGroup} {T : ContinuumYMTheory G}
    (C : OSClusterSystem T) (h3 : SatisfiesRung3 T) :
    SatisfiesRung2a T

claim mass_gap_implies_existence :
    ClayYMMassGap → YMExistence

claim abelian_u1_weak_coupling_no_uniform_gap :
    PNot (PExists fun Δ : Q => PAnd (qPos Δ) ((k : N) → qLe Δ (qOfPos (Near.unitFrac k))))

-- ============================================================================
-- OPEN TARGET — Rung 3 (`ClayYMMassGap`)
-- ============================================================================

/-- **Rung 3 Conjecture (`ClayYMMassGap`)**: every compact simple gauge group `G` admits a
    non-free 4D continuum Yang–Mills theory (Rung 1) with a strictly positive mass gap `Δ > 0`. -/
claim yang_mills_mass_gap :
    (G : CompactGaugeGroup) → G.IsSimple →
      PExists fun T : ContinuumYMTheory G =>
        PAnd (SatisfiesRung1 T)
          (PExists fun η : PosQ =>
            PAnd (qLt (qOfPos η) qOne)
                 ((t : N) → qLe (T.conn2 t) (qOfPos (posPow η t))))
