prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG

/-!
# Yang–Mills Rung 3: Clay Millennium Mass Gap (`yang_mills/mass_gap/Main.lean`)

Status: OPEN (Clay Mathematics Institute Millennium Prize Problem, Jaffe–Witten 2000).

Strengthens Rung 2 with a strictly positive continuum mass gap `Δ = -ln(η) > 0`, expressed
natively in Euclidean Osterwalder–Schrader form as exponential clustering of connected
two-point correlators `conn2(t) ≤ η^t` for some `0 < η < 1`.
-/

open ToN

-- Verified downward ladder link & Abelian countermodel (0 axioms)
claim mass_gap_implies_uniqueness :
    ClayYMMassGap → YMUniqueUniversality

claim abelian_u1_weak_coupling_no_uniform_gap :
    PNot (PExists fun Δ : Q => PAnd (qPos Δ) ((k : N) → qLe Δ (qOfPos (Near.unitFrac k))))

-- ============================================================================
-- OPEN TARGET — Rung 3 (`ClayYMMassGap`)
-- ============================================================================

/-- **Rung 3 Conjecture (`ClayYMMassGap`)**: every compact simple gauge group `G` admits a
    unique, non-free 4D continuum Yang–Mills theory with a strictly positive mass gap `Δ > 0`. -/
claim yang_mills_mass_gap :
    (G : CompactGaugeGroup) → G.IsSimple →
      PExists fun T : ContinuumYMTheory G =>
        PAnd (SatisfiesRung2 T)
          (PExists fun η : PosQ =>
            PAnd (qLt (qOfPos η) qOne)
                 ((t : N) → qLe (T.conn2 t) (qOfPos (posPow η t))))
