prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG

/-!
# Yang–Mills Rung 2: Infinite-Volume Uniqueness & Universality (`yang_mills/uniqueness/Main.lean`)

Status: OPEN (not proved by `OpenAI-YM-20261028`, which extracts a subsequence and allows a
`phaseMeasure` mixture over `Character`).

Strengthens Rung 1 by requiring:
  1. `UniqueVacuum T`: all phases/vacua yield identical continuum Euclidean correlators,
  2. `T.fullLimitUniversal`: full continuum limit without subsequence extraction, independent
     of the regular lattice discretization.
-/

open ToN

-- Verified downward ladder link (discharged by the Equilibrium Engine, 0 axioms)
claim uniqueness_implies_existence :
    YMUniqueUniversality → YMExistence

-- ============================================================================
-- OPEN TARGET — Rung 2 (`YMUniqueUniversality`)
-- ============================================================================

/-- **Rung 2 Conjecture (`YMUniqueUniversality`)**: every compact simple gauge group `G` admits
    a Rung 1 continuum Yang–Mills theory with a unique pure vacuum and universal full limit. -/
claim yang_mills_uniqueness :
    (G : CompactGaugeGroup) → G.IsSimple →
      PExists fun T : ContinuumYMTheory G =>
        PAnd (SatisfiesRung1 T)
          (PAnd (UniqueVacuum T) T.fullLimitUniversal)
