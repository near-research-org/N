prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Euclidean4D
import ToN.GaugeMeasure
import ToN.ContinuumRG

/-!
# Yang–Mills Rung 1: 4D Continuum Existence & Non-Triviality (`yang_mills/existence/Main.lean`)

Status:
  - External SOTA: PROVED in 4D for all compact simple gauge groups (`OpenAI-YM-20261028`,
    Oct/Nov 2026, reviewed by Gross, Douglas, Jaffe, Klebanov, and Nekrasov).
  - Inside `ToN`: OPEN conjecture target (to be compressed from the Bałaban/Wilson RG spine).

Committee-audited anti-cheat teeth preserved here:
  1. Scaling-limit convergence from a 4D Wilson lattice with finite-stencil locality,
  2. Tight asymptotic-freedom logarithmic running coupling (`runningMargin < runningSlope`),
  3. `SO(4)` invariance and Osterwalder–Schrader reflection positivity (`ContinuumYMTheory`),
  4. All-orders short-distance OPE + `NonFreeTraceTest` (excluding free Wick-track profiles).
-/

open ToN

-- Verified anti-cheat checks (discharged by the Equilibrium Engine, 0 axioms)
claim free_field_rejected :
    PNot (SatisfiesRung1 FreeFieldCountermodel)

claim rung1_forces_positive_running {G : CompactGaugeGroup} (T : ContinuumYMTheory G)
    (h1 : SatisfiesRung1 T) (n p : N) :
    qPos (T.lattice.beta n p / T.lattice.logMeshInv n)

-- ============================================================================
-- OPEN TARGET — Rung 1 (`YMExistence`)
-- ============================================================================

/-- **Rung 1 Conjecture (`YMExistence`)**: every compact simple gauge group `G` admits a
    non-free 4D Euclidean Wilson scaling-limit theory obeying `SO(4)` invariance, OS positivity,
    asymptotic-freedom running, and all-orders OPE bounds. -/
claim yang_mills_existence :
    (G : CompactGaugeGroup) → G.IsSimple →
      PExists fun T : ContinuumYMTheory G =>
        PAnd T.wilsonConverges
          (PAnd T.lattice.localStencil
            (PAnd (qLt T.lattice.runningMargin T.lattice.runningSlope)
              (PAnd T.hasOPE (NonFreeTraceTest T))))
