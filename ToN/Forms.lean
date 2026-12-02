prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Heights

/-!
# Theory of N (`ToN`) — Standard Library: `Forms` (`ToN/Forms.lean`)

Modular Forms, 2D Seesaw Lift Grids, and Short & Enough Forms (**Theorems A & B**):
  1. **2D Seesaw Lift Exchange (`SeesawTurn`, `SeesawChain`):**
     Distills `grh-compact/src/New/Exchange` (`one_square_identity` & `TwoGridPath.Turn`) —
     chaining commuting lift/transposed-lift squares transfers periods across an entire
     `m × n` grid by multiplying the per-square factors!
  2. **Level-Pays-Excess Annihilation (`level_pays_excess_motion` & `height_per_row_motion`):**
     Distills `grh-compact/src/New/Endgame/ShortAndEnough.lean` (`Data.heightPerRow_le`):
     `m * a * (w + G)` annihilates identically across the jet-excess and level bounds!

Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

-- ============================================================================
-- 1. 2D Seesaw Lift Exchange (`TwoGridPath` / `Exchange.one_square_identity`)
-- ============================================================================

/-- One commuting square turn across a 2D lift / transposed-lift seesaw grid:
    moving a grid path across one square scales the period value by `factor`. -/
structure SeesawTurn (P : Type) : Type where
  src : P
  dst : P
  val : P → Q
  factor : Q
  transfer : qEq (val dst) (qMul factor (val src))

/-- A finite sequence of composable 2D seesaw turns from path `p₀` to path `pₙ`. -/
inductive SeesawChain (P : Type) (val : P → Q) : P → P → Type where
  | nil : (p : P) → SeesawChain P val p p
  | cons : {p q r : P} → (factor : Q) →
      qEq (val q) (qMul factor (val p)) →
      SeesawChain P val q r → SeesawChain P val p r

/-- Total accumulated transfer scalar along a 2D seesaw turn chain. -/
def seesawFactor {P : Type} {val : P → Q} : {p r : P} → SeesawChain P val p r → Q
  | _, _, .nil _ => qOne
  | _, _, .cons c _ rest => qMul (seesawFactor rest) c

/-- Chaining any `k` seesaw square turns transfers the period value by `seesawFactor` — ZERO proof body! -/
rule seesaw_grid_transfer_motion {P : Type} {val : P → Q} {p r : P}
    (chain : SeesawChain P val p r) :
    qEq (val r) (qMul (seesawFactor chain) (val p))

-- ============================================================================
-- 2. Short & Enough Forms — Level-Pays-Excess (`ShortAndEnough.lean`)
-- ============================================================================

/-- Exact Level-Pays-Excess Annihilation (`m * a * wG` cancels to `0`) — ZERO proof body! -/
rule level_pays_excess_motion
    {m a wG jetExcess stirlingErr levelSlack logN : Q}
    (hm : qNonneg m) (ha : qNonneg a)
    (hExcess : qLe jetExcess (a * wG + stirlingErr))
    (hLevel : qLe (m * wG - levelSlack) logN) :
    qLe (m * jetExcess - a * logN) (m * stirlingErr + a * levelSlack)

/-- Full `heightPerRow_le` upper bound (`New/Endgame/ShortAndEnough.lean`) — ZERO proof body! -/
rule height_per_row_motion
    {h_main m_rem tops m a wG jetExcess stirlingErr levelSlack logN : Q}
    (htops : qNonneg tops) (hm : qNonneg m) (ha : qNonneg a)
    (hExcess : qLe jetExcess (a * wG + stirlingErr))
    (hLevel : qLe (m * wG - levelSlack) logN) :
    qLe ((h_main - m_rem) + tops * (m * jetExcess - a * logN))
        ((h_main - m_rem) + tops * (m * stirlingErr + a * levelSlack))

end ToN
