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

/-- Chaining any `k` seesaw square turns transfers the period value by `seesawFactor`
    (exact categorical induction matching `D.exists_transfersPeriods_first_last`)! -/
@[ton] theorem seesaw_grid_transfer_motion {P : Type} {val : P → Q} :
    {p r : P} → (chain : SeesawChain P val p r) →
    qEq (val r) (qMul (seesawFactor chain) (val p))
  | p, _, .nil _ => qEq_symm (qMul_one_left (val p))
  | p, _, .cons c hStep rest =>
    have ih := seesaw_grid_transfer_motion rest
    qEq_trans ih
      (qEq_trans (qMul_congr (qEq_refl (seesawFactor rest)) hStep)
                 (qEq_symm (qMul_assoc (seesawFactor rest) c (val p))))

-- ============================================================================
-- 2. Short & Enough Forms — Level-Pays-Excess (`ShortAndEnough.lean`)
-- ============================================================================

/-- Exact Level-Pays-Excess Annihilation (`m * a * wG` cancels to `0`):
    Given `jetExcess ≤ a * wG + stirlingErr` and `m * wG - levelSlack ≤ logN`
    with `m ≥ 0`, `a ≥ 0`, deduce:
      `m * jetExcess - a * logN ≤ m * stirlingErr + a * levelSlack`. -/
@[ton] theorem level_pays_excess_motion
    {m a wG jetExcess stirlingErr levelSlack logN : Q}
    (hm : qNonneg m) (ha : qNonneg a)
    (hExcess : qLe jetExcess (a * wG + stirlingErr))
    (hLevel : qLe (m * wG - levelSlack) logN) :
    qLe (m * jetExcess - a * logN) (m * stirlingErr + a * levelSlack) :=
  have s1 : qLe (qMul m jetExcess) (qMul m (qAdd (qMul a wG) stirlingErr)) :=
    qLe_trans (qLe_of_eq (qMul_comm m jetExcess))
      (qLe_trans (qLe_mul_nonneg hExcess hm) (qLe_of_eq (qMul_comm _ m)))
  have s2 : qLe (qMul a (qSub (qMul m wG) levelSlack)) (qMul a logN) :=
    qLe_trans (qLe_of_eq (qMul_comm a _))
      (qLe_trans (qLe_mul_nonneg hLevel ha) (qLe_of_eq (qMul_comm logN a)))
  have s3 : qLe (qSub (qMul m jetExcess) (qMul a logN))
                (qSub (qMul m (qAdd (qMul a wG) stirlingErr)) (qMul a (qSub (qMul m wG) levelSlack))) :=
    qSub_le_sub s1 s2
  let M1 := qMul m (qMul a wG)
  let M2 := qMul a (qMul m wG)
  have eM : qEq M1 M2 :=
    qEq_trans (qEq_symm (qMul_assoc m a wG))
      (qEq_trans (qMul_congr (qMul_comm m a) (qEq_refl wG)) (qMul_assoc a m wG))
  have eL := qMul_add m (qMul a wG) stirlingErr
  have eR : qEq (qNeg (qMul a (qSub (qMul m wG) levelSlack))) (qAdd (qNeg M2) (qMul a levelSlack)) :=
    have r1 := qMul_sub a (qMul m wG) levelSlack
    have r2 := qNeg_congr r1
    qEq_trans r2 (qEq_trans (qNeg_add M2 (qNeg (qMul a levelSlack)))
      (qAdd_congr (qEq_refl (qNeg M2)) (qNeg_neg (qMul a levelSlack))))
  have eSum := qAdd_congr eL eR
  have eShuffle := qAdd4 M1 (qMul m stirlingErr) (qNeg M2) (qMul a levelSlack)
  have eCancelM : qEq (qAdd M1 (qNeg M2)) qZero :=
    qEq_trans (qAdd_congr eM (qEq_refl (qNeg M2))) (qAdd_neg_self M2)
  have eFinal := qEq_trans (qAdd_congr eCancelM (qEq_refl _)) (qAdd_zero_left _)
  qLe_trans s3 (qLe_of_eq (qEq_trans eSum (qEq_trans eShuffle eFinal)))

/-- Full `heightPerRow_le` upper bound (`New/Endgame/ShortAndEnough.lean`):
    scales `level_pays_excess_motion` by `tops ≥ 0` and adds `h_main - m_rem`. -/
@[ton] theorem height_per_row_motion
    {h_main m_rem tops m a wG jetExcess stirlingErr levelSlack logN : Q}
    (htops : qNonneg tops) (hm : qNonneg m) (ha : qNonneg a)
    (hExcess : qLe jetExcess (a * wG + stirlingErr))
    (hLevel : qLe (m * wG - levelSlack) logN) :
    qLe ((h_main - m_rem) + tops * (m * jetExcess - a * logN))
        ((h_main - m_rem) + tops * (m * stirlingErr + a * levelSlack)) :=
  qLe_add_le (qLe_refl (qSub h_main m_rem))
    (qLe_trans (qLe_of_eq (qMul_comm tops _))
      (qLe_trans (qLe_mul_nonneg (level_pays_excess_motion hm ha hExcess hLevel) htops)
                 (qLe_of_eq (qMul_comm _ tops))))

end ToN
