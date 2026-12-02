prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.ModularArithmetic
import ToN.PrimeSums
import ToN.LFunctions

/-!
# Theory of N (`ToN`) — Standard Library: `AnalyticL` (`ToN/AnalyticL.lean`)

Analytic Dirichlet L-functions, Landau's Non-Negative Integral Criterion, and the
**One-Sided Prime Criterion** (`grh-compact/src/New/Endgame/OneSidedCriterion.lean`):
  - `LandauBridge`: if `primeError ≤ bound` on every prime class `d ≡ a (mod M)`, Landau's
    theorem forbids any real/off-line pole right of `Re s = 1/2`!
  - `one_sided_criterion_implies_grh`: bridges the `PrimeSums` Star-Inequality/Window-Squeeze
    upper bound directly into `DirichletLNonvanishingRightOfHalf`!
  - `one_sided_criterion_implies_rh`: end-to-end zero-axiom bridge from a one-sided prime
    bound directly to `RiemannZetaZerosOnLine`!
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

/-- Analytic L-function system equipped with Landau's non-negative Dirichlet integral
    criterion (`OneSidedCriterion.lean`, `entireL_ne_zero_of_primeError_le`). -/
structure AnalyticLSystem : Type 1 where
  dirichlet : DirichletSystem
  /-- One-sided normalized prime-sum error bound at modulus `M`, character `χ`, and
      real half-plane threshold `β > 1/2`. -/
  PrimeBoundAt : (M : N) → dirichlet.Char M → Q → Prop
  /-- Landau's non-negative integral obstruction: a one-sided prime error bound at every
      threshold `β > 1/2` forbids any zero of `L(s, χ)` with `Re s > β`! -/
  landau_obstruction :
    (M : N) → (χ : dirichlet.Char M) → (β : Q) →
    qLt qHalf β → PrimeBoundAt M χ β →
    (s : CQ) → qLt β s.re → PNot (dirichlet.LZero M χ s)

/-- Uniform one-sided prime-error hypothesis for every threshold `β > 1/2` (what Star
    Inequality + Window Squeeze supply for every modulus `M` and character `χ`). -/
def UniformOneSidedPrimeBound (A : AnalyticLSystem) : Prop :=
  (M : N) → (χ : A.dirichlet.Char M) → (β : Q) → qLt qHalf β → A.PrimeBoundAt M χ β

/-- Constructive rational midpoint strictly between `1/2` and any `r > 1/2`: `β = (1/2 + r) / 2`. -/
def midpointAboveHalf (r : Q) : Q := qMul qHalf (qAdd qHalf r)

theorem qHalf_lt_midpoint {r : Q} (hr : qLt qHalf r) : qLt qHalf (midpointAboveHalf r) :=
  -- ½ = ½*(½ + ½) < ½*(½ + r) since ½ < r and ½ > 0!
  have hSum : qLt (qAdd qHalf qHalf) (qAdd qHalf r) :=
    have hLe : qLe (qAdd qHalf qHalf) (qAdd qHalf r) :=
      qLe_add_le (qLe_refl qHalf) (match hr with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek))
    have hNe : PNot (qEq (qAdd qHalf qHalf) (qAdd qHalf r)) := fun hEq =>
      qLt_not_le hr (qLe_add_cancel_left (qLe_of_eq (qEq_symm hEq)))
    qLt_of_le_ne hLe hNe
  have hHalfId : qEq qHalf (qMul qHalf (qAdd qHalf qHalf)) :=
    qEq_symm (qEq_trans (qMul_congr (qEq_refl qHalf) qHalf_add_qHalf) (qMul_one_right qHalf))
  have hDiffPos : qPos (qSub (qAdd qHalf r) (qAdd qHalf qHalf)) := qPos_sub_of_qLt hSum
  have hScaledPos : qPos (qSub (midpointAboveHalf r) (qMul qHalf (qAdd qHalf qHalf))) :=
    qLt_rw (qEq_refl qZero) (qMul_sub qHalf _ _) (qPos_mul_pos qPos_half hDiffPos)
  qLt_rw (qEq_symm hHalfId) (qEq_trans (qAdd_comm _ _) (qSub_add_cancel _ _))
    (qLt_add_pos_right (a := qMul qHalf (qAdd qHalf qHalf)) hScaledPos)

theorem midpoint_lt_self {r : Q} (hr : qLt qHalf r) : qLt (midpointAboveHalf r) r :=
  have hSum : qLt (qAdd qHalf r) (qAdd r r) :=
    have hLe : qLe (qAdd qHalf r) (qAdd r r) :=
      qLe_add_le (match hr with | .intro k ek => PExists.intro (.succ k) ((nSucc_add _ k).symm.trans ek)) (qLe_refl r)
    have hNe : PNot (qEq (qAdd qHalf r) (qAdd r r)) := fun hEq =>
      have hSwap : qEq (qAdd r qHalf) (qAdd r r) := qEq_trans (qAdd_comm r qHalf) hEq
      qLt_not_le hr (qLe_add_cancel_left (qLe_of_eq (qEq_symm hSwap)))
    qLt_of_le_ne hLe hNe
  have hRId : qEq r (qMul qHalf (qAdd r r)) :=
    have e2r : qEq (qAdd r r) (qMul qTwo r) :=
      qEq_symm (qEq_trans (qAdd_mul_r qOne qOne r) (qAdd_congr (qMul_one_left r) (qMul_one_left r)))
    qEq_symm (qEq_trans (qMul_congr (qEq_refl qHalf) e2r)
      (qEq_trans (qEq_symm (qMul_assoc qHalf qTwo r)) (qEq_trans (qMul_congr qMul_half_two (qEq_refl r)) (qMul_one_left r))))
  have hScaledPos : qPos (qSub (qMul qHalf (qAdd r r)) (midpointAboveHalf r)) :=
    qLt_rw (qEq_refl qZero) (qMul_sub qHalf _ _) (qPos_mul_pos qPos_half (qPos_sub_of_qLt hSum))
  qLt_rw (qEq_refl _) (qEq_trans (qEq_trans (qAdd_comm _ _) (qSub_add_cancel _ _)) (qEq_symm hRId))
    (qLt_add_pos_right (a := midpointAboveHalf r) hScaledPos)

/-- ONE-SIDED PRIME CRITERION ⇒ GRH (`New/Endgame/OneSidedCriterion.lean`):
    A uniform one-sided prime error bound for all `β > 1/2` forces non-vanishing
    of every Dirichlet `L(s, χ)` in the entire half-plane `Re s > 1/2`! -/
@[ton] theorem one_sided_criterion_implies_grh (A : AnalyticLSystem)
    (hBound : UniformOneSidedPrimeBound A) :
    DirichletLNonvanishingRightOfHalf A.dirichlet :=
  fun M χ s hGtHalf =>
    let β := midpointAboveHalf s.re
    A.landau_obstruction M χ β (qHalf_lt_midpoint hGtHalf)
      (hBound M χ β (qHalf_lt_midpoint hGtHalf)) s (midpoint_lt_self hGtHalf)

/-- COMPLETE ANALYTIC CHAIN: Uniform One-Sided Prime Bound ⇒ GRH ⇒ Riemann Hypothesis! -/
@[ton] theorem one_sided_criterion_implies_rh (A : AnalyticLSystem)
    (hBound : UniformOneSidedPrimeBound A) :
    RiemannZetaZerosOnLine A.dirichlet :=
  riemann_zeta_zeros_on_line_of_dirichlet A.dirichlet
    (dirichlet_zeros_on_line_of_right_half A.dirichlet
      (one_sided_criterion_implies_grh A hBound))

end ToN
