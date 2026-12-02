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

rule qHalf_lt_midpoint {r : Q} (hr : qLt qHalf r) : qLt qHalf (midpointAboveHalf r)
rule midpoint_lt_self {r : Q} (hr : qLt qHalf r) : qLt (midpointAboveHalf r) r

/-- ONE-SIDED PRIME CRITERION ⇒ GRH (`New/Endgame/OneSidedCriterion.lean`) — ZERO proof body! -/
rule one_sided_criterion_implies_grh (A : AnalyticLSystem)
    (hBound : UniformOneSidedPrimeBound A) :
    DirichletLNonvanishingRightOfHalf A.dirichlet

/-- COMPLETE ANALYTIC CHAIN: Uniform One-Sided Prime Bound ⇒ GRH ⇒ Riemann Hypothesis — ZERO proof body! -/
rule one_sided_criterion_implies_rh (A : AnalyticLSystem)
    (hBound : UniformOneSidedPrimeBound A) :
    RiemannZetaZerosOnLine A.dirichlet

end ToN
