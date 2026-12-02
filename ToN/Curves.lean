prelude
import ToN.Kernel
import ToN.Rationals
import ToN.NumberFields
import ToN.Adeles

/-!
# Theory of N (`ToN`) — Standard Library: `Curves` (`ToN/Curves.lean`)

CM Elliptic Curves, Formal Groups, Katz Differential Operators, Theta Products,
Integral Vacuums, and Jet Divisibility (`grh-compact/src/New/Curve` & `Derivatives`):
  - `EllipticCurveQ`: Weierstrass curve `y² = x³ + a x + b` with exact discriminant
    `Δ = -16 (4 a³ + 27 b²)` & concrete non-singular CM curve `y² = x³ - x` (`j = 1728`, CM by `ℚ(i)`)!
  - `FormalJet`: `dt² = 0` formal-parameter jet (`DualQ` lifted from Kernel's `Time.lean`)
  - `KatzOperator`: differential operator raising modular weight by `2` with iterated jet
    divisibility & vacuum integrality (`jetDivides_iter`)!
  - Registers all motion rules globally via `@[ton]`.
-/

namespace ToN

-- ============================================================================
-- 1. Concrete Weierstrass Elliptic Curves & CM Witness (`y² = x³ - x`, CM by `ℚ(i)`)
-- ============================================================================

structure WeierstrassCurve : Type where
  a : Q
  b : Q

/-- Discriminant `Δ(a, b) = -16 * (4 a³ + 27 b²)` (non-zero iff the curve is smooth). -/
def curveDiscriminant (E : WeierstrassCurve) : Q :=
  let a3 := E.a * (E.a * E.a)
  let b2 := E.b * E.b
  let q16 := qOfN (nMul n4 n4)
  let q27 := qOfN (nMul n3 (nMul n3 n3))
  qNeg (q16 * (qFour * a3 + q27 * b2))

/-- Concrete CM elliptic curve `E_1728 : y² = x³ - x` (CM by `GaussianCM = ℚ(i)`!). -/
def cmCurve1728 : WeierstrassCurve := ⟨qNegOne, qZero⟩

/-- `E_1728` has exact discriminant `Δ = 64` (smooth / non-singular at every odd prime!). -/
@[ton] theorem cmCurve1728_discriminant :
    qEq (curveDiscriminant cmCurve1728) (qOfN (nMul n8 n8)) := .refl

def onCurve (E : WeierstrassCurve) (x y : Q) : Prop :=
  qEq (y * y) (x * (x * x) + E.a * x + E.b)

/-- Concrete rational torsion point `(0, 0)` lies on `E_1728 : y² = x³ - x`. -/
@[ton] theorem origin_on_cmCurve1728 : onCurve cmCurve1728 qZero qZero := .refl

-- ============================================================================
-- 2. Formal Groups, Katz Differential Operators & Jet Divisibility (`New/Curve`)
-- ============================================================================

/-- A CM curve equipped with formal-group coordinate, integral vacuum, theta products,
    and Katz differential operator `katzD` (exact distillation of `New/Curve/`). -/
structure CMJetSystem : Type 1 where
  cm : CMExtension
  Form : Type
  weight : Form → N
  vacuum : Form
  katzD : Form → Form
  katzD_weight : (f : Form) → PEq (weight (katzD f)) (nAdd (weight f) n2)
  jetNorm : Form → PosQ
  isIntegral : Form → Prop
  vacuum_integral : isIntegral vacuum
  katzD_preserves_integral : (f : Form) → isIntegral f → isIntegral (katzD f)
  divFactor : PosQ
  katzD_divisibility : (f : Form) → isIntegral f → posLe (jetNorm (katzD f)) (jetNorm f * divFactor)

def iterKatz (J : CMJetSystem) : N → J.Form → J.Form
  | .zero, f => f
  | .succ k, f => J.katzD (iterKatz J k f)

/-- Iterated Katz differentiation keeps the vacuum integral at EVERY jet depth `k`! -/
@[ton] theorem katz_iter_integral (J : CMJetSystem) :
    (k : N) → J.isIntegral (iterKatz J k J.vacuum)
  | .zero => J.vacuum_integral
  | .succ k => J.katzD_preserves_integral (iterKatz J k J.vacuum) (katz_iter_integral J k)

/-- Iterated Katz Jet Divisibility: `‖D^k(vac)‖ ≤ ‖vac‖ · divFactor^k` (`KatzDivisibility.lean`)! -/
@[ton] theorem katz_iter_jet_bound (J : CMJetSystem) :
    (k : N) → posLe (J.jetNorm (iterKatz J k J.vacuum))
                    (J.jetNorm J.vacuum * posPow J.divFactor k)
  | .zero => posLe_of_eq (posEq_symm (posMul_one_right (J.jetNorm J.vacuum)))
  | .succ k =>
    have ih := katz_iter_jet_bound J k
    have step := J.katzD_divisibility (iterKatz J k J.vacuum) (katz_iter_integral J k)
    have hMul := posLe_mul_le ih (posLe_refl J.divFactor)
    posLe_trans step (posLe_trans hMul (posLe_of_eq (posMul_assoc (J.jetNorm J.vacuum) (posPow J.divFactor k) J.divFactor)))

end ToN
