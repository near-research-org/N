import FTN
import Kernel.Dynamics

/-!
The quaternion Gram table is computed in the kernel's rational Hamilton algebra.
The integral embedding preserves both the product and its squared norm, so the
Hurwitz lattice can use integer division while retaining the same norm.
-/

namespace Kernel.Ledger

open Kernel.Algebra

attribute [ton_fold] qNorm2_mul qNorm2_conj_eq qNorm2_scale qNorm2_qPow
attribute [ton_fold] qDot_add_left qDot_add_right qDot_scale_left qDot_scale_right
attribute [ton_law] qNorm2_nonneg

/-- Right multiplication scales every entry of the Gram matrix by the norm. -/
@[ton_fold] law qDot_right_mul (u v q : QuatQ) :
    qDot (qMul u q) (qMul v q) = qDot u v * qNorm2 q

/-- Integral coordinates in the kernel's rational quaternion algebra. -/
@[ton_unfold] def integralSpin (a : Near.Quat Int) : QuatQ := ⟨a.w, a.x, a.y, a.z⟩

@[ton_fold] theorem integralSpin_mul (a b : Near.Quat Int) :
    integralSpin (Near.qMul a b) = qMul (integralSpin a) (integralSpin b) := by
  ext <;> simp [integralSpin, Near.qMul, qMul]

@[ton_fold] theorem integralSpin_norm (a : Near.Quat Int) :
    qNorm2 (integralSpin a) = ((Near.qNorm2 a : Int) : Rat) := by
  simp [qNorm2, qDot, integralSpin, Near.qNorm2, Near.qDot]

/-- Radial agreement and imaginary torque account for the entire norm product. -/
law spin_radial_torque_split (u q : QuatQ) :
    qNorm2 u * qNorm2 q =
      qDot u q * qDot u q + qNorm2 (qIm (qMul u (qConj q)))

/-- Torque is nonnegative, so radial agreement is bounded by the norm product. -/
law quat_cauchy_schwarz (u q : QuatQ) :
    qDot u q * qDot u q ≤ qNorm2 u * qNorm2 q

/-- Gram table and scaled projection for the orthogonal frame q, iq, jq, kq. -/
law quat_4d_adelic_table_split (q u : QuatQ) :
    let e₁ := qMul qI q
    let e₂ := qMul qJ q
    let e₃ := qMul qK q
    let D := qNorm2 q
    qDot q e₁ = 0 ∧ qDot q e₂ = 0 ∧ qDot q e₃ = 0 ∧
    qDot e₁ e₂ = 0 ∧ qDot e₁ e₃ = 0 ∧ qDot e₂ e₃ = 0 ∧
    qNorm2 e₁ = D ∧ qNorm2 e₂ = D ∧ qNorm2 e₃ = D ∧
    qScale D u = qAdd (qAdd (qScale (qDot u q) q) (qScale (qDot u e₁) e₁))
                      (qAdd (qScale (qDot u e₂) e₂) (qScale (qDot u e₃) e₃))

/-- Multiplication by the lattice index factors the squared length by its square. -/
law three_term_lift_defect (k a b : Int) :
    (k * a) * (k * a) + (k * b) * (k * b) = (k * k) * (a * a + b * b)

/-- For an orthogonal integral frame, the product of norms is the squared lattice index. -/
law adelic_table_split_2d (a b c d : Int) (horth : a * c + b * d = 0) :
    (a * a + b * b) * (c * c + d * d) = (a * d - b * c) * (a * d - b * c)

/-- The perpendicular frame reconstructs an integral vector after clearing its norm denominator. -/
law adelic_proj_split_2d (a b x y : Int) :
    let D := a * a + b * b
    let c₁ := x * a + y * b
    let c₂ := -x * b + y * a
    D * x = c₁ * a + c₂ * (-b) ∧ D * y = c₁ * b + c₂ * a ∧
    (a * a + b * b) * ((-b) * (-b) + a * a) = D * D

end Kernel.Ledger
