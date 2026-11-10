import FTN
import BirthProduct

/-!
# Calculus in ε: the derivative and the integral

Proposal. `FTN.lean` is unchanged. Two operations over continuous time, named for FTN:

* `N.derivative f t`: how fast `f` is changing at time `t` (the derivative).
* `N.integral f a b`: `f` added up over continuous time from `a` to `b` (the integral).
* `IntegralFinite f a`: the total of `f` from `a` over all later time is finite.

Proved: they undo each other; ε is its own rate and its own total; a whole turn of τ totals zero;
and the births' law is a statement that one total is finite. Standard axioms only.
-/

namespace N

open MeasureTheory

/-- **The derivative:** how fast `f` is changing at time `t`. -/
noncomputable def derivative (f : ℝ → ℝ) (t : ℝ) : ℝ := deriv f t

/-- **The integral:** `f` added up over continuous time from `a` to `b`. -/
noncomputable def integral (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, f t

/-- The total of `f` from `a` over all later time is finite. -/
def IntegralFinite (f : ℝ → ℝ) (a : ℝ) : Prop := IntegrableOn f (Set.Ioi a)

/-- **ε is its own rate.** -/
theorem derivative_eps (t : ℝ) : N.derivative (fun t => ε ^ t) t = ε ^ t := (eps_hasDerivAt t).deriv

/-- **ε is its own total:** adding `ε^t` up from `a` to `b` gives `ε^b − ε^a`. -/
theorem integral_eps (a b : ℝ) : N.integral (fun t => ε ^ t) a b = ε ^ b - ε ^ a := by
  unfold N.integral
  simp only [eps_rpow]
  exact integral_exp

/-- **The total of the rate is the change.** -/
theorem integral_derivative {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    N.integral (N.derivative f) a b = f b - f a := by
  unfold N.integral N.derivative
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hf.differentiable (by norm_num)).differentiableAt)
    ((hf.continuous_deriv (by norm_num)).intervalIntegrable a b)

/-- **The rate of the total is the thing itself.** -/
theorem derivative_integral {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    N.derivative (fun x => N.integral f a x) t = f t := by
  unfold N.derivative N.integral
  exact hf.deriv_integral f a t

/-- **A whole turn totals zero.** The projection of a turning arrow, added up over one turn. -/
theorem integral_turn : N.integral (fun x => Real.cos (τ * x)) 0 1 = 0 := by
  unfold N.integral
  have hτ : τ ≠ 0 := by unfold τ; positivity
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) hτ, integral_cos]
  simp [τ, Real.sin_two_pi]

/-- **The births' law is one total being finite.** The squared error of the births' power against
the time, discounted by the time to the power `2 + 2δ`, added up over all time from 1. -/
theorem birthAt_iff_integral (δ : ℝ) : BirthAt δ ↔
    IntegralFinite (fun t : ℝ => (birthPower ⌊t⌋₊ - t) ^ 2 / t ^ (2 + 2 * δ)) 1 := by
  unfold IntegralFinite
  have h := energy_clock_change' (fun t => Chebyshev.theta t - t) δ
  have hB : BirthAt δ ↔ IntegrableOn
      (fun t : ℝ => (Chebyshev.theta t - t) ^ 2 * t ^ (-2 * (1 / 2 + δ) - 1)) (Set.Ioi 1) := h.symm
  rw [hB]
  refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  rw [birthPower_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor,
    show (-2 * (1 / 2 + δ) - 1 : ℝ) = -(2 + 2 * δ) by ring, Real.rpow_neg ht0.le, div_eq_mul_inv]

end N

#print axioms N.integral_derivative
#print axioms N.derivative_integral
#print axioms N.integral_eps
#print axioms N.integral_turn
#print axioms N.birthAt_iff_integral
