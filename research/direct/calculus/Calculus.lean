import FTN
import BirthProduct

/-!
# Calculus in ε: the rate and the total

Proposal. `FTN.lean` is unchanged. Two operations over continuous time, named for FTN:

* `rate f t`: how fast `f` is changing at time `t` (the derivative).
* `total f a b`: `f` added up over continuous time from `a` to `b` (the integral).
* `TotalFinite f a`: the total of `f` from `a` over all later time is finite.

Proved: they undo each other; ε is its own rate and its own total; a whole turn of τ totals zero;
and the births' law is a statement that one total is finite. Standard axioms only.
-/

namespace N

open MeasureTheory

/-- **The rate:** how fast `f` is changing at time `t`. -/
noncomputable def rate (f : ℝ → ℝ) (t : ℝ) : ℝ := deriv f t

/-- **The total:** `f` added up over continuous time from `a` to `b`. -/
noncomputable def total (f : ℝ → ℝ) (a b : ℝ) : ℝ := ∫ t in a..b, f t

/-- The total of `f` from `a` over all later time is finite. -/
def TotalFinite (f : ℝ → ℝ) (a : ℝ) : Prop := IntegrableOn f (Set.Ioi a)

/-- **ε is its own rate.** -/
theorem rate_eps (t : ℝ) : rate (fun t => ε ^ t) t = ε ^ t := (eps_hasDerivAt t).deriv

/-- **ε is its own total:** adding `ε^t` up from `a` to `b` gives `ε^b − ε^a`. -/
theorem total_eps (a b : ℝ) : total (fun t => ε ^ t) a b = ε ^ b - ε ^ a := by
  unfold total
  simp only [eps_rpow]
  exact integral_exp

/-- **The total of the rate is the change.** -/
theorem total_rate {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a b : ℝ) :
    total (rate f) a b = f b - f a := by
  unfold total rate
  exact intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hf.differentiable (by norm_num)).differentiableAt)
    ((hf.continuous_deriv (by norm_num)).intervalIntegrable a b)

/-- **The rate of the total is the thing itself.** -/
theorem rate_total {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    rate (fun x => total f a x) t = f t := by
  unfold rate total
  exact hf.deriv_integral f a t

/-- **A whole turn totals zero.** The projection of a turning arrow, added up over one turn. -/
theorem total_turn : total (fun x => Real.cos (τ * x)) 0 1 = 0 := by
  unfold total
  have hτ : τ ≠ 0 := by unfold τ; positivity
  rw [intervalIntegral.integral_comp_mul_left (fun y => Real.cos y) hτ, integral_cos]
  simp [τ, Real.sin_two_pi]

/-- **The births' law is one total being finite.** The squared error of the births' height against
the time, discounted by the time to the power `2 + 2δ`, added up over all time from 1. -/
theorem birthAt_iff_total (δ : ℝ) : BirthAt δ ↔
    TotalFinite (fun t : ℝ => (birthHeight ⌊t⌋₊ - t) ^ 2 / t ^ (2 + 2 * δ)) 1 := by
  unfold TotalFinite
  have h := energy_clock_change' (fun t => Chebyshev.theta t - t) δ
  have hB : BirthAt δ ↔ IntegrableOn
      (fun t : ℝ => (Chebyshev.theta t - t) ^ 2 * t ^ (-2 * (1 / 2 + δ) - 1)) (Set.Ioi 1) := h.symm
  rw [hB]
  refine integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  rw [birthHeight_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor,
    show (-2 * (1 / 2 + δ) - 1 : ℝ) = -(2 + 2 * δ) by ring, Real.rpow_neg ht0.le, div_eq_mul_inv]

end N

/-- Unconditional RH. The failed goal is that one total over continuous time is finite. No
hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthLaw
  intro δ hδ
  rw [N.birthAt_iff_total]
  -- Missing: this total is finite, for every δ > 0.
  done

#print axioms N.total_rate
#print axioms N.rate_total
#print axioms N.total_eps
#print axioms N.total_turn
#print axioms N.birthAt_iff_total
