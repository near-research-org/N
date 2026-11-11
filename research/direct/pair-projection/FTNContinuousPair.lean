import FTNPairDirections
import FTNCoefficientCalculus

/-! Continuous accumulation of the pairwise projection of the existing prime
trajectories. The native result retains its accumulated coefficient. The
integral sign and the definition name are backend notation only. This is a
specified calculation, not a new Isomorphism law or an assumed RH bridge. -/
namespace FTNNative
open MeasureTheory
open scoped FTNSurfaceSyntax

noncomputable def continuousPairAmount (p q : PrimeBase) (t : ℝ) : Expression :=
  ε^((∫ u in (0 : ℝ)..t,
    (ε^((u / (p.val : ℝ) - u / (q.val : ℝ))·τ)).originProjection)·τ)

/-- The accumulated coefficient differentiates to the actual continuous
projection; no integer sampling or interval-held source appears. -/
theorem continuousPairAmount_rate (p q : PrimeBase) (t : ℝ) :
    HasDerivAt (fun x => (continuousPairAmount p q x).epsilonAmount)
      (ε^((t / (p.val : ℝ) - t / (q.val : ℝ))·τ)).originProjection t := by
  apply continuous_integral_coefficient_rate
  simp only [epsilon_projection]
  fun_prop

/-- Exact value, including the equal-base case. This is backend evaluation,
not a proposed sine or conditional symbol for the user's surface syntax. -/
theorem continuousPairAmount_value (p q : PrimeBase) (t : ℝ) :
    (continuousPairAmount p q t).epsilonAmount =
      if N.τ / (p.val : ℝ) - N.τ / (q.val : ℝ) = 0 then t
      else Real.sin ((N.τ / (p.val : ℝ) - N.τ / (q.val : ℝ)) * t) /
        (N.τ / (p.val : ℝ) - N.τ / (q.val : ℝ)) := by
  unfold continuousPairAmount
  rw [epsilon_amount]
  simp only [epsilon_projection]
  have hfun : (fun u : ℝ => Real.cos (N.τ * (u / p.val - u / q.val))) =
      (fun u => Real.cos ((N.τ / p.val - N.τ / q.val) * u)) := by
    funext u
    congr 1
    ring
  rw [hfun]
  by_cases h : N.τ / (p.val : ℝ) - N.τ / (q.val : ℝ) = 0
  · simp [h]
  · rw [ite_eq_right h, intervalIntegral.integral_comp_mul_left Real.cos h,
      integral_cos]
    simp [div_eq_mul_inv, mul_comm]

theorem continuousPairAmount_self (p : PrimeBase) (t : ℝ) :
    DistanceEq (continuousPairAmount p p t) (ε^(t·τ)) := by
  unfold DistanceEq
  rw [continuousPairAmount_value, epsilon_amount]
  simp

/-- At epsilon amount 3, bases 2 and 3 have continuously accumulated zero
pair projection. This is not a claim that either spin has travelled zero. -/
theorem continuousPairAmount_two_three :
    DistanceEq (continuousPairAmount ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ 3)
      (ε^(0·τ)) := by
  unfold DistanceEq
  rw [continuousPairAmount_value, epsilon_amount]
  norm_num only [Nat.cast_ofNat]
  have hν : N.τ / (2 : ℝ) - N.τ / 3 ≠ 0 := by
    have hp := Real.pi_pos
    unfold N.τ
    linarith
  rw [ite_eq_right hν]
  have h : (N.τ / (2 : ℝ) - N.τ / 3) * 3 = Real.pi := by
    unfold N.τ
    ring
  rw [h, Real.sin_pi, zero_div]

end FTNNative
#print axioms FTNNative.continuousPairAmount_rate
#print axioms FTNNative.continuousPairAmount_value
#print axioms FTNNative.continuousPairAmount_self
#print axioms FTNNative.continuousPairAmount_two_three
