import FTNBaseIsomorphism

/-!
Calculus on the confirmed distance coefficient. These conditional theorems
connect an accumulated FTN expression to its rate; they do not prescribe a
projection source or introduce a surface integral operator. The endpoint
theorem allows a continuous accumulated amount and a rate integrable on the
interval, with differentiability required only in its interior.
-/

namespace FTNNative
open MeasureTheory Set
open scoped FTNSurfaceSyntax

/-- Integrating a coefficient's rate recovers its change in epsilon units. -/
theorem coefficient_integral_eq_change
    (F : ℝ → Expression) (rate : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hc : ContinuousOn (fun t => (F t).epsilonAmount) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => (F t).epsilonAmount) (rate t) t)
    (hi : IntervalIntegrable rate volume a b) :
    (∫ t in a..b, rate t) = (F b).epsilonAmount - (F a).epsilonAmount :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd hi

/-- With zero initial amount, the integral is precisely the final distance.
The expression retains the original base on the left. -/
theorem coefficient_integral_recovers
    (F : ℝ → Expression) (rate : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hzero : (F a).epsilonAmount = 0)
    (hc : ContinuousOn (fun t => (F t).epsilonAmount) (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => (F t).epsilonAmount) (rate t) t)
    (hi : IntervalIntegrable rate volume a b) :
    DistanceEq (F b) (ε^((∫ t in a..b, rate t)·τ)) := by
  change (F b).epsilonAmount = _
  rw [epsilon_amount, coefficient_integral_eq_change F rate a b hab hc hd hi, hzero,
    sub_zero]

/-- For a continuous rate, the integral coefficient has that derivative. -/
theorem continuous_integral_coefficient_rate (rate : ℝ → ℝ)
    (hc : Continuous rate) (a t : ℝ) :
    HasDerivAt (fun t => (ε^((∫ u in a..t, rate u)·τ)).epsilonAmount)
      (rate t) t := by
  simp only [epsilon_amount]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Re-expressing the accumulated distance in another base keeps its rate. -/
theorem base_change_preserves_coefficient_rate (F : ℝ → Expression)
    (b : Base) (rate t : ℝ)
    (h : HasDerivAt (fun t => (F t).epsilonAmount) rate t) :
    HasDerivAt (fun t => ((F t).inBase b).epsilonAmount) rate t := by
  have heq : (fun t => ((F t).inBase b).epsilonAmount) =
      (fun t => (F t).epsilonAmount) := by
    funext t
    exact ((F t).inBase_preserves_distance b).symm
  rw [heq]
  exact h

/-- Constant rate, written directly in the coefficient without a new wrapper. -/
theorem constant_rate_accumulation (c t : ℝ) :
    ε^((∫ _ in (0 : ℝ)..t, c)·τ) = ε^((c*t)·τ) := by
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, mul_comm t c]

/-- A rate expressed in turn units changes by the same base ratio as distance.
The independent parameter is unchanged; this is not an independent-coordinate
partial derivative. -/
theorem Base.changeTo_hasDerivAt (a b : Base) {f : ℝ → ℝ} {rate t : ℝ}
    (h : HasDerivAt f rate t) :
    HasDerivAt (fun u => a.changeTo b (f u)) (a.changeTo b rate) t := by
  simpa only [Base.changeTo_apply] using
    (h.const_mul (a.period : ℝ)).div_const (b.period : ℝ)

/-- Accumulating a rate and then converting bases agrees with converting
that rate first. This is a change of output units, not of the integration
parameter. -/
theorem Base.changeTo_integral (a b : Base) (rate : ℝ → ℝ) (s t : ℝ) :
    a.changeTo b (∫ u in s..t, rate u) =
      ∫ u in s..t, a.changeTo b (rate u) := by
  simp only [Base.changeTo_apply, intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]

/-- Rate conversion remains consistent through the next base. -/
theorem Base.changeTo_hasDerivAt_next (a b c : Base)
    {f : ℝ → ℝ} {rate t : ℝ} (h : HasDerivAt f rate t) :
    HasDerivAt (fun u => b.changeTo c (a.changeTo b (f u)))
      (a.changeTo c rate) t := by
  simpa only [Base.changeTo_next] using
    b.changeTo_hasDerivAt c (a.changeTo_hasDerivAt b h)

/-- The concrete turn ratio discussed with Pedro, in the existing syntax. -/
theorem three_turns_in_two (t : ℝ) :
    (3^(t·τ)).inBase (.prime ⟨2, Nat.prime_two⟩) = 2^((3*t/2)·τ) := rfl

theorem three_turns_in_two_rate (t : ℝ) :
    HasDerivAt (fun u : ℝ =>
      ((3^(u·τ)).inBase (.prime ⟨2, Nat.prime_two⟩)).turns) (3/2) t := by
  change HasDerivAt (fun u : ℝ => 3*u/2) (3/2) t
  convert ((hasDerivAt_id t).const_mul 3).div_const 2 using 1 <;> norm_num

end FTNNative

#print axioms FTNNative.coefficient_integral_recovers
#print axioms FTNNative.continuous_integral_coefficient_rate
#print axioms FTNNative.base_change_preserves_coefficient_rate
#print axioms FTNNative.constant_rate_accumulation
#print axioms FTNNative.Base.changeTo_hasDerivAt
#print axioms FTNNative.Base.changeTo_integral
#print axioms FTNNative.Base.changeTo_hasDerivAt_next
#print axioms FTNNative.three_turns_in_two
#print axioms FTNNative.three_turns_in_two_rate
