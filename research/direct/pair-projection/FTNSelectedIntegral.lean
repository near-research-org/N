import FTNPairDirections
import Staircase

/-! Recover the original angular-integral route without replacing the selected
cycles by unweighted prime pairs. The integration variable sweeps one turn;
it is not a second physical clock. This is a proved representation, not an
adoption of new surface notation or a new evolution rule. -/
namespace FTNNative
open MeasureTheory Finset
open scoped FTNSurfaceSyntax

theorem quarter_shift_projection (x : ℝ) :
    (ε^((x - 1/4)·τ)).originProjection = Real.sin (N.τ * x) := by
  rw [epsilon_projection]
  have h : N.τ * (x - 1/4) = N.τ * x - Real.pi / 2 := by unfold N.τ; ring
  rw [h, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- The exact single-cycle density from the saved angular-integral proof.
The selected fractions are retained. Function names and sums are backend code. -/
noncomputable def selectedCycleDensity (n : ℕ) (x : ℝ) : ℝ :=
  ∑ a ∈ (Ioc 0 n).filter (fun a => a.Coprime n),
    N.Staircase.oneStep ((a : ℝ) / n) x * (ε^((x - 1/4)·τ)).originProjection

theorem selectedCycleDensity_integrable (n : ℕ) :
    IntervalIntegrable (selectedCycleDensity n) volume 0 1 := by
  unfold selectedCycleDensity
  simp only [quarter_shift_projection]
  have h := IntervalIntegrable.sum ((Ioc 0 n).filter (fun a => a.Coprime n))
      (fun a _ => N.Staircase.integrable_oneStep ((a : ℝ) / n))
  convert h using 1
  ext x
  simp only [Finset.sum_apply]

theorem selectedCycleDensity_integral (n : ℕ) (hn : 1 ≤ n) :
    N.τ * (∫ x in (0 : ℝ)..1, selectedCycleDensity n x) = (N.spin n : ℝ) := by
  unfold selectedCycleDensity
  simp only [quarter_shift_projection]
  rw [intervalIntegral.integral_finsetSum (fun a _ => N.Staircase.integrable_oneStep _)]
  rw [Finset.mul_sum, N.Staircase.spin_eq_sum_cos n hn]
  apply Finset.sum_congr rfl
  intro a ha
  have ha' := Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have haR : (0 : ℝ) < a := by exact_mod_cast ha'.1
  have hle : (a : ℝ) ≤ n := by exact_mod_cast ha'.2
  rw [N.Staircase.integral_oneStep _ (div_pos haR hnR) ((div_le_one hnR).mpr hle)]
  have hτ : N.τ ≠ 0 := by unfold N.τ; positivity
  field_simp

/-- Sum only the cycles left by the previously proved RH reductions. -/
noncomputable def remainingAngularDensity (K t : ℕ) (x : ℝ) : ℝ :=
  ∑ pair ∈ longOriginPairs K t,
    selectedCycleDensity (unmatchedReturnPeriod pair.1 pair.2) x

theorem remainingAngularDensity_integrable (K t : ℕ) :
    IntervalIntegrable (remainingAngularDensity K t) volume 0 1 := by
  unfold remainingAngularDensity
  have h := IntervalIntegrable.sum (longOriginPairs K t)
      (fun pair _ => selectedCycleDensity_integrable (unmatchedReturnPeriod pair.1 pair.2))
  convert h using 1
  ext x
  simp only [Finset.sum_apply]

/-- Accumulated coefficient during the one-turn angular sweep. -/
noncomputable def remainingAngularAmount (K t : ℕ) (a : ℝ) : Expression :=
  ε^((N.τ * (∫ x in (0 : ℝ)..a, remainingAngularDensity K t x))·τ)

/-- Exact continuous integral representation of the narrowed remainder. -/
theorem remainingAngularAmount_complete (K t : ℕ) :
    DistanceEq (remainingAngularAmount K t 1) (remainingDistance K t) := by
  unfold DistanceEq remainingAngularAmount
  rw [epsilon_amount, remainingDistance_amount, originCoefficient_eq_sum]
  unfold remainingAngularDensity
  rw [intervalIntegral.integral_finsetSum (fun pair _ => selectedCycleDensity_integrable _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro pair _
  rw [selectedCycleDensity_integral]
  · rw [unmatchedReturnPeriod_eq]
  · rw [unmatchedReturnPeriod_eq]
    exact Nat.pos_of_ne_zero (N.exclusivePeriod_squarefree pair.1 pair.2).ne_zero

/-- The integrated coefficient is continuous throughout the angular sweep,
although the density records the selected angular positions with jumps. -/
theorem remainingAngularAmount_continuous (K t : ℕ) :
    ContinuousOn (fun a => (remainingAngularAmount K t a).epsilonAmount)
      (Set.uIcc (0 : ℝ) 1) := by
  simp only [remainingAngularAmount, epsilon_amount]
  exact continuousOn_const.mul
    (intervalIntegral.continuousOn_primitive_interval' (remainingAngularDensity_integrable K t)
      Set.left_mem_uIcc)

/-- The same selected accumulation parameterized from zero to the recorded
endpoint. The density is rescaled explicitly: this is a change of variable,
not an assertion of a new time-evolution law. -/
noncomputable def remainingAccumulation (K t : ℕ) : Expression :=
  ε^((∫ u in (0 : ℝ)..(t : ℝ),
    (N.τ / (t : ℝ)) * remainingAngularDensity K t (u / (t : ℝ)))·τ)

theorem remainingAccumulation_eq (K t : ℕ) (ht : 1 ≤ t) :
    DistanceEq (remainingAccumulation K t) (remainingAngularAmount K t 1) := by
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  unfold DistanceEq remainingAccumulation remainingAngularAmount
  rw [epsilon_amount, epsilon_amount, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ ht0]
  simp only [zero_div, div_self ht0, smul_eq_mul]
  field_simp

theorem remainingAccumulation_exact (K t : ℕ) (ht : 1 ≤ t) :
    DistanceEq (remainingAccumulation K t) (remainingDistance K t) :=
  (remainingAccumulation_eq K t ht).trans (remainingAngularAmount_complete K t)

end FTNNative
#print axioms FTNNative.selectedCycleDensity_integral
#print axioms FTNNative.remainingAngularAmount_complete
#print axioms FTNNative.remainingAngularAmount_continuous

#print axioms FTNNative.remainingAccumulation_exact
