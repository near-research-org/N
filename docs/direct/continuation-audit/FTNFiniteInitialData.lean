import FTNLogClockInitialData

/-! Closed backend audit, NOT adopted FTN notation. Reciprocal substitution
places the existing initial integral on one finite interval. Its source still
uses arbitrarily large finite birth sets near zero. This is not a finite
calculation, nor an elimination of the analytic endpoint requirement. -/
namespace FTNFiniteInitialData
open FTNNative FTNBirthSource FTNInverseExtensionAudit FTNRateDefinedKernelPreview
open FTNTwoInputPreview FTNRealSliceData FTNRemoveExcludedPoint FTNCRRateTable
open MeasureTheory Set
open scoped FTNSurfaceSyntax

noncomputable def finiteIntegrand (x r : ℝ) : ℂ :=
  (r : ℂ) ^ ((x : ℂ) - 1) * ((ruleDistance ⌊r⁻¹⌋₊).epsilonAmount : ℂ)

theorem transform_eq_reciprocal (x : ℝ) :
    nativeTransform x = (x : ℂ) * ∫ r : ℝ in Ioi 0, finiteIntegrand x r := by
  unfold nativeTransform
  rw [← mellin_comp_inv]
  rfl

theorem finite_integrand_zero (x r : ℝ) (hr : r ≤ 0 ∨ 1 < r) :
    finiteIntegrand x r = 0 := by
  have hi : r⁻¹ < 1 := inv_lt_one_iff₀.mpr hr
  have hn : ⌊r⁻¹⌋₊ = 0 := Nat.floor_eq_zero.mpr hi
  simp [finiteIntegrand, hn, ruleDistance_eq_walk, N.walk]

/-- Exact finite-interval identity. Convergence and endpoint behavior are
separate analytic facts, not consequences of the finite interval spelling. -/
theorem transform_eq_finite_interval (x : ℝ) :
    nativeTransform x = (x : ℂ) * ∫ r in (0 : ℝ)..1, finiteIntegrand x r := by
  rw [transform_eq_reciprocal]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (by
    intro r hr
    exact finite_integrand_zero x r (Or.inl (le_of_not_gt hr)))]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have h : r ≤ 0 ∨ 1 < r := by
    simpa only [mem_Ioc, not_and_or, not_lt, not_le] using hr
  exact finite_integrand_zero x r h

theorem finite_integrand_birth_reading (x r : ℝ) :
    finiteIntegrand x r = (r : ℂ) ^ ((x : ℂ) - 1) *
      ((N.tally (N.bornBy ⌊r⁻¹⌋₊) ⌊r⁻¹⌋₊ : ℤ) : ℂ) := by
  unfold finiteIntegrand
  rw [ruleDistance_eq_walk, saturated_tally]
  norm_cast

noncomputable def finiteTransform (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ r in (0 : ℝ)..1,
    (r : ℂ) ^ ((x : ℂ) - 1) *
      ((N.tally (N.bornBy ⌊r⁻¹⌋₊) ⌊r⁻¹⌋₊ : ℤ) : ℂ)

theorem finite_transform_eq (x : ℝ) : finiteTransform x = nativeTransform x := by
  rw [transform_eq_finite_interval]
  simp only [finiteTransform, finite_integrand_birth_reading]

def FiniteData (G : Field) : Prop :=
  ∀ x : ℝ, x ∈ Ioo 2 3 →
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).1 (ε^(((finiteTransform x).re)·τ)) ∧
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).2 (ε^(0·τ))

theorem RH_iff_finite_data : RiemannHypothesis ↔
    ∃ G : Field, RespectsDistance G ∧ FiniteData G ∧ readField G 1 = 0 ∧
      ∀ z ∈ fullDomain, DifferentiableAt ℝ (readField G) z ∧
        RateTable (fderiv ℝ (readField G) z) := by
  simpa only [FiniteData, finite_transform_eq, RealSliceData] using
    RH_iff_full_continuation

end FTNFiniteInitialData
#print axioms FTNFiniteInitialData.transform_eq_finite_interval
#print axioms FTNFiniteInitialData.RH_iff_finite_data
