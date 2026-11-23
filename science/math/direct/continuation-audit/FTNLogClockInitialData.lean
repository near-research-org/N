import FTNRemoveExcludedPoint
import FTNRateDefinedKernelPreview

/-! Exact log-clock presentation of the existing initial integral. The growth
map stays backend-only under the user's explicit decision. This removes a
separate logarithm and reciprocal-rate construction from the displayed data;
it does not adopt a new FTN integration or multiplication syntax. -/
namespace FTNLogClockInitialData
open FTNNative FTNBirthSource FTNInverseExtensionAudit FTNRateDefinedKernelPreview
open FTNTwoInputPreview FTNRealSliceData FTNRemoveExcludedPoint FTNCRRateTable
open MeasureTheory Set
open scoped FTNSurfaceSyntax

noncomputable def logClockIntegrand (x u : ℝ) : ℂ :=
  (Real.exp (-x*u) : ℂ) * ((ruleDistance ⌊Real.exp u⌋₊).epsilonAmount : ℂ)

theorem kernel_change (x u : ℝ) :
    Real.exp u * (initialKernel (ε^(x·τ)) (ε^((Real.exp u)·τ))).epsilonAmount =
      Real.exp (-x*u) := by
  rw [initial_kernel_amount _ _ (by simpa only [epsilon_amount] using Real.exp_pos u)]
  simp only [epsilon_amount, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]
  rw [← Real.exp_add]
  congr 1
  ring

theorem transform_eq_log_clock_univ (x : ℝ) :
    nativeTransform x = (x : ℂ) * ∫ u : ℝ, logClockIntegrand x u := by
  rw [transform_eq_rate_kernel]
  rw [← integral_comp_exp]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with u
  change (Real.exp u : ℂ) *
    (((initialKernel (ε^(x·τ)) (ε^((Real.exp u)·τ))).epsilonAmount : ℂ) *
      ((ruleDistance ⌊Real.exp u⌋₊).epsilonAmount : ℂ)) = _
  rw [← mul_assoc, ← Complex.ofReal_mul, kernel_change]
  rfl

theorem log_integrand_zero_before_start (x u : ℝ) (hu : u < 0) :
    logClockIntegrand x u = 0 := by
  have he : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
  have hn : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.mpr he
  simp [logClockIntegrand, hn, ruleDistance_eq_walk, N.walk]

/-- The log clock starts at zero; negative log-clock positions contribute
zero source data. No new assumption of convergence is introduced. -/
theorem transform_eq_log_clock (x : ℝ) :
    nativeTransform x = (x : ℂ) * ∫ u : ℝ in Ioi 0, logClockIntegrand x u := by
  rw [transform_eq_log_clock_univ]
  congr 1
  rw [← integral_Ici_eq_integral_Ioi]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  exact log_integrand_zero_before_start x u (lt_of_not_ge hu)

/-- Read source and reading location are explicit: the finite birth tally
is read at the completed epsilon turns reached by the existing growth map. -/
theorem log_integrand_birth_reading (x u : ℝ) :
    logClockIntegrand x u = (Real.exp (-x*u) : ℂ) *
      ((N.tally (N.bornBy ⌊Real.exp u⌋₊) ⌊Real.exp u⌋₊ : ℤ) : ℂ) := by
  unfold logClockIntegrand
  rw [ruleDistance_eq_walk, saturated_tally]
  norm_cast

noncomputable def logClockTransform (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ u : ℝ in Ioi 0,
    (Real.exp (-x*u) : ℂ) *
      ((N.tally (N.bornBy ⌊Real.exp u⌋₊) ⌊Real.exp u⌋₊ : ℤ) : ℂ)

theorem log_clock_transform_eq (x : ℝ) : logClockTransform x = nativeTransform x := by
  rw [transform_eq_log_clock]
  simp only [logClockTransform, log_integrand_birth_reading]

def LogClockData (G : Field) : Prop :=
  ∀ x : ℝ, x ∈ Ioo 2 3 →
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).1 (ε^(((logClockTransform x).re)·τ)) ∧
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).2 (ε^(0·τ))

/-- Full unchanged RH equivalence, using the simpler initial-data formula
and the region with the artificial excluded point removed. -/
theorem RH_iff_log_clock_data : RiemannHypothesis ↔
    ∃ G : Field, RespectsDistance G ∧ LogClockData G ∧ readField G 1 = 0 ∧
      ∀ z ∈ fullDomain, DifferentiableAt ℝ (readField G) z ∧
        RateTable (fderiv ℝ (readField G) z) := by
  simpa only [LogClockData, log_clock_transform_eq, RealSliceData] using
    RH_iff_full_continuation

end FTNLogClockInitialData
#print axioms FTNLogClockInitialData.transform_eq_log_clock
#print axioms FTNLogClockInitialData.RH_iff_log_clock_data
