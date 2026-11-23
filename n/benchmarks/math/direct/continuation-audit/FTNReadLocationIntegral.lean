import FTNFiniteInitialData

/-! Proposed construction only, not adopted notation or a new core law.
Absorb both scalar factors into the reading location. The output is an actual
integral of the integer tally over one epsilon turn. Its reading locations
remain unbounded near the zero endpoint; no finite-computation claim is made.
-/
namespace FTNReadLocationIntegral
open FTNNative FTNBirthSource FTNInverseExtensionAudit FTNRateDefinedKernelPreview
open FTNTwoInputPreview FTNRealSliceData FTNRemoveExcludedPoint FTNCRRateTable
open MeasureTheory Set
open scoped FTNSurfaceSyntax

noncomputable def readLocation (x r : ℝ) : ℝ :=
  if 0 < r then r ^ (-(x⁻¹)) else 0

noncomputable def reading (x r : ℝ) : ℤ :=
  N.tally (N.bornBy ⌊readLocation x r⌋₊) ⌊readLocation x r⌋₊

theorem reading_eq_walk (x r : ℝ) : reading x r = N.walk ⌊readLocation x r⌋₊ :=
  saturated_tally _

theorem transform_eq_reading_Ioi (x : ℝ) (hx : 0 < x) :
    nativeTransform x = ∫ r : ℝ in Ioi 0, (reading x r : ℂ) := by
  have h := mellin_comp_rpow
    (fun t : ℝ => ((ruleDistance ⌊t⌋₊).epsilonAmount : ℂ)) (1 : ℂ) (-(x⁻¹))
  have ha : |-(x⁻¹)|⁻¹ = x := by simp [abs_neg, abs_inv, abs_of_pos hx]
  have hb : (1 : ℂ) / ((-(x⁻¹) : ℝ) : ℂ) = -(x : ℂ) := by
    push_cast
    field_simp
  rw [ha, hb] at h
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul] at h
  simp only [Complex.real_smul] at h
  rw [nativeTransform, mellin, ← h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change 0 < r at hr
  dsimp only
  rw [ruleDistance_eq_walk, reading_eq_walk]
  simp only [readLocation, if_pos hr]
  norm_cast

theorem reading_zero_after_one (x r : ℝ) (hx : 0 < x) (hr : 1 < r) :
    reading x r = 0 := by
  have hl : readLocation x r < 1 := by
    rw [readLocation, if_pos (by linarith : 0 < r)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hr (neg_neg_of_pos (inv_pos.mpr hx))
  rw [reading_eq_walk, Nat.floor_eq_zero.mpr hl]
  simp [N.walk]

theorem reading_zero_before_start (x r : ℝ) (hr : r ≤ 0) : reading x r = 0 := by
  rw [reading_eq_walk]
  simp [readLocation, not_lt.mpr hr, N.walk]

theorem transform_eq_reading_interval (x : ℝ) (hx : 0 < x) :
    nativeTransform x = ∫ r in (0 : ℝ)..1, (reading x r : ℂ) := by
  rw [transform_eq_reading_Ioi x hx,
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ)) (by
    intro r hr
    simp [reading_zero_before_start x r (le_of_not_gt hr)])]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro r hr
  have h : r ≤ 0 ∨ 1 < r := by
    simpa only [mem_Ioc, not_and_or, not_lt, not_le] using hr
  rcases h with h | h
  · simp [reading_zero_before_start x r h]
  · simp [reading_zero_after_one x r hx h]

/-- This is an actual integral distance. The plain integer source is not
asserted to be a distance or to equal a continuous physical-spin integral. -/
noncomputable def initialDistance (x : ℝ) : Expression :=
  ε^((∫ r in (0 : ℝ)..1, (reading x r : ℝ))·τ)

theorem initial_distance_eq (x : ℝ) (hx : 0 < x) :
    (initialDistance x).epsilonAmount = (nativeTransform x).re := by
  rw [transform_eq_reading_interval x hx]
  simp only [initialDistance, epsilon_amount]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have h := integral_complex_ofReal (f := fun r : ℝ => (reading x r : ℝ))
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
  simp only [Complex.ofReal_intCast] at h
  rw [h, Complex.ofReal_re]

def ReadingData (G : Field) : Prop :=
  ∀ x : ℝ, x ∈ Ioo 2 3 →
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).1 (initialDistance x) ∧
    DistanceEq (G (ε^(x·τ)) (ε^(0·τ))).2 (ε^(0·τ))

theorem reading_data_iff (G : Field) : ReadingData G ↔ RealSliceData G := by
  constructor <;> intro h x hx <;> have hh := h x hx
  · simpa only [DistanceEq, epsilon_amount, initial_distance_eq x (by linarith [hx.1])] using hh
  · simpa only [DistanceEq, epsilon_amount, initial_distance_eq x (by linarith [hx.1])] using hh

theorem RH_iff_reading_data : RiemannHypothesis ↔
    ∃ G : Field, RespectsDistance G ∧ ReadingData G ∧ readField G 1 = 0 ∧
      ∀ z ∈ fullDomain, DifferentiableAt ℝ (readField G) z ∧
        RateTable (fderiv ℝ (readField G) z) := by
  simp only [reading_data_iff]
  exact RH_iff_full_continuation

end FTNReadLocationIntegral
#print axioms FTNReadLocationIntegral.initial_distance_eq
#print axioms FTNReadLocationIntegral.RH_iff_reading_data
