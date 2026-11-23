import FTNReadLocationIntegral

/-! A complete rate specification for the proposed read-location construction.
All rates use epsilon input turns and epsilon output distances. The curve
parameter is a construction parameter, not another physical clock or a third
PDE input. These specifications require user acceptance before native adoption.
-/
namespace FTNReadLocationRates
open FTNNative FTNRateDefinedKernelPreview FTNReadLocationIntegral
open FTNInverseExtensionAudit FTNRealSliceData MeasureTheory
open scoped FTNSurfaceSyntax

/-- Hold the current position fixed during this inner, constant-rate integral. -/
noncomputable def positionRate (parameter position : Expression) : Expression :=
  constantRateDistance (ε^((-position.epsilonAmount)·τ)) parameter

noncomputable def positionCurve (parameter : Expression) (u : ℝ) : Expression :=
  ε^((Real.exp (-parameter.epsilonAmount * u))·τ)

theorem position_start (parameter : Expression) :
    DistanceEq (positionCurve parameter 0) (ε^(1·τ)) := by
  simp [DistanceEq, positionCurve, epsilon_amount]

theorem position_rate (parameter : Expression) (u : ℝ) :
    HasDerivAt (fun v => (positionCurve parameter v).epsilonAmount)
      (positionRate parameter (positionCurve parameter u)).epsilonAmount u := by
  have h := ((hasDerivAt_id u).const_mul (-parameter.epsilonAmount)).exp
  simp only [positionCurve, epsilon_amount, positionRate, constant_rate_amount]
  convert h using 1 <;> first | rfl | (dsimp; ring)

def PositionSpecification (parameter : Expression) (F : ℝ → Expression) : Prop :=
  DistanceEq (F 0) (ε^(1·τ)) ∧
    ∀ u, HasDerivAt (fun v => (F v).epsilonAmount)
      (positionRate parameter (F u)).epsilonAmount u

theorem position_unique (parameter : Expression) (F : ℝ → Expression)
    (h : PositionSpecification parameter F) (u : ℝ) :
    DistanceEq (F u) (positionCurve parameter u) := by
  have h0 : (F 0).epsilonAmount = 1 := by simpa [DistanceEq, epsilon_amount] using h.1
  let g : ℝ → ℝ := fun v => (F v).epsilonAmount * Real.exp (parameter.epsilonAmount * v)
  have hg : ∀ v, HasDerivAt g 0 v := by
    intro v
    have hf := h.2 v
    simp only [positionRate, constant_rate_amount, epsilon_amount] at hf
    convert hf.mul (((hasDerivAt_id v).const_mul parameter.epsilonAmount).exp) using 1 <;>
      first | rfl | (dsimp; ring)
  have hc := is_const_of_deriv_eq_zero (fun v => (hg v).differentiableAt)
    (fun v => (hg v).deriv) u 0
  have he : (F u).epsilonAmount * Real.exp (parameter.epsilonAmount * u) = 1 := by
    simpa [g, h0] using hc
  change (F u).epsilonAmount = _
  simp only [positionCurve, epsilon_amount]
  apply mul_right_cancel₀ (Real.exp_ne_zero (parameter.epsilonAmount * u))
  rw [he, ← Real.exp_add]
  have hz : -parameter.epsilonAmount * u + parameter.epsilonAmount * u = 0 := by ring
  rw [hz, Real.exp_zero]

/-- The paired source curve uses the previously reviewed self-rate rule. -/
noncomputable def sourceCurve (u : ℝ) : Expression := selfRateDistance (ε^(u·τ))

theorem source_specification : SelfRate sourceCurve := self_rate_specification

theorem paired_location (x u : ℝ) (hx : 0 < x) :
    readLocation x (positionCurve (ε^(x·τ)) u).epsilonAmount =
      (sourceCurve u).epsilonAmount := by
  simp only [positionCurve, epsilon_amount, sourceCurve, selfRateDistance]
  rw [readLocation, if_pos (Real.exp_pos _), Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  congr 1
  field_simp

/-- Every strictly positive integral position has a finite paired location. -/
theorem position_reaches (x r : ℝ) (hx : 0 < x) (hr : 0 < r) :
    (positionCurve (ε^(x·τ)) (-Real.log r / x)).epsilonAmount = r := by
  simp only [positionCurve, epsilon_amount]
  have he : -x * (-Real.log r / x) = Real.log r := by field_simp
  rw [he, Real.exp_log hr]

/-- A positive cutoff confines every source reading to a single finite
birth stage. No complete infinite prime family is used at that cutoff. -/
theorem finite_cutoff_readings (x a r : ℝ) (hx : 0 < x) (ha : 0 < a) (har : a ≤ r) :
    ⌊readLocation x r⌋₊ ≤ ⌊readLocation x a⌋₊ := by
  apply Nat.floor_mono
  simp only [readLocation, if_pos ha, if_pos (lt_of_lt_of_le ha har)]
  exact Real.rpow_le_rpow_of_nonpos ha har (neg_nonpos.mpr (inv_nonneg.mpr hx.le))

/-- Actual integrability on the initial segment; the total-integral fallback
to zero cannot be responsible for the checked distance identity. -/
theorem reading_integrable (x : ℝ) (hx : 1 < x) :
    IntervalIntegrable (fun r => (reading x r : ℝ)) volume 0 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  intro hz
  have he := initial_distance_eq x (by linarith)
  simp only [initialDistance, epsilon_amount, hz] at he
  have hf : nativeTransform x = 0 := Complex.ext he.symm (transform_im_zero hx)
  have hi := native_inverse_on_initial_domain (show 1 < (x : ℂ).re from hx)
  rw [hf, mul_zero] at hi
  exact zero_ne_one hi

/-- The distances obtained by starting at a positive position extend
continuously to zero. This is proved, not supplied as an RH assumption. -/
theorem truncated_distance_continuous (x : ℝ) (hx : 1 < x) :
    ContinuousOn (fun a : ℝ => ∫ r in a..1, (reading x r : ℝ)) (Set.uIcc 0 1) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (reading_integrable x hx)
    (show (1 : ℝ) ∈ Set.uIcc 0 1 from Set.right_mem_uIcc)
  intro a ha
  convert (hc a ha).neg using 1
  ext b
  exact intervalIntegral.integral_symm 1 b

end FTNReadLocationRates
#print axioms FTNReadLocationRates.paired_location
#print axioms FTNReadLocationRates.reading_integrable

#print axioms FTNReadLocationRates.position_unique
#print axioms FTNReadLocationRates.truncated_distance_continuous
