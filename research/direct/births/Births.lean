import FTN
import Energy

/-!
# The gap on the births alone

The product's wobble counts every lift: first lifts (births), second lifts, third lifts, and so on.
Here the later lifts are proved harmless: for every decay, the wobble's energy is finite exactly
when the births' own wobble has finite energy. With the energy leg from 127/093 (compiled unchanged
against the current `FTN.lean`), the Riemann Hypothesis follows from the births' law alone.
No new axioms.
-/

namespace N

open MeasureTheory

/-- Changing clocks (from 093): an energy counted in `t` is the same energy on the log clock. -/
theorem energy_clock_change' (W : ℝ → ℝ) (ε : ℝ) :
    IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * (1 / 2 + ε) - 1)) (Set.Ioi 1) ↔
      IntegrableOn (fun u : ℝ => (W (Real.exp u) / Real.exp (u / 2)) ^ 2 * Real.exp (-2 * ε * u))
        (Set.Ioi 0) := by
  have himg : Real.exp '' Set.Ioi (0 : ℝ) = Set.Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine integrableOn_congr_fun (fun u _ => ?_) measurableSet_Ioi
  have hu : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos u)]
  rw [← Real.exp_mul, div_pow, ← Real.exp_nat_mul]
  have h2 : Real.exp (((2 : ℕ) : ℝ) * (u / 2)) = Real.exp u := by congr 1; push_cast; ring
  have h3 : Real.exp (u * (-2 * (1 / 2 + ε) - 1)) = Real.exp (-2 * ε * u) / (Real.exp u * Real.exp u) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  rw [h2, h3]; field_simp

theorem drift_eq_E (t : ℝ) : drift t = BoomBust.E t := by rw [drift_eq]; rfl

/-- The product's law on the log clock gives the Riemann Hypothesis (127 `RH_of_energy`). -/
theorem RH_of_spinLaw (h : SpinLaw) : RiemannHypothesis :=
  BoomBust.RH_of_energy fun σ hσ => by
    have hw := h (σ - 1 / 2) (by linarith)
    have := (energy_clock_change' BoomBust.E (σ - 1 / 2)).mpr (by
      unfold WobbleAt wobble at hw; simpa only [drift_eq_E] using hw)
    rwa [show (1 : ℝ) / 2 + (σ - 1 / 2) = σ by ring] at this

/-- The births' wobble: the weighted count of the births alone (first lifts only) against the
trend, on the log clock in units of the root. -/
noncomputable def birthWobble (u : ℝ) : ℝ :=
  (Chebyshev.theta (Real.exp u) - Real.exp u) / Real.exp (u / 2)

/-- The births' energy against the decay `e^(−εu)` is finite. -/
def BirthAt (ε : ℝ) : Prop :=
  IntegrableOn (fun u : ℝ => birthWobble u ^ 2 * Real.exp (-2 * ε * u)) (Set.Ioi 0)

/-- **The law on the births alone.** -/
def BirthLaw : Prop := ∀ ε : ℝ, 0 < ε → BirthAt ε

theorem wobble_eq (u : ℝ) : wobble u = (Chebyshev.psi (Real.exp u) - Real.exp u) / Real.exp (u / 2) := by
  unfold wobble; rw [drift_eq]

theorem measurable_wobble : Measurable wobble := by
  have : wobble = fun u => (Chebyshev.psi (Real.exp u) - Real.exp u) / Real.exp (u / 2) :=
    funext wobble_eq
  rw [this]
  exact ((Chebyshev.psi_mono.measurable.comp Real.measurable_exp).sub Real.measurable_exp).div
    (Real.measurable_exp.comp (measurable_id.div_const 2))

theorem measurable_birthWobble : Measurable birthWobble :=
  ((Chebyshev.theta_mono.measurable.comp Real.measurable_exp).sub Real.measurable_exp).div
    (Real.measurable_exp.comp (measurable_id.div_const 2))

/-- **Later lifts move the wobble by at most `2u`.** -/
theorem abs_wobble_sub_birthWobble_le {u : ℝ} (hu : 0 < u) :
    |wobble u - birthWobble u| ≤ 2 * u := by
  have hpos := Real.exp_pos (u / 2)
  have h1 : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu.le
  have hb := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log h1
  have hsqrt : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos u).le hpos.le, ← Real.exp_add]; congr 1; ring
  rw [hsqrt, Real.log_exp] at hb
  have hdiff : wobble u - birthWobble u
      = (Chebyshev.psi (Real.exp u) - Chebyshev.theta (Real.exp u)) / Real.exp (u / 2) := by
    rw [wobble_eq]; unfold birthWobble; ring
  rw [hdiff, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  linarith

/-- If two readings differ by at most `2u`, finite energy of one gives finite energy of the other. -/
theorem energy_transfer {a b : ℝ → ℝ} (ha : Measurable a) {ε : ℝ} (hε : 0 < ε)
    (hab : ∀ u : ℝ, 0 < u → |a u - b u| ≤ 2 * u)
    (hb : IntegrableOn (fun u : ℝ => b u ^ 2 * Real.exp (-2 * ε * u)) (Set.Ioi 0)) :
    IntegrableOn (fun u : ℝ => a u ^ 2 * Real.exp (-2 * ε * u)) (Set.Ioi 0) := by
  have hdecay : IntegrableOn (fun u : ℝ => Real.exp (-ε * u)) (Set.Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 hε
  have hdom := (hb.const_mul 2).add (hdecay.const_mul (32 / ε ^ 2))
  refine hdom.mono' ?_ ?_
  · exact ((ha.pow_const 2).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_id))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    have hu0 : 0 < u := hu
    have he := Real.exp_pos (-2 * ε * u)
    have hd := abs_le.mp (hab u hu0)
    -- a² ≤ 2 b² + 2 (a − b)² ≤ 2 b² + 8 u²
    have hsq : a u ^ 2 ≤ 2 * b u ^ 2 + 8 * u ^ 2 := by nlinarith [sq_nonneg (a u - 2 * b u), sq_nonneg (a u - b u)]
    -- u² ≤ (4/ε²) e^(εu)
    have hexp : ε * u / 2 ≤ Real.exp (ε * u / 2) := by linarith [Real.add_one_le_exp (ε * u / 2)]
    have hu2 : u ^ 2 ≤ 4 / ε ^ 2 * Real.exp (ε * u) := by
      have hx : 0 ≤ ε * u / 2 := by positivity
      have h2 : (ε * u / 2) ^ 2 ≤ Real.exp (ε * u / 2) ^ 2 := pow_le_pow_left₀ hx hexp 2
      have h3 : Real.exp (ε * u / 2) ^ 2 = Real.exp (ε * u) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h3] at h2
      have : u ^ 2 = 4 / ε ^ 2 * (ε * u / 2) ^ 2 := by field_simp; norm_num
      rw [this]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hprod : Real.exp (ε * u) * Real.exp (-2 * ε * u) = Real.exp (-ε * u) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) he.le)]
    simp only [Pi.add_apply]
    calc a u ^ 2 * Real.exp (-2 * ε * u)
        ≤ (2 * b u ^ 2 + 8 * (4 / ε ^ 2 * Real.exp (ε * u))) * Real.exp (-2 * ε * u) := by
          apply mul_le_mul_of_nonneg_right _ he.le
          linarith
      _ = 2 * (b u ^ 2 * Real.exp (-2 * ε * u)) + 32 / ε ^ 2 * Real.exp (-ε * u) := by
          rw [← hprod]; ring

/-- **Later lifts are harmless.** For every decay `ε > 0`, the product's wobble has finite energy
exactly when the births' wobble does. -/
theorem wobbleAt_iff_birthAt {ε : ℝ} (hε : 0 < ε) : WobbleAt ε ↔ BirthAt ε := by
  unfold WobbleAt BirthAt
  constructor
  · exact energy_transfer measurable_birthWobble hε fun u hu => by
      rw [abs_sub_comm]; exact abs_wobble_sub_birthWobble_le hu
  · exact energy_transfer measurable_wobble hε fun u hu => abs_wobble_sub_birthWobble_le hu

/-- **The births' law alone gives the Riemann Hypothesis.** -/
theorem RH_of_birthLaw (h : BirthLaw) : RiemannHypothesis :=
  RH_of_spinLaw fun ε hε => (wobbleAt_iff_birthAt hε).mpr (h ε hε)

end N

#print axioms N.wobbleAt_iff_birthAt
#print axioms N.RH_of_birthLaw
