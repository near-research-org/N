import FTNSwayPDE

/-!
# The RH gap as the bare existence of the FTN integral

`RiemannHypothesis` holds exactly when, for every positive amount `t`, the sway
against the decay `e^(-τ·t·x)` is integrable over the log clock from zero on,
i.e. exactly when the integral inside `FTNSwayPDE.swayIntegral` converges
absolutely for every positive `t`.

* `integrable_of_RH`  : RH gives the walk bound `|walk n| ≤ C·n^(1/2+ε)`, hence
  `|sway x| ≤ C·e^(εx)` on `x ≥ 0`, and the integrand is dominated by a decaying
  exponential.
* `RH_of_integrable`  : integrability for every positive `t` makes the Laplace
  transform of the sway complex-differentiable on the open right half plane
  (differentiation under the integral sign); the swayIntegral is that transform
  read at `point t u - 1/2`, so it obeys the PDE (`FTNSwayPDE.SelfGap`), and
  `FTNSwayPDE.RH_of_selfGap` closes.

Everything is proved outright; the closing checks list the foundations used.
-/
namespace FTNExistenceGap
open Complex Set MeasureTheory Filter Topology
open FTNSwayPDE

/-! ## Measurability of the sway -/

theorem measurable_walk_exp :
    Measurable (fun x : ℝ => ((N.walk ⌊Real.exp x⌋₊ : ℤ) : ℝ)) := by
  have h1 : Measurable (fun n : ℕ => ((N.walk n : ℤ) : ℝ)) := measurable_from_nat
  exact h1.comp (Nat.measurable_floor.comp Real.measurable_exp)

theorem measurable_sway : Measurable N.sway := by
  show Measurable (fun u : ℝ => ((N.walk ⌊Real.exp u⌋₊ : ℤ) : ℝ) / Real.exp (u / 2))
  exact measurable_walk_exp.div (Real.measurable_exp.comp (measurable_id.div_const 2))

/-! ## RH gives existence -/

/-- RH gives the walk bound with a nonnegative constant. -/
theorem walk_bound_of_RH (hRH : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |((N.walk n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C, hC⟩ := LittlewoodResults.RH_iff_classBound.mp hRH ε hε
  refine ⟨|C|, abs_nonneg C, fun n hn => ?_⟩
  have hb := hC n hn
  have heq : NoPriors.M n = N.walk n := by
    rw [N.walk_eq_moebius]
    rfl
  rw [heq] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))

/-- A walk bound of exponent `1/2 + ε` is a sway bound of rate `ε` on the log clock. -/
theorem sway_bound {ε C : ℝ} (hC0 : 0 ≤ C) (hε : 0 ≤ ε)
    (hC : ∀ n : ℕ, 1 ≤ n → |((N.walk n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε))
    {x : ℝ} (hx : 0 ≤ x) :
    |N.sway x| ≤ C * Real.exp (ε * x) := by
  have hn : 1 ≤ ⌊Real.exp x⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp hx)
  have hfl : ((⌊Real.exp x⌋₊ : ℕ) : ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  have hpow : ((⌊Real.exp x⌋₊ : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) ≤ Real.exp x ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfl (by linarith)
  have hexp : Real.exp x ^ ((1 : ℝ) / 2 + ε) = Real.exp (x / 2) * Real.exp (ε * x) := by
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hb := hC _ hn
  have hsw : N.sway x = ((N.walk ⌊Real.exp x⌋₊ : ℤ) : ℝ) / Real.exp (x / 2) := rfl
  rw [hsw, abs_div, abs_of_pos (Real.exp_pos _), div_le_iff₀ (Real.exp_pos _)]
  calc |((N.walk ⌊Real.exp x⌋₊ : ℤ) : ℝ)|
      ≤ C * ((⌊Real.exp x⌋₊ : ℕ) : ℝ) ^ ((1 : ℝ) / 2 + ε) := hb
    _ ≤ C * (Real.exp (x / 2) * Real.exp (ε * x)) := by
        rw [← hexp]
        exact mul_le_mul_of_nonneg_left hpow hC0
    _ = C * Real.exp (ε * x) * Real.exp (x / 2) := by ring

/-- **RH gives existence.** Under RH the FTN integrand is integrable over the
log clock from zero on, for every positive `t`. -/
theorem integrable_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t) :
    MeasureTheory.IntegrableOn
      (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (Set.Ioi 0) := by
  have hε : 0 < N.τ * t / 2 := by
    have := mul_pos tau_pos ht
    linarith
  obtain ⟨C, hC0, hC⟩ := walk_bound_of_RH hRH hε
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-(N.τ * t / 2) * x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 hε).const_mul C
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (volume.restrict (Ioi (0 : ℝ))) :=
    (measurable_sway.mul
      (Real.measurable_exp.comp (measurable_id.const_mul (N.τ * t)).neg)).aestronglyMeasurable
  show Integrable (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x)))
    (volume.restrict (Ioi (0 : ℝ)))
  refine Integrable.mono' hdom hmeas ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hs := sway_bound hC0 hε.le hC hx0
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |N.sway x| * Real.exp (-(N.τ * t * x))
      ≤ C * Real.exp (N.τ * t / 2 * x) * Real.exp (-(N.τ * t * x)) :=
        mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = C * Real.exp (-(N.τ * t / 2) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-! ## Existence gives RH -/

/-- The Laplace transform of the sway over the log clock from zero on. -/
noncomputable def swayLaplace (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (N.sway x : ℂ) * cexp (-(z * x))

/-- The swayIntegral is the Laplace transform of the sway read at
`point t u - 1/2 = τ·t + i·τ·u`. Equality of integrands; no convergence needed. -/
theorem swayIntegral_eq_laplace (t u : ℝ) :
    swayIntegral t u = swayLaplace (point t u - 1 / 2) := by
  unfold swayIntegral swayLaplace
  congr 1
  funext x
  rw [point_eq]
  unfold N.ball
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem aestronglyMeasurable_laplace_integrand (z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (N.sway x : ℂ) * cexp (-(z * x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  ((Complex.measurable_ofReal.comp measurable_sway).mul
    (Complex.measurable_exp.comp
      (Complex.measurable_ofReal.const_mul z).neg)).aestronglyMeasurable

theorem norm_laplace_integrand (z : ℂ) (x : ℝ) :
    ‖(N.sway x : ℂ) * cexp (-(z * x))‖ = ‖N.sway x * Real.exp (-(z.re * x))‖ := by
  have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, hre,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The hypothesis, read at any positive decay rate `c` (take `t = c / τ`). -/
theorem integrable_rate
    (h : ∀ t : ℝ, 0 < t → MeasureTheory.IntegrableOn
      (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (Set.Ioi 0))
    {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => N.sway x * Real.exp (-(c * x))) (volume.restrict (Ioi (0 : ℝ))) := by
  have h1 := h (c / N.τ) (div_pos hc tau_pos)
  have he : N.τ * (c / N.τ) = c := mul_div_cancel₀ c tau_pos.ne'
  simp only [he] at h1
  exact h1

/-- `x·e^(-r·x)` is dominated, uniformly in `r ≥ σ/2`, by a decaying exponential. -/
theorem mul_exp_neg_le {σ x r : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) (hr : σ / 2 ≤ r) :
    x * Real.exp (-(r * x)) ≤ 4 / σ * Real.exp (-(σ / 4 * x)) := by
  have h1 : Real.exp (-(r * x)) ≤ Real.exp (-(σ / 2 * x)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hr hx
    linarith
  have h2 : Real.exp (-(σ / 2 * x)) = Real.exp (-(σ / 4 * x)) * Real.exp (-(σ / 4 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : x * Real.exp (-(σ / 4 * x)) ≤ 4 / σ := by
    have h4 : σ / 4 * x + 1 ≤ Real.exp (σ / 4 * x) := Real.add_one_le_exp _
    have h5 : Real.exp (σ / 4 * x) * Real.exp (-(σ / 4 * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos := Real.exp_pos (-(σ / 4 * x))
    have h40 : (0 : ℝ) ≤ 4 / σ := by positivity
    have h6 : x ≤ 4 / σ * Real.exp (σ / 4 * x) := by
      have hx' : x = 4 / σ * (σ / 4 * x) := by
        field_simp
      calc x = 4 / σ * (σ / 4 * x) := hx'
        _ ≤ 4 / σ * Real.exp (σ / 4 * x) :=
            mul_le_mul_of_nonneg_left (by linarith) h40
    calc x * Real.exp (-(σ / 4 * x))
        ≤ 4 / σ * Real.exp (σ / 4 * x) * Real.exp (-(σ / 4 * x)) :=
          mul_le_mul_of_nonneg_right h6 hpos.le
      _ = 4 / σ := by rw [mul_assoc, h5, mul_one]
  calc x * Real.exp (-(r * x)) ≤ x * Real.exp (-(σ / 2 * x)) :=
        mul_le_mul_of_nonneg_left h1 hx
    _ = (x * Real.exp (-(σ / 4 * x))) * Real.exp (-(σ / 4 * x)) := by
        rw [h2]
        ring
    _ ≤ 4 / σ * Real.exp (-(σ / 4 * x)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

/-- If the FTN integrand is integrable for every positive `t`, the Laplace
transform of the sway is complex-differentiable on the open right half plane. -/
theorem differentiableAt_swayLaplace
    (h : ∀ t : ℝ, 0 < t → MeasureTheory.IntegrableOn
      (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (Set.Ioi 0))
    {z₀ : ℂ} (hz₀ : 0 < z₀.re) :
    DifferentiableAt ℂ swayLaplace z₀ := by
  have hσ4 : 0 < z₀.re / 4 := by linarith
  have hs : {z : ℂ | z₀.re / 2 < z.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show z₀.re / 2 < z₀.re by linarith)
  have hF_int : Integrable (fun x : ℝ => (N.sway x : ℂ) * cexp (-(z₀ * x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    Integrable.mono' (integrable_rate h hz₀).norm (aestronglyMeasurable_laplace_integrand z₀)
      (Filter.Eventually.of_forall fun x => (norm_laplace_integrand z₀ x).le)
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => (N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z₀ * x))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Complex.measurable_ofReal.comp measurable_sway).mul
      (Complex.measurable_ofReal.neg.mul
        (Complex.measurable_exp.comp
          (Complex.measurable_ofReal.const_mul z₀).neg))).aestronglyMeasurable
  have hbound_int : Integrable
      (fun x : ℝ => 4 / z₀.re * ‖N.sway x * Real.exp (-(z₀.re / 4 * x))‖)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (integrable_rate h hσ4).norm.const_mul (4 / z₀.re)
  have h_bound : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ z ∈ {z : ℂ | z₀.re / 2 < z.re},
        ‖(N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))‖ ≤
          4 / z₀.re * ‖N.sway x * Real.exp (-(z₀.re / 4 * x))‖ := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx z hz => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hzr : z₀.re / 2 ≤ z.re := le_of_lt hz
    have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp
    have hL : ‖(N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))‖ =
        ‖N.sway x‖ * (x * Real.exp (-(z.re * x))) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp, hre, Real.norm_of_nonneg hx0]
    have hR : 4 / z₀.re * ‖N.sway x * Real.exp (-(z₀.re / 4 * x))‖ =
        ‖N.sway x‖ * (4 / z₀.re * Real.exp (-(z₀.re / 4 * x))) := by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (mul_exp_neg_le hz₀ hx0 hzr) (norm_nonneg _)
  have h_diff : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ z ∈ {z : ℂ | z₀.re / 2 < z.re},
        HasDerivAt (fun w : ℂ => (N.sway x : ℂ) * cexp (-(w * x)))
          ((N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))) z := by
    refine Filter.Eventually.of_forall fun x z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -(w * (x : ℂ))) (-(x : ℂ)) z :=
      (hasDerivAt_mul_const (x : ℂ)).fun_neg
    have h2 := (h1.cexp).const_mul (N.sway x : ℂ)
    convert h2 using 1
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : ℂ) (x : ℝ) => (N.sway x : ℂ) * cexp (-(z * x)))
    (F' := fun (z : ℂ) (x : ℝ) => (N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z * x))))
    (x₀ := z₀) (s := {z : ℂ | z₀.re / 2 < z.re})
    (bound := fun x : ℝ => 4 / z₀.re * ‖N.sway x * Real.exp (-(z₀.re / 4 * x))‖)
    hs (Filter.Eventually.of_forall fun z => aestronglyMeasurable_laplace_integrand z)
    hF_int hF'_meas h_bound hbound_int h_diff
  exact key.2.differentiableAt

/-- **Existence gives RH.** If the FTN integrand is integrable over the log clock
from zero on for every positive `t`, then RH holds. -/
theorem RH_of_integrable
    (h : ∀ t : ℝ, 0 < t → MeasureTheory.IntegrableOn
      (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (Set.Ioi 0)) :
    RiemannHypothesis := by
  apply RH_of_selfGap
  intro t u ht
  have hre : (point t u - 1 / 2).re = N.τ * t := by
    simp [point]
  have hpos : 0 < (point t u - 1 / 2).re := by
    rw [hre]
    exact mul_pos tau_pos ht
  have hL : DifferentiableAt ℂ swayLaplace (point t u - 1 / 2) :=
    differentiableAt_swayLaplace h hpos
  have hsub : DifferentiableAt ℂ (fun s : ℂ => s - 1 / 2) (point t u) :=
    differentiableAt_id.sub_const _
  have hK : DifferentiableAt ℂ (fun s : ℂ => swayLaplace (s - 1 / 2)) (point t u) :=
    DifferentiableAt.comp (g := swayLaplace) (f := fun s : ℂ => s - 1 / 2) (point t u) hL hsub
  exact pdeAt_of_differentiableAt hK
    (Filter.Eventually.of_forall fun p => swayIntegral_eq_laplace p.1 p.2)

/-- **RH is the existence of the FTN integral.** RH holds exactly when the FTN
integrand is integrable over the log clock from zero on for every positive `t`. -/
theorem RH_iff_integrable :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → MeasureTheory.IntegrableOn
      (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (Set.Ioi 0) :=
  ⟨fun hRH _ ht => integrable_of_RH hRH ht, RH_of_integrable⟩

end FTNExistenceGap
#print axioms FTNExistenceGap.integrable_of_RH
#print axioms FTNExistenceGap.RH_of_integrable
#print axioms FTNExistenceGap.RH_iff_integrable
