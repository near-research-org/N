import FTNRangeGap

/-!
# How far the PDE gap narrows, and what its content is

Nothing here proves RH.

`IntegralExists t` : the integrand of `FTNSwayPDE.swayIntegral t u` is integrable
(this does not depend on `u`).

1. `RH_iff_integral_exists_seq` : the existence form needs only the countably
   many values `t = 1/(n+1)`.
2. `laplaceAt_of_exists_below`, `laplaceAt_of_not_exists_above`,
   `edge_of_not_laplaceAt` : the Laplace equation at a pair `(t, u)` holds
   automatically when the integral exists at some smaller `t'`, and automatically
   (value zero) when it fails to exist at some larger `t'`.  It can only fail at
   the single edge value of `t`, and that value does not depend on `u`.
3. `RH_iff_zeroTurnGap` : the gap of `FTNRangeGap` needs only `u = 0`.
4. `RH_iff_zeroTurn_rate` : it needs only that the one-variable quantity
   `t ↦ part₁ t 0` has a rate at each `t` of the strip.  No second rate and no
   equation is needed.
5. Everything is stated for a general threshold `c ≤ 1/2` above which the
   integral is known to exist, so a better unconditional bound on the walk
   narrows the strip with no new work (`FTNSevenEighths`).
-/
namespace FTNNarrowing
open Complex Set MeasureTheory Filter Topology
open FTNSwayPDE FTNExistenceGap FTNLaplaceGap

/-- The integral exists at `t`: its integrand is integrable over the log clock
from zero on.  The turn `u` does not enter (ball 1 has length one). -/
def IntegralExists (t : ℝ) : Prop :=
  IntegrableOn (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (Ioi 0)

theorem aestronglyMeasurable_integrand (t : ℝ) :
    AEStronglyMeasurable (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  (measurable_sway.mul
    (Real.measurable_exp.comp (measurable_id.const_mul (N.τ * t)).neg)).aestronglyMeasurable

/-! ## 1. Existence is monotone in `t`; a sequence of `t` suffices -/

/-- If the integral exists at `t` it exists at every larger `t'`. -/
theorem integralExists_mono {t t' : ℝ} (h : IntegralExists t) (htt : t ≤ t') :
    IntegralExists t' := by
  have h' : Integrable (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x)))
      (volume.restrict (Ioi (0 : ℝ))) := h
  show Integrable (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t' * x)))
    (volume.restrict (Ioi (0 : ℝ)))
  refine Integrable.mono' h'.norm (aestronglyMeasurable_integrand t') ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  have h1 : N.τ * t * x ≤ N.τ * t' * x :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htt tau_pos.le) hx0
  linarith

/-- **The existence form on a sequence.**  RH holds exactly when the integral
exists at each of the countably many values `t = 1/(n+1)`. -/
theorem RH_iff_integral_exists_seq :
    RiemannHypothesis ↔ ∀ n : ℕ, IntegralExists (1 / ((n : ℝ) + 1)) := by
  constructor
  · intro hRH n
    exact integrable_of_RH hRH (by positivity)
  · intro h
    apply RH_of_integrable
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht
    exact integralExists_mono (h n) hn.le

/-! ## 2. Where the integral exists at a smaller `t`, the Laplace equation is automatic -/

/-- Differentiation under the integral sign, with the exact rate: if the sway
against `e^(-c·x)` is integrable, its Laplace transform is complex-differentiable
at every `z₀` with `c < Re z₀`. -/
theorem differentiableAt_swayLaplace_of_rate {c : ℝ}
    (hI : Integrable (fun x : ℝ => N.sway x * Real.exp (-(c * x)))
      (volume.restrict (Ioi (0 : ℝ))))
    {z₀ : ℂ} (hz₀ : c < z₀.re) :
    DifferentiableAt ℂ swayLaplace z₀ := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (z₀.re - c) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hcδ : c + δ < z₀.re := by rw [hδ]; linarith
  have hs : {z : ℂ | c + δ < z.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hcδ
  have hF_int : Integrable (fun x : ℝ => (N.sway x : ℂ) * cexp (-(z₀ * x)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.mono' hI.norm (aestronglyMeasurable_laplace_integrand z₀) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    rw [norm_laplace_integrand, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h1 : c * x ≤ z₀.re * x := mul_le_mul_of_nonneg_right (by linarith) hx0
    linarith
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => (N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z₀ * x))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Complex.measurable_ofReal.comp measurable_sway).mul
      (Complex.measurable_ofReal.neg.mul
        (Complex.measurable_exp.comp
          (Complex.measurable_ofReal.const_mul z₀).neg))).aestronglyMeasurable
  have hbound_int : Integrable
      (fun x : ℝ => 1 / δ * ‖N.sway x * Real.exp (-(c * x))‖)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hI.norm.const_mul (1 / δ)
  have h_bound : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ z ∈ {z : ℂ | c + δ < z.re},
        ‖(N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))‖ ≤
          1 / δ * ‖N.sway x * Real.exp (-(c * x))‖ := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx z hz => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hzr : c + δ < z.re := hz
    have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp
    have hL : ‖(N.sway x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))‖ =
        ‖N.sway x‖ * (x * Real.exp (-(z.re * x))) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp, hre, Real.norm_of_nonneg hx0]
    have hR : 1 / δ * ‖N.sway x * Real.exp (-(c * x))‖ =
        ‖N.sway x‖ * (1 / δ * Real.exp (-(c * x))) := by
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      ring
    rw [hL, hR]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h1 : Real.exp (-(z.re * x)) ≤ Real.exp (-(c * x)) * Real.exp (-(δ * x)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h0 : (c + δ) * x ≤ z.re * x := mul_le_mul_of_nonneg_right hzr.le hx0
      linarith
    have h2 : x * Real.exp (-(δ * x)) ≤ 1 / δ := by
      have h4 : δ * x + 1 ≤ Real.exp (δ * x) := Real.add_one_le_exp _
      have h5 : Real.exp (δ * x) * Real.exp (-(δ * x)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hpos := Real.exp_pos (-(δ * x))
      have h10 : (0 : ℝ) ≤ 1 / δ := by positivity
      have h6 : x ≤ 1 / δ * Real.exp (δ * x) := by
        have hx' : x = 1 / δ * (δ * x) := by
          field_simp
        calc x = 1 / δ * (δ * x) := hx'
          _ ≤ 1 / δ * Real.exp (δ * x) :=
              mul_le_mul_of_nonneg_left (by linarith) h10
      calc x * Real.exp (-(δ * x))
          ≤ 1 / δ * Real.exp (δ * x) * Real.exp (-(δ * x)) :=
            mul_le_mul_of_nonneg_right h6 hpos.le
        _ = 1 / δ := by rw [mul_assoc, h5, mul_one]
    calc x * Real.exp (-(z.re * x))
        ≤ x * (Real.exp (-(c * x)) * Real.exp (-(δ * x))) :=
          mul_le_mul_of_nonneg_left h1 hx0
      _ = (x * Real.exp (-(δ * x))) * Real.exp (-(c * x)) := by ring
      _ ≤ 1 / δ * Real.exp (-(c * x)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h_diff : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ z ∈ {z : ℂ | c + δ < z.re},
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
    (x₀ := z₀) (s := {z : ℂ | c + δ < z.re})
    (bound := fun x : ℝ => 1 / δ * ‖N.sway x * Real.exp (-(c * x))‖)
    hs (Filter.Eventually.of_forall fun z => aestronglyMeasurable_laplace_integrand z)
    hF_int hF'_meas h_bound hbound_int h_diff
  exact key.2.differentiableAt

/-- If the integral exists at `t'`, the integral read at the backend point is
complex-differentiable on the open half plane to the right of `t'`. -/
theorem differentiableOn_of_exists {t' : ℝ} (h : IntegralExists t') :
    DifferentiableOn ℂ (fun s : ℂ => swayLaplace (s - 1 / 2))
      {s : ℂ | 1 / 2 + N.τ * t' < s.re} := by
  intro s hs
  have hs1 : 1 / 2 + N.τ * t' < s.re := hs
  have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  have hs' : N.τ * t' < (s - 1 / 2).re := by rw [e]; linarith
  have hL : DifferentiableAt ℂ swayLaplace (s - 1 / 2) :=
    differentiableAt_swayLaplace_of_rate h hs'
  have hsub : DifferentiableAt ℂ (fun s : ℂ => s - 1 / 2) s := differentiableAt_id.sub_const _
  exact (DifferentiableAt.comp (g := swayLaplace) (f := fun s : ℂ => s - 1 / 2) s hL
    hsub).differentiableWithinAt

theorem point_mem_of_lt {t' t : ℝ} (htt : t' < t) (u : ℝ) :
    point t u ∈ {s : ℂ | 1 / 2 + N.τ * t' < s.re} := by
  show 1 / 2 + N.τ * t' < (point t u).re
  have h1 := mul_lt_mul_of_pos_left htt tau_pos
  simp only [point]
  linarith

/-- **Unconditional.**  If the integral exists at some `t'` smaller than `t`,
the Laplace equation holds at `(t, u)` for every `u`. -/
theorem laplaceAt_of_exists_below {t' t : ℝ} (h : IntegralExists t') (htt : t' < t) (u : ℝ) :
    LaplaceAt t u := by
  refine laplaceAt_of_differentiableOn (isOpen_lt continuous_const Complex.continuous_re)
    (differentiableOn_of_exists h) (point_mem_of_lt htt u)
    (Filter.Eventually.of_forall fun p => ?_)
  show (swayIntegral p.1 p.2).re = _
  rw [swayIntegral_eq_laplace]

/-- **Unconditional.**  Same for the two-part PDE of `FTNSwayPDE`. -/
theorem pdeAt_of_exists_below {t' t : ℝ} (h : IntegralExists t') (htt : t' < t) (u : ℝ) :
    PDEAt t u := by
  have hK : DifferentiableAt ℂ (fun s : ℂ => swayLaplace (s - 1 / 2)) (point t u) :=
    (differentiableOn_of_exists h).differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (point_mem_of_lt htt u))
  exact pdeAt_of_differentiableAt hK
    (Filter.Eventually.of_forall fun p => swayIntegral_eq_laplace p.1 p.2)

/-! ## Where the integral does not exist, Lean's value is zero and the equation is trivial -/

/-- Where the integral does not exist, Lean gives `swayIntegral` the value zero,
for every `u`. -/
theorem swayIntegral_eq_zero_of_not_exists {t : ℝ} (h : ¬ IntegralExists t) (u : ℝ) :
    swayIntegral t u = 0 := by
  rw [swayIntegral_eq_laplace]
  unfold swayLaplace
  apply integral_undef
  intro hint
  apply h
  have hn := hint.norm
  have hfun : (fun x : ℝ => ‖(N.sway x : ℂ) * cexp (-((point t u - 1 / 2) * x))‖) =
      fun x : ℝ => ‖N.sway x * Real.exp (-(N.τ * t * x))‖ := by
    funext x
    rw [norm_laplace_integrand]
    have hre : (point t u - 1 / 2).re = N.τ * t := by simp [point]
    rw [hre]
  rw [hfun] at hn
  exact (integrable_norm_iff (aestronglyMeasurable_integrand t)).mp hn

/-- **Unconditional.**  If the integral fails to exist at some `t'` larger than
`t`, the Laplace equation holds at `(t, u)` for every `u`, trivially: the
quantity is zero near the pair. -/
theorem laplaceAt_of_not_exists_above {t t' : ℝ} (htt : t < t') (h : ¬ IntegralExists t')
    (u : ℝ) : LaplaceAt t u := by
  have hzero : ∀ x y : ℝ, x < t' → part₁ x y = 0 := by
    intro x y hx
    have hn : ¬ IntegralExists x := fun hI => h (integralExists_mono hI hx.le)
    unfold part₁
    rw [swayIntegral_eq_zero_of_not_exists hn y, Complex.zero_re]
  have hopen : IsOpen {p : ℝ × ℝ | p.1 < t'} := isOpen_lt continuous_fst continuous_const
  have hev : (fun p : ℝ × ℝ => part₁ p.1 p.2) =ᶠ[𝓝 (t, u)] fun _ => (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds (show (t, u) ∈ {p : ℝ × ℝ | p.1 < t'} from htt)] with p hp
    exact hzero p.1 p.2 hp
  refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, ?_⟩
  have h1 : (fun x => deriv (fun y => part₁ y u) x) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds htt] with x hx
    have he : (fun y => part₁ y u) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact hzero y u hy
    rw [he.deriv_eq, deriv_const]
  have h2 : (fun z => part₁ t z) = fun _ => (0 : ℝ) := funext fun z => hzero t z htt
  rw [h1.deriv_eq, h2]
  simp

/-- **The equation has content at one value of `t` only.**  If the Laplace
equation fails at a pair `(t, u)`, then `t` is exactly the edge of existence:
the integral exists at no smaller `t'` and at every larger `t'`.  The edge does
not depend on `u`. -/
theorem edge_of_not_laplaceAt {t u : ℝ} (h : ¬ LaplaceAt t u) :
    (∀ t' : ℝ, t' < t → ¬ IntegralExists t') ∧ (∀ t' : ℝ, t < t' → IntegralExists t') :=
  ⟨fun _ ht' hI => h (laplaceAt_of_exists_below hI ht' u),
   fun _ ht' => by_contra fun hn => h (laplaceAt_of_not_exists_above ht' hn u)⟩

/-! ## 3. The zero turn: `u = 0` -/

/-- At the zero turn the integral is a real amount: its second part is zero. -/
theorem swayIntegral_zero_turn (t : ℝ) : swayIntegral t 0 = ((part₁ t 0 : ℝ) : ℂ) := by
  have h : swayIntegral t 0 =
      ((∫ x in Ioi (0 : ℝ), N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) := by
    unfold swayIntegral
    rw [← integral_complex_ofReal]
    congr 1
    funext x
    have hb : N.ball 1 (-(0 * x)) = 1 := by
      unfold N.ball
      simp
    rw [hb, mul_one]
  unfold part₁
  rw [h, Complex.ofReal_re]

/-- Backend bookkeeping only: the backend point of the pair `(y, 0)`. -/
noncomputable def realPoint (y : ℝ) : ℂ := ((1 / 2 + N.τ * y : ℝ) : ℂ)

/-- Backend bookkeeping only. -/
noncomputable def realFactor (y : ℝ) : ℂ := realPoint y * zetaFilled (realPoint y)

theorem continuous_realPoint : Continuous realPoint :=
  Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_id))

theorem continuous_realFactor : Continuous realFactor :=
  continuous_realPoint.mul (zetaFilled_differentiable.continuous.comp continuous_realPoint)

theorem point_zero_turn (y : ℝ) : point y 0 = realPoint y := by
  apply Complex.ext <;> simp [point, realPoint]

/-- The Laplace transform of the sway times the backend point is the checked
transform, everywhere, with no convergence hypothesis. -/
theorem mul_swayLaplace (z : ℂ) :
    z * swayLaplace (z - 1 / 2) = FTNInverseExtensionAudit.nativeTransform z := by
  have h := point_mul_integral (pairOf z).1 (pairOf z).2
  rw [swayIntegral_eq_laplace, point_pairOf] at h
  exact h

/-- If the integral exists at `t'`, then on the half plane to the right of `t'`
the integral read at the backend point `z`, times `z`, times `(z - 1) ζ(z)`, is
`z - 1`.  (Identity theorem from the region `1 < Re z`.) -/
theorem laplace_identity {t' : ℝ} (h : IntegralExists t') {z : ℂ}
    (hz : 1 / 2 + N.τ * t' < z.re) :
    z * swayLaplace (z - 1 / 2) * zetaFilled z = z - 1 := by
  have hUo : IsOpen {w : ℂ | 1 / 2 + N.τ * t' < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {w : ℂ | 1 / 2 + N.τ * t' < w.re} :=
    (convex_halfSpace_re_gt (1 / 2 + N.τ * t')).isPreconnected
  have hLd : DifferentiableOn ℂ (fun w : ℂ => w * swayLaplace (w - 1 / 2) * zetaFilled w)
      {w : ℂ | 1 / 2 + N.τ * t' < w.re} := by
    intro w hw
    have hK : DifferentiableAt ℂ (fun s : ℂ => swayLaplace (s - 1 / 2)) w :=
      (differentiableOn_of_exists h).differentiableAt (hUo.mem_nhds hw)
    exact ((differentiableAt_id.mul hK).mul
      zetaFilled_differentiable.differentiableAt).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ (fun w : ℂ => w * swayLaplace (w - 1 / 2) * zetaFilled w)
      {w : ℂ | 1 / 2 + N.τ * t' < w.re} := hLd.analyticOnNhd hUo
  have hR : AnalyticOnNhd ℂ (fun w : ℂ => w - 1) {w : ℂ | 1 / 2 + N.τ * t' < w.re} :=
    analyticOnNhd_id.sub analyticOnNhd_const
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : ℂ, z₁ = ((|1 / 2 + N.τ * t'| + 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hz₁re : z₁.re = |1 / 2 + N.τ * t'| + 2 := by rw [hz₁, Complex.ofReal_re]
  have hz₁U : z₁ ∈ {w : ℂ | 1 / 2 + N.τ * t' < w.re} := by
    show 1 / 2 + N.τ * t' < z₁.re
    rw [hz₁re]
    linarith [le_abs_self (1 / 2 + N.τ * t')]
  have hz₁1 : 1 < z₁.re := by
    rw [hz₁re]
    linarith [abs_nonneg (1 / 2 + N.τ * t')]
  have hev : (fun w : ℂ => w * swayLaplace (w - 1 / 2) * zetaFilled w) =ᶠ[𝓝 z₁]
      fun w => w - 1 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₁1] with w hw
    have hw1 : (1 : ℝ) < w.re := hw
    have hne1 : w ≠ 1 := by
      intro hw'
      rw [hw'] at hw1
      simp at hw1
    have hinv := FTNInverseExtensionAudit.native_inverse_on_initial_domain hw1
    show w * swayLaplace (w - 1 / 2) * zetaFilled w = w - 1
    rw [mul_swayLaplace, zetaFilled_of_ne hne1]
    calc FTNInverseExtensionAudit.nativeTransform w * ((w - 1) * riemannZeta w)
        = (w - 1) * (riemannZeta w * FTNInverseExtensionAudit.nativeTransform w) := by ring
      _ = w - 1 := by rw [hinv, mul_one]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hUc hz₁U hev hz

/-- The identity at the zero turn, for the first part of the integral. -/
theorem zero_turn_identity {t' y : ℝ} (hE : IntegralExists t') (hy : t' < y) :
    ((part₁ y 0 : ℝ) : ℂ) * realFactor y = realPoint y - 1 := by
  have hz : 1 / 2 + N.τ * t' < (realPoint y).re := by
    have h1 := mul_lt_mul_of_pos_left hy tau_pos
    show 1 / 2 + N.τ * t' < (((1 / 2 + N.τ * y : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]
    linarith
  have hL := laplace_identity hE hz
  have hsw : swayLaplace (realPoint y - 1 / 2) = ((part₁ y 0 : ℝ) : ℂ) := by
    rw [← point_zero_turn, ← swayIntegral_eq_laplace, swayIntegral_zero_turn]
  rw [hsw] at hL
  rw [← hL]
  unfold realFactor
  ring

/-! ## The edge of existence -/

/-- If the integral is known to exist wherever `c < τ·t` and fails to exist
somewhere, there is an edge `ta` in the strip: existence at every larger `t`,
none at any smaller positive `t`. -/
theorem exists_edge {c : ℝ} (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hnot : ¬ IntegralExists t₀) :
    ∃ ta : ℝ, 0 < ta ∧ N.τ * ta ≤ c ∧ (∀ t : ℝ, ta < t → IntegralExists t) ∧
      (∀ t : ℝ, 0 < t → t < ta → ¬ IntegralExists t) := by
  have hBne : {t : ℝ | 0 < t ∧ ¬ IntegralExists t}.Nonempty := ⟨t₀, ht₀, hnot⟩
  have hBle : ∀ t ∈ {t : ℝ | 0 < t ∧ ¬ IntegralExists t}, t ≤ c / N.τ := by
    intro t ht
    rw [le_div_iff₀ tau_pos]
    by_contra hlt
    exact ht.2 (hknown t (by linarith [lt_of_not_ge hlt]))
  have hBbdd : BddAbove {t : ℝ | 0 < t ∧ ¬ IntegralExists t} := ⟨c / N.τ, hBle⟩
  refine ⟨sSup {t : ℝ | 0 < t ∧ ¬ IntegralExists t}, ?_, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le ht₀ (le_csSup hBbdd ⟨ht₀, hnot⟩)
  · have h1 : sSup {t : ℝ | 0 < t ∧ ¬ IntegralExists t} ≤ c / N.τ := csSup_le hBne hBle
    rw [le_div_iff₀ tau_pos] at h1
    linarith
  · intro t ht
    by_contra hn
    have h0 : 0 < t := lt_of_lt_of_le ht₀ ((le_csSup hBbdd ⟨ht₀, hnot⟩).trans ht.le)
    have h1 : t ≤ sSup {t : ℝ | 0 < t ∧ ¬ IntegralExists t} := le_csSup hBbdd ⟨h0, hn⟩
    linarith
  · intro t _ ht hI
    obtain ⟨b, hb, htb⟩ := exists_lt_of_lt_csSup hBne ht
    exact hb.2 (integralExists_mono hI htb.le)

/-- At an edge, if the zero-turn first part is continuous in `t`, the edge sits
exactly at `τ·t = 1/2`. -/
theorem edge_eq_half_of_continuousAt {ta : ℝ} (hta0 : 0 < ta)
    (habove : ∀ t : ℝ, ta < t → IntegralExists t)
    (hbelow : ∀ t : ℝ, 0 < t → t < ta → ¬ IntegralExists t)
    (hcont : ContinuousAt (fun y => part₁ y 0) ta) :
    part₁ ta 0 = 0 ∧ N.τ * ta = 1 / 2 := by
  have hφ_below : ∀ y : ℝ, 0 < y → y < ta → part₁ y 0 = 0 := by
    intro y hy0 hy
    unfold part₁
    rw [swayIntegral_eq_zero_of_not_exists (hbelow y hy0 hy) 0, Complex.zero_re]
  have hφ_left : (fun y => part₁ y 0) =ᶠ[𝓝[<] ta] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsLT hta0] with y hy
    exact hφ_below y hy.1 hy.2
  have hφta : part₁ ta 0 = 0 := by
    have h1 : Tendsto (fun y => part₁ y 0) (𝓝[<] ta) (𝓝 (part₁ ta 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun y => part₁ y 0) (𝓝[<] ta) (𝓝 0) :=
      tendsto_const_nhds.congr' hφ_left.symm
    exact tendsto_nhds_unique h1 h2
  refine ⟨hφta, ?_⟩
  have hid : ∀ y : ℝ, ta < y → ((part₁ y 0 : ℝ) : ℂ) * realFactor y = realPoint y - 1 := by
    intro y hy
    exact zero_turn_identity (habove ((ta + y) / 2) (by linarith)) (by linarith)
  have hcontC : ContinuousAt (fun y => ((part₁ y 0 : ℝ) : ℂ) * realFactor y) ta :=
    (Complex.continuous_ofReal.continuousAt.comp hcont).mul continuous_realFactor.continuousAt
  have hright : Tendsto (fun y => ((part₁ y 0 : ℝ) : ℂ) * realFactor y) (𝓝[>] ta)
      (𝓝 (((part₁ ta 0 : ℝ) : ℂ) * realFactor ta)) :=
    hcontC.tendsto.mono_left nhdsWithin_le_nhds
  have hright' : Tendsto (fun y => ((part₁ y 0 : ℝ) : ℂ) * realFactor y) (𝓝[>] ta)
      (𝓝 (realPoint ta - 1)) := by
    have h3 : Tendsto (fun y => realPoint y - 1) (𝓝[>] ta) (𝓝 (realPoint ta - 1)) :=
      ((continuous_realPoint.sub continuous_const).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hid y hy).symm
  have h4 : realPoint ta - 1 = ((part₁ ta 0 : ℝ) : ℂ) * realFactor ta :=
    tendsto_nhds_unique hright' hright
  rw [hφta, Complex.ofReal_zero, zero_mul] at h4
  have h5 : ((1 / 2 + N.τ * ta : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_one]
    exact sub_eq_zero.mp h4
  have h6 : (1 / 2 + N.τ * ta : ℝ) = 1 := Complex.ofReal_injective h5
  linarith

/-- At an edge the zero-turn first part cannot have a rate in `t`. -/
theorem not_differentiableAt_edge {ta : ℝ} (hta0 : 0 < ta)
    (habove : ∀ t : ℝ, ta < t → IntegralExists t)
    (hbelow : ∀ t : ℝ, 0 < t → t < ta → ¬ IntegralExists t) :
    ¬ DifferentiableAt ℝ (fun y => part₁ y 0) ta := by
  intro hdiff
  obtain ⟨hφta, hs1⟩ := edge_eq_half_of_continuousAt hta0 habove hbelow hdiff.continuousAt
  have hφ_below : ∀ y : ℝ, 0 < y → y < ta → part₁ y 0 = 0 := by
    intro y hy0 hy
    unfold part₁
    rw [swayIntegral_eq_zero_of_not_exists (hbelow y hy0 hy) 0, Complex.zero_re]
  have hid : ∀ y : ℝ, ta < y → ((part₁ y 0 : ℝ) : ℂ) * realFactor y = realPoint y - 1 := by
    intro y hy
    exact zero_turn_identity (habove ((ta + y) / 2) (by linarith)) (by linarith)
  have hslope : Tendsto (slope (fun y => part₁ y 0) ta) (𝓝[≠] ta)
      (𝓝 (deriv (fun y => part₁ y 0) ta)) :=
    hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
  have hd0 : deriv (fun y => part₁ y 0) ta = 0 := by
    have h1 : Tendsto (slope (fun y => part₁ y 0) ta) (𝓝[<] ta)
        (𝓝 (deriv (fun y => part₁ y 0) ta)) := hslope.mono_left (nhdsLT_le_nhdsNE ta)
    have h2 : Tendsto (slope (fun y => part₁ y 0) ta) (𝓝[<] ta) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hta0] with y hy
      rw [slope_def_field]
      show (0 : ℝ) = (part₁ y 0 - part₁ ta 0) / (y - ta)
      rw [hφ_below y hy.1 hy.2, hφta, sub_zero, zero_div]
    exact tendsto_nhds_unique h1 h2
  have hr : Tendsto (slope (fun y => part₁ y 0) ta) (𝓝[>] ta) (𝓝 0) := by
    have h1 := hslope.mono_left (nhdsGT_le_nhdsNE ta)
    rwa [hd0] at h1
  have hprod : Tendsto (fun y => ((slope (fun y => part₁ y 0) ta y : ℝ) : ℂ) * realFactor y)
      (𝓝[>] ta) (𝓝 (((0 : ℝ) : ℂ) * realFactor ta)) :=
    ((Complex.continuous_ofReal.tendsto 0).comp hr).mul
      (continuous_realFactor.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hev : (fun y => ((slope (fun y => part₁ y 0) ta y : ℝ) : ℂ) * realFactor y)
      =ᶠ[𝓝[>] ta] fun _ => (N.τ : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : ta < y := hy
    have hne : ((y - ta : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hy'.ne')
    have h1 := hid y hy'
    have h2 : realPoint y - 1 = (N.τ : ℂ) * ((y - ta : ℝ) : ℂ) := by
      have h3 : (1 / 2 + N.τ * y : ℝ) - 1 = N.τ * (y - ta) := by
        rw [mul_sub]
        linarith
      show ((1 / 2 + N.τ * y : ℝ) : ℂ) - 1 = _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h3, Complex.ofReal_mul]
    have h4 : slope (fun y => part₁ y 0) ta y = part₁ y 0 / (y - ta) := by
      rw [slope_def_field]
      show (part₁ y 0 - part₁ ta 0) / (y - ta) = _
      rw [hφta, sub_zero]
    show ((slope (fun y => part₁ y 0) ta y : ℝ) : ℂ) * realFactor y = (N.τ : ℂ)
    rw [h4, Complex.ofReal_div, div_mul_eq_mul_div, h1, h2]
    field_simp
  have h6 : (N.τ : ℂ) = ((0 : ℝ) : ℂ) * realFactor ta :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hprod
  rw [Complex.ofReal_zero, zero_mul] at h6
  exact tau_pos.ne' (Complex.ofReal_eq_zero.mp h6)

/-! ## 4. The narrowed statements, for a general known threshold `c` -/

/-- If the integral is known to exist wherever `c < τ·t` (`c ≤ 1/2`), and the
zero-turn first part has a rate in `t` at every `t` of the strip `0 < τ·t ≤ c`,
the integral exists for every positive `t`. -/
theorem exists_all_of_rate {c : ℝ}
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t)
    (h : ∀ t : ℝ, 0 < t → N.τ * t ≤ c → DifferentiableAt ℝ (fun y => part₁ y 0) t) :
    ∀ t : ℝ, 0 < t → IntegralExists t := by
  intro t₀ ht₀
  by_contra hnot
  obtain ⟨ta, hta0, htac, habove, hbelow⟩ := exists_edge hknown ht₀ hnot
  exact not_differentiableAt_edge hta0 habove hbelow (h ta hta0 htac)

/-- If the integral is known to exist wherever `c < τ·t` with `c < 1/2`
strictly, continuity of the zero-turn first part on the strip is enough. -/
theorem exists_all_of_continuous {c : ℝ} (hc : c < 1 / 2)
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t)
    (h : ∀ t : ℝ, 0 < t → N.τ * t ≤ c → ContinuousAt (fun y => part₁ y 0) t) :
    ∀ t : ℝ, 0 < t → IntegralExists t := by
  intro t₀ ht₀
  by_contra hnot
  obtain ⟨ta, hta0, htac, habove, hbelow⟩ := exists_edge hknown ht₀ hnot
  have h1 := (edge_eq_half_of_continuousAt hta0 habove hbelow (h ta hta0 htac)).2
  linarith

/-- The Laplace equation at a pair gives the first part a rate in `t` there. -/
theorem differentiableAt_of_laplaceAt {t u : ℝ} (h : LaplaceAt t u) :
    DifferentiableAt ℝ (fun y => part₁ y u) t := by
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => part₁ p.1 p.2) (t, u) :=
    h.1.differentiableAt two_ne_zero
  have hcurve : HasDerivAt (fun y : ℝ => (y, u)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
  exact (hd.hasFDerivAt.comp_hasDerivAt t hcurve).differentiableAt

/-- **Unconditional.**  The Laplace equation holds wherever the integral is
known to exist on a neighbourhood: with existence known for `c < τ·t`, it holds
at every pair with `c < τ·t`. -/
theorem laplaceAt_of_known_above {c : ℝ}
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t) {t : ℝ} (ht : c < N.τ * t) (u : ℝ) :
    LaplaceAt t u := by
  have hτ : N.τ ≠ 0 := tau_pos.ne'
  have e : N.τ * ((c / N.τ + t) / 2) = (c + N.τ * t) / 2 := by
    field_simp
  have h1 : c < N.τ * ((c / N.τ + t) / 2) := by rw [e]; linarith
  have h2 : (c / N.τ + t) / 2 < t := by
    have h3 : c / N.τ < t := by
      rw [div_lt_iff₀ tau_pos]
      linarith
    linarith
  exact laplaceAt_of_exists_below (hknown _ h1) h2 u

/-- **The zero-turn gap, general threshold.**  With existence known for
`c < τ·t` (`c ≤ 1/2`), RH holds exactly when the PDE of `FTNGapPDE` holds at the
pairs `(t, 0)` with `0 < τ·t ≤ c`. -/
theorem RH_iff_zeroTurnGap_of_known {c : ℝ} (hc : c ≤ 1 / 2)
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t) :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → N.τ * t ≤ c → FTNGapPDE.PDE t 0 := by
  constructor
  · intro hRH t ht hle
    exact FTNRangeGap.RH_iff_rangeGap.mp hRH t 0 ht (hle.trans hc) le_rfl
  · intro h
    apply RH_of_integrable
    apply exists_all_of_rate hknown
    intro t ht hle
    exact differentiableAt_of_laplaceAt ((FTNGapPDE.pde_iff t 0).mp (h t ht hle))

/-- **The same gap with one variable and one first rate, general threshold.** -/
theorem RH_iff_zeroTurn_rate_of_known {c : ℝ} (hc : c ≤ 1 / 2)
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t) :
    RiemannHypothesis ↔
      ∀ t : ℝ, 0 < t → N.τ * t ≤ c → DifferentiableAt ℝ (fun y => part₁ y 0) t := by
  constructor
  · intro hRH t ht hle
    exact differentiableAt_of_laplaceAt
      ((FTNGapPDE.pde_iff t 0).mp (FTNRangeGap.RH_iff_rangeGap.mp hRH t 0 ht (hle.trans hc) le_rfl))
  · intro h
    exact RH_of_integrable (exists_all_of_rate hknown h)

/-- **Continuity only, when the threshold is strictly below one half.** -/
theorem RH_iff_zeroTurn_continuous_of_known {c : ℝ} (hc : c < 1 / 2)
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t) :
    RiemannHypothesis ↔
      ∀ t : ℝ, 0 < t → N.τ * t ≤ c → ContinuousAt (fun y => part₁ y 0) t := by
  constructor
  · intro hRH t ht hle
    exact (differentiableAt_of_laplaceAt
      ((FTNGapPDE.pde_iff t 0).mp
        (FTNRangeGap.RH_iff_rangeGap.mp hRH t 0 ht (hle.trans hc.le) le_rfl))).continuousAt
  · intro h
    exact RH_of_integrable (exists_all_of_continuous hc hknown h)

/-- **The full-`u` gap on a shorter strip, general threshold.** -/
theorem RH_iff_gap_of_known {c : ℝ} (hc : c ≤ 1 / 2)
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t) :
    RiemannHypothesis ↔
      ∀ t u : ℝ, 0 < t → N.τ * t ≤ c → 0 ≤ u → FTNGapPDE.PDE t u := by
  constructor
  · intro hRH t u ht hle hu
    exact FTNRangeGap.RH_iff_rangeGap.mp hRH t u ht (hle.trans hc) hu
  · intro h
    exact (RH_iff_zeroTurnGap_of_known hc hknown).mpr fun t ht hle => h t 0 ht hle le_rfl

/-! ## Which values of `t` can be left out: exactly those that are provably not the edge -/

/-- `ta` is the edge of existence: the integral exists at every larger `t` and
at no smaller positive `t`. -/
def IsEdge (ta : ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → t < ta → ¬ IntegralExists t) ∧ (∀ t : ℝ, ta < t → IntegralExists t)

/-- **How far the range of `t` can be thinned.**  Leave out a set `T` of values
of `t` from the zero-turn gap.  What remains holds exactly when RH holds *or*
the edge of existence lies in `T`.  So a value of `t` may be left out of the gap
only if one can prove that the edge is not there. -/
theorem gap_off_set_iff {c : ℝ} (hc : c ≤ 1 / 2)
    (hknown : ∀ t : ℝ, c < N.τ * t → IntegralExists t) (T : Set ℝ) :
    (∀ t : ℝ, 0 < t → N.τ * t ≤ c → t ∉ T → FTNGapPDE.PDE t 0) ↔
      (RiemannHypothesis ∨ ∃ ta ∈ T, 0 < ta ∧ IsEdge ta) := by
  constructor
  · intro h
    by_cases hall : ∀ t : ℝ, 0 < t → IntegralExists t
    · exact Or.inl (RH_of_integrable hall)
    · right
      obtain ⟨t₀, hx⟩ := not_forall.mp hall
      obtain ⟨ht₀, hnot⟩ := Classical.not_imp.mp hx
      obtain ⟨ta, hta0, htac, habove, hbelow⟩ := exists_edge hknown ht₀ hnot
      refine ⟨ta, ?_, hta0, hbelow, habove⟩
      by_contra hT
      exact not_differentiableAt_edge hta0 habove hbelow
        (differentiableAt_of_laplaceAt ((FTNGapPDE.pde_iff ta 0).mp (h ta hta0 htac hT)))
  · rintro (hRH | ⟨ta, hT, _, hbelow, habove⟩)
    · intro t ht hle _
      exact FTNRangeGap.RH_iff_rangeGap.mp hRH t 0 ht (hle.trans hc) le_rfl
    · intro t ht _ htT
      apply (FTNGapPDE.pde_iff t 0).mpr
      rcases lt_trichotomy t ta with hlt | heq | hgt
      · exact laplaceAt_of_not_exists_above (t' := (t + ta) / 2) (by linarith)
          (hbelow _ (by linarith) (by linarith)) 0
      · exact absurd (heq ▸ hT) htT
      · exact laplaceAt_of_exists_below (t' := (t + ta) / 2) (habove _ (by linarith))
          (by linarith) 0

/-! ## 5. The threshold one half (the trivial bound on the walk) -/

theorem abs_walk_le (n : ℕ) : |((N.walk n : ℤ) : ℝ)| ≤ (n : ℝ) := by
  rw [N.walk_eq_moebius]
  push_cast
  calc |∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℝ)|
      ≤ ∑ k ∈ Finset.Icc 1 n, |((ArithmeticFunction.moebius k : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => by
        have h := ArithmeticFunction.abs_moebius_le_one (n := k)
        exact_mod_cast h)
    _ = n := by simp

/-- A walk bound of exponent `1/2 + ε` gives existence wherever `ε < τ·t`. -/
theorem integralExists_of_walk_bound {ε C : ℝ} (hC0 : 0 ≤ C) (hε : 0 ≤ ε)
    (hC : ∀ n : ℕ, 1 ≤ n → |((N.walk n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε))
    {t : ℝ} (ht : ε < N.τ * t) : IntegralExists t := by
  have hb : 0 < N.τ * t - ε := by linarith
  have hdom : Integrable (fun x : ℝ => C * Real.exp (-(N.τ * t - ε) * x))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 hb).const_mul C
  show Integrable (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x)))
    (volume.restrict (Ioi (0 : ℝ)))
  refine Integrable.mono' hdom (aestronglyMeasurable_integrand t) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
  have hs := sway_bound hC0 hε hC hx0
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |N.sway x| * Real.exp (-(N.τ * t * x))
      ≤ C * Real.exp (ε * x) * Real.exp (-(N.τ * t * x)) :=
        mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le
    _ = C * Real.exp (-(N.τ * t - ε) * x) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring

/-- **Unconditional.**  The integral exists wherever `τ·t` exceeds one half. -/
theorem integralExists_of_half_lt {t : ℝ} (ht : 1 / 2 < N.τ * t) : IntegralExists t := by
  refine integralExists_of_walk_bound (ε := 1 / 2) (C := 1) zero_le_one (by norm_num) ?_ ht
  intro n _
  have e : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  rw [e, Real.rpow_one, one_mul]
  exact abs_walk_le n

/-- **Under Lean's zero convention the gap needs only the zero turn.**  RH holds exactly when the
PDE holds at the pairs `(t, 0)` with `0 < τ·t ≤ 1/2`. -/
theorem RH_iff_zeroTurnGap :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → FTNGapPDE.PDE t 0 :=
  RH_iff_zeroTurnGap_of_known le_rfl fun _ ht => integralExists_of_half_lt ht

/-- **One variable, one first rate, no equation, under Lean's zero convention.**  RH holds exactly when the
zero-turn first part of the integral has a rate in `t` at every `t` with
`0 < τ·t ≤ 1/2`. -/
theorem RH_iff_zeroTurn_rate :
    RiemannHypothesis ↔
      ∀ t : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → DifferentiableAt ℝ (fun y => part₁ y 0) t :=
  RH_iff_zeroTurn_rate_of_known le_rfl fun _ ht => integralExists_of_half_lt ht

end FTNNarrowing
#print axioms FTNNarrowing.RH_iff_integral_exists_seq
#print axioms FTNNarrowing.laplaceAt_of_exists_below
#print axioms FTNNarrowing.laplaceAt_of_not_exists_above
#print axioms FTNNarrowing.edge_of_not_laplaceAt
#print axioms FTNNarrowing.RH_iff_zeroTurnGap
#print axioms FTNNarrowing.RH_iff_zeroTurn_rate
#print axioms FTNNarrowing.RH_iff_zeroTurnGap_of_known
#print axioms FTNNarrowing.RH_iff_zeroTurn_continuous_of_known
#print axioms FTNNarrowing.RH_iff_gap_of_known
#print axioms FTNNarrowing.gap_off_set_iff
