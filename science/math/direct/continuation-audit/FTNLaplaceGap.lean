import FTNSwayPDE
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# The RH gap as ONE equation for ONE quantity: the Laplace equation for the
first part of the sway integral

`FTNSwayPDE.part₁ t u` is the first (real) part of `FTNSwayPDE.swayIntegral t u`.
`LaplaceAt t u` says: near the pair `(t, u)` this one real quantity is twice
continuously differentiable, and its second rate varying `t` plus its second
rate varying `u` is zero.  `LaplaceGap` asks this at every pair with `0 < t`.

* `RH_of_laplaceGap : LaplaceGap → RiemannHypothesis` is unconditional.
* `laplaceGap_of_RH` is the converse; it takes as an explicit hypothesis the
  bridge "under RH the integral equals the filled inverse read at `point`,
  divided by `point`, for every positive `t`" (supplied elsewhere).
* `laplaceAt_of_known` is unconditional: the Laplace equation already holds
  wherever the integral is known (`1/2 < τ·t`).  So the whole content of the
  gap sits in the strip `0 < τ·t ≤ 1/2` (`laplaceGap_iff_strip`).

Route for `RH_of_laplaceGap`.  Read the first part at the backend point
`z = point t u` (`readPart`).  The gap makes it harmonic on `1/2 < Re z`
(Mathlib's `InnerProductSpace.HarmonicAt` on `ℂ`; the bridge from the two
coordinate second rates to Mathlib's Laplacian is `laplacian_comp_pairOf`).
For a hypothetical zero `s` of `ζ` with `1/2 < Re s`, `s ≠ 1`, take a ball
around a real centre that contains `s`, stays in `1/2 < Re z`, and whose centre
has `1 < Re`.  On that ball the harmonic function is the first part of a
holomorphic `F` (Mathlib).  Where `1 < Re z`, the first part of
`F z - 1/(z ζ(z))` is zero, so that difference is a constant `c` there.  Hence
`z (F z - c) · ((z - 1) ζ(z)) = z - 1` near the centre, and both sides are
holomorphic on the whole ball (`(z - 1) ζ(z)` filled with `1` at `z = 1` is
entire), so the identity holds at `s`, where it reads `0 = s - 1`.
-/
namespace FTNLaplaceGap
open Complex Set Filter Topology Metric InnerProductSpace
open FTNInverseExtensionAudit FTNRemoveExcludedPoint

/-- **The Laplace equation at one pair**, for the first part of the integral
only.  Near `(t, u)` the first part is twice continuously differentiable, and
its second rate varying `t` plus its second rate varying `u` is zero. -/
def LaplaceAt (t u : ℝ) : Prop :=
  ContDiffAt ℝ 2 (fun p : ℝ × ℝ => FTNSwayPDE.part₁ p.1 p.2) (t, u) ∧
    deriv (fun x => deriv (fun y => FTNSwayPDE.part₁ y u) x) t +
      deriv (fun y => deriv (fun z => FTNSwayPDE.part₁ t z) y) u = 0

/-- **The gap as one equation for one quantity.**  The first part of the
integral obeys the Laplace equation at every pair with positive `t`. -/
def LaplaceGap : Prop := ∀ t u : ℝ, 0 < t → LaplaceAt t u

/-! ## Part I. Coordinate second rates of a `C²` function of two amounts -/

/-- The second rate varying the first amount is the second derivative applied
twice to the first coordinate direction. -/
theorem second_rate_fst {P : ℝ × ℝ → ℝ} {t u : ℝ} (hP : ContDiffAt ℝ 2 P (t, u)) :
    deriv (fun x => deriv (fun y => P (y, u)) x) t =
      fderiv ℝ (fderiv ℝ P) (t, u) (1, 0) (1, 0) := by
  have hcurve : ∀ x : ℝ, HasDerivAt (fun y : ℝ => (y, u)) ((1 : ℝ), (0 : ℝ)) x := fun x =>
    (hasDerivAt_id x).prodMk (hasDerivAt_const x u)
  have hev : ∀ᶠ q in 𝓝 (t, u), DifferentiableAt ℝ P q := by
    filter_upwards [hP.eventually (by simp)] with q hq
    exact hq.differentiableAt two_ne_zero
  have hev' : ∀ᶠ x in 𝓝 t, DifferentiableAt ℝ P (x, u) :=
    (hcurve t).continuousAt.eventually hev
  have h1 : (fun x => deriv (fun y => P (y, u)) x) =ᶠ[𝓝 t]
      fun x => fderiv ℝ P (x, u) (1, 0) := by
    filter_upwards [hev'] with x hx
    exact (hx.hasFDerivAt.comp_hasDerivAt x (hcurve x)).deriv
  rw [h1.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ P) (t, u) :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasDerivAt (fun x : ℝ => fderiv ℝ P (x, u))
      (fderiv ℝ (fderiv ℝ P) (t, u) (1, 0)) t :=
    hd.hasFDerivAt.comp_hasDerivAt t (hcurve t)
  have h3 := h2.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
  simpa using h3.deriv

/-- The second rate varying the second amount is the second derivative applied
twice to the second coordinate direction. -/
theorem second_rate_snd {P : ℝ × ℝ → ℝ} {t u : ℝ} (hP : ContDiffAt ℝ 2 P (t, u)) :
    deriv (fun y => deriv (fun z => P (t, z)) y) u =
      fderiv ℝ (fderiv ℝ P) (t, u) (0, 1) (0, 1) := by
  have hcurve : ∀ y : ℝ, HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y := fun y =>
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  have hev : ∀ᶠ q in 𝓝 (t, u), DifferentiableAt ℝ P q := by
    filter_upwards [hP.eventually (by simp)] with q hq
    exact hq.differentiableAt two_ne_zero
  have hev' : ∀ᶠ y in 𝓝 u, DifferentiableAt ℝ P (t, y) :=
    (hcurve u).continuousAt.eventually hev
  have h1 : (fun y => deriv (fun z => P (t, z)) y) =ᶠ[𝓝 u]
      fun y => fderiv ℝ P (t, y) (0, 1) := by
    filter_upwards [hev'] with y hy
    exact (hy.hasFDerivAt.comp_hasDerivAt y (hcurve y)).deriv
  rw [h1.deriv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ P) (t, u) :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasDerivAt (fun y : ℝ => fderiv ℝ P (t, y))
      (fderiv ℝ (fderiv ℝ P) (t, u) (0, 1)) u :=
    hd.hasFDerivAt.comp_hasDerivAt u (hcurve u)
  have h3 := h2.clm_apply (hasDerivAt_const u ((0 : ℝ), (1 : ℝ)))
  simpa using h3.deriv

/-! ## Part II. From the pair of amounts to the backend point, and back -/

/-- Backend bookkeeping only: the pair of amounts sitting under a backend
point.  It undoes `FTNSwayPDE.point`. -/
noncomputable def pairOf (z : ℂ) : ℝ × ℝ := ((z.re - 1 / 2) / N.τ, z.im / N.τ)

/-- The constant rate of `pairOf`. -/
noncomputable def pairRate : ℂ →L[ℝ] ℝ × ℝ :=
  ((1 / N.τ) • Complex.reCLM).prod ((1 / N.τ) • Complex.imCLM)

theorem hasFDerivAt_pairOf (z : ℂ) : HasFDerivAt pairOf pairRate z := by
  have h1 : HasFDerivAt (fun z : ℂ => (z.re - 1 / 2) / N.τ) ((1 / N.τ) • Complex.reCLM) z := by
    have h3 := ((Complex.reCLM.hasFDerivAt (x := z)).sub_const (1 / 2 : ℝ)).const_smul (1 / N.τ)
    have he : (fun z : ℂ => (z.re - 1 / 2) / N.τ) =
        fun z : ℂ => (1 / N.τ) • (Complex.reCLM z - 1 / 2) := by
      funext y
      simp [div_eq_inv_mul]
    rw [he]
    exact h3
  have h2 : HasFDerivAt (fun z : ℂ => z.im / N.τ) ((1 / N.τ) • Complex.imCLM) z := by
    have h3 := (Complex.imCLM.hasFDerivAt (x := z)).const_smul (1 / N.τ)
    have he : (fun z : ℂ => z.im / N.τ) = fun z : ℂ => (1 / N.τ) • Complex.imCLM z := by
      funext y
      simp [div_eq_inv_mul]
    rw [he]
    exact h3
  exact h1.prodMk h2

theorem point_pairOf (z : ℂ) : FTNSwayPDE.point (pairOf z).1 (pairOf z).2 = z := by
  have hτ : (N.τ : ℝ) ≠ 0 := FTNSwayPDE.tau_pos.ne'
  apply Complex.ext
  · simp only [FTNSwayPDE.point, pairOf]
    rw [mul_div_cancel₀ _ hτ]
    ring
  · simp only [FTNSwayPDE.point, pairOf]
    rw [mul_div_cancel₀ _ hτ]

theorem pairOf_point (t u : ℝ) : pairOf (FTNSwayPDE.point t u) = (t, u) := by
  have hτ : (N.τ : ℝ) ≠ 0 := FTNSwayPDE.tau_pos.ne'
  apply Prod.ext
  · simp only [FTNSwayPDE.point, pairOf]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hτ]
  · simp only [FTNSwayPDE.point, pairOf]
    rw [mul_div_cancel_left₀ _ hτ]

theorem pairOf_fst_pos {z : ℂ} (hz : 1 / 2 < z.re) : 0 < (pairOf z).1 :=
  div_pos (by linarith) FTNSwayPDE.tau_pos

/-- The first part of the integral, read at a backend point. -/
noncomputable def readPart (z : ℂ) : ℝ := FTNSwayPDE.part₁ (pairOf z).1 (pairOf z).2

theorem contDiff_pairOf : ContDiff ℝ 2 pairOf := by
  have h1 : ContDiff ℝ 2 (fun z : ℂ => (z.re - 1 / 2) / N.τ) :=
    (Complex.reCLM.contDiff.sub contDiff_const).div_const _
  have h2 : ContDiff ℝ 2 (fun z : ℂ => z.im / N.τ) := Complex.imCLM.contDiff.div_const _
  exact h1.prodMk h2

/-- The Laplacian on the backend plane of a `C²` function of the two amounts is
the sum of its two coordinate second rates, up to the constant `(1/τ)²`. -/
theorem laplacian_comp_pairOf {P : ℝ × ℝ → ℝ} {z : ℂ} {t u : ℝ} (hz : pairOf z = (t, u))
    (hP : ContDiffAt ℝ 2 P (t, u)) :
    Laplacian.laplacian (fun w => P (pairOf w)) z =
      (1 / N.τ) ^ 2 * (deriv (fun x => deriv (fun y => P (y, u)) x) t +
        deriv (fun y => deriv (fun z => P (t, z)) y) u) := by
  rw [second_rate_fst hP, second_rate_snd hP, ← hz]
  rw [← hz] at hP
  have hev : ∀ᶠ q in 𝓝 (pairOf z), DifferentiableAt ℝ P q := by
    filter_upwards [hP.eventually (by simp)] with q hq
    exact hq.differentiableAt two_ne_zero
  have hev' : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ P (pairOf w) :=
    (hasFDerivAt_pairOf z).continuousAt.eventually hev
  have h1 : fderiv ℝ (fun w => P (pairOf w)) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ P (pairOf w)).comp pairRate := by
    filter_upwards [hev'] with w hw
    exact (hw.hasFDerivAt.comp w (hasFDerivAt_pairOf w)).fderiv
  have hd : DifferentiableAt ℝ (fderiv ℝ P) (pairOf z) :=
    (hP.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : HasFDerivAt (fun w => (fderiv ℝ P (pairOf w)).comp pairRate)
      ((((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℝ).flip pairRate).comp
        (fderiv ℝ (fderiv ℝ P) (pairOf z))).comp pairRate) z :=
    (((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℝ).flip pairRate).hasFDerivAt).comp z
      (hd.hasFDerivAt.comp z (hasFDerivAt_pairOf z))
  have h3 : fderiv ℝ (fderiv ℝ (fun w => P (pairOf w))) z =
      (((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) ℝ).flip pairRate).comp
        (fderiv ℝ (fderiv ℝ P) (pairOf z))).comp pairRate :=
    h1.fderiv_eq.trans h2.fderiv
  have e1 : pairRate 1 = (1 / N.τ) • ((1 : ℝ), (0 : ℝ)) := by simp [pairRate]
  have e2 : pairRate I = (1 / N.τ) • ((0 : ℝ), (1 : ℝ)) := by simp [pairRate]
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h3,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, e1, e2, map_smul, smul_apply, smul_eq_mul]
  ring

/-- Under the Laplace gap, the Laplacian of the first part read at a backend
point vanishes at every point right of the half line. -/
theorem laplacian_readPart (h : LaplaceGap) {w : ℂ} (hw : 1 / 2 < w.re) :
    Laplacian.laplacian readPart w = 0 := by
  obtain ⟨hC, hL⟩ := h (pairOf w).1 (pairOf w).2 (pairOf_fst_pos hw)
  have h4 := laplacian_comp_pairOf (P := fun p : ℝ × ℝ => FTNSwayPDE.part₁ p.1 p.2)
    (z := w) (t := (pairOf w).1) (u := (pairOf w).2) rfl hC
  have h5 : (1 / N.τ) ^ 2 *
      (deriv (fun x => deriv (fun y => FTNSwayPDE.part₁ y (pairOf w).2) x) (pairOf w).1 +
        deriv (fun y => deriv (fun z => FTNSwayPDE.part₁ (pairOf w).1 z) y) (pairOf w).2) = 0 := by
    rw [hL, mul_zero]
  exact h4.trans h5

/-- Under the Laplace gap, the first part read at a backend point is harmonic
at every point right of the half line. -/
theorem harmonicAt_readPart (h : LaplaceGap) {z : ℂ} (hz : 1 / 2 < z.re) :
    HarmonicAt readPart z := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hC, -⟩ := h (pairOf z).1 (pairOf z).2 (pairOf_fst_pos hz)
    show ContDiffAt ℝ 2 ((fun p : ℝ × ℝ => FTNSwayPDE.part₁ p.1 p.2) ∘ pairOf) z
    exact ContDiffAt.comp z hC contDiff_pairOf.contDiffAt
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact laplacian_readPart h hw

/-! ## Part III. The Laplace gap forces RH -/

/-- Where the integral is known (`1 < Re z`), the first part read at `z` is the
first part of `1 / (z ζ(z))`. -/
theorem readPart_eq {z : ℂ} (hz : 1 < z.re) : readPart z = ((riemannZeta z)⁻¹ / z).re := by
  have ht : 0 ≤ (pairOf z).1 := (pairOf_fst_pos (by linarith)).le
  have h1 := FTNSwayPDE.swayIntegral_eq ht (pairOf z).2
  rw [point_pairOf] at h1
  have h2 : nativeTransform z = (riemannZeta z)⁻¹ :=
    eq_inv_of_mul_eq_one_right (native_inverse_on_initial_domain hz)
  show (FTNSwayPDE.swayIntegral (pairOf z).1 (pairOf z).2).re = _
  rw [h1, h2]

/-- `1 / (z ζ(z))` is complex-differentiable where the integral is known. -/
theorem differentiableOn_known :
    DifferentiableOn ℂ (fun z : ℂ => (riemannZeta z)⁻¹ / z) {z : ℂ | 1 < z.re} := by
  intro z hz
  have hz1 : (1 : ℝ) < z.re := hz
  have hne1 : z ≠ 1 := by
    rintro rfl
    simp at hz1
  have hne0 : z ≠ 0 := by
    rintro rfl
    simp at hz1
    linarith
  exact (((differentiableAt_riemannZeta hne1).inv
    (riemannZeta_ne_zero_of_one_lt_re hz1)).div differentiableAt_id hne0).differentiableWithinAt

/-- `(z - 1) ζ(z)` with its limit value `1` filled in at `z = 1`. -/
noncomputable def zetaFilled : ℂ → ℂ :=
  Function.update (fun z => (z - 1) * riemannZeta z) 1 1

theorem zetaFilled_of_ne {z : ℂ} (hz : z ≠ 1) : zetaFilled z = (z - 1) * riemannZeta z := by
  classical
  simp [zetaFilled, hz]

theorem zetaFilled_differentiable : Differentiable ℂ zetaFilled := by
  have h : DifferentiableOn ℂ zetaFilled univ := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (c := (1 : ℂ)) univ_mem).mp
    refine ⟨?_, continuousAt_update_same.mpr riemannZeta_residue_one⟩
    intro z hz
    have hne : z ≠ 1 := hz.2
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) z :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hne)
    have he : zetaFilled =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      exact zetaFilled_of_ne hw
    exact (hd.congr_of_eventuallyEq he).differentiableWithinAt
  exact differentiableOn_univ.mp h

/-- Every point right of the half line lies in a ball that stays right of the
half line and whose centre is right of one. -/
theorem exists_ball {s : ℂ} (hs : 1 / 2 < s.re) :
    ∃ R : ℝ, 1 ≤ R ∧ s ∈ ball (((1 / 2 + R : ℝ) : ℂ)) R ∧
      ∀ z ∈ ball (((1 / 2 + R : ℝ) : ℂ)) R, 1 / 2 < z.re := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = s.re - 1 / 2 := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (a ^ 2 + s.im ^ 2) / (2 * a) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hqa : 2 * a * q = a ^ 2 + s.im ^ 2 := by
    rw [hq]
    field_simp
  refine ⟨q + 1, by linarith, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have hsq : ‖s - ((1 / 2 + (q + 1) : ℝ) : ℂ)‖ ^ 2 < (q + 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h2 : (s - ((1 / 2 + (q + 1) : ℝ) : ℂ)).re = a - (q + 1) := by
        rw [Complex.sub_re, Complex.ofReal_re, ha]
        ring
      have h3 : (s - ((1 / 2 + (q + 1) : ℝ) : ℂ)).im = s.im := by
        rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
      rw [h2, h3]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
  · intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - ((1 / 2 + (q + 1) : ℝ) : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    have h2 := (abs_lt.mp (lt_of_le_of_lt h1 hz)).1
    linarith

/-- **The Laplace gap forces RH.**  Unconditional. -/
theorem RH_of_laplaceGap (h : LaplaceGap) : RiemannHypothesis := by
  apply LowerLeg.riemannHypothesis_of_no_zeros_right
  intro s hs hs1 hzero
  obtain ⟨R, hR1, hsB, hBsub⟩ := exists_ball hs
  have hR0 : 0 < R := by linarith
  set c₀ : ℂ := ((1 / 2 + R : ℝ) : ℂ) with hc₀
  -- a holomorphic function on the ball whose first part is the read part
  have hharm : HarmonicOnNhd readPart (ball c₀ R) :=
    fun z hz => harmonicAt_readPart h (hBsub z hz)
  obtain ⟨F, hF, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
  -- the part of the ball where the integral is known
  let U : Set ℂ := ball c₀ R ∩ {z : ℂ | 1 < z.re}
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have hc₀U : c₀ ∈ U := by
    refine ⟨mem_ball_self hR0, ?_⟩
    show (1 : ℝ) < c₀.re
    rw [hc₀, Complex.ofReal_re]
    linarith
  have hUc : IsConnected U :=
    ((convex_ball c₀ R).inter (convex_halfSpace_re_gt 1)).isConnected ⟨c₀, hc₀U⟩
  let K : ℂ → ℂ := fun z => (riemannZeta z)⁻¹ / z
  have hne1 : ∀ z : ℂ, 1 < z.re → z ≠ 1 := by
    rintro z hz rfl
    simp at hz
  have hne0 : ∀ z : ℂ, 1 < z.re → z ≠ 0 := by
    rintro z hz rfl
    simp at hz
    linarith
  have hKd : DifferentiableOn ℂ K U := differentiableOn_known.mono inter_subset_right
  have hFK : AnalyticOnNhd ℂ (fun z => F z - K z) U :=
    (hF.mono inter_subset_left).sub (hKd.analyticOnNhd hUo)
  have hre0 : ∀ x ∈ U, (F x - K x).re = (0 : ℝ) := by
    intro x hx
    have h1 : (F x).re = readPart x := hFre hx.1
    rw [Complex.sub_re, h1, readPart_eq hx.2]
    exact sub_self _
  obtain ⟨c, hc⟩ := hFK.eq_const_of_re_eq_const hre0 hUo hUc
  -- the identity `z (F z - c) · (z - 1) ζ(z) = z - 1` spreads from `U` to the ball
  have hL : AnalyticOnNhd ℂ (fun z => z * (F z - c) * zetaFilled z) (ball c₀ R) :=
    (analyticOnNhd_id.mul (hF.sub analyticOnNhd_const)).mul
      ((zetaFilled_differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono
        (subset_univ _))
  have hRa : AnalyticOnNhd ℂ (fun z : ℂ => z - 1) (ball c₀ R) :=
    analyticOnNhd_id.sub analyticOnNhd_const
  have hev : (fun z => z * (F z - c) * zetaFilled z) =ᶠ[𝓝 c₀] fun z => z - 1 := by
    filter_upwards [hUo.mem_nhds hc₀U] with z hz
    have hζ := riemannZeta_ne_zero_of_one_lt_re hz.2
    have hz0 := hne0 z hz.2
    have hFz : F z - c = (riemannZeta z)⁻¹ / z := by
      have h5 : F z - K z = c := hc z hz
      rw [← h5]
      show F z - (F z - (riemannZeta z)⁻¹ / z) = (riemannZeta z)⁻¹ / z
      ring
    rw [hFz, zetaFilled_of_ne (hne1 z hz.2)]
    field_simp
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hRa (convex_ball c₀ R).isPreconnected
    (mem_ball_self hR0) hev hsB
  have heq' : s * (F s - c) * zetaFilled s = s - 1 := heq
  rw [zetaFilled_of_ne hs1, hzero, mul_zero, mul_zero] at heq'
  exact hs1 (sub_eq_zero.mp heq'.symm)

/-! ## Part IV. RH (with the integral bridge) gives the Laplace gap -/

/-- Rates, varying the first amount, of the two parts of a complex-differentiable
`G` read at `point`. -/
theorem hasDerivAt_parts_fst {G : ℂ → ℂ} {x u : ℝ}
    (hG : DifferentiableAt ℂ G (FTNSwayPDE.point x u)) :
    HasDerivAt (fun y : ℝ => ((G (FTNSwayPDE.point y u)).re, (G (FTNSwayPDE.point y u)).im))
      (N.τ * (deriv G (FTNSwayPDE.point x u)).re, N.τ * (deriv G (FTNSwayPDE.point x u)).im)
      x := by
  have hcurve : HasDerivAt (fun y : ℝ => (y, u)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x u)
  have h := (FTNSwayPDE.hasFDerivAt_parts_of_differentiableAt hG).comp_hasDerivAt x hcurve
  rw [FTNSwayPDE.rates_vary_first] at h
  exact h

/-- Rates, varying the second amount, of the two parts of a complex-differentiable
`G` read at `point`. -/
theorem hasDerivAt_parts_snd {G : ℂ → ℂ} {t y : ℝ}
    (hG : DifferentiableAt ℂ G (FTNSwayPDE.point t y)) :
    HasDerivAt (fun z : ℝ => ((G (FTNSwayPDE.point t z)).re, (G (FTNSwayPDE.point t z)).im))
      (-(N.τ * (deriv G (FTNSwayPDE.point t y)).im), N.τ * (deriv G (FTNSwayPDE.point t y)).re)
      y := by
  have hcurve : HasDerivAt (fun z : ℝ => (t, z)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
  have h := (FTNSwayPDE.hasFDerivAt_parts_of_differentiableAt hG).comp_hasDerivAt y hcurve
  rw [FTNSwayPDE.rates_vary_second] at h
  exact h

theorem hasDerivAt_re_fst {G : ℂ → ℂ} {x u : ℝ}
    (hG : DifferentiableAt ℂ G (FTNSwayPDE.point x u)) :
    HasDerivAt (fun y : ℝ => (G (FTNSwayPDE.point y u)).re)
      (N.τ * (deriv G (FTNSwayPDE.point x u)).re) x :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_parts_fst hG)

theorem hasDerivAt_re_snd {G : ℂ → ℂ} {t y : ℝ}
    (hG : DifferentiableAt ℂ G (FTNSwayPDE.point t y)) :
    HasDerivAt (fun z : ℝ => (G (FTNSwayPDE.point t z)).re)
      (-(N.τ * (deriv G (FTNSwayPDE.point t y)).im)) y :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_parts_snd hG)

theorem hasDerivAt_im_snd {G : ℂ → ℂ} {t y : ℝ}
    (hG : DifferentiableAt ℂ G (FTNSwayPDE.point t y)) :
    HasDerivAt (fun z : ℝ => (G (FTNSwayPDE.point t z)).im)
      (N.τ * (deriv G (FTNSwayPDE.point t y)).re) y :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_parts_snd hG)

theorem contDiff_point : ContDiff ℝ 2 (fun p : ℝ × ℝ => FTNSwayPDE.point p.1 p.2) := by
  have he : (fun p : ℝ × ℝ => FTNSwayPDE.point p.1 p.2) =
      fun p : ℝ × ℝ => (1 / 2 : ℂ) + (N.τ : ℂ) * (p.1 : ℂ) + I * ((N.τ : ℂ) * (p.2 : ℂ)) := by
    funext p
    exact FTNSwayPDE.point_eq p.1 p.2
  have h1 : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ => ((p.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  rw [he]
  exact (contDiff_const.add (contDiff_const.mul h1)).add
    (contDiff_const.mul (contDiff_const.mul h2))

/-- If near a pair the first part of the integral is the first part of a `K`
read at `point`, with `K` complex-differentiable on an open set holding that
point, then the Laplace equation holds at that pair. -/
theorem laplaceAt_of_differentiableOn {K : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hK : DifferentiableOn ℂ K S) {t u : ℝ} (hmem : FTNSwayPDE.point t u ∈ S)
    (heq : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, u),
      FTNSwayPDE.part₁ p.1 p.2 = (K (FTNSwayPDE.point p.1 p.2)).re) :
    LaplaceAt t u := by
  have hS' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, u), FTNSwayPDE.point p.1 p.2 ∈ S :=
    contDiff_point.continuous.continuousAt.eventually (hS.mem_nhds hmem)
  -- an open set of pairs around `(t, u)` on which both facts hold
  obtain ⟨W, hW, hWo, hWmem⟩ := _root_.eventually_nhds_iff.mp (heq.and hS')
  have hKat : ∀ x y : ℝ, (x, y) ∈ W → DifferentiableAt ℂ K (FTNSwayPDE.point x y) :=
    fun x y hxy => hK.differentiableAt (hS.mem_nhds (hW (x, y) hxy).2)
  have hK'at : ∀ x y : ℝ, (x, y) ∈ W → DifferentiableAt ℂ (deriv K) (FTNSwayPDE.point x y) :=
    fun x y hxy => (hK.deriv hS).differentiableAt (hS.mem_nhds (hW (x, y) hxy).2)
  have hval : ∀ x y : ℝ, (x, y) ∈ W →
      FTNSwayPDE.part₁ x y = (K (FTNSwayPDE.point x y)).re :=
    fun x y hxy => (hW (x, y) hxy).1
  have hfst : ∀ x : ℝ, (x, u) ∈ W → ∀ᶠ y in 𝓝 x, (y, u) ∈ W := fun x hx =>
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually
      (hWo.mem_nhds hx)
  have hsnd : ∀ y : ℝ, (t, y) ∈ W → ∀ᶠ z in 𝓝 y, (t, z) ∈ W := fun y hy =>
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually
      (hWo.mem_nhds hy)
  refine ⟨?_, ?_⟩
  · -- twice continuously differentiable near `(t, u)`
    have hKc : ContDiffAt ℝ 2 K (FTNSwayPDE.point t u) :=
      ((hK.analyticAt (hS.mem_nhds hmem)).contDiffAt (n := 2)).restrict_scalars ℝ
    have hKp : ContDiffAt ℝ 2 (K ∘ fun p : ℝ × ℝ => FTNSwayPDE.point p.1 p.2) (t, u) :=
      ContDiffAt.comp (t, u) hKc contDiff_point.contDiffAt
    have hcomp : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (K (FTNSwayPDE.point p.1 p.2)).re) (t, u) :=
      hKp.continuousLinearMap_comp Complex.reCLM
    exact hcomp.congr_of_eventuallyEq heq
  · -- the two second rates cancel
    have hA1 : (fun x => deriv (fun y => FTNSwayPDE.part₁ y u) x) =ᶠ[𝓝 t]
        fun x => N.τ * (deriv K (FTNSwayPDE.point x u)).re := by
      filter_upwards [hfst t hWmem] with x hx
      have he : (fun y => FTNSwayPDE.part₁ y u) =ᶠ[𝓝 x]
          fun y => (K (FTNSwayPDE.point y u)).re := by
        filter_upwards [hfst x hx] with y hy
        exact hval y u hy
      rw [he.deriv_eq]
      exact (hasDerivAt_re_fst (hKat x u hx)).deriv
    have hA2 : (fun y => deriv (fun z => FTNSwayPDE.part₁ t z) y) =ᶠ[𝓝 u]
        fun y => -(N.τ * (deriv K (FTNSwayPDE.point t y)).im) := by
      filter_upwards [hsnd u hWmem] with y hy
      have he : (fun z => FTNSwayPDE.part₁ t z) =ᶠ[𝓝 y]
          fun z => (K (FTNSwayPDE.point t z)).re := by
        filter_upwards [hsnd y hy] with z hz
        exact hval t z hz
      rw [he.deriv_eq]
      exact (hasDerivAt_re_snd (hKat t y hy)).deriv
    have hD1 : deriv (fun x => deriv (fun y => FTNSwayPDE.part₁ y u) x) t =
        N.τ * (N.τ * (deriv (deriv K) (FTNSwayPDE.point t u)).re) := by
      rw [hA1.deriv_eq]
      exact ((hasDerivAt_re_fst (hK'at t u hWmem)).const_mul N.τ).deriv
    have hD2 : deriv (fun y => deriv (fun z => FTNSwayPDE.part₁ t z) y) u =
        -(N.τ * (N.τ * (deriv (deriv K) (FTNSwayPDE.point t u)).re)) := by
      rw [hA2.deriv_eq]
      exact (((hasDerivAt_im_snd (hK'at t u hWmem)).const_mul N.τ).neg).deriv
    rw [hD1, hD2]
    ring

/-- **Unconditional.**  Where the integral is known (`1/2 < τ·t`), the Laplace
equation holds. -/
theorem laplaceAt_of_known {t u : ℝ} (ht : 1 / 2 < N.τ * t) : LaplaceAt t u := by
  have hS : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hre : ∀ x y : ℝ, 1 / 2 < N.τ * x → 1 < (FTNSwayPDE.point x y).re := by
    intro x y hx
    simp only [FTNSwayPDE.point]
    linarith
  refine laplaceAt_of_differentiableOn hS differentiableOn_known (hre t u ht) ?_
  have hopen : IsOpen {p : ℝ × ℝ | 1 / 2 < N.τ * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  filter_upwards [hopen.mem_nhds (show (t, u) ∈ {p : ℝ × ℝ | 1 / 2 < N.τ * p.1} from ht)]
    with p hp
  have hp' : 1 / 2 < N.τ * p.1 := hp
  have hp0 : 0 ≤ p.1 := by
    by_contra hneg
    have hlt : p.1 < 0 := lt_of_not_ge hneg
    have := mul_neg_of_pos_of_neg FTNSwayPDE.tau_pos hlt
    linarith
  show (FTNSwayPDE.swayIntegral p.1 p.2).re = _
  rw [FTNSwayPDE.swayIntegral_eq hp0 p.2,
    eq_inv_of_mul_eq_one_right (native_inverse_on_initial_domain (hre p.1 p.2 hp'))]

/-- The whole content of the gap sits in the strip `0 < τ·t ≤ 1/2`. -/
theorem laplaceGap_iff_strip :
    LaplaceGap ↔ ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → LaplaceAt t u := by
  constructor
  · intro h t u ht _
    exact h t u ht
  · intro h t u ht
    rcases le_or_gt (N.τ * t) (1 / 2) with hle | hgt
    · exact h t u ht hle
    · exact laplaceAt_of_known hgt

theorem point_mem_fullDomain {t : ℝ} (ht : 0 < t) (u : ℝ) : FTNSwayPDE.point t u ∈ fullDomain := by
  show (1 : ℝ) / 2 < (FTNSwayPDE.point t u).re
  have := mul_pos FTNSwayPDE.tau_pos ht
  simp only [FTNSwayPDE.point]
  linarith

/-- **RH gives the Laplace gap**, given the bridge that under RH the integral
is the filled inverse read at `point`, divided by `point`, for every positive `t`. -/
theorem laplaceGap_of_RH
    (hB : RiemannHypothesis → ∀ t u : ℝ, 0 < t →
      FTNSwayPDE.swayIntegral t u =
        FTNRemoveExcludedPoint.filledInverse (FTNSwayPDE.point t u) / FTNSwayPDE.point t u)
    (hRH : RiemannHypothesis) : LaplaceGap := by
  have hKd : DifferentiableOn ℂ (fun z : ℂ => filledInverse z / z) fullDomain := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : (1 : ℝ) / 2 < (0 : ℂ).re := hz
      simp at this
      linarith
    exact (((filled_holomorphic_of_RH hRH).differentiableAt (fullDomain_open.mem_nhds hz)).div
      differentiableAt_id hz0).differentiableWithinAt
  intro t u ht
  refine laplaceAt_of_differentiableOn fullDomain_open hKd (point_mem_fullDomain ht u) ?_
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  filter_upwards [hopen.mem_nhds (show (t, u) ∈ {p : ℝ × ℝ | 0 < p.1} from ht)] with p hp
  show (FTNSwayPDE.swayIntegral p.1 p.2).re = _
  rw [hB hRH p.1 p.2 hp]

/-- **Unconditional.**  The two-part PDE of `FTNSwayPDE.SelfGap` gives the
one-quantity Laplace gap.  (No bridge and no RH: if the two parts have joint
rates of the form `rates a b` at every positive `t`, the integral read at the
backend point is complex-differentiable there, so its first part obeys the
Laplace equation.) -/
theorem laplaceGap_of_selfGap (h : FTNSwayPDE.SelfGap) : LaplaceGap := by
  let P : ℝ × ℝ → ℝ × ℝ := fun p => (FTNSwayPDE.part₁ p.1 p.2, FTNSwayPDE.part₂ p.1 p.2)
  let H : ℂ → ℂ := fun z => Complex.equivRealProdCLM.symm (P (pairOf z))
  have hHd : DifferentiableOn ℂ H fullDomain := by
    intro z hz
    have hre : (1 : ℝ) / 2 < z.re := hz
    obtain ⟨a, b, hP⟩ := h (pairOf z).1 (pairOf z).2 (pairOf_fst_pos hre)
    have hP' : HasFDerivAt P (FTNSwayPDE.rates a b) (pairOf z) := hP
    have hH : HasFDerivAt H
        ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
          ((FTNSwayPDE.rates a b).comp pairRate)) z :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp z
        (hP'.comp z (hasFDerivAt_pairOf z))
    have hc : DifferentiableAt ℂ H z := by
      apply differentiableAt_complex_iff_differentiableAt_real.mpr
      refine ⟨hH.differentiableAt, ?_⟩
      rw [hH.fderiv]
      apply Complex.ext
      · simp [FTNSwayPDE.rates, pairRate, Complex.equivRealProdCLM_symm_apply]
      · simp [FTNSwayPDE.rates, pairRate, Complex.equivRealProdCLM_symm_apply]
    exact hc.differentiableWithinAt
  intro t u ht
  refine laplaceAt_of_differentiableOn fullDomain_open hHd (point_mem_fullDomain ht u) ?_
  refine Filter.Eventually.of_forall fun p => ?_
  show FTNSwayPDE.part₁ p.1 p.2 =
    (Complex.equivRealProdCLM.symm (P (pairOf (FTNSwayPDE.point p.1 p.2)))).re
  rw [pairOf_point]
  simp [P, Complex.equivRealProdCLM_symm_apply]

/-- With the integral bridge, RH is exactly the Laplace gap. -/
theorem RH_iff_laplaceGap
    (hB : RiemannHypothesis → ∀ t u : ℝ, 0 < t →
      FTNSwayPDE.swayIntegral t u =
        FTNRemoveExcludedPoint.filledInverse (FTNSwayPDE.point t u) / FTNSwayPDE.point t u) :
    RiemannHypothesis ↔ LaplaceGap :=
  ⟨laplaceGap_of_RH hB, RH_of_laplaceGap⟩

end FTNLaplaceGap
#print axioms FTNLaplaceGap.laplaceGap_of_RH
#print axioms FTNLaplaceGap.RH_of_laplaceGap
#print axioms FTNLaplaceGap.RH_iff_laplaceGap
#print axioms FTNLaplaceGap.laplaceAt_of_known
#print axioms FTNLaplaceGap.laplaceGap_iff_strip
#print axioms FTNLaplaceGap.laplaceGap_of_selfGap
