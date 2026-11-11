import FTNGapContent

/-!
# The two-variable gap does not depend on Lean's zero convention

Nothing here proves RH.

Lean gives a non-existent integral the value zero. Take ANY quantity `P` that
is the first part of the integral wherever the integral exists and is anything
at all elsewhere. RH holds exactly when `P` obeys the Laplace statement on the
strip, for all `u` (`RH_iff_gap_any_convention`). So the equivalence of the
two-variable gap with RH is not an effect of the value zero.
-/
namespace FTNGapConvention
open Complex Set MeasureTheory Filter Topology Metric InnerProductSpace
open FTNSwayPDE FTNExistenceGap FTNLaplaceGap FTNNarrowing
open FTNInverseExtensionAudit FTNRemoveExcludedPoint

/-- The Laplace statement for an arbitrary two-variable quantity. -/
def GenLaplaceAt (P : ℝ → ℝ → ℝ) (t u : ℝ) : Prop :=
  ContDiffAt ℝ 2 (fun p : ℝ × ℝ => P p.1 p.2) (t, u) ∧
    deriv (fun x => deriv (fun y => P y u) x) t +
      deriv (fun y => deriv (fun z => P t z) y) u = 0

/-- For the integral's own first part it is literally `LaplaceAt`. -/
theorem genLaplaceAt_part₁ (t u : ℝ) : GenLaplaceAt part₁ t u ↔ LaplaceAt t u := Iff.rfl

/-- `P` is the first part of the integral wherever the integral exists, and is
ANYTHING AT ALL where it does not. -/
def AgreesWhereExists (P : ℝ → ℝ → ℝ) : Prop :=
  ∀ t u : ℝ, IntegralExists t → P t u = part₁ t u

theorem part₁_agrees : AgreesWhereExists part₁ := fun _ _ _ => rfl

variable {P : ℝ → ℝ → ℝ}

theorem gen_known (hP : AgreesWhereExists P) {t u : ℝ} (ht : 1 / 2 < N.τ * t) :
    GenLaplaceAt P t u := by
  have hS : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hre : ∀ x y : ℝ, 1 / 2 < N.τ * x → 1 < (point x y).re := by
    intro x y hx
    simp only [point]
    linarith
  refine FTNGapContent.laplace_of_differentiableOn hS differentiableOn_known (hre t u ht) ?_
  have hopen : IsOpen {p : ℝ × ℝ | 1 / 2 < N.τ * p.1} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_fst)
  filter_upwards [hopen.mem_nhds (show (t, u) ∈ {p : ℝ × ℝ | 1 / 2 < N.τ * p.1} from ht)]
    with p hp
  have hp' : 1 / 2 < N.τ * p.1 := hp
  have hp0 : 0 ≤ p.1 := by
    by_contra hneg
    have hlt : p.1 < 0 := lt_of_not_ge hneg
    have := mul_neg_of_pos_of_neg tau_pos hlt
    linarith
  rw [hP p.1 p.2 (integralExists_of_half_lt hp')]
  show (swayIntegral p.1 p.2).re = _
  rw [swayIntegral_eq hp0 p.2,
    eq_inv_of_mul_eq_one_right (native_inverse_on_initial_domain (hre p.1 p.2 hp'))]

theorem gen_full (hP : AgreesWhereExists P)
    (h : ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → GenLaplaceAt P t u) :
    ∀ t u : ℝ, 0 < t → GenLaplaceAt P t u := by
  intro t u ht
  rcases le_or_gt (N.τ * t) (1 / 2) with hle | hgt
  · exact h t u ht hle
  · exact gen_known hP hgt

noncomputable def readP (P : ℝ → ℝ → ℝ) (z : ℂ) : ℝ := P (pairOf z).1 (pairOf z).2

theorem readP_eq (hP : AgreesWhereExists P) {z : ℂ} (hz : 1 < z.re) :
    readP P z = ((riemannZeta z)⁻¹ / z).re := by
  have hτ : N.τ * (pairOf z).1 = z.re - 1 / 2 := by
    simp only [pairOf]
    rw [mul_div_cancel₀ _ tau_pos.ne']
  have hE : IntegralExists (pairOf z).1 := integralExists_of_half_lt (by rw [hτ]; linarith)
  show P (pairOf z).1 (pairOf z).2 = _
  rw [hP _ _ hE]
  exact readPart_eq hz

theorem laplacian_readP (h : ∀ t u : ℝ, 0 < t → GenLaplaceAt P t u) {w : ℂ}
    (hw : 1 / 2 < w.re) : Laplacian.laplacian (readP P) w = 0 := by
  obtain ⟨hC, hL⟩ := h (pairOf w).1 (pairOf w).2 (pairOf_fst_pos hw)
  have h4 := laplacian_comp_pairOf (P := fun p : ℝ × ℝ => P p.1 p.2)
    (z := w) (t := (pairOf w).1) (u := (pairOf w).2) rfl hC
  have h5 : (1 / N.τ) ^ 2 *
      (deriv (fun x => deriv (fun y => P y (pairOf w).2) x) (pairOf w).1 +
        deriv (fun y => deriv (fun z => P (pairOf w).1 z) y) (pairOf w).2) = 0 := by
    rw [hL, mul_zero]
  exact h4.trans h5

theorem harmonicAt_readP (h : ∀ t u : ℝ, 0 < t → GenLaplaceAt P t u) {z : ℂ}
    (hz : 1 / 2 < z.re) : HarmonicAt (readP P) z := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hC, -⟩ := h (pairOf z).1 (pairOf z).2 (pairOf_fst_pos hz)
    show ContDiffAt ℝ 2 ((fun p : ℝ × ℝ => P p.1 p.2) ∘ pairOf) z
    exact ContDiffAt.comp z hC contDiff_pairOf.contDiffAt
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz] with w hw
    exact laplacian_readP h hw

/-- Copy of `FTNLaplaceGap.RH_of_laplaceGap` with `P` in place of `part₁`. -/
theorem RH_of_gen (hP : AgreesWhereExists P)
    (h : ∀ t u : ℝ, 0 < t → GenLaplaceAt P t u) : RiemannHypothesis := by
  apply LowerLeg.riemannHypothesis_of_no_zeros_right
  intro s hs hs1 hzero
  obtain ⟨R, hR1, hsB, hBsub⟩ := exists_ball hs
  have hR0 : 0 < R := by linarith
  set c₀ : ℂ := ((1 / 2 + R : ℝ) : ℂ) with hc₀
  have hharm : HarmonicOnNhd (readP P) (ball c₀ R) :=
    fun z hz => harmonicAt_readP h (hBsub z hz)
  obtain ⟨F, hF, hFre⟩ := hharm.exists_analyticOnNhd_ball_re_eq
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
    have h1 : (F x).re = readP P x := hFre hx.1
    rw [Complex.sub_re, h1, readP_eq hP hx.2]
    exact sub_self _
  obtain ⟨c, hc⟩ := hFK.eq_const_of_re_eq_const hre0 hUo hUc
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

theorem gen_of_RH (hP : AgreesWhereExists P) (hRH : RiemannHypothesis) :
    ∀ t u : ℝ, 0 < t → GenLaplaceAt P t u := by
  intro t u ht
  have hE : ∀ x : ℝ, 0 < x → IntegralExists x := fun x hx => integrable_of_RH hRH hx
  refine FTNGapContent.laplace_of_differentiableOn
    (isOpen_lt continuous_const Complex.continuous_re)
    (differentiableOn_of_exists (hE (t / 2) (by linarith)))
    (point_mem_of_lt (by linarith : t / 2 < t) u) ?_
  have hopen : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  filter_upwards [hopen.mem_nhds (show (t, u) ∈ {p : ℝ × ℝ | 0 < p.1} from ht)] with p hp
  rw [hP p.1 p.2 (hE p.1 hp)]
  show (swayIntegral p.1 p.2).re = _
  rw [swayIntegral_eq_laplace]

/-- **The equivalence does not depend on the convention.** Whatever value is
given to the integral where it does not exist, RH holds exactly when the
Laplace statement holds on the strip (all `u`). -/
theorem RH_iff_gap_any_convention (hP : AgreesWhereExists P) :
    RiemannHypothesis ↔ ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → GenLaplaceAt P t u :=
  ⟨fun hRH t u ht _ => gen_of_RH hP hRH t u ht, fun h => RH_of_gen hP (gen_full hP h)⟩

end FTNGapConvention
#print axioms FTNGapConvention.RH_iff_gap_any_convention
#print axioms FTNGapConvention.genLaplaceAt_part₁
