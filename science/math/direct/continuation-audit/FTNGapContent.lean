import FTNNarrowing

/-!
# What the PDE does and does not test

Nothing here proves RH.

Part A: the pointwise content of the gap's PDE. Existence of the integral gives
the whole gap by calculus alone; the PDE holds at every pair away from one
value of `t`; if RH is false the PDE still holds at every `t` but one.
Part B: the same PDE holds for the integral of ANY measurable function put in
place of the sway, wherever that integral exists at a smaller `t`. So the
written equation does not test the spins.
-/
namespace FTNGapContent
open Complex Set MeasureTheory Filter Topology
open FTNSwayPDE FTNExistenceGap FTNLaplaceGap FTNNarrowing

/-! ## Part A -/

/-- Existence alone gives the whole gap, with no use of RH or of zeta: one line
from `laplaceAt_of_exists_below`. -/
theorem gap_of_exists (h : ∀ t : ℝ, 0 < t → IntegralExists t) : FTNRangeGap.RangeGap := by
  intro t u ht _ _
  exact (FTNGapPDE.pde_iff t u).mpr
    (laplaceAt_of_exists_below (h (t / 2) (by linarith)) (by linarith) u)

/-- The power-syntax PDE at a pair, from existence at a smaller `t'`. -/
theorem pde_of_exists_below {t' t : ℝ} (h : IntegralExists t') (htt : t' < t) (u : ℝ) :
    FTNGapPDE.PDE t u :=
  (FTNGapPDE.pde_iff t u).mpr (laplaceAt_of_exists_below h htt u)

/-- The power-syntax PDE at a pair, from NON-existence at a larger `t'`
(Lean's value zero). -/
theorem pde_of_not_exists_above {t t' : ℝ} (htt : t < t') (h : ¬ IntegralExists t') (u : ℝ) :
    FTNGapPDE.PDE t u :=
  (FTNGapPDE.pde_iff t u).mpr (laplaceAt_of_not_exists_above htt h u)

/-- If RH is false, the power-syntax PDE of `FTNRangeGap.RangeGap` still holds at every
pair with positive `t` except on one single value `ta` of `t`. -/
theorem pde_all_but_one_t_of_not_RH (h : ¬ RiemannHypothesis) :
    ∃ ta : ℝ, 0 < ta ∧ N.τ * ta ≤ 1 / 2 ∧
      ∀ t u : ℝ, 0 < t → t ≠ ta → FTNGapPDE.PDE t u := by
  have hall : ¬ ∀ t : ℝ, 0 < t → IntegralExists t := fun hE => h (RH_of_integrable hE)
  obtain ⟨t₀, hx⟩ := not_forall.mp hall
  obtain ⟨ht₀, hnot⟩ := Classical.not_imp.mp hx
  obtain ⟨ta, hta0, htac, habove, hbelow⟩ :=
    exists_edge (c := 1 / 2) (fun _ ht => integralExists_of_half_lt ht) ht₀ hnot
  refine ⟨ta, hta0, htac, fun t u ht hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact pde_of_not_exists_above (t' := (t + ta) / 2) (by linarith)
      (hbelow _ (by linarith) (by linarith)) u
  · exact pde_of_exists_below (t' := (t + ta) / 2) (habove _ (by linarith)) (by linarith) u

/-! ## Part B: any function in place of the sway -/

/-- The same integral with an arbitrary `f` in place of the sway. -/
noncomputable def anyIntegral (f : ℝ → ℝ) (t u : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), ((f x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x))

/-- The same Laplace equation, for the first part of `anyIntegral f`. -/
def AnyLaplaceAt (f : ℝ → ℝ) (t u : ℝ) : Prop :=
  ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (anyIntegral f p.1 p.2).re) (t, u) ∧
    deriv (fun x => deriv (fun y => (anyIntegral f y u).re) x) t +
      deriv (fun y => deriv (fun z => (anyIntegral f t z).re) y) u = 0

/-- With the sway put back, it is literally the statement of `FTNLaplaceGap`. -/
theorem anyLaplaceAt_sway (t u : ℝ) : AnyLaplaceAt N.sway t u ↔ LaplaceAt t u := Iff.rfl

noncomputable def anyLaplace (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), (f x : ℂ) * cexp (-(z * x))

theorem anyIntegral_eq_laplace (f : ℝ → ℝ) (t u : ℝ) :
    anyIntegral f t u = anyLaplace f (point t u - 1 / 2) := by
  unfold anyIntegral anyLaplace
  congr 1
  funext x
  rw [point_eq]
  unfold N.ball
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

theorem aesm_any {f : ℝ → ℝ} (hf : Measurable f) (z : ℂ) :
    AEStronglyMeasurable (fun x : ℝ => (f x : ℂ) * cexp (-(z * x)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  ((Complex.measurable_ofReal.comp hf).mul
    (Complex.measurable_exp.comp
      (Complex.measurable_ofReal.const_mul z).neg)).aestronglyMeasurable

theorem norm_any (f : ℝ → ℝ) (z : ℂ) (x : ℝ) :
    ‖(f x : ℂ) * cexp (-(z * x))‖ = ‖f x * Real.exp (-(z.re * x))‖ := by
  have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp, hre,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Differentiation under the integral sign for an arbitrary measurable `f`. -/
theorem differentiableAt_anyLaplace {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ}
    (hI : Integrable (fun x : ℝ => f x * Real.exp (-(c * x)))
      (volume.restrict (Ioi (0 : ℝ))))
    {z₀ : ℂ} (hz₀ : c < z₀.re) :
    DifferentiableAt ℂ (anyLaplace f) z₀ := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (z₀.re - c) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hcδ : c + δ < z₀.re := by rw [hδ]; linarith
  have hs : {z : ℂ | c + δ < z.re} ∈ 𝓝 z₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hcδ
  have hF_int : Integrable (fun x : ℝ => (f x : ℂ) * cexp (-(z₀ * x)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine Integrable.mono' hI.norm (aesm_any hf z₀) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    rw [norm_any, norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have h1 : c * x ≤ z₀.re * x := mul_le_mul_of_nonneg_right (by linarith) hx0
    linarith
  have hF'_meas : AEStronglyMeasurable
      (fun x : ℝ => (f x : ℂ) * (-(x : ℂ) * cexp (-(z₀ * x))))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((Complex.measurable_ofReal.comp hf).mul
      (Complex.measurable_ofReal.neg.mul
        (Complex.measurable_exp.comp
          (Complex.measurable_ofReal.const_mul z₀).neg))).aestronglyMeasurable
  have hbound_int : Integrable
      (fun x : ℝ => 1 / δ * ‖f x * Real.exp (-(c * x))‖)
      (volume.restrict (Ioi (0 : ℝ))) :=
    hI.norm.const_mul (1 / δ)
  have h_bound : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ z ∈ {z : ℂ | c + δ < z.re},
        ‖(f x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))‖ ≤
          1 / δ * ‖f x * Real.exp (-(c * x))‖ := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun x hx z hz => ?_)
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    have hzr : c + δ < z.re := hz
    have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp
    have hL : ‖(f x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))‖ =
        ‖f x‖ * (x * Real.exp (-(z.re * x))) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Complex.norm_exp, hre, Real.norm_of_nonneg hx0]
    have hR : 1 / δ * ‖f x * Real.exp (-(c * x))‖ =
        ‖f x‖ * (1 / δ * Real.exp (-(c * x))) := by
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
        HasDerivAt (fun w : ℂ => (f x : ℂ) * cexp (-(w * x)))
          ((f x : ℂ) * (-(x : ℂ) * cexp (-(z * x)))) z := by
    refine Filter.Eventually.of_forall fun x z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -(w * (x : ℂ))) (-(x : ℂ)) z :=
      (hasDerivAt_mul_const (x : ℂ)).fun_neg
    have h2 := (h1.cexp).const_mul (f x : ℂ)
    convert h2 using 1
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (z : ℂ) (x : ℝ) => (f x : ℂ) * cexp (-(z * x)))
    (F' := fun (z : ℂ) (x : ℝ) => (f x : ℂ) * (-(x : ℂ) * cexp (-(z * x))))
    (x₀ := z₀) (s := {z : ℂ | c + δ < z.re})
    (bound := fun x : ℝ => 1 / δ * ‖f x * Real.exp (-(c * x))‖)
    hs (Filter.Eventually.of_forall fun z => aesm_any hf z)
    hF_int hF'_meas h_bound hbound_int h_diff
  exact key.2.differentiableAt

/-- Copy of `FTNLaplaceGap.laplaceAt_of_differentiableOn` with an arbitrary
two-variable quantity `P` in place of `part₁`. -/
theorem laplace_of_differentiableOn {P : ℝ → ℝ → ℝ} {K : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hK : DifferentiableOn ℂ K S) {t u : ℝ} (hmem : point t u ∈ S)
    (heq : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, u), P p.1 p.2 = (K (point p.1 p.2)).re) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => P p.1 p.2) (t, u) ∧
      deriv (fun x => deriv (fun y => P y u) x) t +
        deriv (fun y => deriv (fun z => P t z) y) u = 0 := by
  have hS' : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, u), point p.1 p.2 ∈ S :=
    contDiff_point.continuous.continuousAt.eventually (hS.mem_nhds hmem)
  obtain ⟨W, hW, hWo, hWmem⟩ := _root_.eventually_nhds_iff.mp (heq.and hS')
  have hKat : ∀ x y : ℝ, (x, y) ∈ W → DifferentiableAt ℂ K (point x y) :=
    fun x y hxy => hK.differentiableAt (hS.mem_nhds (hW (x, y) hxy).2)
  have hK'at : ∀ x y : ℝ, (x, y) ∈ W → DifferentiableAt ℂ (deriv K) (point x y) :=
    fun x y hxy => (hK.deriv hS).differentiableAt (hS.mem_nhds (hW (x, y) hxy).2)
  have hval : ∀ x y : ℝ, (x, y) ∈ W → P x y = (K (point x y)).re :=
    fun x y hxy => (hW (x, y) hxy).1
  have hfst : ∀ x : ℝ, (x, u) ∈ W → ∀ᶠ y in 𝓝 x, (y, u) ∈ W := fun x hx =>
    (Continuous.prodMk continuous_id continuous_const).continuousAt.eventually
      (hWo.mem_nhds hx)
  have hsnd : ∀ y : ℝ, (t, y) ∈ W → ∀ᶠ z in 𝓝 y, (t, z) ∈ W := fun y hy =>
    (Continuous.prodMk continuous_const continuous_id).continuousAt.eventually
      (hWo.mem_nhds hy)
  refine ⟨?_, ?_⟩
  · have hKc : ContDiffAt ℝ 2 K (point t u) :=
      ((hK.analyticAt (hS.mem_nhds hmem)).contDiffAt (n := 2)).restrict_scalars ℝ
    have hKp : ContDiffAt ℝ 2 (K ∘ fun p : ℝ × ℝ => point p.1 p.2) (t, u) :=
      ContDiffAt.comp (t, u) hKc contDiff_point.contDiffAt
    have hcomp : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (K (point p.1 p.2)).re) (t, u) :=
      hKp.continuousLinearMap_comp Complex.reCLM
    exact hcomp.congr_of_eventuallyEq heq
  · have hA1 : (fun x => deriv (fun y => P y u) x) =ᶠ[𝓝 t]
        fun x => N.τ * (deriv K (point x u)).re := by
      filter_upwards [hfst t hWmem] with x hx
      have he : (fun y => P y u) =ᶠ[𝓝 x] fun y => (K (point y u)).re := by
        filter_upwards [hfst x hx] with y hy
        exact hval y u hy
      rw [he.deriv_eq]
      exact (hasDerivAt_re_fst (hKat x u hx)).deriv
    have hA2 : (fun y => deriv (fun z => P t z) y) =ᶠ[𝓝 u]
        fun y => -(N.τ * (deriv K (point t y)).im) := by
      filter_upwards [hsnd u hWmem] with y hy
      have he : (fun z => P t z) =ᶠ[𝓝 y] fun z => (K (point t z)).re := by
        filter_upwards [hsnd y hy] with z hz
        exact hval t z hz
      rw [he.deriv_eq]
      exact (hasDerivAt_re_snd (hKat t y hy)).deriv
    have hD1 : deriv (fun x => deriv (fun y => P y u) x) t =
        N.τ * (N.τ * (deriv (deriv K) (point t u)).re) := by
      rw [hA1.deriv_eq]
      exact ((hasDerivAt_re_fst (hK'at t u hWmem)).const_mul N.τ).deriv
    have hD2 : deriv (fun y => deriv (fun z => P t z) y) u =
        -(N.τ * (N.τ * (deriv (deriv K) (point t u)).re)) := by
      rw [hA2.deriv_eq]
      exact (((hasDerivAt_im_snd (hK'at t u hWmem)).const_mul N.τ).neg).deriv
    rw [hD1, hD2]
    ring

/-- **The equation does not see the sway.** Put ANY measurable `f` in place of
the sway. If that integral exists at some `t'` smaller than `t`, it obeys the
same Laplace equation at `(t, u)`, for every `u`. -/
theorem anyLaplaceAt_of_exists_below {f : ℝ → ℝ} (hf : Measurable f) {t' t : ℝ}
    (h : IntegrableOn (fun x : ℝ => f x * Real.exp (-(N.τ * t' * x))) (Ioi 0))
    (htt : t' < t) (u : ℝ) : AnyLaplaceAt f t u := by
  have hD : DifferentiableOn ℂ (fun s : ℂ => anyLaplace f (s - 1 / 2))
      {s : ℂ | 1 / 2 + N.τ * t' < s.re} := by
    intro s hs
    have hs1 : 1 / 2 + N.τ * t' < s.re := hs
    have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    have hs' : N.τ * t' < (s - 1 / 2).re := by rw [e]; linarith
    have hL : DifferentiableAt ℂ (anyLaplace f) (s - 1 / 2) :=
      differentiableAt_anyLaplace hf h hs'
    have hsub : DifferentiableAt ℂ (fun s : ℂ => s - 1 / 2) s := differentiableAt_id.sub_const _
    exact (DifferentiableAt.comp (g := anyLaplace f) (f := fun s : ℂ => s - 1 / 2) s hL
      hsub).differentiableWithinAt
  refine laplace_of_differentiableOn (P := fun t u => (anyIntegral f t u).re)
    (isOpen_lt continuous_const Complex.continuous_re) hD (point_mem_of_lt htt u)
    (Filter.Eventually.of_forall fun p => ?_)
  show (anyIntegral f p.1 p.2).re = _
  rw [anyIntegral_eq_laplace]

/-- Example: the constant `1` in place of the sway. No spins, no primes. Its
integral exists for every positive `t`, and it obeys the same PDE at every pair
with positive `t`. -/
theorem anyLaplaceAt_const_one {t : ℝ} (ht : 0 < t) (u : ℝ) :
    AnyLaplaceAt (fun _ => (1 : ℝ)) t u := by
  have hb : 0 < N.τ * (t / 2) := mul_pos tau_pos (by linarith)
  have hI : IntegrableOn (fun x : ℝ => (1 : ℝ) * Real.exp (-(N.τ * (t / 2) * x))) (Ioi 0) := by
    have h0 := exp_neg_integrableOn_Ioi 0 hb
    refine h0.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp
  exact anyLaplaceAt_of_exists_below measurable_const hI (by linarith) u

end FTNGapContent
#print axioms FTNGapContent.gap_of_exists
#print axioms FTNGapContent.pde_all_but_one_t_of_not_RH
#print axioms FTNGapContent.anyLaplaceAt_sway
#print axioms FTNGapContent.anyLaplaceAt_of_exists_below
#print axioms FTNGapContent.anyLaplaceAt_const_one
