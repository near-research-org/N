import Energy

/-!
# The total of the error

`A t` is the error `E` (the product's power minus the time) added up over continuous time from 1
to `t`. The law: `|A t| ≤ C · t^(3/2)`. Proved here: that law gives the Riemann Hypothesis.
The step that trades the total for the rate is done across the jumps at the lifts, using the
right-hand rate. Standard axioms only.
-/

namespace N.BoomBust

open Complex Filter Topology MeasureTheory Asymptotics Set
open scoped Real

noncomputable section

lemma intervalIntegrable_E (a b : ℝ) : IntervalIntegrable E volume a b :=
  show IntervalIntegrable (fun t => Chebyshev.psi t - t) volume a b from
    (Chebyshev.psi_mono.intervalIntegrable).sub (continuous_id.intervalIntegrable a b)

/-- **The total of the error** from time 1 to time `t`. -/
def A (t : ℝ) : ℝ := ∫ x in (1 : ℝ)..t, E x

lemma continuous_A : Continuous A :=
  intervalIntegral.continuous_primitive intervalIntegrable_E 1

lemma A_one : A 1 = 0 := by simp [A]

lemma E_rightCont {t : ℝ} (ht : 0 ≤ t) : ContinuousWithinAt E (Ioi t) t := by
  have hψ : ContinuousWithinAt Chebyshev.psi (Ioi t) t := by
    have hev : Chebyshev.psi =ᶠ[𝓝[>] t] fun _ => Chebyshev.psi t := by
      filter_upwards [Ioo_mem_nhdsGT (Nat.lt_floor_add_one t)] with y hy
      rw [Chebyshev.psi_eq_psi_coe_floor y, Chebyshev.psi_eq_psi_coe_floor t]
      have : ⌊y⌋₊ = ⌊t⌋₊ :=
        (Nat.floor_eq_iff (ht.trans hy.1.le)).mpr ⟨(Nat.floor_le ht).trans hy.1.le, hy.2⟩
      rw [this]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  exact hψ.sub continuousWithinAt_id

lemma hasDerivWithinAt_A {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt A (E t) (Ioi t) t :=
  (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici t) (t := Ioi t)
    (intervalIntegrable_E 1 t)
    (measurable_E.stronglyMeasurable.stronglyMeasurableAtFilter) (E_rightCont ht)).mono
    Ioi_subset_Ici_self

lemma abs_A_le {t : ℝ} (ht : 1 ≤ t) : |A t| ≤ (Real.log 4 + 5) * t ^ 2 := by
  have hK : (0 : ℝ) ≤ Real.log 4 + 5 := by positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := t)
    (f := E) (C := (Real.log 4 + 5) * t) (fun x hx => by
      rw [uIoc_of_le ht] at hx
      rw [Real.norm_eq_abs]
      exact (abs_E_le hx.1.le).trans (mul_le_mul_of_nonneg_left hx.2 hK))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - 1)] at h
  refine h.trans ?_
  nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ t)]

/-- The rate of `t ↦ t^c` in real time. -/
lemma hasDerivAt_cpow (c : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun y : ℝ => (y : ℂ) ^ c) (c * (t : ℂ) ^ (c - 1)) t := by
  have h := ((hasDerivAt_id (t : ℂ)).cpow_const (c := c)
    (Complex.ofReal_mem_slitPlane.mpr ht)).comp_ofReal
  simpa using h

/-- **Trading the total for the rate, across the jumps.** For `Re s > 1`, the transform of the
error is `(s + 1)` times the transform of its total. -/
theorem M_eq_total {s : ℂ} (hs : 1 < s.re) :
    M s = (s + 1) * ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
  set c : ℂ := -(s + 1) with hc
  have hc1 : c - 1 = -(s + 2) := by rw [hc]; ring
  have hK : (0 : ℝ) ≤ Real.log 4 + 5 := by positivity
  -- the two pieces of the rate of G = A · t^c
  have I1 : IntegrableOn (fun t : ℝ => (E t : ℂ) * (t : ℂ) ^ c) (Ioi 1) := integrable_E_cpow₀ hs
  have I2 : IntegrableOn (fun t : ℝ => (A t : ℂ) * (c * (t : ℂ) ^ (c - 1))) (Ioi 1) := by
    have hint : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * ‖c‖ * t ^ (-s.re)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    refine hint.mono' ?_ ?_
    · exact ((Complex.measurable_ofReal.comp continuous_A.measurable).mul
        (measurable_const.mul (Complex.measurable_ofReal.pow_const _))).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans one_pos ht
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (c - 1).re = -s.re - 2 := by rw [hc1]; simp; ring
      rw [hre]
      calc |A t| * (‖c‖ * t ^ (-s.re - 2))
          ≤ (Real.log 4 + 5) * t ^ 2 * (‖c‖ * t ^ (-s.re - 2)) :=
            mul_le_mul_of_nonneg_right (abs_A_le ht.le) (by positivity)
        _ = (Real.log 4 + 5) * ‖c‖ * t ^ (-s.re) := by
            have : t ^ 2 * t ^ (-s.re - 2) = t ^ (-s.re) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add ht0]; congr 1; push_cast; ring
            calc (Real.log 4 + 5) * t ^ 2 * (‖c‖ * t ^ (-s.re - 2))
                = (Real.log 4 + 5) * ‖c‖ * (t ^ 2 * t ^ (-s.re - 2)) := by ring
              _ = _ := by rw [this]
  -- the fundamental theorem on [1, T], with right-hand rates
  have hFTC : ∀ T : ℝ, 1 ≤ T →
      ∫ t in (1 : ℝ)..T, ((E t : ℂ) * (t : ℂ) ^ c + (A t : ℂ) * (c * (t : ℂ) ^ (c - 1)))
        = (A T : ℂ) * (T : ℂ) ^ c := by
    intro T hT
    have hcont : ContinuousOn (fun y : ℝ => (A y : ℂ) * (y : ℂ) ^ c) (Icc 1 T) := by
      intro y hy
      have hy0 : (0 : ℝ) < y := lt_of_lt_of_le one_pos hy.1
      exact ((Complex.continuous_ofReal.comp continuous_A).continuousAt.mul
        (Complex.continuousAt_ofReal_cpow_const y c (Or.inr hy0.ne'))).continuousWithinAt
    have hderiv : ∀ y ∈ Ioo (1 : ℝ) T, HasDerivWithinAt (fun y : ℝ => (A y : ℂ) * (y : ℂ) ^ c)
        ((E y : ℂ) * (y : ℂ) ^ c + (A y : ℂ) * (c * (y : ℂ) ^ (c - 1))) (Ioi y) y := by
      intro y hy
      have hy0 : (0 : ℝ) < y := lt_trans one_pos hy.1
      exact ((hasDerivWithinAt_A hy0.le).ofReal_comp).mul (hasDerivAt_cpow c hy0).hasDerivWithinAt
    have hint : IntervalIntegrable (fun t : ℝ =>
        (E t : ℂ) * (t : ℂ) ^ c + (A t : ℂ) * (c * (t : ℂ) ^ (c - 1))) volume 1 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact (I1.mono_set Ioc_subset_Ioi_self).add (I2.mono_set Ioc_subset_Ioi_self)
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont hderiv hint
    rw [h, A_one]
    simp
  -- let T grow
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (1 : ℝ) (I1.add I2) tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => (A T : ℂ) * (T : ℂ) ^ c) atTop (𝓝 0) := by
    have hpow : Tendsto (fun T : ℝ => (Real.log 4 + 5) * T ^ (-(s.re - 1))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : (0 : ℝ) < s.re - 1)).const_mul
        (Real.log 4 + 5)
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hT0]
    have hre : c.re = -s.re - 1 := by rw [hc]; simp; ring
    rw [hre]
    calc |A T| * T ^ (-s.re - 1) ≤ (Real.log 4 + 5) * T ^ 2 * T ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (abs_A_le hT) (by positivity)
      _ = (Real.log 4 + 5) * T ^ (-(s.re - 1)) := by
          have : T ^ 2 * T ^ (-s.re - 1) = T ^ (-(s.re - 1)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hT0]; congr 1; push_cast; ring
          rw [mul_assoc, this]
  have hzero : ∫ t in Ioi (1 : ℝ), ((E t : ℂ) * (t : ℂ) ^ c + (A t : ℂ) * (c * (t : ℂ) ^ (c - 1))) = 0 := by
    refine tendsto_nhds_unique hlim1 (hlim2.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    exact (hFTC T hT).symm
  rw [integral_add I1 I2] at hzero
  have hM : M s = ∫ t in Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ c := rfl
  have hsplit : ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (c * (t : ℂ) ^ (c - 1))
      = c * ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hc1]; ring
  rw [hsplit, ← hM] at hzero
  have : M s = -(c * ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 2))) :=
    eq_neg_of_add_eq_zero_left hzero
  rw [this, hc]; ring


/-- **The law on the total.** The error added up from 1 to `t` stays within `C · t^(3/2)`. -/
def TotalLaw : Prop := ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t → |A t| ≤ C * t ^ (3 / 2 : ℝ)

/-- The total after time 1, as a function on the half-line. -/
def Fa (t : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t => (A t : ℂ)) t

/-- The transform of the total. -/
def M₂ (s : ℂ) : ℂ := (s + 1) * ∫ t in Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 2))

lemma M₂_eq_mellin (s : ℂ) : M₂ s = (s + 1) * mellin Fa (-(s + 1)) := by
  unfold M₂ mellin Fa
  congr 1
  have : ∀ t : ℝ, (t : ℂ) ^ (-(s + 1) - 1) • (Ioi (1 : ℝ)).indicator (fun t => (A t : ℂ)) t =
      (Ioi (1 : ℝ)).indicator (fun t => (A t : ℂ) * (t : ℂ) ^ (-(s + 2))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [indicator_of_mem ht, smul_eq_mul]; rw [show -(s + 1) - 1 = -(s + 2) by ring]; ring
    · simp [indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

/-- If the total grows no faster than `t^a`, its transform is analytic wherever `a < Re s + 1`. -/
theorem M₂_differentiableAt_of_isBigO {a : ℝ}
    (hA : (fun t : ℝ => A t) =O[atTop] (fun t : ℝ => t ^ a)) {s : ℂ} (ha : a < s.re + 1) :
    DifferentiableAt ℂ M₂ s := by
  have hloc : LocallyIntegrableOn Fa (Ioi 0) := by
    have h3 : LocallyIntegrable (fun t : ℝ => (A t : ℂ)) volume :=
      (Complex.continuous_ofReal.comp continuous_A).locallyIntegrable
    exact (h3.indicator measurableSet_Ioi).locallyIntegrableOn _
  have htop : Fa =O[atTop] (fun t : ℝ => t ^ (-(-a))) := by
    simp only [neg_neg]
    have hE : (fun t : ℝ => (A t : ℂ)) =O[atTop] (fun t : ℝ => t ^ a) := isBigO_ofReal_left.mpr hA
    refine hE.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [Fa, indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht)]
  have hbot : Fa =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 2))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simp [Fa, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from fun h => by simp at h; linarith [ht.2])]
  have hm := mellin_differentiableAt_of_isBigO_rpow (s := -(s + 1)) hloc htop
    (by simp; linarith) hbot (by simp; linarith)
  have : M₂ = fun z => (z + 1) * mellin Fa (-(z + 1)) := funext M₂_eq_mellin
  rw [this]
  have hinner : DifferentiableAt ℂ (fun z : ℂ => -(z + 1)) s := by fun_prop
  have hcomp : DifferentiableAt ℂ ((mellin Fa) ∘ (fun z : ℂ => -(z + 1))) s :=
    DifferentiableAt.comp (g := mellin Fa) s hm hinner
  exact (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z + 1) s).mul hcomp

/-- **The law on the total, as growth:** the total grows no faster than `t^(3/2 + δ)`, for every
`δ > 0`. -/
def TotalGrowth : Prop :=
  ∀ δ : ℝ, 0 < δ → (fun t : ℝ => A t) =O[atTop] (fun t : ℝ => t ^ (3 / 2 + δ))

theorem totalGrowth_of_totalLaw (hL : TotalLaw) : TotalGrowth := by
  obtain ⟨C, hC⟩ := hL
  intro δ hδ
  refine IsBigO.of_bound |C| ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have ht0 : (0 : ℝ) ≤ t := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
  calc |A t| ≤ C * t ^ (3 / 2 : ℝ) := hC t ht
    _ ≤ |C| * t ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg ht0 _)
    _ ≤ |C| * t ^ (3 / 2 + δ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht (by linarith)) (abs_nonneg C)

theorem M₂_differentiableAt (hL : TotalGrowth) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ M₂ s :=
  M₂_differentiableAt_of_isBigO (hL ((s.re - 1 / 2) / 2) (by linarith)) (by linarith)

/-- The same as `Φ`, built from the total. -/
def Φ₂ (s : ℂ) : ℂ := s + s * (s - 1) * M₂ s

/-- **The law on the total ⇒ ζ has no zero with real part above 1/2.** -/
theorem zeroFree_of_total (hL : TotalGrowth) : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  set H : Set ℂ := {s | 1 / 2 < s.re}
  have hHo : IsOpen H := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hΦ : ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Φ₂ s := by
    have hdiff : DifferentiableOn ℂ Φ₂ H := fun s hs =>
      (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (M₂_differentiableAt hL hs))).differentiableWithinAt
    exact fun s hs => hdiff.analyticAt (hHo.mem_nhds hs)
  refine zeroFree_of_identity hΦ ?_
  set B : ℂ → ℂ := fun s => Zf s * Φ₂ s + (s - 1) * deriv Zf s - Zf s
  have hBan : AnalyticOnNhd ℂ B H := by
    intro s hs
    have hZ : AnalyticAt ℂ Zf s := differentiable_Zf.analyticAt s
    have hZ' : AnalyticAt ℂ (deriv Zf) s := hZ.deriv
    exact ((hZ.mul (hΦ s hs)).add ((analyticAt_id.sub analyticAt_const).mul hZ')).sub hZ
  have hconv : Convex ℝ H := convex_halfSpace_re_gt (1 / 2)
  have hev : B =ᶠ[𝓝 2] 0 := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
      (show (2 : ℂ) ∈ Complex.re ⁻¹' Set.Ioi 1 by simp)] with s hs
    have hMM : M₂ s = M s := (M_eq_total hs).symm
    have hΦeq : Φ₂ s = Φ s := by unfold Φ₂ Φ; rw [hMM]
    show Zf s * Φ₂ s + (s - 1) * deriv Zf s - Zf s = 0
    rw [hΦeq]
    exact identity_right₀ hs
  intro s hs
  exact hBan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected
    (show (2 : ℂ) ∈ H by simp [H]; norm_num) hev hs

/-- **The law on the total ⇒ the Riemann Hypothesis.** -/
theorem RH_of_totalGrowth (hL : TotalGrowth) : RiemannHypothesis :=
  RH_of_zeroFree (zeroFree_of_total hL)

theorem RH_of_total (hL : TotalLaw) : RiemannHypothesis :=
  RH_of_totalGrowth (totalGrowth_of_totalLaw hL)

end
end N.BoomBust

#print axioms N.BoomBust.M_eq_total
#print axioms N.BoomBust.RH_of_total
#print axioms N.BoomBust.RH_of_totalGrowth
