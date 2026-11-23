import FTN
import RHBridge

/-! The energy leg, extracted unchanged from 093/RH: the walk's energy on the log clock gives RH.
With it the open goal is FTN's own continuous law `N.WalkLaw`. No new axioms. -/

open Complex ArithmeticFunction Filter Topology Asymptotics MeasureTheory Set

namespace N.BoomBust
theorem sq_rpow {t : ℝ} (ht : 0 ≤ t) (a : ℝ) : (t ^ a) ^ 2 = t ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; push_cast; ring
end N.BoomBust

namespace LowerLeg

noncomputable def Mr (t : ℝ) : ℝ := ((∑ k ∈ Finset.Icc 1 ⌊t⌋₊, moebius k : ℤ) : ℝ)

lemma Mf_eq_Mr (t : ℝ) : Mf t = (Mr t : ℂ) := by simp [Mf, Mr]

lemma measurable_Mr : Measurable Mr :=
  (measurable_from_nat (f := fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, moebius k : ℤ) : ℝ))).comp
    Nat.measurable_floor

lemma abs_Mr_le {t : ℝ} (ht : 1 ≤ t) : |Mr t| ≤ 1 * t ^ (1 : ℝ) := by
  rw [Real.rpow_one, one_mul]
  have h1 : |∑ k ∈ Finset.Icc 1 ⌊t⌋₊, moebius k| ≤ (⌊t⌋₊ : ℤ) := by
    calc |∑ k ∈ Finset.Icc 1 ⌊t⌋₊, moebius k|
        ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, |moebius k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℤ) := Finset.sum_le_sum fun k _ => abs_moebius_le_one
      _ = ⌊t⌋₊ := by simp
  have h2 : |Mr t| ≤ (⌊t⌋₊ : ℝ) := by unfold Mr; exact_mod_cast h1
  exact h2.trans (Nat.floor_le (by linarith))

/-- 2ab ≤ a² + b², weighted. -/
lemma amgm_sq {x t a b : ℝ} (ht : 0 < t) (c : ℝ) :
    |x| * c * t ^ (-a - b - 1) ≤ (x ^ 2 * t ^ (-2 * a - 1) + c ^ 2 * t ^ (-2 * b - 1)) / 2 := by
  have hA : |x| * t ^ (-a - 1 / 2) * (c * t ^ (-b - 1 / 2)) = |x| * c * t ^ (-a - b - 1) := by
    rw [show |x| * t ^ (-a - 1 / 2) * (c * t ^ (-b - 1 / 2)) = |x| * c * (t ^ (-a - 1 / 2) * t ^ (-b - 1 / 2)) by ring,
      ← Real.rpow_add ht]; ring_nf
  have h1 : (|x| * t ^ (-a - 1 / 2)) ^ 2 = x ^ 2 * t ^ (-2 * a - 1) := by
    rw [mul_pow, sq_abs, N.BoomBust.sq_rpow ht.le]; ring_nf
  have h2 : (c * t ^ (-b - 1 / 2)) ^ 2 = c ^ 2 * t ^ (-2 * b - 1) := by
    rw [mul_pow, N.BoomBust.sq_rpow ht.le]; ring_nf
  rw [← hA, ← h1, ← h2]
  nlinarith [two_mul_le_add_sq (|x| * t ^ (-a - 1 / 2)) (c * t ^ (-b - 1 / 2))]


/-- **Changing clocks.** An energy counted in t at level 1/2 + ε is the same energy counted on the
log clock u = log t, once the signal is divided by the root e^(u/2), against the decay e^(−εu). -/
theorem energy_clock_change (W : ℝ → ℝ) (ε : ℝ) :
    IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * (1 / 2 + ε) - 1)) (Ioi 1) ↔
      IntegrableOn (fun u : ℝ => (W (Real.exp u) / Real.exp (u / 2)) ^ 2 * Real.exp (-2 * ε * u)) (Ioi 0) := by
  have himg : Real.exp '' Ioi (0 : ℝ) = Ioi 1 := by rw [Real.image_exp_Ioi, Real.exp_zero]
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

/-- A bound |W(t)| ≤ C·t^θ gives finite energy at every level σ > θ. -/
theorem energy_of_bound {W : ℝ → ℝ} (hW : Measurable W) {C θ σ : ℝ}
    (hC : ∀ t : ℝ, 1 ≤ t → |W t| ≤ C * t ^ θ) (hθ : θ < σ) :
    IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => C ^ 2 * t ^ (2 * θ - 2 * σ - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine hint.mono' ?_ ?_
  · exact ((hW.pow_const 2).mul (measurable_id.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    have hE : W t ^ 2 ≤ (C * t ^ θ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hC t ht.le) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc W t ^ 2 * t ^ (-2 * σ - 1) ≤ (C * t ^ θ) ^ 2 * t ^ (-2 * σ - 1) :=
          mul_le_mul_of_nonneg_right hE (by positivity)
      _ = C ^ 2 * t ^ (2 * θ - 2 * σ - 1) := by
          rw [mul_pow, N.BoomBust.sq_rpow ht0.le, mul_assoc, ← Real.rpow_add ht0]; ring_nf

/-- **Energy makes the transform holomorphic.** For a real signal W with finite energy at every level
σ > 1/2, the transform `∫_1^∞ W(t) t^(−z−1) dt` is differentiable at every s with Re s > 1/2.
(127 `M_differentiableAt_energy`, for any signal.) -/
theorem transform_differentiableAt_of_energy {W : ℝ → ℝ} (hW : Measurable W)
    (hEn : ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun t : ℝ => W t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ t in Ioi (1 : ℝ), (W t : ℂ) * (t : ℂ) ^ (-(z + 1))) s := by
  set δ := (s.re - 1 / 2) / 4 with hδ
  have hδ0 : 0 < δ := by simp only [hδ]; linarith
  set σ₀ := s.re - δ
  set σ' := σ₀ - δ
  have hσ' : 1 / 2 < σ' := by simp only [σ', σ₀, hδ]; linarith
  have hE2 := hEn σ' hσ'
  set μ := volume.restrict (Ioi (1 : ℝ))
  set F : ℂ → ℝ → ℂ := fun z t => (W t : ℂ) * (t : ℂ) ^ (-(z + 1))
  set F' : ℂ → ℝ → ℂ := fun z t => (W t : ℂ) * ((t : ℂ) ^ (-(z + 1)) * Complex.log t * (-1))
  -- logs are tame
  set ε := δ / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hlog : IntegrableOn (fun t : ℝ => (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) (Ioi 1) := by
    have : (fun t : ℝ => (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) =ᶠ[ae (volume.restrict (Ioi 1))]
        fun t => (1 / ε ^ 2) * t ^ (-δ - 1) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans one_pos ht
      have e1 : (t ^ ε / ε) ^ 2 = t ^ δ / ε ^ 2 := by
        rw [div_pow, N.BoomBust.sq_rpow ht0.le]; congr 2; simp only [ε]; ring
      have e2 : σ₀ - σ' = δ := by simp only [σ']; ring
      show (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1) = 1 / ε ^ 2 * t ^ (-δ - 1)
      rw [e1, e2, div_mul_eq_mul_div, ← Real.rpow_add ht0, show δ + (-2 * δ - 1) = -δ - 1 by ring]
      ring
    exact (IntegrableOn.congr_fun_ae ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _)
      this.symm)
  have hbound_int : Integrable (fun t : ℝ => (W t ^ 2 * t ^ (-2 * σ' - 1) +
      (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2) μ :=
    (hE2.add hlog).div_const 2
  have hmeasF : ∀ z, AEStronglyMeasurable (F z) μ := fun z =>
    ((Complex.measurable_ofReal.comp hW).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  have hFint : Integrable (F s) μ := by
    have hint2 : IntegrableOn (fun t : ℝ => (W t ^ 2 * t ^ (-2 * σ' - 1) +
        1 ^ 2 * t ^ (-2 * (s.re - σ') - 1)) / 2) (Ioi 1) :=
      (hE2.add (by simpa using (integrableOn_Ioi_rpow_of_lt (by simp only [σ', σ₀]; linarith) one_pos))).div_const 2
    refine hint2.mono' (hmeasF s) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := lt_trans one_pos ht
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht0]
    have := amgm_sq (x := W t) ht0 (a := σ') (b := s.re - σ') 1
    have hre : (-(s + 1)).re = -σ' - (s.re - σ') - 1 := by simp; ring
    rw [hre]; simpa using this
  have hderiv : ∀ t : ℝ, 1 < t → ∀ z ∈ Metric.ball s δ, HasDerivAt (F · t) (F' z t) z := by
    intro t ht z _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos ht).ne'
    have h := (((hasDerivAt_id z).add_const 1).neg).const_cpow (c := (t : ℂ)) (Or.inl ht0)
    simp only [F, F']
    exact (h.const_mul (W t : ℂ)).congr_deriv (by simp)
  have hbound : ∀ t : ℝ, 1 < t → ∀ z ∈ Metric.ball s δ, ‖F' z t‖ ≤
      (W t ^ 2 * t ^ (-2 * σ' - 1) + (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2 := by
    intro t ht z hz
    have ht0 : 0 < t := lt_trans one_pos ht
    have hzre : σ₀ ≤ z.re := by
      have := Complex.abs_re_le_norm (z - s)
      rw [Metric.mem_ball, dist_eq_norm] at hz
      simp only [Complex.sub_re] at this; simp only [σ₀]
      linarith [(abs_le.mp (this.trans hz.le)).1]
    have hlogt : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlogle : Real.log t ≤ t ^ ε / ε := Real.log_le_rpow_div ht0.le hε
    simp only [F']
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht0,
      norm_neg, norm_one, mul_one, ← Complex.ofReal_log ht0.le, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hlogt]
    have hre : (-(z + 1)).re = -z.re - 1 := by simp; ring
    rw [hre]
    have hmono : t ^ (-z.re - 1) ≤ t ^ (-σ₀ - 1) := Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)
    have hstep : |W t| * (t ^ (-z.re - 1) * Real.log t) ≤ |W t| * (t ^ ε / ε) * t ^ (-σ' - (σ₀ - σ') - 1) := by
      rw [show -σ' - (σ₀ - σ') - 1 = -σ₀ - 1 by ring]
      have : t ^ (-z.re - 1) * Real.log t ≤ t ^ (-σ₀ - 1) * (t ^ ε / ε) :=
        mul_le_mul hmono hlogle hlogt (by positivity)
      nlinarith [abs_nonneg (W t)]
    exact hstep.trans (amgm_sq (x := W t) ht0 (a := σ') (b := σ₀ - σ') (t ^ ε / ε))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := s) (bound := fun t => (W t ^ 2 * t ^ (-2 * σ' - 1) + (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2)
    (Metric.ball_mem_nhds s hδ0) (Eventually.of_forall hmeasF) hFint
    ((Complex.measurable_ofReal.comp hW).mul (((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.clog)).mul_const _)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound)) hbound_int
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hderiv))
  exact hres.2.differentiableAt


lemma mellin_Mf (s : ℂ) :
    mellin Mf (-s) = ∫ t in Ioi (1 : ℝ), (Mr t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ici (1:ℝ)) measurableSet_Ioi
    (fun t (ht : 1 ≤ t) => (show (0:ℝ) < t by linarith)), integral_Ici_eq_integral_Ioi]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm, Mf_eq_Mr]
    congr 2
    ring
  · intro t ht
    have : t < 1 := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ici, not_le] at ht
      exact ht.2
    simp [Mf_eq_zero_of_lt_one this]

lemma Fm_differentiableAt_energy
    (hEn : ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun t : ℝ => Mr t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1))
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ Fm s := by
  have : Fm = fun z : ℂ => z * ∫ t in Ioi (1 : ℝ), (Mr t : ℂ) * (t : ℂ) ^ (-(z + 1)) :=
    funext fun z => by rw [Fm, mellin_Mf]
  rw [this]
  exact differentiableAt_id.mul (transform_differentiableAt_of_energy measurable_Mr hEn hs)

/-- No zeros of ζ where the continuation is holomorphic (steps 2–3 above, for any premise). -/
theorem zeta_ne_zero_of_Fm_differentiable {σ : ℝ} (hσ1 : σ < 1)
    (hF : ∀ z : ℂ, σ < z.re → DifferentiableAt ℂ Fm z)
    {s : ℂ} (hs : σ < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  set U := {s : ℂ | σ < s.re} \ {1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hdiff : DifferentiableOn ℂ (fun z => riemannZeta z * Fm z) U := by
    intro z hz
    exact ((differentiableAt_riemannZeta hz.2).mul (hF z hz.1)).differentiableWithinAt
  have hana : AnalyticOnNhd ℂ (fun z => riemannZeta z * Fm z) U := hdiff.analyticOnNhd hUo
  have h2U : (2 : ℂ) ∈ U := ⟨by simp; linarith, by norm_num⟩
  have hev : (fun z => riemannZeta z * Fm z) =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with z hz
    exact zeta_mul_Fm_eq_one hz
  have heq := hana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (isPreconnected_halfPlane_diff_one hσ1) h2U hev (show s ∈ U from ⟨hs, hs1⟩)
  intro hz
  simp [hz] at heq

/-- **The energy leg:** the walk's energy at every level σ > 1/2 gives the Riemann Hypothesis. -/
theorem riemannHypothesis_of_walk_energy
    (hEn : ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun t : ℝ => Mr t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1)) :
    RiemannHypothesis :=
  riemannHypothesis_of_no_zeros_right fun _ hs hs1 =>
    zeta_ne_zero_of_Fm_differentiable (σ := 1 / 2) (by norm_num)
      (fun _ hz => Fm_differentiableAt_energy hEn hz) hs hs1

end LowerLeg

namespace N

theorem walk_eq_Mr (t : ℝ) : (walk ⌊t⌋₊ : ℝ) = LowerLeg.Mr t := by rw [walk_eq_moebius]; rfl

/-- Changing clocks, for the walk. -/
theorem walkEnergy_iff_swayAt (ε : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => LowerLeg.Mr t ^ 2 * t ^ (-2 * (1 / 2 + ε) - 1)) (Set.Ioi 1)
      ↔ SwayAt ε := by
  rw [LowerLeg.energy_clock_change]; unfold SwayAt sway; simp only [walk_eq_Mr]

/-- **The part that is proved.** Against any decay faster than the root, ε > 1/2, the sway's energy
is finite: the walk is at most t. -/
theorem swayAt_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) : SwayAt ε :=
  (walkEnergy_iff_swayAt ε).mp
    (LowerLeg.energy_of_bound LowerLeg.measurable_Mr (fun _ ht => LowerLeg.abs_Mr_le ht) (by linarith))

/-- The law on the spins gives the Riemann Hypothesis. -/
theorem RH_of_walkLaw (h : WalkLaw) : RiemannHypothesis :=
  LowerLeg.riemannHypothesis_of_walk_energy fun σ hσ => by
    have := (walkEnergy_iff_swayAt (σ - 1 / 2)).mpr (h _ (by linarith))
    rwa [show (1 : ℝ) / 2 + (σ - 1 / 2) = σ by ring] at this

end N

#print axioms N.RH_of_walkLaw
#print axioms N.swayAt_of_half_lt
