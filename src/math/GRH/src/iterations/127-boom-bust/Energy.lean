import Final

/-! **127: the equal split (Pedro's notes: "each zero's wave carries energy growing like x^(2β), and RH
says 2β = 1, the same growth as the steady count x").** The energy form of the boom-and-bust law: the
busts' energy, weighted by the level, grows no faster than the level itself,
  ∫_1^∞ E(t)² t^{−2σ−1} dt < ∞ for every σ > 1/2.
This is weaker to assume than the pointwise law (it allows rare large busts). It already forces every
zero onto the line: the births' ledger is unconditional (`LSeries_split₀`, Chebyshev's bound), and the
energy makes the booms-and-busts transform analytic on Re s > 1/2 (`M_differentiableAt_energy`, by
Cauchy–Schwarz, here as 2ab ≤ a² + b²). -/

namespace N.BoomBust

open Complex Filter Topology MeasureTheory Asymptotics Set
open scoped Real

noncomputable section

/-- **The equal split:** the busts' energy grows no faster than the level. -/
def EnergyLaw : Prop :=
  ∀ σ : ℝ, 1 / 2 < σ → IntegrableOn (fun t : ℝ => E t ^ 2 * t ^ (-2 * σ - 1)) (Ioi 1)

lemma abs_E_le {t : ℝ} (ht : 1 ≤ t) : |E t| ≤ (Real.log 4 + 5) * t := by
  have h1 := Chebyshev.psi_le_const_mul_self (by linarith : (0 : ℝ) ≤ t)
  have h0 := Chebyshev.psi_nonneg t
  unfold E; rw [abs_le]; constructor <;> nlinarith

lemma integrable_E_cpow₀ {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hint : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * t ^ (-s.re)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp measurable_E).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    calc |E t| * t ^ (-s.re - 1) ≤ (Real.log 4 + 5) * t * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (abs_E_le ht.le) (by positivity)
      _ = (Real.log 4 + 5) * t ^ (-s.re) := by
          rw [mul_assoc, show t * t ^ (-s.re - 1) = t ^ (1 + (-s.re - 1)) by
            rw [Real.rpow_add ht0, Real.rpow_one]]
          ring_nf

/-- **The births' ledger, unconditionally** (Chebyshev's bound replaces the law). -/
theorem LSeries_split₀ {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = s / (s - 1) + s * M s := by
  -- partial sums are O(n)
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound (Real.log 4 + 4) (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hsum : ∑ k ∈ Finset.Icc 1 n, ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ = Chebyshev.psi n := by
      have := sum_vonMangoldt_eq_psi (n : ℝ)
      rw [Nat.floor_natCast] at this
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact_mod_cast this
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hsum, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (Chebyshev.psi_nonneg _),
      abs_of_nonneg hn0]
    exact Chebyshev.psi_le_const_mul_self hn0
  rw [LSeries_eq_mul_integral' _ zero_le_one (by linarith) (by simpa using hO)]
  congr 1
  -- split the integrand: ψ(t) = t + E(t)
  have hsplit : ∀ t ∈ Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
      (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) + (E t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos ht).ne'
    rw [sum_vonMangoldt_eq_psi, show (Chebyshev.psi t : ℂ) = (t : ℂ) + (E t : ℂ) by simp [E], add_mul]
    congr 1
    rw [show -s = 1 + (-(s + 1)) by ring, cpow_add _ _ ht0, cpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  rw [integral_add hi1 (integrable_E_cpow₀ hs), integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  simp only [Complex.ofReal_one, one_cpow]
  unfold M
  field_simp
  ring


#print axioms LSeries_split₀

lemma sq_rpow {t : ℝ} (ht : 0 ≤ t) (a : ℝ) : (t ^ a) ^ 2 = t ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num; ring_nf

/-- 2ab ≤ a² + b² for the weighted busts. -/
lemma amgm_E {t a b : ℝ} (ht : 0 < t) (c : ℝ) :
    |E t| * c * t ^ (-a - b - 1) ≤ (E t ^ 2 * t ^ (-2 * a - 1) + c ^ 2 * t ^ (-2 * b - 1)) / 2 := by
  have hA : |E t| * t ^ (-a - 1 / 2) * (c * t ^ (-b - 1 / 2)) = |E t| * c * t ^ (-a - b - 1) := by
    rw [show |E t| * t ^ (-a - 1 / 2) * (c * t ^ (-b - 1 / 2)) = |E t| * c * (t ^ (-a - 1 / 2) * t ^ (-b - 1 / 2)) by ring,
      ← Real.rpow_add ht]; ring_nf
  have h1 : (|E t| * t ^ (-a - 1 / 2)) ^ 2 = E t ^ 2 * t ^ (-2 * a - 1) := by
    rw [mul_pow, sq_abs, sq_rpow ht.le]; ring_nf
  have h2 : (c * t ^ (-b - 1 / 2)) ^ 2 = c ^ 2 * t ^ (-2 * b - 1) := by
    rw [mul_pow, sq_rpow ht.le]; ring_nf
  rw [← hA, ← h1, ← h2]
  nlinarith [two_mul_le_add_sq (|E t| * t ^ (-a - 1 / 2)) (c * t ^ (-b - 1 / 2))]

/-- **Under the equal split, the booms-and-busts transform is analytic on Re s > 1/2.** -/
theorem M_differentiableAt_energy (hEn : EnergyLaw) {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ M s := by
  set δ := (s.re - 1 / 2) / 4 with hδ
  have hδ0 : 0 < δ := by simp only [hδ]; linarith
  set σ₀ := s.re - δ
  set σ' := σ₀ - δ
  have hσ' : 1 / 2 < σ' := by simp only [σ', σ₀, hδ]; linarith
  have hE2 := hEn σ' hσ'
  set μ := volume.restrict (Ioi (1 : ℝ))
  set F : ℂ → ℝ → ℂ := fun z t => (E t : ℂ) * (t : ℂ) ^ (-(z + 1))
  set F' : ℂ → ℝ → ℂ := fun z t => (E t : ℂ) * ((t : ℂ) ^ (-(z + 1)) * Complex.log t * (-1))
  -- logs are tame
  set ε := δ / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  have hlog : IntegrableOn (fun t : ℝ => (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) (Ioi 1) := by
    have : (fun t : ℝ => (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) =ᶠ[ae (volume.restrict (Ioi 1))]
        fun t => (1 / ε ^ 2) * t ^ (-δ - 1) := by
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht0 : 0 < t := lt_trans one_pos ht
      have e1 : (t ^ ε / ε) ^ 2 = t ^ δ / ε ^ 2 := by
        rw [div_pow, sq_rpow ht0.le]; congr 2; simp only [ε]; ring
      have e2 : σ₀ - σ' = δ := by simp only [σ']; ring
      show (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1) = 1 / ε ^ 2 * t ^ (-δ - 1)
      rw [e1, e2, div_mul_eq_mul_div, ← Real.rpow_add ht0, show δ + (-2 * δ - 1) = -δ - 1 by ring]
      ring
    exact (IntegrableOn.congr_fun_ae ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _)
      this.symm)
  have hbound_int : Integrable (fun t : ℝ => (E t ^ 2 * t ^ (-2 * σ' - 1) +
      (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2) μ :=
    (hE2.add hlog).div_const 2
  have hmeasF : ∀ z, AEStronglyMeasurable (F z) μ := fun z =>
    ((Complex.measurable_ofReal.comp measurable_E).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  have hFint : Integrable (F s) μ := by
    have hint2 : IntegrableOn (fun t : ℝ => (E t ^ 2 * t ^ (-2 * σ' - 1) +
        1 ^ 2 * t ^ (-2 * (s.re - σ') - 1)) / 2) (Ioi 1) :=
      (hE2.add (by simpa using (integrableOn_Ioi_rpow_of_lt (by simp only [σ', σ₀]; linarith) one_pos))).div_const 2
    refine hint2.mono' (hmeasF s) ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have ht0 : 0 < t := lt_trans one_pos ht
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht0]
    have := amgm_E ht0 (a := σ') (b := s.re - σ') 1
    have hre : (-(s + 1)).re = -σ' - (s.re - σ') - 1 := by simp; ring
    rw [hre]; simpa using this
  have hderiv : ∀ t : ℝ, 1 < t → ∀ z ∈ Metric.ball s δ, HasDerivAt (F · t) (F' z t) z := by
    intro t ht z _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos ht).ne'
    have h := (((hasDerivAt_id z).add_const 1).neg).const_cpow (c := (t : ℂ)) (Or.inl ht0)
    simp only [F, F']
    exact (h.const_mul (E t : ℂ)).congr_deriv (by simp)
  have hbound : ∀ t : ℝ, 1 < t → ∀ z ∈ Metric.ball s δ, ‖F' z t‖ ≤
      (E t ^ 2 * t ^ (-2 * σ' - 1) + (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2 := by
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
    have hstep : |E t| * (t ^ (-z.re - 1) * Real.log t) ≤ |E t| * (t ^ ε / ε) * t ^ (-σ' - (σ₀ - σ') - 1) := by
      rw [show -σ' - (σ₀ - σ') - 1 = -σ₀ - 1 by ring]
      have : t ^ (-z.re - 1) * Real.log t ≤ t ^ (-σ₀ - 1) * (t ^ ε / ε) :=
        mul_le_mul hmono hlogle hlogt (by positivity)
      nlinarith [abs_nonneg (E t)]
    exact hstep.trans (amgm_E ht0 (a := σ') (b := σ₀ - σ') (t ^ ε / ε))
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := F')
    (x₀ := s) (bound := fun t => (E t ^ 2 * t ^ (-2 * σ' - 1) + (t ^ ε / ε) ^ 2 * t ^ (-2 * (σ₀ - σ') - 1)) / 2)
    (Metric.ball_mem_nhds s hδ0) (Eventually.of_forall hmeasF) hFint
    ((Complex.measurable_ofReal.comp measurable_E).mul (((Complex.measurable_ofReal.pow_const _).mul
      (Complex.measurable_ofReal.clog)).mul_const _)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbound)) hbound_int
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hderiv))
  exact hres.2.differentiableAt

#print axioms M_differentiableAt_energy

/-- The identity on Re s > 1, unconditionally. -/
lemma identity_right₀ {s : ℂ} (hs : 1 < s.re) :
    Zf s * Φ s + (s - 1) * deriv Zf s - Zf s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hL1 := LSeries_split₀ hs
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hL1
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd : deriv riemannZeta s = -(riemannZeta s * (s / (s - 1) + s * M s)) := by
    field_simp at hL1 ⊢; linear_combination -hL1
  rw [Zf_eq hs1, deriv_Zf hs1, hd, Φ]
  field_simp
  ring

/-- **The equal split ⇒ ζ has no zero with real part above 1/2.** -/
theorem zeroFree_of_energy (hEn : EnergyLaw) : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  set H : Set ℂ := {s | 1 / 2 < s.re}
  have hHo : IsOpen H := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hΦ : ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Φ s := by
    have hdiff : DifferentiableOn ℂ Φ H := fun s hs =>
      (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (M_differentiableAt_energy hEn hs))).differentiableWithinAt
    exact fun s hs => hdiff.analyticAt (hHo.mem_nhds hs)
  refine zeroFree_of_identity hΦ ?_
  -- extend the identity from Re s > 1 to Re s > 1/2
  set A : ℂ → ℂ := fun s => Zf s * Φ s + (s - 1) * deriv Zf s - Zf s
  have hAan : AnalyticOnNhd ℂ A H := by
    intro s hs
    have hZ : AnalyticAt ℂ Zf s := differentiable_Zf.analyticAt s
    have hZ' : AnalyticAt ℂ (deriv Zf) s := hZ.deriv
    exact ((hZ.mul (hΦ s hs)).add ((analyticAt_id.sub analyticAt_const).mul hZ')).sub hZ
  have hconv : Convex ℝ H := convex_halfSpace_re_gt (1 / 2)
  have hev : A =ᶠ[𝓝 2] 0 := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
      (show (2 : ℂ) ∈ Complex.re ⁻¹' Set.Ioi 1 by simp)] with s hs
    exact identity_right₀ hs
  intro s hs
  exact hAan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected
    (show (2 : ℂ) ∈ H by simp [H]; norm_num) hev hs

/-- **The equal split ⇒ every non-trivial zero is its own mirror.** -/
theorem RH_of_energy (hEn : EnergyLaw) : RiemannHypothesis := RH_of_zeroFree (zeroFree_of_energy hEn)

#print axioms RH_of_energy

end
end N.BoomBust
