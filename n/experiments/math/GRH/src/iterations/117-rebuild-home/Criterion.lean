import Approx
import RHStrip

/-! **117, stages 3–4: rebuilding home from the births' ticks implies RH (Nyman–Beurling, the
direction Nyman proved).**

`energy K c = ∫₀^∞ g(x)² dx` with g = home − Σ c_k·tick_k. `RebuildsHome`: the energy can be made
arbitrarily small. Then `RH_of_rebuildsHome : RebuildsHome → RiemannHypothesis`.

Stage 3 bounds the transform by the energy: |M(s)|² ≤ 2·E·(1/(2σ−1) + 1/|s−1|²) for ½ < σ < 1.
Stage 4: at a zero ρ with ½ < Re ρ < 1, M(ρ) = 1/ρ (stage 2), so E ≥ |1/ρ|²/(2C) > 0 for every
choice of weights: home cannot be rebuilt. Zeros left of ½ mirror to the right. -/

namespace N.RebuildHome

open MeasureTheory Set Complex

noncomputable section

/-- The energy of the rebuilt home's error. -/
def energy (K : Finset ℕ) (c : ℕ → ℝ) : ℝ := ∫ x in Ioi (0 : ℝ), (g K c x) ^ 2

/-- **Home can be rebuilt** from the births' ticks to any energy. -/
def RebuildsHome : Prop :=
  ∀ ε > 0, ∃ (K : Finset ℕ) (c : ℕ → ℝ), (∀ k ∈ K, 1 ≤ k) ∧ energy K c < ε

/-! ### Elementary facts about g -/

lemma g_measurable (K : Finset ℕ) (c : ℕ → ℝ) : Measurable (g K c) := by
  unfold g
  refine (Measurable.ite measurableSet_Iic measurable_const measurable_const).sub ?_
  exact Finset.measurable_sum K fun k _ => measurable_const.mul
    (measurable_fract.comp (measurable_const.div (measurable_const.mul measurable_id)))

/-- A uniform bound on g. -/
lemma g_bound (K : Finset ℕ) (c : ℕ → ℝ) (x : ℝ) : |g K c x| ≤ 1 + ∑ k ∈ K, |c k| := by
  unfold g
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · split_ifs <;> simp
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (1 / ((k : ℝ) * x)))]
    exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le

/-- The coefficient of the tail. -/
def A (K : Finset ℕ) (c : ℕ → ℝ) : ℝ := ∑ k ∈ K, c k / k

/-- **Beyond home every tick is exact:** for x > 1, g(x) = −A/x. -/
lemma g_tail (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) {x : ℝ} (hx : 1 < x) :
    g K c x = -(A K c) / x := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  unfold g A
  rw [if_neg (not_le.mpr hx), zero_sub, neg_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hK k hk
  have hkx : 1 < (k : ℝ) * x := by nlinarith
  rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one (by linarith)).mpr hkx⟩]
  field_simp

lemma integrableOn_sq_low (K : Finset ℕ) (c : ℕ → ℝ) :
    IntegrableOn (fun x => (g K c x) ^ 2) (Ioc 0 1) := by
  refine (integrableOn_const (C := (1 + ∑ k ∈ K, |c k|) ^ 2) (by simp)).mono'
    ((g_measurable K c).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, sq_abs]
  have := g_bound K c x
  have h0 := abs_nonneg (g K c x)
  rw [← sq_abs]; exact pow_le_pow_left₀ h0 this 2

lemma integrableOn_sq_high (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) :
    IntegrableOn (fun x => (g K c x) ^ 2) (Ioi 1) := by
  have h : IntegrableOn (fun x : ℝ => (A K c) ^ 2 * x ^ (-2 : ℝ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul ((A K c) ^ 2)
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hx0 : 0 < (x : ℝ) := lt_trans zero_lt_one hx
  dsimp only
  rw [g_tail K hK c hx, Real.rpow_neg hx0.le, Real.rpow_two]
  field_simp

lemma energy_split (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) :
    energy K c = (∫ x in Ioc (0 : ℝ) 1, (g K c x) ^ 2) + (A K c) ^ 2 := by
  unfold energy
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrableOn_sq_low K c) (integrableOn_sq_high K hK c)]
  congr 1
  have : ∫ x in Ioi (1 : ℝ), (g K c x) ^ 2 = ∫ x in Ioi (1 : ℝ), (A K c) ^ 2 * x ^ (-2 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < (x : ℝ) := lt_trans zero_lt_one hx
    rw [g_tail K hK c hx, Real.rpow_neg hx0.le, Real.rpow_two]; field_simp
  rw [this, integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

/-! ### Stage 3: the transform is bounded by the energy -/

lemma amgm {a b l : ℝ} (hl : 0 < l) : a * b ≤ (l * a ^ 2 + b ^ 2 / l) / 2 := by
  have key : l * a ^ 2 + b ^ 2 / l - 2 * (a * b) = (l * a - b) ^ 2 / l := by
    field_simp; ring
  have := div_nonneg (sq_nonneg (l * a - b)) hl.le
  linarith

lemma sq_le_of_forall {M E D : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (h : ∀ l > 0, M ≤ (l * E + D / l) / 2) : M ^ 2 ≤ E * D := by
  rcases eq_or_lt_of_le hM with hM0 | hMpos
  · rw [← hM0]; simp; positivity
  rcases eq_or_lt_of_le hE with hE0 | hEpos
  · exfalso
    have h1 := h (2 * D / M + 1) (by positivity)
    rw [← hE0, mul_zero, zero_add] at h1
    have hpos : 0 < 2 * D / M + 1 := by positivity
    rw [div_div, le_div_iff₀ (by positivity)] at h1
    have : M * ((2 * D / M + 1) * 2) = 4 * D + 2 * M := by field_simp; ring
    nlinarith
  · have h1 := h (M / E) (div_pos hMpos hEpos)
    rw [div_mul_cancel₀ _ hEpos.ne', div_div_eq_mul_div] at h1
    have h2 : M ≤ D * E / M := by linarith
    rw [le_div_iff₀ hMpos] at h2
    nlinarith

lemma integrableOn_mellin_low (K : Finset ℕ) (c : ℕ → ℝ) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) := by
  have hint : IntegrableOn (fun x : ℝ => (1 + ∑ k ∈ K, |c k|) * x ^ (s.re - 1)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s.re - 1) (by linarith)
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this).const_mul _
  refine hint.mono' ((measurable_ofReal.comp (g_measurable K c)).mul
    (measurable_ofReal.pow_const _)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, norm_cpow_pos hx.1, Complex.norm_real, Real.norm_eq_abs]
  have : (s - 1).re = s.re - 1 := by simp
  rw [this]
  exact mul_le_mul_of_nonneg_right (g_bound K c x) (Real.rpow_nonneg hx.1.le _)

lemma mellin_high (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) {s : ℂ} (hs : s.re < 1) :
    IntegrableOn (fun x : ℝ => ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioi 1) ∧
    ∫ x in Ioi (1 : ℝ), ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) = (A K c : ℂ) / (s - 1) := by
  have hre : (s - 2).re < -1 := by simp; linarith
  have hpt : EqOn (fun x : ℝ => ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      (fun x : ℝ => -(A K c : ℂ) * (x : ℂ) ^ (s - 2)) (Ioi 1) := by
    intro x hx
    have hx0 : 0 < (x : ℝ) := lt_trans zero_lt_one hx
    have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
    simp only
    rw [g_tail K hK c hx]
    push_cast
    rw [show s - 1 = (s - 2) + 1 by ring, Complex.cpow_add _ _ hxC, Complex.cpow_one]
    field_simp
  have hI : IntegrableOn (fun x : ℝ => -(A K c : ℂ) * (x : ℂ) ^ (s - 2)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre zero_lt_one).const_mul _
  refine ⟨hI.congr_fun (fun x hx => (hpt hx).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    integral_Ioi_cpow_of_lt hre zero_lt_one]
  have h1 : s - 2 + 1 = s - 1 := by ring
  rw [h1, Complex.ofReal_one, Complex.one_cpow]
  have hne : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  field_simp

/-- **Stage 3: |M(s)|² ≤ 2·E·(1/(2σ−1) + 1/|s−1|²)** for ½ < σ < 1. -/
theorem mellin_sq_le (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) (c : ℕ → ℝ) {s : ℂ}
    (hs0 : 1 / 2 < s.re) (hs1 : s.re < 1) :
    ‖∫ x in Ioi (0 : ℝ), ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖ ^ 2 ≤
      2 * energy K c * (1 / (2 * s.re - 1) + 1 / ‖s - 1‖ ^ 2) := by
  obtain ⟨hhi, hM2⟩ := mellin_high K hK c hs1
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (integrableOn_mellin_low K c (by linarith)) hhi, hM2]
  set M1 := ∫ x in Ioc (0 : ℝ) 1, ((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)
  set E1 := ∫ x in Ioc (0 : ℝ) 1, (g K c x) ^ 2
  set D := 1 / (2 * s.re - 1)
  have hD : 0 ≤ D := by unfold D; apply div_nonneg zero_le_one; linarith
  have hE1 : 0 ≤ E1 := setIntegral_nonneg measurableSet_Ioc fun x _ => sq_nonneg _
  have hDint : ∫ x in Ioc (0 : ℝ) 1, x ^ (2 * s.re - 2) = D := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
    unfold D
    rw [show 2 * s.re - 2 + 1 = 2 * s.re - 1 by ring, Real.one_rpow,
      Real.zero_rpow (by linarith)]
    simp
  have hpow_int : IntegrableOn (fun x : ℝ => x ^ (2 * s.re - 2)) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := 2 * s.re - 2) (by linarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp this
  -- |M1|² ≤ E1·D
  have hM1 : ‖M1‖ ^ 2 ≤ E1 * D := by
    refine sq_le_of_forall (norm_nonneg _) hE1 hD fun l hl => ?_
    refine (norm_integral_le_integral_norm _).trans ?_
    have hrhs : IntegrableOn (fun x : ℝ => (l * (g K c x) ^ 2 + x ^ (2 * s.re - 2) / l) / 2) (Ioc 0 1) :=
      (((integrableOn_sq_low K c).const_mul l).add (hpow_int.div_const l)).div_const 2
    calc ∫ x in Ioc (0 : ℝ) 1, ‖((g K c x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)‖
        ≤ ∫ x in Ioc (0 : ℝ) 1, (l * (g K c x) ^ 2 + x ^ (2 * s.re - 2) / l) / 2 := by
          refine setIntegral_mono_on (integrableOn_mellin_low K c (by linarith)).norm hrhs
            measurableSet_Ioc fun x hx => ?_
          rw [norm_mul, norm_cpow_pos hx.1, Complex.norm_real, Real.norm_eq_abs]
          have : (s - 1).re = s.re - 1 := by simp
          rw [this]
          have h2 : x ^ (2 * s.re - 2) = (x ^ (s.re - 1)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num; ring_nf
          rw [h2, ← sq_abs (g K c x)]
          exact amgm hl
      _ = (l * E1 + D / l) / 2 := by
          rw [integral_div, integral_add ((integrableOn_sq_low K c).const_mul l) (hpow_int.div_const l),
            integral_const_mul, integral_div, hDint]
  -- |M2|² ≤ A²/|s−1|²
  have hs1' : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hM2b : ‖(A K c : ℂ) / (s - 1)‖ ^ 2 = (A K c) ^ 2 * (1 / ‖s - 1‖ ^ 2) := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]; ring
  have hsplit := energy_split K hK c
  have htri : ‖M1 + (A K c : ℂ) / (s - 1)‖ ^ 2 ≤ 2 * ‖M1‖ ^ 2 + 2 * ‖(A K c : ℂ) / (s - 1)‖ ^ 2 := by
    have := norm_add_le M1 ((A K c : ℂ) / (s - 1))
    nlinarith [norm_nonneg (M1 + (A K c : ℂ) / (s - 1)), norm_nonneg M1,
      norm_nonneg ((A K c : ℂ) / (s - 1)), sq_nonneg (‖M1‖ - ‖(A K c : ℂ) / (s - 1)‖)]
  have hq : 0 ≤ 1 / ‖s - 1‖ ^ 2 := by positivity
  rw [hsplit]
  nlinarith [sq_nonneg (A K c), mul_nonneg hE1 hq, mul_nonneg (sq_nonneg (A K c)) hD]

/-! ### Stage 4: rebuilding home implies RH -/

/-- **No zero right of ½** if home can be rebuilt. -/
theorem no_zero_right (h : RebuildsHome) {ρ : ℂ} (hρ0 : 1 / 2 < ρ.re) (hρ1 : ρ.re < 1)
    (hz : riemannZeta ρ = 0) : False := by
  have hne : ρ ≠ 0 := by intro e; rw [e] at hρ0; simp at hρ0; linarith
  set C := 1 / (2 * ρ.re - 1) + 1 / ‖ρ - 1‖ ^ 2
  have hC : 0 < C := by
    have : 0 < 1 / (2 * ρ.re - 1) := by apply div_pos one_pos; linarith
    have : 0 ≤ 1 / ‖ρ - 1‖ ^ 2 := by positivity
    unfold C; linarith
  have hgoal : 0 < ‖1 / ρ‖ ^ 2 := by
    have : 0 < ‖1 / ρ‖ := norm_pos_iff.mpr (one_div_ne_zero hne)
    positivity
  obtain ⟨K, c, hK, hE⟩ := h (‖1 / ρ‖ ^ 2 / (4 * C)) (by positivity)
  have hb := mellin_sq_le K hK c hρ0 hρ1
  rw [mellin_g K hK c (by linarith) hρ1, hz, zero_div, zero_mul, add_zero] at hb
  have : 2 * energy K c * C < ‖1 / ρ‖ ^ 2 := by
    have := mul_lt_mul_of_pos_left hE (show (0 : ℝ) < 2 * C by positivity)
    have e : 2 * C * (‖1 / ρ‖ ^ 2 / (4 * C)) = ‖1 / ρ‖ ^ 2 / 2 := by field_simp; ring
    nlinarith
  linarith

lemma zeta_one_sub_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1) (hz : riemannZeta z = 0) :
    riemannZeta (1 - z) = 0 := by
  have hz0 : z ≠ 0 := by intro e; rw [e] at h0; simp at h0
  have hΛ : completedRiemannZeta z = 0 := by
    have hd := riemannZeta_def_of_ne_zero hz0
    rw [hz, eq_comm, div_eq_zero_iff] at hd
    rcases hd with h | h
    · exact h
    · exact absurd h (Gammaℝ_ne_zero_of_re_pos h0)
  have h1z : (1 - z) ≠ 0 := by intro e; have := congrArg Complex.re e; simp at this; linarith
  rw [riemannZeta_def_of_ne_zero h1z, completedRiemannZeta_one_sub, hΛ, zero_div]

/-- **Rebuilding home from the births' ticks implies the Riemann hypothesis.** -/
theorem RH_of_rebuildsHome (h : RebuildsHome) : RiemannHypothesis := by
  apply RHSerialization.riemannHypothesis_iff_strip.mpr
  intro z h0 h1 hz
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hz' := zeta_one_sub_zero h0 h1 hz
    exact no_zero_right h (by simp; linarith) (by simp; linarith) hz'
  · exact no_zero_right h hgt h1 hz

#print axioms mellin_sq_le
#print axioms RH_of_rebuildsHome

end
end N.RebuildHome
