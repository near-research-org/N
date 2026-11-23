import ContourShift

/-!
# The Perron integrand on `Re s = σ₁` under the two G3 envelopes

* `norm_mellin_nu_le` : `‖𝓜ν(w)‖ ≤ 4` for `0 ≤ Re w ≤ 2` (ν ≥ 0, support in `[1/2, 2]`, mass one).
* `norm_mellin_smooth_le_inv` : `‖𝓜(Smooth1 ν ε)(s)‖ ≤ 4/‖s‖` for `0 < Re s ≤ 2`, uniformly in
  `0 < ε < 1` (PNT+ `MellinOfSmooth1a`).
* `perron_envelopes` : for `7/8 < σ₁ < 1`, `0 < δ < 1` there is `A₀ ≥ 0` (independent of `ε`, `X`)
  with, for all `0 < ε < 1`, `X > 0`, `t ≠ 0`,
  `‖f(σ₁+it)‖ ≤ (A₀ X^σ₁)·|t|^(δ−1)` and `‖f(σ₁+it)‖ ≤ (A₀ X^σ₁ / ε)·|t|^(δ−2)`,
  `f = perronIntegrand ν ε X`. These are exactly the hypotheses of Codex's G3 integral envelope.
-/

open Complex MeasureTheory Set Filter Real

local notation "𝓜" => mellin

namespace ZetaReciprocal

theorem rpow_le_four_of_mem {x a : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    x ^ a ≤ 4 := by
  have hxpos : 0 < x := by linarith [hx.1]
  rcases le_or_gt x 1 with h1 | h1
  · exact (Real.rpow_le_one hxpos.le h1 ha0).trans (by norm_num)
  · calc x ^ a ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow hxpos.le hx.2 ha0
      _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha2
      _ = 4 := by norm_num

/-- `‖𝓜ν(w)‖ ≤ 4` for `0 ≤ Re w ≤ 2`. -/
theorem norm_mellin_nu_le {ν : ℝ → ℝ} (νnonneg : ∀ x > 0, 0 ≤ ν x)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2) (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1)
    {w : ℂ} (hw0 : 0 ≤ w.re) (hw2 : w.re ≤ 2) :
    ‖𝓜 (fun x ↦ (ν x : ℂ)) w‖ ≤ 4 := by
  have hint : IntegrableOn (fun x : ℝ => ν x / x) (Ioi 0) := by
    by_contra h
    rw [integral_undef h] at mass_one
    norm_num at mass_one
  rw [mellin]
  calc ‖∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) • (ν t : ℂ)‖
      ≤ ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (w - 1) • (ν t : ℂ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), 4 * (ν t / t) := by
        apply integral_mono_of_nonneg
        · exact Eventually.of_forall fun t => norm_nonneg _
        · exact hint.const_mul 4
        · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
          have htpos : (0 : ℝ) < t := ht
          dsimp only
          rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos htpos, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (νnonneg t htpos)]
          simp only [sub_re, one_re]
          by_cases hν : ν t = 0
          · rw [hν]; simp
          · have hmem : t ∈ Icc (1 / 2 : ℝ) 2 := suppν hν
            have hpow : t ^ (w.re - 1) = t ^ w.re / t := by
              rw [Real.rpow_sub_one htpos.ne']
            rw [hpow]
            have h4 := rpow_le_four_of_mem hmem hw0 hw2
            have hν0 := νnonneg t htpos
            calc t ^ w.re / t * ν t = (t ^ w.re) * (ν t / t) := by ring
              _ ≤ 4 * (ν t / t) := by
                  apply mul_le_mul_of_nonneg_right h4
                  exact div_nonneg hν0 htpos.le
    _ = 4 := by rw [integral_const_mul, mass_one, mul_one]

/-- Uniform `1/|s|` bound for the smoothed cutoff's Mellin transform. -/
theorem norm_mellin_smooth_le_inv {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {s : ℂ} (hs : 0 < s.re) (hs2 : s.re ≤ 2) :
    ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ ≤ 4 / ‖s‖ := by
  rw [Erdos970.MellinOfSmooth1a diffν suppν εpos hs, norm_mul, norm_inv]
  have hre : ((ε : ℂ) * s).re = ε * s.re := by simp
  have hb := norm_mellin_nu_le νnonneg suppν mass_one (w := (ε : ℂ) * s)
    (by rw [hre]; positivity) (by rw [hre]; nlinarith)
  have hspos : 0 < ‖s‖ := by
    have := Complex.abs_re_le_norm s
    linarith [abs_of_pos hs]
  calc ‖s‖⁻¹ * ‖𝓜 (fun x ↦ (ν x : ℂ)) (↑ε * s)‖ ≤ ‖s‖⁻¹ * 4 :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hspos.le)
    _ = 4 / ‖s‖ := by rw [inv_mul_eq_div]

/-- Real-number core of `perron_envelopes`, with `u = |t|`, `Z = ‖zetaInv s‖`, `Mm = ‖𝓜(Smooth1)(s)‖`. -/
theorem envelope_core {Z Mm D C₂ σ₁ δ ε u : ℝ} (hD : 0 ≤ D) (hC₂ : 0 ≤ C₂) (hσpos : 0 < σ₁)
    (hσ1 : σ₁ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (εpos : 0 < ε) (hu : 0 < u)
    (hZ : Z ≤ D * (3 + u) ^ δ) (hM0 : 0 ≤ Mm)
    (hm1 : Mm ≤ 4 / σ₁) (hm1' : Mm ≤ 4 / u) (hm2 : Mm ≤ C₂ / ε / σ₁ ^ 2)
    (hm2' : Mm ≤ C₂ / ε / u ^ 2) :
    Z * Mm ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) * u ^ (δ - 1) ∧
      Z * Mm ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) / ε * u ^ (δ - 2) := by
  have hK0 : 0 ≤ D * (4 : ℝ) ^ δ := by positivity
  have hσ2 : σ₁ ^ 2 ≤ 1 := pow_le_one₀ hσpos.le hσ1
  have hσ2pos : 0 < σ₁ ^ 2 := by positivity
  have h4σ : 4 / σ₁ ≤ 4 / σ₁ + C₂ / σ₁ ^ 2 := le_add_of_nonneg_right (by positivity)
  have hCσ : C₂ / σ₁ ^ 2 ≤ 4 / σ₁ + C₂ / σ₁ ^ 2 := le_add_of_nonneg_left (by positivity)
  have h4 : (4 : ℝ) ≤ 4 / σ₁ + C₂ / σ₁ ^ 2 := by
    have : (4 : ℝ) ≤ 4 / σ₁ := by rw [le_div_iff₀ hσpos]; linarith
    linarith
  have hC : C₂ ≤ 4 / σ₁ + C₂ / σ₁ ^ 2 := by
    have : C₂ ≤ C₂ / σ₁ ^ 2 := by
      rw [le_div_iff₀ hσ2pos]
      exact mul_le_of_le_one_right hC₂ hσ2
    linarith
  rcases le_or_gt u 1 with h1 | h1
  · have hZ' : Z ≤ D * (4 : ℝ) ^ δ := hZ.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hδ.le) hD)
    have hge1 : 1 ≤ u ^ (δ - 1) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h1 (by linarith)
    have hge2 : 1 ≤ u ^ (δ - 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu h1 (by linarith)
    constructor
    · calc Z * Mm ≤ D * (4 : ℝ) ^ δ * (4 / σ₁) := mul_le_mul hZ' hm1 hM0 hK0
        _ ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) := mul_le_mul_of_nonneg_left h4σ hK0
        _ ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) * u ^ (δ - 1) :=
            le_mul_of_one_le_right (by positivity) hge1
    · calc Z * Mm ≤ D * (4 : ℝ) ^ δ * (C₂ / ε / σ₁ ^ 2) := mul_le_mul hZ' hm2 hM0 hK0
        _ = D * (4 : ℝ) ^ δ * (C₂ / σ₁ ^ 2) / ε := by ring
        _ ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) / ε :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hCσ hK0) εpos.le
        _ ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) / ε * u ^ (δ - 2) :=
            le_mul_of_one_le_right (by positivity) hge2
  · have hZ' : Z ≤ D * (4 : ℝ) ^ δ * u ^ δ := by
      refine hZ.trans ?_
      rw [mul_assoc, ← Real.mul_rpow (by norm_num) hu.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hδ.le) hD
    have hu' : 0 ≤ u ^ (δ - 1) := by positivity
    have hu'' : 0 ≤ u ^ (δ - 2) := by positivity
    constructor
    · calc Z * Mm ≤ (D * (4 : ℝ) ^ δ * u ^ δ) * (4 / u) := mul_le_mul hZ' hm1' hM0 (by positivity)
        _ = D * (4 : ℝ) ^ δ * 4 * u ^ (δ - 1) := by rw [Real.rpow_sub_one hu.ne']; ring
        _ ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) * u ^ (δ - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hK0) hu'
    · calc Z * Mm ≤ (D * (4 : ℝ) ^ δ * u ^ δ) * (C₂ / ε / u ^ 2) :=
            mul_le_mul hZ' hm2' hM0 (by positivity)
        _ = D * (4 : ℝ) ^ δ * C₂ / ε * u ^ (δ - 2) := by
            rw [Real.rpow_sub hu, Real.rpow_two]; ring
        _ ≤ D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) / ε * u ^ (δ - 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC hK0) εpos.le) hu''

/-- **The two G3 envelopes on `Re s = σ₁`.** `A₀ = D·4^δ·(4/σ₁ + C₂/σ₁²)` depends only on `ν`,
`σ₁`, `δ` (through `zetaInv_subpower` and `MellinOfSmooth1b`), not on `ε` or `X`. -/
theorem perron_envelopes {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1)
    {σ₁ : ℝ} (hσ₁ : 7 / 8 < σ₁) (hσ₁1 : σ₁ < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 0 < X → ∀ t : ℝ, t ≠ 0 →
      ‖perronIntegrand ν ε X (σ₁ + t * I)‖ ≤ (A₀ * X ^ σ₁) * |t| ^ (δ - 1) ∧
      ‖perronIntegrand ν ε X (σ₁ + t * I)‖ ≤ (A₀ * X ^ σ₁ / ε) * |t| ^ (δ - 2) := by
  obtain ⟨D, hD, hzeta⟩ := zetaInv_subpower hσ₁ hδ
  obtain ⟨C₂, hC₂, hmel⟩ := Erdos970.MellinOfSmooth1b diffν suppν
  have hσpos : 0 < σ₁ := by linarith
  refine ⟨D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2), by positivity, ?_⟩
  intro ε εpos ε_lt_one X X_pos t ht
  set s : ℂ := (σ₁ : ℂ) + t * I with hs_def
  have hsre : s.re = σ₁ := by simp [hs_def]
  have hsim : s.im = t := by simp [hs_def]
  have hnorm_ge_t : |t| ≤ ‖s‖ := by
    have := Complex.abs_im_le_norm s
    rwa [hsim] at this
  have hnorm_ge_σ : σ₁ ≤ ‖s‖ := by
    have := Complex.abs_re_le_norm s
    rwa [hsre, abs_of_pos hσpos] at this
  have htpos : 0 < |t| := abs_pos.mpr ht
  have hz : ‖zetaInv s‖ ≤ D * (3 + |t|) ^ δ := by
    have := hzeta s (by rw [hsre])
    rwa [hsim] at this
  have hm1 : ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ ≤ 4 / ‖s‖ :=
    norm_mellin_smooth_le_inv diffν νnonneg suppν mass_one εpos ε_lt_one
      (by rw [hsre]; exact hσpos) (by rw [hsre]; linarith)
  have hm2 : ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ ≤ C₂ / ε / ‖s‖ ^ 2 := by
    have := hmel σ₁ hσpos s (by rw [hsre]) (by rw [hsre]; linarith) ε εpos ε_lt_one
    calc _ ≤ C₂ * (ε * ‖s‖ ^ 2)⁻¹ := this
      _ = C₂ / ε / ‖s‖ ^ 2 := by ring
  have hcore := envelope_core hD.le hC₂.le hσpos hσ₁1.le hδ hδ1 εpos htpos hz (norm_nonneg _)
    (hm1.trans (div_le_div_of_nonneg_left (by norm_num) hσpos hnorm_ge_σ))
    (hm1.trans (div_le_div_of_nonneg_left (by norm_num) htpos hnorm_ge_t))
    (hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hσpos.le hnorm_ge_σ 2)))
    (hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ htpos.le hnorm_ge_t 2)))
  have hfac : ‖perronIntegrand ν ε X s‖ =
      ‖zetaInv s‖ * ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ * X ^ σ₁ := by
    rw [perronIntegrand, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos X_pos, hsre]
  have hP : 0 ≤ X ^ σ₁ := Real.rpow_nonneg X_pos.le _
  rw [hfac]
  constructor
  · calc _ ≤ (D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) * |t| ^ (δ - 1)) * X ^ σ₁ :=
          mul_le_mul_of_nonneg_right hcore.1 hP
      _ = _ := by ring
  · calc _ ≤ (D * (4 : ℝ) ^ δ * (4 / σ₁ + C₂ / σ₁ ^ 2) / ε * |t| ^ (δ - 2)) * X ^ σ₁ :=
          mul_le_mul_of_nonneg_right hcore.2 hP
      _ = _ := by ring

end ZetaReciprocal
