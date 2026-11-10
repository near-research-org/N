import Helpers

/-! **126: prelude to the assembly at reach 0.69.** -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain

noncomputable section

/-- Energy in a wider band from a bound on the annulus only. -/
lemma int_annulus' {G : ℝ → ℝ} (hG : Integrable G) {R0 R M : ℝ} (h0 : 0 ≤ R0) (h : R0 ≤ R)
    (hM : ∀ r, R0 ≤ |r| → |r| < R → G r ≤ M) :
    ∫ r in Ioo (-R) R, G r ≤ (∫ r in Ioo (-R0) R0, G r) + 2 * (R - R0) * M := by
  have hsub : Ioo (-R0) R0 ⊆ Ioo (-R) R := Ioo_subset_Ioo (by linarith) h
  have hd := setIntegral_sdiff (μ := volume) measurableSet_Ioo hG.integrableOn hsub
  have hD : ∫ r in Ioo (-R) R \ Ioo (-R0) R0, G r ≤ 2 * (R - R0) * M := by
    have hfin : volume (Ioo (-R) R \ Ioo (-R0) R0) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt measure_Ioo_lt_top).ne
    have hIo : IntegrableOn G (Ioo (-R) R \ Ioo (-R0) R0) := hG.integrableOn
    have hcI : IntegrableOn (fun _ : ℝ => M) (Ioo (-R) R \ Ioo (-R0) R0) := integrableOn_const hfin
    have hm := setIntegral_mono_on hIo hcI (measurableSet_Ioo.diff measurableSet_Ioo)
      (fun r hr => hM r (by
        by_contra hlt
        exact hr.2 (abs_lt.mp (not_le.mp hlt))) (abs_lt.mpr hr.1))
    rw [setIntegral_const, measureReal_diff hsub measurableSet_Ioo measure_Ioo_lt_top.ne,
      Real.volume_real_Ioo, Real.volume_real_Ioo, max_eq_left (by linarith),
      max_eq_left (by linarith), smul_eq_mul] at hm
    linarith
  linarith

/-- **The band bound at a frequency r near ±ρ.** -/
lemma G_band {f : ℝ → ℂ} (hf : PoleFree f) {h : ℝ} (hh : 0 < h) (hfs : tsupport f ⊆ Icc (-h) h)
    (ρ p q : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    ‖paperFT f r‖ ^ 2 ≤ (∫ u, ‖f u‖ ^ 2) *
      ((1 + ε) * Kint h ρ p q + (1 + 1 / ε) * (|r| - ρ) ^ 2 * (2 * h ^ 3 / 3)) := by
  have hb : 0 ≤ ∫ u, ‖f u‖ ^ 2 := integral_nonneg fun u => by positivity
  rcases le_total 0 r with hr | hr
  · have h1 := norm_paperFT_sq_le_kern hf hh hfs r p q
    have h2 := kint_shift hh.le r ρ p q hε
    rw [abs_of_nonneg hr]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hb)
  · have h1 := norm_paperFT_sq_le_kern hf hh hfs r p (-q)
    have h2 := kint_shift hh.le r (-ρ) p (-q) hε
    rw [kint_neg] at h2
    rw [abs_of_nonpos hr, show (-r - ρ) ^ 2 = (r - -ρ) ^ 2 by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hb)

/-- Two-sided product bound. -/
lemma prod_abs {x y x0 y0 ex ey : ℝ} (hx : |x - x0| ≤ ex) (hy : |y - y0| ≤ ey) :
    |x * y - x0 * y0| ≤ |x0| * ey + |y0| * ex + ex * ey := by
  have e : x * y - x0 * y0 = x0 * (y - y0) + y0 * (x - x0) + (x - x0) * (y - y0) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · rw [abs_mul]; gcongr
  · rw [abs_mul]; gcongr
  · rw [abs_mul]; gcongr; exact (abs_nonneg _).trans hx

/-- **Certifying the kernel energy at a grid point.** -/
lemma kint_bound {h ρ p q s c ch sh Sh s0 c0 ch0 sh0 ShU e e' Kup : ℝ} (hh : 0 ≤ h)
    (hs : |s - s0| ≤ e) (hc : |c - c0| ≤ e) (hch : |ch - ch0| ≤ e') (hsh : |sh - sh0| ≤ e')
    (hSh : Sh ≤ ShU)
    (hnum : 2 * h + p ^ 2 * (h + ShU) + q ^ 2 * (ShU - h) - 4 / (ρ ^ 2 + 1 / 4) *
      ((p * ρ + q / 2) * (s0 * ch0) + (p / 2 - q * ρ) * (c0 * sh0)
        - |p * ρ + q / 2| * (|s0| * e' + |ch0| * e + e * e')
        - |p / 2 - q * ρ| * (|c0| * e' + |sh0| * e + e * e')) ≤ Kup) :
    2 * h + p ^ 2 * (h + Sh) + q ^ 2 * (Sh - h) - 4 / (ρ ^ 2 + 1 / 4) *
      ((p * ρ + q / 2) * (s * ch) + (p / 2 - q * ρ) * (c * sh)) ≤ Kup := by
  have h1 := prod_abs hs hch
  have h2 := prod_abs hc hsh
  set α := p * ρ + q / 2
  set β := p / 2 - q * ρ
  have a1 : α * (s0 * ch0) - |α| * (|s0| * e' + |ch0| * e + e * e') ≤ α * (s * ch) := by
    have : |α * (s * ch) - α * (s0 * ch0)| ≤ |α| * (|s0| * e' + |ch0| * e + e * e') := by
      rw [← mul_sub, abs_mul]; gcongr
    linarith [(abs_le.mp this).1]
  have a2 : β * (c0 * sh0) - |β| * (|c0| * e' + |sh0| * e + e * e') ≤ β * (c * sh) := by
    have : |β * (c * sh) - β * (c0 * sh0)| ≤ |β| * (|c0| * e' + |sh0| * e + e * e') := by
      rw [← mul_sub, abs_mul]; gcongr
    linarith [(abs_le.mp this).1]
  have hk : 0 < 4 / (ρ ^ 2 + 1 / 4) := by positivity
  have hp : p ^ 2 * (h + Sh) ≤ p ^ 2 * (h + ShU) := by gcongr
  have hq : q ^ 2 * (Sh - h) ≤ q ^ 2 * (ShU - h) := by gcongr
  have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) hk.le
  nlinarith

end
end N.Climb
