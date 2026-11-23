import EEquationRH
import Baseline

namespace FTM.EEquationBaseline

open Complex MeasureTheory Set Filter Real ArithmeticFunction
open scoped Interval Topology
open FTM.EEquation FTM.EEquationRH

local notation "𝓜" => mellin

/-! ## A zero-free half-plane `Re s > a`, `1/2 ≤ a < 1` -/

/-- `ζ` has no zeros with `Re s > a`. -/
structure ZeroFree (a : ℝ) : Prop where
  half_le : 1 / 2 ≤ a
  lt_one : a < 1
  ne_zero : ∀ s : ℂ, a < s.re → riemannZeta s ≠ 0

variable {a : ℝ}

theorem riemannZeta₁_ne_zero_of_ne {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    riemannZeta₁ s ≠ 0 := by
  intro h0
  have h := riemannZeta_eq_inv_sub_mul hs
  rw [h0, mul_zero] at h
  exact hz h

theorem riemannZeta₁_ne_zero_zf (Z : ZeroFree a) {s : ℂ} (hs : a < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, riemannZeta₁_one]
    exact one_ne_zero
  · exact riemannZeta₁_ne_zero_of_ne h1 (Z.ne_zero s hs)

/-- OAI's Borel–Carathéodory step on any zero-free half-plane (019 `zeta_subpower` with `7/8 ↦ a`). -/
theorem zeta_subpower_zf (Z : ZeroFree a) {σ₀ : ℝ} (hσ₀ : a < σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → 3 ≤ |s.im| →
      ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ D * (3 + |s.im|) ^ ε := by
  have ha := Z.half_le
  have ha1 := Z.lt_one
  set e : ℝ := min ((σ₀ - a) / 8) (1 / 2000) with he_def
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he' : e < 1 / 1000 := (min_le_right _ _).trans_lt (by norm_num)
  have h8e : 8 * e ≤ σ₀ - a := by
    have := min_le_left ((σ₀ - a) / 8) (1 / 2000)
    linarith
  obtain ⟨A, hA1, hAb⟩ := ZetaReciprocal.norm_eulerLog_le
  obtain ⟨D, hD, hctrl⟩ := OAI.SevenEighths.LogarithmicControl.logarithmic_control
    (M := 1) he he' hA1 le_rfl (half_pos hε)
  refine ⟨D * 2 ^ (ε / 2), by positivity, ?_⟩
  intro s hs1 hs2 ht
  set t : ℝ := s.im with ht_def
  set c : ℂ := 2 + (t : ℂ) * Complex.I with hc_def
  have hc_re : c.re = 2 := by simp [hc_def]
  have hc_im : c.im = t := by simp [hc_def]
  set C : ℝ := 2 * 1 * (3 + |t|) ^ 2 with hC_def
  have hC : Real.exp 1 ≤ C :=
    OAI.SevenEighths.LogarithmicControl.conductor_height_scale_ge_exp 1 t le_rfl
  have hdiff : DifferentiableOn ℂ riemannZeta (Metric.ball c (2 - a - 2 * e)) := by
    intro z hz
    have him := ZetaReciprocal.im_lt_of_mem_ball hz
    rw [hc_im] at him
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at him
      simp only [Complex.one_im, zero_sub, abs_neg] at him
      linarith
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  have hnz : ∀ z ∈ Metric.ball c (2 - a - 2 * e), riemannZeta z ≠ 0 := by
    intro z hz
    have hre := OAI.SevenEighths.LogarithmicControl.disk_re_gt (a := a) (e := e) (t := t) hz
    exact Z.ne_zero z (by linarith)
  have hpoly : ∀ z ∈ Metric.ball c (2 - a - 3 * e), ‖riemannZeta z‖ ≤ C ^ (1 : ℝ) := by
    intro z hz
    rw [Real.rpow_one]
    have hre := ZetaReciprocal.re_lt_of_mem_ball hz
    have him := ZetaReciprocal.im_lt_of_mem_ball hz
    rw [hc_re] at hre
    rw [hc_im] at him
    have hzre : 1 / 2 ≤ z.re := by
      have := neg_abs_le (z.re - 2)
      linarith
    have hzim1 : 1 ≤ |z.im| := by
      have h1 := abs_sub_abs_le_abs_sub t z.im
      rw [abs_sub_comm] at h1
      linarith
    have hzim2 : |z.im| ≤ |t| + 2 := by
      have h1 := abs_sub_abs_le_abs_sub z.im t
      linarith
    have hb := ZetaReciprocal.norm_zeta_le hzre hzim1
    have ht0 : 0 ≤ |t| := abs_nonneg t
    calc ‖riemannZeta z‖ ≤ 4 + 2 * |z.im| := hb
      _ ≤ 4 + 2 * (|t| + 2) := by linarith
      _ ≤ 2 * 1 * (3 + |t|) ^ 2 := by nlinarith
  have hball_half : Metric.ball c (1 / 2) ⊆ {w : ℂ | 3 / 2 < w.re} := by
    intro z hz
    have := ZetaReciprocal.re_lt_of_mem_ball hz
    rw [hc_re] at this
    show 3 / 2 < z.re
    have := neg_abs_le (z.re - 2)
    linarith
  have hEdiff : DifferentiableOn ℂ ZetaReciprocal.eulerLog (Metric.ball c (1 / 2)) :=
    ZetaReciprocal.differentiableOn_eulerLog.mono hball_half
  have hEeq : EqOn (Complex.exp ∘ ZetaReciprocal.eulerLog) riemannZeta (Metric.ball c (1 / 2)) := by
    intro z hz
    have : 3 / 2 < z.re := hball_half hz
    exact ZetaReciprocal.exp_eulerLog (by linarith)
  have hEb : ∀ z ∈ Metric.closedBall c (49 / 100), ‖ZetaReciprocal.eulerLog z‖ ≤ A := by
    intro z hz
    have := ZetaReciprocal.re_le_of_mem_closedBall hz
    rw [hc_re] at this
    apply hAb
    have := neg_abs_le (z.re - 2)
    linarith
  have key := (hctrl a C riemannZeta ZetaReciprocal.eulerLog c ha ha1.le hC hdiff hnz
    hpoly hEdiff hEeq hEb).1
  have hmem : s ∈ Metric.closedBall c (2 - a - 6 * e) := by
    have h := OAI.SevenEighths.LogarithmicControl.same_height_mem_disk (a := a) (e := e)
      (t := t) (v := σ₀ - a) (x := s.re) h8e (by linarith) hs2
    rw [ht_def, Complex.re_add_im] at h
    exact Metric.closedBall_subset_closedBall (by linarith) h
  have hbound := key s hmem
  have hCε : C ^ (ε / 2) = 2 ^ (ε / 2) * (3 + |t|) ^ ε := by
    have h3 : 0 ≤ 3 + |t| := by positivity
    rw [hC_def, mul_one, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul h3]
    congr 2
    push_cast
    ring
  rw [hCε] at hbound
  calc ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ D * (2 ^ (ε / 2) * (3 + |t|) ^ ε) := hbound
    _ = D * 2 ^ (ε / 2) * (3 + |s.im|) ^ ε := by rw [ht_def]; ring

theorem zeta_subpower_halfplane_zf (Z : ZeroFree a) {σ₀ : ℝ} (hσ₀ : a < σ₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ₀ ≤ s.re → 3 ≤ |s.im| →
      ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ D * (3 + |s.im|) ^ ε := by
  obtain ⟨D, hD, h⟩ := zeta_subpower_zf Z hσ₀ hε
  obtain ⟨B, hB, hR⟩ := ZetaReciprocal.zeta_bound_right
  refine ⟨max D B, lt_max_of_lt_left hD, ?_⟩
  intro s hs ht
  have hpow : 1 ≤ (3 + |s.im|) ^ ε :=
    Real.one_le_rpow (by linarith [abs_nonneg s.im]) hε.le
  have hmax : 0 ≤ max D B := le_trans hD.le (le_max_left _ _)
  by_cases h2 : s.re ≤ 2
  · exact (h s hs h2 ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · calc ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ B := hR s (by linarith)
      _ ≤ max D B := le_max_right _ _
      _ ≤ max D B * (3 + |s.im|) ^ ε := le_mul_of_one_le_right hmax hpow

/-! ## The ticks' series `-ζ'/ζ - ζ`, continued to the right of 7/8 -/

/-- Spinning minus cycling, with its removable point at `s = 1` filled in:
`-ζ'/ζ - ζ = -ζ₁'/ζ₁ - ζ₀`, where `ζ = (s-1)⁻¹ ζ₁ = (s-1)⁻¹ + ζ₀`. -/
noncomputable def wobbleSeries (s : ℂ) : ℂ :=
  -deriv riemannZeta₁ s / riemannZeta₁ s - riemannZeta₀ s

theorem wobbleSeries_eq {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta₁ s ≠ 0) :
    wobbleSeries s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hev : riemannZeta =ᶠ[𝓝 s] fun z => (z - 1)⁻¹ * riemannZeta₁ z := by
    filter_upwards [eventually_ne_nhds hs1] with z hz
    exact riemannZeta_eq_inv_sub_mul hz
  have h1 : HasDerivAt (fun z : ℂ => (z - 1)⁻¹) (-1 / (s - 1) ^ 2) s :=
    ((hasDerivAt_id s).sub_const (1 : ℂ)).inv hs1'
  have hd : HasDerivAt (fun z : ℂ => (z - 1)⁻¹ * riemannZeta₁ z)
      (-1 / (s - 1) ^ 2 * riemannZeta₁ s + (s - 1)⁻¹ * deriv riemannZeta₁ s) s :=
    h1.mul (differentiable_riemannZeta₁.differentiableAt (x := s)).hasDerivAt
  rw [hev.deriv_eq, hd.deriv, riemannZeta_eq_inv_sub_mul hs1]
  have hZ0 : riemannZeta₀ s = (riemannZeta₁ s - 1) / (s - 1) := by
    rw [riemannZeta₁]
    field_simp
    ring
  rw [wobbleSeries, hZ0]
  field_simp
  ring

theorem LSeries_stepCoeff_eq_wobbleSeries {s : ℂ} (hs : 1 < s.re) :
    LSeries stepCoeff s = wobbleSeries s := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  have hz : riemannZeta₁ s ≠ 0 :=
    riemannZeta₁_ne_zero_of_ne hs1 (riemannZeta_ne_zero_of_one_lt_re hs)
  rw [LSeries_stepCoeff hs, wobbleSeries_eq hs1 hz]

theorem differentiableAt_wobbleSeries (Z : ZeroFree a) {s : ℂ} (hs : a < s.re) :
    DifferentiableAt ℂ wobbleSeries s := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  have hz : riemannZeta₁ s ≠ 0 := riemannZeta₁_ne_zero_zf Z hs
  have hd1 : DifferentiableAt ℂ (deriv riemannZeta₁) s :=
    (differentiable_riemannZeta₁.analyticAt s).deriv.differentiableAt
  have h : DifferentiableAt ℂ
      (fun z => -deriv riemannZeta₁ z / riemannZeta₁ z - riemannZeta₀ z) s :=
    (hd1.neg.div (differentiable_riemannZeta₁.differentiableAt) hz).sub
      (differentiable_riemannZeta₀ s)
  exact h

theorem differentiableOn_wobbleSeries (Z : ZeroFree a) :
    DifferentiableOn ℂ wobbleSeries {s : ℂ | a < s.re} :=
  fun _ hs => (differentiableAt_wobbleSeries Z hs).differentiableWithinAt

theorem wobbleSeries_bound_rect (Z : ZeroFree a) {σ₀ : ℝ} (hσ₀ : a < σ₀) :
    ∃ B : ℝ, ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → |s.im| ≤ 4 → ‖wobbleSeries s‖ ≤ B := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  let K : Set ℂ := {s | σ₀ ≤ s.re} ∩ ({s | s.re ≤ 2} ∩ {s | |s.im| ≤ 4})
  have hclosed : IsClosed K :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hbdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨6, fun s hs => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hs
    simp only [Set.mem_ofPred_eq] at h1 h2 h3
    rw [Metric.mem_closedBall, dist_zero_right]
    have hn := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith : 0 < s.re)] at hn
    linarith
  have hK : IsCompact K := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hcont : ContinuousOn wobbleSeries K := fun s hs =>
    (differentiableAt_wobbleSeries Z (lt_of_lt_of_le hσ₀ hs.1)).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨B, fun s h1 h2 h3 => hB s ⟨h1, h2, h3⟩⟩

/-- **The ticks' series grows slower than any power of the height right of 7/8**
(OAI zero-free half-plane through `ζ` and `1/ζ` sub-power bounds, plus a Cauchy estimate). -/
theorem wobbleSeries_subpower (Z : ZeroFree a) {σ₀ : ℝ} (hσ₀ : a < σ₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 →
      ‖wobbleSeries s‖ ≤ D * (3 + |s.im|) ^ δ := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  set r : ℝ := min ((σ₀ - a) / 2) 1 with hr_def
  have hr : 0 < r := lt_min (by linarith) one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr2 : r ≤ (σ₀ - a) / 2 := min_le_left _ _
  have hσr : a < σ₀ - r := by linarith
  obtain ⟨D₁, hD₁, hζ⟩ := zeta_subpower_halfplane_zf Z hσr (ε := δ / 2) (by linarith)
  obtain ⟨B, hB⟩ := wobbleSeries_bound_rect Z hσ₀
  set A : ℝ := D₁ * 2 ^ (δ / 2) / r * D₁ + D₁ with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨max B 1 + A, by positivity, ?_⟩
  intro s hs1 hs2
  set t : ℝ := s.im with ht_def
  have hbase : (1 : ℝ) ≤ 3 + |t| := by linarith [abs_nonneg t]
  have hpow1 : (1 : ℝ) ≤ (3 + |t|) ^ (δ / 2) := Real.one_le_rpow hbase (by linarith)
  have hpow : (1 : ℝ) ≤ (3 + |t|) ^ δ := Real.one_le_rpow hbase hδ.le
  have hsplit : (3 + |t|) ^ δ = (3 + |t|) ^ (δ / 2) * (3 + |t|) ^ (δ / 2) := by
    rw [← Real.rpow_add (by linarith)]
    ring_nf
  rcases le_or_gt |t| 4 with ht | ht
  · have hb := hB s hs1 hs2 ht
    have hB1 : B ≤ max B 1 := le_max_left _ _
    have hm : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
    calc ‖wobbleSeries s‖ ≤ max B 1 := hb.trans hB1
      _ ≤ (max B 1 + A) * 1 := by nlinarith
      _ ≤ (max B 1 + A) * (3 + |t|) ^ δ := by gcongr
  · have him0 : s.im ≠ 0 := by
      intro h
      have ht0 : t = 0 := by rw [ht_def]; exact h
      rw [ht0, abs_zero] at ht
      linarith
    have hs1' : s ≠ 1 := by
      intro h
      apply him0
      rw [h]
      simp
    have hz1 : riemannZeta₁ s ≠ 0 := riemannZeta₁_ne_zero_zf Z (by linarith)
    have hzs := hζ s (by linarith) (by rw [← ht_def]; linarith)
    rw [← ht_def] at hzs
    have hball : ∀ z ∈ Metric.closedBall s r, σ₀ - r ≤ z.re ∧ 3 ≤ |z.im| ∧
        |z.im| ≤ |t| + 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have h1 := Complex.abs_re_le_norm (z - s)
      have h2 := Complex.abs_im_le_norm (z - s)
      simp only [Complex.sub_re, Complex.sub_im] at h1 h2
      refine ⟨?_, ?_, ?_⟩
      · have := neg_abs_le (z.re - s.re)
        linarith
      · have := abs_sub_abs_le_abs_sub t z.im
        rw [abs_sub_comm] at this
        rw [← ht_def] at h2
        linarith
      · have := abs_sub_abs_le_abs_sub z.im t
        rw [← ht_def] at h2
        linarith
    have hderiv : ‖deriv riemannZeta s‖ ≤ D₁ * 2 ^ (δ / 2) * (3 + |t|) ^ (δ / 2) / r := by
      apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      · apply DifferentiableOn.diffContOnCl
        rw [closure_ball s hr.ne']
        intro z hz
        have hzim := (hball z hz).2.1
        have hz1 : z ≠ 1 := by
          intro h
          rw [h] at hzim
          simp at hzim
          linarith
        exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
      · intro z hz
        have hzc := Metric.sphere_subset_closedBall hz
        obtain ⟨hre, him, himt⟩ := hball z hzc
        have hb := hζ z hre him
        have hzeta : ‖riemannZeta z‖ ≤ D₁ * (3 + |z.im|) ^ (δ / 2) := by
          linarith [norm_nonneg (riemannZeta z)⁻¹]
        calc ‖riemannZeta z‖ ≤ D₁ * (3 + |z.im|) ^ (δ / 2) := hzeta
          _ ≤ D₁ * (2 * (3 + |t|)) ^ (δ / 2) := by
              gcongr
              linarith
          _ = D₁ * 2 ^ (δ / 2) * (3 + |t|) ^ (δ / 2) := by
              rw [Real.mul_rpow (by norm_num) (by linarith)]
              ring
    have hzeta : ‖riemannZeta s‖ ≤ D₁ * (3 + |t|) ^ (δ / 2) := by
      linarith [norm_nonneg (riemannZeta s)⁻¹]
    have hzinv : ‖(riemannZeta s)⁻¹‖ ≤ D₁ * (3 + |t|) ^ (δ / 2) := by
      linarith [norm_nonneg (riemannZeta s)]
    rw [wobbleSeries_eq hs1' hz1]
    have hP : 0 ≤ (3 + |t|) ^ (δ / 2) := by positivity
    calc ‖-deriv riemannZeta s / riemannZeta s - riemannZeta s‖
        ≤ ‖deriv riemannZeta s‖ * ‖(riemannZeta s)⁻¹‖ + ‖riemannZeta s‖ := by
          rw [div_eq_mul_inv]
          refine (norm_sub_le _ _).trans ?_
          rw [neg_mul, norm_neg, norm_mul]
      _ ≤ (D₁ * 2 ^ (δ / 2) * (3 + |t|) ^ (δ / 2) / r) * (D₁ * (3 + |t|) ^ (δ / 2)) +
            D₁ * (3 + |t|) ^ (δ / 2) := by
          gcongr
      _ = (D₁ * 2 ^ (δ / 2) / r * D₁) * ((3 + |t|) ^ (δ / 2) * (3 + |t|) ^ (δ / 2)) +
            D₁ * (3 + |t|) ^ (δ / 2) := by ring
      _ ≤ (D₁ * 2 ^ (δ / 2) / r * D₁) * (3 + |t|) ^ δ + D₁ * (3 + |t|) ^ δ := by
          rw [← hsplit]
          have hle : (3 + |t|) ^ (δ / 2) ≤ (3 + |t|) ^ δ :=
            Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
          have := mul_le_mul_of_nonneg_left hle hD₁.le
          linarith
      _ = A * (3 + |t|) ^ δ := by rw [hA]; ring
      _ ≤ (max B 1 + A) * (3 + |t|) ^ δ := by
          gcongr
          linarith [le_trans zero_le_one (le_max_right B 1)]

/-! ## G1: the smoothed Perron identity for the ticks -/

/-- The ticks as real coefficients, `0` at `n = 0`. -/
noncomputable def tick (n : ℕ) : ℝ := if n = 0 then 0 else Λ n - 1

theorem tick_cast (n : ℕ) (hn : n ≠ 0) : ((tick n : ℝ) : ℂ) = stepCoeff n := by
  simp [tick, hn, stepCoeff]

theorem wobbleSeries_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    wobbleSeries s = ∑' n : ℕ, ((tick n : ℝ) : ℂ) / (n : ℂ) ^ s := by
  rw [← LSeries_stepCoeff_eq_wobbleSeries hs, LSeries]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def]
  split_ifs with hn
  · simp [hn, tick]
  · rw [tick_cast n hn]

attribute [local fun_prop] Continuous.const_cpow

theorem smoothedTicks_tsum_integral {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (X_pos : 0 < X)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    ∫ (t : ℝ), ∑' (n : ℕ), ((tick n : ℝ) : ℂ) / (n : ℂ) ^ (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ), ∫ (t : ℝ), ((tick n : ℝ) : ℂ) / (n : ℂ) ^ (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
  have abs_two : ∀ a : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑a * I)‖₊ = i ^ σ := by
    intro a i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re,
      mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simpa [i_eq_zero, tick] using aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      have cont_mellin_smooth : Continuous fun (a : ℝ) ↦
          𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + ↑a * I) := by
        rw [← continuousOn_univ]
        refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re})
        · refine continuousOn_of_forall_continuousAt ?_
          intro z hz
          exact (Erdos970.Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
            νnonneg mass_one hz).continuousAt
        · fun_prop
        · intro x _
          simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
            I_im, mul_one, sub_self, add_zero]
          linarith
      fun_prop (disch := simp [i_eq_zero, x_neq_zero])
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply ENNReal.mul_lt_top
    · rw [lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert (LSeriesSummable_stepCoeff (s := σ) (by simp only [ofReal_re]; linarith)).norm
        with n
      rw [LSeries.term_def]
      split_ifs with h
      · simp [h, tick]
      · rw [← tick_cast n h]
        simp
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact ZetaReciprocal.mellin_smooth_integrable diffν νnonneg suppν mass_one εpos ε_lt_one
        σ_gt σ_le |>.hasFiniteIntegral

/-- **G1 for the ticks.** For `1 < σ ≤ 2`, `X > 0`, `0 < ε < 1`:
`(1/2π) ∫ (-ζ'/ζ - ζ)(σ+it) 𝓜(Smooth1)(σ+it) X^(σ+it) dt = Σ (Λ(n) - 1) Smooth1(n/X)`. -/
theorem smoothedTicks_eq {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (X_pos : 0 < X)
    {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) :
    (1 / (2 * π) : ℂ) * ∫ (t : ℝ), wobbleSeries (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
      ∑' (n : ℕ), ((tick n : ℝ) : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
  have hre : ∀ t : ℝ, 1 < ((σ : ℂ) + t * I).re := by
    intro t
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    exact σ_gt
  calc (1 / (2 * π) : ℂ) * ∫ (t : ℝ), wobbleSeries (σ + t * I) *
        𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I)
      = (1 / (2 * π) : ℂ) * ∫ (t : ℝ), ∑' (n : ℕ),
          ((tick n : ℝ) : ℂ) / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only
        rw [wobbleSeries_eq_tsum (hre t), ← tsum_mul_right, ← tsum_mul_right]
    _ = (1 / (2 * π) : ℂ) * ∑' (n : ℕ), ∫ (t : ℝ),
          ((tick n : ℝ) : ℂ) / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
        rw [smoothedTicks_tsum_integral diffν νnonneg suppν mass_one X_pos εpos ε_lt_one
          σ_gt σ_le]
    _ = ∑' (n : ℕ), (1 / (2 * π) : ℂ) * ∫ (t : ℝ),
          ((tick n : ℝ) : ℂ) / (n : ℂ) ^ (σ + t * I) *
          𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
        rw [← tsum_mul_left]
    _ = ∑' (n : ℕ), ((tick n : ℝ) : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
        refine tsum_congr fun n => ?_
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          simp [tick]
        · have hx : 0 < (n : ℝ) / X := div_pos (by exact_mod_cast hn) X_pos
          have hconv : MellinConvergent (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ : ℂ) :=
            Erdos970.Smooth1MellinConvergent diffν suppν ⟨εpos, ε_lt_one⟩ νnonneg mass_one
              (by simp only [ofReal_re]; linarith)
          have hvert : VerticalIntegrable (𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ))) σ :=
            ZetaReciprocal.mellin_smooth_integrable diffν νnonneg suppν mass_one εpos ε_lt_one
              σ_gt σ_le
          have hcont : ContinuousAt (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) ((n : ℝ) / X) :=
            Complex.continuous_ofReal.continuousAt.comp
              (Erdos970.Smooth1ContinuousAt diffν νnonneg suppν εpos hx)
          have hinv := mellinInv_mellin_eq σ (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) hx hconv
            hvert hcont
          rw [mellinInv] at hinv
          simp only [smul_eq_mul] at hinv
          have hpt : ∀ t : ℝ,
              ((tick n : ℝ) : ℂ) / (n : ℂ) ^ (σ + t * I) *
                𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
              ((tick n : ℝ) : ℂ) *
                ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((σ : ℂ) + t * I)) *
                  𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) (σ + t * I)) := by
            intro t
            rw [ZetaReciprocal.div_cpow_neg hn X_pos]
            ring
          simp_rw [hpt]
          rw [MeasureTheory.integral_const_mul]
          rw [Complex.real_smul] at hinv
          have h2 : ((1 / (2 * π) : ℝ) : ℂ) = 1 / (2 * (π : ℂ)) := by push_cast; ring
          rw [h2] at hinv
          rw [mul_left_comm, hinv]

theorem tsum_smoothedTicks_eq_sum {ν : ℝ → ℝ} (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    {ε : ℝ} (hε : ε ∈ Ioo 0 1) (hε2 : ε ≤ 1 / 2) {X : ℝ} (X_pos : 0 < X) :
    ∑' (n : ℕ), ((tick n : ℝ) : ℂ) * Erdos970.Smooth1 ν ε (n / X) =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ((tick n : ℝ) : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
  obtain ⟨c₂, hc₂, hc₂eq, habove⟩ := Erdos970.Smooth1Properties_above suppν
  apply tsum_eq_sum
  intro n hn
  rw [Finset.mem_Icc] at hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp [tick]
  · have hbig : ⌊2 * X⌋₊ < n := by omega
    have hreal : 2 * X < n := Nat.lt_of_floor_lt hbig
    have hS : Erdos970.Smooth1 ν ε (n / X) = 0 := by
      apply habove ε (n / X) hε
      rw [le_div_iff₀ X_pos]
      have hl : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9
        linarith
      have hc : c₂ * ε ≤ 1 := by
        rw [hc₂eq]
        nlinarith [hε.1]
      nlinarith
    rw [hS]
    simp

/-! ## Unsmoothing with coefficients of size at most `A` -/

theorem sharp_sub_smoothed {ν : ℝ → ℝ} (suppν : ν.support ⊆ Set.Icc (1 / 2) 2)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (mass_one : ∫ x in Set.Ioi 0, ν x / x = 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) {X : ℝ} (hX : 1 ≤ X) (a : ℕ → ℝ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, |a n| ≤ A) :
    |∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n -
        ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, a n * Erdos970.Smooth1 ν ε (n / X)|
      ≤ A * (3 * Real.log 2 * ε * X + 1) := by
  obtain ⟨c₁, hc₁, hc₁eq, hbelow⟩ := Erdos970.Smooth1Properties_below suppν mass_one
  obtain ⟨c₂, hc₂, hc₂eq, habove⟩ := Erdos970.Smooth1Properties_above suppν
  have hXpos : 0 < X := by linarith
  have hεpos : 0 < ε := hε.1
  set N := ⌊2 * X⌋₊ with hN
  have hM : ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n =
      ∑ n ∈ Finset.Icc 1 N, a n * (if (n : ℝ) ≤ X then 1 else 0) := by
    have hsub : Finset.Icc 1 ⌊X⌋₊ = (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ X) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff hXpos.le).mp h2
        refine ⟨⟨h1, ?_⟩, hnX⟩
        apply Nat.le_floor
        linarith
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, Nat.le_floor h3⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  rw [hM, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      |a n * (if (n : ℝ) ≤ X then 1 else 0) - a n * Erdos970.Smooth1 ν ε (n / X)| ≤
        A * (if (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X then 1 else 0) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by
      have := (Finset.mem_Icc.mp hn).1
      exact_mod_cast this
    have hnX : 0 < (n : ℝ) / X := div_pos (by linarith) hXpos
    have hS0 := Erdos970.Smooth1Nonneg νnonneg hnX hεpos
    have hS1 := Erdos970.Smooth1LeOne νnonneg mass_one hεpos hnX
    have hmu : |a n| ≤ A := hA n hn
    rw [← mul_sub, abs_mul]
    by_cases hband : (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X
    · rw [ite_eq_left hband]
      have hdiff : |(if (n : ℝ) ≤ X then (1 : ℝ) else 0) - Erdos970.Smooth1 ν ε (n / X)| ≤ 1 := by
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith
      calc |a n| * |(if (n : ℝ) ≤ X then (1 : ℝ) else 0) - Erdos970.Smooth1 ν ε (n / X)|
          ≤ A * 1 := mul_le_mul hmu hdiff (abs_nonneg _) hA0
        _ = A * 1 := rfl
    · rw [ite_eq_right hband]
      by_cases hlow : (n : ℝ) ≤ (1 - c₁ * ε) * X
      · have hnle : (n : ℝ) ≤ X := by
          have hcXpos : 0 < c₁ * ε * X := mul_pos (mul_pos hc₁ hεpos) hXpos
          have : (1 - c₁ * ε) * X = X - c₁ * ε * X := by ring
          linarith
        have hS : Erdos970.Smooth1 ν ε (n / X) = 1 := by
          apply hbelow ε (n / X) hεpos hnX
          rw [div_le_iff₀ hXpos]
          exact hlow
        rw [ite_eq_left hnle, hS]
        simp
      · push Not at hlow
        have hhigh : (1 + c₂ * ε) * X ≤ n := by
          by_contra hc
          push Not at hc
          exact hband ⟨hlow, hc⟩
        have hnX' : ¬ (n : ℝ) ≤ X := by
          have hc2Xpos : 0 < c₂ * ε * X := mul_pos (mul_pos hc₂ hεpos) hXpos
          have : (1 + c₂ * ε) * X = X + c₂ * ε * X := by ring
          intro h
          linarith
        have hS : Erdos970.Smooth1 ν ε (n / X) = 0 := by
          apply habove ε (n / X) hε
          rw [le_div_iff₀ hXpos]
          exact hhigh
        rw [ite_eq_right hnX', hS]
        simp
  calc |∑ n ∈ Finset.Icc 1 N, (a n * (if (n : ℝ) ≤ X then 1 else 0) -
          a n * Erdos970.Smooth1 ν ε (n / X))|
      ≤ ∑ n ∈ Finset.Icc 1 N, |a n * (if (n : ℝ) ≤ X then 1 else 0) -
          a n * Erdos970.Smooth1 ν ε (n / X)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N,
          A * (if (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X then (1 : ℝ) else 0) :=
        Finset.sum_le_sum hterm
    _ = A * (((Finset.Icc 1 N).filter
          (fun n : ℕ => (1 - c₁ * ε) * X < n ∧ (n : ℝ) < (1 + c₂ * ε) * X)).card : ℝ) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter]
        simp
    _ ≤ A * ((1 + c₂ * ε) * X - (1 - c₁ * ε) * X + 1) := by
        apply mul_le_mul_of_nonneg_left _ hA0
        have hc1 : c₁ * ε < 1 := by
          rw [hc₁eq]
          have hl : Real.log 2 < 1 := by
            have := Real.log_two_lt_d9
            linarith
          have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          nlinarith [hε.2]
        apply ZetaReciprocal.card_between_le
        · have : 0 ≤ 1 - c₁ * ε := by linarith
          exact mul_nonneg this hXpos.le
        · have h3 : 0 < (c₁ + c₂) * ε * X := mul_pos (mul_pos (add_pos hc₁ hc₂) hεpos) hXpos
          have : (1 + c₂ * ε) * X - (1 - c₁ * ε) * X = (c₁ + c₂) * ε * X := by ring
          linarith
    _ = A * (3 * Real.log 2 * ε * X + 1) := by
        rw [hc₁eq, hc₂eq]
        ring

theorem abs_tick_le {X : ℝ} (hX : 1 ≤ X) :
    ∀ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, |tick n| ≤ Real.log (2 * X) + 1 := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn2X : (n : ℝ) ≤ 2 * X := (Nat.le_floor_iff (by linarith)).mp h2
  have hΛ0 := vonMangoldt_nonneg (n := n)
  have hΛ : Λ n ≤ Real.log (2 * X) :=
    vonMangoldt_le_log.trans (Real.log_le_log hnpos hn2X)
  rw [tick, if_neg hn0, abs_le]
  constructor <;> linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)]

theorem sum_tick (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, tick k = wobble n := by
  have h := sum_stepCoeff n
  have h' : ∑ k ∈ Finset.Icc 1 n, ((tick k : ℝ) : ℂ) = ∑ k ∈ Finset.Icc 1 n, stepCoeff k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact tick_cast k (by have := (Finset.mem_Icc.mp hk).1; omega)
  rw [h, ← Complex.ofReal_sum] at h'
  exact_mod_cast h'

/-! ## G2: shifting the line to `Re s = σ₁ ∈ (7/8, 1]` -/

noncomputable def perronIntegrand (ν : ℝ → ℝ) (ε X : ℝ) (s : ℂ) : ℂ :=
  wobbleSeries s * 𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s * (X : ℂ) ^ s

theorem differentiableOn_perronIntegrand (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) :
    DifferentiableOn ℂ (perronIntegrand ν ε X) {s : ℂ | a < s.re} := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  intro s hs
  have hs' : a < s.re := hs
  have h1 := differentiableOn_wobbleSeries Z s hs
  have h2 : DifferentiableAt ℂ (𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ))) s :=
    Erdos970.Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩ νnonneg mass_one
      (by linarith)
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast X_pos.ne'
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (X : ℂ) ^ s) s :=
    differentiableAt_id.const_cpow (Or.inl hX0)
  exact (h1.mul h2.differentiableWithinAt).mul h3.differentiableWithinAt

theorem norm_perronIntegrand_le (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ : ℝ} (hσ₁ : a < σ₁) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ 2 →
      ‖perronIntegrand ν ε X s‖ ≤ K * (3 + |s.im|) ^ (1 / 2 : ℝ) / ‖s‖ ^ 2 := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  obtain ⟨D, hD, hzeta⟩ := wobbleSeries_subpower Z hσ₁ (δ := 1 / 2) (by norm_num)
  obtain ⟨C, hC, hmel⟩ := Erdos970.MellinOfSmooth1b diffν suppν
  refine ⟨D * (C / ε) * (X ^ σ₁ + X ^ (2 : ℝ)), by positivity, ?_⟩
  intro s hs1 hs2
  have hz := hzeta s hs1 hs2
  have hm := hmel σ₁ (by linarith) s hs1 hs2 ε εpos ε_lt_one
  have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ σ₁ + X ^ (2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos X_pos]
    rcases le_or_gt 1 X with h1 | h1
    · have := Real.rpow_le_rpow_of_exponent_le h1 hs2
      linarith [Real.rpow_nonneg X_pos.le σ₁]
    · have := Real.rpow_le_rpow_of_exponent_ge X_pos h1.le hs1
      linarith [Real.rpow_nonneg X_pos.le (2 : ℝ)]
  rw [perronIntegrand, norm_mul, norm_mul]
  have hm' : ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ ≤ (C / ε) / ‖s‖ ^ 2 := by
    calc _ ≤ C * (ε * ‖s‖ ^ 2)⁻¹ := hm
      _ = (C / ε) / ‖s‖ ^ 2 := by field_simp
  calc ‖wobbleSeries s‖ * ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ * ‖(X : ℂ) ^ s‖
      ≤ (D * (3 + |s.im|) ^ (1 / 2 : ℝ)) * ((C / ε) / ‖s‖ ^ 2) * (X ^ σ₁ + X ^ (2 : ℝ)) := by
        gcongr
    _ = D * (C / ε) * (X ^ σ₁ + X ^ (2 : ℝ)) * (3 + |s.im|) ^ (1 / 2 : ℝ) / ‖s‖ ^ 2 := by ring

theorem integrable_perronIntegrand (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ σ₀ : ℝ} (hσ₁ : a < σ₁) (hσ₁1 : σ₁ ≤ 1) (hσ₀ : σ₁ ≤ σ₀)
    (hσ₀2 : σ₀ ≤ 2) :
    Integrable (fun t : ℝ => perronIntegrand ν ε X (σ₀ + t * I)) := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  obtain ⟨K, hK, hbound⟩ := norm_perronIntegrand_le Z diffν suppν εpos ε_lt_one X_pos hσ₁
  have hcont : Continuous (fun t : ℝ => perronIntegrand ν ε X (σ₀ + t * I)) := by
    have hd := differentiableOn_perronIntegrand Z diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    have hline : Continuous (fun t : ℝ => (σ₀ : ℂ) + t * I) := by fun_prop
    refine (hd.continuousOn.comp_continuous hline fun t => ?_)
    show a < ((σ₀ : ℂ) + t * I).re
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    linarith
  have hint : Integrable (fun t : ℝ => K * ((2 * Real.sqrt 3 / σ₁ ^ 2) *
      (1 + ‖t‖) ^ (-(3 / 2 : ℝ)))) :=
    ((integrable_one_add_norm (E := ℝ) (r := 3 / 2) (by simp; norm_num)).const_mul _).const_mul K
  refine hint.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hre : ((σ₀ : ℂ) + t * I).re = σ₀ := by simp
  have him : ((σ₀ : ℂ) + t * I).im = t := by simp
  have hb := hbound (σ₀ + t * I) (by rw [hre]; exact hσ₀) (by rw [hre]; exact hσ₀2)
  rw [him] at hb
  have hnorm2 : ‖(σ₀ : ℂ) + t * I‖ ^ 2 = σ₀ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hnorm2] at hb
  calc ‖perronIntegrand ν ε X (σ₀ + t * I)‖ ≤ K * (3 + |t|) ^ (1 / 2 : ℝ) / (σ₀ ^ 2 + t ^ 2) := hb
    _ = K * ((3 + |t|) ^ (1 / 2 : ℝ) / (σ₀ ^ 2 + t ^ 2)) := by ring
    _ ≤ K * ((2 * Real.sqrt 3 / σ₁ ^ 2) * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) := by
        gcongr
        exact ZetaReciprocal.decay_aux (by linarith) hσ₁1 hσ₀

theorem horizontal_tendsto (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ σ : ℝ} (hσ₁ : a < σ₁) (hσ₁σ : σ₁ ≤ σ) (hσ2 : σ ≤ 2)
    (l : Filter ℝ) (hl : Tendsto (fun y : ℝ => |y|) l atTop) :
    Tendsto (fun y : ℝ => ∫ x in σ₁..σ, perronIntegrand ν ε X (x + y * I)) l (𝓝 0) := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  obtain ⟨K, hK, hbound⟩ := norm_perronIntegrand_le Z diffν suppν εpos ε_lt_one X_pos hσ₁
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun y : ℝ => |σ - σ₁| * (4 * K) / |y|) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ hlim
  filter_upwards [hl.eventually (eventually_ge_atTop (1 : ℝ))] with y hy
  have hbd : ∀ x ∈ Ι σ₁ σ, ‖perronIntegrand ν ε X (x + y * I)‖ ≤ 4 * K / |y| := by
    intro x hx
    rw [Set.uIoc_of_le hσ₁σ] at hx
    have hre : ((x : ℂ) + y * I).re = x := by simp
    have him : ((x : ℂ) + y * I).im = y := by simp
    have hb := hbound (x + y * I) (by rw [hre]; exact hx.1.le) (by rw [hre]; linarith [hx.2])
    rw [him] at hb
    have hn : |y| ^ 2 ≤ ‖(x : ℂ) + y * I‖ ^ 2 := by
      have := Complex.abs_im_le_norm ((x : ℂ) + y * I)
      rw [him] at this
      exact pow_le_pow_left₀ (abs_nonneg y) this 2
    have hy0 : 0 < |y| := by linarith
    have h3 : (3 + |y|) ^ (1 / 2 : ℝ) ≤ 4 * |y| := by
      have hle1 : 1 ≤ 3 + |y| := by linarith
      calc (3 + |y|) ^ (1 / 2 : ℝ) ≤ (3 + |y|) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hle1 (by norm_num)
        _ = 3 + |y| := Real.rpow_one _
        _ ≤ 4 * |y| := by linarith
    calc ‖perronIntegrand ν ε X (x + y * I)‖
        ≤ K * (3 + |y|) ^ (1 / 2 : ℝ) / ‖(x : ℂ) + y * I‖ ^ 2 := hb
      _ ≤ K * (4 * |y|) / |y| ^ 2 := by
          gcongr
      _ = 4 * K / |y| := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  calc ‖∫ x in σ₁..σ, perronIntegrand ν ε X (x + y * I)‖ ≤ 4 * K / |y| * |σ - σ₁| := this
    _ = |σ - σ₁| * (4 * K) / |y| := by ring

theorem perron_shift (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ₁ σ : ℝ} (hσ₁ : a < σ₁) (hσ₁1 : σ₁ ≤ 1) (hσ₁σ : σ₁ ≤ σ)
    (hσ2 : σ ≤ 2) :
    ∫ t : ℝ, perronIntegrand ν ε X (σ + t * I) = ∫ t : ℝ, perronIntegrand ν ε X (σ₁ + t * I) := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  set f := perronIntegrand ν ε X with hf
  have hleft := integrable_perronIntegrand Z diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    hσ₁ hσ₁1 le_rfl (by linarith)
  have hright := integrable_perronIntegrand Z diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    hσ₁ hσ₁1 hσ₁σ hσ2
  have hbot := horizontal_tendsto Z diffν suppν εpos ε_lt_one X_pos hσ₁ hσ₁σ hσ2 atBot
    tendsto_abs_atBot_atTop
  have htop := horizontal_tendsto Z diffν suppν εpos ε_lt_one X_pos hσ₁ hσ₁σ hσ2 atTop
    tendsto_abs_atTop_atTop
  have hlim := ZetaReciprocal.rectangle_tendsto_vertical hbot htop hleft hright
  have hzero : ∀ T : ℝ, Erdos970.RectangleIntegral f (σ₁ - I * T) (σ + I * T) = 0 := by
    intro T
    have hd := differentiableOn_perronIntegrand Z diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    apply integral_boundary_rect_eq_zero_of_differentiableOn f _ _
    refine hd.mono fun z hz => ?_
    have hz1 := hz.1
    simp only [sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      sub_zero, add_re, add_zero] at hz1
    show a < z.re
    rw [Set.uIcc_of_le hσ₁σ] at hz1
    linarith [hz1.1]
  have hEq : Erdos970.VerticalIntegral f σ - Erdos970.VerticalIntegral f σ₁ = 0 := by
    have h0 : Tendsto (fun (T : ℝ) ↦ Erdos970.RectangleIntegral f (σ₁ - I * T) (σ + I * T))
        atTop (𝓝 0) := by
      simp only [hzero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim h0
  have hV : Erdos970.VerticalIntegral f σ = Erdos970.VerticalIntegral f σ₁ := sub_eq_zero.mp hEq
  simp only [Erdos970.VerticalIntegral] at hV
  exact smul_right_injective ℂ I_ne_zero hV

/-! ## G3: the two envelopes on `Re s = σ₁` -/

theorem perron_envelopes (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1)
    {σ₁ : ℝ} (hσ₁ : a < σ₁) (hσ₁1 : σ₁ < 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 0 < X → ∀ t : ℝ, t ≠ 0 →
      ‖perronIntegrand ν ε X (σ₁ + t * I)‖ ≤ (A₀ * X ^ σ₁) * |t| ^ (δ - 1) ∧
      ‖perronIntegrand ν ε X (σ₁ + t * I)‖ ≤ (A₀ * X ^ σ₁ / ε) * |t| ^ (δ - 2) := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  obtain ⟨D, hD, hzeta⟩ := wobbleSeries_subpower Z hσ₁ hδ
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
  have hz : ‖wobbleSeries s‖ ≤ D * (3 + |t|) ^ δ := by
    have := hzeta s (by rw [hsre]) (by rw [hsre]; linarith)
    rwa [hsim] at this
  have hm1 : ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ ≤ 4 / ‖s‖ :=
    ZetaReciprocal.norm_mellin_smooth_le_inv diffν νnonneg suppν mass_one εpos ε_lt_one
      (by rw [hsre]; exact hσpos) (by rw [hsre]; linarith)
  have hm2 : ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ ≤ C₂ / ε / ‖s‖ ^ 2 := by
    have := hmel σ₁ hσpos s (by rw [hsre]) (by rw [hsre]; linarith) ε εpos ε_lt_one
    calc _ ≤ C₂ * (ε * ‖s‖ ^ 2)⁻¹ := this
      _ = C₂ / ε / ‖s‖ ^ 2 := by ring
  have hcore := ZetaReciprocal.envelope_core hD.le hC₂.le hσpos hσ₁1.le hδ hδ1 εpos htpos hz
    (norm_nonneg _)
    (hm1.trans (div_le_div_of_nonneg_left (by norm_num) hσpos hnorm_ge_σ))
    (hm1.trans (div_le_div_of_nonneg_left (by norm_num) htpos hnorm_ge_t))
    (hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hσpos.le hnorm_ge_σ 2)))
    (hm2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ htpos.le hnorm_ge_t 2)))
  have hfac : ‖perronIntegrand ν ε X s‖ =
      ‖wobbleSeries s‖ * ‖𝓜 (fun x ↦ (Erdos970.Smooth1 ν ε x : ℂ)) s‖ * X ^ σ₁ := by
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

/-! ## Assembly -/

noncomputable def smoothedWobbleIntegral (ν : ℝ → ℝ) (ε X : ℝ) : ℂ :=
  (1 / (2 * π) : ℂ) * ∫ t : ℝ, perronIntegrand ν ε X (((3 / 2 : ℝ) : ℂ) + t * I)

theorem continuous_perronIntegrand_line (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {X : ℝ} (X_pos : 0 < X) {σ : ℝ} (hσ : a < σ) :
    Continuous (fun t : ℝ => perronIntegrand ν ε X (σ + t * I)) := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  have hd := differentiableOn_perronIntegrand Z diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
  have hline : Continuous (fun t : ℝ => (σ : ℂ) + t * I) := by fun_prop
  refine hd.continuousOn.comp_continuous hline fun t => ?_
  show a < ((σ : ℂ) + t * I).re
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  exact hσ

/-- G1 + unsmoothing on `Re s = 3/2`, with the tick size `log(2X) + 1`. -/
theorem wobble_approx {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ} (hX : 1 ≤ X)
    {ε : ℝ} (εpos : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ‖((wobble ⌊X⌋₊ : ℝ) : ℂ) - smoothedWobbleIntegral ν ε X‖ ≤
      (Real.log (2 * X) + 1) * (3 * Real.log 2 * ε * X + 1) := by
  have X_pos : 0 < X := by linarith
  have hε : ε ∈ Ioo 0 1 := ⟨εpos, by linarith⟩
  have hG : smoothedWobbleIntegral ν ε X =
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ((tick n : ℝ) : ℂ) * Erdos970.Smooth1 ν ε (n / X) := by
    rw [smoothedWobbleIntegral]
    have := smoothedTicks_eq diffν νnonneg suppν mass_one X_pos εpos hε.2
      (σ := 3 / 2) (by norm_num) (by norm_num)
    simp only [perronIntegrand]
    rw [this, tsum_smoothedTicks_eq_sum suppν hε hε2 X_pos]
  rw [hG]
  have hA0 : 0 ≤ Real.log (2 * X) + 1 := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)]
  have hreal := sharp_sub_smoothed suppν νnonneg mass_one hε hX tick hA0 (abs_tick_le hX)
  rw [sum_tick] at hreal
  have hcast : ((wobble ⌊X⌋₊ : ℝ) : ℂ) -
      ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, ((tick n : ℝ) : ℂ) * Erdos970.Smooth1 ν ε (n / X) =
      ((wobble ⌊X⌋₊ - ∑ n ∈ Finset.Icc 1 ⌊2 * X⌋₊, tick n * Erdos970.Smooth1 ν ε (n / X) : ℝ)
        : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  exact hreal

theorem smoothedWobbleIntegral_bound (Z : ZeroFree a) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νnonneg : ∀ x > 0, 0 ≤ ν x) (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) :
    ∀ σ : ℝ, a < σ → σ < 1 → ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ X : ℝ, 1 ≤ X → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ‖smoothedWobbleIntegral ν ε X‖ ≤ D * X ^ σ * ε ^ (-δ) := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  intro σ hσ hσ1 δ hδ hδ1
  obtain ⟨A₀, hA₀, henv⟩ := perron_envelopes Z diffν νnonneg suppν mass_one hσ hσ1 hδ hδ1
  have hcδ : 0 ≤ 1 / δ + 1 / (1 - δ) :=
    add_nonneg (one_div_nonneg.mpr hδ.le) (one_div_nonneg.mpr (by linarith))
  have hπ : 0 < 1 / (2 * π) := by positivity
  refine ⟨1 / (2 * π) * (2 * A₀ * (1 / δ + 1 / (1 - δ))),
    mul_nonneg hπ.le (mul_nonneg (by positivity) hcδ), ?_⟩
  intro X hX ε εpos hε2
  have X_pos : 0 < X := by linarith
  have ε_lt_one : ε < 1 := by linarith
  have hshift := perron_shift Z diffν νnonneg suppν mass_one εpos ε_lt_one X_pos
    (σ := 3 / 2) hσ hσ1.le (by linarith) (by norm_num)
  have hcont := continuous_perronIntegrand_line Z diffν νnonneg suppν mass_one εpos ε_lt_one
    X_pos hσ
  have hA : 0 ≤ A₀ * X ^ σ := mul_nonneg hA₀ (Real.rpow_nonneg X_pos.le _)
  have hsb := FTM.SmoothedIntegral.smoothing_bound
    (f := fun t : ℝ => perronIntegrand ν ε X (σ + t * I)) hδ hδ1 εpos hA hcont
    (fun t ht => (henv ε εpos ε_lt_one X X_pos t ht).1)
    (fun t ht => (henv ε εpos ε_lt_one X X_pos t ht).2)
  have hc : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
    rw [show (1 / (2 * π) : ℂ) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hπ]
  rw [smoothedWobbleIntegral, hshift, norm_mul, hc]
  calc 1 / (2 * π) * ‖∫ t : ℝ, perronIntegrand ν ε X (σ + t * I)‖
      ≤ 1 / (2 * π) * ((2 * (A₀ * X ^ σ) * (1 / δ + 1 / (1 - δ))) * ε ^ (-δ)) :=
        mul_le_mul_of_nonneg_left hsb.2 hπ.le
    _ = 1 / (2 * π) * (2 * A₀ * (1 / δ + 1 / (1 - δ))) * X ^ σ * ε ^ (-δ) := by ring

/-- **Forward edge, any zero-free half-plane.** If `ζ` has no zeros with `Re s > a`
(`1/2 ≤ a < 1`), the realigned ring stays within `e^(n ± C n^α)` for every `α > a`. -/
theorem wobble_of_zeroFree (Z : ZeroFree a) :
    ∀ α : ℝ, a < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ α := by
  have hZa := Z.half_le
  have hZ1 := Z.lt_one
  obtain ⟨ν, diffν, νnonneg, suppν, mass_one⟩ := ZetaReciprocal.smooth_witness
  intro α hα
  set β : ℝ := (a + α) / 2 with hβ
  have hβ1 : a < β := by linarith
  set η : ℝ := α - β with hη
  have hη0 : 0 < η := by linarith
  let L : ℝ → ℝ := fun X => Real.log (2 * X) + 1
  have hL1 : ∀ X : ℝ, 1 ≤ X → 1 ≤ L X := fun X hX => by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * X by linarith)
    simp only [L]
    linarith
  obtain ⟨C, hC, hb⟩ := FTM.SmoothedIntegral.growth_of_smoothed_family
    (F := fun X : ℝ => ((wobble ⌊X⌋₊ : ℝ) : ℂ) / (L X : ℂ))
    (G := fun ε X => smoothedWobbleIntegral ν ε X / (L X : ℂ))
    (a := a) (E := 3 * Real.log 2) (K := 1) (by linarith) hZ1
    (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))) zero_le_one
    (fun X hX ε εpos hε2 => by
      have hLpos : 0 < L X := lt_of_lt_of_le one_pos (hL1 X hX)
      have h := wobble_approx diffν νnonneg suppν mass_one hX εpos hε2
      rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos,
        div_le_iff₀ hLpos]
      simp only [L] at h ⊢
      linarith)
    (fun σ hσ hσ1 δ hδ hδ1 => by
      obtain ⟨D, hD, hbd⟩ := smoothedWobbleIntegral_bound Z diffν νnonneg suppν mass_one σ hσ
        hσ1 δ hδ hδ1
      refine ⟨D, hD, fun X hX ε εpos hε2 => ?_⟩
      have hLpos : 0 < L X := lt_of_lt_of_le one_pos (hL1 X hX)
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLpos]
      calc ‖smoothedWobbleIntegral ν ε X‖ / L X ≤ ‖smoothedWobbleIntegral ν ε X‖ :=
            div_le_self (norm_nonneg _) (hL1 X hX)
        _ ≤ D * X ^ σ * ε ^ (-δ) := hbd X hX ε εpos hε2)
    β hβ1
  refine ⟨C * (Real.log 2 + 1 + 1 / η), by positivity, fun n hn => ?_⟩
  have hX : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h := hb n hX
  have hLpos : 0 < L n := lt_of_lt_of_le one_pos (hL1 n hX)
  rw [Nat.floor_natCast, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hLpos, div_le_iff₀ hLpos] at h
  have hlog : Real.log n ≤ (n : ℝ) ^ η / η := Real.log_le_rpow_div hnpos.le hη0
  have hLle : L n ≤ (Real.log 2 + 1 + 1 / η) * (n : ℝ) ^ η := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ η := Real.one_le_rpow hX hη0.le
    simp only [L]
    rw [Real.log_mul (by norm_num) hnpos.ne']
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have : (n : ℝ) ^ η / η = 1 / η * (n : ℝ) ^ η := by ring
    nlinarith
  have hpow : (n : ℝ) ^ β * (n : ℝ) ^ η = (n : ℝ) ^ α := by
    rw [← Real.rpow_add hnpos]
    congr 1
    rw [hη]
    ring
  calc |wobble n| ≤ C * (n : ℝ) ^ β * L n := h
    _ ≤ C * (n : ℝ) ^ β * ((Real.log 2 + 1 + 1 / η) * (n : ℝ) ^ η) := by
        gcongr
    _ = C * (Real.log 2 + 1 + 1 / η) * ((n : ℝ) ^ β * (n : ℝ) ^ η) := by ring
    _ = C * (Real.log 2 + 1 + 1 / η) * (n : ℝ) ^ α := by rw [hpow]

/-- The prime-only spin obeys the same exponent. -/
theorem primeWobble_of_wobble {α : ℝ} (hα : 1 / 2 < α) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ α) :
    ∀ n : ℕ, 1 ≤ n → |primeWobble n| ≤ (C + 4 / (α - 1 / 2)) * (n : ℝ) ^ α := by
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle := primeWobble_le_wobble n
  have hgap := wobble_sub_primeWobble_le hn
  set ε : ℝ := α - 1 / 2 with hε
  have hε0 : 0 < ε := by linarith
  have hlog := Real.log_le_rpow_div hn0.le hε0
  have hsq : Real.sqrt n * (n : ℝ) ^ ε = (n : ℝ) ^ α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
    congr 1
    rw [hε]
    ring
  have hsqn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hpow : 0 ≤ (n : ℝ) ^ α := by positivity
  have hgap' : wobble n - primeWobble n ≤ 4 / ε * (n : ℝ) ^ α := by
    calc wobble n - primeWobble n ≤ 2 * Real.sqrt n * Real.log n := hgap
      _ ≤ 2 * Real.sqrt n * ((n : ℝ) ^ ε / ε) := by gcongr
      _ = 2 / ε * (Real.sqrt n * (n : ℝ) ^ ε) := by field_simp
      _ = 2 / ε * (n : ℝ) ^ α := by rw [hsq]
      _ ≤ 4 / ε * (n : ℝ) ^ α := by
          gcongr
          norm_num
  have hW := hb n hn
  rw [abs_le] at hW ⊢
  constructor <;> nlinarith

/-! ## Instances: OAI's half-plane, and the Riemann hypothesis itself -/

theorem zeroFree_seven_eighths : ZeroFree (7 / 8) :=
  ⟨by norm_num, by norm_num, fun _ hs hz => OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs hz⟩

/-- **Forward edge (unconditional).** `|log lcm(1..n) - n| ≤ C n^α` for every `α > 7/8`. -/
theorem wobble_seven_eighths :
    ∀ α : ℝ, 7 / 8 < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ α :=
  wobble_of_zeroFree zeroFree_seven_eighths

theorem primeWobble_seven_eighths :
    ∀ α : ℝ, 7 / 8 < α → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |primeWobble n| ≤ C * (n : ℝ) ^ α := by
  intro α hα
  obtain ⟨C, hC, hb⟩ := wobble_seven_eighths α hα
  exact ⟨C + 4 / (α - 1 / 2), add_nonneg hC (div_nonneg (by norm_num) (by linarith)),
    primeWobble_of_wobble (by linarith) hC hb⟩

theorem zeroFree_half_of_riemannHypothesis (h : RiemannHypothesis) : ZeroFree (1 / 2) := by
  refine ⟨le_rfl, by norm_num, fun s hs hz => ?_⟩
  have htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    rw [this] at hs
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h1 : s ≠ 1 := by
    rintro rfl
    exact riemannZeta_one_ne_zero hz
  have := h s hz htriv h1
  linarith

/-- **Pedro's sentence, as a Lean equivalence.** The Riemann hypothesis holds exactly when the
match between spinning all rings and `e` wobbles by at most `C·n^(1/2+ε)` for every `ε > 0`. -/
theorem riemannHypothesis_iff_wobble :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |wobble n| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, -, hb⟩ := wobble_of_zeroFree (zeroFree_half_of_riemannHypothesis h)
      ((1 : ℝ) / 2 + ε) (by linarith)
    exact ⟨C, hb⟩
  · exact riemannHypothesis_of_wobble

/-- The same with only the prime rings spun (the primorial). -/
theorem riemannHypothesis_iff_primeWobble :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |primeWobble n| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hb⟩ := wobble_of_zeroFree (zeroFree_half_of_riemannHypothesis h)
      ((1 : ℝ) / 2 + ε) (by linarith)
    exact ⟨_, primeWobble_of_wobble (by linarith) hC hb⟩
  · exact riemannHypothesis_of_primeWobble

/-- **The wobble's exponent is the right edge of the zeros.** For `1/2 ≤ a < 1`:
`ζ` has no zeros with `Re s > a` iff the wobble is `O(n^α)` for every `α > a`. -/
theorem zeroFree_iff_wobble {a : ℝ} (ha : 1 / 2 ≤ a) (ha1 : a < 1) :
    (∀ s : ℂ, a < s.re → riemannZeta s ≠ 0) ↔
      ∀ α : ℝ, a < α → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ α := by
  constructor
  · intro hz α hα
    obtain ⟨C, -, hb⟩ := wobble_of_zeroFree ⟨ha, ha1, hz⟩ α hα
    exact ⟨C, hb⟩
  · intro hw s hs
    obtain ⟨C, hC⟩ := hw ((a + s.re) / 2) (by linarith)
    exact riemannZeta_ne_zero_of_wobble (by linarith) hC (by linarith)

#print axioms zeta_subpower_zf
#print axioms wobbleSeries_eq
#print axioms differentiableOn_wobbleSeries
#print axioms wobbleSeries_subpower
#print axioms smoothedTicks_eq
#print axioms sharp_sub_smoothed
#print axioms perron_shift
#print axioms perron_envelopes
#print axioms wobble_approx
#print axioms smoothedWobbleIntegral_bound
#print axioms wobble_of_zeroFree
#print axioms wobble_seven_eighths
#print axioms primeWobble_seven_eighths
#print axioms riemannHypothesis_iff_wobble
#print axioms riemannHypothesis_iff_primeWobble
#print axioms zeroFree_iff_wobble

end FTM.EEquationBaseline
