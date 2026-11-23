import OAI.NumberTheory.DirichletL.LogarithmicControl
import OAI.NumberTheory.DirichletL.Nonvanishing
import PrimeNumberTheoremAnd.Erdos970.ZetaBounds
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Right of 7/8, at large height, ζ and 1/ζ grow slower than any power of the height

`zeta_subpower`: for `σ₀ > 7/8` and `ε > 0` there is `D` with
`‖ζ s‖ + ‖(ζ s)⁻¹‖ ≤ D·(3 + |Im s|)^ε` whenever `σ₀ ≤ Re s ≤ 2` and `|Im s| ≥ 3`.

Ingredients (no new analytic machinery):
* OAI's abstract Borel–Carathéodory / three-circles step
  `OAI.SevenEighths.LogarithmicControl.logarithmic_control`, applied to `L = riemannZeta` on
  balls centred at `2 + it` (at `|t| ≥ 3` they miss `s = 1`, so no regularizer is needed);
* OAI's zero-free half-plane `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`;
* crude growth `‖ζ s‖ ≤ 4 + 2|Im s|` (`Re s ≥ 1/2`, `|Im s| ≥ 1`) from PNT+'s first-order formula
  `Erdos970.Zeta0EqZeta` with `N = 1` and its tail bound `Erdos970.ZetaBnd_aux1b`;
* a bounded holomorphic logarithm near `Re s = 2` from Mathlib's
  `riemannZeta_eulerProduct_exp_log`.
-/

open Complex Metric Set

namespace ZetaReciprocal

/-! ## Crude growth of ζ -/

/-- `‖ζ s‖ ≤ 4 + 2|Im s|` for `Re s ≥ 1/2` and `|Im s| ≥ 1`. -/
theorem norm_zeta_le {s : ℂ} (hσ : 1 / 2 ≤ s.re) (ht : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 + 2 * |s.im| := by
  have hσpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at ht
    simp at ht
    linarith
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hσpos
    simp at hσpos
  rw [← Erdos970.Zeta0EqZeta (N := 1) one_pos hσpos hs1, Erdos970.riemannZeta0]
  have hsum : (∑ n ∈ Finset.range (1 + 1), 1 / ((n : ℕ) : ℂ) ^ s) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [Complex.zero_cpow hs0]
  rw [hsum]
  simp only [Nat.cast_one, Complex.one_cpow]
  have hint := Erdos970.ZetaBnd_aux1b 1 le_rfl (t := s.im) hσpos
  rw [Complex.re_add_im] at hint
  simp only [Nat.cast_one, Real.one_rpow] at hint
  have h1s : 1 ≤ ‖1 - s‖ := by
    have := Complex.abs_im_le_norm (1 - s)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at this
    linarith
  have hinv : ‖(-1 : ℂ) / (1 - s)‖ ≤ 1 := by
    rw [norm_div, norm_neg, norm_one]
    exact div_le_one_of_le₀ h1s (norm_nonneg _)
  have hs_norm : ‖s‖ ≤ s.re + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s
    rwa [abs_of_pos hσpos] at this
  have hmul : ‖s * ∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      1 + 2 * |s.im| := by
    rw [norm_mul]
    calc ‖s‖ * ‖∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
        ≤ (s.re + |s.im|) * (1 / s.re) :=
          mul_le_mul hs_norm hint (norm_nonneg _) (by positivity)
      _ = 1 + |s.im| / s.re := by field_simp
      _ ≤ 1 + 2 * |s.im| := by
          have : |s.im| / s.re ≤ 2 * |s.im| := by
            rw [div_le_iff₀ hσpos]
            nlinarith [abs_nonneg s.im]
          linarith
  calc ‖1 + -1 / (1 - s) + -1 / 2 + s * ∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖(-1 : ℂ) / (1 - s)‖ + ‖(-1 : ℂ) / 2‖ +
          ‖s * ∫ x in Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ := norm_add₄_le
    _ ≤ 1 + 1 + 1 / 2 + (1 + 2 * |s.im|) := by
        gcongr
        · simp
        · simp
    _ ≤ 4 + 2 * |s.im| := by linarith

/-! ## The logarithm of the Euler product -/

/-- `Σ_p −log(1 − p^{−s})`, a logarithm of `ζ` for `Re s > 1`. -/
noncomputable def eulerLog (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))

theorem norm_prime_cpow_le {p : Nat.Primes} {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  rw [norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

theorem prime_rpow_le_half (p : Nat.Primes) : ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / 2 := by
  have hp : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  calc ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)
    _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num

theorem norm_term_le {p : Nat.Primes} {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    ‖-Complex.log (1 - ((p : ℕ) : ℂ) ^ (-s))‖ ≤ 3 / 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hw := norm_prime_cpow_le (p := p) hs
  have hhalf : ‖-(((p : ℕ) : ℂ) ^ (-s))‖ ≤ 1 / 2 := by
    rw [norm_neg]; exact hw.trans (prime_rpow_le_half p)
  rw [norm_neg, sub_eq_add_neg]
  calc ‖Complex.log (1 + -(((p : ℕ) : ℂ) ^ (-s)))‖ ≤ 3 / 2 * ‖-(((p : ℕ) : ℂ) ^ (-s))‖ :=
        Complex.norm_log_one_add_half_le_self hhalf
    _ ≤ 3 / 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [norm_neg]; gcongr

theorem summable_bound :
    Summable (fun p : Nat.Primes => 3 / 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) :=
  (Nat.Primes.summable_rpow.mpr (by norm_num)).mul_left _

theorem differentiableAt_term (p : Nat.Primes) {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    DifferentiableAt ℂ (fun w => -Complex.log (1 - ((p : ℕ) : ℂ) ^ (-w))) s := by
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have hpow : DifferentiableAt ℂ (fun w : ℂ => ((p : ℕ) : ℂ) ^ (-w)) s :=
    differentiableAt_id.neg.const_cpow (Or.inl hp0)
  have hslit : 1 - ((p : ℕ) : ℂ) ^ (-s) ∈ slitPlane := by
    rw [sub_eq_add_neg]
    apply Complex.mem_slitPlane_of_norm_lt_one
    rw [norm_neg]
    exact (norm_prime_cpow_le hs).trans_lt ((prime_rpow_le_half p).trans_lt (by norm_num))
  exact ((differentiableAt_const _).sub hpow).clog hslit |>.neg

/-- The open half-plane right of `3/2`. -/
theorem isOpen_re_gt : IsOpen {s : ℂ | 3 / 2 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem differentiableOn_eulerLog : DifferentiableOn ℂ eulerLog {s : ℂ | 3 / 2 < s.re} := by
  refine differentiableOn_tsum_of_summable_norm summable_bound ?_ isOpen_re_gt ?_
  · intro p s hs
    exact (differentiableAt_term p (le_of_lt hs)).differentiableWithinAt
  · intro p s hs
    exact norm_term_le (le_of_lt hs)

theorem exp_eulerLog {s : ℂ} (hs : 1 < s.re) : Complex.exp (eulerLog s) = riemannZeta s :=
  riemannZeta_eulerProduct_exp_log hs

theorem norm_eulerLog_le :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℂ, 3 / 2 ≤ s.re → ‖eulerLog s‖ ≤ A := by
  refine ⟨max 1 (∑' p : Nat.Primes, 3 / 2 * ((p : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))), le_max_left _ _, ?_⟩
  intro s hs
  exact (tsum_of_norm_bounded summable_bound.hasSum (fun p => norm_term_le hs)).trans
    (le_max_right _ _)

/-! ## Balls centred at `2 + it` -/

theorem re_lt_of_mem_ball {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : |z.re - c.re| < r := by
  have h := Complex.abs_re_le_norm (z - c)
  rw [mem_ball, dist_eq_norm] at hz
  simp only [Complex.sub_re] at h
  linarith

theorem im_lt_of_mem_ball {c z : ℂ} {r : ℝ} (hz : z ∈ ball c r) : |z.im - c.im| < r := by
  have h := Complex.abs_im_le_norm (z - c)
  rw [mem_ball, dist_eq_norm] at hz
  simp only [Complex.sub_im] at h
  linarith

theorem re_le_of_mem_closedBall {c z : ℂ} {r : ℝ} (hz : z ∈ closedBall c r) :
    |z.re - c.re| ≤ r := by
  have h := Complex.abs_re_le_norm (z - c)
  rw [mem_closedBall, dist_eq_norm] at hz
  simp only [Complex.sub_re] at h
  linarith

/-! ## The estimate -/

/-- **Right of 7/8 at large height, `ζ` and `1/ζ` are `O((3 + |t|)^ε)` for every `ε > 0`.** -/
theorem zeta_subpower {σ₀ : ℝ} (hσ₀ : 7 / 8 < σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → 3 ≤ |s.im| →
      ‖riemannZeta s‖ + ‖(riemannZeta s)⁻¹‖ ≤ D * (3 + |s.im|) ^ ε := by
  set e : ℝ := min ((σ₀ - 7 / 8) / 8) (1 / 2000) with he_def
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he' : e < 1 / 1000 := (min_le_right _ _).trans_lt (by norm_num)
  have h8e : 8 * e ≤ σ₀ - 7 / 8 := by
    have := min_le_left ((σ₀ - 7 / 8) / 8) (1 / 2000)
    linarith
  obtain ⟨A, hA1, hAb⟩ := norm_eulerLog_le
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
  -- L = ζ is holomorphic on the big ball: it misses s = 1 because |t| ≥ 3.
  have hdiff : DifferentiableOn ℂ riemannZeta (ball c (2 - 7 / 8 - 2 * e)) := by
    intro z hz
    have him := im_lt_of_mem_ball hz
    rw [hc_im] at him
    have hz1 : z ≠ 1 := by
      intro h
      rw [h] at him
      simp only [Complex.one_im, zero_sub, abs_neg] at him
      linarith
    exact (differentiableAt_riemannZeta hz1).differentiableWithinAt
  -- no zeros: the ball lies right of 7/8 (OAI).
  have hnz : ∀ z ∈ ball c (2 - 7 / 8 - 2 * e), riemannZeta z ≠ 0 := by
    intro z hz
    have hre := OAI.SevenEighths.LogarithmicControl.disk_re_gt (a := 7 / 8) (e := e) (t := t) hz
    exact OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re (by linarith)
  -- polynomial growth: ‖ζ z‖ ≤ C on the slightly smaller ball.
  have hpoly : ∀ z ∈ ball c (2 - 7 / 8 - 3 * e), ‖riemannZeta z‖ ≤ C ^ (1 : ℝ) := by
    intro z hz
    rw [Real.rpow_one]
    have hre := re_lt_of_mem_ball hz
    have him := im_lt_of_mem_ball hz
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
    have hb := norm_zeta_le hzre hzim1
    have ht0 : 0 ≤ |t| := abs_nonneg t
    calc ‖riemannZeta z‖ ≤ 4 + 2 * |z.im| := hb
      _ ≤ 4 + 2 * (|t| + 2) := by linarith
      _ ≤ 2 * 1 * (3 + |t|) ^ 2 := by nlinarith
  -- the logarithm near the centre.
  have hball_half : ball c (1 / 2) ⊆ {w : ℂ | 3 / 2 < w.re} := by
    intro z hz
    have := re_lt_of_mem_ball hz
    rw [hc_re] at this
    show 3 / 2 < z.re
    have := neg_abs_le (z.re - 2)
    linarith
  have hEdiff : DifferentiableOn ℂ eulerLog (ball c (1 / 2)) :=
    differentiableOn_eulerLog.mono hball_half
  have hEeq : EqOn (Complex.exp ∘ eulerLog) riemannZeta (ball c (1 / 2)) := by
    intro z hz
    have : 3 / 2 < z.re := hball_half hz
    exact exp_eulerLog (by linarith)
  have hEb : ∀ z ∈ closedBall c (49 / 100), ‖eulerLog z‖ ≤ A := by
    intro z hz
    have := re_le_of_mem_closedBall hz
    rw [hc_re] at this
    apply hAb
    have := neg_abs_le (z.re - 2)
    linarith
  have key := (hctrl (7 / 8) C riemannZeta eulerLog c (by norm_num) (by norm_num) hC hdiff hnz
    hpoly hEdiff hEeq hEb).1
  -- s sits on the closed disc of radius 2 − 7/8 − 6e.
  have hmem : s ∈ closedBall c (2 - 7 / 8 - 6 * e) := by
    have h := OAI.SevenEighths.LogarithmicControl.same_height_mem_disk (a := 7 / 8) (e := e)
      (t := t) (v := σ₀ - 7 / 8) (x := s.re) h8e (by linarith) hs2
    rw [ht_def, Complex.re_add_im] at h
    exact closedBall_subset_closedBall (by linarith) h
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

/-- **The reciprocal bound Perron needs:** `‖1/ζ(s)‖ ≤ D·(3 + |Im s|)^ε` for
`σ₀ ≤ Re s ≤ 2`, `|Im s| ≥ 3`, any `σ₀ > 7/8`, `ε > 0`. -/
theorem zeta_reciprocal_subpower {σ₀ : ℝ} (hσ₀ : 7 / 8 < σ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℂ, σ₀ ≤ s.re → s.re ≤ 2 → 3 ≤ |s.im| →
      ‖(riemannZeta s)⁻¹‖ ≤ D * (3 + |s.im|) ^ ε := by
  obtain ⟨D, hD, h⟩ := zeta_subpower hσ₀ hε
  exact ⟨D, hD, fun s h1 h2 h3 => le_trans (by linarith [norm_nonneg (riemannZeta s)])
    (h s h1 h2 h3)⟩

end ZetaReciprocal
