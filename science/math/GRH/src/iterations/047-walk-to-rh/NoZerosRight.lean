import ClassBound
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! If the class walk stays within N^(1/2+ε) for every ε, ζ has no zeros right of 1/2.
The class walk regroups 1/ζ = Σ μ(n) n^(-s) into Abel terms
  M(n) · (n^(-s) − (n+1)^(-s)),
which converge past Re s = 1, all the way down to 1/2 + ε. That continuation of
1/ζ cannot meet a zero of ζ. -/

open Complex Filter Topology Finset NoPriors ArithmeticFunction Set
open scoped Interval

/-- The gap between consecutive steps of n ↦ n^(-s) is at most |s| n^(-σ-1). -/
theorem cpow_step_bound (x : ℝ) (hx : 1 ≤ x) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  have h0 : (0 : ℝ) ∉ [[x, x + 1]] := by
    rw [Set.mem_uIcc]; intro h; rcases h with h | h <;> linarith [h.1, h.2]
  have hr : -s - 1 ≠ -1 := by intro h; apply hs0; linear_combination -h
  have hI := integral_cpow (a := x) (b := x + 1) (Or.inr ⟨hr, h0⟩)
  rw [show -s - 1 + 1 = -s by ring] at hI
  have key : (x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s) =
      s * ∫ t : ℝ in x..x + 1, (t : ℂ) ^ (-s - 1) := by
    rw [hI]; field_simp; ring
  rw [key, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + 1)
    (C := x ^ (-s.re - 1)) (f := fun t : ℝ => (t : ℂ) ^ (-s - 1)) (by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have htpos : 0 < t := by linarith [ht.1]
      rw [norm_cpow_eq_rpow_re_of_pos htpos]
      simp only [sub_re, neg_re, one_re]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) ht.1.le (by linarith))
  simpa using this

/-- The Abel terms of 1/ζ, built from the class walk. -/
noncomputable def abelTerm (n : ℕ) (s : ℂ) : ℂ :=
  (M (n + 1) : ℂ) * ((((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((n + 2 : ℕ) : ℝ) : ℂ) ^ (-s))

/-- The continuation of 1/ζ. -/
noncomputable def invZeta (s : ℂ) : ℂ := ∑' n, abelTerm n s

theorem abelTerm_differentiable (n : ℕ) : Differentiable ℂ (abelTerm n) := by
  intro s
  have h1 : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  have h2 : (((n + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
  exact ((differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))).const_mul _

section Bound

variable {a σ₀ C : ℝ} (ha : 0 < a) (haσ : a < σ₀) (hC : 0 ≤ C)
  (hM : ∀ n : ℕ, |(M (n + 1) : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ a)
include ha haσ hC hM

theorem abelTerm_bound (R : ℝ) (n : ℕ) (s : ℂ) (hs : σ₀ < s.re) (hsR : ‖s‖ < R) :
    ‖abelTerm n s‖ ≤ C * R * ((n + 1 : ℕ) : ℝ) ^ (a - σ₀ - 1) := by
  have hx : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hxpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hstep := cpow_step_bound ((n + 1 : ℕ) : ℝ) hx s (by linarith)
  rw [show (((n + 1 : ℕ) : ℝ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by push_cast; ring] at hstep
  rw [abelTerm, norm_mul, norm_intCast]
  calc |(M (n + 1) : ℝ)| * ‖(((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((n + 2 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ a) * (R * ((n + 1 : ℕ) : ℝ) ^ (-σ₀ - 1)) := by
        refine mul_le_mul (hM n) (hstep.trans ?_) (norm_nonneg _) (by positivity)
        exact mul_le_mul hsR.le (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
          (by positivity) (by linarith [norm_nonneg s])
    _ = C * R * ((n + 1 : ℕ) : ℝ) ^ (a - σ₀ - 1) := by
        rw [show a - σ₀ - 1 = a + (-σ₀ - 1) by ring, Real.rpow_add hxpos]; ring

theorem abelBound_summable (R : ℝ) :
    Summable (fun n : ℕ => C * R * ((n + 1 : ℕ) : ℝ) ^ (a - σ₀ - 1)) := by
  refine Summable.mul_left _ ?_
  have := (Real.summable_nat_rpow (p := a - σ₀ - 1)).mpr (by linarith)
  exact (summable_nat_add_iff 1).mpr this

theorem abelTerm_summable (s : ℂ) (hs : σ₀ < s.re) : Summable (fun n => abelTerm n s) :=
  Summable.of_norm_bounded (abelBound_summable ha haσ hC hM (‖s‖ + 1))
    (fun n => abelTerm_bound ha haσ hC hM _ n s hs (by linarith))

theorem invZeta_differentiableOn : DifferentiableOn ℂ invZeta {s | σ₀ < s.re} := by
  intro s hs
  set U : Set ℂ := {w | σ₀ < w.re} ∩ {w | ‖w‖ < ‖s‖ + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hd : DifferentiableOn ℂ invZeta U :=
    differentiableOn_tsum_of_summable_norm (abelBound_summable ha haσ hC hM (‖s‖ + 1))
      (fun n => (abelTerm_differentiable n).differentiableOn) hU
      (fun n w hw => abelTerm_bound ha haσ hC hM _ n w hw.1 hw.2)
  exact (hd.differentiableAt (hU.mem_nhds ⟨hs, by simp⟩)).differentiableWithinAt

end Bound

/-- Abel's regrouping, finitely: the partial sums of Σ μ(n) n^(-s). -/
theorem abel_partial (s : ℂ) (N : ℕ) :
    ∑ n ∈ range N, (moebius (n + 1) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) =
      (M N : ℂ) * (((N + 1 : ℕ) : ℝ) : ℂ) ^ (-s) + ∑ n ∈ range N, abelTerm n s := by
  induction N with
  | zero => simp [M]
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ, abelTerm]
    have hM : M (N + 1) = M N + moebius (N + 1) := by
      simp only [M]; rw [sum_Icc_succ_top (by omega)]
    rw [hM]; push_cast; ring

theorem invZeta_eq_LSeries {a C : ℝ} (ha : 0 < a) (ha1 : a < 1) (hC : 0 ≤ C)
    (hM : ∀ n : ℕ, |(M (n + 1) : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ a)
    (s : ℂ) (hs : 1 < s.re) :
    invZeta s = LSeries (fun n => (moebius n : ℂ)) s := by
  have hsum := LSeriesSummable_moebius_iff.mpr hs
  have h1 : HasSum (fun n => LSeries.term (fun n => (moebius n : ℂ)) s (n + 1))
      (LSeries (fun n => (moebius n : ℂ)) s) := by
    have := (hasSum_nat_add_iff' 1).mpr hsum.LSeriesHasSum
    simpa using this
  have hterm : ∀ n : ℕ, LSeries.term (fun n => (moebius n : ℂ)) s (n + 1) =
      (moebius (n + 1) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    intro n
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), cpow_neg, div_eq_mul_inv]
    simp
  simp_rw [hterm] at h1
  have hlim := h1.tendsto_sum_nat
  simp_rw [abel_partial] at hlim
  -- the boundary term M(N) (N+1)^(-s) tends to 0
  have hMall : ∀ N : ℕ, |(M N : ℝ)| ≤ C * ((N + 1 : ℕ) : ℝ) ^ a := by
    intro N
    rcases N with _ | N
    · simp [M]; positivity
    · refine (hM N).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) ha.le) hC)
  have hb : Tendsto (fun N : ℕ => (M N : ℂ) * (((N + 1 : ℕ) : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ => C * ((N + 1 : ℕ) : ℝ) ^ (-(s.re - a))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - a)).comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h.const_mul C
    refine squeeze_zero_norm (fun N => ?_) ht
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    rw [norm_mul, norm_intCast, norm_cpow_eq_rpow_re_of_pos hpos, neg_re]
    calc |(M N : ℝ)| * ((N + 1 : ℕ) : ℝ) ^ (-s.re)
        ≤ C * ((N + 1 : ℕ) : ℝ) ^ a * ((N + 1 : ℕ) : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hMall N) (by positivity)
      _ = C * ((N + 1 : ℕ) : ℝ) ^ (-(s.re - a)) := by
          rw [mul_assoc, ← Real.rpow_add hpos]; ring_nf
  have hT : Tendsto (fun N => ∑ n ∈ range N, abelTerm n s) atTop
      (𝓝 (LSeries (fun n => (moebius n : ℂ)) s)) := by
    have := hlim.sub hb
    simpa using this
  have hS := (abelTerm_summable (σ₀ := (1 + a) / 2) ha (by linarith) hC hM s
    (by linarith)).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hS hT

/-- (s − 1)ζ(s), with its removable singularity at 1 filled in. -/
noncomputable def zetaReg : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem zetaReg_differentiable : DifferentiableOn ℂ zetaReg univ := by
  refine (differentiableOn_compl_singleton_and_continuousAt_iff (c := 1) univ_mem).mp ⟨?_, ?_⟩
  · intro z hz
    have hz1 : z ≠ 1 := hz.2
    refine (((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz1)).congr_of_eventuallyEq
      ?_).differentiableWithinAt
    filter_upwards [eventually_ne_nhds hz1] with w hw
    simp [zetaReg, Function.update_of_ne hw]
  · exact continuousAt_update_same.mpr riemannZeta_residue_one

/-- **Walk exponent θ clears everything right of θ.** If M(N) ≪ N^(θ+ε) for every ε,
with 0 ≤ θ < 1, then ζ has no zeros with Re s > θ (other than at the pole s = 1). -/
theorem no_zeros_right_of_classTheta {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (h : ThetaBound θ M) :
    ∀ ρ : ℂ, θ < ρ.re → ρ ≠ 1 → riemannZeta ρ ≠ 0 := by
  intro ρ hρ hρ1 hz
  set ε : ℝ := min ((ρ.re - θ) / 3) ((1 - θ) / 3)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ (ρ.re - θ) / 3 := min_le_left _ _
  have hε2 : ε ≤ (1 - θ) / 3 := min_le_right _ _
  obtain ⟨C₀, hC₀⟩ := h ε hε
  set C := max C₀ 0
  set a : ℝ := θ + ε
  set σ₀ : ℝ := θ + 2 * ε
  have ha : 0 < a := by simp only [a]; linarith
  have haσ : a < σ₀ := by simp only [a, σ₀]; linarith
  have hC : 0 ≤ C := le_max_right _ _
  have hM : ∀ n : ℕ, |(M (n + 1) : ℝ)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ a := fun n =>
    (hC₀ (n + 1) (by omega)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  set H : Set ℂ := {s | σ₀ < s.re}
  have hHo : IsOpen H := isOpen_lt continuous_const continuous_re
  set F : ℂ → ℂ := fun s => invZeta s * zetaReg s - (s - 1)
  have hF : AnalyticOnNhd ℂ F H := by
    refine DifferentiableOn.analyticOnNhd ?_ hHo
    exact ((invZeta_differentiableOn ha haσ hC hM).mul
      (zetaReg_differentiable.mono (subset_univ _))).sub (differentiableOn_id.sub_const 1)
  have hρH : ρ ∈ H := by simp only [H, mem_setOf_eq, σ₀]; linarith
  set z₀ : ℂ := ((ρ.re + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ H := by simp only [H, z₀, mem_setOf_eq, ofReal_re, σ₀]; linarith
  have hFz₀ : F =ᶠ[𝓝 z₀] 0 := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by simp [z₀]; linarith)] with w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    have hinv := invZeta_eq_LSeries ha (by simp only [a]; linarith) hC hM w hw
    have hprod := LSeries_zeta_mul_Lseries_moebius hw
    rw [LSeries_zeta_eq_riemannZeta hw] at hprod
    simp only [F, zetaReg, Function.update_of_ne hw1, Pi.zero_apply, hinv]
    linear_combination (w - 1) * hprod
  have hEq := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt σ₀).isPreconnected hz₀ hFz₀ hρH
  simp only [F, zetaReg, Function.update_of_ne hρ1, hz, mul_zero, zero_sub, Pi.zero_apply,
    neg_eq_zero] at hEq
  exact hρ1 (sub_eq_zero.mp hEq)

/-- **The class walk clears the right half.** If M(N) ≪ N^(1/2+ε) for every ε,
ζ has no zeros with Re s > 1/2 (other than at the pole s = 1, excluded). -/
theorem no_zeros_right_of_classBound (h : EpsilonBound M) :
    ∀ ρ : ℂ, 1 / 2 < ρ.re → ρ ≠ 1 → riemannZeta ρ ≠ 0 :=
  no_zeros_right_of_classTheta (by norm_num) (by norm_num) h

#print axioms no_zeros_right_of_classTheta
#print axioms no_zeros_right_of_classBound
