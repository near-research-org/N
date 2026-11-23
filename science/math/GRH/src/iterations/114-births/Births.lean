import Chain

/-! **114: each birth is a step symmetry; RH as an induction over births.**

Part 1, one birth p. With x = p^(-1/2) and θ = t·log p, the birth's terms in Weil's weight are
x^k cos(kθ), k ≥ 1, and they sum to a periodic modulation P_p(θ) - 1 with

  P_p(θ) = (1 - x²)/(1 - 2x cos θ + x²) = (1 - 1/p)/|1 - p^(-1/2 - it)|²   (the Euler factor's kernel).

Proved: the sum (`birth_hasSum`, `birth_kernel`), the period 2π in θ, i.e. 2π/log p in t
(`birth_period`), the bounds (1-x)/(1+x) ≤ P_p ≤ (1+x)/(1-x) (`birth_bounds`), and that every finite
reach of the birth's terms averages to zero over one period (`birth_mean_zero`).

Part 2: RH from an induction over reach. `WindowPos L`: Weil positivity for pole-free curves supported
in [-L/2, L/2] (they see exactly the births n < e^L). `RH_of_induction`: the base (reach log 2, no
births) and the step (reach log n to log (n+1)) give RiemannHypothesis. -/

namespace N.Births

open Real N.Chain Zeta23

noncomputable section

/-- The sum of a birth's terms: Σ_k x^k cos(kθ) = (1 - x cos θ)/(1 - 2x cos θ + x²). -/
theorem birth_hasSum {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => x ^ k * Real.cos (k * θ))
      ((1 - x * Real.cos θ) / (1 - 2 * x * Real.cos θ + x ^ 2)) := by
  set z : ℂ := (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hz
  have hnorm : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx0]
    exact hx1
  have h := (hasSum_geometric_of_norm_lt_one hnorm).mapL Complex.reCLM
  have hterm : ∀ k : ℕ, Complex.reCLM (z ^ k) = x ^ k * Real.cos (k * θ) := by
    intro k
    rw [Complex.reCLM_apply, hz, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
    have : (k : ℂ) * ((θ : ℂ) * Complex.I) = ((k * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp only [hterm] at h
  convert h using 1
  rw [Complex.reCLM_apply, Complex.inv_re, Complex.normSq_apply]
  have hre : (1 - z).re = 1 - x * Real.cos θ := by
    rw [hz, Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (1 - z).im = -(x * Real.sin θ) := by
    rw [hz, Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hre, him]
  congr 1
  have := Real.sin_sq_add_cos_sq θ
  nlinarith [this]

/-- The kernel: 1 + 2 Σ_{k≥1} x^k cos(kθ) = (1 - x²)/(1 - 2x cos θ + x²). -/
def P (x θ : ℝ) : ℝ := (1 - x ^ 2) / (1 - 2 * x * Real.cos θ + x ^ 2)

lemma den_bounds {x : ℝ} (hx0 : 0 ≤ x) (θ : ℝ) :
    (1 - x) ^ 2 ≤ 1 - 2 * x * Real.cos θ + x ^ 2 ∧ 1 - 2 * x * Real.cos θ + x ^ 2 ≤ (1 + x) ^ 2 := by
  have h1 := Real.cos_le_one θ
  have h2 := Real.neg_one_le_cos θ
  constructor <;> nlinarith

theorem birth_kernel {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (θ : ℝ) :
    2 * ((1 - x * Real.cos θ) / (1 - 2 * x * Real.cos θ + x ^ 2)) - 1 = P x θ := by
  have hd : 0 < 1 - 2 * x * Real.cos θ + x ^ 2 :=
    lt_of_lt_of_le (by nlinarith) (den_bounds hx0 θ).1
  unfold P
  field_simp
  ring

/-- **The birth's rhythm:** the kernel repeats every 2π in θ (every 2π/log p in t). -/
theorem birth_period (x θ : ℝ) : P x (θ + 2 * π) = P x θ := by
  simp [P, Real.cos_add_two_pi]

/-- **Bounded:** (1 - x)/(1 + x) ≤ P ≤ (1 + x)/(1 - x). -/
theorem birth_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (θ : ℝ) :
    (1 - x) / (1 + x) ≤ P x θ ∧ P x θ ≤ (1 + x) / (1 - x) := by
  obtain ⟨hl, hu⟩ := den_bounds hx0 θ
  have hd : 0 < 1 - 2 * x * Real.cos θ + x ^ 2 := lt_of_lt_of_le (by nlinarith) hl
  have h1x : 0 < 1 - x := by linarith
  unfold P
  constructor
  · rw [div_le_div_iff₀ (by linarith) hd]
    nlinarith
  · rw [div_le_div_iff₀ hd h1x]
    nlinarith

/-- **Zero average:** at every finite reach K, the birth's terms average to zero over one rhythm. -/
theorem birth_mean_zero (x : ℝ) (K : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * π), ∑ k ∈ Finset.range K, x ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ) = 0 := by
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [intervalIntegral.integral_const_mul]
    have hc : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left (fun θ => Real.cos θ) hc, integral_cos]
    have : Real.sin (((k : ℝ) + 1) * (2 * π)) = 0 := by
      have := Real.sin_nat_mul_pi (2 * (k + 1))
      rw [← this]; congr 1; push_cast; ring
    simp [this]
  · intro k _
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

/-! ### Part 2: RH as an induction over reach -/

/-- Weil positivity at reach L: pole-free curves supported in [-L/2, L/2]. -/
def WindowPos (L : ℝ) : Prop :=
  ∀ f : ℝ → ℂ, PoleFree f → tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) → 0 ≤ (zetaZeroConfig.W f f).re

/-- **RH from the induction:** the base (reach log 2, where no birth is seen) and the step
(reach log n to log (n+1), where the birth n+1 enters if it is a prime power). -/
theorem RH_of_induction (h0 : WindowPos (Real.log 2))
    (hstep : ∀ n : ℕ, 2 ≤ n → WindowPos (Real.log n) → WindowPos (Real.log (n + 1))) :
    RiemannHypothesis := by
  have hall : ∀ n : ℕ, 2 ≤ n → WindowPos (Real.log n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact_mod_cast h0
    | succ n hn ih => exact_mod_cast hstep n hn ih
  apply GaussianConverse.RH_of_zeroSide_nonneg
  apply hbridge_proved
  intro f hf
  obtain ⟨R, hR⟩ := hf.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (2 * |R|))
  have hn2 : 2 ≤ n + 2 := by omega
  refine hall (n + 2) hn2 f hf ?_
  intro x hx
  have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
  have hlog : 2 * |R| < Real.log ((n + 2 : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    push_cast
    linarith
  have hR' : R ≤ |R| := le_abs_self R
  have hx' := abs_le.mp hb
  constructor <;> linarith

#print axioms birth_hasSum
#print axioms birth_kernel
#print axioms birth_period
#print axioms birth_bounds
#print axioms birth_mean_zero
#print axioms RH_of_induction

end
end N.Births
