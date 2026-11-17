import RHCore

/-!
# Monotonicity of the spin-horizon rungs in the abscissa

`J q U = ∫_0^U M(⌊e^u⌋) e^{-σ_q u} du` with `σ_q = 1/2 + 1/q`.  This file proves that
convergence of the spin horizon at one real abscissa implies convergence at every larger
abscissa (Abel's test for Laplace integrals, done by integration by parts with right
derivatives), hence that convergence of `J q` at a prime `q` implies convergence of
`J q'` at every prime `q' ≤ q` (`J_converges_of_le`).

Proof of the transfer identity (`RHMonotone.horizon_eq_damped_add_integral`): with
`δ = σ' − σ`, `u(x) = e^{-δx}` and `v = horizon σ` (continuous, with right derivative
`f x · e^{-σx}` everywhere because `f u = M(⌊e^u⌋)` is right-continuous), integration by
parts on `[0, U]` gives

  `horizon σ' U = e^{-δU} · horizon σ U + δ · ∫_0^U e^{-δv} · horizon σ v dv`.

If `horizon σ` converges it is bounded on `[0, ∞)`, so for `δ > 0` the first term tends to
`0` and the second to `δ · ∫_0^∞ e^{-δv} · horizon σ v dv` (dominated by `M e^{-δv}`).

Scope: nothing here uses more about the walk than that `f` is measurable, right-continuous
and `|f u| ≤ e^u`.  The result therefore says nothing about zeros of `ζ`; it only says
that the rungs of the ladder are nested (the set of primes at which `J q` converges is
downward closed, and the set of real abscissae of convergence is upward closed).
-/

open FTN Filter Topology MeasureTheory Set
open scoped FTN.Syntax

namespace RHMonotone

open RHBridgeProof

/-- The spin horizon at a real abscissa `σ`: `∫_0^U f u · e^{-σu} du`. -/
noncomputable def horizon (σ U : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..U, f u * Real.exp (-σ * u)

/-- `J q` is the spin horizon at the abscissa `σ_q q = 1/2 + 1/q`. -/
theorem J_eq_horizon (q : FTN.PrimeBase) : J q = horizon (σ_q q) := by
  funext U
  unfold J horizon
  exact intervalIntegral.integral_congr fun u _ => by rw [decay_grown_eq_exp]

/-- `f u = M(⌊e^u⌋)` is constant on a right-neighbourhood of every point. -/
lemma f_eventuallyEq_nhdsGE (x : ℝ) : f =ᶠ[𝓝[≥] x] fun _ => f x := by
  have hlt : Real.exp x < (⌊Real.exp x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hev : ∀ᶠ u in 𝓝 x, Real.exp u < (⌊Real.exp x⌋₊ : ℝ) + 1 :=
    Real.continuous_exp.continuousAt.eventually_lt continuousAt_const hlt
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin] with u hu hxu
  have hfl : ⌊Real.exp u⌋₊ = ⌊Real.exp x⌋₊ := by
    rw [Nat.floor_eq_iff (Real.exp_pos u).le]
    exact ⟨(Nat.floor_le (Real.exp_pos x).le).trans (Real.exp_le_exp.mpr hxu), hu⟩
  rw [f_eq_walk_exp, f_eq_walk_exp, hfl]

/-- `f` is right-continuous. -/
lemma continuousWithinAt_f_Ioi (x : ℝ) : ContinuousWithinAt f (Ioi x) x := by
  have hev : f =ᶠ[𝓝[>] x] fun _ => f x :=
    (f_eventuallyEq_nhdsGE x).filter_mono (nhdsWithin_mono x Ioi_subset_Ici_self)
  exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl

/-- The horizon integrand is interval integrable at every real abscissa. -/
lemma intervalIntegrable_f_mul_exp (σ a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => f u * Real.exp (-σ * u)) volume a b := by
  have hcont : Continuous (fun u : ℝ => Real.exp u * Real.exp (-σ * u)) := by fun_prop
  have hdom : IntervalIntegrable (fun u : ℝ => Real.exp u * Real.exp (-σ * u)) volume a b :=
    hcont.intervalIntegrable a b
  have hmeas : AEStronglyMeasurable (fun u : ℝ => f u * Real.exp (-σ * u))
      (volume.restrict (uIoc a b)) :=
    (measurable_f.mul (by fun_prop)).aestronglyMeasurable
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' hmeas (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_f_le_exp u) (Real.exp_pos _).le

lemma continuous_horizon (σ : ℝ) : Continuous (horizon σ) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_f_mul_exp σ) 0

lemma horizon_zero (σ : ℝ) : horizon σ 0 = 0 := by
  unfold horizon
  exact intervalIntegral.integral_same

/-- `horizon σ` has right derivative `f x · e^{-σx}` at every point. -/
lemma hasDerivWithinAt_horizon (σ x : ℝ) :
    HasDerivWithinAt (horizon σ) (f x * Real.exp (-σ * x)) (Ioi x) x := by
  have hmeasurable : Measurable (fun u : ℝ => f u * Real.exp (-σ * u)) :=
    measurable_f.mul (by fun_prop)
  have hmeas : StronglyMeasurableAtFilter (fun u : ℝ => f u * Real.exp (-σ * u))
      (𝓝[>] x) volume :=
    hmeasurable.stronglyMeasurable.stronglyMeasurableAtFilter
  have hcont : ContinuousWithinAt (fun u : ℝ => f u * Real.exp (-σ * u)) (Ioi x) x :=
    (continuousWithinAt_f_Ioi x).mul
      (by fun_prop : Continuous fun u : ℝ => Real.exp (-σ * u)).continuousWithinAt
  exact (intervalIntegral.integral_hasDerivWithinAt_right
    (intervalIntegrable_f_mul_exp σ 0 x) hmeas hcont).mono Ioi_subset_Ici_self

/-- A continuous real function with a finite limit at `+∞` is bounded on `[0, ∞)`. -/
lemma exists_bound_of_tendsto {g : ℝ → ℝ} (hg : Continuous g) {L : ℝ}
    (hL : Tendsto g atTop (𝓝 L)) : ∃ M : ℝ, ∀ u : ℝ, 0 ≤ u → |g u| ≤ M := by
  have hball : Metric.ball L 1 ∈ 𝓝 L := Metric.ball_mem_nhds L zero_lt_one
  rw [Filter.tendsto_atTop'] at hL
  obtain ⟨R, hR⟩ := hL (Metric.ball L 1) hball
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) (max R 0)) hg.continuousOn
  refine ⟨max C (|L| + 1), fun u hu => ?_⟩
  by_cases huR : u ≤ max R 0
  · have hCu : ‖g u‖ ≤ C := hC u ⟨hu, huR⟩
    rw [Real.norm_eq_abs] at hCu
    exact hCu.trans (le_max_left _ _)
  · have huR' : max R 0 < u := lt_of_not_ge huR
    have hRu : R ≤ u := le_trans (le_max_left R 0) huR'.le
    have hdist : dist (g u) L < 1 := hR u hRu
    rw [Real.dist_eq] at hdist
    have habs : |g u| ≤ |L| + 1 := by
      have htri : |g u| - |L| ≤ |g u - L| := abs_sub_abs_le_abs_sub (g u) L
      linarith
    exact habs.trans (le_max_right _ _)

/-- **Abscissa transfer identity** (integration by parts, valid for all real `σ, σ', U`):
`horizon σ' U = e^{-δU} · horizon σ U + δ · ∫_0^U e^{-δv} · horizon σ v dv`, `δ = σ' − σ`. -/
theorem horizon_eq_damped_add_integral (σ σ' U : ℝ) :
    horizon σ' U = Real.exp (-(σ' - σ) * U) * horizon σ U +
      (σ' - σ) * ∫ v in (0 : ℝ)..U, Real.exp (-(σ' - σ) * v) * horizon σ v := by
  set δ : ℝ := σ' - σ with hδ
  have hu : Continuous fun x : ℝ => Real.exp (-δ * x) := by fun_prop
  have hu' : Continuous fun x : ℝ => -δ * Real.exp (-δ * x) := by fun_prop
  have hderiv : ∀ x : ℝ, HasDerivAt (fun ξ : ℝ => Real.exp (-δ * ξ))
      (-δ * Real.exp (-δ * x)) x := by
    intro x
    have h1 : HasDerivAt (fun ξ : ℝ => -δ * ξ) (-δ) x := by
      simpa using (hasDerivAt_id x).const_mul (-δ)
    convert h1.exp using 1
    ring
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (a := 0) (b := U)
    (u := fun x : ℝ => Real.exp (-δ * x)) (v := horizon σ)
    (u' := fun x : ℝ => -δ * Real.exp (-δ * x))
    (v' := fun x : ℝ => f x * Real.exp (-σ * x))
    hu.continuousOn (continuous_horizon σ).continuousOn
    (fun x _ => (hderiv x).hasDerivWithinAt)
    (fun x _ => hasDerivWithinAt_horizon σ x)
    (hu'.intervalIntegrable 0 U)
    (intervalIntegrable_f_mul_exp σ 0 U)
  have hL : horizon σ' U =
      ∫ x in (0 : ℝ)..U, Real.exp (-δ * x) * (f x * Real.exp (-σ * x)) := by
    unfold horizon
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hsplit : Real.exp (-σ' * x) = Real.exp (-δ * x) * Real.exp (-σ * x) := by
      rw [← Real.exp_add]
      congr 1
      rw [hδ]
      ring
    simp only [hsplit]
    ring
  have hR : (∫ x in (0 : ℝ)..U, -δ * Real.exp (-δ * x) * horizon σ x) =
      -δ * ∫ x in (0 : ℝ)..U, Real.exp (-δ * x) * horizon σ x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring
  rw [hL, key, horizon_zero, hR]
  ring

/-- If the spin horizon converges at abscissa `σ`, it converges at every `σ' > σ`, to
`δ · ∫_0^∞ e^{-δv} · horizon σ v dv` with `δ = σ' − σ`. -/
theorem tendsto_horizon_of_lt {σ σ' : ℝ} (hσ : σ < σ') {L : ℝ}
    (hL : Tendsto (horizon σ) atTop (𝓝 L)) :
    Tendsto (horizon σ') atTop
      (𝓝 ((σ' - σ) * ∫ v in Ioi (0 : ℝ), Real.exp (-(σ' - σ) * v) * horizon σ v)) := by
  obtain ⟨M, hM⟩ := exists_bound_of_tendsto (continuous_horizon σ) hL
  have hδ : 0 < σ' - σ := sub_pos.mpr hσ
  set δ : ℝ := σ' - σ with hδdef
  have hcont : Continuous fun v : ℝ => Real.exp (-δ * v) * horizon σ v :=
    (by fun_prop : Continuous fun v : ℝ => Real.exp (-δ * v)).mul (continuous_horizon σ)
  have hint : IntegrableOn (fun v : ℝ => Real.exp (-δ * v) * horizon σ v) (Ioi 0) volume := by
    have hdom : IntegrableOn (fun v : ℝ => M * Real.exp (-δ * v)) (Ioi 0) volume :=
      (exp_neg_integrableOn_Ioi 0 hδ).const_mul M
    refine Integrable.mono' hdom hcont.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM v (le_of_lt hv)) (Real.exp_pos _).le
  have hlim2 : Tendsto (fun U : ℝ => ∫ v in (0 : ℝ)..U, Real.exp (-δ * v) * horizon σ v) atTop
      (𝓝 (∫ v in Ioi (0 : ℝ), Real.exp (-δ * v) * horizon σ v)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  have hlim1 : Tendsto (fun U : ℝ => Real.exp (-δ * U) * horizon σ U) atTop (𝓝 0) := by
    have hexp : Tendsto (fun U : ℝ => Real.exp (-δ * U)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
    have hexpM : Tendsto (fun U : ℝ => M * Real.exp (-δ * U)) atTop (𝓝 0) := by
      simpa using hexp.const_mul M
    refine squeeze_zero_norm' ?_ hexpM
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM U hU) (Real.exp_pos _).le
  have hsum := hlim1.add (hlim2.const_mul δ)
  rw [zero_add] at hsum
  refine Tendsto.congr (fun U => ?_) hsum
  exact (horizon_eq_damped_add_integral σ σ' U).symm

/-- **Abscissa monotonicity:** convergence of the spin horizon at `σ` implies convergence
at every `σ' ≥ σ`. -/
theorem horizon_converges_of_le {σ σ' : ℝ} (hσ : σ ≤ σ')
    (h : ∃ L : ℝ, Tendsto (horizon σ) atTop (𝓝 L)) :
    ∃ L' : ℝ, Tendsto (horizon σ') atTop (𝓝 L') := by
  rcases hσ.eq_or_lt with heq | hlt
  · rw [← heq]
    exact h
  · obtain ⟨L, hL⟩ := h
    exact ⟨_, tendsto_horizon_of_lt hlt hL⟩

/-- `σ_q` is antitone in the prime: a larger prime has a smaller abscissa. -/
lemma sigma_q_le_of_le {q q' : FTN.PrimeBase} (hqq : q'.val ≤ q.val) : σ_q q ≤ σ_q q' := by
  unfold σ_q
  have hq' : (0 : ℝ) < (q'.val : ℝ) := FTN.PrimeBase.cast_pos q'
  have hle : (q'.val : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hqq
  have hdiv : 1 / (q.val : ℝ) ≤ 1 / (q'.val : ℝ) := one_div_le_one_div_of_le hq' hle
  linarith

/-- `σ_q` is strictly antitone in the prime. -/
lemma sigma_q_lt_of_lt {q q' : FTN.PrimeBase} (hqq : q'.val < q.val) : σ_q q < σ_q q' := by
  unfold σ_q
  have hq' : (0 : ℝ) < (q'.val : ℝ) := FTN.PrimeBase.cast_pos q'
  have hlt : (q'.val : ℝ) < (q.val : ℝ) := by exact_mod_cast hqq
  have hdiv : 1 / (q.val : ℝ) < 1 / (q'.val : ℝ) := one_div_lt_one_div_of_lt hq' hlt
  linarith

/-- The transfer identity between two primes, in terms of `J` (valid for all `q, q', U`):
`J q' U = e^{-δU} · J q U + δ · ∫_0^U e^{-δv} · J q v dv`, `δ = σ_{q'} − σ_q`. -/
theorem J_eq_damped_add_integral (q q' : FTN.PrimeBase) (U : ℝ) :
    J q' U = Real.exp (-(σ_q q' - σ_q q) * U) * J q U +
      (σ_q q' - σ_q q) *
        ∫ v in (0 : ℝ)..U, Real.exp (-(σ_q q' - σ_q q) * v) * J q v := by
  rw [J_eq_horizon q', J_eq_horizon q]
  exact horizon_eq_damped_add_integral (σ_q q) (σ_q q') U

/-- If `J q` converges and `q' < q`, then `J q'` converges to
`δ · ∫_0^∞ e^{-δv} · J q v dv` with `δ = σ_{q'} − σ_q = 1/q' − 1/q`. -/
theorem tendsto_J_of_lt {q q' : FTN.PrimeBase} (hqq : q'.val < q.val) {L : ℝ}
    (hL : Tendsto (J q) atTop (𝓝 L)) :
    Tendsto (J q') atTop
      (𝓝 ((σ_q q' - σ_q q) *
        ∫ v in Ioi (0 : ℝ), Real.exp (-(σ_q q' - σ_q q) * v) * J q v)) := by
  rw [J_eq_horizon q] at hL
  rw [J_eq_horizon q', J_eq_horizon q]
  exact tendsto_horizon_of_lt (sigma_q_lt_of_lt hqq) hL

/-- Convergence of the spin horizon at any real abscissa `σ ≤ σ_q q` gives convergence of
`J q`. -/
theorem J_converges_of_horizon {σ : ℝ} {q : FTN.PrimeBase} (hσ : σ ≤ σ_q q)
    (h : ∃ L : ℝ, Tendsto (horizon σ) atTop (𝓝 L)) :
    ∃ L' : ℝ, Tendsto (J q) atTop (𝓝 L') := by
  rw [J_eq_horizon q]
  exact horizon_converges_of_le hσ h

end RHMonotone

/-- **Rung monotonicity:** convergence of the spin horizon at a larger prime `q` (a smaller
abscissa `σ_q = 1/2 + 1/q`) implies convergence at every smaller prime `q' ≤ q`. -/
theorem J_converges_of_le {q q' : FTN.PrimeBase} (hqq : q'.val ≤ q.val)
    (h : ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L)) : ∃ L' : ℝ, Tendsto (J q') atTop (𝓝 L') := by
  rw [RHMonotone.J_eq_horizon q] at h
  rw [RHMonotone.J_eq_horizon q']
  exact RHMonotone.horizon_converges_of_le (RHMonotone.sigma_q_le_of_le hqq) h

namespace RHMonotone

/-- The set of primes at which the spin horizon converges is downward closed, so
convergence along an unbounded set of primes gives convergence at every prime. -/
theorem J_converges_of_cofinal
    (h : ∀ n : ℕ, ∃ q : FTN.PrimeBase, n ≤ q.val ∧ ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L))
    (q' : FTN.PrimeBase) : ∃ L' : ℝ, Tendsto (J q') atTop (𝓝 L') := by
  obtain ⟨q, hle, hL⟩ := h q'.val
  exact J_converges_of_le hle hL

end RHMonotone

#print axioms RHMonotone.horizon_eq_damped_add_integral
#print axioms RHMonotone.tendsto_horizon_of_lt
#print axioms RHMonotone.horizon_converges_of_le
#print axioms RHMonotone.J_eq_damped_add_integral
#print axioms RHMonotone.tendsto_J_of_lt
#print axioms RHMonotone.J_converges_of_horizon
#print axioms RHMonotone.J_converges_of_cofinal
#print axioms J_converges_of_le
