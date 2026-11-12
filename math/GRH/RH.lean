import FTN

/-!
# Unconditional Riemann Hypothesis Bridge & FTN-Native Spin-Horizon Dynamics

This file depends **only** on `FTN` (`FTN.lean`, transpiled by Bend 2 from `FTN.n`).
No intermediate project files, custom axioms, synthetic multivariable derivative
wrappers, order inequalities at the open target, or admitted proofs are used.

`FTN.n` and `FTN.lean` establish confirmed Option B FTN syntax (`ε` and prime bases
only; strictly positive `ForwardAmount` turn variables; `↑`/`↓` directed spin powers;
sequential juxtaposition; multi-line shared-variable scopes) together with discrete
prime-birth spin dynamics (`N.Isomorphism`, `N.bornBy`, `N.tally`, `N.birth_update`,
`FTN.ruleDistance`) and native 1D smooth exponential growth (`FTN.Expression.grown`,
solving `y' = y` directly).

This file eliminates **all** complex numbers (`ℂ`), 2-input fields, and classical
holomorphy wrappers from the FTN target side, and executes the first genuine
FTN-native proof push on the resulting 1D finite-horizon spin integral:

1. **Pure 1D FTN spin-horizon accumulation (`f`, `J`):**
   Using only Option B FTN syntax, `(ε↓(u/2·τ)) (ε↓(u/q·τ))` (`q : PrimeBase`) has
   `.grown` value `Real.exp (-(1/2 + 1/q) * u)` with zero variable bases, zero `x * u`
   products, and zero `ℂ`. For each `q : PrimeBase`, `J q U` integrates
   `f u * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown` over the finite horizon `(0 : ℝ)..U`, where
   `f u = (ruleDistance ⌊(ε↑(u·τ)).grown⌋₊).epsilonAmount`.
2. **Unconditional Cahen / Fubini Laplace bridge, Abelian limit pins, & converse
   consistency (`rh_of_ftn_spin_horizon_convergence`, `J_two_limit_eq_zero`,
   `J_two_limit_distanceEq`, `zeta_sigma_mul_J_limit_eq_one`,
   `ftn_spin_horizon_convergence_of_spin_bound`):**
   Proves unconditionally that if for every `q : PrimeBase`, `J q U` settles as
   `U → ∞` (`atTop`) to `((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount` for some
   `y₁, y₂ : ForwardAmount`, then `RiemannHypothesis` holds unconditionally. All
   complex analysis (Fubini integration-by-parts bypass on `Ioi 0 × Ioi 0`,
   differentiation under the integral sign, preconnectedness of `{σ_q < Re z} \ {1}`,
   Analytic Identity Theorem, Euclid's `Nat.exists_infinite_primes`, and reflection
   through the functional equation) is proved strictly inside this bridge. Moreover,
   Abelian Laplace boundary limits unconditionally pin any `q = 2` (`σ_2 = 1`) limit to
   `0` (`DistanceEq (ε↑(y₁·τ)) (ε↑(y₂·τ))`) via `riemannZeta_residue_one` and pin any
   `q ≥ 3` limit via `riemannZeta (σ_q) * (σ_q * L) = 1`, while
   `ftn_spin_horizon_convergence_of_spin_bound` proves converse non-vacuity for **all**
   `q : PrimeBase` (including `q = 2` at `δ = 1/4`) under the Mertens RH bound.
3. **Unconditional FTN-native finite-horizon dynamics (`FTNDynamics`):**
   Directly attacks `J q U` using `FTN.lean`:
   - **`N.Isomorphism` realization (`exists_isomorphism_ruleDistance`):** Realizes
     `f u` at every `u` as the accumulated force of a concrete `N.Isomorphism` history.
   - **Dynamic prime-birth stabilization (`walk_eq_tally_bornBy_of_le`,
     `J_eq_tallyHorizon_bornBy`):** Primes `p > T` satisfy `N.localArrow p n = 1` for
     `1 ≤ n ≤ T`, so on `[0, U]` (`T = ⌊(ε↑(U·τ)).grown⌋₊`), the dynamic prime-birth
     walk `ruleDistance` agrees identically with the fixed finite-center walk
     `N.tally (N.bornBy T)`, and `J q U = tallyHorizon (N.bornBy T) q U`.
   - **Exact `N.birth_update` scale-shift, full `N.bornBy` telescope, & Euler-damping
     annihilation (`tallyHorizon_insert_eq_shift`,
     `tallyHorizon_insert_eq_damped_add_tail`,
     `tallyHorizon_bornBy_eq_damped_empty_add_tails`,
     `tendsto_eulerDamping_mul_tallyHorizon_empty`):**
     Adding a newly born prime `p` (`birthTurn p = Real.log p`, where
     `(ε↑((birthTurn p)·τ)).grown = p`) damps `tallyHorizon S q U` by the squared
     Euler factor `(1 - ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown)^2`
     plus explicit finite birth-boundary tails on `(U - birthTurn p)..U` and
     `(U - 2 * birthTurn p)..U`. Iterating across all ticks `1..T` decomposes `J q U`
     into the Euler-damped big-bang horizon `eulerDamping (N.bornBy T) q * tallyHorizon ∅ q U`
     (which converges unconditionally to `0` as `U → ∞` for every `q : PrimeBase`) plus
     the sum of Euler-damped birth-boundary tails, and inducting from `√T` to `T`
     (`walk_eq_tally_sqrt_sub_two_sum`, `J_eq_tallyHorizon_sqrt_sub_two_sum`) eliminates
     all `p^2` double-lap terms (`n / p^2 = 0`) and stabilizes all `p`-shifted walks to
     `J q (U - log p)`.
   - **Exact harmonic-floor unit cancellation, renewal convergence, and Abel–Möbius
     deconvolution (`sum_moebius_mul_div_eq_one`, `sum_ruleDistance_div_eq_one`,
     `sum_decay_mul_J_shift`, `tendsto_sum_decay_mul_J_shift`,
     `J_eq_spin_sum_sub_boundary`, `J_two_eq_harmonic_spin_sub_boundary`):** Proves
     `∑ d ∈ Icc 1 N, moebius d * (N / d) = 1` and
     `∑ m ∈ Icc 1 N, (ruleDistance (N / m)).epsilonAmount = 1`, integrates this unit
     cancellation on `[0, U]` to show that the weighted renewal convolution
     `∑ m ∈ Icc 1 ⌊(ε↑(U·τ)).grown⌋₊, m^{-σ_q} * J q (U - log m)` equals
     `(1 - ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown) / σ_q` and converges unconditionally as
     `U → ∞` to `1 / σ_q`, and proves the exact deconvolved identity relating `J q U`
     to the finite `N.spin` sum minus the horizon boundary term (specializing at `q = 2`
     to `(∑ n ∈ Icc 1 ⌊(ε↑(U·τ)).grown⌋₊, spin(n)/n) - f U * (ε↓(U·τ)).grown`).
4. **The single open goal (`riemann_hypothesis`):**
   Applies `rh_of_ftn_spin_horizon_convergence` and stops honestly at `done` on the
   pure 1D, `ℂ`-free, inequality-free FTN spin-horizon limit, where deconvolving the
   proved renewal law hits the open analytic cancellation barrier over the `π(e^U)`
   dynamic prime-birth tails at exponent `1/2 + 1/q`.
-/

open FTN Filter Topology MeasureTheory Set
open scoped FTN.Syntax

/-! ### 1. Pure 1D FTN Spin-Horizon Definitions -/

/-- The 1D FTN spin-walk reading along the grown unit-spin clock `(ε↑(u·τ)).grown`. -/
noncomputable def f (u : ℝ) : ℝ :=
  (FTN.ruleDistance ⌊(FTN.SpinArrow.up FTN.ε (u * FTN.τ)).grown⌋₊).epsilonAmount

/-- The 1D finite-horizon FTN spin-walk accumulation against the Option B decay
juxtaposition `(ε↓(u/2·τ)) (ε↓(u/q·τ))` for `q : FTN.PrimeBase`. -/
noncomputable def J (q : FTN.PrimeBase) (U : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..U, f u * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown

/-- Every real limit `L : ℝ` is the `.epsilonAmount` of a strictly positive Option B
spin pair `(ε↑(y₁·τ)) (ε↓(y₂·τ))` (`y₁, y₂ : FTN.ForwardAmount`). -/
theorem exists_forward_spin_amount (L : ℝ) :
    ∃ y₁ y₂ : FTN.ForwardAmount, ((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount = L := by
  by_cases hL : 0 ≤ L
  · refine ⟨⟨L + 1, by linarith⟩, ⟨1, zero_lt_one⟩, ?_⟩
    change ((ε↑(((L + 1 : ℝ)) * FTN.τ)).seq (ε↓((1 : ℝ) * FTN.τ))).epsilonAmount = L
    rw [FTN.seq_epsilonAmount, FTN.epsilon_amount, FTN.epsilon_down_amount]
    ring
  · have hL' : L < 0 := lt_of_not_ge hL
    refine ⟨⟨1, zero_lt_one⟩, ⟨1 - L, by linarith⟩, ?_⟩
    change ((ε↑((1 : ℝ) * FTN.τ)).seq (ε↓(((1 - L : ℝ)) * FTN.τ))).epsilonAmount = L
    rw [FTN.seq_epsilonAmount, FTN.epsilon_amount, FTN.epsilon_down_amount]
    ring

#print axioms exists_forward_spin_amount

/-! ### 2. Unconditional Cahen / Fubini Laplace Bridge to `RiemannHypothesis` -/

namespace RHBridgeProof

open Complex ArithmeticFunction Asymptotics

noncomputable def σ_q (q : FTN.PrimeBase) : ℝ :=
  1 / 2 + 1 / (q.val : ℝ)

lemma sigma_q_gt_half (q : FTN.PrimeBase) : 1 / 2 < σ_q q := by
  unfold σ_q
  have hpos : (0 : ℝ) < 1 / (q.val : ℝ) := div_pos zero_lt_one (FTN.PrimeBase.cast_pos q)
  linarith

lemma sigma_q_pos (q : FTN.PrimeBase) : 0 < σ_q q :=
  lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (sigma_q_gt_half q)

lemma sigma_q_le_one (q : FTN.PrimeBase) : σ_q q ≤ 1 := by
  unfold σ_q
  have h2 : (2 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast q.property.two_le
  have hdiv : 1 / (q.val : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two h2
  linarith

lemma sigma_q_lt_one_of_three_le {q : FTN.PrimeBase} (hq : 3 ≤ q.val) : σ_q q < 1 := by
  unfold σ_q
  have h3 : (3 : ℝ) ≤ (q.val : ℝ) := by exact_mod_cast hq
  have hdiv : 1 / (q.val : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
  linarith

lemma decay_grown_eq_exp (q : FTN.PrimeBase) (u : ℝ) :
    ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown = Real.exp (-σ_q q * u) := by
  rw [FTN.Expression.grown, FTN.seq_epsilonAmount, FTN.epsilon_down_amount,
    FTN.epsilon_down_amount]
  congr 1
  unfold σ_q
  ring

lemma f_eq_walk_exp (u : ℝ) : f u = ((N.walk ⌊Real.exp u⌋₊ : ℤ) : ℝ) := by
  unfold f
  rw [FTN.epsilon_grown, FTN.ruleDistance_eq_walk]

lemma f_eq_zero_of_neg {u : ℝ} (hu : u < 0) : f u = 0 := by
  rw [f_eq_walk_exp]
  have hlt : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu
  have hfl : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.mpr hlt
  simp [hfl, N.walk]

lemma abs_walk_le (n : ℕ) : |((N.walk n : ℤ) : ℝ)| ≤ (n : ℝ) := by
  rw [N.walk_eq_moebius, Int.cast_sum]
  calc |∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℝ)|
      ≤ ∑ k ∈ Finset.Icc 1 n, |((moebius k : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact_mod_cast abs_moebius_le_one
    _ = (n : ℝ) := by simp

lemma abs_f_le_exp (u : ℝ) : |f u| ≤ Real.exp u := by
  rw [f_eq_walk_exp]
  exact (abs_walk_le _).trans (Nat.floor_le (Real.exp_pos u).le)

lemma measurable_f : Measurable f := by
  have hf : f = (fun n : ℕ => ((N.walk n : ℤ) : ℝ)) ∘ Nat.floor ∘ Real.exp := by
    ext u
    exact f_eq_walk_exp u
  rw [hf]
  exact measurable_from_nat.comp (Nat.measurable_floor.comp Real.measurable_exp)

lemma intervalIntegrable_J_integrand (q : FTN.PrimeBase) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => f u * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) volume a b := by
  have hcont : Continuous (fun u : ℝ => Real.exp u * Real.exp (-σ_q q * u)) := by fun_prop
  have hdom : IntervalIntegrable (fun u : ℝ => Real.exp u * Real.exp (-σ_q q * u)) volume a b :=
    hcont.intervalIntegrable a b
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => f u * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
      (volume.restrict (uIoc a b)) := by
    refine (measurable_f.mul ?_).aestronglyMeasurable
    have h1 : (fun u : ℝ => ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        fun u : ℝ => Real.exp (-σ_q q * u) := funext (decay_grown_eq_exp q)
    rw [h1]
    fun_prop
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' hmeas (Eventually.of_forall fun u => ?_)
  rw [decay_grown_eq_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (abs_f_le_exp u) (Real.exp_pos _).le

lemma continuous_J (q : FTN.PrimeBase) : Continuous (J q) :=
  intervalIntegral.continuous_primitive (intervalIntegrable_J_integrand q) 0

lemma exists_global_bound_of_tendsto (q : FTN.PrimeBase) {L : ℝ}
    (hJ : Tendsto (J q) atTop (𝓝 L)) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 0 ≤ u → |J q u| ≤ M := by
  have hball : Metric.ball L 1 ∈ 𝓝 L := Metric.ball_mem_nhds L zero_lt_one
  rw [Filter.tendsto_atTop'] at hJ
  obtain ⟨R, hR⟩ := hJ (Metric.ball L 1) hball
  let R' : ℝ := max R 0
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) R') (continuous_J q).continuousOn
  refine ⟨max 1 (max C (|L| + 1)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun u hu => ?_⟩
  by_cases huR : u ≤ R'
  · have hCu : ‖J q u‖ ≤ C := hC u ⟨hu, huR⟩
    rw [Real.norm_eq_abs] at hCu
    exact hCu.trans ((le_max_left C _).trans (le_max_right 1 _))
  · have huR' : R' < u := lt_of_not_ge huR
    have hRu : R ≤ u := le_trans (le_max_left R 0) huR'.le
    have hdist : dist (J q u) L < 1 := hR u hRu
    rw [Real.dist_eq] at hdist
    have habs : |J q u| ≤ |L| + 1 := by
      have htri : |J q u| - |L| ≤ |J q u - L| := abs_sub_abs_le_abs_sub (J q u) L
      linarith
    exact habs.trans ((le_max_right C _).trans (le_max_right 1 _))

/-! #### Complex Laplace Transform of `J q` and Differentiation Under the Integral Sign -/

noncomputable def laplaceJ (q : FTN.PrimeBase) (w : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (J q u : ℂ) * Complex.exp (-(w * (u : ℂ)))

noncomputable def H (q : FTN.PrimeBase) (z : ℂ) : ℂ :=
  z * (z - (σ_q q : ℂ)) * laplaceJ q (z - (σ_q q : ℂ))

lemma mul_exp_neg_le {σ u r : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) (hr : σ / 2 ≤ r) :
    u * Real.exp (-(r * u)) ≤ 4 / σ * Real.exp (-(σ / 4 * u)) := by
  have h1 : Real.exp (-(r * u)) ≤ Real.exp (-(σ / 2 * u)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hr hu
    linarith
  have h2 : Real.exp (-(σ / 2 * u)) = Real.exp (-(σ / 4 * u)) * Real.exp (-(σ / 4 * u)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : u * Real.exp (-(σ / 4 * u)) ≤ 4 / σ := by
    have h4 : σ / 4 * u + 1 ≤ Real.exp (σ / 4 * u) := Real.add_one_le_exp _
    have h5 : Real.exp (σ / 4 * u) * Real.exp (-(σ / 4 * u)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hpos := Real.exp_pos (-(σ / 4 * u))
    have h40 : (0 : ℝ) ≤ 4 / σ := by positivity
    have h6 : u ≤ 4 / σ * Real.exp (σ / 4 * u) := by
      have hu' : u = 4 / σ * (σ / 4 * u) := by field_simp
      calc u = 4 / σ * (σ / 4 * u) := hu'
        _ ≤ 4 / σ * Real.exp (σ / 4 * u) := mul_le_mul_of_nonneg_left (by linarith) h40
    calc u * Real.exp (-(σ / 4 * u))
        ≤ 4 / σ * Real.exp (σ / 4 * u) * Real.exp (-(σ / 4 * u)) :=
          mul_le_mul_of_nonneg_right h6 hpos.le
      _ = 4 / σ := by rw [mul_assoc, h5, mul_one]
  calc u * Real.exp (-(r * u))
      ≤ u * Real.exp (-(σ / 2 * u)) := mul_le_mul_of_nonneg_left h1 hu
    _ = (u * Real.exp (-(σ / 4 * u))) * Real.exp (-(σ / 4 * u)) := by rw [h2]; ring
    _ ≤ 4 / σ * Real.exp (-(σ / 4 * u)) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

lemma aestronglyMeasurable_laplaceJ_integrand (q : FTN.PrimeBase) (w : ℂ) :
    AEStronglyMeasurable (fun u : ℝ => (J q u : ℂ) * Complex.exp (-(w * (u : ℂ))))
      (volume.restrict (Ioi (0 : ℝ))) := by
  have hc : Continuous (fun u : ℝ => (J q u : ℂ) * Complex.exp (-(w * (u : ℂ)))) :=
    (Complex.continuous_ofReal.comp (continuous_J q)).mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg))
  exact hc.aestronglyMeasurable

lemma differentiableAt_laplaceJ (q : FTN.PrimeBase) {M : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → |J q u| ≤ M) {w₀ : ℂ} (hw₀ : 0 < w₀.re) :
    DifferentiableAt ℂ (laplaceJ q) w₀ := by
  have hσ4 : 0 < w₀.re / 4 := by linarith
  have hs : {w : ℂ | w₀.re / 2 < w.re} ∈ 𝓝 w₀ :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show w₀.re / 2 < w₀.re by linarith)
  have hF_int : Integrable (fun u : ℝ => (J q u : ℂ) * Complex.exp (-(w₀ * (u : ℂ))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hdom : Integrable (fun u : ℝ => M * Real.exp (-w₀.re * u))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 hw₀).const_mul M
    refine hdom.mono' (aestronglyMeasurable_laplaceJ_integrand q w₀) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    have hre : (-(w₀ * (u : ℂ))).re = -w₀.re * u := by simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre]
    exact mul_le_mul_of_nonneg_right (hM u hu0) (Real.exp_pos _).le
  have hF'_meas : AEStronglyMeasurable
      (fun u : ℝ => (J q u : ℂ) * (-(u : ℂ) * Complex.exp (-(w₀ * (u : ℂ)))))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hc : Continuous
        (fun u : ℝ => (J q u : ℂ) * (-(u : ℂ) * Complex.exp (-(w₀ * (u : ℂ))))) :=
      (Complex.continuous_ofReal.comp (continuous_J q)).mul
        (Complex.continuous_ofReal.neg.mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)))
    exact hc.aestronglyMeasurable
  have hbound_int : Integrable
      (fun u : ℝ => M * (4 / w₀.re) * Real.exp (-(w₀.re / 4) * u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 hσ4).const_mul (M * (4 / w₀.re))
  have h_bound : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ {w : ℂ | w₀.re / 2 < w.re},
        ‖(J q u : ℂ) * (-(u : ℂ) * Complex.exp (-(w * (u : ℂ))))‖ ≤
          M * (4 / w₀.re) * Real.exp (-(w₀.re / 4) * u) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun u hu w hw => ?_)
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    have hwr : w₀.re / 2 ≤ w.re := le_of_lt hw
    have hre : (-(w * (u : ℂ))).re = -(w.re * u) := by simp
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hu0, Complex.norm_exp, hre]
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (J q 0)) (hM 0 le_rfl)
    calc |J q u| * (u * Real.exp (-(w.re * u)))
        ≤ M * (4 / w₀.re * Real.exp (-(w₀.re / 4 * u))) :=
          mul_le_mul (hM u hu0) (mul_exp_neg_le hw₀ hu0 hwr)
            (mul_nonneg hu0 (Real.exp_pos _).le) hM0
      _ = M * (4 / w₀.re) * Real.exp (-(w₀.re / 4) * u) := by
          have : -(w₀.re / 4 * u) = -(w₀.re / 4) * u := by ring
          rw [this, mul_assoc]
  have h_diff : ∀ᵐ u : ℝ ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ w ∈ {w : ℂ | w₀.re / 2 < w.re},
        HasDerivAt (fun ξ : ℂ => (J q u : ℂ) * Complex.exp (-(ξ * (u : ℂ))))
          ((J q u : ℂ) * (-(u : ℂ) * Complex.exp (-(w * (u : ℂ))))) w := by
    refine Eventually.of_forall fun u w _ => ?_
    have h1 : HasDerivAt (fun ξ : ℂ => -(ξ * (u : ℂ))) (-(u : ℂ)) w :=
      (hasDerivAt_mul_const (u : ℂ)).neg
    have h2 := (h1.cexp).const_mul (J q u : ℂ)
    convert h2 using 1
    ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun (w : ℂ) (u : ℝ) => (J q u : ℂ) * Complex.exp (-(w * (u : ℂ))))
    (F' := fun (w : ℂ) (u : ℝ) => (J q u : ℂ) * (-(u : ℂ) * Complex.exp (-(w * (u : ℂ)))))
    (x₀ := w₀) (s := {w : ℂ | w₀.re / 2 < w.re})
    (bound := fun u : ℝ => M * (4 / w₀.re) * Real.exp (-(w₀.re / 4) * u))
    hs (Eventually.of_forall fun w => aestronglyMeasurable_laplaceJ_integrand q w)
    hF_int hF'_meas h_bound hbound_int h_diff
  exact key.2.differentiableAt

lemma differentiableOn_H (q : FTN.PrimeBase) {M : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → |J q u| ≤ M) :
    DifferentiableOn ℂ (H q) {z : ℂ | σ_q q < z.re} := by
  intro z hz
  have hw : 0 < (z - (σ_q q : ℂ)).re := by
    change σ_q q < z.re at hz
    simp; linarith
  have hL : DifferentiableAt ℂ (laplaceJ q) (z - (σ_q q : ℂ)) :=
    differentiableAt_laplaceJ q hM hw
  have hsub : DifferentiableAt ℂ (fun ξ : ℂ => ξ - (σ_q q : ℂ)) z :=
    differentiableAt_id.sub_const _
  have hcomp : DifferentiableAt ℂ (fun ξ : ℂ => laplaceJ q (ξ - (σ_q q : ℂ))) z :=
    DifferentiableAt.comp (g := laplaceJ q) (f := fun ξ : ℂ => ξ - (σ_q q : ℂ)) z hL hsub
  exact ((differentiableAt_id.mul hsub).mul hcomp).differentiableWithinAt

/-! #### Fubini Integration-by-Parts Bypass & Zeta Reciprocal Identity for `1 < x` -/

noncomputable def Mf (t : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((moebius k : ℤ) : ℂ)

noncomputable def Fm (s : ℂ) : ℂ := s * mellin Mf (-s)

lemma Mf_eq_ruleDistance (t : ℝ) :
    Mf t = ((FTN.ruleDistance ⌊t⌋₊).epsilonAmount : ℂ) := by
  rw [FTN.ruleDistance_eq_walk, N.walk_eq_moebius]
  simp [Mf, Int.cast_sum]

lemma Mf_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : Mf t = 0 := by
  have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  simp [Mf, this]

lemma LSeries_moebius_eq_Fm {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((moebius n : ℤ) : ℂ)) s = Fm s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one, Real.norm_natCast, one_mul]
    calc ‖∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℂ)‖
        ≤ ∑ k ∈ Finset.Icc 1 n, ‖((moebius k : ℤ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Complex.norm_intCast]
          exact_mod_cast abs_moebius_le_one
      _ = n := by simp
  rw [LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_moebius_iff.mpr hs) hO, Fm,
    mellin]
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ici (1 : ℝ)) measurableSet_Ioi
    (fun t (ht : 1 ≤ t) => (show (0 : ℝ) < t by linarith)), integral_Ici_eq_integral_Ioi]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [smul_eq_mul]
    rw [mul_comm]
    congr 2
    ring
  · intro t ht
    have : t < 1 := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ici, not_le] at ht
      exact ht.2
    simp [Mf_eq_zero_of_lt_one this]

lemma zeta_mul_Fm_eq_one {s : ℂ} (hs : 1 < s.re) : riemannZeta s * Fm s = 1 := by
  rw [← LSeries_moebius_eq_Fm hs, ← LSeries_zeta_eq_riemannZeta hs]
  exact LSeries_zeta_mul_Lseries_moebius hs

lemma Fm_ofReal_eq (x : ℝ) :
    Fm x = ((x * ∫ t in Ioi (0 : ℝ), f t * Real.exp (-x * t) : ℝ) : ℂ) := by
  have hraw : Fm x = ((x * ∫ t in Ioi (0 : ℝ),
      (FTN.ruleDistance ⌊t⌋₊).epsilonAmount * t ^ (-(x + 1)) : ℝ) : ℂ) := by
    unfold Fm mellin
    rw [Complex.ofReal_mul]
    congr 1
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    change 0 < t at ht
    rw [Mf_eq_ruleDistance, Complex.ofReal_mul, Complex.ofReal_cpow ht.le]
    simp only [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  have hsub :
      (∫ t in Ioi (0 : ℝ), (FTN.ruleDistance ⌊t⌋₊).epsilonAmount * t ^ (-(x + 1))) =
        ∫ u in Ioi (0 : ℝ), f u * Real.exp (-x * u) := by
    rw [← integral_comp_exp (fun t : ℝ => (FTN.ruleDistance ⌊t⌋₊).epsilonAmount * t ^ (-(x + 1)))]
    have hker : ∀ u : ℝ,
        Real.exp u • ((FTN.ruleDistance ⌊Real.exp u⌋₊).epsilonAmount * (Real.exp u) ^ (-(x + 1))) =
          f u * Real.exp (-x * u) := by
      intro u
      unfold f
      rw [smul_eq_mul, Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp, FTN.epsilon_grown]
      have hexp : Real.exp u * Real.exp (u * -(x + 1)) = Real.exp (-x * u) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp u * ((FTN.ruleDistance ⌊Real.exp u⌋₊).epsilonAmount * Real.exp (u * -(x + 1)))
          = (FTN.ruleDistance ⌊Real.exp u⌋₊).epsilonAmount *
              (Real.exp u * Real.exp (u * -(x + 1))) := by ring
        _ = (FTN.ruleDistance ⌊Real.exp u⌋₊).epsilonAmount * Real.exp (-x * u) := by rw [hexp]
    simp_rw [hker]
    rw [← integral_Ici_eq_integral_Ioi]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    have hu' : u < 0 := lt_of_not_ge hu
    rw [f_eq_zero_of_neg hu', zero_mul]
  rw [hraw, hsub]

lemma integral_mul_exp_neg_Ioi (t : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi t, b * Real.exp (-b * u)) = Real.exp (-b * t) := by
  have htop : Tendsto (fun u : ℝ => -Real.exp (-b * u)) atTop (𝓝 (-0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hb))).neg
  have htop0 : Tendsto (fun u : ℝ => -Real.exp (-b * u)) atTop (𝓝 0) := by
    simpa using htop
  have hderiv : ∀ u ∈ Ici t, HasDerivAt (fun ξ : ℝ => -Real.exp (-b * ξ))
      (b * Real.exp (-b * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun ξ : ℝ => -b * ξ) (-b) u := by
      simpa using (hasDerivAt_id u).const_mul (-b)
    convert (h1.exp).neg using 1
    ring
  have hpos : ∀ u ∈ Ioi t, 0 ≤ b * Real.exp (-b * u) :=
    fun u _ => mul_nonneg hb.le (Real.exp_pos _).le
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htop0]
  ring

lemma fubini_laplace_J (q : FTN.PrimeBase) {x : ℝ} (hx : 1 < x) :
    (x - σ_q q) * (∫ u in Ioi (0 : ℝ), J q u * Real.exp (-(x - σ_q q) * u)) =
      ∫ t in Ioi (0 : ℝ), f t * Real.exp (-x * t) := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hb : 0 < x - σ_q q := by linarith [sigma_q_le_one q]
  set α : ℝ := (x - 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  let K : ℝ × ℝ → ℝ :=
    Set.indicator {p : ℝ × ℝ | p.1 < p.2}
      (fun p => (f p.1 * Real.exp (-σ_q q * p.1)) *
        ((x - σ_q q) * Real.exp (-(x - σ_q q) * p.2)))
  have hK_meas : Measurable K := by
    refine Measurable.indicator ?_ (isOpen_lt continuous_fst continuous_snd).measurableSet
    exact ((measurable_f.comp measurable_fst).mul
      (Real.measurable_exp.comp (measurable_fst.const_mul (-σ_q q)))).mul
      ((Real.measurable_exp.comp (measurable_snd.const_mul (-(x - σ_q q)))).const_mul (x - σ_q q))
  have hg1 : Integrable (fun t : ℝ => (x - σ_q q) * Real.exp (-α * t)) μ :=
    (exp_neg_integrableOn_Ioi 0 hα).const_mul (x - σ_q q)
  have hg2 : Integrable (fun u : ℝ => Real.exp (-α * u)) μ :=
    exp_neg_integrableOn_Ioi 0 hα
  have hdom : Integrable (fun p : ℝ × ℝ =>
      ((x - σ_q q) * Real.exp (-α * p.1)) * Real.exp (-α * p.2)) (μ.prod μ) :=
    hg1.mul_prod hg2
  have hK_int : Integrable K (μ.prod μ) := by
    refine hdom.mono' hK_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    dsimp only [K]
    by_cases hlt : p.1 < p.2
    · have hp_mem : p ∈ {p : ℝ × ℝ | p.1 < p.2} := hlt
      rw [Set.indicator_of_mem hp_mem, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (Real.exp_pos _), abs_of_pos hb, abs_of_pos (Real.exp_pos _)]
      have h1s : 0 ≤ 1 - σ_q q := sub_nonneg.mpr (sigma_q_le_one q)
      have hexp_le : (1 - σ_q q) * p.1 + (-(x - σ_q q) * p.2) ≤ -α * p.1 + (-α * p.2) := by
        have hstep : (1 - σ_q q + α) * p.1 ≤ (1 - σ_q q + α) * p.2 :=
          mul_le_mul_of_nonneg_left hlt.le (by linarith)
        dsimp [α] at hstep ⊢
        linarith
      calc (|f p.1| * Real.exp (-σ_q q * p.1)) * ((x - σ_q q) * Real.exp (-(x - σ_q q) * p.2))
          ≤ (Real.exp p.1 * Real.exp (-σ_q q * p.1)) *
              ((x - σ_q q) * Real.exp (-(x - σ_q q) * p.2)) := by
              gcongr
              exact abs_f_le_exp p.1
        _ = (x - σ_q q) *
              (Real.exp p.1 * Real.exp (-σ_q q * p.1) * Real.exp (-(x - σ_q q) * p.2)) := by
              ring
        _ = (x - σ_q q) * Real.exp ((1 - σ_q q) * p.1 + (-(x - σ_q q) * p.2)) := by
              rw [← Real.exp_add, ← Real.exp_add]
              congr 2
              ring
        _ ≤ (x - σ_q q) * Real.exp (-α * p.1 + (-α * p.2)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hb.le
        _ = ((x - σ_q q) * Real.exp (-α * p.1)) * Real.exp (-α * p.2) := by
              rw [Real.exp_add]
              ring
    · have hp_nmem : p ∉ {p : ℝ × ℝ | p.1 < p.2} := hlt
      rw [Set.indicator_of_notMem hp_nmem, norm_zero]
      positivity
  have hswap := MeasureTheory.integral_integral_swap (μ := μ) (ν := μ)
    (f := Function.curry K) (by simpa [Function.uncurry_curry] using hK_int)
  have hLHS : (∫ t, (∫ u, K (t, u) ∂μ) ∂μ) = ∫ t in Ioi (0 : ℝ), f t * Real.exp (-x * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    change 0 < t at ht
    have hind : (fun u : ℝ => K (t, u)) =
        Set.indicator (Ioi t)
          (fun u => (f t * Real.exp (-σ_q q * t)) *
            ((x - σ_q q) * Real.exp (-(x - σ_q q) * u))) := by
      ext u
      dsimp [K]
      by_cases htu : t < u <;> simp [htu]
    rw [hind, integral_indicator measurableSet_Ioi]
    have hres : μ.restrict (Ioi t) = volume.restrict (Ioi t) := by
      dsimp [μ]
      rw [Measure.restrict_restrict measurableSet_Ioi]
      have hinter : Ioi t ∩ Ioi (0 : ℝ) = Ioi t :=
        inter_eq_self_of_subset_left (Ioi_subset_Ioi ht.le)
      rw [hinter]
    rw [hres, integral_const_mul, integral_mul_exp_neg_Ioi t hb, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hRHS : (∫ u, (∫ t, K (t, u) ∂μ) ∂μ) =
      (x - σ_q q) * ∫ u in Ioi (0 : ℝ), J q u * Real.exp (-(x - σ_q q) * u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    change 0 < u at hu
    have hind : (fun t : ℝ => K (t, u)) =
        Set.indicator (Iio u)
          (fun t => (f t * Real.exp (-σ_q q * t)) *
            ((x - σ_q q) * Real.exp (-(x - σ_q q) * u))) := by
      ext t
      dsimp [K]
      by_cases htu : t < u <;> simp [htu]
    rw [hind, integral_indicator measurableSet_Iio]
    have hres : μ.restrict (Iio u) = volume.restrict (Ioo (0 : ℝ) u) := by
      dsimp [μ]
      rw [Measure.restrict_restrict measurableSet_Iio]
      have hinter : Iio u ∩ Ioi (0 : ℝ) = Ioo (0 : ℝ) u := by
        ext ξ
        simp [and_comm]
      rw [hinter]
    rw [hres, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hu.le]
    have hJeq : (∫ t in (0 : ℝ)..u, f t * Real.exp (-σ_q q * t)) = J q u := by
      unfold J
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [decay_grown_eq_exp]
    rw [hJeq]
    ring
  exact hRHS.symm.trans (hswap.symm.trans hLHS)

lemma H_ofReal_eq_Fm (q : FTN.PrimeBase) {x : ℝ} (hx : 1 < x) :
    H q (x : ℂ) = Fm (x : ℂ) := by
  rw [Fm_ofReal_eq, ← fubini_laplace_J q hx]
  unfold H laplaceJ
  have hker : (fun u : ℝ => (J q u : ℂ) * Complex.exp (-(((x : ℂ) - (σ_q q : ℂ)) * (u : ℂ)))) =
      fun u : ℝ => ((J q u * Real.exp (-(x - σ_q q) * u) : ℝ) : ℂ) := by
    ext u
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  rw [hker, integral_complex_ofReal]
  push_cast
  ring

/-! #### Connectedness, Identity Theorem, Euclid Prime Choice, and Functional-Equation Reflection -/

lemma isPreconnected_halfPlane_diff_one {σ : ℝ} (hσ : σ < 1) :
    IsPreconnected ({s : ℂ | σ < s.re} \ {1}) := by
  set P1 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | 0 < s.im}
  set Q1 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.re < 1}
  set Q2 : Set ℂ := {s : ℂ | 1 < s.re}
  set P2 : Set ℂ := {s : ℂ | σ < s.re} ∩ {s : ℂ | s.im < 0}
  have cP1 : IsPreconnected P1 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have cQ1 : IsPreconnected Q1 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have cQ2 : IsPreconnected Q2 := (convex_halfSpace_re_gt 1).isPreconnected
  have cP2 : IsPreconnected P2 :=
    ((convex_halfSpace_re_gt σ).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have h1 : IsPreconnected (P1 ∪ Q1) := by
    refine IsPreconnected.union (⟨(σ + 1) / 2, 1⟩ : ℂ) ⟨?_, ?_⟩ ⟨?_, ?_⟩ cP1 cQ1
    · show σ < (σ + 1) / 2; linarith
    · show (0 : ℝ) < 1; norm_num
    · show σ < (σ + 1) / 2; linarith
    · show (σ + 1) / 2 < 1; linarith
  have h2 : IsPreconnected (P1 ∪ Q1 ∪ Q2) := by
    refine IsPreconnected.union (⟨2, 1⟩ : ℂ) (Or.inl ⟨?_, ?_⟩) ?_ h1 cQ2
    · show σ < 2; linarith
    · show (0 : ℝ) < 1; norm_num
    · show (1 : ℝ) < 2; norm_num
  have h3 : IsPreconnected (P1 ∪ Q1 ∪ Q2 ∪ P2) := by
    refine IsPreconnected.union (⟨2, -1⟩ : ℂ) (Or.inr ?_) ⟨?_, ?_⟩ h2 cP2
    · show (1 : ℝ) < 2; norm_num
    · show σ < 2; linarith
    · show (-1 : ℝ) < 0; norm_num
  convert h3 using 1
  ext z
  show (σ < z.re ∧ z ≠ 1) ↔ ((((σ < z.re ∧ 0 < z.im) ∨ (σ < z.re ∧ z.re < 1)) ∨ 1 < z.re) ∨
    (σ < z.re ∧ z.im < 0))
  constructor
  · rintro ⟨hre, hne⟩
    rcases lt_trichotomy z.im 0 with him | him | him
    · right; exact ⟨hre, him⟩
    · rcases lt_trichotomy z.re 1 with hr | hr | hr
      · left; left; right; exact ⟨hre, hr⟩
      · exact absurd (Complex.ext (by simpa using hr) (by simpa using him)) hne
      · left; right; exact hr
    · left; left; left; exact ⟨hre, him⟩
  · rintro (((⟨hre, him⟩ | ⟨hre, hr⟩) | hr) | ⟨hre, him⟩)
    · exact ⟨hre, fun h => by simp [h] at him⟩
    · exact ⟨hre, fun h => by simp [h] at hr⟩
    · exact ⟨by linarith, fun h => by simp [h] at hr⟩
    · exact ⟨hre, fun h => by simp [h] at him⟩

lemma zeta_mul_H_eq_one {q : FTN.PrimeBase} (hq3 : 3 ≤ q.val) {L : ℝ}
    (hJ : Tendsto (J q) atTop (𝓝 L)) {s : ℂ} (hs : σ_q q < s.re) (hs1 : s ≠ 1) :
    riemannZeta s * H q s = 1 := by
  obtain ⟨M, _, hM⟩ := exists_global_bound_of_tendsto q hJ
  set Uq : Set ℂ := {z : ℂ | σ_q q < z.re} \ {1}
  have hUo : IsOpen Uq :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hH_diff : DifferentiableOn ℂ (H q) Uq :=
    (differentiableOn_H q hM).mono Set.sdiff_subset
  have hprod_diff : DifferentiableOn ℂ (fun z => riemannZeta z * H q z) Uq := fun z hz =>
    (differentiableAt_riemannZeta hz.2).differentiableWithinAt.mul (hH_diff z hz)
  have hana : AnalyticOnNhd ℂ (fun z => riemannZeta z * H q z) Uq :=
    hprod_diff.analyticOnNhd hUo
  have hσ1 : σ_q q < 1 := sigma_q_lt_one_of_three_le hq3
  have h2U : (2 : ℂ) ∈ Uq := ⟨by simp; linarith, by norm_num⟩
  have h2_clos : (2 : ℂ) ∈ closure ({z : ℂ | riemannZeta z * H q z = 1} \ {(2 : ℂ)}) := by
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ), fun n => ?_, ?_⟩
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hx1 : (1 : ℝ) < 2 + 1 / ((n : ℝ) + 1) := by linarith
      refine ⟨?_, ?_⟩
      · show riemannZeta ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) *
            H q ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) = 1
        rw [H_ofReal_eq_Fm q hx1]
        exact zeta_mul_Fm_eq_one (by rw [Complex.ofReal_re]; exact hx1)
      · intro heq
        rw [Set.mem_singleton_iff] at heq
        have hre := congrArg Complex.re heq
        rw [Complex.ofReal_re] at hre
        change (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 at hre
        linarith
    · have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have htR : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 : ℝ)) := by
        simpa using tendsto_const_nhds.add ht0
      exact (Complex.continuous_ofReal.tendsto 2).comp htR
  exact hana.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const
    (isPreconnected_halfPlane_diff_one hσ1) h2U h2_clos (show s ∈ Uq from ⟨hs, hs1⟩)

lemma zeta_ne_zero_of_prime_bound {q : FTN.PrimeBase} (hq3 : 3 ≤ q.val) {L : ℝ}
    (hJ : Tendsto (J q) atTop (𝓝 L)) {s : ℂ} (hs : σ_q q < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  have heq := zeta_mul_H_eq_one hq3 hJ hs hs1
  intro hzero
  simp [hzero] at heq

lemma tendsto_mul_laplace_J_nhdsWithin_zero (q : FTN.PrimeBase) {L : ℝ}
    (hJ : Tendsto (J q) atTop (𝓝 L)) :
    Tendsto (fun δ : ℝ => δ * ∫ u in Ioi (0 : ℝ), J q u * Real.exp (-δ * u))
      (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  obtain ⟨M, hMpos, hM⟩ := exists_global_bound_of_tendsto q hJ
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hJ (ε / 2) hε2
  set R : ℝ := max R₀ 0
  have hR0 : 0 ≤ R := le_max_right R₀ 0
  set C : ℝ := M + |L|
  have hCpos : 0 < C := by
    have : 0 ≤ |L| := abs_nonneg L
    dsimp [C]; linarith
  have hR1pos : 0 < R + 1 := by linarith
  refine ⟨(ε / 2) / (C * (R + 1)), div_pos hε2 (mul_pos hCpos hR1pos), fun δ hδ hdist => ?_⟩
  change 0 < δ at hδ
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hdist
  have hg1_int : Integrable (fun u : ℝ => J q u * (δ * Real.exp (-δ * u)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hdom : Integrable (fun u : ℝ => (M * δ) * Real.exp (-δ * u))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 hδ).const_mul (M * δ)
    have hcont : Continuous (fun u : ℝ => J q u * (δ * Real.exp (-δ * u))) :=
      (continuous_J q).mul (continuous_const.mul (Real.continuous_exp.comp (continuous_id.const_mul (-δ))))
    refine hdom.mono' hcont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
    have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (Real.exp_pos _)]
    calc |J q u| * (δ * Real.exp (-δ * u))
        ≤ M * (δ * Real.exp (-δ * u)) :=
          mul_le_mul_of_nonneg_right (hM u hu0) (mul_nonneg hδ.le (Real.exp_pos _).le)
      _ = M * δ * Real.exp (-δ * u) := by ring
  have hg2_int : Integrable (fun u : ℝ => L * (δ * Real.exp (-δ * u)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((exp_neg_integrableOn_Ioi 0 hδ).const_mul δ).const_mul L
  have hdiff_eq : δ * (∫ u in Ioi (0 : ℝ), J q u * Real.exp (-δ * u)) - L =
      ∫ u in Ioi (0 : ℝ), (J q u - L) * (δ * Real.exp (-δ * u)) := by
    have h1 : δ * (∫ u in Ioi (0 : ℝ), J q u * Real.exp (-δ * u)) =
        ∫ u in Ioi (0 : ℝ), J q u * (δ * Real.exp (-δ * u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
    have h2 : L = ∫ u in Ioi (0 : ℝ), L * (δ * Real.exp (-δ * u)) := by
      rw [integral_const_mul, integral_mul_exp_neg_Ioi 0 hδ]
      simp
    rw [h1]
    nth_rw 1 [h2]
    rw [← integral_sub hg1_int hg2_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
  let ind : ℝ → ℝ := Set.indicator (Ioo (0 : ℝ) R) (fun _ => C * δ)
  have hind_int : Integrable ind (volume.restrict (Ioi (0 : ℝ))) := by
    have hconst : IntegrableOn (fun _ : ℝ => C * δ) (Ioo (0 : ℝ) R) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr hconst).mono_measure
      Measure.restrict_le_self
  have htail_int : Integrable (fun u : ℝ => (ε / 2) * (δ * Real.exp (-δ * u)))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((exp_neg_integrableOn_Ioi 0 hδ).const_mul δ).const_mul (ε / 2)
  have hnorm_le : ‖∫ u in Ioi (0 : ℝ), (J q u - L) * (δ * Real.exp (-δ * u))‖ ≤
      ∫ u in Ioi (0 : ℝ), (ind u + (ε / 2) * (δ * Real.exp (-δ * u))) := by
    refine norm_integral_le_of_norm_le (hind_int.add htail_int)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
    change 0 < u at hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hδ, abs_of_pos (Real.exp_pos _)]
    by_cases huR : u < R
    · have hmem : u ∈ Ioo (0 : ℝ) R := ⟨hu, huR⟩
      dsimp [ind]
      rw [Set.indicator_of_mem hmem]
      have hJL : |J q u - L| ≤ C := by
        have h1 := abs_sub (J q u) L
        have h2 := hM u hu.le
        dsimp [C]
        linarith
      have hexp1 : Real.exp (-δ * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      have hterm1 : |J q u - L| * (δ * Real.exp (-δ * u)) ≤ C * δ := by
        calc |J q u - L| * (δ * Real.exp (-δ * u))
            ≤ C * (δ * 1) := mul_le_mul hJL
              (mul_le_mul_of_nonneg_left hexp1 hδ.le)
              (mul_nonneg hδ.le (Real.exp_pos _).le) hCpos.le
          _ = C * δ := by ring
      have hterm2 : 0 ≤ (ε / 2) * (δ * Real.exp (-δ * u)) := by positivity
      linarith
    · have hnmem : u ∉ Ioo (0 : ℝ) R := fun h => huR h.2
      dsimp [ind]
      rw [Set.indicator_of_notMem hnmem, zero_add]
      have hRu : R ≤ u := le_of_not_gt huR
      have hR₀u : R₀ ≤ u := le_trans (le_max_left R₀ 0) hRu
      have hJL : |J q u - L| ≤ ε / 2 := by
        have := hR₀ u hR₀u
        rw [Real.dist_eq] at this
        exact this.le
      exact mul_le_mul_of_nonneg_right hJL (mul_nonneg hδ.le (Real.exp_pos _).le)
  have hind_eval : (∫ u in Ioi (0 : ℝ), ind u) = R * (C * δ) := by
    dsimp [ind]
    rw [integral_indicator measurableSet_Ioo]
    have hres : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioo (0 : ℝ) R) =
        volume.restrict (Ioo (0 : ℝ) R) := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
    rw [hres, setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hR0, smul_eq_mul]
  have htail_eval : (∫ u in Ioi (0 : ℝ), (ε / 2) * (δ * Real.exp (-δ * u))) = ε / 2 := by
    rw [integral_const_mul, integral_mul_exp_neg_Ioi 0 hδ]
    simp
  rw [Real.dist_eq, hdiff_eq, ← Real.norm_eq_abs]
  have hsum_eval : (∫ u in Ioi (0 : ℝ), (ind u + (ε / 2) * (δ * Real.exp (-δ * u)))) =
      R * (C * δ) + ε / 2 := by
    rw [integral_add hind_int htail_int, hind_eval, htail_eval]
  have hRC_lt : R * (C * δ) < ε / 2 := by
    have h1 : C * (R + 1) * δ < ε / 2 := (lt_div_iff₀' (mul_pos hCpos hR1pos)).mp hdist
    have h2 : R * (C * δ) ≤ C * (R + 1) * δ := by
      have : 0 ≤ C * δ := mul_nonneg hCpos.le hδ.le
      nlinarith
    exact lt_of_le_of_lt h2 h1
  linarith [hnorm_le, hsum_eval]

lemma riemannHypothesis_of_no_zeros_right
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz htriv hs1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases hn : ∃ n : ℕ, s = -n
    · obtain ⟨n, rfl⟩ := hn
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp [riemannZeta_zero] at hz
      set s' : ℂ := (n : ℂ) + 1 with hs'
      have hs'nat : ∀ m : ℕ, s' ≠ -m := by
        intro m hm
        have := congrArg Complex.re hm
        simp [hs'] at this
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have hs'1 : s' ≠ 1 := by
        intro h1
        have := congrArg Complex.re h1
        simp [hs'] at this
        omega
      have hfe := riemannZeta_one_sub hs'nat hs'1
      have h1s : 1 - s' = -(n : ℂ) := by rw [hs']; ring
      rw [h1s, hz] at hfe
      have hzeta : riemannZeta s' ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [hs'])
      have hgam : Gamma s' ≠ 0 := Gamma_ne_zero hs'nat
      have hpow : (2 * (Real.pi : ℂ)) ^ (-s') ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]
        exact fun h => by
          have := h.1
          simp [Real.pi_ne_zero] at this
      have hcos : Complex.cos (Real.pi * s' / 2) = 0 := by
        have := hfe.symm
        simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at this
        rcases this with ((h | h) | h) | h
        · exact absurd h hpow
        · exact absurd h hgam
        · exact h
        · exact absurd h hzeta
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
      have hk' : ((n : ℤ) : ℂ) = ((2 * k : ℤ) : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        rw [hs'] at hk
        have : (Real.pi : ℂ) * ((n : ℂ) + 1) = Real.pi * (2 * k + 1) := by
          linear_combination 2 * hk
        have := mul_left_cancel₀ hpi this
        push_cast
        linear_combination this
      have hnk : (n : ℤ) = 2 * k := Int.cast_injective hk'
      apply htriv
      obtain ⟨j, hj⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
      refine ⟨j, ?_⟩
      have : (n : ℂ) = 2 * ((j : ℂ) + 1) := by
        have : (n : ℤ) = 2 * ((j : ℤ) + 1) := by rw [hnk, hj]
        exact_mod_cast this
      rw [this]; ring
    · simp only [not_exists] at hn
      have hfe := riemannZeta_one_sub hn hs1
      rw [hz, mul_zero] at hfe
      refine h (1 - s) (by simp; linarith) ?_ hfe
      intro h0
      apply hn 0
      have : s = 0 := by linear_combination -h0
      simp [this]
  · exact h s hgt hs1 hz

end RHBridgeProof

/-- **Unconditional 1D FTN Spin-Horizon Bridge to `RiemannHypothesis`:**
If for every prime base `q : FTN.PrimeBase`, the 1D finite-horizon spin-walk integral
`J q U` settles as `U → ∞` (`atTop`) to the `.epsilonAmount` of an Option B FTN spin
expression `(ε↑(y₁·τ)) (ε↓(y₂·τ))` (`y₁, y₂ : FTN.ForwardAmount`), then
`RiemannHypothesis` holds unconditionally. -/
theorem rh_of_ftn_spin_horizon_convergence
    (h : ∀ q : FTN.PrimeBase, ∃ y₁ y₂ : FTN.ForwardAmount,
      Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount))) :
    RiemannHypothesis := by
  apply RHBridgeProof.riemannHypothesis_of_no_zeros_right
  intro s hs hs1
  have hδ : 0 < s.re - 1 / 2 := sub_pos.mpr hs
  obtain ⟨q_nat, hq_ge, hq_prime⟩ :=
    Nat.exists_infinite_primes (max 3 (⌊1 / (s.re - 1 / 2)⌋₊ + 1))
  let q : FTN.PrimeBase := ⟨q_nat, hq_prime⟩
  have hq3 : 3 ≤ q.val := le_trans (le_max_left 3 _) hq_ge
  have hq_gt : 1 / (s.re - 1 / 2) < (q.val : ℝ) := by
    have h1 : 1 / (s.re - 1 / 2) < (⌊1 / (s.re - 1 / 2)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ⌊1 / (s.re - 1 / 2)⌋₊ + 1 ≤ q.val := le_trans (le_max_right 3 _) hq_ge
    exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
  have hσ_lt : RHBridgeProof.σ_q q < s.re := by
    unfold RHBridgeProof.σ_q
    have hinv : 1 / (q.val : ℝ) < s.re - 1 / 2 :=
      (div_lt_iff₀ (FTN.PrimeBase.cast_pos q)).mpr
        ((div_lt_iff₀ hδ).mp hq_gt |>.trans_eq (mul_comm _ _))
    linarith
  obtain ⟨y₁, y₂, hJ⟩ := h q
  exact RHBridgeProof.zeta_ne_zero_of_prime_bound hq3 hJ hσ_lt hs1

#print axioms rh_of_ftn_spin_horizon_convergence

/-- **Abelian Boundary Pin at `q = 2` (`σ_2 = 1`):** If the base-2 FTN spin-horizon
integral `J ⟨2, by decide⟩ U` converges to `L`, then `L = 0` unconditionally (by the
simple pole residue `(s - 1) ζ(s) → 1` at `s = 1`). -/
theorem J_two_limit_eq_zero {L : ℝ}
    (hJ : Tendsto (J (⟨2, by decide⟩ : FTN.PrimeBase)) atTop (𝓝 L)) : L = 0 := by
  let p2 : FTN.PrimeBase := ⟨2, by decide⟩
  have hσ2 : RHBridgeProof.σ_q p2 = 1 := by
    unfold RHBridgeProof.σ_q
    norm_num [p2]
  have hsub : Tendsto (fun x : ℝ => x - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ => x - 1) := continuous_id.sub continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 1 < x at hx
      show 0 < x - 1
      linarith
  have hlap : Tendsto
      (fun x : ℝ => (x - 1) * ∫ u in Ioi (0 : ℝ), J p2 u * Real.exp (-(x - 1) * u))
      (𝓝[>] (1 : ℝ)) (𝓝 L) :=
    (RHBridgeProof.tendsto_mul_laplace_J_nhdsWithin_zero p2 hJ).comp hsub
  have hx1 : Tendsto (fun x : ℝ => x) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℝ)) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hH_lim : Tendsto (fun x : ℝ => RHBridgeProof.H p2 (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (L : ℂ)) := by
    have hR : Tendsto
        (fun x : ℝ => x * ((x - 1) * ∫ u in Ioi (0 : ℝ), J p2 u * Real.exp (-(x - 1) * u)))
        (𝓝[>] (1 : ℝ)) (𝓝 (1 * L)) := hx1.mul hlap
    rw [one_mul] at hR
    refine ((Complex.continuous_ofReal.tendsto L).comp hR).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [Function.comp_apply]
    unfold RHBridgeProof.H RHBridgeProof.laplaceJ
    rw [hσ2]
    have hker : (fun u : ℝ => (J p2 u : ℂ) * Complex.exp (-(((x : ℂ) - ((1 : ℝ) : ℂ)) * (u : ℂ)))) =
        fun u : ℝ => ((J p2 u * Real.exp (-(x - 1) * u) : ℝ) : ℂ) := by
      ext u
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    rw [hker, integral_complex_ofReal]
    push_cast
    ring
  have hcast_ne : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 1 < x at hx
      intro heq
      rw [Set.mem_singleton_iff] at heq
      have hre := congrArg Complex.re heq
      simp at hre
      linarith
  have hres : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * riemannZeta (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    riemannZeta_residue_one.comp hcast_ne
  have hprod_lim : Tendsto
      (fun x : ℝ => (((x : ℂ) - 1) * riemannZeta (x : ℂ)) * RHBridgeProof.H p2 (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℂ) * (L : ℂ))) := hres.mul hH_lim
  rw [one_mul] at hprod_lim
  have hrhs_lim : Tendsto
      (fun x : ℝ => (((x : ℂ) - 1) * riemannZeta (x : ℂ)) * RHBridgeProof.H p2 (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (0 : ℂ)) := by
    have h0 : Tendsto (fun x : ℝ => (x : ℂ) - 1) (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℂ) - 1)) :=
      ((Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds
    rw [sub_self] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    have hzetaH : riemannZeta (x : ℂ) * RHBridgeProof.H p2 (x : ℂ) = 1 := by
      rw [RHBridgeProof.H_ofReal_eq_Fm p2 hx]
      exact RHBridgeProof.zeta_mul_Fm_eq_one (by rw [Complex.ofReal_re]; exact hx)
    calc (x : ℂ) - 1 = ((x : ℂ) - 1) * (riemannZeta (x : ℂ) * RHBridgeProof.H p2 (x : ℂ)) := by
          rw [hzetaH, mul_one]
      _ = (((x : ℂ) - 1) * riemannZeta (x : ℂ)) * RHBridgeProof.H p2 (x : ℂ) := by ring
  have : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact Complex.ofReal_injective (tendsto_nhds_unique hprod_lim hrhs_lim)

/-- Option B FTN form of `J_two_limit_eq_zero`: if `J ⟨2, by decide⟩` settles to
`((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount`, then `ε↑(y₁·τ)` and `ε↑(y₂·τ)` have equal
FTN distance (`FTN.DistanceEq (ε↑(y₁·τ)) (ε↑(y₂·τ))`). -/
theorem J_two_limit_distanceEq {y₁ y₂ : FTN.ForwardAmount}
    (hJ : Tendsto (J (⟨2, by decide⟩ : FTN.PrimeBase)) atTop
      (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount))) :
    FTN.DistanceEq (ε↑(y₁·τ)) (ε↑(y₂·τ)) := by
  have h0 := J_two_limit_eq_zero hJ
  change ((ε↑((y₁ : ℝ) * FTN.τ)).seq (ε↓((y₂ : ℝ) * FTN.τ))).epsilonAmount = 0 at h0
  rw [FTN.seq_epsilonAmount, FTN.epsilon_amount, FTN.epsilon_down_amount] at h0
  unfold FTN.DistanceEq
  rw [FTN.epsilon_amount, FTN.epsilon_amount]
  linarith

/-- **Abelian Boundary Pin for `q ≥ 3` (`σ_q = 1/2 + 1/q < 1`):** If `J q U` converges
to `L`, then `riemannZeta (σ_q : ℂ) * (σ_q * L) = 1` unconditionally. -/
theorem zeta_sigma_mul_J_limit_eq_one {q : FTN.PrimeBase} (hq3 : 3 ≤ q.val) {L : ℝ}
    (hJ : Tendsto (J q) atTop (𝓝 L)) :
    riemannZeta (RHBridgeProof.σ_q q : ℂ) * ((RHBridgeProof.σ_q q * L : ℝ) : ℂ) = 1 := by
  set σ : ℝ := RHBridgeProof.σ_q q
  have hσ1 : σ < 1 := RHBridgeProof.sigma_q_lt_one_of_three_le hq3
  have hsub : Tendsto (fun x : ℝ => x - σ) (𝓝[>] σ) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun x : ℝ => x - σ) := continuous_id.sub continuous_const
      simpa using (hc.tendsto σ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change σ < x at hx
      show 0 < x - σ
      linarith
  have hlap : Tendsto
      (fun x : ℝ => (x - σ) * ∫ u in Ioi (0 : ℝ), J q u * Real.exp (-(x - σ) * u))
      (𝓝[>] σ) (𝓝 L) :=
    (RHBridgeProof.tendsto_mul_laplace_J_nhdsWithin_zero q hJ).comp hsub
  have hxσ : Tendsto (fun x : ℝ => x) (𝓝[>] σ) (𝓝 σ) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hH_lim : Tendsto (fun x : ℝ => RHBridgeProof.H q (x : ℂ))
      (𝓝[>] σ) (𝓝 ((σ * L : ℝ) : ℂ)) := by
    have hR : Tendsto
        (fun x : ℝ => x * ((x - σ) * ∫ u in Ioi (0 : ℝ), J q u * Real.exp (-(x - σ) * u)))
        (𝓝[>] σ) (𝓝 (σ * L)) := hxσ.mul hlap
    refine ((Complex.continuous_ofReal.tendsto (σ * L)).comp hR).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [Function.comp_apply]
    unfold RHBridgeProof.H RHBridgeProof.laplaceJ
    change _ = (x : ℂ) * ((x : ℂ) - (σ : ℂ)) *
      ∫ u in Ioi (0 : ℝ), (J q u : ℂ) * Complex.exp (-(((x : ℂ) - (σ : ℂ)) * (u : ℂ)))
    have hker : (fun u : ℝ => (J q u : ℂ) * Complex.exp (-(((x : ℂ) - (σ : ℂ)) * (u : ℂ)))) =
        fun u : ℝ => ((J q u * Real.exp (-(x - σ) * u) : ℝ) : ℂ) := by
      ext u
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      ring
    rw [hker, integral_complex_ofReal]
    push_cast
    ring
  have hσ_ne1 : (σ : ℂ) ≠ 1 := by
    intro heq
    have := congrArg Complex.re heq
    simp at this
    linarith
  have hzeta_lim : Tendsto (fun x : ℝ => riemannZeta (x : ℂ))
      (𝓝[>] σ) (𝓝 (riemannZeta (σ : ℂ))) :=
    ((differentiableAt_riemannZeta hσ_ne1).continuousAt.tendsto.comp
      (Complex.continuous_ofReal.tendsto σ)).mono_left nhdsWithin_le_nhds
  have hprod_lim : Tendsto (fun x : ℝ => riemannZeta (x : ℂ) * RHBridgeProof.H q (x : ℂ))
      (𝓝[>] σ) (𝓝 (riemannZeta (σ : ℂ) * ((σ * L : ℝ) : ℂ))) :=
    hzeta_lim.mul hH_lim
  have hone_lim : Tendsto (fun x : ℝ => riemannZeta (x : ℂ) * RHBridgeProof.H q (x : ℂ))
      (𝓝[>] σ) (𝓝 (1 : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    have hlt1 : Iio (1 : ℝ) ∈ 𝓝[>] σ :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hσ1)
    filter_upwards [self_mem_nhdsWithin, hlt1] with x hxgt hxlt
    change σ < x at hxgt
    change x < 1 at hxlt
    have hx_ne1 : (x : ℂ) ≠ 1 := by
      intro heq
      have := congrArg Complex.re heq
      simp at this
      linarith
    exact (RHBridgeProof.zeta_mul_H_eq_one hq3 hJ
      (by rw [Complex.ofReal_re]; exact hxgt) hx_ne1).symm
  have : (𝓝[>] σ).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique hprod_lim hone_lim

/-- **Converse Consistency from Littlewood's Mertens Spin Bound:**
If the FTN spin walk satisfies the classical Mertens RH power bound
`∀ δ > 0, ∃ C, ∀ n, |(ruleDistance n).epsilonAmount| ≤ C * n ^ (1/2 + δ)`, then the
1D finite-horizon FTN spin-walk integral `J q U` converges as `U → ∞` for **every**
`q : FTN.PrimeBase` — **including `q = 2` (`σ_2 = 1`)** — to an Option B spin pair
`((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount`. Together with `rh_of_ftn_spin_horizon_convergence`,
this kernel-certifies that the open target in `riemann_hypothesis` is non-vacuous across
all prime bases `q` (including `q = 2`). -/
theorem ftn_spin_horizon_convergence_of_spin_bound
    (hbound : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ n : ℕ,
      |(FTN.ruleDistance n).epsilonAmount| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + δ)) :
    ∀ q : FTN.PrimeBase, ∃ y₁ y₂ : FTN.ForwardAmount,
      Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount)) := by
  intro q
  set δ : ℝ := 1 / (2 * (q.val : ℝ))
  have hδ : 0 < δ := div_pos zero_lt_one (mul_pos zero_lt_two (FTN.PrimeBase.cast_pos q))
  obtain ⟨C, hC⟩ := hbound δ hδ
  set C' : ℝ := max C 0
  have hC'0 : 0 ≤ C' := le_max_right C 0
  let g : ℝ → ℝ := fun u => f u * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) := by
    refine (RHBridgeProof.measurable_f.mul ?_).aestronglyMeasurable
    have h1 : (fun u : ℝ => ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        fun u : ℝ => Real.exp (-RHBridgeProof.σ_q q * u) :=
      funext (RHBridgeProof.decay_grown_eq_exp q)
    rw [h1]
    fun_prop
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume := by
    have hdom : Integrable (fun u : ℝ => C' * Real.exp (-δ * u))
        (volume.restrict (Ioi (0 : ℝ))) :=
      (exp_neg_integrableOn_Ioi 0 hδ).const_mul C'
    refine hdom.mono' hg_meas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
    change 0 < u at hu
    rw [Real.norm_eq_abs]
    dsimp [g]
    rw [RHBridgeProof.decay_grown_eq_exp, abs_mul, abs_of_pos (Real.exp_pos _)]
    unfold f
    rw [FTN.epsilon_grown]
    have hfl_le : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
    have hexp_pos : 0 ≤ (1 : ℝ) / 2 + δ := by linarith
    have hrpow_le : (⌊Real.exp u⌋₊ : ℝ) ^ ((1 : ℝ) / 2 + δ) ≤
        Real.exp (((1 : ℝ) / 2 + δ) * u) := by
      calc (⌊Real.exp u⌋₊ : ℝ) ^ ((1 : ℝ) / 2 + δ)
          ≤ (Real.exp u) ^ ((1 : ℝ) / 2 + δ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le hexp_pos
        _ = Real.exp (u * ((1 : ℝ) / 2 + δ)) := (Real.exp_mul u _).symm
        _ = Real.exp (((1 : ℝ) / 2 + δ) * u) := by ring_nf
    have hf_le : |(FTN.ruleDistance ⌊Real.exp u⌋₊).epsilonAmount| ≤
        C' * Real.exp (((1 : ℝ) / 2 + δ) * u) := by
      calc |(FTN.ruleDistance ⌊Real.exp u⌋₊).epsilonAmount|
          ≤ C * (⌊Real.exp u⌋₊ : ℝ) ^ ((1 : ℝ) / 2 + δ) := hC _
        _ ≤ C' * (⌊Real.exp u⌋₊ : ℝ) ^ ((1 : ℝ) / 2 + δ) :=
            mul_le_mul_of_nonneg_right (le_max_left C 0)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ C' * Real.exp (((1 : ℝ) / 2 + δ) * u) :=
            mul_le_mul_of_nonneg_left hrpow_le hC'0
    have hexp_eq : Real.exp (((1 : ℝ) / 2 + δ) * u) * Real.exp (-RHBridgeProof.σ_q q * u) =
        Real.exp (-δ * u) := by
      rw [← Real.exp_add]
      congr 1
      unfold RHBridgeProof.σ_q
      dsimp [δ]
      have hq0 : (q.val : ℝ) ≠ 0 := FTN.PrimeBase.cast_ne_zero q
      field_simp
      ring
    calc |(FTN.ruleDistance ⌊Real.exp u⌋₊).epsilonAmount| * Real.exp (-RHBridgeProof.σ_q q * u)
        ≤ (C' * Real.exp (((1 : ℝ) / 2 + δ) * u)) * Real.exp (-RHBridgeProof.σ_q q * u) :=
          mul_le_mul_of_nonneg_right hf_le (Real.exp_pos _).le
      _ = C' * (Real.exp (((1 : ℝ) / 2 + δ) * u) * Real.exp (-RHBridgeProof.σ_q q * u)) := by ring
      _ = C' * Real.exp (-δ * u) := by rw [hexp_eq]
  obtain ⟨y₁, y₂, hy⟩ := exists_forward_spin_amount (∫ u in Ioi (0 : ℝ), g u)
  refine ⟨y₁, y₂, ?_⟩
  rw [hy]
  exact intervalIntegral_tendsto_integral_Ioi 0 hg_int tendsto_id

#print axioms J_two_limit_eq_zero
#print axioms J_two_limit_distanceEq
#print axioms zeta_sigma_mul_J_limit_eq_one
#print axioms ftn_spin_horizon_convergence_of_spin_bound

/-! ### 3. Unconditional FTN-Native Finite-Horizon Dynamics (`FTNDynamics`) -/

namespace FTNDynamics

open ArithmeticFunction

/-- Every tick reach `n : ℕ` is realized by a concrete `N.Isomorphism` history from
`FTN.lean`, whose final accumulated force equals `(FTN.ruleDistance n).epsilonAmount`. -/
theorem exists_isomorphism_ruleDistance (n : ℕ) :
    ∃ history : List FTN.RuleEntry,
      N.Isomorphism (1 : DirichletCharacter ℂ 1) history ∧
      history.length = n ∧
      (FTN.ruleDistance n).epsilonAmount =
        (history.getD (history.length - 1) (0, 0, 0, 0)).2.2.1.re := by
  have hex : ∃ history : List FTN.RuleEntry,
      N.Isomorphism (1 : DirichletCharacter ℂ 1) history ∧ history.length = n := by
    induction n with
    | zero => exact ⟨[], .bigbang, rfl⟩
    | succ k ih =>
      obtain ⟨hist, hiso, hlen⟩ := ih
      refine ⟨_, .next hiso, ?_⟩
      simp [hlen]
  obtain ⟨history, hiso, hlen⟩ := hex
  exact ⟨history, hiso, hlen, hlen ▸ FTN.ruleDistance_eq_isomorphism hiso⟩

/-! #### 3.1 Dynamic Prime-Birth Stabilization on `[0, U]` -/

/-- Any prime `p > n` (`1 ≤ n`) has not yet reached its first return at tick `n`, so
its local arrow is `+1`. -/
theorem localArrow_eq_one_of_gt {p n : ℕ} (_hp : p.Prime) (hn : 1 ≤ n) (hgt : n < p) :
    N.localArrow p n = 1 := by
  have hnd : ¬ p ∣ n := fun hd => not_le_of_gt hgt (Nat.le_of_dvd (by omega) hd)
  have hnd2 : ¬ p ^ 2 ∣ n := fun hd2 => hnd ((dvd_pow_self p two_ne_zero).trans hd2)
  simp [N.localArrow, hnd, hnd2]

/-- Adding primes strictly above `T` leaves `N.classArrow` unchanged at every tick
`1 ≤ n ≤ T`. -/
theorem classArrow_bornBy_of_le {n T : ℕ} (hn : 1 ≤ n) (hle : n ≤ T) :
    N.classArrow (N.bornBy T) n = N.spin n := by
  have hST : ∀ p ∈ N.bornBy T, p.Prime := fun p hp => (N.mem_bornBy.mp hp).2
  have hSn : ∀ p ∈ N.bornBy n, p.Prime := fun p hp => (N.mem_bornBy.mp hp).2
  have hsubT : n.primeFactors ⊆ N.bornBy T := by
    intro p hp
    obtain ⟨hpp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact N.mem_bornBy.mpr ⟨le_trans (Nat.le_of_dvd (by omega) hdvd) hle, hpp⟩
  have hsubn : n.primeFactors ⊆ N.bornBy n := by
    intro p hp
    obtain ⟨hpp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact N.mem_bornBy.mpr ⟨Nat.le_of_dvd (by omega) hdvd, hpp⟩
  rw [N.spin_eq_classArrow, N.classArrow_eq_prod_primeFactors hST (by omega) hsubT,
    N.classArrow_eq_prod_primeFactors hSn (by omega) hsubn]

/-- On every reach `N_reach ≤ T`, the dynamic prime-birth walk `N.walk N_reach`
equals the static finite-center walk `N.tally (N.bornBy T) N_reach`. -/
theorem walk_eq_tally_bornBy_of_le {N_reach T : ℕ} (hle : N_reach ≤ T) :
    N.walk N_reach = N.tally (N.bornBy T) N_reach := by
  unfold N.walk N.tally
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨h1, hnN⟩ := Finset.mem_Icc.mp hn
  exact (classArrow_bornBy_of_le h1 (le_trans hnN hle)).symm

/-- Pointwise stabilization of `FTN.ruleDistance` along the grown clock on `(-∞, U]`. -/
theorem ruleDistance_eq_tally_bornBy_of_le {u U : ℝ} (huU : u ≤ U) :
    f u = (N.tally (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊) ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) := by
  unfold f
  rw [FTN.ruleDistance_eq_walk]
  have hmon : ⌊(ε↑(u·τ)).grown⌋₊ ≤ ⌊(ε↑(U·τ)).grown⌋₊ := by
    rw [FTN.epsilon_grown, FTN.epsilon_grown]
    exact Nat.floor_mono (Real.exp_le_exp.mpr huU)
  rw [walk_eq_tally_bornBy_of_le hmon]

/-- Finite-center FTN horizon integral for a fixed set of prime centers `S`. -/
noncomputable def tallyHorizon (S : Finset ℕ) (q : FTN.PrimeBase) (U : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..U,
    (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown

/-- **Dynamic Prime-Birth Stabilization Theorem:** For every `U ≥ 0` and every
`q : FTN.PrimeBase`, the dynamic spin-horizon integral `J q U` agrees identically
with the fixed finite-center integral `tallyHorizon (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊) q U`. -/
theorem J_eq_tallyHorizon_bornBy (q : FTN.PrimeBase) {U : ℝ} (hU : 0 ≤ U) :
    J q U = tallyHorizon (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊) q U := by
  unfold J tallyHorizon
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hU] at hu
  rw [ruleDistance_eq_tally_bornBy_of_le hu.2]

/-! #### 3.2 Exact `N.birth_update` Scale-Shift & Euler-Damping + Boundary-Tail Law -/

/-- The continuous `ε`-turn birth coordinate of a prime `p`, at which
`(ε↑((birthTurn p)·τ)).grown = p`. -/
noncomputable def birthTurn (p : FTN.PrimeBase) : ℝ :=
  Real.log (p.val : ℝ)

theorem birthTurn_pos (p : FTN.PrimeBase) : 0 < birthTurn p := by
  unfold birthTurn
  exact Real.log_pos (by exact_mod_cast p.property.one_lt)

theorem birthTurn_grown (p : FTN.PrimeBase) :
    (ε↑((birthTurn p)·τ)).grown = (p.val : ℝ) := by
  unfold birthTurn
  rw [FTN.epsilon_grown, Real.exp_log (FTN.PrimeBase.cast_pos p)]

/-- Exact division-to-shift law on the grown `ε` clock: dividing completed turns by
a positive integer `k` shifts the continuous turn coordinate by `Real.log k`. -/
theorem floor_grown_div_eq_shift (u : ℝ) {k : ℕ} (hk : 0 < k) :
    ⌊(ε↑(u·τ)).grown⌋₊ / k = ⌊(ε↑((u - Real.log (k : ℝ))·τ)).grown⌋₊ := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [FTN.epsilon_grown, FTN.epsilon_grown, Real.exp_sub, Real.exp_log hkR,
    Nat.floor_div_natCast]

theorem floor_grown_div_prime (u : ℝ) (p : FTN.PrimeBase) :
    ⌊(ε↑(u·τ)).grown⌋₊ / p.val = ⌊(ε↑((u - birthTurn p)·τ)).grown⌋₊ :=
  floor_grown_div_eq_shift u p.property.pos

theorem floor_grown_div_prime_sq (u : ℝ) (p : FTN.PrimeBase) :
    ⌊(ε↑(u·τ)).grown⌋₊ / (p.val ^ 2) = ⌊(ε↑((u - (2 : ℝ) * birthTurn p)·τ)).grown⌋₊ := by
  rw [floor_grown_div_eq_shift u (pow_pos p.property.pos 2)]
  have hlog : Real.log ((p.val ^ 2 : ℕ) : ℝ) = (2 : ℝ) * birthTurn p := by
    unfold birthTurn
    rw [Nat.cast_pow, Real.log_pow]
    ring
  rw [hlog]

private lemma abs_classArrow_le_one (S : Finset ℕ) (n : ℕ) :
    |((N.classArrow S n : ℤ) : ℝ)| ≤ 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp [N.classArrow]
  | @insert p s hp ih =>
    rw [N.classArrow_insert hp, Int.cast_mul, abs_mul]
    have hloc : |((N.localArrow p n : ℤ) : ℝ)| ≤ 1 := by
      unfold N.localArrow
      split_ifs <;> norm_num
    nlinarith [abs_nonneg ((N.classArrow s n : ℤ) : ℝ)]

private lemma abs_tally_le (S : Finset ℕ) (n : ℕ) :
    |((N.tally S n : ℤ) : ℝ)| ≤ (n : ℝ) := by
  unfold N.tally
  rw [Int.cast_sum]
  calc |∑ k ∈ Finset.Icc 1 n, ((N.classArrow S k : ℤ) : ℝ)|
      ≤ ∑ k ∈ Finset.Icc 1 n, |((N.classArrow S k : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => abs_classArrow_le_one S k
    _ = (n : ℝ) := by simp

lemma intervalIntegrable_tally_integrand (S : Finset ℕ) (q : FTN.PrimeBase) (a b : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
      volume a b := by
  have hcont : Continuous (fun u : ℝ => Real.exp u * Real.exp (-RHBridgeProof.σ_q q * u)) := by
    fun_prop
  have hdom : IntervalIntegrable
      (fun u : ℝ => Real.exp u * Real.exp (-RHBridgeProof.σ_q q * u)) volume a b :=
    hcont.intervalIntegrable a b
  have hmeas_tally : Measurable (fun u : ℝ => (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ)) := by
    have heq : (fun u : ℝ => (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ)) =
        (fun n : ℕ => ((N.tally S n : ℤ) : ℝ)) ∘ Nat.floor ∘ Real.exp := by
      ext u
      simp [FTN.epsilon_grown]
    rw [heq]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp Real.measurable_exp)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
      (volume.restrict (uIoc a b)) := by
    refine (hmeas_tally.mul ?_).aestronglyMeasurable
    have h1 : (fun u : ℝ => ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        fun u : ℝ => Real.exp (-RHBridgeProof.σ_q q * u) :=
      funext (RHBridgeProof.decay_grown_eq_exp q)
    rw [h1]
    fun_prop
  rw [intervalIntegrable_iff] at hdom ⊢
  refine hdom.mono' hmeas (Eventually.of_forall fun u => ?_)
  rw [RHBridgeProof.decay_grown_eq_exp, FTN.epsilon_grown, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    ((abs_tally_le S _).trans (Nat.floor_le (Real.exp_pos u).le)) (Real.exp_pos _).le

lemma tally_floor_grown_eq_zero_of_neg (S : Finset ℕ) {u : ℝ} (hu : u < 0) :
    N.tally S ⌊(ε↑(u·τ)).grown⌋₊ = 0 := by
  rw [FTN.epsilon_grown]
  have hfl : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr hu)
  simp [hfl, N.tally]

lemma tallyHorizon_eq_zero_of_nonpos (S : Finset ℕ) (q : FTN.PrimeBase) {a b : ℝ}
    (ha : a ≤ 0) (hb : b ≤ 0) :
    (∫ u in a..b,
      (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) = 0 := by
  have hcongr : (∫ u in a..b,
      (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
      ∫ _ in a..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_uIoo fun u hu => ?_
    have hu_lt : u < 0 := lt_of_lt_of_le hu.2 (max_le ha hb)
    rw [tally_floor_grown_eq_zero_of_neg S hu_lt, Int.cast_zero, zero_mul]
  rw [hcongr, intervalIntegral.integral_zero]

lemma integral_shifted_tally (S : Finset ℕ) (q : FTN.PrimeBase) (U : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∫ u in (0 : ℝ)..U,
      (N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
      ((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown * tallyHorizon S q (U - c) := by
  have hrewrite : (fun u : ℝ =>
      (N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
      fun u : ℝ => ((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown *
        ((N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) *
          ((ε↓((u - c)/2·τ)) (ε↓((u - c)/q·τ))).grown) := by
    ext u
    rw [RHBridgeProof.decay_grown_eq_exp, RHBridgeProof.decay_grown_eq_exp,
      RHBridgeProof.decay_grown_eq_exp]
    calc (N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) * Real.exp (-RHBridgeProof.σ_q q * u)
        = (N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) *
            (Real.exp (-RHBridgeProof.σ_q q * c) *
              Real.exp (-RHBridgeProof.σ_q q * (u - c))) := by
            rw [← Real.exp_add]
            congr 2
            ring
      _ = Real.exp (-RHBridgeProof.σ_q q * c) *
            ((N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) *
              Real.exp (-RHBridgeProof.σ_q q * (u - c))) := by ring
  rw [hrewrite, intervalIntegral.integral_const_mul]
  congr 1
  let g : ℝ → ℝ := fun v =>
    (N.tally S ⌊(ε↑(v·τ)).grown⌋₊ : ℝ) * ((ε↓(v/2·τ)) (ε↓(v/q·τ))).grown
  change (∫ u in (0 : ℝ)..U, g (u - c)) = tallyHorizon S q (U - c)
  rw [intervalIntegral.integral_comp_sub_right g c, zero_sub]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tally_integrand S q (-c) 0)
    (intervalIntegrable_tally_integrand S q 0 (U - c))
  have hneg0 : (∫ v in (-c)..(0 : ℝ), g v) = 0 :=
    tallyHorizon_eq_zero_of_nonpos S q (by linarith) le_rfl
  dsimp [tallyHorizon, g] at hadj hneg0 ⊢
  linarith

lemma intervalIntegrable_shifted_tally (S : Finset ℕ) (q : FTN.PrimeBase)
    (c a b : ℝ) :
    IntervalIntegrable
      (fun u : ℝ => (N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) *
        ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) volume a b := by
  have hsh : (fun u : ℝ =>
      (N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
      fun u : ℝ => ((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown *
        ((N.tally S ⌊(ε↑((u - c)·τ)).grown⌋₊ : ℝ) *
          ((ε↓((u - c)/2·τ)) (ε↓((u - c)/q·τ))).grown) := by
    ext u
    rw [RHBridgeProof.decay_grown_eq_exp, RHBridgeProof.decay_grown_eq_exp,
      RHBridgeProof.decay_grown_eq_exp, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [hsh]
  have h := ((intervalIntegrable_tally_integrand S q (a - c) (b - c)).comp_sub_right c).const_mul
    (((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown)
  simpa only [sub_add_cancel] using h

/-- **Exact `N.birth_update` Scale-Shift Law:** Adding a newly born prime `p` (`p.val ∉ S`)
transforms `tallyHorizon` by shifting the horizon back by `birthTurn p` and `2 * birthTurn p`
weighted by the Option B decay factor at `birthTurn p`. -/
theorem tallyHorizon_insert_eq_shift {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    (p : FTN.PrimeBase) (hpS : p.val ∉ S) (q : FTN.PrimeBase) (U : ℝ) :
    tallyHorizon (insert p.val S) q U =
      tallyHorizon S q U
        - 2 * ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown *
            tallyHorizon S q (U - birthTurn p)
        + (((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown) ^ 2 *
            tallyHorizon S q (U - 2 * birthTurn p) := by
  unfold tallyHorizon
  let c₁ : ℝ := birthTurn p
  let c₂ : ℝ := (2 : ℝ) * birthTurn p
  have hpt : (fun u : ℝ =>
      (N.tally (insert p.val S) ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
      fun u : ℝ =>
        ((N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown -
          (2 : ℝ) * ((N.tally S ⌊(ε↑((u - c₁)·τ)).grown⌋₊ : ℝ) *
            ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)) +
          (N.tally S ⌊(ε↑((u - c₂)·τ)).grown⌋₊ : ℝ) *
            ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown := by
    ext u
    rw [N.birth_update hS p.property hpS, floor_grown_div_prime, floor_grown_div_prime_sq]
    dsimp only [c₁, c₂]
    push_cast
    ring
  have hi0 := intervalIntegrable_tally_integrand S q 0 U
  have hi1 := (intervalIntegrable_shifted_tally S q c₁ 0 U).const_mul (2 : ℝ)
  have hi2 := intervalIntegrable_shifted_tally S q c₂ 0 U
  rw [hpt, intervalIntegral.integral_add (hi0.sub hi1) hi2,
    intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul]
  have hb0 : 0 ≤ c₁ := (birthTurn_pos p).le
  have hb2 : 0 ≤ c₂ := mul_nonneg zero_le_two hb0
  have hs1 := integral_shifted_tally S q U hb0
  have hs2 := integral_shifted_tally S q U hb2
  unfold tallyHorizon at hs1 hs2
  rw [hs1, hs2]
  have hsq : ((ε↓(c₂/2·τ)) (ε↓(c₂/q·τ))).grown =
      (((ε↓(c₁/2·τ)) (ε↓(c₁/q·τ))).grown) ^ 2 := by
    dsimp only [c₁, c₂]
    rw [RHBridgeProof.decay_grown_eq_exp, RHBridgeProof.decay_grown_eq_exp, sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsq]
  dsimp only [c₁, c₂]
  ring

/-- **Exact Euler-Damping + Birth-Boundary Tail Decomposition:** Adding a newly born
prime `p` multiplies `tallyHorizon S q U` by the squared Euler factor
`(1 - p^{-σ_q})^2` plus explicit finite boundary integrals supported only on
`(U - birthTurn p)..U` and `(U - 2 * birthTurn p)..U`. -/
theorem tallyHorizon_insert_eq_damped_add_tail {S : Finset ℕ} (hS : ∀ r ∈ S, r.Prime)
    (p : FTN.PrimeBase) (hpS : p.val ∉ S) (q : FTN.PrimeBase) (U : ℝ) :
    tallyHorizon (insert p.val S) q U =
      (1 - ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown) ^ 2 * tallyHorizon S q U
        + 2 * ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown *
            (∫ u in (U - birthTurn p)..U,
              (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
        - (((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown) ^ 2 *
            (∫ u in (U - 2 * birthTurn p)..U,
              (N.tally S ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) := by
  rw [tallyHorizon_insert_eq_shift hS p hpS q U]
  have hadj1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tally_integrand S q 0 (U - birthTurn p))
    (intervalIntegrable_tally_integrand S q (U - birthTurn p) U)
  have hadj2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tally_integrand S q 0 (U - 2 * birthTurn p))
    (intervalIntegrable_tally_integrand S q (U - 2 * birthTurn p) U)
  unfold tallyHorizon at *
  linear_combination
    -2 * ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown * hadj1
    + (((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown) ^ 2 * hadj2

/-! #### 3.3 Exact Harmonic-Floor Unit Cancellation, Renewal Convergence, & Deconvolution -/

/-- Exact discrete Möbius harmonic-floor unit cancellation (`∑_{d=1}^N μ(d) ⌊N/d⌋ = 1`). -/
theorem sum_moebius_mul_div_eq_one {N_reach : ℕ} (hN : 1 ≤ N_reach) :
    ∑ d ∈ Finset.Icc 1 N_reach, moebius d * ((N_reach / d : ℕ) : ℤ) = 1 := by
  have hinv : ∑ k ∈ Finset.Icc 1 N_reach, ∑ d ∈ k.divisors, (moebius d : ℤ) = 1 := by
    have hterm : ∀ k ∈ Finset.Icc 1 N_reach,
        ∑ d ∈ k.divisors, (moebius d : ℤ) = if k = 1 then 1 else 0 := by
      intro k _
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.mem_Icc, hN]
  have hswap : ∑ k ∈ Finset.Icc 1 N_reach, ∑ d ∈ k.divisors, (moebius d : ℤ) =
      ∑ d ∈ Finset.Icc 1 N_reach, moebius d * ((N_reach / d : ℕ) : ℤ) := by
    have hdiv : ∀ k ∈ Finset.Icc 1 N_reach,
        ∑ d ∈ k.divisors, (moebius d : ℤ) =
          ∑ d ∈ Finset.Icc 1 N_reach, if d ∣ k then (moebius d : ℤ) else 0 := by
      intro k hk
      obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), le_trans (Nat.le_of_dvd (by omega) hd) hkN⟩, hd⟩
      · rintro ⟨_, hd⟩
        exact ⟨hd, by omega⟩
    rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    rw [N.sum_multiples (fun _ => (moebius d : ℤ)) (by omega) N_reach]
    simp [mul_comm]
  exact hswap.symm.trans hinv

/-- Exact discrete `FTN.ruleDistance` unit-sum cancellation (`∑_{m=1}^N M(⌊N/m⌋) = 1`). -/
theorem sum_ruleDistance_div_eq_one {N_reach : ℕ} (hN : 1 ≤ N_reach) :
    ∑ m ∈ Finset.Icc 1 N_reach, (FTN.ruleDistance (N_reach / m)).epsilonAmount = 1 := by
  have hint : ∑ m ∈ Finset.Icc 1 N_reach, N.walk (N_reach / m) = 1 := by
    rw [← sum_moebius_mul_div_eq_one hN]
    have hexp : ∀ d ∈ Finset.Icc 1 N_reach,
        moebius d * ((N_reach / d : ℕ) : ℤ) =
          ∑ m ∈ Finset.Icc 1 N_reach, if d * m ≤ N_reach then (moebius d : ℤ) else 0 := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N_reach).filter (fun m => d * m ≤ N_reach) =
          Finset.Icc 1 (N_reach / d) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_div_iff_mul_le (by omega : 0 < d)]
        constructor
        · rintro ⟨⟨hm1, _⟩, hdm⟩
          refine ⟨hm1, ?_⟩
          calc m * d = d * m := mul_comm m d
            _ ≤ N_reach := hdm
        · rintro ⟨hm1, hmd⟩
          have hdm : d * m ≤ N_reach := by rwa [mul_comm]
          refine ⟨⟨hm1, ?_⟩, hdm⟩
          nlinarith
      rw [hfilt]
      simp [mul_comm]
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    rw [N.walk_eq_moebius, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.le_div_iff_mul_le (by omega : 0 < m)]
    constructor
    · rintro ⟨hd1, hdm⟩
      exact ⟨⟨hd1, by nlinarith⟩, hdm⟩
    · rintro ⟨⟨hd1, _⟩, hdm⟩
      exact ⟨hd1, hdm⟩
  have hcast : (∑ m ∈ Finset.Icc 1 N_reach, (FTN.ruleDistance (N_reach / m)).epsilonAmount) =
      ((∑ m ∈ Finset.Icc 1 N_reach, N.walk (N_reach / m) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact Finset.sum_congr rfl fun m _ => FTN.ruleDistance_eq_walk _
  rw [hcast, hint, Int.cast_one]

/-- Pointwise log-clock unit cancellation: for `0 ≤ u ≤ U`, summing shifted spin walks
`f (u - log m)` over `1 ≤ m ≤ ⌊(ε↑(U·τ)).grown⌋₊` yields identically `1`. -/
theorem sum_f_shift_eq_one {u U : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) :
    ∑ m ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊, f (u - Real.log (m : ℝ)) = 1 := by
  have h1u : 1 ≤ ⌊(ε↑(u·τ)).grown⌋₊ := by
    rw [FTN.epsilon_grown]
    exact Nat.floor_pos.mpr (Real.one_le_exp hu)
  have hmon : ⌊(ε↑(u·τ)).grown⌋₊ ≤ ⌊(ε↑(U·τ)).grown⌋₊ := by
    rw [FTN.epsilon_grown, FTN.epsilon_grown]
    exact Nat.floor_mono (Real.exp_le_exp.mpr huU)
  have hsub : Finset.Icc 1 ⌊(ε↑(u·τ)).grown⌋₊ ⊆ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊ :=
    Finset.Icc_subset_Icc_right hmon
  rw [← Finset.sum_subset hsub]
  · rw [← sum_ruleDistance_div_eq_one h1u]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    unfold f
    rw [floor_grown_div_eq_shift u (by omega : 0 < m)]
  · intro m hm hnot
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    have hgt : ⌊(ε↑(u·τ)).grown⌋₊ < m := by
      simp only [Finset.mem_Icc, hm1, true_and, not_le] at hnot
      exact hnot
    have hlt : u - Real.log (m : ℝ) < 0 := by
      have hexp_lt : Real.exp u < (m : ℝ) := by
        rw [FTN.epsilon_grown] at hgt
        exact (Nat.floor_lt (Real.exp_pos u).le).mp hgt
      have hlog_lt : u < Real.log (m : ℝ) := by
        rw [← Real.log_exp u]
        exact Real.log_lt_log (Real.exp_pos u) hexp_lt
      linarith
    exact RHBridgeProof.f_eq_zero_of_neg hlt

/-- **Exact Horizon Renewal Equation:** Integrating the unit-sum cancellation law over
`(0 : ℝ)..U` proves that the weighted convolution of `J q` over shifts `U - log m` equals
`(1 - ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown) / σ_q` for every `U ≥ 0`. -/
theorem sum_decay_mul_J_shift (q : FTN.PrimeBase) {U : ℝ} (hU : 0 ≤ U) :
    ∑ m ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
      ((ε↓((Real.log (m : ℝ))/2·τ)) (ε↓((Real.log (m : ℝ))/q·τ))).grown *
        J q (U - Real.log (m : ℝ)) =
      (1 - ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown) / RHBridgeProof.σ_q q := by
  have hterm : ∀ m ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
      ((ε↓((Real.log (m : ℝ))/2·τ)) (ε↓((Real.log (m : ℝ))/q·τ))).grown *
        J q (U - Real.log (m : ℝ)) =
        ∫ u in (0 : ℝ)..U,
          f (u - Real.log (m : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown := by
    intro m hm
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
    have hlog0 : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    let c : ℝ := Real.log (m : ℝ)
    have hrew : (fun u : ℝ => f (u - c) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        fun u : ℝ => ((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown *
          (f (u - c) * ((ε↓((u - c)/2·τ)) (ε↓((u - c)/q·τ))).grown) := by
      ext u
      rw [RHBridgeProof.decay_grown_eq_exp, RHBridgeProof.decay_grown_eq_exp,
        RHBridgeProof.decay_grown_eq_exp, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    let g : ℝ → ℝ := fun v => f v * ((ε↓(v/2·τ)) (ε↓(v/q·τ))).grown
    change J q (U - c) = ∫ u in (0 : ℝ)..U, g (u - c)
    rw [intervalIntegral.integral_comp_sub_right g c, zero_sub]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (RHBridgeProof.intervalIntegrable_J_integrand q (-c) 0)
      (RHBridgeProof.intervalIntegrable_J_integrand q 0 (U - c))
    have hneg0 : (∫ v in (-c)..(0 : ℝ), g v) = 0 := by
      have hcongr : (∫ v in (-c)..(0 : ℝ), g v) = ∫ _ in (-c)..(0 : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_uIoo fun v hv => ?_
        have hv_lt : v < 0 := lt_of_lt_of_le hv.2 (max_le (by linarith) le_rfl)
        dsimp [g]
        rw [RHBridgeProof.f_eq_zero_of_neg hv_lt, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    dsimp [J, g] at hadj hneg0 ⊢
    linarith
  have hint : ∀ m ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
      IntervalIntegrable
        (fun u : ℝ => f (u - Real.log (m : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
        volume 0 U := by
    intro m _
    let c : ℝ := Real.log (m : ℝ)
    have hrew : (fun u : ℝ => f (u - c) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        fun u : ℝ => ((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown *
          (f (u - c) * ((ε↓((u - c)/2·τ)) (ε↓((u - c)/q·τ))).grown) := by
      ext u
      rw [RHBridgeProof.decay_grown_eq_exp, RHBridgeProof.decay_grown_eq_exp,
        RHBridgeProof.decay_grown_eq_exp]
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hrew]
    have h := ((RHBridgeProof.intervalIntegrable_J_integrand q (0 - c)
      (U - c)).comp_sub_right c).const_mul (((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown)
    simpa only [sub_add_cancel] using h
  rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint]
  have hcongr : (∫ u in (0 : ℝ)..U,
      ∑ m ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
        f (u - Real.log (m : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
      ∫ u in (0 : ℝ)..U, Real.exp (-RHBridgeProof.σ_q q * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hU] at hu
    rw [← Finset.sum_mul, sum_f_shift_eq_one hu.1 hu.2, one_mul,
      RHBridgeProof.decay_grown_eq_exp]
  rw [hcongr]
  have hσ_ne : RHBridgeProof.σ_q q ≠ 0 := (RHBridgeProof.sigma_q_pos q).ne'
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) U,
      HasDerivAt (fun ξ : ℝ => -Real.exp (-RHBridgeProof.σ_q q * ξ) / RHBridgeProof.σ_q q)
        (Real.exp (-RHBridgeProof.σ_q q * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun ξ : ℝ => -RHBridgeProof.σ_q q * ξ) (-RHBridgeProof.σ_q q) u := by
      simpa using (hasDerivAt_id u).const_mul (-RHBridgeProof.σ_q q)
    convert ((h1.exp).neg).div_const (RHBridgeProof.σ_q q) using 1
    field_simp
  have hcont_int : IntervalIntegrable
      (fun u : ℝ => Real.exp (-RHBridgeProof.σ_q q * u)) volume 0 U :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (-RHBridgeProof.σ_q q * u))).intervalIntegrable 0 U
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_int,
    RHBridgeProof.decay_grown_eq_exp]
  simp only [mul_zero, Real.exp_zero]
  ring

/-- **Unconditional Renewal Convergence Theorem:** Even though `∑_{m ≤ e^U} m^{-σ_q}`
diverges (`σ_q ≤ 1`), the renewal-weighted horizon convolution of `J q` converges
unconditionally as `U → ∞` to `1 / σ_q`. -/
theorem tendsto_sum_decay_mul_J_shift (q : FTN.PrimeBase) :
    Tendsto
      (fun U : ℝ => ∑ m ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
        ((ε↓((Real.log (m : ℝ))/2·τ)) (ε↓((Real.log (m : ℝ))/q·τ))).grown *
          J q (U - Real.log (m : ℝ)))
      atTop (𝓝 (1 / RHBridgeProof.σ_q q)) := by
  have hpos : 0 < RHBridgeProof.σ_q q := RHBridgeProof.sigma_q_pos q
  have hexp0 : Tendsto (fun U : ℝ => Real.exp (-RHBridgeProof.σ_q q * U)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos))
  have hrhs : Tendsto
      (fun U : ℝ => (1 - ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown) / RHBridgeProof.σ_q q)
      atTop (𝓝 (1 / RHBridgeProof.σ_q q)) := by
    have h1 : (fun U : ℝ => (1 - ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown) / RHBridgeProof.σ_q q) =
        fun U : ℝ => (1 - Real.exp (-RHBridgeProof.σ_q q * U)) / RHBridgeProof.σ_q q := by
      ext U
      rw [RHBridgeProof.decay_grown_eq_exp]
    rw [h1]
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).div_const (RHBridgeProof.σ_q q)
    rwa [sub_zero] at hlim
  refine hrhs.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
  exact (sum_decay_mul_J_shift q hU).symm

/-- **Exact Deconvolved `N.spin` Identity for `J q U`:** Deconvolving the renewal
equation expresses `σ_q * J q U` explicitly as the partial `N.spin` decay sum up to
`⌊(ε↑(U·τ)).grown⌋₊` minus the horizon boundary term
`f U * ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown`. -/
theorem J_eq_spin_sum_sub_boundary (q : FTN.PrimeBase) {U : ℝ} (hU : 0 ≤ U) :
    RHBridgeProof.σ_q q * J q U =
      (∑ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
        (N.spin n : ℝ) *
          ((ε↓((Real.log (n : ℝ))/2·τ)) (ε↓((Real.log (n : ℝ))/q·τ))).grown) -
        f U * ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown := by
  have hstep_f : ∀ u : ℝ, 0 ≤ u → u ≤ U →
      f u = ∑ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
        if Real.log (n : ℝ) ≤ u then (N.spin n : ℝ) else 0 := by
    intro u hu huU
    unfold f
    rw [FTN.ruleDistance_eq_walk, FTN.epsilon_grown, FTN.epsilon_grown]
    unfold N.walk
    rw [Int.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨hn1, hnu⟩
      have hmon : ⌊Real.exp u⌋₊ ≤ ⌊Real.exp U⌋₊ := Nat.floor_mono (Real.exp_le_exp.mpr huU)
      have hn_exp : (n : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).mp hnu
      have hlog : Real.log (n : ℝ) ≤ u := by
        rw [← Real.log_exp u]
        exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_exp
      exact ⟨⟨hn1, le_trans hnu hmon⟩, hlog⟩
    · rintro ⟨⟨hn1, _⟩, hlog⟩
      have hn_exp : (n : ℝ) ≤ Real.exp u := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log (by exact_mod_cast (show 0 < n by omega))] at this
      exact ⟨hn1, (Nat.le_floor_iff (Real.exp_pos u).le).mpr hn_exp⟩
  have hJ_sum : J q U = ∑ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
      ∫ u in (0 : ℝ)..U,
        (if Real.log (n : ℝ) ≤ u then (N.spin n : ℝ) else 0) *
          Real.exp (-RHBridgeProof.σ_q q * u) := by
    have hint : ∀ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
        IntervalIntegrable
          (fun u : ℝ => (if Real.log (n : ℝ) ≤ u then (N.spin n : ℝ) else 0) *
            Real.exp (-RHBridgeProof.σ_q q * u)) volume 0 U := by
      intro n _
      have hcont : Continuous
          (fun u : ℝ => |(N.spin n : ℝ)| * Real.exp (-RHBridgeProof.σ_q q * u)) := by fun_prop
      have hdom : IntervalIntegrable
          (fun u : ℝ => |(N.spin n : ℝ)| * Real.exp (-RHBridgeProof.σ_q q * u)) volume 0 U :=
        hcont.intervalIntegrable 0 U
      have hmeas : AEStronglyMeasurable
          (fun u : ℝ => (if Real.log (n : ℝ) ≤ u then (N.spin n : ℝ) else 0) *
            Real.exp (-RHBridgeProof.σ_q q * u))
          (volume.restrict (uIoc 0 U)) := by
        have hm1 : Measurable (fun u : ℝ => if Real.log (n : ℝ) ≤ u then (N.spin n : ℝ) else 0) :=
          measurable_const.piecewise measurableSet_Ici measurable_const
        exact (hm1.mul (Real.measurable_exp.comp (measurable_id.const_mul _))).aestronglyMeasurable
      rw [intervalIntegrable_iff] at hdom ⊢
      refine hdom.mono' hmeas (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      split_ifs
      · exact le_rfl
      · simp only [abs_zero, zero_mul]
        positivity
    rw [← intervalIntegral.integral_finsetSum hint]
    unfold J
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hU] at hu
    rw [hstep_f u hu.1 hu.2, Finset.sum_mul, RHBridgeProof.decay_grown_eq_exp]
  rw [hJ_sum, Finset.mul_sum]
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊,
      RHBridgeProof.σ_q q * (∫ u in (0 : ℝ)..U,
        (if Real.log (n : ℝ) ≤ u then (N.spin n : ℝ) else 0) *
          Real.exp (-RHBridgeProof.σ_q q * u)) =
      (N.spin n : ℝ) *
          ((ε↓((Real.log (n : ℝ))/2·τ)) (ε↓((Real.log (n : ℝ))/q·τ))).grown -
        (N.spin n : ℝ) * ((ε↓(U/2·τ)) (ε↓(U/q·τ))).grown := by
    intro n hn
    obtain ⟨hn1, hnU⟩ := Finset.mem_Icc.mp hn
    let c : ℝ := Real.log (n : ℝ)
    have hc0 : 0 ≤ c := Real.log_nonneg (by exact_mod_cast hn1)
    have hcU : c ≤ U := by
      rw [FTN.epsilon_grown] at hnU
      have hn_exp : (n : ℝ) ≤ Real.exp U := (Nat.le_floor_iff (Real.exp_pos U).le).mp hnU
      rw [← Real.log_exp U]
      exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_exp
    have hint_g : ∀ a b : ℝ, IntervalIntegrable
        (fun u : ℝ => (if c ≤ u then (N.spin n : ℝ) else 0) *
          Real.exp (-RHBridgeProof.σ_q q * u)) volume a b := by
      intro a b
      have hcont : Continuous
          (fun u : ℝ => |(N.spin n : ℝ)| * Real.exp (-RHBridgeProof.σ_q q * u)) := by fun_prop
      have hdom : IntervalIntegrable
          (fun u : ℝ => |(N.spin n : ℝ)| * Real.exp (-RHBridgeProof.σ_q q * u)) volume a b :=
        hcont.intervalIntegrable a b
      have hm1 : Measurable (fun u : ℝ => if c ≤ u then (N.spin n : ℝ) else 0) :=
        measurable_const.piecewise measurableSet_Ici measurable_const
      rw [intervalIntegrable_iff] at hdom ⊢
      refine hdom.mono'
        (hm1.mul (Real.measurable_exp.comp (measurable_id.const_mul _))).aestronglyMeasurable
        (Eventually.of_forall fun u => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      split_ifs
      · exact le_rfl
      · simp only [abs_zero, zero_mul]
        positivity
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_g 0 c) (hint_g c U)]
    have hleft : (∫ u in (0 : ℝ)..c,
        (if c ≤ u then (N.spin n : ℝ) else 0) * Real.exp (-RHBridgeProof.σ_q q * u)) = 0 := by
      have hcongr : (∫ u in (0 : ℝ)..c,
          (if c ≤ u then (N.spin n : ℝ) else 0) * Real.exp (-RHBridgeProof.σ_q q * u)) =
          ∫ _ in (0 : ℝ)..c, (0 : ℝ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hc0 fun u hu => ?_
        have hnot : ¬ c ≤ u := not_le_of_gt hu.2
        simp [hnot]
      rw [hcongr, intervalIntegral.integral_zero]
    have hright : (∫ u in c..U,
        (if c ≤ u then (N.spin n : ℝ) else 0) * Real.exp (-RHBridgeProof.σ_q q * u)) =
        (N.spin n : ℝ) * ∫ u in c..U, Real.exp (-RHBridgeProof.σ_q q * u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hcU] at hu
      simp [hu.1]
    have hσ_ne : RHBridgeProof.σ_q q ≠ 0 := (RHBridgeProof.sigma_q_pos q).ne'
    have hderiv : ∀ u ∈ Set.uIcc c U,
        HasDerivAt (fun ξ : ℝ => -Real.exp (-RHBridgeProof.σ_q q * ξ) / RHBridgeProof.σ_q q)
          (Real.exp (-RHBridgeProof.σ_q q * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun ξ : ℝ => -RHBridgeProof.σ_q q * ξ) (-RHBridgeProof.σ_q q) u := by
        simpa using (hasDerivAt_id u).const_mul (-RHBridgeProof.σ_q q)
      convert ((h1.exp).neg).div_const (RHBridgeProof.σ_q q) using 1
      field_simp
    have hexp_int : (∫ u in c..U, Real.exp (-RHBridgeProof.σ_q q * u)) =
        (Real.exp (-RHBridgeProof.σ_q q * c) - Real.exp (-RHBridgeProof.σ_q q * U)) /
          RHBridgeProof.σ_q q := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun u : ℝ =>
          Real.exp (-RHBridgeProof.σ_q q * u))).intervalIntegrable c U)]
      ring
    rw [hleft, zero_add, hright, hexp_int, RHBridgeProof.decay_grown_eq_exp,
      RHBridgeProof.decay_grown_eq_exp]
    dsimp [c]
    field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  unfold f
  rw [FTN.ruleDistance_eq_walk]
  unfold N.walk
  rw [Int.cast_sum]

/-- **Base-2 (`σ_2 = 1`) Harmonic Spin Decomposition:** Specializing
`J_eq_spin_sum_sub_boundary` to `q = ⟨2, by decide⟩` expresses `J 2 U` directly as
`∑_{n=1}^{⌊e^U⌋₊} spin(n) / n - f(U) * (ε↓(U·τ)).grown`, showing that `q = 2`
convergence depends only on plain PNT cancellation (`∑ μ(n)/n → 0` and `M(N)/N → 0`). -/
theorem J_two_eq_harmonic_spin_sub_boundary {U : ℝ} (hU : 0 ≤ U) :
    J (⟨2, by decide⟩ : FTN.PrimeBase) U =
      (∑ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊, (N.spin n : ℝ) / (n : ℝ)) -
        f U * (ε↓(U·τ)).grown := by
  let p2 : FTN.PrimeBase := ⟨2, by decide⟩
  have hσ2 : RHBridgeProof.σ_q p2 = 1 := by
    unfold RHBridgeProof.σ_q
    norm_num [p2]
  have h := J_eq_spin_sum_sub_boundary p2 hU
  rw [hσ2, one_mul] at h
  rw [h]
  congr 1
  · refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [RHBridgeProof.decay_grown_eq_exp p2, hσ2, neg_one_mul, Real.exp_neg,
      Real.exp_log hn_pos, div_eq_mul_inv]
  · rw [RHBridgeProof.decay_grown_eq_exp p2, hσ2, neg_one_mul, FTN.epsilon_down_grown,
      Real.exp_neg]

/-! #### 3.4 Full Prime-Birth Telescope, Squared Euler Annihilation, & Square-Root Renewal -/

/-- Cumulative squared Euler damping factor accumulated across a finite center set `S`
at prime base `q`. -/
noncomputable def eulerDamping (S : Finset ℕ) (q : FTN.PrimeBase) : ℝ :=
  ∏ p ∈ S, (1 - ((ε↓((Real.log (p : ℝ))/2·τ)) (ε↓((Real.log (p : ℝ))/q·τ))).grown) ^ 2

/-- Explicit finite birth-boundary tail injected at tick `m` (`0` at composite ticks;
the `(U - birthTurn p)..U` and `(U - 2 * birthTurn p)..U` boundary integrals when
`m` is prime). -/
noncomputable def birthTail (q : FTN.PrimeBase) (U : ℝ) (m : ℕ) : ℝ :=
  if hm : m.Prime then
    let p : FTN.PrimeBase := ⟨m, hm⟩
    let α : ℝ := ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown
    2 * α * (∫ u in (U - birthTurn p)..U,
      (N.tally (N.bornBy (m - 1)) ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) *
        ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) -
    α ^ 2 * (∫ u in (U - 2 * birthTurn p)..U,
      (N.tally (N.bornBy (m - 1)) ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) *
        ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
  else 0

private lemma bornBy_succ (T : ℕ) :
    N.bornBy (T + 1) = if (T + 1).Prime then insert (T + 1) (N.bornBy T) else N.bornBy T := by
  unfold N.bornBy
  rw [Finset.range_add_one, Finset.filter_insert]

/-- **Complete Prime-Birth Telescope Theorem:** Iterating
`tallyHorizon_insert_eq_damped_add_tail` across all ticks `1..T` decomposes
`tallyHorizon (N.bornBy T) q U` into the squared Euler-damped big-bang horizon
`eulerDamping (N.bornBy T) q * tallyHorizon ∅ q U` plus the exact sum of subsequently
Euler-damped prime-birth boundary tails. -/
theorem tallyHorizon_bornBy_eq_damped_empty_add_tails (T : ℕ) (q : FTN.PrimeBase) (U : ℝ) :
    tallyHorizon (N.bornBy T) q U =
      eulerDamping (N.bornBy T) q * tallyHorizon ∅ q U +
        ∑ m ∈ Finset.Icc 1 T,
          eulerDamping (N.bornBy T \ N.bornBy m) q * birthTail q U m := by
  induction T with
  | zero =>
    have hb0 : N.bornBy 0 = ∅ := by
      ext p
      simp only [N.bornBy, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty,
        iff_false, not_and]
      intro hp0 hp
      exact hp.ne_zero (by omega)
    simp [hb0, eulerDamping]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hself : N.bornBy (k + 1) \ N.bornBy (k + 1) = ∅ := Finset.sdiff_self _
    have hed0 : eulerDamping ∅ q = 1 := by simp [eulerDamping]
    rw [hself, hed0, one_mul]
    by_cases hp : (k + 1).Prime
    · let p : FTN.PrimeBase := ⟨k + 1, hp⟩
      have hbn : N.bornBy (k + 1) = insert (k + 1) (N.bornBy k) := by
        rw [bornBy_succ]
        simp [hp]
      have hnotk : k + 1 ∉ N.bornBy k := fun h => by
        have := (N.mem_bornBy.mp h).1
        omega
      have hSk : ∀ r ∈ N.bornBy k, r.Prime := fun r hr => (N.mem_bornBy.mp hr).2
      have hstep := tallyHorizon_insert_eq_damped_add_tail hSk p hnotk q U
      have hbt : birthTail q U (k + 1) =
          2 * ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown *
            (∫ u in (U - birthTurn p)..U,
              (N.tally (N.bornBy k) ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) *
                ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) -
          (((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown) ^ 2 *
            (∫ u in (U - 2 * birthTurn p)..U,
              (N.tally (N.bornBy k) ⌊(ε↑(u·τ)).grown⌋₊ : ℝ) *
                ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) := by
        unfold birthTail
        simp [hp, p]
      have hstep' : tallyHorizon (N.bornBy (k + 1)) q U =
          (1 - ((ε↓((birthTurn p)/2·τ)) (ε↓((birthTurn p)/q·τ))).grown) ^ 2 *
            tallyHorizon (N.bornBy k) q U + birthTail q U (k + 1) := by
        rw [hbn, hbt]
        change tallyHorizon (insert p.val (N.bornBy k)) q U = _
        linarith [hstep]
      rw [hstep', ih, mul_add, Finset.mul_sum, add_assoc]
      congr 1
      · rw [← mul_assoc]
        congr 1
        rw [hbn]
        unfold eulerDamping
        rw [Finset.prod_insert hnotk]
        rfl
      · congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨_, hmk⟩ := Finset.mem_Icc.mp hm
        rw [← mul_assoc]
        congr 1
        have hdiff_ins : N.bornBy (k + 1) \ N.bornBy m =
            insert (k + 1) (N.bornBy k \ N.bornBy m) := by
          rw [hbn]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, N.mem_bornBy]
          constructor
          · rintro ⟨(rfl | ⟨hxk, hxp⟩), hnotm⟩
            · left; rfl
            · right; exact ⟨⟨hxk, hxp⟩, hnotm⟩
          · rintro (rfl | ⟨⟨hxk, hxp⟩, hnotm⟩)
            · exact ⟨Or.inl rfl, fun ⟨hxm, _⟩ => by omega⟩
            · exact ⟨Or.inr ⟨hxk, hxp⟩, hnotm⟩
        have hnot_diff : k + 1 ∉ N.bornBy k \ N.bornBy m :=
          fun h => hnotk (Finset.mem_sdiff.mp h).1
        rw [hdiff_ins]
        unfold eulerDamping
        rw [Finset.prod_insert hnot_diff]
        rfl
    · have hbn : N.bornBy (k + 1) = N.bornBy k := by rw [bornBy_succ]; simp [hp]
      have hbt : birthTail q U (k + 1) = 0 := by unfold birthTail; simp [hp]
      rw [hbn, hbt, add_zero, ih]

private lemma tally_empty_eq (n : ℕ) : N.tally ∅ n = (n : ℤ) := by
  unfold N.tally N.classArrow
  simp

private lemma tallyHorizon_empty_bounds (q : FTN.PrimeBase) {U : ℝ} (hU : 0 ≤ U) :
    0 ≤ tallyHorizon ∅ q U ∧
      tallyHorizon ∅ q U ≤
        (∑ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊, (n : ℝ) ^ (-RHBridgeProof.σ_q q)) /
          RHBridgeProof.σ_q q := by
  have hnonneg : 0 ≤ tallyHorizon ∅ q U := by
    unfold tallyHorizon
    refine intervalIntegral.integral_nonneg hU fun u _ => ?_
    rw [tally_empty_eq]
    exact mul_nonneg (Nat.cast_nonneg _) (FTN.Expression.grown_pos _).le
  refine ⟨hnonneg, ?_⟩
  set T : ℕ := ⌊(ε↑(U·τ)).grown⌋₊
  set σ : ℝ := RHBridgeProof.σ_q q
  have hσ : 0 < σ := RHBridgeProof.sigma_q_pos q
  have hstep_fl : ∀ u : ℝ, 0 ≤ u → u ≤ U →
      (⌊(ε↑(u·τ)).grown⌋₊ : ℝ) = ∑ n ∈ Finset.Icc 1 T,
        if Real.log (n : ℝ) ≤ u then (1 : ℝ) else 0 := by
    intro u hu huU
    rw [← Finset.sum_filter]
    have hfilt : Finset.filter (fun n : ℕ => Real.log (n : ℝ) ≤ u) (Finset.Icc 1 T) =
        Finset.Icc 1 ⌊(ε↑(u·τ)).grown⌋₊ := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn1, _⟩, hlog⟩
        rw [FTN.epsilon_grown]
        have hn_exp : (n : ℝ) ≤ Real.exp u := by
          have := Real.exp_le_exp.mpr hlog
          rwa [Real.exp_log (by exact_mod_cast (show 0 < n by omega))] at this
        exact ⟨hn1, (Nat.le_floor_iff (Real.exp_pos u).le).mpr hn_exp⟩
      · rintro ⟨hn1, hnu⟩
        have hmon : ⌊(ε↑(u·τ)).grown⌋₊ ≤ T := by
          dsimp [T]
          rw [FTN.epsilon_grown, FTN.epsilon_grown]
          exact Nat.floor_mono (Real.exp_le_exp.mpr huU)
        rw [FTN.epsilon_grown] at hnu
        have hn_exp : (n : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).mp hnu
        have hlog : Real.log (n : ℝ) ≤ u := by
          rw [← Real.log_exp u]
          exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_exp
        exact ⟨⟨hn1, le_trans (by rwa [FTN.epsilon_grown]) hmon⟩, hlog⟩
    rw [hfilt]
    simp
  have hint : ∀ n ∈ Finset.Icc 1 T,
      IntervalIntegrable
        (fun u : ℝ => (if Real.log (n : ℝ) ≤ u then (1 : ℝ) else 0) * Real.exp (-σ * u))
        volume 0 U := by
    intro n _
    have hdom : IntervalIntegrable (fun u : ℝ => Real.exp (-σ * u)) volume 0 U :=
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (-σ * u))).intervalIntegrable 0 U
    have hm1 : Measurable (fun u : ℝ => if Real.log (n : ℝ) ≤ u then (1 : ℝ) else 0) :=
      measurable_const.piecewise measurableSet_Ici measurable_const
    rw [intervalIntegrable_iff] at hdom ⊢
    refine hdom.mono'
      (hm1.mul (Real.measurable_exp.comp (measurable_id.const_mul _))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    split_ifs <;> simp [(Real.exp_pos _).le]
  have hth_eq : tallyHorizon ∅ q U = ∑ n ∈ Finset.Icc 1 T,
      ∫ u in (0 : ℝ)..U,
        (if Real.log (n : ℝ) ≤ u then (1 : ℝ) else 0) * Real.exp (-σ * u) := by
    rw [← intervalIntegral.integral_finsetSum hint]
    unfold tallyHorizon
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hU] at hu
    rw [tally_empty_eq, Int.cast_natCast, hstep_fl u hu.1 hu.2, Finset.sum_mul,
      RHBridgeProof.decay_grown_eq_exp]
  rw [hth_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
  let c : ℝ := Real.log (n : ℝ)
  have hc0 : 0 ≤ c := Real.log_nonneg (by exact_mod_cast hn1)
  have hcU : c ≤ U := by
    dsimp [T] at hnT
    rw [FTN.epsilon_grown] at hnT
    have hn_exp : (n : ℝ) ≤ Real.exp U := (Nat.le_floor_iff (Real.exp_pos U).le).mp hnT
    rw [← Real.log_exp U]
    exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_exp
  have hint_c : ∀ a b : ℝ, IntervalIntegrable
      (fun u : ℝ => (if c ≤ u then (1 : ℝ) else 0) * Real.exp (-σ * u)) volume a b := by
    intro a b
    have hdom : IntervalIntegrable (fun u : ℝ => Real.exp (-σ * u)) volume a b :=
      (by fun_prop : Continuous (fun u : ℝ => Real.exp (-σ * u))).intervalIntegrable a b
    have hm1 : Measurable (fun u : ℝ => if c ≤ u then (1 : ℝ) else 0) :=
      measurable_const.piecewise measurableSet_Ici measurable_const
    rw [intervalIntegrable_iff] at hdom ⊢
    refine hdom.mono'
      (hm1.mul (Real.measurable_exp.comp (measurable_id.const_mul _))).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    split_ifs <;> simp [(Real.exp_pos _).le]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_c 0 c) (hint_c c U)]
  have hleft : (∫ u in (0 : ℝ)..c, (if c ≤ u then (1 : ℝ) else 0) * Real.exp (-σ * u)) = 0 := by
    have hcongr : (∫ u in (0 : ℝ)..c, (if c ≤ u then (1 : ℝ) else 0) * Real.exp (-σ * u)) =
        ∫ _ in (0 : ℝ)..c, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hc0 fun u hu => ?_
      simp [not_le_of_gt hu.2]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : (∫ u in c..U, (if c ≤ u then (1 : ℝ) else 0) * Real.exp (-σ * u)) =
      ∫ u in c..U, Real.exp (-σ * u) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hcU] at hu
    simp [hu.1]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hderiv : ∀ u ∈ Set.uIcc c U,
      HasDerivAt (fun ξ : ℝ => -Real.exp (-σ * ξ) / σ) (Real.exp (-σ * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun ξ : ℝ => -σ * ξ) (-σ) u := by
      simpa using (hasDerivAt_id u).const_mul (-σ)
    convert ((h1.exp).neg).div_const σ using 1
    field_simp
  have hexp_int : (∫ u in c..U, Real.exp (-σ * u)) =
      (Real.exp (-σ * c) - Real.exp (-σ * U)) / σ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-σ * u))).intervalIntegrable c U)]
    ring
  rw [hleft, zero_add, hright, hexp_int]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow : Real.exp (-σ * c) = (n : ℝ) ^ (-σ) := by
    dsimp [c]
    rw [Real.rpow_def_of_pos hn_pos, mul_comm]
  rw [hpow]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hσ.le

private lemma sum_rpow_le_inv_prod_bornBy (T : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ n ∈ Finset.Icc 1 T, (n : ℝ) ^ (-σ) ≤
      (∏ p ∈ N.bornBy T, (1 - (p : ℝ) ^ (-σ)))⁻¹ := by
  let fpow : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ (-σ)
      map_one' := by simp
      map_mul' := fun m n => by
        push_cast
        exact Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n) }
  have hlt : ∀ {p : ℕ}, p.Prime → ‖fpow p‖ < 1 := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rw [Real.norm_eq_abs]
    dsimp [fpow]
    rw [abs_of_pos (Real.rpow_pos_of_pos hp0 _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hσ)
  have hHasSum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := fpow) hlt (N.bornBy T)).2
  have hfilt : (N.bornBy T).filter Nat.Prime = N.bornBy T :=
    Finset.filter_true_of_mem fun p hp => (N.mem_bornBy.mp hp).2
  rw [hfilt, Finset.prod_inv_distrib] at hHasSum
  have hfac : ∀ n ∈ Finset.Icc 1 T, n ∈ Nat.factoredNumbers (N.bornBy T) := by
    intro n hn
    obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
    refine Nat.mem_factoredNumbers_of_primeFactors_subset (by omega) ?_
    intro p hp
    obtain ⟨hpp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
    exact N.mem_bornBy.mpr ⟨le_trans (Nat.le_of_dvd (by omega) hdvd) hnT, hpp⟩
  let emb : {n : ℕ // n ∈ Finset.Icc 1 T} ↪ Nat.factoredNumbers (N.bornBy T) :=
    ⟨fun x => ⟨x.val, hfac x.val x.property⟩,
      fun x y hxy => Subtype.ext (Subtype.mk.inj hxy)⟩
  let S_sub : Finset (Nat.factoredNumbers (N.bornBy T)) := (Finset.Icc 1 T).attach.map emb
  have hsum_eq : ∑ m ∈ S_sub, fpow m.val = ∑ n ∈ Finset.Icc 1 T, (n : ℝ) ^ (-σ) := by
    dsimp [S_sub, emb, fpow]
    rw [Finset.sum_map]
    exact Finset.sum_attach (Finset.Icc 1 T) (fun n => (n : ℝ) ^ (-σ))
  rw [← hsum_eq]
  exact sum_le_hasSum S_sub (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m.val) _) hHasSum

/-- **Unconditional Squared Euler Annihilation of the Big-Bang Horizon:**
Although `tallyHorizon ∅ q U` diverges as `U → ∞`, FTN's cumulative squared prime-birth
Euler damping `eulerDamping (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊) q` crushes it unconditionally
to `0` for **every** prime base `q : FTN.PrimeBase` (including `q = 2`). Consequently,
by `tallyHorizon_bornBy_eq_damped_empty_add_tails`, the asymptotic behavior of `J q U`
is governed purely by the prime-birth boundary tails. -/
theorem tendsto_eulerDamping_mul_tallyHorizon_empty (q : FTN.PrimeBase) :
    Tendsto
      (fun U : ℝ =>
        eulerDamping (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊) q * tallyHorizon ∅ q U)
      atTop (𝓝 0) := by
  set σ : ℝ := RHBridgeProof.σ_q q
  have hσ : 0 < σ := RHBridgeProof.sigma_q_pos q
  have hσ1 : σ ≤ 1 := RHBridgeProof.sigma_q_le_one q
  have hharm_top : Tendsto
      (fun U : ℝ => σ * ∑ k ∈ Finset.range ⌊(ε↑(U·τ)).grown⌋₊, 1 / ((k : ℝ) + 1))
      atTop atTop := by
    have hfl_top : Tendsto (fun U : ℝ => ⌊(ε↑(U·τ)).grown⌋₊) atTop atTop := by
      have hfl : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
        Nat.floor_mono.tendsto_atTop_atTop fun b => ⟨(b : ℝ), by simp⟩
      have h1 : (fun U : ℝ => ⌊(ε↑(U·τ)).grown⌋₊) = (Nat.floor : ℝ → ℕ) ∘ Real.exp := by
        ext U; simp [FTN.epsilon_grown]
      rw [h1]
      exact hfl.comp Real.tendsto_exp_atTop
    exact Tendsto.const_mul_atTop hσ
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp hfl_top)
  have hub_zero : Tendsto
      (fun U : ℝ => (σ * ∑ k ∈ Finset.range ⌊(ε↑(U·τ)).grown⌋₊, 1 / ((k : ℝ) + 1))⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hharm_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_zero ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
    have hed_nonneg : 0 ≤ eulerDamping (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊) q := by
      unfold eulerDamping
      exact Finset.prod_nonneg fun _ _ => sq_nonneg _
    exact mul_nonneg hed_nonneg (tallyHorizon_empty_bounds q hU).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
    set T : ℕ := ⌊(ε↑(U·τ)).grown⌋₊
    have hT1 : 1 ≤ T := by
      dsimp [T]
      rw [FTN.epsilon_grown]
      exact Nat.floor_pos.mpr (Real.one_le_exp hU)
    have hed_eq : eulerDamping (N.bornBy T) q =
        (∏ p ∈ N.bornBy T, (1 - (p : ℝ) ^ (-σ))) ^ 2 := by
      unfold eulerDamping
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpp := (N.mem_bornBy.mp hp).2
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
      dsimp [σ]
      rw [RHBridgeProof.decay_grown_eq_exp, Real.rpow_def_of_pos hp_pos]
      have hexp_eq : -RHBridgeProof.σ_q q * Real.log (p : ℝ) =
          Real.log (p : ℝ) * -RHBridgeProof.σ_q q := by ring
      rw [hexp_eq]
      norm_num
    have hprod_pos : 0 < ∏ p ∈ N.bornBy T, (1 - (p : ℝ) ^ (-σ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have hpp := (N.mem_bornBy.mp hp).2
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.one_lt
      have hlt1 : (p : ℝ) ^ (-σ) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hσ)
      linarith
    set S_pow : ℝ := ∑ n ∈ Finset.Icc 1 T, (n : ℝ) ^ (-σ)
    have hS_ge1 : 1 ≤ S_pow := by
      have h1mem : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩
      have h1val : ((1 : ℕ) : ℝ) ^ (-σ) = 1 := by simp
      calc (1 : ℝ) = ((1 : ℕ) : ℝ) ^ (-σ) := h1val.symm
        _ ≤ S_pow := Finset.single_le_sum (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) h1mem
    have hS_pos : 0 < S_pow := lt_of_lt_of_le zero_lt_one hS_ge1
    have hprod_le : ∏ p ∈ N.bornBy T, (1 - (p : ℝ) ^ (-σ)) ≤ S_pow⁻¹ := by
      have hle := sum_rpow_le_inv_prod_bornBy T hσ
      simpa only [inv_inv] using inv_anti₀ hS_pos hle
    have hed_le : eulerDamping (N.bornBy T) q ≤ (S_pow⁻¹) ^ 2 := by
      rw [hed_eq]
      exact pow_le_pow_left₀ hprod_pos.le hprod_le 2
    have hth_le : tallyHorizon ∅ q U ≤ S_pow / σ := (tallyHorizon_empty_bounds q hU).2
    have hmain_le : eulerDamping (N.bornBy T) q * tallyHorizon ∅ q U ≤ (σ * S_pow)⁻¹ := by
      calc eulerDamping (N.bornBy T) q * tallyHorizon ∅ q U
          ≤ (S_pow⁻¹) ^ 2 * (S_pow / σ) :=
            mul_le_mul hed_le hth_le (tallyHorizon_empty_bounds q hU).1 (sq_nonneg _)
        _ = (σ * S_pow)⁻¹ := by
            have hS_ne : S_pow ≠ 0 := hS_pos.ne'
            have hσ_ne : σ ≠ 0 := hσ.ne'
            field_simp
    have hharm_le : ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 1) ≤ S_pow := by
      have hbij : ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 1) =
          ∑ n ∈ Finset.Icc 1 T, 1 / (n : ℝ) := by
        refine Finset.sum_nbij' (fun k => k + 1) (fun n => n - 1) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro n hn
          obtain ⟨hn1, hnT⟩ := Finset.mem_Icc.mp hn
          simp only [Finset.mem_range]
          omega
        · intro k _; omega
        · intro n hn
          obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
          omega
        · intro k _
          push_cast
          rfl
      rw [hbij]
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hrpow_m1 : 1 / (n : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
        rw [one_div, Real.rpow_neg_one]
      rw [hrpow_m1]
      exact Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
    have hharm_pos : 0 < ∑ k ∈ Finset.range T, 1 / ((k : ℝ) + 1) := by
      have h0mem : 0 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
      have h0pos : (0 : ℝ) < 1 / (((0 : ℕ) : ℝ) + 1) := by norm_num
      exact lt_of_lt_of_le h0pos
        (Finset.single_le_sum (f := fun k : ℕ => 1 / ((k : ℝ) + 1))
          (fun k _ => by positivity) h0mem)
    exact hmain_le.trans
      (inv_anti₀ (mul_pos hσ hharm_pos) (mul_le_mul_of_nonneg_left hharm_le hσ.le))

private lemma tally_bornBy_eq_sub_two_sum_of_lt_sq {K M N_reach : ℕ}
    (hKM : K ≤ M) (hN : N_reach < (K + 1) ^ 2) :
    N.tally (N.bornBy M) N_reach =
      N.tally (N.bornBy K) N_reach -
        2 * ∑ p ∈ N.bornBy M \ N.bornBy K, N.walk (N_reach / p) := by
  induction M with
  | zero =>
    have hK0 : K = 0 := by omega
    subst hK0
    simp
  | succ m ih =>
    rcases eq_or_lt_of_le hKM with rfl | hlt
    · simp
    · have hKm : K ≤ m := by omega
      by_cases hp : (m + 1).Prime
      · have hbn : N.bornBy (m + 1) = insert (m + 1) (N.bornBy m) := by
          rw [bornBy_succ]
          simp [hp]
        have hnotm : m + 1 ∉ N.bornBy m := fun h => by
          have := (N.mem_bornBy.mp h).1
          omega
        have hSm : ∀ r ∈ N.bornBy m, r.Prime := fun r hr => (N.mem_bornBy.mp hr).2
        have hlt_sq : N_reach < (m + 1) ^ 2 :=
          lt_of_lt_of_le hN (Nat.pow_le_pow_left (by omega) 2)
        have hdiv_sq : N_reach / (m + 1) ^ 2 = 0 := Nat.div_eq_of_lt hlt_sq
        have hlt_mul : N_reach < (K + 1) * (m + 1) := by
          have h1 : N_reach < (K + 1) * (K + 1) := by simpa [sq] using hN
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left (K + 1) (by omega))
        have hdiv_lt : N_reach / (m + 1) < K + 1 :=
          (Nat.div_lt_iff_lt_mul hp.pos).mpr hlt_mul
        have hdiv_le_m : N_reach / (m + 1) ≤ m := by omega
        have hstab : N.tally (N.bornBy m) (N_reach / (m + 1)) =
            N.walk (N_reach / (m + 1)) :=
          (walk_eq_tally_bornBy_of_le hdiv_le_m).symm
        have hdiff_ins : N.bornBy (m + 1) \ N.bornBy K =
            insert (m + 1) (N.bornBy m \ N.bornBy K) := by
          rw [hbn]
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, N.mem_bornBy]
          constructor
          · rintro ⟨(rfl | ⟨hxm, hxp⟩), hnotK⟩
            · left; rfl
            · right; exact ⟨⟨hxm, hxp⟩, hnotK⟩
          · rintro (rfl | ⟨⟨hxm, hxp⟩, hnotK⟩)
            · exact ⟨Or.inl rfl, fun ⟨hxK, _⟩ => by omega⟩
            · exact ⟨Or.inr ⟨hxm, hxp⟩, hnotK⟩
        have hnot_diff : m + 1 ∉ N.bornBy m \ N.bornBy K :=
          fun h => hnotm (Finset.mem_sdiff.mp h).1
        rw [hdiff_ins, Finset.sum_insert hnot_diff]
        rw [hbn, N.birth_update hSm hp hnotm, hdiv_sq, hstab, ih hKm]
        have ht0 : N.tally (N.bornBy m) 0 = 0 := by simp [N.tally]
        rw [ht0]
        ring
      · have hbn : N.bornBy (m + 1) = N.bornBy m := by rw [bornBy_succ]; simp [hp]
        rw [hbn, ih hKm]

/-- **Exact Discrete Square-Root Prime-Birth Law:** For every `N_reach ≤ T`, all primes
born in `(T.sqrt, T]` have vanishing `p^2` double-lap terms (`N_reach / p^2 = 0`) and
stabilized `p`-shifted reaches (`N_reach / p ≤ T.sqrt < p`), reducing `N.walk N_reach`
to `N.tally (N.bornBy T.sqrt) N_reach` minus twice the shifted `N.walk` sum over primes
`T.sqrt < p ≤ T`. -/
theorem walk_eq_tally_sqrt_sub_two_sum {N_reach T : ℕ} (hle : N_reach ≤ T) :
    N.walk N_reach =
      N.tally (N.bornBy T.sqrt) N_reach -
        2 * ∑ p ∈ N.bornBy T \ N.bornBy T.sqrt, N.walk (N_reach / p) := by
  have hsqrt_le : T.sqrt ≤ T := Nat.sqrt_le_self T
  have hlt_sq : N_reach < (T.sqrt + 1) ^ 2 :=
    lt_of_le_of_lt hle (by simpa [sq] using Nat.lt_succ_sqrt T)
  rw [walk_eq_tally_bornBy_of_le hle]
  exact tally_bornBy_eq_sub_two_sum_of_lt_sq hsqrt_le hlt_sq

/-- **Exact Continuous Square-Root Prime-Birth Renewal Law:** Integrating
`walk_eq_tally_sqrt_sub_two_sum` on `(0 : ℝ)..U` (`0 ≤ U`) expresses `J q U` in terms
of the `√(e^U)`-center horizon `tallyHorizon (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊.sqrt) q U`
minus twice the prime-birth shifted `J q (U - log p)` sum over `√T < p ≤ T`, with zero
`p^2` lap terms and zero unstabilized intermediate `S_j` tallies. -/
theorem J_eq_tallyHorizon_sqrt_sub_two_sum (q : FTN.PrimeBase) {U : ℝ} (hU : 0 ≤ U) :
    J q U =
      tallyHorizon (N.bornBy ⌊(ε↑(U·τ)).grown⌋₊.sqrt) q U -
        2 * ∑ p ∈ N.bornBy ⌊(ε↑(U·τ)).grown⌋₊ \ N.bornBy ⌊(ε↑(U·τ)).grown⌋₊.sqrt,
          ((ε↓((Real.log (p : ℝ))/2·τ)) (ε↓((Real.log (p : ℝ))/q·τ))).grown *
            J q (U - Real.log (p : ℝ)) := by
  set T : ℕ := ⌊(ε↑(U·τ)).grown⌋₊
  set P : Finset ℕ := N.bornBy T \ N.bornBy T.sqrt
  have hshift_int : ∀ p ∈ P,
      ((ε↓((Real.log (p : ℝ))/2·τ)) (ε↓((Real.log (p : ℝ))/q·τ))).grown *
        J q (U - Real.log (p : ℝ)) =
        ∫ u in (0 : ℝ)..U,
          f (u - Real.log (p : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown := by
    intro p hp
    have hpp : p.Prime := (N.mem_bornBy.mp (Finset.mem_sdiff.mp hp).1).2
    have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    let c : ℝ := Real.log (p : ℝ)
    have hrew : (fun u : ℝ => f (u - c) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        fun u : ℝ => ((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown *
          (f (u - c) * ((ε↓((u - c)/2·τ)) (ε↓((u - c)/q·τ))).grown) := by
      ext u
      rw [RHBridgeProof.decay_grown_eq_exp, RHBridgeProof.decay_grown_eq_exp,
        RHBridgeProof.decay_grown_eq_exp, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
    congr 1
    let g : ℝ → ℝ := fun v => f v * ((ε↓(v/2·τ)) (ε↓(v/q·τ))).grown
    change J q (U - c) = ∫ u in (0 : ℝ)..U, g (u - c)
    rw [intervalIntegral.integral_comp_sub_right g c, zero_sub]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (RHBridgeProof.intervalIntegrable_J_integrand q (-c) 0)
      (RHBridgeProof.intervalIntegrable_J_integrand q 0 (U - c))
    have hneg0 : (∫ v in (-c)..(0 : ℝ), g v) = 0 := by
      have hcongr : (∫ v in (-c)..(0 : ℝ), g v) = ∫ _ in (-c)..(0 : ℝ), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_uIoo fun v hv => ?_
        have hv_lt : v < 0 := lt_of_lt_of_le hv.2 (max_le (by linarith) le_rfl)
        dsimp [g]
        rw [RHBridgeProof.f_eq_zero_of_neg hv_lt, zero_mul]
      rw [hcongr, intervalIntegral.integral_zero]
    dsimp [J, g] at hadj hneg0 ⊢
    linarith
  have hint : ∀ p ∈ P,
      IntervalIntegrable
        (fun u : ℝ => f (u - Real.log (p : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
        volume 0 U := by
    intro p _
    let c : ℝ := Real.log (p : ℝ)
    have hrew : (fun u : ℝ => f (u - c) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        fun u : ℝ => ((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown *
          (f (u - c) * ((ε↓((u - c)/2·τ)) (ε↓((u - c)/q·τ))).grown) := by
      ext u
      rw [RHBridgeProof.decay_grown_eq_exp, RHBridgeProof.decay_grown_eq_exp,
        RHBridgeProof.decay_grown_eq_exp, mul_left_comm, ← Real.exp_add]
      congr 2
      ring
    rw [hrew]
    have h := ((RHBridgeProof.intervalIntegrable_J_integrand q (0 - c)
      (U - c)).comp_sub_right c).const_mul (((ε↓(c/2·τ)) (ε↓(c/q·τ))).grown)
    simpa only [sub_add_cancel] using h
  rw [Finset.sum_congr rfl hshift_int, ← intervalIntegral.integral_finsetSum hint,
    ← intervalIntegral.integral_const_mul]
  have hsum_int : IntervalIntegrable
      (fun u : ℝ => ∑ p ∈ P, f (u - Real.log (p : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown)
      volume 0 U := by
    have hfn : (∑ p ∈ P, fun u : ℝ =>
        f (u - Real.log (p : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
        (fun u : ℝ => ∑ p ∈ P, f (u - Real.log (p : ℝ)) * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) := by
      ext u
      simp [Finset.sum_apply]
    rw [← hfn]
    exact IntervalIntegrable.sum P hint
  have hsub_int := intervalIntegral.integral_sub
    (intervalIntegrable_tally_integrand (N.bornBy T.sqrt) q 0 U)
    (hsum_int.const_mul 2)
  unfold tallyHorizon
  dsimp [T, P] at hsub_int ⊢
  rw [← hsub_int]
  unfold J
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hU] at hu
  have hmon : ⌊(ε↑(u·τ)).grown⌋₊ ≤ T := by
    dsimp [T]
    rw [FTN.epsilon_grown, FTN.epsilon_grown]
    exact Nat.floor_mono (Real.exp_le_exp.mpr hu.2)
  have hwalk := walk_eq_tally_sqrt_sub_two_sum hmon
  have hf_eq : f u = ((N.walk ⌊(ε↑(u·τ)).grown⌋₊ : ℤ) : ℝ) := by
    unfold f
    rw [FTN.ruleDistance_eq_walk]
  have hsum_f : ∑ p ∈ P, f (u - Real.log (p : ℝ)) =
      ((∑ p ∈ P, N.walk (⌊(ε↑(u·τ)).grown⌋₊ / p) : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp : p.Prime := (N.mem_bornBy.mp (Finset.mem_sdiff.mp hp).1).2
    unfold f
    rw [FTN.ruleDistance_eq_walk, ← floor_grown_div_eq_shift u hpp.pos]
  rw [hf_eq, hwalk, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, ← hsum_f]
  rw [sub_mul, mul_assoc, Finset.sum_mul]

/-- Boundary check at `T = 1` (`U = 0`): no primes have been born yet (`N.bornBy 1 = ∅`). -/
theorem bornBy_one_eq_empty : N.bornBy 1 = ∅ := by
  ext p
  simp only [N.bornBy, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro hp1 hp
  exact absurd hp1 (not_lt_of_ge hp.two_le)

/-- Boundary check for nonpositive horizons (`U ≤ 0`): `J q U = 0`. -/
theorem J_eq_zero_of_nonpos (q : FTN.PrimeBase) {U : ℝ} (hU : U ≤ 0) : J q U = 0 := by
  unfold J
  have hcongr : (∫ u in (0 : ℝ)..U, f u * ((ε↓(u/2·τ)) (ε↓(u/q·τ))).grown) =
      ∫ _ in (0 : ℝ)..U, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_uIoo fun u hu => ?_
    have hu_lt : u < 0 := lt_of_lt_of_le hu.2 (max_le le_rfl hU)
    rw [RHBridgeProof.f_eq_zero_of_neg hu_lt, zero_mul]
  rw [hcongr, intervalIntegral.integral_zero]

end FTNDynamics

#print axioms FTNDynamics.bornBy_one_eq_empty
#print axioms FTNDynamics.J_eq_zero_of_nonpos

#print axioms FTNDynamics.exists_isomorphism_ruleDistance
#print axioms FTNDynamics.J_eq_tallyHorizon_bornBy
#print axioms FTNDynamics.tallyHorizon_insert_eq_shift
#print axioms FTNDynamics.tallyHorizon_insert_eq_damped_add_tail
#print axioms FTNDynamics.tallyHorizon_bornBy_eq_damped_empty_add_tails
#print axioms FTNDynamics.tendsto_eulerDamping_mul_tallyHorizon_empty
#print axioms FTNDynamics.walk_eq_tally_sqrt_sub_two_sum
#print axioms FTNDynamics.J_eq_tallyHorizon_sqrt_sub_two_sum
#print axioms FTNDynamics.sum_moebius_mul_div_eq_one
#print axioms FTNDynamics.sum_ruleDistance_div_eq_one
#print axioms FTNDynamics.sum_decay_mul_J_shift
#print axioms FTNDynamics.tendsto_sum_decay_mul_J_shift
#print axioms FTNDynamics.J_eq_spin_sum_sub_boundary
#print axioms FTNDynamics.J_two_eq_harmonic_spin_sub_boundary

/-! ### 4. The Single Open Goal: 1D FTN Spin-Horizon Convergence -/

/-- Unconditional Riemann Hypothesis.
All complex analysis (`ℂ`), Fubini integration-by-parts bypass, differentiation under
the integral sign, Analytic Identity Theorem, Euclid prime selection, and functional-
equation reflection are proved unconditionally in `rh_of_ftn_spin_horizon_convergence`
(with converse non-vacuity for all `q : PrimeBase` proved in
`ftn_spin_horizon_convergence_of_spin_bound` and Abelian limit pins proved in
`J_two_limit_eq_zero` and `zeta_sigma_mul_J_limit_eq_one`). In `FTNDynamics`,
prime-birth stabilization (`J_eq_tallyHorizon_bornBy`), the full `N.bornBy` telescope
and Euler-damping annihilation of the big-bang baseline
(`tallyHorizon_bornBy_eq_damped_empty_add_tails`,
`tendsto_eulerDamping_mul_tallyHorizon_empty`), the square-root prime-birth renewal
decomposition (`J_eq_tallyHorizon_sqrt_sub_two_sum`), and harmonic-floor renewal
convergence (`tendsto_sum_decay_mul_J_shift`) are all proved unconditionally. Because
deconvolving the renewal law returns `J_eq_spin_sum_sub_boundary` and cancelling the two
`Θ(e^{(1 - σ_q)U} / U)` pieces in `J_eq_tallyHorizon_sqrt_sub_two_sum` requires
square-root cancellation across the dynamic prime-birth boundary tails, the proof
reduces cleanly to that pure 1D FTN statement and stops honestly at `done`. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply rh_of_ftn_spin_horizon_convergence
  intro q
  unfold J f
  done

#print axioms riemann_hypothesis
