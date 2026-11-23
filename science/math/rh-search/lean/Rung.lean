import RHCore
import Results

/-!
# Rung lemmas: walk exponent / zero-free half-plane ⟹ `J q` converges ⟹ zero-free half-plane

This file joins `RHCore` (the FTN spin-horizon bridge, `J q`) with `Results`
(iteration 048, Littlewood: `ThetaBound`, `NoPriors.M`, `LittlewoodResults.ZeroFreeAbove`).

* `walk_eq_M` : the FTN walk `N.walk` is the class (Mertens) walk `NoPriors.M`.
* `J_converges_of_thetaBound` : a walk exponent `θ < σ_q` makes `J q` converge
  (no restriction on `θ` or on the prime `q`).
* `J_converges_of_zeroFreeAbove` : a zero-free half-plane `Re s > θ` with `1/2 ≤ θ < 1`
  and `θ < σ_q` makes `J q` converge. This one goes through
  `LittlewoodResults.zeroFreeAbove_iff_classBound`, whose forward direction rests on the
  prebuilt `OAI` logarithmic-control library.
* `zeroFreeAbove_of_J_converges` : for a prime `q ≥ 3`, convergence of `J q` gives the
  zero-free half-plane `Re s > σ_q` (this is `RHBridgeProof.zeta_ne_zero_of_prime_bound`).

These are implications between rungs and zero-free half-planes only. Nothing here proves
the open goal or any single rung `q ≥ 3`.
-/

open Filter Topology MeasureTheory Set

/-- The FTN walk is the class (Mertens) walk of iterations 047/048. -/
theorem walk_eq_M (n : ℕ) : N.walk n = NoPriors.M n := by
  rw [N.walk_eq_moebius]
  rfl

namespace Rung

/-- `J q U` with the Option B decay juxtaposition read as a real exponential. -/
theorem J_eq_integral_exp (q : FTN.PrimeBase) (U : ℝ) :
    J q U = ∫ u in (0 : ℝ)..U, f u * Real.exp (-RHBridgeProof.σ_q q * u) := by
  unfold J
  simp only [RHBridgeProof.decay_grown_eq_exp]

/-- If the damped walk integrand is integrable on the half-line, `J q` converges to its
improper integral. -/
theorem J_tendsto_integral_Ioi (q : FTN.PrimeBase)
    (hint : IntegrableOn (fun u : ℝ => f u * Real.exp (-RHBridgeProof.σ_q q * u))
      (Ioi (0 : ℝ)) volume) :
    Tendsto (J q) atTop
      (𝓝 (∫ u in Ioi (0 : ℝ), f u * Real.exp (-RHBridgeProof.σ_q q * u))) := by
  have hJ : J q =
      fun U : ℝ => ∫ u in (0 : ℝ)..U, f u * Real.exp (-RHBridgeProof.σ_q q * u) :=
    funext (J_eq_integral_exp q)
  rw [hJ]
  exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id

/-- A power bound `|M n| ≤ C n^a` on the class walk (for `n ≥ 1`, any real exponent `a`)
bounds the walk reading `f u = M ⌊e^u⌋` on `u ≥ 0` by `max C 0 · e^{max a 0 · u}`.
The exponent is replaced by `max a 0` so that the base-monotonicity of `rpow` applies
(`⌊e^u⌋ ≥ 1`, so raising the exponent only enlarges the bound). -/
theorem abs_f_le_of_walk_bound {a C : ℝ}
    (hC : ∀ n : ℕ, 1 ≤ n → |((NoPriors.M n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ a)
    {u : ℝ} (hu : 0 ≤ u) :
    |f u| ≤ max C 0 * Real.exp (max a 0 * u) := by
  rw [RHBridgeProof.f_eq_walk_exp, walk_eq_M]
  have hn : 1 ≤ ⌊Real.exp u⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp hu)
  have hn1 : (1 : ℝ) ≤ (⌊Real.exp u⌋₊ : ℝ) := by exact_mod_cast hn
  have hfl_le : (⌊Real.exp u⌋₊ : ℝ) ≤ Real.exp u := Nat.floor_le (Real.exp_pos u).le
  have hpow : (⌊Real.exp u⌋₊ : ℝ) ^ a ≤ Real.exp (max a 0 * u) := by
    calc (⌊Real.exp u⌋₊ : ℝ) ^ a
        ≤ (⌊Real.exp u⌋₊ : ℝ) ^ (max a 0) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left a 0)
      _ ≤ (Real.exp u) ^ (max a 0) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hfl_le (le_max_right a 0)
      _ = Real.exp (u * max a 0) := (Real.exp_mul u _).symm
      _ = Real.exp (max a 0 * u) := by rw [mul_comm]
  calc |((NoPriors.M ⌊Real.exp u⌋₊ : ℤ) : ℝ)|
      ≤ C * (⌊Real.exp u⌋₊ : ℝ) ^ a := hC _ hn
    _ ≤ max C 0 * (⌊Real.exp u⌋₊ : ℝ) ^ a :=
        mul_le_mul_of_nonneg_right (le_max_left C 0)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ max C 0 * Real.exp (max a 0 * u) :=
        mul_le_mul_of_nonneg_left hpow (le_max_right C 0)

/-- A single power bound `|M n| ≤ C n^a` (`n ≥ 1`) with `a < σ_q` already makes `J q`
converge: on `u > 0` the integrand is dominated by `max C 0 · e^{-(σ_q - max a 0) u}`,
and `σ_q - max a 0 > 0` because `a < σ_q` and `0 < σ_q`. -/
theorem J_converges_of_walk_bound {q : FTN.PrimeBase} {a C : ℝ}
    (ha : a < RHBridgeProof.σ_q q)
    (hC : ∀ n : ℕ, 1 ≤ n → |((NoPriors.M n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ a) :
    ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L) := by
  have hσ0 : 0 < RHBridgeProof.σ_q q := RHBridgeProof.sigma_q_pos q
  have hb : max a 0 < RHBridgeProof.σ_q q := max_lt ha hσ0
  have hδ : 0 < RHBridgeProof.σ_q q - max a 0 := by linarith
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => f u * Real.exp (-RHBridgeProof.σ_q q * u))
      (volume.restrict (Ioi (0 : ℝ))) := by
    refine (RHBridgeProof.measurable_f.mul ?_).aestronglyMeasurable
    fun_prop
  have hdom : Integrable
      (fun u : ℝ => max C 0 * Real.exp (-(RHBridgeProof.σ_q q - max a 0) * u))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (exp_neg_integrableOn_Ioi 0 hδ).const_mul _
  have hint : IntegrableOn (fun u : ℝ => f u * Real.exp (-RHBridgeProof.σ_q q * u))
      (Ioi (0 : ℝ)) volume := by
    refine hdom.mono' hmeas
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_))
    have hu0 : (0 : ℝ) ≤ u := le_of_lt (mem_Ioi.mp hu)
    show ‖f u * Real.exp (-RHBridgeProof.σ_q q * u)‖ ≤
      max C 0 * Real.exp (-(RHBridgeProof.σ_q q - max a 0) * u)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |f u| * Real.exp (-RHBridgeProof.σ_q q * u)
        ≤ (max C 0 * Real.exp (max a 0 * u)) * Real.exp (-RHBridgeProof.σ_q q * u) :=
          mul_le_mul_of_nonneg_right (abs_f_le_of_walk_bound hC hu0) (Real.exp_pos _).le
      _ = max C 0 * Real.exp (-(RHBridgeProof.σ_q q - max a 0) * u) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring
  exact ⟨_, J_tendsto_integral_Ioi q hint⟩

end Rung

/-- A walk exponent `θ` strictly below `σ_q = 1/2 + 1/q` makes the spin-horizon integral
`J q` converge. Exponent used: `θ + (σ_q - θ)/2 < σ_q`. -/
theorem J_converges_of_thetaBound {θ : ℝ} {q : FTN.PrimeBase} (hq : θ < RHBridgeProof.σ_q q) (h : ThetaBound θ NoPriors.M) : ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L) := by
  have hη : 0 < (RHBridgeProof.σ_q q - θ) / 2 := by linarith
  obtain ⟨C, hC⟩ := h _ hη
  exact Rung.J_converges_of_walk_bound
    (a := θ + (RHBridgeProof.σ_q q - θ) / 2) (by linarith) hC

/-- A zero-free half-plane `Re s > θ` (`1/2 ≤ θ < 1`) strictly left of `σ_q` makes
`J q` converge. Depends on the `OAI` library through
`LittlewoodResults.zeroFreeAbove_iff_classBound`. -/
theorem J_converges_of_zeroFreeAbove {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) {q : FTN.PrimeBase} (hq : θ < RHBridgeProof.σ_q q) (h : LittlewoodResults.ZeroFreeAbove θ) : ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L) :=
  J_converges_of_thetaBound hq
    ((LittlewoodResults.zeroFreeAbove_iff_classBound θ hθ hθ1).mp h)

/-- For a prime `q ≥ 3`, convergence of `J q` gives the zero-free half-plane
`Re s > σ_q = 1/2 + 1/q`. -/
theorem zeroFreeAbove_of_J_converges {q : FTN.PrimeBase} (hq3 : 3 ≤ q.val) (h : ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L)) : LittlewoodResults.ZeroFreeAbove (RHBridgeProof.σ_q q) := by
  obtain ⟨L, hL⟩ := h
  intro s hs hs1
  exact RHBridgeProof.zeta_ne_zero_of_prime_bound hq3 hL hs hs1

#print axioms walk_eq_M
#print axioms J_converges_of_thetaBound
#print axioms J_converges_of_zeroFreeAbove
#print axioms zeroFreeAbove_of_J_converges
