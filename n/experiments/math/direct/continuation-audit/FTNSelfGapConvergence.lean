import FTNSelfGap

/-!
# Supplement: under RH the integral really converges

Not one of the required statements. `FTNSelfGap.swayIntegral_eq_filled_of_RH`
is an equality of values, and Mathlib assigns the value `0` to an integral
that does not converge. This file removes that doubt: under RH, for every
`t > 0` and every `u`, the integrand of `swayIntegral t u` is integrable over
the log clock from zero on. So the equality in `FTNSelfGap` is about a
convergent integral, never about a default value.

No new definition is introduced.
-/
namespace FTNSelfGap
open Complex Set Filter Topology Asymptotics MeasureTheory
open FTNSwayPDE FTNInverseExtensionAudit FTNRemoveExcludedPoint

/-- With a bound `O(n^σ)` on the walk of μ, the Mellin integral of the walk
converges at `-s` whenever `σ < Re s`. Same two estimates as
`LowerLeg.Fm_differentiableAt`, fed to Mathlib's convergence lemma. -/
theorem mellinConvergent_Mf {σ : ℝ} (hσ : 0 ≤ σ)
    (hM : ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ σ)
    {s : ℂ} (hs : σ < s.re) : MellinConvergent LowerLeg.Mf (-s) := by
  obtain ⟨C, hC⟩ := hM
  have htop : LowerLeg.Mf =O[atTop] (fun t : ℝ => t ^ (-(-σ))) := by
    refine IsBigO.of_bound |C| ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [neg_neg, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
    calc ‖LowerLeg.Mf t‖ ≤ C * (⌊t⌋₊ : ℝ) ^ σ := hC _
      _ ≤ |C| * (⌊t⌋₊ : ℝ) ^ σ :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ |C| * t ^ σ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht) hσ) (abs_nonneg C)
  have hbot : LowerLeg.Mf =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    have hev : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝[>] 0] LowerLeg.Mf := by
      have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [this] with t ht
      exact (LowerLeg.Mf_eq_zero_of_lt_one ht).symm
    exact (isBigO_zero _ _).congr' hev EventuallyEq.rfl
  exact mellinConvergent_of_isBigO_rpow LowerLeg.Mf_locallyIntegrable htop
    (by simp; linarith) hbot (by simp)

/-- Under RH the Mellin integral of the walk converges at `-s` for every `s`
with real part above one half. -/
theorem mellinConvergent_Mf_of_RH (hRH : RiemannHypothesis) {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) : MellinConvergent LowerLeg.Mf (-s) := by
  have hε : 0 < (s.re - 1 / 2) / 2 := by linarith
  exact mellinConvergent_Mf (σ := (1 : ℝ) / 2 + (s.re - 1 / 2) / 2) (by linarith)
    (mertens_bound_of_RH hRH _ hε) (by linarith)

/-- Under RH, at every pair with positive `t`, the integrand of the
`swayIntegral` is integrable over the log clock from zero on. -/
theorem swayIntegrand_integrableOn_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t)
    (u : ℝ) :
    IntegrableOn
      (fun x : ℝ => ((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x)))
      (Ioi (0 : ℝ)) := by
  have hconv : IntegrableOn
      (fun y : ℝ => (y : ℂ) ^ (-(point t u) - 1) • LowerLeg.Mf y) (Ioi (0 : ℝ)) :=
    mellinConvergent_Mf_of_RH hRH (half_lt_point_re ht u)
  have h1 : IntegrableOn
      (fun y : ℝ => (y : ℂ) ^ (-(point t u) - 1) • LowerLeg.Mf y) (Ioi (Real.exp 0)) :=
    hconv.mono_set (by
      rw [Real.exp_zero]
      exact Ioi_subset_Ioi zero_le_one)
  have h2 : IntegrableOn
      (fun x : ℝ => Real.exp x •
        (((Real.exp x : ℝ) : ℂ) ^ (-(point t u) - 1) • LowerLeg.Mf (Real.exp x)))
      (Ioi (0 : ℝ)) :=
    (integrableOn_comp_exp_Ioi
      (fun y : ℝ => (y : ℂ) ^ (-(point t u) - 1) • LowerLeg.Mf y) 0).mpr h1
  refine h2.congr_fun (fun x _ => ?_) measurableSet_Ioi
  have hM : LowerLeg.Mf (Real.exp x) = (((N.walk ⌊Real.exp x⌋₊ : ℤ) : ℝ) : ℂ) := by
    rw [N.walk_eq_moebius]
    simp [LowerLeg.Mf, Int.cast_sum]
  show Real.exp x •
      (((Real.exp x : ℝ) : ℂ) ^ (-(point t u) - 1) • LowerLeg.Mf (Real.exp x)) =
    ((N.sway x * Real.exp (-(N.τ * t * x)) : ℝ) : ℂ) * N.ball 1 (-(u * x))
  rw [hM]
  exact integrand_eq t u x

end FTNSelfGap
#print axioms FTNSelfGap.mellinConvergent_Mf_of_RH
#print axioms FTNSelfGap.swayIntegrand_integrableOn_of_RH
