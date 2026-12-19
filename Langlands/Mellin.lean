module

public import N
public import Mathlib.Analysis.MellinInversion
public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Mellin observations of cumulative data

Adjacent differences recover a sequence from its staircase, including at jumps.
Mellin inversion has separate continuity and integrability requirements.
-/

open Filter MeasureTheory Asymptotics Finset Complex
open scoped Topology FourierTransform

namespace N.Mellin

/-- In logarithmic time, Mellin analysis is Fourier analysis with a real weight. -/
public theorem log_time (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = 𝓕 (fun t : ℝ ↦ Real.exp (-s.re * t) • f (Real.exp (-t)))
      (s.im / (2 * Real.pi)) :=
  mellin_eq_fourier f

/-- The inverse recovers each continuous observation on the positive axis. -/
public theorem inversion (σ : ℝ) :
    RoundTrip (mellin (E := ℂ)) (mellinInv σ) fun restored f ↦
      MellinConvergent f σ → VerticalIntegrable (mellin f) σ →
      ∀ x : ℝ, 0 < x → ContinuousAt f x → restored x = f x :=
  fun f hf hF _ hx hcont ↦ mellinInv_mellin_eq σ f hx hf hF hcont

/-- Accumulate coefficients at each positive integer. -/
@[expose] public noncomputable def prefixSum (f : ℕ → ℂ) (n : ℕ) :=
  ∑ k ∈ Icc 1 n, f k

/-- Extend the cumulative data to real inputs by holding between integer ticks. -/
@[expose] public noncomputable def staircase (f : ℕ → ℂ) (x : ℝ) :=
  prefixSum f ⌊x⌋₊

/-- Read the jump at n + 1 by comparing consecutive samples. -/
@[expose] public noncomputable def jump (g : ℝ → ℂ) (n : ℕ) :=
  g (↑(n + 1) : ℝ) - g n

/-- No positive-index coefficient is lost in passing to the staircase. -/
public theorem staircase_roundTrip :
    RoundTrip staircase jump (fun restored f ↦ ∀ n, restored n = f (n + 1)) :=
  fun f n ↦ by
    simp only [jump, staircase, Nat.floor_natCast, prefixSum]
    rw [sum_Icc_succ_top (Nat.succ_pos n), add_sub_cancel_left]

/-- A bound on the signed sum, allowing cancellation among the coefficients. -/
@[expose] public def Growth (f : ℕ → ℂ) (r : ℝ) : Prop :=
  prefixSum f =O[atTop] fun n ↦ (n : ℝ) ^ r

/-- The cumulative data observed at a complex frequency. -/
@[expose] public noncomputable def transform (f : ℕ → ℂ) (s : ℂ) :=
  s * mellin (staircase f) (-s)

private lemma below_one (f : ℕ → ℂ) {x : ℝ} (hx : x < 1) : staircase f x = 0 := by
  simp [staircase, Nat.floor_eq_zero.mpr hx, prefixSum]

/-- The exponent controlling the partial sums sets a half-plane of differentiability. -/
public theorem differentiable {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (bound : Growth f r)
    {s : ℂ} (hs : r < s.re) : DifferentiableAt ℂ (transform f) s := by
  have localInt : LocallyIntegrableOn (staircase f) (Set.Ioi 0) := by
    have h := locallyIntegrableOn_mul_sum_Icc f (m := 1)
      (le_refl (0 : ℝ)) (locallyIntegrableOn_const 1)
    unfold staircase prefixSum
    simpa using h.mono_set Set.Ioi_subset_Ici_self
  have top : staircase f =O[atTop] fun x ↦ x ^ (- -r) := by
    rw [neg_neg]
    exact (bound.comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
  have bot : staircase f =O[𝓝[>] 0] fun x ↦ x ^ (-(-s.re - 1)) := by
    apply IsBigO.of_bound'
    have small := gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [small.filter_mono nhdsWithin_le_nhds] with x hx
    simp [below_one f hx]
  have h := mellin_differentiableAt_of_isBigO_rpow (s := -s) (a := -r) (b := -s.re - 1)
    localInt top (by simpa using hs) bot (by simp)
  exact differentiableAt_id.mul (h.comp s differentiableAt_id.neg)

/-- The same exponent gives a domain for analytic continuation. -/
public theorem analytic {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (bound : Growth f r) :
    AnalyticOnNhd ℂ (transform f) {s : ℂ | r < s.re} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hs ↦ (differentiable hr bound hs).differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re)

/-- On the overlap with absolute convergence, the transform reads the original series. -/
public theorem transform_eq_series {f : ℕ → ℂ} {r : ℝ} (hr : 0 ≤ r) (bound : Growth f r)
    {s : ℂ} (hs : r < s.re) (conv : LSeriesSummable f s) :
    transform f s = LSeries f s := by
  rw [LSeries_eq_mul_integral f hr hs conv bound]
  unfold transform mellin
  congr 1
  rw [← integral_Ici_eq_integral_Ioi (x := (1 : ℝ))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · apply integral_congr_ae
    filter_upwards with x
    rw [smul_eq_mul, mul_comm, neg_add']
    rfl
  · intro x hx
    change staircase f x * _ = 0
    rw [below_one f (lt_of_not_ge hx), zero_mul]
  · intro x hx
    rw [below_one f (lt_of_le_of_lt (le_of_not_gt hx) zero_lt_one), smul_zero]

end N.Mellin
