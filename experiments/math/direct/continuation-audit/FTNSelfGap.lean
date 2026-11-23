import FTNSwayPDE

/-!
# Under RH the FTN integral itself obeys the PDE

`FTNSwayPDE.SelfGap` says: the integral `swayIntegral` itself (no unknown, no
abstract extension) obeys the PDE at every pair with positive `t`.
`FTNSwayPDE.RH_of_selfGap` already gives `SelfGap → RiemannHypothesis`.

This file proves the converse, hence `RiemannHypothesis ↔ SelfGap`.

Route. Under RH the walk obeys `|walk n| ≤ C · n^(1/2+ε)` for every `ε > 0`
(`LittlewoodResults.RH_iff_classBound`). With that bound `nativeTransform` is
complex-differentiable at every `s` with `1/2 < Re s`
(`LowerLeg.Fm_differentiableAt`, which is Mathlib's
`mellin_differentiableAt_of_isBigO_rpow`). Under RH `filledInverse` is
differentiable on the same half-plane, and the two agree where `1 < Re s`.
The half-plane is convex, so by the identity theorem they agree on all of it.
Therefore the integral itself equals `filledInverse (point t u) / point t u`
for every `t > 0`, and the PDE follows from complex differentiability.

The equalities here are equalities of values. That the integral converges
under RH for every `t > 0` (so no default value is involved) is proved in the
supplementary module `FTNSelfGapConvergence`.

No new definition is introduced.
-/
namespace FTNSelfGap
open Complex Set Filter Topology
open FTNSwayPDE FTNInverseExtensionAudit FTNRemoveExcludedPoint

/-- From RH: the bound on the walk of μ, for every `n` (zero included), in the
shape `LowerLeg.Fm_differentiableAt` consumes. -/
theorem mertens_bound_of_RH (hRH : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤
        C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  obtain ⟨C, hC⟩ := LittlewoodResults.RH_iff_classBound.mp hRH ε hε
  refine ⟨C, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpos : (0 : ℝ) < (1 : ℝ) / 2 + ε := by linarith
    have hempty : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by norm_num)
    rw [hempty, Finset.sum_empty, norm_zero, Nat.cast_zero, Real.zero_rpow hpos.ne', mul_zero]
  · have hb : |((NoPriors.M n : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := hC n hn
    have hcast : ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℂ) =
        ((NoPriors.M n : ℤ) : ℂ) := by
      unfold NoPriors.M
      rw [Int.cast_sum]
    rw [hcast, Complex.norm_intCast]
    exact hb

/-- Under RH the transform of the walk is complex-differentiable at every
point with real part above one half. The proof is `LowerLeg.Fm_differentiableAt`,
that is, Mathlib's Mellin differentiability under the bound. That the integral
converges there is stated on its own in `FTNSelfGapConvergence`. -/
theorem nativeTransform_differentiableAt_of_RH (hRH : RiemannHypothesis) {s : ℂ}
    (hs : (1 : ℝ) / 2 < s.re) : DifferentiableAt ℂ nativeTransform s := by
  have hfun : nativeTransform = LowerLeg.Fm := funext nativeTransform_eq_existing
  rw [hfun]
  have hε : 0 < (s.re - 1 / 2) / 2 := by linarith
  exact LowerLeg.Fm_differentiableAt (σ := (1 : ℝ) / 2 + (s.re - 1 / 2) / 2) (by linarith)
    (mertens_bound_of_RH hRH _ hε) (by linarith)

/-- Where the real part exceeds one, with no hypothesis, the filled inverse is
the transform. -/
theorem filled_eq_nativeTransform_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    filledInverse s = nativeTransform s := by
  have hs1 : s ≠ 1 := by
    intro h
    rw [h] at hs
    simp at hs
  rw [filled_eq_inverse hs1]
  exact (eq_inv_of_mul_eq_one_right (native_inverse_on_initial_domain hs)).symm

/-- Under RH the transform equals the filled inverse on the whole half-plane. -/
theorem nativeTransform_eq_filled_of_RH (hRH : RiemannHypothesis) {s : ℂ}
    (hs : (1:ℝ)/2 < s.re) : nativeTransform s = filledInverse s := by
  have hN : DifferentiableOn ℂ nativeTransform fullDomain := fun z hz =>
    (nativeTransform_differentiableAt_of_RH hRH hz).differentiableWithinAt
  have hNa : AnalyticOnNhd ℂ nativeTransform fullDomain := hN.analyticOnNhd fullDomain_open
  have hFa : AnalyticOnNhd ℂ filledInverse fullDomain :=
    (filled_holomorphic_of_RH hRH).analyticOnNhd fullDomain_open
  have hconn : IsPreconnected fullDomain :=
    (convex_halfSpace_re_gt ((1 : ℝ) / 2)).isPreconnected
  have h2 : (2 : ℂ) ∈ fullDomain := by
    show (1 : ℝ) / 2 < (2 : ℂ).re
    norm_num
  have hev : nativeTransform =ᶠ[𝓝 (2 : ℂ)] filledInverse := by
    have hv : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hv] with z hz
    exact (filled_eq_nativeTransform_of_one_lt_re hz).symm
  exact hNa.eqOn_of_preconnected_of_eventuallyEq hFa hconn h2 hev hs

/-- A pair with positive `t` sits in the half-plane. -/
theorem half_lt_point_re {t : ℝ} (ht : 0 < t) (u : ℝ) : (1 : ℝ) / 2 < (point t u).re := by
  have hpos : 0 < N.τ * t := mul_pos tau_pos ht
  simp only [point]
  linarith

/-- Under RH the integral itself is the filled inverse over the point, at
every pair with positive `t`. -/
theorem swayIntegral_eq_filled_of_RH (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 < t) (u : ℝ) :
    swayIntegral t u = filledInverse (point t u) / point t u := by
  rw [swayIntegral_eq ht.le u, nativeTransform_eq_filled_of_RH hRH (half_lt_point_re ht u)]

/-- Under RH the integral itself obeys the PDE at every pair with positive `t`. -/
theorem selfGap_of_RH (hRH : RiemannHypothesis) : SelfGap := by
  intro t u ht
  have hz : point t u ∈ fullDomain := half_lt_point_re ht u
  have hK : DifferentiableAt ℂ (fun z : ℂ => filledInverse z / z) (point t u) :=
    ((filled_holomorphic_of_RH hRH).differentiableAt (fullDomain_open.mem_nhds hz)).div
      differentiableAt_id (point_ne_zero ht.le u)
  apply pdeAt_of_differentiableAt hK
  have hopen : {p : ℝ × ℝ | 0 < p.1} ∈ 𝓝 ((t, u) : ℝ × ℝ) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds ht
  filter_upwards [hopen] with p hp
  exact swayIntegral_eq_filled_of_RH hRH hp p.2

/-- RH is exactly the statement that the integral itself obeys the PDE at
every pair with positive `t`. -/
theorem RH_iff_selfGap : RiemannHypothesis ↔ SelfGap :=
  ⟨selfGap_of_RH, RH_of_selfGap⟩

end FTNSelfGap
#print axioms FTNSelfGap.nativeTransform_eq_filled_of_RH
#print axioms FTNSelfGap.swayIntegral_eq_filled_of_RH
#print axioms FTNSelfGap.selfGap_of_RH
#print axioms FTNSelfGap.RH_iff_selfGap
