import RH.F001BwdNative
import RH.Xi
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Bridge: the native Mertens form of RH implies Mathlib's `RiemannHypothesis`

Native form (`RH.F001Bwd.MertensNative`): for every `k ≥ 1` there is `C` with
`M(x)^(2k) ≤ C·x^(k+2)`, where `M(x) = μ(1) + … + μ(x)` and `μ(n)` is `0` when a prime is
used twice, else `±1` by the parity of the moves.

Route (`notes/rh-in-prime-language.md`):
1. `LSeries μ s = s · mellin Mt (−s)` for `Re s > 1`, `Mt t = M(⌊t⌋)` (Abel summation).
2. If `|M(x)| ≤ C·x^θ`, `s ↦ s · mellin Mt (−s)` is differentiable for `Re s > θ`.
3. `ζ(s) · LSeries μ s = 1` for `Re s > 1` extends to `Re s > θ` (identity theorem): no zeros.
4. Every `θ > ½`, then the mirror law: `RiemannHypothesis`.

This file: all four steps.
-/

open Complex Filter Asymptotics MeasureTheory Set ArithmeticFunction Topology
open scoped ArithmeticFunction.Moebius

namespace RH.Bridge

/-- The Mertens partial sum as a step function of a real variable: `Mt t = M(⌊t⌋)`. -/
noncomputable def Mt (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((μ k : ℤ) : ℂ)

theorem Mt_natCast (n : ℕ) : Mt n = (RH.F001Bwd.M n : ℂ) := by
  simp [Mt, RH.F001Bwd.M]

theorem Mt_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : Mt t = 0 := by
  have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  simp [Mt, this]

theorem Mt_eq_M_floor (t : ℝ) : Mt t = (RH.F001Bwd.M ⌊t⌋₊ : ℂ) := by
  simp [Mt, RH.F001Bwd.M]

theorem norm_sum_moebius_le (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, ((μ k : ℤ) : ℂ)‖ ≤ n := by
  calc ‖∑ k ∈ Finset.Icc 1 n, ((μ k : ℤ) : ℂ)‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖((μ k : ℤ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
        gcongr with k
        rw [Complex.norm_intCast]
        exact_mod_cast abs_moebius_le_one
    _ = n := by simp

theorem locallyIntegrableOn_Mt : LocallyIntegrableOn Mt (Ioi 0) := by
  have h := locallyIntegrableOn_mul_sum_Icc (m := 1) (fun k => ((μ k : ℤ) : ℂ)) (le_refl (0 : ℝ))
    (g := fun _ => (1 : ℂ)) (locallyIntegrableOn_const _)
  have h' := h.mono_set Ioi_subset_Ici_self
  have e : (fun t : ℝ => (1 : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((μ k : ℤ) : ℂ)) = Mt := by
    funext t; simp [Mt]
  rw [e] at h'
  exact h'

/-- Step 1. For `Re s > 1`, the Möbius L-series is `s` times the Mellin transform of `Mt` at `−s`. -/
theorem LSeries_moebius_eq_mellin {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((μ n : ℤ) : ℂ)) s = s * mellin Mt (-s) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ((μ k : ℤ) : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one, one_mul, Real.norm_natCast]
    exact norm_sum_moebius_le n
  rw [LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_moebius_iff.mpr hs) hO]
  congr 1
  -- ∫ over Ioi 1 equals ∫ over Ioi 0, since the integrand vanishes on (0, 1) and {1} is null
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]; simp
  rw [mellin]
  have hsub : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := by
    ext t; simp only [mem_inter_iff, mem_Ioi]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  set g : ℝ → ℂ := fun t => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((μ k : ℤ) : ℂ)) * (t : ℂ) ^ (-(s + 1))
  symm
  calc ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • Mt t
      = ∫ t in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator g t := by
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [hne] with t ht1 _
        by_cases h1 : 1 < t
        · rw [indicator_of_mem (mem_Ioi.mpr h1), smul_eq_mul, Mt]
          simp only [g]
          rw [show -s - 1 = -(s + 1) by ring, mul_comm]
        · have hlt : t < 1 := lt_of_le_of_ne (not_lt.mp h1) ht1
          rw [indicator_of_notMem (by simpa using h1), Mt_eq_zero_of_lt_one hlt, smul_zero]
    _ = ∫ t in Ioi (0 : ℝ) ∩ Ioi 1, g t := setIntegral_indicator measurableSet_Ioi
    _ = ∫ t in Ioi (1 : ℝ), g t := by rw [hsub]

/-- A bound `|M(x)| ≤ C·x^θ` makes `Mt` big-O of `t^θ` at infinity. -/
theorem Mt_isBigO {C θ : ℝ} (hθ : 0 ≤ θ)
    (hM : ∀ x : ℕ, 1 ≤ x → |(RH.F001Bwd.M x : ℝ)| ≤ C * (x : ℝ) ^ θ) :
    Mt =O[atTop] fun t : ℝ => t ^ θ := by
  have hC : 0 ≤ C := by
    have := hM 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
    exact le_trans (abs_nonneg _) this
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  rw [Mt_eq_M_floor, Complex.norm_intCast, Real.norm_of_nonneg (by positivity)]
  calc |(RH.F001Bwd.M ⌊t⌋₊ : ℝ)| ≤ C * (⌊t⌋₊ : ℝ) ^ θ := hM _ hfl
    _ ≤ C * t ^ θ := by
        gcongr
        exact Nat.floor_le (by linarith)

/-- Step 2. Under `|M(x)| ≤ C·x^θ`, `s ↦ s · mellin Mt (−s)` is differentiable on `Re s > θ`. -/
theorem differentiableAt_mellin {C θ : ℝ} (hθ : 0 ≤ θ)
    (hM : ∀ x : ℕ, 1 ≤ x → |(RH.F001Bwd.M x : ℝ)| ≤ C * (x : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (fun z => z * mellin Mt (-z)) s := by
  have htop : Mt =O[atTop] fun t : ℝ => t ^ (-(-θ)) := by
    simpa using Mt_isBigO hθ hM
  have hbot : Mt =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-((-s).re - 1)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [Mt_eq_zero_of_lt_one ht.2, norm_zero, zero_mul]
  have hm : DifferentiableAt ℂ (mellin Mt) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow locallyIntegrableOn_Mt htop
      (by simp; linarith) hbot (by simp)
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

/-- Step 3. On an open preconnected set inside `Re z > θ` that avoids `1` and reaches `Re z > 1`,
`ζ(z) · (z · mellin Mt (−z)) = 1`. -/
theorem zeta_mul_G_eq_one_on {C θ : ℝ} (hθ : 0 ≤ θ)
    (hM : ∀ x : ℕ, 1 ≤ x → |(RH.F001Bwd.M x : ℝ)| ≤ C * (x : ℝ) ^ θ) {V : Set ℂ}
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVθ : ∀ z ∈ V, θ < z.re)
    (hV1 : ∀ z ∈ V, z ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hz₀1 : 1 < z₀.re) :
    ∀ z ∈ V, riemannZeta z * (z * mellin Mt (-z)) = 1 := by
  have hdiff : DifferentiableOn ℂ (fun z => riemannZeta z * (z * mellin Mt (-z))) V := by
    intro z hz
    exact ((differentiableAt_riemannZeta (hV1 z hz)).mul
      (differentiableAt_mellin hθ hM (hVθ z hz))).differentiableWithinAt
  have han := hdiff.analyticOnNhd hVo
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => (1 : ℂ)) V := fun _ _ => analyticAt_const
  have hev : (fun z => riemannZeta z * (z * mellin Mt (-z))) =ᶠ[𝓝 z₀] fun _ => (1 : ℂ) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz₀1] with z hz
    rw [← LSeries_moebius_eq_mellin hz, ← LSeries_zeta_eq_riemannZeta hz]
    exact LSeries_zeta_mul_Lseries_moebius hz
  exact fun z hz => han.eqOn_of_preconnected_of_eventuallyEq hc hVc hz₀ hev hz

theorem isLinearMap_re : IsLinearMap ℝ (fun z : ℂ => z.re) :=
  ⟨fun x y => by simp, fun c x => by simp⟩

theorem isLinearMap_im_sub_re : IsLinearMap ℝ (fun z : ℂ => z.im - z.re) :=
  ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩

theorem isLinearMap_im_add_re : IsLinearMap ℝ (fun z : ℂ => z.im + z.re) :=
  ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩

/-- Step 3, conclusion: a bound `|M(x)| ≤ C·x^θ` leaves ζ no zeros with `Re s > θ`. -/
theorem riemannZeta_ne_zero_of_bound {C θ : ℝ} (hθ : 0 ≤ θ)
    (hM : ∀ x : ℕ, 1 ≤ x → |(RH.F001Bwd.M x : ℝ)| ≤ C * (x : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) : riemannZeta s ≠ 0 := by
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1
  set R : ℝ := max θ 1 + 1 with hRdef
  have hR1 : 1 < R := by have := le_max_right θ 1; linarith
  have hRθ : θ < R := by have := le_max_left θ 1; linarith
  have hopenθ : IsOpen {z : ℂ | θ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rcases le_or_gt 0 s.im with him | him
  · set V : Set ℂ := {z | θ < z.re} ∩ {z | -1 < z.im - z.re}
    have hVo : IsOpen V := hopenθ.inter
      (isOpen_lt continuous_const (Complex.continuous_im.sub Complex.continuous_re))
    have hVc : IsPreconnected V :=
      ((convex_halfSpace_gt isLinearMap_re θ).inter
        (convex_halfSpace_gt isLinearMap_im_sub_re (-1))).isPreconnected
    have key := zeta_mul_G_eq_one_on hθ hM hVo hVc (fun z hz => hz.1)
      (fun z hz h => by rw [h] at hz; simpa using hz.2)
      (z₀ := ⟨R, R⟩) ⟨by simpa using hRθ, by simp⟩ (by simpa using hR1)
      s ⟨hs, by simp only [Set.mem_setOf_eq]; linarith⟩
    intro hz
    rw [hz, zero_mul] at key
    exact zero_ne_one key
  · set V : Set ℂ := {z | θ < z.re} ∩ {z | z.im + z.re < 1}
    have hVo : IsOpen V := hopenθ.inter
      (isOpen_lt (Complex.continuous_im.add Complex.continuous_re) continuous_const)
    have hVc : IsPreconnected V :=
      ((convex_halfSpace_gt isLinearMap_re θ).inter
        (convex_halfSpace_lt isLinearMap_im_add_re 1)).isPreconnected
    have key := zeta_mul_G_eq_one_on hθ hM hVo hVc (fun z hz => hz.1)
      (fun z hz h => by rw [h] at hz; simpa using hz.2)
      (z₀ := ⟨R, -R⟩) ⟨by simpa using hRθ, by simp⟩ (by simpa using hR1)
      s ⟨hs, by simp only [Set.mem_setOf_eq]; linarith⟩
    intro hz
    rw [hz, zero_mul] at key
    exact zero_ne_one key

/-- **Step 4.** The native Mertens form of RH implies Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_mertensNative (h : RH.F001Bwd.MertensNative) :
    RiemannHypothesis := by
  have hR := RH.F001Bwd.mertensNative_iff_real.mp h
  have hright : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
    intro s hs
    obtain ⟨C, hC⟩ := hR ((s.re - 1 / 2) / 2) (by linarith)
    exact riemannZeta_ne_zero_of_bound (by linarith) hC (by linarith)
  intro s hz htriv h1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : RHXi.xi s = 0 := (RHXi.xi_zero_iff s).mpr ⟨hz, htriv, h1⟩
    have hxi' : RHXi.xi (1 - s) = 0 := by rw [RHXi.xi_one_sub]; exact hxi
    obtain ⟨hz', -, -⟩ := (RHXi.xi_zero_iff (1 - s)).mp hxi'
    exact hright (1 - s) (by simp; linarith) hz'
  · exact heq
  · exact absurd hz (hright s hgt)

/-- The native score (Liouville) form of RH implies Mathlib's `RiemannHypothesis`. -/
theorem riemannHypothesis_of_liouvilleNative (h : RH.F001Bwd.LiouvilleNative) :
    RiemannHypothesis :=
  riemannHypothesis_of_mertensNative (RH.F001Bwd.liouvilleNative_iff_mertensNative.mp h)

end RH.Bridge

#print axioms RH.Bridge.LSeries_moebius_eq_mellin
#print axioms RH.Bridge.differentiableAt_mellin
#print axioms RH.Bridge.riemannZeta_ne_zero_of_bound
#print axioms RH.Bridge.riemannHypothesis_of_mertensNative
#print axioms RH.Bridge.riemannHypothesis_of_liouvilleNative
