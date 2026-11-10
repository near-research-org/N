import EEquation
import RH.Xi
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Analytic.Order
import PrimeNumberTheoremAnd.Erdos970.Consequences

namespace FTM.EEquationRH

open Complex Filter Asymptotics MeasureTheory Set ArithmeticFunction Topology
open FTM.EEquation

/-! ## The e relationship: the spun rings settle at one factor of `e` per ring -/

/-- The realigned ring of all rings `1..n` has `n`-th root tending to `e`. -/
theorem realign_root_tendsto_e :
    Tendsto (fun n : ℕ => (realignSize n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (Real.exp 1)) := by
  have hne : ∀ᶠ x : ℝ in atTop, (fun x : ℝ => x) x ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)⟩
  have hr := (isEquivalent_iff_tendsto_one hne).mp Erdos970.WeakPNT''
  have hn : Tendsto (fun n : ℕ => Chebyshev.psi (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    hr.comp tendsto_natCast_atTop_atTop
  have he := (Real.continuous_exp.tendsto 1).comp hn
  refine (tendsto_congr' ?_).mpr he
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [Function.comp_apply, Real.rpow_def_of_pos (by exact_mod_cast realignSize_pos n),
    log_realignSize, div_eq_mul_inv]

/-- The prime-only carry spin (size `primorial n`) has the same limit. -/
theorem primeSpin_root_tendsto_e :
    Tendsto (fun n : ℕ => (size ((primeList n).map (· - 1)) : ℝ) ^ ((n : ℝ)⁻¹)) atTop
      (𝓝 (Real.exp 1)) := by
  have hne : ∀ᶠ x : ℝ in atTop, (fun x : ℝ => x) x ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)⟩
  have hr := (isEquivalent_iff_tendsto_one hne).mp Erdos970.chebyshev_asymptotic
  have hn : Tendsto (fun n : ℕ => Chebyshev.theta (n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    hr.comp tendsto_natCast_atTop_atTop
  have he := (Real.continuous_exp.tendsto 1).comp hn
  refine (tendsto_congr' ?_).mpr he
  filter_upwards [eventually_ge_atTop 1] with n hn1
  rw [Function.comp_apply, Real.rpow_def_of_pos (by rw [primeSpin_size]; exact_mod_cast primorial_pos n),
    log_primeSpin_size, div_eq_mul_inv]

/-- The wobble is small against the count: this is the e relationship itself. -/
theorem wobble_div_tendsto_zero :
    Tendsto (fun n : ℕ => wobble n / n) atTop (𝓝 0) := by
  have hne : ∀ᶠ x : ℝ in atTop, (fun x : ℝ => x) x ≠ 0 :=
    eventually_atTop.mpr ⟨1, fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)⟩
  have hr := (isEquivalent_iff_tendsto_one hne).mp Erdos970.WeakPNT''
  have hn : Tendsto (fun n : ℕ => Chebyshev.psi (n : ℝ) / (n : ℝ) - 1) atTop (𝓝 0) := by
    simpa using (hr.comp tendsto_natCast_atTop_atTop).sub_const 1
  refine (tendsto_congr' ?_).mpr hn
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [wobble_eq]
  field_simp

/-! ## Each tick of the wobble as a Dirichlet coefficient -/

/-- One tick: the spin grows by `Λ(n)`, the count by one click. -/
noncomputable def stepCoeff (n : ℕ) : ℂ := (Λ n : ℂ) - 1

theorem stepCoeff_eq : stepCoeff = (fun n => (Λ n : ℂ)) - 1 := by
  funext n; simp [stepCoeff]

theorem sum_stepCoeff (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, stepCoeff k = ((wobble n : ℝ) : ℂ) := by
  rw [wobble_eq, Chebyshev.psi, Nat.floor_natCast]
  have hI : Finset.Icc 1 n = Finset.Ioc 0 n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hI]
  simp [stepCoeff, Finset.sum_sub_distrib]

theorem LSeriesSummable_stepCoeff {s : ℂ} (hs : 1 < s.re) : LSeriesSummable stepCoeff s := by
  rw [stepCoeff_eq]
  exact (LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)

/-- The ticks of the wobble sum to `-ζ'/ζ - ζ`: spinning minus cycling. -/
theorem LSeries_stepCoeff {s : ℂ} (hs : 1 < s.re) :
    LSeries stepCoeff s = -deriv riemannZeta s / riemannZeta s - riemannZeta s := by
  rw [stepCoeff_eq, LSeries_sub (LSeriesSummable_vonMangoldt hs) (LSeriesSummable_one_iff.mpr hs),
    LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, LSeries_one_eq_riemannZeta hs]

/-- The wobble as a step function of a real count. -/
noncomputable def Wt (t : ℝ) : ℂ := ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, stepCoeff k

theorem Wt_eq (t : ℝ) : Wt t = ((wobble ⌊t⌋₊ : ℝ) : ℂ) := sum_stepCoeff _

theorem Wt_eq_zero_of_lt_one {t : ℝ} (ht : t < 1) : Wt t = 0 := by
  have : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  simp [Wt, this]

theorem locallyIntegrableOn_Wt : LocallyIntegrableOn Wt (Ioi 0) := by
  have h := locallyIntegrableOn_mul_sum_Icc (m := 1) stepCoeff (le_refl (0 : ℝ))
    (g := fun _ => (1 : ℂ)) (locallyIntegrableOn_const _)
  have h' := h.mono_set Ioi_subset_Ici_self
  have e : (fun t : ℝ => (1 : ℂ) * ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, stepCoeff k) = Wt := by
    funext t; simp [Wt]
  rw [e] at h'
  exact h'

theorem norm_sum_stepCoeff_le (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, stepCoeff k‖ ≤ (Real.log 4 + 5) * n := by
  rw [sum_stepCoeff, Complex.norm_real, Real.norm_eq_abs, wobble_eq]
  have h1 := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) (by positivity)
  have h2 := Chebyshev.psi_nonneg (n : ℝ)
  have h3 : (0 : ℝ) ≤ n := by positivity
  rw [abs_le]
  constructor <;> nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

/-- For `Re s > 1` the ticks' series is `s` times the Mellin transform of the wobble at `-s`. -/
theorem LSeries_stepCoeff_eq_mellin {s : ℂ} (hs : 1 < s.re) :
    LSeries stepCoeff s = s * mellin Wt (-s) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, stepCoeff k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound (Real.log 4 + 5) (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_one, Real.norm_natCast]
    exact norm_sum_stepCoeff_le n
  rw [LSeries_eq_mul_integral _ zero_le_one hs (LSeriesSummable_stepCoeff hs) hO]
  congr 1
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]; simp
  rw [mellin]
  have hsub : Ioi (0 : ℝ) ∩ Ioi 1 = Ioi 1 := by
    ext t; simp only [mem_inter_iff, mem_Ioi]; constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  set g : ℝ → ℂ := fun t => (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, stepCoeff k) * (t : ℂ) ^ (-(s + 1))
  symm
  calc ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • Wt t
      = ∫ t in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator g t := by
        refine setIntegral_congr_ae measurableSet_Ioi ?_
        filter_upwards [hne] with t ht1 _
        by_cases h1 : 1 < t
        · rw [indicator_of_mem (mem_Ioi.mpr h1), smul_eq_mul, Wt]
          simp only [g]
          rw [show -s - 1 = -(s + 1) by ring, mul_comm]
        · have hlt : t < 1 := lt_of_le_of_ne (not_lt.mp h1) ht1
          rw [indicator_of_notMem (by simpa using h1), Wt_eq_zero_of_lt_one hlt, smul_zero]
    _ = ∫ t in Ioi (0 : ℝ) ∩ Ioi 1, g t := setIntegral_indicator measurableSet_Ioi
    _ = ∫ t in Ioi (1 : ℝ), g t := by rw [hsub]

theorem Wt_isBigO {C θ : ℝ} (hθ : 0 ≤ θ)
    (hW : ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ θ) :
    Wt =O[atTop] fun t : ℝ => t ^ θ := by
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hfl : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hC : 0 ≤ C := by
    have := hW 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
    exact le_trans (abs_nonneg _) this
  rw [Wt_eq, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |wobble ⌊t⌋₊| ≤ C * (⌊t⌋₊ : ℝ) ^ θ := hW _ hfl
    _ ≤ C * t ^ θ := by
        gcongr
        exact Nat.floor_le (by linarith)

/-- Under a wobble bound `C n^θ`, `s ↦ s · mellin Wt (-s)` continues holomorphically to `Re s > θ`. -/
theorem differentiableAt_mellin {C θ : ℝ} (hθ : 0 ≤ θ)
    (hW : ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    DifferentiableAt ℂ (fun z => z * mellin Wt (-z)) s := by
  have htop : Wt =O[atTop] fun t : ℝ => t ^ (-(-θ)) := by
    simpa using Wt_isBigO hθ hW
  have hbot : Wt =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-((-s).re - 1)) := by
    refine IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    rw [Wt_eq_zero_of_lt_one ht.2, norm_zero, zero_mul]
  have hm : DifferentiableAt ℂ (mellin Wt) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow locallyIntegrableOn_Wt htop
      (by simp; linarith) hbot (by simp)
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

/-! ## A bounded wobble leaves ζ no zeros: a zero would be a pole of the spinning series -/

theorem riemannZeta_ne_zero_on {C θ : ℝ} (hθ : 0 ≤ θ)
    (hW : ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ θ) {V : Set ℂ}
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVθ : ∀ z ∈ V, θ < z.re)
    (hV1 : ∀ z ∈ V, z ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ V) (hz₀1 : 1 < z₀.re) :
    ∀ ρ ∈ V, riemannZeta ρ ≠ 0 := by
  have hζ : AnalyticOnNhd ℂ riemannZeta V := by
    have : DifferentiableOn ℂ riemannZeta V := fun z hz =>
      (differentiableAt_riemannZeta (hV1 z hz)).differentiableWithinAt
    exact this.analyticOnNhd hVo
  have hG : AnalyticOnNhd ℂ (fun z => z * mellin Wt (-z)) V := by
    have : DifferentiableOn ℂ (fun z => z * mellin Wt (-z)) V := fun z hz =>
      (differentiableAt_mellin hθ hW (hVθ z hz)).differentiableWithinAt
    exact this.analyticOnNhd hVo
  have hζ' : AnalyticOnNhd ℂ (deriv riemannZeta) V := fun z hz => (hζ z hz).deriv
  set K : ℂ → ℂ := fun z => z * mellin Wt (-z) + riemannZeta z with hKdef
  have hK : AnalyticOnNhd ℂ K V := fun z hz => (hG z hz).add (hζ z hz)
  set H : ℂ → ℂ := fun z => riemannZeta z * K z + deriv riemannZeta z with hHdef
  have hH : AnalyticOnNhd ℂ H V := fun z hz => ((hζ z hz).mul (hK z hz)).add (hζ' z hz)
  have hev : H =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz₀1] with z hz
    have hz0 : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    simp only [hHdef, hKdef]
    rw [← LSeries_stepCoeff_eq_mellin hz, LSeries_stepCoeff hz]
    field_simp
    ring
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) V := fun _ _ => analyticAt_const
  have hzero : ∀ z ∈ V, H z = 0 := fun z hz =>
    hH.eqOn_of_preconnected_of_eventuallyEq hc hVc hz₀ hev hz
  intro ρ hρ hρ0
  have hderiv : deriv riemannZeta =ᶠ[𝓝 ρ] -(riemannZeta * K) := by
    filter_upwards [hVo.mem_nhds hρ] with z hz
    have := hzero z hz
    simp only [hHdef] at this
    simp only [Pi.neg_apply, Pi.mul_apply]
    linear_combination this
  have hfa := hζ ρ hρ
  have h1 := hfa.analyticOrderAt_deriv_add_one
  have hsub : (fun x => riemannZeta x - riemannZeta ρ) = riemannZeta := by
    funext x; rw [hρ0, sub_zero]
  rw [hsub, analyticOrderAt_congr hderiv, analyticOrderAt_neg,
    analyticOrderAt_mul hfa (hK ρ hρ)] at h1
  have h0 : analyticOrderAt riemannZeta z₀ ≠ ⊤ := by
    rw [(hζ z₀ hz₀).analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_of_one_lt_re hz₀1)]
    exact ENat.zero_ne_top
  have hfin : analyticOrderAt riemannZeta ρ ≠ ⊤ :=
    hζ.analyticOrderAt_ne_top_of_isPreconnected hVc hz₀ hρ h0
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin
  rw [← hn] at h1
  cases hk : analyticOrderAt K ρ with
  | top => rw [hk] at h1; simp at h1
  | coe m =>
    rw [hk] at h1
    norm_cast at h1
    omega

theorem isLinearMap_re : IsLinearMap ℝ (fun z : ℂ => z.re) :=
  ⟨fun x y => by simp, fun c x => by simp⟩

theorem isLinearMap_im_sub_re : IsLinearMap ℝ (fun z : ℂ => z.im - z.re) :=
  ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩

theorem isLinearMap_im_add_re : IsLinearMap ℝ (fun z : ℂ => z.im + z.re) :=
  ⟨fun x y => by simp; ring, fun c x => by simp; ring⟩

/-- **Wobble exponent ⇒ zero-free half-plane.** If the realigned ring stays within
`e^(n ± C n^θ)`, then `ζ` has no zeros with `Re s > θ`. -/
theorem riemannZeta_ne_zero_of_wobble {C θ : ℝ} (hθ : 0 ≤ θ)
    (hW : ∀ n : ℕ, 1 ≤ n → |wobble n| ≤ C * (n : ℝ) ^ θ)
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
    exact riemannZeta_ne_zero_on hθ hW hVo hVc (fun z hz => hz.1)
      (fun z hz h => by rw [h] at hz; simpa using hz.2)
      (z₀ := ⟨R, R⟩) ⟨by simpa using hRθ, by simp⟩ (by simpa using hR1)
      s ⟨hs, by simp only [Set.mem_setOf_eq]; linarith⟩
  · set V : Set ℂ := {z | θ < z.re} ∩ {z | z.im + z.re < 1}
    have hVo : IsOpen V := hopenθ.inter
      (isOpen_lt (Complex.continuous_im.add Complex.continuous_re) continuous_const)
    have hVc : IsPreconnected V :=
      ((convex_halfSpace_gt isLinearMap_re θ).inter
        (convex_halfSpace_lt isLinearMap_im_add_re 1)).isPreconnected
    exact riemannZeta_ne_zero_on hθ hW hVo hVc (fun z hz => hz.1)
      (fun z hz h => by rw [h] at hz; simpa using hz.2)
      (z₀ := ⟨R, -R⟩) ⟨by simpa using hRθ, by simp⟩ (by simpa using hR1)
      s ⟨hs, by simp only [Set.mem_setOf_eq]; linarith⟩

/-- **Pedro's RH in N.** If the match between spinning all rings and `e` wobbles by at most
`C·n^(1/2+ε)` for every `ε > 0`, then Mathlib's `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_wobble
    (hW : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |wobble n| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  have hright : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
    intro s hs
    obtain ⟨C, hC⟩ := hW ((s.re - 1 / 2) / 2) (by linarith)
    exact riemannZeta_ne_zero_of_wobble (by linarith) hC (by linarith)
  intro s hz htriv h1
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : RHXi.xi s = 0 := (RHXi.xi_zero_iff s).mpr ⟨hz, htriv, h1⟩
    have hxi' : RHXi.xi (1 - s) = 0 := by rw [RHXi.xi_one_sub]; exact hxi
    obtain ⟨hz', -, -⟩ := (RHXi.xi_zero_iff (1 - s)).mp hxi'
    exact hright (1 - s) (by simp; linarith) hz'
  · exact heq
  · exact absurd hz (hright s hgt)

/-- The same with only the prime rings spun (no towers): the primorial's wobble. -/
theorem riemannHypothesis_of_primeWobble
    (hP : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      |primeWobble n| ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_wobble
  intro ε hε
  obtain ⟨C, hC⟩ := hP ε hε
  refine ⟨C + 2 / ε, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle := primeWobble_le_wobble n
  have hgap := wobble_sub_primeWobble_le hn
  have hlog := Real.log_le_rpow_div hn0.le hε
  have hsq : Real.sqrt n * (n : ℝ) ^ ε = (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn0]
  have hsqn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hpow : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by positivity
  have hgap' : wobble n - primeWobble n ≤ 2 / ε * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
    calc wobble n - primeWobble n ≤ 2 * Real.sqrt n * Real.log n := hgap
      _ ≤ 2 * Real.sqrt n * ((n : ℝ) ^ ε / ε) := by gcongr
      _ = 2 / ε * (Real.sqrt n * (n : ℝ) ^ ε) := by field_simp
      _ = 2 / ε * (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by rw [hsq]
  have hP' := hC n hn
  rw [abs_le] at hP' ⊢
  constructor <;> nlinarith

#print axioms realign_root_tendsto_e
#print axioms primeSpin_root_tendsto_e
#print axioms wobble_div_tendsto_zero
#print axioms LSeries_stepCoeff
#print axioms LSeries_stepCoeff_eq_mellin
#print axioms riemannZeta_ne_zero_of_wobble
#print axioms riemannHypothesis_of_wobble
#print axioms riemannHypothesis_of_primeWobble

end FTM.EEquationRH
