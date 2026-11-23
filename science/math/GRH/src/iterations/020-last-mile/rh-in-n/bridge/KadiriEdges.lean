import PrimeNumberTheoremAnd.IEANTN.Kadiri
import ZetaPartialFractions
import KadiriFilter

open MeasureTheory Complex Filter Topology

/-!
# The horizontal edges of the Kadiri rectangle vanish (Kadiri 2005, Theorem 3.1, `q = 1`)

Primed copies `Kadiri.top_horizontal_vanishes'` and `Kadiri.bot_horizontal_vanishes'` of the
open (unproved) sublemmas `kadiri_thm_3_1_q1_top_horizontal_vanishes` /
`kadiri_thm_3_1_q1_bot_horizontal_vanishes`, with exactly the same hypotheses and conclusions
(the limit is along the plain filter `atTop`, over **all** real heights, including heights through
or near zero ordinates).

Route. For `s = σ + iT` and `w = 2 + iT`, the partial-fraction expansion of `ζ'/ζ`
(`ZetaPartialFractions.logDeriv_partial_fractions_holds`) gives
`-ζ'/ζ(s) = -∑_{near} m_ρ/(s-ρ) + R(σ)`, where "near" means `|T - Im ρ| < 1` and
`|R(σ)| = O(log |T|)` off the zeros. No Riemann–von Mangoldt input is needed: the local zero mass
`∑_ρ m_ρ Re 1/(2+iT-ρ)` is `O(log |T|)` by taking real parts in the same expansion at `2 + iT`
against `2` (Davenport, Ch. 15); it controls both the near count and the far tail.
With `g(σ) = Φ(-(σ+iT))`, `|g| = O(1/|T|)` (one integration by parts) and `g` is
`O(1/|T|)`-Lipschitz (Cauchy estimate). The near terms split as
`g(β)/(s-ρ) + (g(σ)-g(β))/(s-ρ)`: the second is bounded by the Lipschitz constant, and the
first has a signed integral `|∫ dσ/(σ - z)| ≤ 2(|log a| + |log(2+2a)| + π)` (complex logarithm),
uniformly in the distance of `z` to the segment. When `T` is exactly a zero ordinate and the
integrand is still integrable, a real pole with nonzero coefficient would contradict
integrability (`edges_poles_integral_bound`); if the integrand is not integrable, the Bochner
integral is `0`. Altogether the edge integral is `O(log |T| / |T|)` (`edges_main_bound`).

Corollaries along `KadiriFilter.atTopOffOrdinates` are included for convenience.
-/

namespace Kadiri

/-- `‖log w‖ ≤ |log lo| + |log hi| + π` when `lo ≤ ‖w‖ ≤ hi`. -/
lemma edges_norm_log_le {w : ℂ} {lo hi : ℝ} (hlo : 0 < lo) (hw1 : lo ≤ ‖w‖) (hw2 : ‖w‖ ≤ hi) :
    ‖Complex.log w‖ ≤ |Real.log lo| + |Real.log hi| + Real.pi := by
  have hw0 : 0 < ‖w‖ := lt_of_lt_of_le hlo hw1
  have h1 : |Real.log ‖w‖| ≤ |Real.log lo| + |Real.log hi| := by
    rcases le_total 0 (Real.log ‖w‖) with h | h
    · rw [abs_of_nonneg h]
      have h2 : Real.log ‖w‖ ≤ Real.log hi := Real.log_le_log hw0 hw2
      have h3 : Real.log hi ≤ |Real.log hi| := le_abs_self _
      linarith [abs_nonneg (Real.log lo)]
    · rw [abs_of_nonpos h]
      have h2 : Real.log lo ≤ Real.log ‖w‖ := Real.log_le_log hlo hw1
      have h3 : -Real.log lo ≤ |Real.log lo| := neg_le_abs _
      linarith [abs_nonneg (Real.log hi)]
  calc ‖Complex.log w‖ ≤ |(Complex.log w).re| + |(Complex.log w).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ = |Real.log ‖w‖| + |w.arg| := by rw [Complex.log_re, Complex.log_im]
    _ ≤ (|Real.log lo| + |Real.log hi|) + Real.pi := add_le_add h1 (Complex.abs_arg_le_pi w)

/-- The signed pole integral `∫_A^B dx/(x - z)` off the real axis is bounded independently of
how close `z` is to the segment. -/
lemma edges_integral_inv_sub_bound {A B d : ℝ} (_hAB : A ≤ B) (hd : 0 < d) {z : ℂ}
    (hz : z.im ≠ 0) (hzA : A + d ≤ z.re) (hzB : z.re ≤ B - d) (hzi : |z.im| ≤ 1) :
    ‖∫ x in A..B, 1 / ((x : ℂ) - z)‖ ≤
      2 * (|Real.log d| + |Real.log (B - A + 1)| + Real.pi) := by
  have hne : ∀ x : ℝ, (x : ℂ) - z ≠ 0 := by
    intro x h
    apply hz
    have := congrArg Complex.im h
    simpa using this.symm
  have hslit : ∀ x : ℝ, (x : ℂ) - z ∈ Complex.slitPlane := fun x =>
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simpa using hz))
  have hderiv : ∀ x ∈ Set.uIcc A B,
      HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) - z)) (1 / ((x : ℂ) - z)) x := by
    intro x _
    have hf : HasDerivAt (fun y : ℝ => (y : ℂ) - z) 1 x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).sub_const z
    exact hf.clog_real (hslit x)
  have hcont : Continuous (fun x : ℝ => 1 / ((x : ℂ) - z)) :=
    continuous_const.div (by fun_prop) hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hnB1 : d ≤ ‖(B : ℂ) - z‖ := by
    have h := Complex.abs_re_le_norm ((B : ℂ) - z)
    have hre : ((B : ℂ) - z).re = B - z.re := by simp
    rw [hre, abs_of_nonneg (by linarith)] at h
    linarith
  have hnB2 : ‖(B : ℂ) - z‖ ≤ B - A + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im ((B : ℂ) - z)
    have hre : ((B : ℂ) - z).re = B - z.re := by simp
    have him : ((B : ℂ) - z).im = -z.im := by simp
    rw [hre, him, abs_neg, abs_of_nonneg (by linarith)] at h
    linarith
  have hnA1 : d ≤ ‖(A : ℂ) - z‖ := by
    have h := Complex.abs_re_le_norm ((A : ℂ) - z)
    have hre : ((A : ℂ) - z).re = A - z.re := by simp
    rw [hre, abs_of_nonpos (by linarith)] at h
    linarith
  have hnA2 : ‖(A : ℂ) - z‖ ≤ B - A + 1 := by
    have h := Complex.norm_le_abs_re_add_abs_im ((A : ℂ) - z)
    have hre : ((A : ℂ) - z).re = A - z.re := by simp
    have him : ((A : ℂ) - z).im = -z.im := by simp
    rw [hre, him, abs_neg, abs_of_nonpos (by linarith)] at h
    linarith
  calc ‖Complex.log ((B : ℂ) - z) - Complex.log ((A : ℂ) - z)‖
      ≤ ‖Complex.log ((B : ℂ) - z)‖ + ‖Complex.log ((A : ℂ) - z)‖ := norm_sub_le _ _
    _ ≤ (|Real.log d| + |Real.log (B - A + 1)| + Real.pi) +
        (|Real.log d| + |Real.log (B - A + 1)| + Real.pi) :=
        add_le_add (edges_norm_log_le hd hnB1 hnB2) (edges_norm_log_le hd hnA1 hnA2)
    _ = 2 * (|Real.log d| + |Real.log (B - A + 1)| + Real.pi) := by ring

/-- A simple pole on the real segment, plus a function continuous there, is not integrable. -/
lemma edges_not_intervalIntegrable {A B x₀ : ℝ} (hA : A < x₀) (hB : x₀ < B) {c : ℂ}
    (hc : c ≠ 0) {R : ℝ → ℂ} (hR : ContinuousAt R x₀) :
    ¬ IntervalIntegrable (fun x : ℝ => c / ((x : ℂ) - x₀) + R x) volume A B := by
  refine not_intervalIntegrable_of_sub_inv_isBigO_punctured ?_ (by linarith)
    (Set.Icc_subset_uIcc ⟨hA.le, hB.le⟩)
  set M : ℝ := ‖R x₀‖ + 1 with hM_def
  have hM : 0 < M := by positivity
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hR' : ∀ᶠ x in 𝓝 x₀, ‖R x‖ ≤ M := by
    have h := hR.norm.eventually (gt_mem_nhds (show ‖R x₀‖ < M by linarith))
    filter_upwards [h] with x hx using hx.le
  have hnear : ∀ᶠ x in 𝓝 x₀, |x - x₀| < ‖c‖ / (2 * M) := by
    have h : Metric.ball x₀ (‖c‖ / (2 * M)) ∈ 𝓝 x₀ := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [h] with x hx
    simpa [Real.dist_eq] using hx
  refine Asymptotics.IsBigO.of_bound (2 / ‖c‖) ?_
  filter_upwards [nhdsWithin_le_nhds hR', nhdsWithin_le_nhds hnear, self_mem_nhdsWithin]
    with x hx1 hx2 hx3
  have hxne : x - x₀ ≠ 0 := sub_ne_zero.mpr hx3
  have hpos : 0 < |x - x₀| := abs_pos.mpr hxne
  have hcx : ‖c / ((x : ℂ) - x₀)‖ = ‖c‖ / |x - x₀| := by
    rw [norm_div, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h1 : ‖c / ((x : ℂ) - x₀)‖ - ‖R x‖ ≤ ‖c / ((x : ℂ) - x₀) + R x‖ := by
    have := norm_sub_norm_le (c / ((x : ℂ) - x₀)) (-R x)
    simpa using this
  have h2 : M ≤ ‖c‖ / (2 * |x - x₀|) := by
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hx2
    nlinarith
  have h3 : ‖c‖ / |x - x₀| = 2 * (‖c‖ / (2 * |x - x₀|)) := by
    field_simp
  rw [hcx] at h1
  have hlow : ‖c‖ / (2 * |x - x₀|) ≤ ‖c / ((x : ℂ) - x₀) + R x‖ := by linarith
  rw [Real.norm_eq_abs, abs_inv]
  calc |x - x₀|⁻¹ = (2 / ‖c‖) * (‖c‖ / (2 * |x - x₀|)) := by field_simp
    _ ≤ (2 / ‖c‖) * ‖c / ((x : ℂ) - x₀) + R x‖ := by gcongr

/-- **Key one-dimensional lemma.** A finite sum of simple poles `c_i/(x - z_i)` with the
poles inside the strip above/below the segment `[A + d, B - d]`, if integrable on `[A, B]`,
has integral bounded by `K · ∑ ‖c_i‖`, uniformly in how close the poles are to the
segment. Real poles with nonzero coefficient are excluded by non-integrability. -/
lemma edges_poles_integral_bound {ι : Type*} [DecidableEq ι] (S : Finset ι) (z c : ι → ℂ)
    (hinj : Set.InjOn z S) {A B d : ℝ} (hAB : A < B) (hd : 0 < d)
    (hz : ∀ i ∈ S, A + d ≤ (z i).re ∧ (z i).re ≤ B - d ∧ |(z i).im| ≤ 1)
    (hint : IntervalIntegrable (fun x : ℝ => ∑ i ∈ S, c i / ((x : ℂ) - z i)) volume A B) :
    ‖∫ x in A..B, ∑ i ∈ S, c i / ((x : ℂ) - z i)‖ ≤
      (2 * (|Real.log d| + |Real.log (B - A + 1)| + Real.pi)) * ∑ i ∈ S, ‖c i‖ := by
  set K := 2 * (|Real.log d| + |Real.log (B - A + 1)| + Real.pi) with hK
  by_cases hbad : ∃ i ∈ S, (z i).im = 0 ∧ c i ≠ 0
  · exfalso
    obtain ⟨i₀, hi₀, him, hc⟩ := hbad
    set x₀ : ℝ := (z i₀).re with hx₀
    have hz₀ : z i₀ = (x₀ : ℂ) := Complex.ext (by simp [x₀]) (by simp [him])
    obtain ⟨h1, h2, -⟩ := hz i₀ hi₀
    have hR : ContinuousAt (fun x : ℝ => ∑ i ∈ S.erase i₀, c i / ((x : ℂ) - z i)) x₀ := by
      apply tendsto_finsetSum
      intro i hi
      have hne : (x₀ : ℂ) - z i ≠ 0 := by
        intro h
        have h' : z i = z i₀ := by rw [hz₀]; exact (sub_eq_zero.mp h).symm
        exact (Finset.ne_of_mem_erase hi) (hinj (Finset.mem_of_mem_erase hi) hi₀ h')
      exact (continuousAt_const.div (by fun_prop) hne)
    apply edges_not_intervalIntegrable (A := A) (B := B) (by linarith) (by linarith) hc hR
    have hfun : (fun x : ℝ => ∑ i ∈ S, c i / ((x : ℂ) - z i)) =
        (fun x : ℝ => c i₀ / ((x : ℂ) - x₀) + ∑ i ∈ S.erase i₀, c i / ((x : ℂ) - z i)) := by
      funext x
      rw [← Finset.add_sum_erase S _ hi₀, hz₀]
    rw [← hfun]
    exact hint
  · push Not at hbad
    have hterm : ∀ i ∈ S, IntervalIntegrable (fun x : ℝ => c i / ((x : ℂ) - z i)) volume A B := by
      intro i hi
      by_cases hci : c i = 0
      · simp [hci]
      · have him : (z i).im ≠ 0 := fun h => hci (hbad i hi h)
        have hne : ∀ x : ℝ, (x : ℂ) - z i ≠ 0 := by
          intro x h
          apply him
          have := congrArg Complex.im h
          simpa using this.symm
        exact (continuous_const.div (by fun_prop) hne).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum hterm]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hci : c i = 0
    · simp [hci]
    · have him : (z i).im ≠ 0 := fun h => hci (hbad i hi h)
      obtain ⟨h1, h2, h3⟩ := hz i hi
      have hb := edges_integral_inv_sub_bound hAB.le hd him h1 h2 h3
      have heq : (∫ x in A..B, c i / ((x : ℂ) - z i)) =
          c i * ∫ x in A..B, 1 / ((x : ℂ) - z i) := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext x
        ring
      rw [heq, norm_mul, mul_comm K]
      exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)


section Laplace

variable {φ : ℝ → ℂ} {b : ℝ}

/-- Endpoint domination of the exponential weight on `[lo, hi]`. -/
lemma edges_weight_norm_le {ψ : ℝ → ℂ} {lo hi σ x : ℝ} (hlo : lo ≤ σ) (hhi : σ ≤ hi) :
    ‖cexp ((σ : ℂ) * (x : ℂ)) * ψ x‖ ≤
      ‖cexp ((lo : ℂ) * (x : ℂ)) * ψ x‖ + ‖cexp ((hi : ℂ) * (x : ℂ)) * ψ x‖ := by
  have hnorm (τ : ℝ) : ‖cexp ((τ : ℂ) * (x : ℂ)) * ψ x‖ = Real.exp (τ * x) * ‖ψ x‖ := by
    rw [norm_mul, Complex.norm_exp]
    have hτ : ((τ : ℂ) * (x : ℂ)).re = τ * x := by simp [Complex.mul_re]
    rw [hτ]
  rw [hnorm σ, hnorm lo, hnorm hi]
  have hψ := norm_nonneg (ψ x)
  by_cases hx : 0 ≤ x
  · have h : Real.exp (σ * x) ≤ Real.exp (hi * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhi hx)
    have h2 := mul_le_mul_of_nonneg_right h hψ
    have h3 : 0 ≤ Real.exp (lo * x) * ‖ψ x‖ := mul_nonneg (Real.exp_nonneg _) hψ
    linarith
  · have hx' : x ≤ 0 := le_of_not_ge hx
    have h : Real.exp (σ * x) ≤ Real.exp (lo * x) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hlo hx')
    have h2 := mul_le_mul_of_nonneg_right h hψ
    have h3 : 0 ≤ Real.exp (hi * x) * ‖ψ x‖ := mul_nonneg (Real.exp_nonneg _) hψ
    linarith

/-- Uniform `L¹` bound for the derivative of the weighted test function on `[lo, hi]`. -/
lemma edges_deriv_integral_bounded (hφ : ContDiff ℝ 1 φ)
    (hφ_decay : (fun x : ℝ ↦ φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hφ'_decay : (fun x : ℝ ↦ deriv φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {lo hi : ℝ} (hlo : -b < lo) (hhi : hi < 1 + b) (hlohi : lo ≤ hi) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ σ : ℝ, lo ≤ σ → σ ≤ hi →
      Integrable (deriv (fun z : ℝ => cexp ((σ : ℂ) * (z : ℂ)) * φ z)) ∧
      ∫ x, ‖deriv (fun z : ℝ => cexp ((σ : ℂ) * (z : ℂ)) * φ z) x‖ ≤ D := by
  let Lφ : ℝ → ℂ := fun x => cexp ((lo : ℂ) * (x : ℂ)) * φ x
  let Rφ : ℝ → ℂ := fun x => cexp ((hi : ℂ) * (x : ℂ)) * φ x
  let Lφ' : ℝ → ℂ := fun x => cexp ((lo : ℂ) * (x : ℂ)) * deriv φ x
  let Rφ' : ℝ → ℂ := fun x => cexp ((hi : ℂ) * (x : ℂ)) * deriv φ x
  let K : ℝ := max |lo| |hi|
  let M : ℝ → ℝ := fun x => K * (‖Lφ x‖ + ‖Rφ x‖) + (‖Lφ' x‖ + ‖Rφ' x‖)
  have hφc := hφ.continuous
  have hφ'c : Continuous (deriv φ) := hφ.continuous_deriv (by norm_num)
  have hLφ : Integrable Lφ :=
    kadiri_laplace_full_strip_weight_integrable_of_continuous hφc hlo (by linarith) hφ_decay
  have hRφ : Integrable Rφ :=
    kadiri_laplace_full_strip_weight_integrable_of_continuous hφc (by linarith) hhi hφ_decay
  have hLφ' : Integrable Lφ' :=
    kadiri_laplace_full_strip_weight_integrable_of_continuous hφ'c hlo (by linarith) hφ'_decay
  have hRφ' : Integrable Rφ' :=
    kadiri_laplace_full_strip_weight_integrable_of_continuous hφ'c (by linarith) hhi hφ'_decay
  have hM : Integrable M := ((hLφ.norm.add hRφ.norm).const_mul K).add (hLφ'.norm.add hRφ'.norm)
  have hK : 0 ≤ K := le_max_of_le_left (abs_nonneg _)
  refine ⟨∫ x, M x, integral_nonneg (fun x => by positivity), fun σ hσlo hσhi => ?_⟩
  have hderiv : ∀ x, deriv (fun z : ℝ => cexp ((σ : ℂ) * (z : ℂ)) * φ z) x =
      (σ : ℂ) * (cexp ((σ : ℂ) * (x : ℂ)) * φ x) + cexp ((σ : ℂ) * (x : ℂ)) * deriv φ x := by
    intro x
    rw [deriv_fun_mul (kadiri_exp_mul_hasDerivAt σ x).differentiableAt
      ((hφ.differentiable (by norm_num)) x)]
    rw [HasDerivAt.deriv (kadiri_exp_mul_hasDerivAt σ x)]
    ring
  have hint : Integrable (deriv (fun z : ℝ => cexp ((σ : ℂ) * (z : ℂ)) * φ z)) := by
    have hF := kadiri_laplace_full_strip_weight_integrable_of_continuous hφc
      (show -b < σ by linarith) (show σ < 1 + b by linarith) hφ_decay
    have hG := kadiri_laplace_full_strip_weight_integrable_of_continuous hφ'c
      (show -b < σ by linarith) (show σ < 1 + b by linarith) hφ'_decay
    refine ((hF.const_mul (σ : ℂ)).add hG).congr ?_
    filter_upwards with x
    rw [hderiv x]
    rfl
  refine ⟨hint, integral_mono hint.norm hM fun x => ?_⟩
  rw [hderiv x]
  have hσn : ‖(σ : ℂ)‖ ≤ K := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases le_total 0 σ with h | h
    · rw [abs_of_nonneg h]
      exact le_trans (hσhi.trans (le_abs_self hi)) (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact le_trans (by linarith [neg_abs_le lo]) (le_max_left _ _)
  calc ‖(σ : ℂ) * (cexp ((σ : ℂ) * (x : ℂ)) * φ x) + cexp ((σ : ℂ) * (x : ℂ)) * deriv φ x‖
      ≤ ‖(σ : ℂ)‖ * ‖cexp ((σ : ℂ) * (x : ℂ)) * φ x‖ +
          ‖cexp ((σ : ℂ) * (x : ℂ)) * deriv φ x‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ K * (‖Lφ x‖ + ‖Rφ x‖) + (‖Lφ' x‖ + ‖Rφ' x‖) :=
        add_le_add (mul_le_mul hσn (edges_weight_norm_le hσlo hσhi) (norm_nonneg _) hK)
          (edges_weight_norm_le hσlo hσhi)

/-- `|Φ(-(σ+iT))| ≤ C/|T|` uniformly for `σ ∈ [lo, hi] ⊂ (-b, 1+b)`. -/
lemma edges_laplace_decay (hφ : ContDiff ℝ 1 φ)
    (hφ_decay : (fun x : ℝ ↦ φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hφ'_decay : (fun x : ℝ ↦ deriv φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {lo hi : ℝ} (hlo : -b < lo) (hhi : hi < 1 + b) (hlohi : lo ≤ hi) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, T ≠ 0 → ∀ σ : ℝ, lo ≤ σ → σ ≤ hi →
      ‖∫ y : ℝ, φ y * cexp (((σ : ℂ) + (T : ℂ) * I) * (y : ℂ))‖ ≤ C / |T| := by
  obtain ⟨D, hD0, hD⟩ := edges_deriv_integral_bounded hφ hφ_decay hφ'_decay hlo hhi hlohi
  refine ⟨D, hD0, fun T hT σ hσlo hσhi => ?_⟩
  obtain ⟨hint', hbound⟩ := hD σ hσlo hσhi
  let g : ℝ → ℂ := fun y => cexp ((σ : ℂ) * (y : ℂ)) * φ y
  have hg : Integrable g :=
    kadiri_laplace_full_strip_weight_integrable_of_continuous hφ.continuous
      (show -b < σ by linarith) (show σ < 1 + b by linarith) hφ_decay
  have hdiff : Differentiable ℝ g := kadiri_laplace_strip_weight_differentiable hφ σ
  have hosc := Erdos970.norm_oscillatory_integral_le_integral_deriv_div_abs g hg hdiff hint' hT
  have heq : (∫ y : ℝ, φ y * cexp (((σ : ℂ) + (T : ℂ) * I) * (y : ℂ))) =
      ∫ y : ℝ, g y * cexp ((T : ℂ) * I * (y : ℂ)) := by
    apply integral_congr_ae
    filter_upwards with y
    simp only [g]
    rw [show ((σ : ℂ) + (T : ℂ) * I) * (y : ℂ) = (σ : ℂ) * (y : ℂ) + (T : ℂ) * I * (y : ℂ) by ring,
      Complex.exp_add]
    ring
  rw [heq]
  exact hosc.trans (div_le_div_of_nonneg_right hbound (abs_nonneg _))

/-- The full-strip Laplace transform `F(z) = ∫ φ(y) e^{zy} dy`. -/
lemma edges_strip_isOpen : IsOpen {s : ℂ | -b < s.re ∧ s.re < 1 + b} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- Cauchy estimate: `|Φ'(-(σ+iT))| ≤ C/|T|` uniformly on `[-a, 1+a]`. -/
lemma edges_laplace_deriv_decay (hφ : ContDiff ℝ 1 φ)
    (hφ_decay : (fun x : ℝ ↦ φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hφ'_decay : (fun x : ℝ ↦ deriv φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {a : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, b - a ≤ |T| → ∀ σ : ℝ, -a ≤ σ → σ ≤ 1 + a →
      ‖deriv (fun z : ℂ => ∫ y : ℝ, φ y * cexp (z * (y : ℂ))) ((σ : ℂ) + (T : ℂ) * I)‖
        ≤ C / |T| := by
  set r : ℝ := (b - a) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  obtain ⟨C₁, hC₁, hdec⟩ := edges_laplace_decay hφ hφ_decay hφ'_decay
    (lo := -a - r) (hi := 1 + a + r) (by linarith) (by linarith) (by linarith)
  refine ⟨2 * C₁ / r, by positivity, fun T hT σ hσlo hσhi => ?_⟩
  set c : ℂ := (σ : ℂ) + (T : ℂ) * I with hc
  have hTpos : 0 < |T| := by linarith
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => ∫ y : ℝ, φ y * cexp (z * (y : ℂ)))
      {s : ℂ | -b < s.re ∧ s.re < 1 + b} :=
    kadiri_laplace_exp_differentiableOn_full_strip hφ hφ_decay
  have hre_close : ∀ z : ℂ, ‖z - c‖ ≤ r → |z.re - σ| ≤ r ∧ |z.im - T| ≤ r := by
    intro z hz
    have h1 := Complex.abs_re_le_norm (z - c)
    have h2 := Complex.abs_im_le_norm (z - c)
    have hre : (z - c).re = z.re - σ := by simp [c]
    have him : (z - c).im = z.im - T := by simp [c]
    rw [hre] at h1
    rw [him] at h2
    exact ⟨h1.trans hz, h2.trans hz⟩
  have hcl : DiffContOnCl ℂ (fun z : ℂ => ∫ y : ℝ, φ y * cexp (z * (y : ℂ)))
      (Metric.ball c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr0.ne']
    refine hdiff.mono fun z hz => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := (hre_close z hz).1
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hsphere : ∀ z ∈ Metric.sphere c r,
      ‖(fun z : ℂ => ∫ y : ℝ, φ y * cexp (z * (y : ℂ))) z‖ ≤ 2 * C₁ / |T| := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    obtain ⟨h1, h2⟩ := hre_close z hz.le
    have him : |T| / 2 ≤ |z.im| := by
      have h3 : |T| ≤ |z.im| + |z.im - T| := by
        have := abs_sub_abs_le_abs_sub T z.im
        rw [abs_sub_comm T z.im] at this
        linarith
      linarith
    have himpos : 0 < |z.im| := by linarith
    have himne : z.im ≠ 0 := fun h => by simp [h] at himpos
    have hz' : (∫ y : ℝ, φ y * cexp (z * (y : ℂ))) =
        ∫ y : ℝ, φ y * cexp ((((z.re : ℝ) : ℂ) + ((z.im : ℝ) : ℂ) * I) * (y : ℂ)) := by
      rw [Complex.re_add_im]
    have hb := hdec z.im himne z.re (by linarith [(abs_le.mp h1).1])
      (by linarith [(abs_le.mp h1).2])
    show ‖∫ y : ℝ, φ y * cexp (z * (y : ℂ))‖ ≤ 2 * C₁ / |T|
    rw [hz']
    calc _ ≤ C₁ / |z.im| := hb
      _ ≤ C₁ / (|T| / 2) := div_le_div_of_nonneg_left hC₁ (by positivity) him
      _ = 2 * C₁ / |T| := by field_simp
  have := norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hcl hsphere
  calc _ ≤ 2 * C₁ / |T| / r := this
    _ = 2 * C₁ / r / |T| := by ring

/-- Lipschitz bound in `σ`: `|Φ(-(σ₁+iT)) - Φ(-(σ₂+iT))| ≤ (L/|T|)|σ₁ - σ₂|`. -/
lemma edges_laplace_lipschitz (hφ : ContDiff ℝ 1 φ)
    (hφ_decay : (fun x : ℝ ↦ φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hφ'_decay : (fun x : ℝ ↦ deriv φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {a : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, b - a ≤ |T| → ∀ σ₁ σ₂ : ℝ,
      σ₁ ∈ Set.Icc (-a) (1 + a) → σ₂ ∈ Set.Icc (-a) (1 + a) →
      ‖(∫ y : ℝ, φ y * cexp (((σ₁ : ℂ) + (T : ℂ) * I) * (y : ℂ))) -
          ∫ y : ℝ, φ y * cexp (((σ₂ : ℂ) + (T : ℂ) * I) * (y : ℂ))‖ ≤ L / |T| * |σ₁ - σ₂| := by
  obtain ⟨C, hC, hder⟩ := edges_laplace_deriv_decay hφ hφ_decay hφ'_decay ha hab
  refine ⟨C, hC, fun T hT σ₁ σ₂ h1 h2 => ?_⟩
  set F : ℂ → ℂ := fun z : ℂ => ∫ y : ℝ, φ y * cexp (z * (y : ℂ)) with hF
  have hdiff : DifferentiableOn ℂ F {s : ℂ | -b < s.re ∧ s.re < 1 + b} :=
    kadiri_laplace_exp_differentiableOn_full_strip hφ hφ_decay
  have hD : ∀ x ∈ Set.Icc (-a) (1 + a),
      HasDerivWithinAt (fun σ : ℝ => F ((σ : ℂ) + (T : ℂ) * I))
        (deriv F ((x : ℂ) + (T : ℂ) * I)) (Set.Icc (-a) (1 + a)) x := by
    intro x hx
    have hmem : (x : ℂ) + (T : ℂ) * I ∈ {s : ℂ | -b < s.re ∧ s.re < 1 + b} := by
      simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      constructor <;> linarith [hx.1, hx.2]
    have hFd : HasDerivAt F (deriv F ((x : ℂ) + (T : ℂ) * I)) ((x : ℂ) + (T : ℂ) * I) :=
      ((hdiff _ hmem).differentiableAt (edges_strip_isOpen.mem_nhds hmem)).hasDerivAt
    have h2 : HasDerivAt (fun u : ℂ => F (u + (T : ℂ) * I))
        (deriv F ((x : ℂ) + (T : ℂ) * I)) (x : ℂ) :=
      HasDerivAt.comp_add_const (x : ℂ) ((T : ℂ) * I) hFd
    exact h2.comp_ofReal.hasDerivWithinAt
  have hB : ∀ x ∈ Set.Icc (-a) (1 + a), ‖deriv F ((x : ℂ) + (T : ℂ) * I)‖ ≤ C / |T| :=
    fun x hx => hder T hT x hx.1 hx.2
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD hB (convex_Icc _ _) h2 h1
  simpa [Real.norm_eq_abs] using this

end Laplace


section Zeros

/-- The partial-fraction expansion of `ζ'/ζ` (ZetaPartialFractions), indexed by Kadiri's
`NontrivialZeros` with `riemannZeta.order` (definitionally the IEANTN vocabulary). -/
lemma edges_pf (s w : ℂ) (hs1 : s ≠ 1) (hw1 : w ≠ 1) (hs : riemannZeta s ≠ 0)
    (hw : riemannZeta w ≠ 0) :
    HasSum (fun ρ : NontrivialZeros ↦
        (1 / (s - (ρ : ℂ)) - 1 / (w - (ρ : ℂ))) * (riemannZeta.order (ρ : ℂ) : ℂ))
      (deriv riemannZeta s / riemannZeta s - deriv riemannZeta w / riemannZeta w
        + (Complex.digamma (s / 2 + 1) - Complex.digamma (w / 2 + 1)) / 2
        + 1 / (s - 1) - 1 / (w - 1)) :=
  ZetaPartialFractions.logDeriv_partial_fractions_holds s w hs1 hw1 hs hw

lemma edges_order_nonneg (ρ : NontrivialZeros) :
    (0 : ℝ) ≤ ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) := by
  exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)

/-- Order-weighted real parts `∑ m_ρ Re 1/(w - ρ)` converge for every `w`. -/
lemma edges_summable_order_re (w : ℂ) :
    Summable (fun ρ : NontrivialZeros ↦
      ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) * (1 / (w - (ρ : ℂ))).re) := by
  have htail := (weighted_zeroImagSquareTail_shifted_summable w).mul_left (|w.re| + 1)
  refine Summable.of_norm_bounded_eventually htail ?_
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (nontrivialZeros_shifted_abs_im_lt_one_finite w)
  intro ρ hbad
  rw [Set.mem_ofPred_eq] at hbad ⊢
  by_contra hsmall
  have him : 1 ≤ |(w - (ρ : ℂ)).im| := le_of_not_gt hsmall
  apply hbad
  have hord := edges_order_nonneg ρ
  have him0 : (w - (ρ : ℂ)).im ≠ 0 := by
    intro h
    rw [h] at him
    norm_num at him
  have hw0 : w - (ρ : ℂ) ≠ 0 := by
    intro h
    apply him0
    rw [h]
    rfl
  have hre : (ρ : ℂ).re ∈ Set.Ioo (0 : ℝ) 1 := ρ.property.1
  have hre_bound : |(w - (ρ : ℂ)).re| ≤ |w.re| + 1 := by
    rw [Complex.sub_re]
    calc |w.re - (ρ : ℂ).re| ≤ |w.re| + |(ρ : ℂ).re| := abs_sub _ _
      _ ≤ |w.re| + 1 := by
          rw [abs_of_pos hre.1]
          linarith [hre.2]
  have hdiv_re : (1 / (w - (ρ : ℂ))).re =
      (w - (ρ : ℂ)).re / Complex.normSq (w - (ρ : ℂ)) := by
    rw [Complex.div_re]
    simp
  have hns : (w - (ρ : ℂ)).im ^ 2 ≤ Complex.normSq (w - (ρ : ℂ)) := by
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg (w - (ρ : ℂ)).re]
  have him2 : (0 : ℝ) < (w - (ρ : ℂ)).im ^ 2 := by positivity
  have hrebd : |(1 / (w - (ρ : ℂ))).re| ≤ (|w.re| + 1) * (|(w - (ρ : ℂ)).im|⁻¹ ^ (2 : ℕ)) := by
    rw [hdiv_re, abs_div, abs_of_nonneg (Complex.normSq_nonneg _)]
    calc |(w - (ρ : ℂ)).re| / Complex.normSq (w - (ρ : ℂ))
        ≤ (|w.re| + 1) / Complex.normSq (w - (ρ : ℂ)) :=
          div_le_div_of_nonneg_right hre_bound (Complex.normSq_nonneg _)
      _ ≤ (|w.re| + 1) / (w - (ρ : ℂ)).im ^ 2 := by gcongr
      _ = (|w.re| + 1) * (|(w - (ρ : ℂ)).im|⁻¹ ^ (2 : ℕ)) := by
          rw [inv_pow, sq_abs, div_eq_mul_inv]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hord]
  calc ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) * |(1 / (w - (ρ : ℂ))).re|
      ≤ ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) *
          ((|w.re| + 1) * (|(w - (ρ : ℂ)).im|⁻¹ ^ (2 : ℕ))) :=
        mul_le_mul_of_nonneg_left hrebd hord
    _ = (|w.re| + 1) * (((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) *
          (|(w - (ρ : ℂ)).im|⁻¹ ^ (2 : ℕ))) := by ring

/-- `ζ'/ζ` is bounded on the line `Re s = 2`. -/
lemma edges_logDeriv_zeta_re_two_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, s.re = 2 → ‖deriv riemannZeta s / riemannZeta s‖ ≤ M := by
  refine ⟨∑' n : ℕ, ‖(ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ (2 : ℂ)‖,
    tsum_nonneg (fun _ => norm_nonneg _), fun s hs => ?_⟩
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have h := tsum_vonMangoldt_eq hs1
  have hnorm : ‖deriv riemannZeta s / riemannZeta s‖ =
      ‖∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ) ^ s‖ := by
    rw [h, neg_div, norm_neg]
  rw [hnorm]
  refine (norm_tsum_le_tsum_norm (summable_norm_vonMangoldt_cpow hs1)).trans (le_of_eq ?_)
  refine tsum_congr fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_div, norm_div, Complex.norm_natCast_cpow_of_pos hn,
      Complex.norm_natCast_cpow_of_pos hn, hs]
    simp

/-- **Local zero mass, from the partial fractions alone** (Davenport, Ch. 15):
`∑_ρ m_ρ Re 1/(2 + iT - ρ) = O(log(|T|+2))`. No zero-counting estimate is used. -/
lemma edges_local_mass_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ,
      ∑' ρ : NontrivialZeros, ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) *
          (1 / ((2 : ℂ) + (T : ℂ) * I - (ρ : ℂ))).re ≤ C * Real.log (|T| + 2) := by
  obtain ⟨M, hM0, hM⟩ := edges_logDeriv_zeta_re_two_bound
  obtain ⟨Cψ, hCψ, hψ⟩ := Complex.exists_norm_digamma_le_log (a := 1/2) (b := 2) (by norm_num)
  set K₀ := ∑' ρ : NontrivialZeros, ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) *
    (1 / ((2 : ℂ) - (ρ : ℂ))).re with hK₀
  set c₀ := 2 * M + ‖digamma 2‖ / 2 + 2 + |K₀| with hc₀
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨c₀ / Real.log 2 + Cψ / 2, by positivity, fun T => ?_⟩
  set s : ℂ := (2 : ℂ) + (T : ℂ) * I with hs
  have hsre : s.re = 2 := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre] at this
    norm_num at this
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hsre]; norm_num)
  have hζ2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by norm_num)
  have hPF := edges_pf s 2 hs1 (by norm_num) hζs hζ2
  set RHS := deriv riemannZeta s / riemannZeta s - deriv riemannZeta 2 / riemannZeta 2
        + (Complex.digamma (s / 2 + 1) - Complex.digamma (2 / 2 + 1)) / 2
        + 1 / (s - 1) - 1 / (2 - 1) with hRHS
  have hre := Complex.reCLM.hasSum hPF
  have hsum := hre.add (edges_summable_order_re 2).hasSum
  have hV : HasSum (fun ρ : NontrivialZeros ↦ ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) *
      (1 / (s - (ρ : ℂ))).re) (Complex.reCLM RHS + K₀) := by
    convert hsum using 1
    funext ρ
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.sub_re, Complex.intCast_re,
      Complex.intCast_im, mul_zero, sub_zero]
    ring
  rw [hV.tsum_eq, Complex.reCLM_apply]
  -- bound the real part of the right-hand side
  have hψs : ‖Complex.digamma (s / 2 + 1)‖ ≤ Cψ * Real.log (|T| + 2) := by
    have hre' : (s / 2 + 1).re = 2 := by simp [s]; norm_num
    have him' : (s / 2 + 1).im = T / 2 := by simp [s]
    refine (hψ (s / 2 + 1) (by rw [hre']; norm_num) (by rw [hre'])).trans ?_
    rw [him']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hCψ.le
    rw [abs_div, abs_two]
    linarith [abs_nonneg T]
  have h22 : (2 : ℂ) / 2 + 1 = 2 := by norm_num
  have hs1n : ‖1 / (s - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have h1 : (1 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      have hre1 : (s - 1).re = 1 := by simp [s]; norm_num
      rw [hre1, abs_one] at this
      exact this
    exact div_le_one_of_le₀ h1 (norm_nonneg _)
  have hRHSn : ‖RHS‖ ≤ 2 * M + (Cψ * Real.log (|T| + 2) + ‖digamma 2‖) / 2 + 2 := by
    rw [hRHS, h22]
    have e1 := hM s hsre
    have e2 := hM 2 (by norm_num)
    have e3 : ‖(Complex.digamma (s / 2 + 1) - Complex.digamma 2) / 2‖ ≤
        (Cψ * Real.log (|T| + 2) + ‖digamma 2‖) / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      gcongr
      exact (norm_sub_le _ _).trans (by linarith)
    have e4 : ‖(1 : ℂ) / (2 - 1)‖ = 1 := by norm_num
    calc ‖deriv riemannZeta s / riemannZeta s - deriv riemannZeta 2 / riemannZeta 2
          + (Complex.digamma (s / 2 + 1) - Complex.digamma 2) / 2 + 1 / (s - 1) - 1 / (2 - 1)‖
        ≤ ‖deriv riemannZeta s / riemannZeta s‖ + ‖deriv riemannZeta 2 / riemannZeta 2‖
          + ‖(Complex.digamma (s / 2 + 1) - Complex.digamma 2) / 2‖ + ‖1 / (s - 1)‖
          + ‖(1 : ℂ) / (2 - 1)‖ := by
          have n1 := norm_sub_le (deriv riemannZeta s / riemannZeta s - deriv riemannZeta 2 /
            riemannZeta 2 + (Complex.digamma (s / 2 + 1) - Complex.digamma 2) / 2 + 1 / (s - 1))
            ((1 : ℂ) / (2 - 1))
          have n2 := norm_add_le (deriv riemannZeta s / riemannZeta s - deriv riemannZeta 2 /
            riemannZeta 2 + (Complex.digamma (s / 2 + 1) - Complex.digamma 2) / 2) (1 / (s - 1))
          have n3 := norm_add_le (deriv riemannZeta s / riemannZeta s - deriv riemannZeta 2 /
            riemannZeta 2) ((Complex.digamma (s / 2 + 1) - Complex.digamma 2) / 2)
          have n4 := norm_sub_le (deriv riemannZeta s / riemannZeta s)
            (deriv riemannZeta 2 / riemannZeta 2)
          linarith
      _ ≤ M + M + (Cψ * Real.log (|T| + 2) + ‖digamma 2‖) / 2 + 1 + 1 := by
          rw [e4]
          linarith
      _ = 2 * M + (Cψ * Real.log (|T| + 2) + ‖digamma 2‖) / 2 + 2 := by ring
  have hlogT : Real.log 2 ≤ Real.log (|T| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
  have hc₀le : c₀ ≤ c₀ / Real.log 2 * Real.log (|T| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogT hc₀0
  have hK : K₀ ≤ |K₀| := le_abs_self _
  calc RHS.re + K₀ ≤ ‖RHS‖ + K₀ := by linarith [Complex.re_le_norm RHS]
    _ ≤ c₀ + Cψ / 2 * Real.log (|T| + 2) := by
        rw [hc₀]
        linarith
    _ ≤ c₀ / Real.log 2 * Real.log (|T| + 2) + Cψ / 2 * Real.log (|T| + 2) := by linarith
    _ = (c₀ / Real.log 2 + Cψ / 2) * Real.log (|T| + 2) := by ring

/-- Elementary facts about `u = 2 + iT - ρ`. -/
lemma edges_re_one_div_nonneg (T : ℝ) (ρ : NontrivialZeros) :
    0 ≤ (1 / ((2 : ℂ) + (T : ℂ) * I - (ρ : ℂ))).re := by
  have hre : ((2 : ℂ) + (T : ℂ) * I - (ρ : ℂ)).re = 2 - (ρ : ℂ).re := by simp
  rw [one_div, Complex.inv_re, hre]
  have := ρ.property.1.2
  exact div_nonneg (by linarith) (Complex.normSq_nonneg _)

lemma edges_near_le (T : ℝ) (ρ : NontrivialZeros) (h : |((T : ℂ) * I - (ρ : ℂ)).im| < 1) :
    1 ≤ 5 * (1 / ((2 : ℂ) + (T : ℂ) * I - (ρ : ℂ))).re := by
  set u : ℂ := (2 : ℂ) + (T : ℂ) * I - (ρ : ℂ) with hu
  have hre : u.re = 2 - (ρ : ℂ).re := by simp [u]
  have him : u.im = ((T : ℂ) * I - (ρ : ℂ)).im := by simp [u]
  have hβ := ρ.property.1
  have hre1 : 1 < u.re := by rw [hre]; linarith [hβ.2]
  have hre2 : u.re < 2 := by rw [hre]; linarith [hβ.1]
  have him1 : u.im ^ 2 < 1 := by
    rw [him]
    have := abs_lt.mp h
    nlinarith
  have hns : Complex.normSq u = u.re ^ 2 + u.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hnpos : 0 < Complex.normSq u := by rw [hns]; positivity
  rw [one_div, Complex.inv_re, mul_div_assoc', le_div_iff₀ hnpos, one_mul, hns]
  nlinarith

lemma edges_far_le {T σ : ℝ} (hσ1 : -1 ≤ σ) (hσ2 : σ ≤ 2) (ρ : NontrivialZeros)
    (h : 1 ≤ |((T : ℂ) * I - (ρ : ℂ)).im|) :
    ‖1 / ((σ : ℂ) + (T : ℂ) * I - (ρ : ℂ)) - 1 / ((2 : ℂ) + (T : ℂ) * I - (ρ : ℂ))‖ ≤
      15 * (1 / ((2 : ℂ) + (T : ℂ) * I - (ρ : ℂ))).re := by
  set u : ℂ := (2 : ℂ) + (T : ℂ) * I - (ρ : ℂ) with hu
  set v : ℂ := (σ : ℂ) + (T : ℂ) * I - (ρ : ℂ) with hv
  have hre : u.re = 2 - (ρ : ℂ).re := by simp [u]
  have him : u.im = ((T : ℂ) * I - (ρ : ℂ)).im := by simp [u]
  have himv : v.im = u.im := by simp [u, v]
  have hβ := ρ.property.1
  have hre1 : 1 < u.re := by rw [hre]; linarith [hβ.2]
  have hre2 : u.re < 2 := by rw [hre]; linarith [hβ.1]
  set t : ℝ := |u.im| with ht
  have ht1 : 1 ≤ t := by rw [ht, him]; exact h
  have hu0 : u ≠ 0 := fun h0 => by rw [h0] at hre1; simp at hre1; linarith
  have hv0 : v ≠ 0 := by
    intro h0
    have : v.im = 0 := by rw [h0]; rfl
    rw [himv] at this
    rw [ht, this] at ht1
    norm_num at ht1
  have hnu : t ≤ ‖u‖ := by rw [ht]; exact Complex.abs_im_le_norm u
  have hnv : t ≤ ‖v‖ := by rw [ht, ← himv]; exact Complex.abs_im_le_norm v
  have hdiff : 1 / v - 1 / u = ((2 : ℂ) - σ) / (v * u) := by
    field_simp
    simp [u, v]
  have h2σ : ‖(2 : ℂ) - σ‖ ≤ 3 := by
    rw [show (2 : ℂ) - σ = ((2 - σ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hlhs : ‖1 / v - 1 / u‖ ≤ 3 / t ^ 2 := by
    rw [hdiff, norm_div, norm_mul]
    have htpos : 0 < t := by linarith
    calc ‖(2 : ℂ) - σ‖ / (‖v‖ * ‖u‖) ≤ 3 / (t * t) := by
          apply div_le_div₀ (by norm_num) h2σ (by positivity)
          exact mul_le_mul hnv hnu htpos.le (norm_nonneg _)
      _ = 3 / t ^ 2 := by ring
  have hns : Complex.normSq u = u.re ^ 2 + u.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have ht2 : u.im ^ 2 = t ^ 2 := by rw [ht, sq_abs]
  have hnpos : 0 < Complex.normSq u := Complex.normSq_pos.mpr hu0
  have hrhs : 3 / t ^ 2 ≤ 15 * (1 / u).re := by
    rw [one_div, Complex.inv_re]
    have htpos : 0 < t ^ 2 := by positivity
    rw [div_le_iff₀ htpos, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hnpos, hns, ht2]
    nlinarith
  exact hlhs.trans hrhs

/-- The near zeros `|T - Im ρ| < 1`, as a finset. -/
noncomputable def edgesNear (T : ℝ) : Finset NontrivialZeros :=
  (nontrivialZeros_shifted_abs_im_lt_one_finite ((T : ℂ) * I)).toFinset

lemma edges_mem_near {T : ℝ} {ρ : NontrivialZeros} :
    ρ ∈ edgesNear T ↔ |((T : ℂ) * I - (ρ : ℂ)).im| < 1 := by
  simp only [edgesNear, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Near-zero count with multiplicity: `∑_{|T - γ| < 1} m_ρ ≤ C log(|T|+2)`. -/
lemma edges_near_count :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ,
      ∑ ρ ∈ edgesNear T, ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) ≤ C * Real.log (|T| + 2) := by
  obtain ⟨C, hC, hS⟩ := edges_local_mass_bound
  refine ⟨5 * C, by positivity, fun T => ?_⟩
  set V : NontrivialZeros → ℝ := fun ρ => ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) *
    (1 / ((2 : ℂ) + (T : ℂ) * I - (ρ : ℂ))).re with hV
  have hV0 : ∀ ρ, 0 ≤ V ρ := fun ρ =>
    mul_nonneg (edges_order_nonneg ρ) (edges_re_one_div_nonneg T ρ)
  have hVs : Summable V := edges_summable_order_re ((2 : ℂ) + (T : ℂ) * I)
  calc ∑ ρ ∈ edgesNear T, ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ)
      ≤ ∑ ρ ∈ edgesNear T, 5 * V ρ := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have h1 := edges_near_le T ρ (edges_mem_near.mp hρ)
        have h2 := edges_order_nonneg ρ
        simp only [V]
        nlinarith
    _ = 5 * ∑ ρ ∈ edgesNear T, V ρ := by rw [Finset.mul_sum]
    _ ≤ 5 * ∑' ρ, V ρ := by
        gcongr
        exact hVs.sum_le_tsum _ (fun ρ _ => hV0 ρ)
    _ ≤ 5 * (C * Real.log (|T| + 2)) := by
        gcongr
        exact hS T
    _ = 5 * C * Real.log (|T| + 2) := by ring

/-- **Pointwise bound on the regular part.** Off the zeros, `-ζ'/ζ(s)` plus the near-zero
principal parts is `O(log(|T|+2))` uniformly on the strip `-a ≤ σ ≤ 1 + a`. -/
lemma edges_R_bound {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ |T| → ∀ σ : ℝ, -a ≤ σ → σ ≤ 1 + a →
      riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0 →
      ‖-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
        ∑ ρ ∈ edgesNear T,
          (riemannZeta.order (ρ : ℂ) : ℂ) / ((σ : ℂ) + (T : ℂ) * I - (ρ : ℂ))‖ ≤
        C * Real.log (|T| + 2) := by
  obtain ⟨CS, hCS, hS⟩ := edges_local_mass_bound
  obtain ⟨M, hM0, hM⟩ := edges_logDeriv_zeta_re_two_bound
  obtain ⟨Cψ, hCψ, hψ⟩ := Complex.exists_norm_digamma_le_log (a := 1/2) (b := 2) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨20 * CS + (M + 2) / Real.log 2 + Cψ, by positivity, fun T hT σ hσlo hσhi hζ => ?_⟩
  set s : ℂ := (σ : ℂ) + (T : ℂ) * I with hs
  set w : ℂ := (2 : ℂ) + (T : ℂ) * I with hw
  have hTne : T ≠ 0 := by
    intro h
    rw [h, abs_zero] at hT
    norm_num at hT
  have hsim : s.im = T := by simp [s]
  have hwim : w.im = T := by simp [w]
  have hwre : w.re = 2 := by simp [w]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hsim] at this
    exact hTne (by simpa using this)
  have hw1 : w ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hwim] at this
    exact hTne (by simpa using this)
  have hζw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hwre]; norm_num)
  have hPF := edges_pf s w hs1 hw1 hζ hζw
  set m : NontrivialZeros → ℂ := fun ρ => (riemannZeta.order (ρ : ℂ) : ℂ) with hm
  set Fρ : NontrivialZeros → ℂ := fun ρ => (1 / (s - (ρ : ℂ)) - 1 / (w - (ρ : ℂ))) * m ρ
    with hFρ
  set V : NontrivialZeros → ℝ := fun ρ => ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) *
    (1 / (w - (ρ : ℂ))).re with hV
  have hV0 : ∀ ρ, 0 ≤ V ρ := fun ρ =>
    mul_nonneg (edges_order_nonneg ρ) (edges_re_one_div_nonneg T ρ)
  have hVs : Summable V := edges_summable_order_re w
  have hSV : ∑' ρ, V ρ ≤ CS * Real.log (|T| + 2) := hS T
  set N := edgesNear T with hN
  have hmn : ∀ ρ, ‖m ρ‖ = ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) := by
    intro ρ
    simp only [m]
    rw [Complex.norm_intCast, abs_of_nonneg (edges_order_nonneg ρ)]
  have hsplit := hPF.summable.sum_add_tsum_compl (s := N)
  rw [hPF.tsum_eq] at hsplit
  -- far zeros
  have hfar : ∀ ρ : ↑((N : Set NontrivialZeros)ᶜ), ‖Fρ ρ‖ ≤ 15 * V ρ := by
    intro ρ
    have hρ : ρ.1 ∉ N := ρ.2
    have h1 : 1 ≤ |((T : ℂ) * I - ((ρ.1 : NontrivialZeros) : ℂ)).im| :=
      le_of_not_gt (fun h => hρ (edges_mem_near.mpr h))
    have hb := edges_far_le (T := T) (σ := σ) (by linarith) (by linarith) ρ.1 h1
    simp only [Fρ, V]
    rw [norm_mul, hmn]
    calc ‖1 / (s - ((ρ.1 : NontrivialZeros) : ℂ)) - 1 / (w - ((ρ.1 : NontrivialZeros) : ℂ))‖ *
          ((riemannZeta.order ((ρ.1 : NontrivialZeros) : ℂ) : ℤ) : ℝ)
        ≤ (15 * (1 / (w - ((ρ.1 : NontrivialZeros) : ℂ))).re) *
          ((riemannZeta.order ((ρ.1 : NontrivialZeros) : ℂ) : ℤ) : ℝ) :=
          mul_le_mul_of_nonneg_right hb (edges_order_nonneg _)
      _ = 15 * (((riemannZeta.order ((ρ.1 : NontrivialZeros) : ℂ) : ℤ) : ℝ) *
          (1 / (w - ((ρ.1 : NontrivialZeros) : ℂ))).re) := by ring
  have hVsc : Summable (fun ρ : ↑((N : Set NontrivialZeros)ᶜ) => 15 * V ρ) :=
    (hVs.subtype _).mul_left 15
  have hFsc : Summable (fun ρ : ↑((N : Set NontrivialZeros)ᶜ) => ‖Fρ ρ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfar hVsc
  have hfar_sum : ‖∑' ρ : ↑((N : Set NontrivialZeros)ᶜ), Fρ ρ‖ ≤ 15 * ∑' ρ, V ρ := by
    calc ‖∑' ρ : ↑((N : Set NontrivialZeros)ᶜ), Fρ ρ‖
        ≤ ∑' ρ : ↑((N : Set NontrivialZeros)ᶜ), ‖Fρ ρ‖ := norm_tsum_le_tsum_norm hFsc
      _ ≤ ∑' ρ : ↑((N : Set NontrivialZeros)ᶜ), 15 * V ρ := hFsc.tsum_le_tsum hfar hVsc
      _ = 15 * ∑' ρ : ↑((N : Set NontrivialZeros)ᶜ), V ρ := tsum_mul_left
      _ ≤ 15 * ∑' ρ, V ρ := by
          gcongr
          exact Summable.tsum_subtype_le V _ hV0 hVs
  -- near zeros, the `1/(w - ρ)` halves
  have hnear : ‖∑ ρ ∈ N, m ρ / (w - (ρ : ℂ))‖ ≤ 5 * ∑' ρ, V ρ := by
    calc ‖∑ ρ ∈ N, m ρ / (w - (ρ : ℂ))‖ ≤ ∑ ρ ∈ N, ‖m ρ / (w - (ρ : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ N, 5 * V ρ := by
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have h1 := edges_near_le T ρ (edges_mem_near.mp hρ)
          have h2 := edges_order_nonneg ρ
          have hwρ : 1 ≤ ‖w - (ρ : ℂ)‖ := by
            have := Complex.abs_re_le_norm (w - (ρ : ℂ))
            have hre : (w - (ρ : ℂ)).re = 2 - (ρ : ℂ).re := by simp [w]
            rw [hre, abs_of_pos (by linarith [ρ.property.1.2])] at this
            linarith [ρ.property.1.2]
          rw [norm_div, hmn]
          have h3 : ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) / ‖w - (ρ : ℂ)‖ ≤
              ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) :=
            div_le_self h2 hwρ
          simp only [V]
          nlinarith
      _ = 5 * ∑ ρ ∈ N, V ρ := by rw [Finset.mul_sum]
      _ ≤ 5 * ∑' ρ, V ρ := by
          gcongr
          exact hVs.sum_le_tsum _ (fun ρ _ => hV0 ρ)
  -- the identity
  have hNF : ∑ ρ ∈ N, Fρ ρ = ∑ ρ ∈ N, m ρ / (s - (ρ : ℂ)) - ∑ ρ ∈ N, m ρ / (w - (ρ : ℂ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp only [Fρ]
    ring
  have hid : -deriv riemannZeta s / riemannZeta s + ∑ ρ ∈ N, m ρ / (s - (ρ : ℂ)) =
      ∑ ρ ∈ N, m ρ / (w - (ρ : ℂ)) - ∑' ρ : ↑((N : Set NontrivialZeros)ᶜ), Fρ ρ
        - deriv riemannZeta w / riemannZeta w
        + (Complex.digamma (s / 2 + 1) - Complex.digamma (w / 2 + 1)) / 2
        + 1 / (s - 1) - 1 / (w - 1) := by
    rw [neg_div]
    linear_combination hsplit - hNF
  show ‖-deriv riemannZeta s / riemannZeta s + ∑ ρ ∈ N, m ρ / (s - (ρ : ℂ))‖ ≤ _
  rw [hid]
  -- the remaining archimedean pieces
  have hψs : ‖Complex.digamma (s / 2 + 1)‖ ≤ Cψ * Real.log (|T| + 2) := by
    have hre' : (s / 2 + 1).re = σ / 2 + 1 := by simp [s]
    have him' : (s / 2 + 1).im = T / 2 := by simp [s]
    refine (hψ (s / 2 + 1) (by rw [hre']; linarith) (by rw [hre']; linarith)).trans ?_
    rw [him']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hCψ.le
    rw [abs_div, abs_two]
    linarith [abs_nonneg T]
  have hψw : ‖Complex.digamma (w / 2 + 1)‖ ≤ Cψ * Real.log (|T| + 2) := by
    have hre' : (w / 2 + 1).re = 2 := by simp [w]; norm_num
    have him' : (w / 2 + 1).im = T / 2 := by simp [w]
    refine (hψ (w / 2 + 1) (by rw [hre']; norm_num) (by rw [hre'])).trans ?_
    rw [him']
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hCψ.le
    rw [abs_div, abs_two]
    linarith [abs_nonneg T]
  have hinv1 : ∀ z : ℂ, z.im = T → ‖1 / (z - 1)‖ ≤ 1 := by
    intro z hz
    rw [norm_div, norm_one]
    have h1 : (1 : ℝ) ≤ ‖z - 1‖ := by
      have := Complex.abs_im_le_norm (z - 1)
      have him1 : (z - 1).im = T := by simp [hz]
      rw [him1] at this
      linarith
    exact div_le_one_of_le₀ h1 (norm_nonneg _)
  have hD : ‖(Complex.digamma (s / 2 + 1) - Complex.digamma (w / 2 + 1)) / 2‖ ≤
      Cψ * Real.log (|T| + 2) := by
    rw [norm_div, Complex.norm_ofNat]
    have := norm_sub_le (Complex.digamma (s / 2 + 1)) (Complex.digamma (w / 2 + 1))
    linarith
  have hMw := hM w hwre
  have hs1n := hinv1 s hsim
  have hw1n := hinv1 w hwim
  have hlogT : Real.log 2 ≤ Real.log (|T| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
  have hM2 : M + 2 ≤ (M + 2) / Real.log 2 * Real.log (|T| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogT (by linarith)
  set X1 := ∑ ρ ∈ N, m ρ / (w - (ρ : ℂ))
  set X2 := ∑' ρ : ↑((N : Set NontrivialZeros)ᶜ), Fρ ρ
  set X3 := deriv riemannZeta w / riemannZeta w
  set X4 := (Complex.digamma (s / 2 + 1) - Complex.digamma (w / 2 + 1)) / 2
  set X5 := 1 / (s - 1)
  set X6 := 1 / (w - 1)
  have n1 := norm_sub_le (X1 - X2 - X3 + X4 + X5) X6
  have n2 := norm_add_le (X1 - X2 - X3 + X4) X5
  have n3 := norm_add_le (X1 - X2 - X3) X4
  have n4 := norm_sub_le (X1 - X2) X3
  have n5 := norm_sub_le X1 X2
  have hlogpos : 0 ≤ Real.log (|T| + 2) := by linarith
  nlinarith

end Zeros


section Assembly

/-- `ζ` and `ζ'` are continuous along a horizontal line off the real axis. -/
lemma edges_zeta_line_continuous {T : ℝ} (hT : T ≠ 0) :
    Continuous (fun σ : ℝ => riemannZeta ((σ : ℂ) + (T : ℂ) * I)) ∧
    Continuous (fun σ : ℝ => deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) := by
  have hne : ∀ σ : ℝ, (σ : ℂ) + (T : ℂ) * I ∈ ({1} : Set ℂ)ᶜ := by
    intro σ h
    have h' : (σ : ℂ) + (T : ℂ) * I = 1 := h
    have := congrArg Complex.im h'
    simp at this
    exact hT this
  have hline : Continuous (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) := by fun_prop
  constructor
  · exact continuous_iff_continuousAt.mpr fun σ =>
      ContinuousAt.comp (g := riemannZeta) (f := fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) (x := σ)
        (riemannZeta_analyticOn_compl_one _ (hne σ)).continuousAt hline.continuousAt
  · exact continuous_iff_continuousAt.mpr fun σ =>
      ContinuousAt.comp (g := deriv riemannZeta) (f := fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I)
        (x := σ) (riemannZeta_analyticOn_compl_one _ (hne σ)).deriv.continuousAt
        hline.continuousAt

/-- Only finitely many zeros of `ζ` sit on a compact horizontal segment. -/
lemma edges_line_zeros_finite (T A B : ℝ) :
    {σ : ℝ | σ ∈ Set.Icc A B ∧ riemannZeta ((σ : ℂ) + (T : ℂ) * I) = 0}.Finite := by
  have hK : IsCompact ((fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) '' Set.Icc A B) :=
    isCompact_Icc.image (by fun_prop)
  have hfin := riemannZeta.zeroes_on_Compact_finite' hK
  have hinj : Function.Injective (fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) := by
    intro x y hxy
    have := congrArg Complex.re hxy
    simpa using this
  refine (hfin.preimage (Set.injOn_of_injective hinj)).subset ?_
  intro σ hσ
  exact ⟨⟨σ, hσ.1, rfl⟩, hσ.2⟩

/-- **Main estimate.** For `|T|` large, the horizontal edge integral at height `T` is
`O(log |T| / |T|)`, uniformly over all real heights (including heights through or near zero
ordinates). -/
theorem edges_main_bound {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) {b : ℝ}
    (hφ_decay : (fun x : ℝ ↦ φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (hφ'_decay : (fun x : ℝ ↦ deriv φ x * cexp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {a : ℝ} (ha : 0 < a) (hab : a < b) (ha1 : a < 1) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ |T| →
      ‖∫ σ in Set.Ioo (-a) (1 + a),
          (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
            ∫ y, φ y * cexp (-(-((σ : ℂ) + (T : ℂ) * I)) * (y : ℂ))‖ ≤
        C * (Real.log (|T| + 2) / |T|) := by
  obtain ⟨CΦ, hCΦ, hΦ⟩ := edges_laplace_decay hφ hφ_decay hφ'_decay
    (lo := -a) (hi := 1 + a) (by linarith) (by linarith) (by linarith)
  obtain ⟨L, hL0, hL⟩ := edges_laplace_lipschitz hφ hφ_decay hφ'_decay ha hab
  obtain ⟨CN, hCN, hNc⟩ := edges_near_count
  obtain ⟨CR, hCR, hR⟩ := edges_R_bound ha ha1
  set K : ℝ := 2 * (|Real.log a| + |Real.log (1 + a - -a + 1)| + Real.pi) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K * CN * CΦ + CN * L * (1 + 2 * a) + CR * CΦ * (1 + 2 * a), max 2 (b - a),
    by positivity, le_max_left _ _, fun T hT => ?_⟩
  have hT2 : 2 ≤ |T| := le_trans (le_max_left _ _) hT
  have hTba : b - a ≤ |T| := le_trans (le_max_right _ _) hT
  have hTpos : 0 < |T| := by linarith
  have hT0 : T ≠ 0 := by
    intro h
    rw [h, abs_zero] at hTpos
    exact lt_irrefl _ hTpos
  have hT1 : 1 ≤ |T| := by linarith
  have hlogpos : 0 ≤ Real.log (|T| + 2) := Real.log_nonneg (by linarith [abs_nonneg T])
  -- notation
  set F : ℂ → ℂ := fun z => ∫ y : ℝ, φ y * cexp (z * (y : ℂ)) with hF
  set s : ℝ → ℂ := fun σ => (σ : ℂ) + (T : ℂ) * I with hs
  set cl : ℝ → ℝ := fun σ => max (-a) (min (1 + a) σ) with hcl
  have hcl_mem : ∀ σ, cl σ ∈ Set.Icc (-a) (1 + a) := fun σ =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_eq : ∀ σ ∈ Set.Icc (-a) (1 + a), cl σ = σ := by
    intro σ hσ
    simp only [cl, min_eq_right hσ.2, max_eq_right hσ.1]
  set G : ℝ → ℂ := fun σ => F (s (cl σ)) with hG
  have hFcont : ContinuousOn F {z : ℂ | -b < z.re ∧ z.re < 1 + b} :=
    (kadiri_laplace_exp_differentiableOn_full_strip hφ hφ_decay).continuousOn
  have hscont : Continuous s := by simp only [s]; fun_prop
  have hGcont : Continuous G := by
    have h1 : Continuous (fun σ => s (cl σ)) := by simp only [s, cl]; fun_prop
    refine hFcont.comp_continuous h1 fun σ => ?_
    have := hcl_mem σ
    simp only [s, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
    constructor <;> linarith [this.1, this.2]
  have hGb : ∀ σ, ‖G σ‖ ≤ CΦ / |T| := fun σ =>
    hΦ T hT0 (cl σ) (hcl_mem σ).1 (hcl_mem σ).2
  have hGl : ∀ σ₁ ∈ Set.Icc (-a) (1 + a), ∀ σ₂ ∈ Set.Icc (-a) (1 + a),
      ‖G σ₁ - G σ₂‖ ≤ L / |T| * |σ₁ - σ₂| := by
    intro σ₁ h1 σ₂ h2
    simp only [G, hcl_eq σ₁ h1, hcl_eq σ₂ h2]
    exact hL T hTba σ₁ σ₂ h1 h2
  set N := edgesNear T with hN
  set m : NontrivialZeros → ℂ := fun ρ => (riemannZeta.order (ρ : ℂ) : ℂ) with hm
  have hmn : ∀ ρ, ‖m ρ‖ = ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) := by
    intro ρ
    simp only [m]
    rw [Complex.norm_intCast, abs_of_nonneg (edges_order_nonneg ρ)]
  set Z : ℝ → ℂ := fun σ => -deriv riemannZeta (s σ) / riemannZeta (s σ) with hZ
  set P : ℝ → ℂ := fun σ => ∑ ρ ∈ N,
    (-(m ρ) * G (ρ : ℂ).re) / ((σ : ℂ) - ((ρ : ℂ) - (T : ℂ) * I)) with hP
  set Q : ℝ → ℂ := fun σ => ∑ ρ ∈ N,
    -(m ρ) * ((G σ - G (ρ : ℂ).re) / (s σ - (ρ : ℂ))) with hQ
  set R : ℝ → ℂ := fun σ => Z σ + ∑ ρ ∈ N, m ρ / (s σ - (ρ : ℂ)) with hR'
  have hsz : ∀ (σ : ℝ) (ρ : NontrivialZeros),
      (σ : ℂ) - ((ρ : ℂ) - (T : ℂ) * I) = s σ - (ρ : ℂ) := by
    intro σ ρ
    simp only [s]
    ring
  have hid : ∀ σ, Z σ * G σ = P σ + Q σ + R σ * G σ := by
    intro σ
    simp only [P, Q, R, hsz]
    rw [add_mul, Finset.sum_mul]
    have h0 : ∑ ρ ∈ N, ((-(m ρ) * G (ρ : ℂ).re) / (s σ - (ρ : ℂ)) +
        -(m ρ) * ((G σ - G (ρ : ℂ).re) / (s σ - (ρ : ℂ))) +
        m ρ / (s σ - (ρ : ℂ)) * G σ) = 0 :=
      Finset.sum_eq_zero fun ρ _ => by ring
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h0
    linear_combination (-1 : ℂ) * h0
  -- rewrite the edge integral
  have hEq : (∫ σ in Set.Ioo (-a) (1 + a),
      (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
        ∫ y, φ y * cexp (-(-((σ : ℂ) + (T : ℂ) * I)) * (y : ℂ))) =
      ∫ σ in Set.Ioo (-a) (1 + a), (P σ + Q σ + R σ * G σ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun σ hσ => ?_
    rw [← hid σ]
    simp only [Z, G, hcl_eq σ (Set.Ioo_subset_Icc_self hσ), neg_neg, s, F]
  rw [hEq]
  have hCnn : 0 ≤ (K * CN * CΦ + CN * L * (1 + 2 * a) + CR * CΦ * (1 + 2 * a)) *
      (Real.log (|T| + 2) / |T|) :=
    mul_nonneg (by positivity) (div_nonneg hlogpos hTpos.le)
  by_cases hfi : IntegrableOn (fun σ => P σ + Q σ + R σ * G σ) (Set.Ioo (-a) (1 + a))
  swap
  · rw [integral_undef hfi, norm_zero]
    exact hCnn
  -- the Lipschitz remainder `Q`
  have hQmeas : Measurable Q := by
    simp only [Q]
    refine Finset.measurable_sum _ fun ρ _ => ?_
    exact measurable_const.mul
      ((hGcont.measurable.sub measurable_const).div (hscont.measurable.sub measurable_const))
  set X : ℝ := ∑ ρ ∈ N, ‖m ρ‖ with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun ρ _ => norm_nonneg _
  have hXb : X ≤ CN * Real.log (|T| + 2) := by
    rw [hX]
    simp only [hmn]
    exact hNc T
  have hQb : ∀ σ ∈ Set.Icc (-a) (1 + a), ‖Q σ‖ ≤ X * (L / |T|) := by
    intro σ hσ
    simp only [Q]
    refine (norm_sum_le _ _).trans ?_
    rw [hX, Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [norm_mul, norm_neg]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hβ : (ρ : ℂ).re ∈ Set.Icc (-a) (1 + a) :=
      ⟨by linarith [ρ.property.1.1], by linarith [ρ.property.1.2]⟩
    by_cases hd : s σ - (ρ : ℂ) = 0
    · rw [hd, div_zero, norm_zero]
      positivity
    · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hd)]
      have h1 := hGl σ hσ (ρ : ℂ).re hβ
      have h2 : |σ - (ρ : ℂ).re| ≤ ‖s σ - (ρ : ℂ)‖ := by
        have := Complex.abs_re_le_norm (s σ - (ρ : ℂ))
        have hre : (s σ - (ρ : ℂ)).re = σ - (ρ : ℂ).re := by simp [s]
        rwa [hre] at this
      calc ‖G σ - G (ρ : ℂ).re‖ ≤ L / |T| * |σ - (ρ : ℂ).re| := h1
        _ ≤ L / |T| * ‖s σ - (ρ : ℂ)‖ := by gcongr
  have hvol : volume (Set.Ioo (-a) (1 + a)) ≠ ⊤ := measure_Ioo_lt_top.ne
  have hQi : IntegrableOn Q (Set.Ioo (-a) (1 + a)) := by
    refine Measure.integrableOn_of_bounded hvol hQmeas.aestronglyMeasurable
      (M := X * (L / |T|)) ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun σ hσ => hQb σ (Set.Ioo_subset_Icc_self hσ)
  -- the regular part `R · G`
  obtain ⟨hζc, hζ'c⟩ := edges_zeta_line_continuous hT0
  have hRmeas : Measurable R := by
    simp only [R, Z, s]
    refine Measurable.add ((hζ'c.measurable.neg).div hζc.measurable) ?_
    refine Finset.measurable_sum _ fun ρ _ => ?_
    exact measurable_const.div (hscont.measurable.sub measurable_const)
  have hE := edges_line_zeros_finite T (-a) (1 + a)
  have hRGb : ∀ᵐ σ ∂(volume.restrict (Set.Ioo (-a) (1 + a))),
      ‖R σ * G σ‖ ≤ (CR * Real.log (|T| + 2)) * (CΦ / |T|) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have hnull : ∀ᵐ σ ∂volume, σ ∉ {σ : ℝ | σ ∈ Set.Icc (-a) (1 + a) ∧
        riemannZeta ((σ : ℂ) + (T : ℂ) * I) = 0} :=
      (measure_eq_zero_iff_ae_notMem).mp (hE.measure_zero volume)
    filter_upwards [hnull] with σ hσE hσ
    have hσI := Set.Ioo_subset_Icc_self hσ
    have hζ : riemannZeta ((σ : ℂ) + (T : ℂ) * I) ≠ 0 := fun h => hσE ⟨hσI, h⟩
    rw [norm_mul]
    exact mul_le_mul (hR T hT1 σ hσI.1 hσI.2 hζ) (hGb σ) (norm_nonneg _) (by positivity)
  have hRGi : IntegrableOn (fun σ => R σ * G σ) (Set.Ioo (-a) (1 + a)) :=
    Measure.integrableOn_of_bounded hvol (hRmeas.mul hGcont.measurable).aestronglyMeasurable hRGb
  -- the pole part `P` is then integrable too
  have hPi : IntegrableOn P (Set.Ioo (-a) (1 + a)) := by
    have := (hfi.sub hQi).sub hRGi
    refine this.congr_fun (fun σ _ => ?_) measurableSet_Ioo
    simp only [Pi.sub_apply]
    ring
  have hsplit : ∫ σ in Set.Ioo (-a) (1 + a), (P σ + Q σ + R σ * G σ) =
      (∫ σ in Set.Ioo (-a) (1 + a), P σ) + (∫ σ in Set.Ioo (-a) (1 + a), Q σ) +
        ∫ σ in Set.Ioo (-a) (1 + a), R σ * G σ := by
    have e1 : ∫ σ in Set.Ioo (-a) (1 + a), (P σ + Q σ + R σ * G σ) =
        (∫ σ in Set.Ioo (-a) (1 + a), (P σ + Q σ)) + ∫ σ in Set.Ioo (-a) (1 + a), R σ * G σ :=
      integral_add (hPi.add hQi) hRGi
    have e2 : ∫ σ in Set.Ioo (-a) (1 + a), (P σ + Q σ) =
        (∫ σ in Set.Ioo (-a) (1 + a), P σ) + ∫ σ in Set.Ioo (-a) (1 + a), Q σ :=
      integral_add hPi hQi
    rw [e1, e2]
  rw [hsplit]
  -- bound `∫ P` with the signed pole lemma
  have hPint : (∫ σ in Set.Ioo (-a) (1 + a), P σ) = ∫ σ in (-a)..(1 + a), P σ := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  have hPii : IntervalIntegrable P volume (-a) (1 + a) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hPi
  classical
  have hinj : Set.InjOn (fun ρ : NontrivialZeros => (ρ : ℂ) - (T : ℂ) * I) N := by
    intro x _ y _ hxy
    exact Subtype.ext (by simpa using hxy)
  have hzc : ∀ ρ ∈ N, -a + a ≤ ((fun ρ : NontrivialZeros => (ρ : ℂ) - (T : ℂ) * I) ρ).re ∧
      ((fun ρ : NontrivialZeros => (ρ : ℂ) - (T : ℂ) * I) ρ).re ≤ 1 + a - a ∧
      |((fun ρ : NontrivialZeros => (ρ : ℂ) - (T : ℂ) * I) ρ).im| ≤ 1 := by
    intro ρ hρ
    have h1 := edges_mem_near.mp hρ
    have him : ((T : ℂ) * I - (ρ : ℂ)).im = -(((ρ : ℂ) - (T : ℂ) * I).im) := by simp
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [ρ.property.1.1]
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [ρ.property.1.2]
    · rw [him, abs_neg] at h1
      exact h1.le
  have hPb := edges_poles_integral_bound N (fun ρ : NontrivialZeros => (ρ : ℂ) - (T : ℂ) * I)
    (fun ρ => -(m ρ) * G (ρ : ℂ).re) hinj (A := -a) (B := 1 + a) (d := a) (by linarith) ha
    hzc hPii
  have hPb' : ‖∫ σ in Set.Ioo (-a) (1 + a), P σ‖ ≤ K * (X * (CΦ / |T|)) := by
    rw [hPint]
    refine hPb.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [hX, Finset.sum_mul]
    refine Finset.sum_le_sum fun ρ _ => ?_
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (hGb _) (norm_nonneg _)
  have hvolr : volume.real (Set.Ioo (-a) (1 + a)) = 1 + 2 * a := by
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hQb' : ‖∫ σ in Set.Ioo (-a) (1 + a), Q σ‖ ≤ X * (L / |T|) * (1 + 2 * a) := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top
      (fun σ hσ => hQb σ (Set.Ioo_subset_Icc_self hσ))
    rwa [hvolr] at this
  have hRGb' : ‖∫ σ in Set.Ioo (-a) (1 + a), R σ * G σ‖ ≤
      (CR * Real.log (|T| + 2)) * (CΦ / |T|) * (1 + 2 * a) := by
    have := norm_setIntegral_le_of_norm_le_const_ae (μ := volume) measure_Ioo_lt_top hRGb
    rwa [hvolr] at this
  -- combine
  have hfin1 : K * (X * (CΦ / |T|)) ≤ K * CN * CΦ * (Real.log (|T| + 2) / |T|) := by
    have h1 : X * (CΦ / |T|) ≤ CN * Real.log (|T| + 2) * (CΦ / |T|) :=
      mul_le_mul_of_nonneg_right hXb (by positivity)
    calc K * (X * (CΦ / |T|)) ≤ K * (CN * Real.log (|T| + 2) * (CΦ / |T|)) :=
          mul_le_mul_of_nonneg_left h1 hK0
      _ = K * CN * CΦ * (Real.log (|T| + 2) / |T|) := by ring
  have hfin2 : X * (L / |T|) * (1 + 2 * a) ≤ CN * L * (1 + 2 * a) * (Real.log (|T| + 2) / |T|) := by
    have h1 : X * (L / |T|) ≤ CN * Real.log (|T| + 2) * (L / |T|) :=
      mul_le_mul_of_nonneg_right hXb (by positivity)
    calc X * (L / |T|) * (1 + 2 * a) ≤ CN * Real.log (|T| + 2) * (L / |T|) * (1 + 2 * a) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = CN * L * (1 + 2 * a) * (Real.log (|T| + 2) / |T|) := by ring
  have hfin3 : (CR * Real.log (|T| + 2)) * (CΦ / |T|) * (1 + 2 * a) =
      CR * CΦ * (1 + 2 * a) * (Real.log (|T| + 2) / |T|) := by ring
  calc ‖(∫ σ in Set.Ioo (-a) (1 + a), P σ) + (∫ σ in Set.Ioo (-a) (1 + a), Q σ) +
        ∫ σ in Set.Ioo (-a) (1 + a), R σ * G σ‖
      ≤ ‖∫ σ in Set.Ioo (-a) (1 + a), P σ‖ + ‖∫ σ in Set.Ioo (-a) (1 + a), Q σ‖ +
          ‖∫ σ in Set.Ioo (-a) (1 + a), R σ * G σ‖ := by
        have n1 := norm_add_le ((∫ σ in Set.Ioo (-a) (1 + a), P σ) +
          (∫ σ in Set.Ioo (-a) (1 + a), Q σ)) (∫ σ in Set.Ioo (-a) (1 + a), R σ * G σ)
        have n2 := norm_add_le (∫ σ in Set.Ioo (-a) (1 + a), P σ)
          (∫ σ in Set.Ioo (-a) (1 + a), Q σ)
        linarith
    _ ≤ K * CN * CΦ * (Real.log (|T| + 2) / |T|) +
          CN * L * (1 + 2 * a) * (Real.log (|T| + 2) / |T|) +
          CR * CΦ * (1 + 2 * a) * (Real.log (|T| + 2) / |T|) := by
        linarith
    _ = (K * CN * CΦ + CN * L * (1 + 2 * a) + CR * CΦ * (1 + 2 * a)) *
          (Real.log (|T| + 2) / |T|) := by ring

end Assembly

section Edges

/-- `log(T+2)/T ≤ 2 · log(T+2)/(T+2)` for `T ≥ 2`. -/
lemma edges_log_div_le {T : ℝ} (hT : 2 ≤ T) :
    Real.log (T + 2) / T ≤ 2 * (Real.log (T + 2) / (T + 2)) := by
  have hTpos : 0 < T := by linarith
  have hlog : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  rw [div_le_iff₀ hTpos]
  have h : 2 * (Real.log (T + 2) / (T + 2)) * T =
      Real.log (T + 2) * (2 * T / (T + 2)) := by ring
  rw [h]
  have h2 : 1 ≤ 2 * T / (T + 2) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  nlinarith

lemma edges_norm_inv_two_pi_I : ‖(1 : ℂ) / (2 * (Real.pi : ℂ) * I)‖ = 1 / (2 * Real.pi) := by
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]

/-- **Top edge (primed copy of `kadiri_thm_3_1_q1_top_horizontal_vanishes`).** Same hypotheses
and conclusion; the limit is over all real `T → ∞`. -/
theorem top_horizontal_vanishes'
    {φ : ℝ → ℂ} (_hφ : ContDiff ℝ 1 φ)
    {b : ℝ} (_hb : 0 < b)
    (_hφ_decay : (fun x : ℝ ↦ φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (_hφ'_decay : (fun x : ℝ ↦ deriv φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {a : ℝ} (_ha : 0 < a) (_hab : a < b) (_ha1 : a < 1) :
    let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
    Filter.Tendsto
      (fun T : ℝ ↦
        (1 / (2 * (Real.pi : ℂ) * I)) *
          ∫ σ in Set.Ioo (-a) (1 + a),
            (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
                riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
              Φ (-((σ : ℂ) + (T : ℂ) * I)))
      Filter.atTop (nhds 0) := by
  intro Φ
  obtain ⟨C, T₀, hC, hT₀, hbound⟩ := edges_main_bound _hφ _hφ_decay _hφ'_decay _ha _hab _ha1
  have hlim := Erdos970.tendsto_const_mul_log_add_two_div_add_two_atTop (2 * C / (2 * Real.pi))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hTpos : 0 < T := by linarith
  have hTabs : |T| = T := abs_of_pos hTpos
  have h := hbound T (by rw [hTabs]; exact hT)
  rw [hTabs] at h
  rw [norm_mul, edges_norm_inv_two_pi_I]
  calc 1 / (2 * Real.pi) * ‖∫ σ in Set.Ioo (-a) (1 + a),
          (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
              riemannZeta ((σ : ℂ) + (T : ℂ) * I)) * Φ (-((σ : ℂ) + (T : ℂ) * I))‖
      ≤ 1 / (2 * Real.pi) * (C * (Real.log (T + 2) / T)) := by
        gcongr
    _ ≤ 1 / (2 * Real.pi) * (C * (2 * (Real.log (T + 2) / (T + 2)))) := by
        gcongr
        exact edges_log_div_le (by linarith)
    _ = 2 * C / (2 * Real.pi) * (Real.log (T + 2) / (T + 2)) := by ring

/-- **Bottom edge (primed copy of `kadiri_thm_3_1_q1_bot_horizontal_vanishes`).** Same
hypotheses and conclusion; the limit is over all real `T → ∞`. -/
theorem bot_horizontal_vanishes'
    {φ : ℝ → ℂ} (_hφ : ContDiff ℝ 1 φ)
    {b : ℝ} (_hb : 0 < b)
    (_hφ_decay : (fun x : ℝ ↦ φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (_hφ'_decay : (fun x : ℝ ↦ deriv φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {a : ℝ} (_ha : 0 < a) (_hab : a < b) (_ha1 : a < 1) :
    let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
    Filter.Tendsto
      (fun T : ℝ ↦
        (1 / (2 * (Real.pi : ℂ) * I)) *
          ∫ σ in Set.Ioo (-a) (1 + a),
            (-deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
                riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) *
              Φ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
      Filter.atTop (nhds 0) := by
  intro Φ
  obtain ⟨C, T₀, hC, hT₀, hbound⟩ := edges_main_bound _hφ _hφ_decay _hφ'_decay _ha _hab _ha1
  have hlim := Erdos970.tendsto_const_mul_log_add_two_div_add_two_atTop (2 * C / (2 * Real.pi))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop T₀] with T hT
  have hTpos : 0 < T := by linarith
  have hTabs : |(-T : ℝ)| = T := by rw [abs_neg, abs_of_pos hTpos]
  have h := hbound (-T) (by rw [hTabs]; exact hT)
  rw [hTabs] at h
  rw [norm_mul, edges_norm_inv_two_pi_I]
  calc 1 / (2 * Real.pi) * ‖∫ σ in Set.Ioo (-a) (1 + a),
          (-deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
              riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) * Φ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * I))‖
      ≤ 1 / (2 * Real.pi) * (C * (Real.log (T + 2) / T)) := by
        gcongr
    _ ≤ 1 / (2 * Real.pi) * (C * (2 * (Real.log (T + 2) / (T + 2)))) := by
        gcongr
        exact edges_log_div_le (by linarith)
    _ = 2 * C / (2 * Real.pi) * (Real.log (T + 2) / (T + 2)) := by ring

/-- The top edge also vanishes along heights off the zero ordinates (a weaker corollary,
for use with `KadiriFilter.atTopOffOrdinates`). -/
theorem top_horizontal_vanishes_offOrdinates'
    {φ : ℝ → ℂ} (_hφ : ContDiff ℝ 1 φ)
    {b : ℝ} (_hb : 0 < b)
    (_hφ_decay : (fun x : ℝ ↦ φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (_hφ'_decay : (fun x : ℝ ↦ deriv φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {a : ℝ} (_ha : 0 < a) (_hab : a < b) (_ha1 : a < 1) :
    let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
    Filter.Tendsto
      (fun T : ℝ ↦
        (1 / (2 * (Real.pi : ℂ) * I)) *
          ∫ σ in Set.Ioo (-a) (1 + a),
            (-deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) /
                riemannZeta ((σ : ℂ) + (T : ℂ) * I)) *
              Φ (-((σ : ℂ) + (T : ℂ) * I)))
      atTopOffOrdinates (nhds 0) :=
  (top_horizontal_vanishes' _hφ _hb _hφ_decay _hφ'_decay _ha _hab _ha1).mono_left
    atTopOffOrdinates_le_atTop

/-- The bottom edge along heights off the zero ordinates. -/
theorem bot_horizontal_vanishes_offOrdinates'
    {φ : ℝ → ℂ} (_hφ : ContDiff ℝ 1 φ)
    {b : ℝ} (_hb : 0 < b)
    (_hφ_decay : (fun x : ℝ ↦ φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    (_hφ'_decay : (fun x : ℝ ↦ deriv φ x * exp ((x : ℂ) / 2))
        =O[Filter.cocompact ℝ] fun x : ℝ ↦ Real.exp (-(1/2 + b) * |x|))
    {a : ℝ} (_ha : 0 < a) (_hab : a < b) (_ha1 : a < 1) :
    let Φ : ℂ → ℂ := fun s ↦ ∫ y, φ y * exp (-s * (y : ℂ)) ∂volume
    Filter.Tendsto
      (fun T : ℝ ↦
        (1 / (2 * (Real.pi : ℂ) * I)) *
          ∫ σ in Set.Ioo (-a) (1 + a),
            (-deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
                riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) *
              Φ (-((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
      atTopOffOrdinates (nhds 0) :=
  (bot_horizontal_vanishes' _hφ _hb _hφ_decay _hφ'_decay _ha _hab _ha1).mono_left
    atTopOffOrdinates_le_atTop

end Edges

end Kadiri

