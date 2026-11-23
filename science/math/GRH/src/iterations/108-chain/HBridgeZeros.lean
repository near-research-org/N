import NWeilBridge
import WeilZeroSideProved

/-! **Two indexings of the zeta zeros agree (108, hbridge step 1).**

Zeta23's `zetaZeroConfig` (carrier `IsNontrivialZero`, multiplicity `analyticOrderAt`) and the
PNT/Kadiri set `NontrivialZeros` (weight `riemannZeta.order`, a meromorphic order) are the same
weighted set. So Weil's form `W f g` is a sum over `NontrivialZeros`, the index set of the Gaussian
zero sums `WeilZetaProved.zeroSide`. We also record the summable majorant
`order ρ / (1 + (Im ρ)²)` used for dominated convergence. -/

namespace N.HBridge

open Complex Zeta23 Kadiri Filter
open scoped ComplexConjugate Topology

noncomputable section

lemma carrier_eq : zetaZeroConfig.carrier = (NontrivialZeros : Set ℂ) := by
  ext ρ
  simp only [zetaZeroConfig_carrier, Set.mem_ofPred_eq, IsNontrivialZero, NontrivialZeros,
    riemannZeta.zeroes_rect, riemannZeta.zeroes, Set.mem_Ioo, Set.mem_univ, true_and]
  tauto

lemma order_eq_mult (ρ : NontrivialZeros) :
    ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ) = (zetaZeroConfig.mult (ρ : ℂ) : ℂ) := by
  have han := riemannZeta_analyticAt_nontrivialZero ρ
  rw [zetaZeroConfig_mult, zeroMult, riemannZeta.order, han.meromorphicOrderAt_eq]
  cases analyticOrderAt riemannZeta (ρ : ℂ) <;> simp
  rfl

/-- Any multiplicity-weighted sum over `zetaZeroConfig` is the order-weighted sum over
`NontrivialZeros` (as `tsum`s; no summability needed). -/
theorem sum_translate (F : ℂ → ℂ) :
    ∑' ρ : zetaZeroConfig.carrier, (zetaZeroConfig.mult (ρ : ℂ) : ℂ) * F ρ =
      ∑' ρ : NontrivialZeros, F ρ * ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ) := by
  rw [tsum_congr_set_coe (fun ρ : ℂ => (zetaZeroConfig.mult ρ : ℂ) * F ρ) carrier_eq]
  congr 1
  funext ρ
  rw [order_eq_mult, mul_comm]

/-- Weil's form as an order-weighted sum over `NontrivialZeros`. -/
theorem W_eq_sum (f g : ℝ → ℂ) :
    zetaZeroConfig.W f g = ∑' ρ : NontrivialZeros,
      (paperFT f (gammaOf ρ) * conj (paperFT g (conj (gammaOf ρ)))) *
        ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ) := by
  rw [← sum_translate (fun z => paperFT f (gammaOf z) * conj (paperFT g (conj (gammaOf z))))]
  unfold ZeroConfig.W ZeroConfig.Wsummand
  congr 1
  funext ρ
  ring

/-- The summable majorant `order ρ / (1 + (Im ρ)²)`. -/
theorem summable_order_div : Summable (fun ρ : NontrivialZeros =>
    ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) * (1 + (ρ : ℂ).im ^ 2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually (weighted_zeroImagSquareTail_shifted_summable 0) ?_
  rw [Filter.eventually_cofinite]
  apply Set.Finite.subset (nontrivialZeros_shifted_abs_im_lt_one_finite 0)
  intro ρ hbad
  rw [Set.mem_ofPred_eq] at hbad ⊢
  by_contra hsmall
  apply hbad
  have hd : 1 ≤ |(0 - (ρ : ℂ)).im| := le_of_not_gt hsmall
  have hord : (0 : ℝ) ≤ ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) := by
    exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)
  have hx : |(0 - (ρ : ℂ)).im| = |(ρ : ℂ).im| := by simp
  rw [hx] at hd ⊢
  have hpos : 0 < (ρ : ℂ).im ^ 2 := by
    have : (ρ : ℂ).im ≠ 0 := by intro h; rw [h] at hd; norm_num at hd
    positivity
  have hle : (1 + (ρ : ℂ).im ^ 2)⁻¹ ≤ |(ρ : ℂ).im|⁻¹ ^ 2 := by
    rw [inv_pow, sq_abs]
    exact inv_anti₀ hpos (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hord (by positivity))]
  exact mul_le_mul_of_nonneg_left hle hord

lemma gammaOf_eq_freq (ρ : ℂ) : gammaOf ρ = WeilZetaProved.freq ρ := by
  unfold gammaOf WeilZetaProved.freq
  rw [div_I]
  ring

lemma gammaOf_re (ρ : ℂ) : (gammaOf ρ).re = ρ.im := by
  rw [gammaOf_eq_freq, WeilZetaProved.freq_re]

lemma gammaOf_im (ρ : ℂ) : (gammaOf ρ).im = 1 / 2 - ρ.re := by
  rw [gammaOf_eq_freq, WeilZetaProved.freq_im]

lemma abs_im_gammaOf_lt (ρ : NontrivialZeros) : |(gammaOf (ρ : ℂ)).im| < 1 / 2 := by
  rw [gammaOf_im, abs_lt]
  have h := ρ.property.1
  constructor <;> linarith [h.1, h.2]

#print axioms sum_translate
#print axioms W_eq_sum
#print axioms summable_order_div

end
end N.HBridge
