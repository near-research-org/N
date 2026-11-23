import GeometryBSD
import GeometryBSDCounts
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

namespace Benchmarks.BSD

noncomputable section
open scoped Classical

/-- The actual omitted-bad-prime denominator at the real argument 4. -/
def denominatorFour (W : WeierstrassCurve ℤ) (p : Nat.Primes) : ℝ :=
  if ((p : ℕ) : ℤ) ∣ 2 * W.Δ then 1 else
    1 - ((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) / (p : ℝ) ^ 4
      + 1 / (p : ℝ) ^ 7

theorem eulerFactor_four (W : WeierstrassCurve ℤ) (p : Nat.Primes) :
    eulerFactor W p 4 = (denominatorFour W p : ℂ)⁻¹ := by
  unfold eulerFactor denominatorFour
  split_ifs
  · norm_num
  · push_cast
    norm_num [Complex.cpow_neg, Complex.cpow_ofNat, div_eq_mul_inv]

theorem trace_bound_real (W : WeierstrassCurve ℤ) (p : Nat.Primes) :
    |((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ)| ≤ (p : ℝ) ^ 2 := by
  letI : Fact (p : ℕ).Prime := ⟨p.property⟩
  have ht := frobenius_trace_bounds (W.baseChange (ZMod (p : ℕ)))
  simp only [ZMod.card] at ht
  have ht' : (p : ℝ) - (p : ℝ) ^ 2 ≤
      ((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) ∧
      ((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast ht
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
  rw [abs_le]
  constructor <;> nlinarith [ht'.1, ht'.2]

private theorem trace_term_bound (W : WeierstrassCurve ℤ) (p : Nat.Primes) :
    |((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ)| / (p : ℝ) ^ 4 ≤
      1 / (p : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  calc
    _ ≤ (p : ℝ) ^ 2 / (p : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right (trace_bound_real W p) (by positivity)
    _ = _ := by field_simp

theorem denominatorFour_pos (W : WeierstrassCurve ℤ) (p : Nat.Primes) :
    0 < denominatorFour W p := by
  unfold denominatorFour
  split_ifs
  · norm_num
  · have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have ht := trace_term_bound W p
    have hsmall : 1 / (p : ℝ) ^ 2 ≤ (1 : ℝ) / 4 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith
    have hle : ((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) / (p : ℝ) ^ 4 ≤
        |((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ)| / (p : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have htail : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 7 := by positivity
    linarith

theorem denominatorFour_deviation (W : WeierstrassCurve ℤ) (p : Nat.Primes) :
    |denominatorFour W p - 1| ≤ 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 7 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast p.property.pos
  unfold denominatorFour
  split_ifs
  · simp only [sub_self, abs_zero]; positivity
  · have heq : 1 - ((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) / (p : ℝ) ^ 4
        + 1 / (p : ℝ) ^ 7 - 1 =
        -(((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) / (p : ℝ) ^ 4)
          + 1 / (p : ℝ) ^ 7 := by ring
    rw [heq]
    calc
      _ ≤ |-(((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) / (p : ℝ) ^ 4)|
          + |1 / (p : ℝ) ^ 7| := by
        simpa only [Real.norm_eq_abs] using
          norm_add_le (-(((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ) / (p : ℝ) ^ 4))
            (1 / (p : ℝ) ^ 7)
      _ = |((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℝ)| / (p : ℝ) ^ 4
          + 1 / (p : ℝ) ^ 7 := by
        rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ)^4),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (p : ℝ)^7)]
      _ ≤ _ := by linarith [trace_term_bound W p]

/-- The denominator product converges at 4 using only the coarse finite-point
bound. This does not require the much sharper Hasse bound. -/
theorem denominatorFour_multipliable (W : WeierstrassCurve ℤ) :
    Multipliable (fun p : Nat.Primes => (denominatorFour W p : ℂ)) := by
  have h2 : Summable (fun p : Nat.Primes => 1 / (p : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).comp_injective
      Subtype.val_injective
  have h7 : Summable (fun p : Nat.Primes => 1 / (p : ℝ) ^ 7) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (7 : ℕ))).comp_injective
      Subtype.val_injective
  have hnorm : Summable (fun p : Nat.Primes => ‖(denominatorFour W p : ℂ) - 1‖) := by
    refine (h2.add h7).of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_)
    simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using denominatorFour_deviation W p
  exact (multipliable_one_add_of_summable hnorm).congr (fun p => by ring)

/-- Any entire continuation demanded by BSD is nonzero at 4. Both the
denominator product and its inverse product converge there, so their product
is exactly one. No continuation or nonvanishing premise is added to FTN. -/
theorem eulerContinuation_four_ne_zero (W : WeierstrassCurve ℤ) {L : ℂ → ℂ}
    (hL : HasEulerContinuation W L) : L 4 ≠ 0 := by
  have hD := denominatorFour_multipliable W
  have hP := (hL.2 4 (by norm_num)).mul hD.hasProd
  have hterms : ∀ p : Nat.Primes,
      eulerFactor W p 4 * (denominatorFour W p : ℂ) = 1 := by
    intro p
    rw [eulerFactor_four, inv_mul_cancel₀]
    exact_mod_cast (ne_of_gt (denominatorFour_pos W p))
  have hone : HasProd (fun _ : Nat.Primes => (1 : ℂ))
      (L 4 * ∏' p : Nat.Primes, (denominatorFour W p : ℂ)) := hP.congr_fun (fun p => (hterms p).symm)
  have heq := hone.unique hasProd_one
  intro hz
  rw [hz, zero_mul] at heq
  exact zero_ne_one heq

/-- Consequently the analytic order is automatically finite once the actual
entire Euler-product continuation is constructed. The remaining BSD issue is
its equality with the rational-point rank, not finiteness of analytic order. -/
theorem eulerContinuation_finite_order (W : WeierstrassCurve ℤ) {L : ℂ → ℂ}
    (hL : HasEulerContinuation W L) : analyticOrderAt L 1 ≠ ⊤ :=
  finite_order_of_nonzero_value W hL (eulerContinuation_four_ne_zero W hL)

/-- Equivalent to the original complete rank target, using the proved finite
analytic order rather than supplying finiteness as another conjecture. -/
theorem rankConjecture_iff_continuation_rank : RankConjecture ↔
    ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
      ∃ L : ℂ → ℂ, HasEulerContinuation W L ∧
        WeierstrassCurve.rank (W.baseChange ℚ) = analyticOrderAt L 1 := by
  constructor
  · intro h W hΔ
    obtain ⟨L, ha, hp, r, hr, ho⟩ := h W hΔ
    exact ⟨L, ⟨ha, hp⟩, hr.trans ho.symm⟩
  · intro h W hΔ
    obtain ⟨L, hL, hmatch⟩ := h W hΔ
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (eulerContinuation_finite_order W hL)
    exact ⟨L, hL.1, hL.2, r, hmatch.trans hr.symm, hr.symm⟩

end
end Benchmarks.BSD

#print axioms Benchmarks.BSD.eulerFactor_four
#print axioms Benchmarks.BSD.trace_bound_real
#print axioms Benchmarks.BSD.denominatorFour_pos
#print axioms Benchmarks.BSD.denominatorFour_deviation
#print axioms Benchmarks.BSD.denominatorFour_multipliable
#print axioms Benchmarks.BSD.eulerContinuation_four_ne_zero
#print axioms Benchmarks.BSD.eulerContinuation_finite_order
#print axioms Benchmarks.BSD.rankConjecture_iff_continuation_rank
