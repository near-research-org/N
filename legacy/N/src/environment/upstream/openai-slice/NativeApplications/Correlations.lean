import Frontier.Correlations
import OAI.NumberTheory.TwoPointCorrelations.FinalMain

/-!
The actual pinned upstream quantitative cancellation theorem applied to finite
native affine windings and their completed ordinary averages. All affine-domain
hypotheses are retained; no convergence premise remains in the final completion.
-/
namespace Frontier.OpenAI
open ProofConstruction AllSyntax RHSerialization.Native Correlations Filter
open scoped Topology
noncomputable section

/-- Quantitative cancellation for the native finite affine winding.
The nonproportionality condition and the real cutoff are retained verbatim. -/
theorem liouville_native_log_saving :
    ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
      0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X → ∀ z : ℂ,
        ‖(affineExpr a₁ a₂ b₁ b₂ ⌊X⌋₊).eval z‖ ≤
          C * X / Real.rpow (Real.log X) c := by
  obtain ⟨c, hc, h⟩ := OAI.OrdinaryTwoPointCorrelations.liouville_log_saving
  refine ⟨c, hc, fun a₁ a₂ b₁ b₂ ha₁ ha₂ hnp => ?_⟩
  obtain ⟨C, hC, hbound⟩ := h a₁ a₂ b₁ b₂ ha₁ ha₂ hnp
  refine ⟨C, hC, fun X hX z => ?_⟩
  simpa only [affineExpr_value, affineValue, OAI.TwoPointCorrelations.affineSum,
    OAI.TwoPointCorrelations.liouville] using hbound X hX

/-- A positive logarithmic saving gives an actual limit of ordinary averages.
The native denominator is k+1; the auxiliary logarithmic bound is used only for N≥3. -/
private theorem log_saving_average_tendsto (S : ℕ → ℂ) (c C : ℝ) (hc : 0 < c)
    (hbound : ∀ N : ℕ, 3 ≤ N → ‖S N‖ ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ c) :
    Tendsto (fun k : ℕ => S (k+1) / ((k+1 : ℕ) : ℂ)) atTop (𝓝 0) := by
  have htop : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hinv := tendsto_inv_atTop_zero.comp
    ((tendsto_rpow_atTop hc).comp (Real.tendsto_log_atTop.comp htop))
  have hlim : Tendsto (fun k : ℕ => C / (Real.log ((k+1 : ℕ) : ℝ)) ^ c)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, ← div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  apply squeeze_zero_norm' (a := fun k : ℕ => C / (Real.log ((k+1 : ℕ) : ℝ)) ^ c) ?_ hlim
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hn : 0 < ((k+1 : ℕ) : ℝ) := by positivity
  rw [norm_div, Complex.norm_natCast]
  calc
    ‖S (k+1)‖ / ((k+1 : ℕ) : ℝ) ≤
        (C * ((k+1 : ℕ) : ℝ) / (Real.log ((k+1 : ℕ) : ℝ)) ^ c) /
          ((k+1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (hbound (k+1) (by omega)) hn.le
    _ = (C / (Real.log ((k+1 : ℕ) : ℝ)) ^ c) *
        (((k+1 : ℕ) : ℝ) / ((k+1 : ℕ) : ℝ)) := by ring
    _ = C / (Real.log ((k+1 : ℕ) : ℝ)) ^ c := by rw [div_self hn.ne', mul_one]

theorem liouville_native_average_tendsto (a₁ a₂ b₁ b₂ : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hnp : a₁ * b₂ ≠ a₂ * b₁) :
    Tendsto (fun k : ℕ => affineValue a₁ a₂ b₁ b₂ (k+1) / ((k+1 : ℕ) : ℂ))
      atTop (𝓝 0) := by
  obtain ⟨c, hc, h⟩ := liouville_native_log_saving
  obtain ⟨C, _, hbound⟩ := h a₁ a₂ b₁ b₂ ha₁ ha₂ hnp
  apply log_saving_average_tendsto _ c C hc
  intro N hN
  have hreal : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  simpa only [affineExpr_value, Nat.floor_natCast, Real.rpow_eq_pow] using
    hbound (N : ℝ) hreal 0

/-- The upstream theorem discharges the completion premise; no convergence
assumption remains in this native result. Nondegenerate affine forms remain required. -/
theorem liouville_native_completion (z : ℂ) (a₁ a₂ b₁ b₂ : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hnp : a₁ * b₂ ≠ a₂ * b₁) :
    Derives z (averageTerm a₁ a₂ b₁ b₂) 0 :=
  average_completed_derives z a₁ a₂ b₁ b₂
    (liouville_native_average_tendsto a₁ a₂ b₁ b₂ ha₁ ha₂ hnp)

theorem liouville_native_null_equation (z : ℂ) (a₁ a₂ b₁ b₂ : ℕ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hnp : a₁ * b₂ ≠ a₂ * b₁) :
    Equation z (averageTerm a₁ a₂ b₁ b₂) AllSyntax.zero :=
  .common (liouville_native_completion z a₁ a₂ b₁ b₂ ha₁ ha₂ hnp) (zero_derives z)

#print axioms liouville_native_log_saving
#print axioms liouville_native_average_tendsto
#print axioms liouville_native_completion
#print axioms liouville_native_null_equation

end
end Frontier.OpenAI
