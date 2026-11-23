import ArithmeticCharacterInverse
import ArithmeticCharacterRealImag
import ArithmeticCharacterTauberian
import ArithmeticTwistedLedger

/-! Unconditional cancellation for each fixed Dirichlet-character reading of
the actual growing FTN history. No average over characters and no independence
assumption is used. The result is o(n), not an RH-strength power estimate. -/
namespace Benchmarks.Twisted
open Complex Filter Topology Asymptotics Finset
open Benchmarks.CharacterComponents Benchmarks.CharacterTauberian
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

theorem character_cumsum_div_tendsto_zero :
    Tendsto (fun n : ℕ => Erdos970.cumsum (coefficient χ) n / (n : ℂ)) atTop (𝓝 0) := by
  have he : Set.EqOn (inverseContinuation χ) (LSeries (coefficient χ)) {s | 1 < s.re} :=
    fun s hs => inverseContinuation_eq_LSeries χ hs
  have hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (coefficient χ) s :=
    fun s hs => coefficient_summable χ hs
  have hr := real_cumsum_div_tendsto_zero (fun n => (coefficient χ n).re)
    (fun n => (Complex.abs_re_le_norm _).trans (coefficient_norm_le_one χ n))
    (realExtension (inverseContinuation χ))
    (realExtension_continuous (inverseContinuation_continuousOn χ))
    (realExtension_eq hs he)
  have hi := real_cumsum_div_tendsto_zero (fun n => (coefficient χ n).im)
    (fun n => (Complex.abs_im_le_norm _).trans (coefficient_norm_le_one χ n))
    (imagExtension (inverseContinuation χ))
    (imagExtension_continuous (inverseContinuation_continuousOn χ))
    (imagExtension_eq hs he)
  have hc := (Complex.continuous_ofReal.tendsto 0 |>.comp hr).add
    ((Complex.continuous_ofReal.tendsto 0 |>.comp hi).mul_const I)
  have hsum (n : ℕ) : Erdos970.cumsum (coefficient χ) n =
      (Erdos970.cumsum (fun n => (coefficient χ n).re) n : ℂ) +
        (Erdos970.cumsum (fun n => (coefficient χ n).im) n : ℂ) * I := by
    simp only [Erdos970.cumsum, Complex.ofReal_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => (Complex.re_add_im (coefficient χ n)).symm
  convert hc using 1
  · funext n
    rw [hsum]
    simp only [Function.comp_def, Erdos970.cumsum, Complex.ofReal_div,
      Complex.ofReal_sum, Complex.ofReal_natCast]
    ring
  · simp

theorem force_eq_cumsum_add (n : ℕ) :
    force χ n = Erdos970.cumsum (coefficient χ) n + coefficient χ n := by
  induction n with
  | zero => simp [force, Erdos970.cumsum, coefficient]
  | succ n ih =>
    rw [force_succ, ih]
    simp only [Erdos970.cumsum, Finset.sum_range_succ]

theorem character_coefficient_div_tendsto_zero :
    Tendsto (fun n : ℕ => coefficient χ n / (n : ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _)
    (g := fun n : ℕ => 1 / (n : ℝ))
  · intro n
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (coefficient_norm_le_one χ n) (Nat.cast_nonneg _)
  · simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- Every individual character reading has zero mean along the actual run. -/
theorem character_force_div_tendsto_zero :
    Tendsto (fun n : ℕ => force χ n / (n : ℂ)) atTop (𝓝 0) := by
  have h := (character_cumsum_div_tendsto_zero χ).add
    (character_coefficient_div_tendsto_zero χ)
  simpa only [← add_div, ← force_eq_cumsum_add, zero_add] using h

theorem character_force_isLittleO :
    (fun n : ℕ => force χ n) =o[atTop] (fun n : ℕ => (n : ℂ)) := by
  apply (isLittleO_iff_tendsto ?_).mpr (character_force_div_tendsto_zero χ)
  intro n hn
  have hz : n = 0 := by exact_mod_cast hn
  simp [hz, force]

/-- The theorem is explicitly about the executable FTN spin reading. -/
theorem tickSpin_character_isLittleO :
    (fun n : ℕ => ∑ k ∈ Icc 1 n,
      ((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)) =o[atTop]
      (fun n : ℕ => (n : ℂ)) := by
  simpa only [force, coefficient_sum_eq_tickSpin] using character_force_isLittleO χ

theorem character_diagonal_div_square_tendsto_zero :
    Tendsto (fun n : ℕ => diagonal χ n / (n : ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => div_nonneg (diagonal_nonneg χ n) (sq_nonneg _))
    (g := fun n : ℕ => 1 / (n : ℝ))
  · intro n
    by_cases hn : n = 0
    · subst n; simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      diagonal χ n / (n : ℝ)^2 ≤ (n : ℝ) / (n : ℝ)^2 :=
        div_le_div_of_nonneg_right (diagonal_le χ n) (sq_nonneg _)
      _ = 1 / (n : ℝ) := by field_simp
  · simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The actual signed phase correlation has subquadratic growth for each fixed
character. GRH still requires the sharper n^(1+2ε) bounds for every ε>0. -/
theorem character_correlation_div_square_tendsto_zero :
    Tendsto (fun n : ℕ => correlation χ n / (n : ℝ)^2) atTop (𝓝 0) := by
  have hf : Tendsto (fun n : ℕ => ‖force χ n‖^2 / (n : ℝ)^2) atTop (𝓝 0) := by
    simpa only [norm_div, Complex.norm_natCast, div_pow, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      using (character_force_div_tendsto_zero χ).norm.pow 2
  have h := (hf.sub (character_diagonal_div_square_tendsto_zero χ)).div_const 2
  convert h using 1
  · funext n
    rw [character_square_ledger]
    ring
  · norm_num

end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.character_cumsum_div_tendsto_zero
#print axioms Benchmarks.Twisted.character_force_div_tendsto_zero
#print axioms Benchmarks.Twisted.character_force_isLittleO
#print axioms Benchmarks.Twisted.tickSpin_character_isLittleO
#print axioms Benchmarks.Twisted.character_correlation_div_square_tendsto_zero
