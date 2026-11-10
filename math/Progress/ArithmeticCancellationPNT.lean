import FTN
import ArithmeticCancellationPNTConsequences
import FeedbackLedger

/-!
Unconditional cancellation of the actual growing FTN history, using the
proved prime number theorem. This supplies o(n), not an RH-strength power
bound. No finite-prefix averaging assumption and no random signs are used.
-/
namespace Benchmarks.Arithmetic.Cancellation
open Filter Topology Asymptotics Finset

theorem mertens_eq_tickForce (n : ℕ) :
    Erdos970.M (n : ℝ) = (N.tickForce n : ℝ) := by
  rw [N.tickForce_eq_walk, N.walk_eq_moebius]
  unfold Erdos970.M
  simp only [Nat.floor_natCast, Int.cast_sum]
  rw [Iic_eq_Icc, bot_eq_zero, ← add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
  simp only [ArithmeticFunction.map_zero, Int.cast_zero, zero_add]
  congr 1

/-- The signed average of the actual rule tends to zero. -/
theorem tickForce_isLittleO :
    (fun n : ℕ => (N.tickForce n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  have h := Erdos970.M_isLittleO.comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, id_eq, mertens_eq_tickForce] using h

theorem tickForce_div_tendsto_zero :
    Tendsto (fun n : ℕ => (N.tickForce n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  tickForce_isLittleO.tendsto_div_nhds_zero

/-- Every prescribed fractional linear bound eventually holds. The threshold
depends on epsilon, and this gives no fixed exponent smaller than one. -/
theorem eventually_tickForce_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |(N.tickForce n : ℝ)| ≤ ε * (n : ℝ) := by
  filter_upwards [tickForce_isLittleO.def hε] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)] using hn

theorem diagonal_div_square_tendsto_zero :
    Tendsto (fun n : ℕ => (N.spinSquares n : ℝ) / (n : ℝ)^2) atTop (𝓝 0) := by
  have hdiag (n : ℕ) : (0 : ℝ) ≤ N.spinSquares n := by
    exact_mod_cast N.spinSquares_nonneg n
  have hdiag_le (n : ℕ) : (N.spinSquares n : ℝ) ≤ n := by
    exact_mod_cast N.spinSquares_le n
  apply squeeze_zero (fun n => div_nonneg (hdiag n) (sq_nonneg _))
    (g := fun n : ℕ => 1 / (n : ℝ))
  · intro n
    by_cases hn : n = 0
    · subst n; simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    calc
      (N.spinSquares n : ℝ) / (n : ℝ)^2 ≤ (n : ℝ) / (n : ℝ)^2 :=
        div_le_div_of_nonneg_right (hdiag_le n) (sq_nonneg _)
      _ = 1 / (n : ℝ) := by field_simp
  · simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))

/-- The actual cumulative signed correlation is o(n²), a genuine improvement
over the quadratic baseline. RH still needs the much sharper n^(1+2ε) bound. -/
theorem feedback_div_square_tendsto_zero :
    Tendsto (fun n : ℕ => (N.feedback n : ℝ) / (n : ℝ)^2) atTop (𝓝 0) := by
  have h := (tickForce_div_tendsto_zero.pow 2).sub diagonal_div_square_tendsto_zero
  have hhalf := h.div_const 2
  convert hhalf using 1
  · funext n
    have he : (N.tickForce n : ℝ)^2 = (N.spinSquares n : ℝ) + 2 * (N.feedback n : ℝ) := by
      rw [N.tickForce_eq_walk]
      exact_mod_cast N.force_square_ledger n
    rw [div_pow, he]
    ring
  · norm_num

/-- For every fixed fractional interval width, actual births eventually occur
in every such interval. Legendre would require a width shrinking with x. -/
theorem eventually_birth_in_relative_interval (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ,
      p ∈ N.tickBirths p ∧ x < (p : ℝ) ∧ (p : ℝ) < (1 + ε) * x := by
  filter_upwards [Erdos970.prime_between hε] with x hx
  obtain ⟨p, hp, hlo, hhi⟩ := hx
  refine ⟨p, ?_, hlo, hhi⟩
  rw [N.tickBirths_eq_births, N.mem_births]
  exact ⟨le_rfl, hp⟩

end Benchmarks.Arithmetic.Cancellation

#print axioms Benchmarks.Arithmetic.Cancellation.mertens_eq_tickForce
#print axioms Benchmarks.Arithmetic.Cancellation.tickForce_isLittleO
#print axioms Benchmarks.Arithmetic.Cancellation.tickForce_div_tendsto_zero
#print axioms Benchmarks.Arithmetic.Cancellation.eventually_tickForce_le
#print axioms Benchmarks.Arithmetic.Cancellation.diagonal_div_square_tendsto_zero
#print axioms Benchmarks.Arithmetic.Cancellation.feedback_div_square_tendsto_zero
#print axioms Benchmarks.Arithmetic.Cancellation.eventually_birth_in_relative_interval
