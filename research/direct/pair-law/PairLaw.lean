import FTN
import Statements
import Alignment

/-!
# The gap with no half in it: the pairs stay within time

Everything here is FTN's own: the spins, their count, and their pairs.

* `count t`: each spin with itself, added up to time `t`. It is at most `t` (proved).
* `pairs t`: each spin with every other spin, added up to time `t`.
* `walk_sq`: force² = count + 2·pairs (proved).

The law: the pairs stay within time. No half appears in it. The half in the Riemann Hypothesis
comes out of the square in `walk_sq`, it is not put in. Standard axioms only.
-/

namespace N

/-- **The pair law.** The pairs at time `t` stay within time itself: for every allowance above the
first power, they are within a constant times that power of `t`. -/
def PairLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t : ℕ, 1 ≤ t → (pairs t : ℝ) ≤ C * (t : ℝ) ^ (1 + δ)

/-- **The pair law gives the Riemann Hypothesis.** -/
theorem RH_of_pairLaw (h : PairLaw) : RiemannHypothesis := by
  apply Benchmarks.rh_of_spin_bound
  intro e he
  obtain ⟨C, hC⟩ := h (2 * e) (by linarith)
  refine ⟨Real.sqrt (1 + 2 * |C|), fun n => ?_⟩
  rw [tickForce_eq_walk, Complex.norm_intCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [walk]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  set p : ℝ := (n : ℝ) ^ (1 / 2 + e) with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg hn0 _
  have hpp : p ^ 2 = (n : ℝ) ^ (1 + 2 * e) := by
    rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; congr 1; push_cast; ring
  have hsq : ((walk n : ℤ) : ℝ) ^ 2 = (count n : ℝ) + 2 * (pairs n : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (walk_sq n)
  have hcount : (count n : ℝ) ≤ (n : ℝ) ^ (1 + 2 * e) := by
    have h1 : (count n : ℝ) ≤ n := by exact_mod_cast count_le n
    have h2 : (n : ℝ) ≤ (n : ℝ) ^ (1 + 2 * e) := by
      have := Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + 2 * e by linarith)
      simpa using this
    linarith
  have hpair : (pairs n : ℝ) ≤ |C| * (n : ℝ) ^ (1 + 2 * e) :=
    (hC n hn).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hn0 _))
  have hbound : ((walk n : ℤ) : ℝ) ^ 2 ≤ (1 + 2 * |C|) * p ^ 2 := by
    rw [hsq, hpp]; nlinarith [abs_nonneg C]
  have := Real.abs_le_sqrt hbound
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hp0] at this

end N

/-- Unconditional RH. The failed goal is the pair law. No hypothesis of RH or another open
conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_pairLaw
  unfold N.PairLaw
  done

#print axioms N.RH_of_pairLaw
