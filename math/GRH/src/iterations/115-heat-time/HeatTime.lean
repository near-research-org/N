import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! **115: heat time, and why merging pins it at now.**

De Bruijn–Newman: heating ξ for time t (H_t) multiplies each n of the Dirichlet series by
b_t(n) = exp((t/4)·(log n)²) (Polymath15; Rodgers–Tao). Births compose by merging (an Euler product)
only if b_t is multiplicative: b_t(mn) = b_t(m)·b_t(n). Proved here: that holds for all m, n ≥ 1 exactly
when t = 0. So the only heat time at which the births merge is now. -/

namespace N.HeatTime

open Real

noncomputable def b (t : ℝ) (n : ℕ) : ℝ := Real.exp (t / 4 * Real.log n ^ 2)

/-- At heat time 0 every weight is 1: merging holds. -/
theorem b_zero (n : ℕ) : b 0 n = 1 := by simp [b]

/-- **Merging pins heat time at now:** b_t is multiplicative on ℕ≥1 iff t = 0. -/
theorem multiplicative_iff (t : ℝ) :
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → b t (m * n) = b t m * b t n) ↔ t = 0 := by
  constructor
  · intro h
    have h2 := h 2 2 (by norm_num) (by norm_num)
    simp only [b, ← Real.exp_add] at h2
    have h2' := Real.exp_injective h2
    push_cast at h2'
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    rw [h4] at h2'
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : t * Real.log 2 ^ 2 = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (by positivity)
  · rintro rfl m n _ _
    simp [b]

/-- The failure of merging is exactly the cross term: b_t(mn) = b_t(m)·b_t(n)·exp((t/2)·log m·log n). -/
theorem cross_term (t : ℝ) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    b t (m * n) = b t m * b t n * Real.exp (t / 2 * Real.log m * Real.log n) := by
  simp only [b, ← Real.exp_add]
  congr 1
  push_cast
  rw [Real.log_mul (by exact_mod_cast (by omega : m ≠ 0)) (by exact_mod_cast (by omega : n ≠ 0))]
  ring

#print axioms multiplicative_iff
#print axioms cross_term

end N.HeatTime
