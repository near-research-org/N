import Mathlib

/-! **Growing × turning: the weight of a closed orbit (100).**

On the phase space growing × turning, growing by n is the hyperbolic map (u, τ) ↦ (n u, τ / n)
(sizes stretch, rhythms shrink: the flow of H = uτ). A closed orbit of growing by n = p^k is
weighted, in the trace (Lefschetz/Gutzwiller) formula, by its length log p divided by
|det(1 − M)|^(1/2), M = diag(n, 1/n). Weil's prime term weighs it by log p · n^(−1/2). -/

namespace N.GrowingTurning

/-- |det(1 − diag(n, 1/n))| = (n − 1)² / n. -/
theorem det_one_sub (n : ℝ) (hn : 1 < n) : |(1 - n) * (1 - 1 / n)| = (n - 1) ^ 2 / n := by
  have hn0 : n ≠ 0 := by linarith
  have h : (1 - n) * (1 - 1 / n) = -((n - 1) ^ 2 / n) := by field_simp; ring
  rw [h, abs_neg, abs_of_pos (by have : 0 < n - 1 := by linarith
                                 positivity)]

/-- Its square root: (n − 1)/√n. -/
theorem sqrt_det (n : ℝ) (hn : 1 < n) :
    Real.sqrt ((n - 1) ^ 2 / n) = (n - 1) / Real.sqrt n := by
  rw [Real.sqrt_div (sq_nonneg _) n, Real.sqrt_sq (by linarith)]

/-- The real phase space weighs the orbit by √n/(n − 1); Weil by 1/√n. Their ratio is n/(n − 1). -/
theorem weight_ratio (n : ℝ) (hn : 1 < n) :
    (Real.sqrt n / (n - 1)) / (1 / Real.sqrt n) = n / (n - 1) := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  have h1 : n - 1 ≠ 0 := by linarith
  field_simp
  rw [Real.sq_sqrt (by linarith)]

#print axioms det_one_sub
#print axioms sqrt_det
#print axioms weight_ratio

end N.GrowingTurning
