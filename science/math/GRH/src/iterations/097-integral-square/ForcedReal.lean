import Mathlib.Tactic

/-! **Whole-number dimensions force whole-number self-intersections (097).**

Riemann–Roch on a surface makes χ(nD) a quadratic in n: χ(nD) = ½ n² D·D − ½ n D·K + χ(O).
If every χ(nD) is a whole number, its second difference χ(D) − 2χ(0) + χ(−D) = D·D is a whole number.
Weil's pairing takes every value in (0, 1) on suitable curves (scale f), so a Riemann–Roch with
whole-number dimensions cannot have Weil's pairing as its D·D: dimensions must be real. -/

namespace N.Square

theorem second_difference (χ : ℤ → ℤ) (a b c : ℝ)
    (h : ∀ n : ℤ, (χ n : ℝ) = a * n ^ 2 + b * n + c) :
    ((χ 1 - 2 * χ 0 + χ (-1) : ℤ) : ℝ) = 2 * a := by
  push_cast
  rw [h 1, h 0, h (-1)]
  push_cast
  ring

/-- With whole-number χ, the leading coefficient 2a (= D·D) is a whole number. -/
theorem self_intersection_integral (χ : ℤ → ℤ) (a b c : ℝ)
    (h : ∀ n : ℤ, (χ n : ℝ) = a * n ^ 2 + b * n + c) : ∃ k : ℤ, 2 * a = k :=
  ⟨χ 1 - 2 * χ 0 + χ (-1), (second_difference χ a b c h).symm⟩

#print axioms self_intersection_integral

end N.Square
