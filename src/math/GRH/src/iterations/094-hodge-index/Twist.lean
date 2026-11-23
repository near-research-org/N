import Ample

/-! **Step 5.3, the twist: D + nH passes the ampleness test for large n (094).**

If a curve D meets the generators within a constant C of H: |D·F₁|, |D·F₂| ≤ C and
|D·Ψ_λ| ≤ C (1 + λ) (the bound proved in the README from Chebyshev's ψ(x) ≤ A x), then for every
n > C, (D + nH)·E > 0 on every nonzero effective E, and for D·H = 0, (D + nH)² = D² + 2n² > 0 once
n² > −D²/2. -/

namespace N.Ample

open Finset BigOperators

/-- D·E for E = a F₁ + b F₂ + Σ cᵢ Ψ_{lᵢ}. -/
def dotD {k : ℕ} (E : Eff k) (dF1 dF2 : ℝ) (dPsi : ℝ → ℝ) : ℝ :=
  E.a * dF1 + E.b * dF2 + ∑ i, E.c i * dPsi (E.l i)

theorem dotD_ge {k : ℕ} (E : Eff k) (C dF1 dF2 : ℝ) (dPsi : ℝ → ℝ)
    (h1 : |dF1| ≤ C) (h2 : |dF2| ≤ C) (hp : ∀ x, 0 < x → |dPsi x| ≤ C * (1 + x)) :
    -(C * dotH E) ≤ dotD E dF1 dF2 dPsi := by
  rw [dotH_eq]
  unfold dotD
  have ha : -(E.a * C) ≤ E.a * dF1 := by
    have := neg_abs_le dF1
    nlinarith [E.ha, abs_nonneg dF1]
  have hb : -(E.b * C) ≤ E.b * dF2 := by
    have := neg_abs_le dF2
    nlinarith [E.hb, abs_nonneg dF2]
  have hs : -(∑ i, E.c i * (C * (1 + E.l i))) ≤ ∑ i, E.c i * dPsi (E.l i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hpi := hp (E.l i) (E.hl i)
    have := neg_abs_le (dPsi (E.l i))
    nlinarith [E.hc i, abs_nonneg (dPsi (E.l i))]
  have hsum : ∑ i, E.c i * (C * (1 + E.l i)) = C * ∑ i, E.c i * (1 + E.l i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum] at hs
  nlinarith

/-- **The twist is positive on every nonzero effective curve once n > C.** -/
theorem twist_pos {k : ℕ} (E : Eff k) (C n dF1 dF2 : ℝ) (dPsi : ℝ → ℝ)
    (h1 : |dF1| ≤ C) (h2 : |dF2| ≤ C) (hp : ∀ x, 0 < x → |dPsi x| ≤ C * (1 + x))
    (hn : C < n) (hne : 0 < E.a ∨ 0 < E.b ∨ ∃ i, 0 < E.c i) :
    0 < dotD E dF1 dF2 dPsi + n * dotH E := by
  have hD := dotD_ge E C dF1 dF2 dPsi h1 h2 hp
  have hH := dotH_pos E hne
  nlinarith

/-- **Its square is positive:** with D·H = 0 and H·H = 2, (D + nH)² = D² + 2n². -/
theorem twist_sq (D2 n : ℝ) (hn : -D2 / 2 < n ^ 2) : 0 < D2 + 2 * n * 0 + n ^ 2 * 2 := by
  nlinarith

#print axioms twist_pos
#print axioms twist_sq

end N.Ample
