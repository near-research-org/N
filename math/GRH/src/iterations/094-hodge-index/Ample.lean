import Mathlib.Tactic

/-! **Step 5.3, numerical ampleness of H = home + mirror on the square.**

The square's curves used by Weil's argument: the fibres F₁ (home), F₂ (mirror) and the graphs Ψ_λ of
growing by λ > 0 (Ψ₁ is the diagonal). Their intersections with the fibres: F₁·F₁ = F₂·F₂ = 0,
F₁·F₂ = 1, Ψ_λ·F₁ = 1, Ψ_λ·F₂ = λ (as on C × C, with q replaced by λ). An effective curve is a
nonnegative combination a F₁ + b F₂ + Σ cᵢ Ψ_{λᵢ}. Nakai–Moishezon, numerically: H·H > 0 and
H·E > 0 for every nonzero effective E. -/

namespace N.Ample

open Finset BigOperators

/-- An effective curve: a F₁ + b F₂ + Σ_{i} c i · Ψ_{l i}. -/
structure Eff (n : ℕ) where
  a : ℝ
  b : ℝ
  c : Fin n → ℝ
  l : Fin n → ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : ∀ i, 0 ≤ c i
  hl : ∀ i, 0 < l i

/-- E·F₁ = b + Σ cᵢ (F₂·F₁ = 1, Ψ·F₁ = 1, F₁·F₁ = 0). -/
def dotF1 {n : ℕ} (E : Eff n) : ℝ := E.b + ∑ i, E.c i

/-- E·F₂ = a + Σ cᵢ λᵢ (F₁·F₂ = 1, Ψ_λ·F₂ = λ, F₂·F₂ = 0). -/
def dotF2 {n : ℕ} (E : Eff n) : ℝ := E.a + ∑ i, E.c i * E.l i

/-- H·E with H = F₁ + F₂. -/
def dotH {n : ℕ} (E : Eff n) : ℝ := dotF1 E + dotF2 E

/-- H·H = (F₁ + F₂)·(F₁ + F₂) = 0 + 1 + 1 + 0. -/
theorem H_sq : (0 : ℝ) + 1 + 1 + 0 = 2 ∧ (0 : ℝ) < 2 := by norm_num

theorem dotH_eq {n : ℕ} (E : Eff n) : dotH E = E.a + E.b + ∑ i, E.c i * (1 + E.l i) := by
  unfold dotH dotF1 dotF2
  rw [show ∑ i, E.c i * (1 + E.l i) = ∑ i, E.c i + ∑ i, E.c i * E.l i by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring]
  ring

theorem dotH_nonneg {n : ℕ} (E : Eff n) : 0 ≤ dotH E := by
  rw [dotH_eq]
  have : 0 ≤ ∑ i, E.c i * (1 + E.l i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (E.hc i) (by linarith [E.hl i])
  linarith [E.ha, E.hb]

/-- **H is positive on every nonzero effective curve.** -/
theorem dotH_pos {n : ℕ} (E : Eff n) (hne : 0 < E.a ∨ 0 < E.b ∨ ∃ i, 0 < E.c i) : 0 < dotH E := by
  rw [dotH_eq]
  have hs : 0 ≤ ∑ i, E.c i * (1 + E.l i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (E.hc i) (by linarith [E.hl i])
  rcases hne with h | h | ⟨j, hj⟩
  · linarith [E.hb]
  · linarith [E.ha]
  · have hj' : 0 < E.c j * (1 + E.l j) := mul_pos hj (by linarith [E.hl j])
    have : E.c j * (1 + E.l j) ≤ ∑ i, E.c i * (1 + E.l i) :=
      Finset.single_le_sum (f := fun i => E.c i * (1 + E.l i))
        (fun i _ => mul_nonneg (E.hc i) (by linarith [E.hl i])) (Finset.mem_univ j)
    linarith [E.ha, E.hb]

#print axioms dotH_pos
#print axioms H_sq

end N.Ample
