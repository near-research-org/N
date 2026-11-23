import Mathlib.NumberTheory.LSeries.RiemannZeta

noncomputable def fakeZeta (s : ℂ) : ℂ := if s = 0 then -(1 / 2) else 0

theorem fakeZeta_zero : fakeZeta 0 = -(1 / 2) := by simp [fakeZeta]

theorem fakeZeta_trivial_zero (n : ℕ) : fakeZeta (-(1 + 1) * ((n : ℂ) + 1)) = 0 := by
  have h : (-(1 + 1) * ((n : ℂ) + 1)) ≠ 0 := by
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact mul_ne_zero (by norm_num) this
  simp only [fakeZeta, if_neg h]

theorem goal_claim_fails :
    ¬ ∀ s : ℂ, fakeZeta s = 0 → (∀ n : ℕ, s ≠ -(1 + 1) * ((n : ℂ) + 1)) → s ≠ 1 →
      s.re = 1 / 2 := by
  intro h
  have key := h (3 / 4) (by norm_num [fakeZeta])
    (by
      intro n hn
      have hre := congrArg Complex.re hn
      norm_num at hre
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    (by norm_num)
  norm_num at key

#print axioms fakeZeta_trivial_zero
#print axioms goal_claim_fails
