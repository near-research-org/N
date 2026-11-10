import ArithmeticTwistedAnalytic

/-! Exact character-weighted square identity and the remaining signed estimate.
These are proved consequences/reductions, not additional laws of FTN. -/
namespace Benchmarks.Twisted
open Finset
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

noncomputable def force (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, coefficient χ k
noncomputable def diagonal (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, Complex.normSq (coefficient χ k)
noncomputable def correlation (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, (star (force χ (k - 1)) * coefficient χ k).re

/-- Both factors in the signed term are literal readings of FTN's tick history. -/
theorem correlation_eq_tickReading (n : ℕ) :
    correlation χ n = ∑ k ∈ Icc 1 n,
      (star (∑ j ∈ Icc 1 (k - 1), ((N.tickSpin j : ℤ) : ℂ) * χ (j : ZMod q)) *
        (((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q))).re := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [show force χ (k - 1) = _ from coefficient_sum_eq_tickSpin χ (k - 1)]
  rw [N.tickSpin_eq_spin, N.spin_eq_moebius k (Finset.mem_Icc.mp hk).1]
  rw [coefficient, mul_comm (χ (k : ZMod q))]

lemma force_succ (n : ℕ) : force χ (n + 1) = force χ n + coefficient χ (n + 1) := by
  unfold force
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

lemma normSq_add_exact (a b : ℂ) :
    Complex.normSq (a + b) = Complex.normSq a + Complex.normSq b + 2 * (star a * b).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Unlike real-only bookkeeping, the signed term retains each character phase. -/
theorem character_square_ledger (n : ℕ) :
    ‖force χ n‖ ^ 2 = diagonal χ n + 2 * correlation χ n := by
  rw [← Complex.normSq_eq_norm_sq]
  induction n with
  | zero => simp [force, diagonal, correlation]
  | succ n ih =>
    rw [force_succ, normSq_add_exact, ih]
    have hd : diagonal χ (n + 1) = diagonal χ n + Complex.normSq (coefficient χ (n + 1)) := by
      unfold diagonal
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hc : correlation χ (n + 1) = correlation χ n +
        (star (force χ n) * coefficient χ (n + 1)).re := by
      unfold correlation
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      simp
    rw [hd, hc]
    ring

theorem diagonal_nonneg (n : ℕ) : 0 ≤ diagonal χ n :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem diagonal_le (n : ℕ) : diagonal χ n ≤ n := by
  calc
    diagonal χ n ≤ ∑ k ∈ Icc 1 n, (1 : ℝ) := by
      apply sum_le_sum
      intro k hk
      rw [Complex.normSq_eq_norm_sq]
      have h := coefficient_norm_le_one χ k
      have h0 := norm_nonneg (coefficient χ k)
      nlinarith
    _ = n := by simp

/-- A bound to be proved, not an axiom. Constants may depend on χ and ε. -/
def CorrelationAt (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → correlation χ n ≤ C * (n : ℝ) ^ (1 + 2 * ε)

/-- The diagonal is already controlled. This reduction isolates the signed part
without taking absolute values of individual cross terms. -/
theorem force_bound_of_correlationAt {ε : ℝ} (hε : 0 ≤ ε) (h : CorrelationAt χ ε) :
    ∃ C : ℝ, ∀ n : ℕ, ‖force χ n‖ ≤ C * (n : ℝ) ^ (1 / 2 + ε) := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C + 1, fun n => ?_⟩
  by_cases hz : n = 0
  · subst n
    simp only [force, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, norm_zero, Nat.cast_zero]
    positivity
  have hn : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have he := character_square_ledger χ n
  have hd := diagonal_le χ n
  have hp : (n : ℝ) ≤ (n : ℝ) ^ (1 + 2 * ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + 2 * ε by linarith)
  have hs : (n : ℝ) ^ (1 + 2 * ε) = ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    rw [pow_two, ← Real.rpow_add hn0]
    congr 1
    ring
  have hbound := hf n hn
  rw [hs] at hp hbound
  have hy : 0 ≤ (n : ℝ) ^ (1 / 2 + ε) := Real.rpow_nonneg hn0.le _
  have hi : ‖force χ n‖ ^ 2 ≤ (1 + 2 * C) * ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    nlinarith
  have hc : 1 + 2 * C ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
  have hsquare : ‖force χ n‖ ^ 2 ≤ ((C + 1) * (n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    calc
      _ ≤ (1 + 2 * C) * ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := hi
      _ ≤ (C + 1) ^ 2 * ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by ring
  exact le_of_sq_le_sq hsquare (mul_nonneg (by linarith) hy)

theorem no_zero_right_of_correlation_bound [NeZero q]
    (h : ∀ ε : ℝ, 0 < ε → CorrelationAt χ ε)
    {s : ℂ} (hs : 1 / 2 < s.re) (hs_upper : s.re < 1) : χ.LFunction s ≠ 0 := by
  apply no_zero_right_of_tickSpin_bound χ ?_ hs hs_upper
  intro ε hε
  obtain ⟨C, hC⟩ := force_bound_of_correlationAt χ hε.le (h ε hε)
  refine ⟨C, fun n => ?_⟩
  rw [← coefficient_sum_eq_tickSpin]
  exact hC n

end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.character_square_ledger
#print axioms Benchmarks.Twisted.diagonal_le
#print axioms Benchmarks.Twisted.force_bound_of_correlationAt
#print axioms Benchmarks.Twisted.no_zero_right_of_correlation_bound

#print axioms Benchmarks.Twisted.correlation_eq_tickReading
