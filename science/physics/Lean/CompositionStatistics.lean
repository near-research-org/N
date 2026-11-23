import FTN

/-!
Audit of `physics/ToE/src/suite/compose.py`, part (2). The Python code sums
small rotation vectors `eps * axis`; it does not multiply the corresponding
quaternions in this part of the test. The resulting norm is a first-order
rotation-vector statistic. No uniform approximation theorem for long products
is asserted here.

This file proves its exact vector-sum ledger in any real inner product space
(including R3) and the exact finite-ensemble mean-square ledger. A root-n RMS
requires cancellation of the displayed cross term. Gaussian sampling in the
old script does not establish that cancellation for FTN's actual history.
The script prints mean norm, which must also be distinguished from RMS norm.
-/

namespace Physics.CompositionStatistics

open Finset
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def total (v : ℕ → V) (n : ℕ) : V := ∑ k ∈ range n, v k

noncomputable def diagonal (v : ℕ → V) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, ‖v k‖ ^ 2

noncomputable def cross (v : ℕ → V) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, ⟪total v k, v k⟫_ℝ

/-- Exact relation for the full accumulated vector; no randomness is used. -/
theorem square_ledger (v : ℕ → V) (n : ℕ) :
    ‖total v n‖ ^ 2 = diagonal v n + 2 * cross v n := by
  induction n with
  | zero => simp [total, diagonal, cross]
  | succ n ih =>
    simp only [total, sum_range_succ] at *
    rw [norm_add_sq_real, ih]
    simp only [diagonal, cross, total, sum_range_succ]
    ring

theorem diagonal_of_equal_steps (v : ℕ → V) (eps : ℝ) (n : ℕ)
    (h : ∀ k < n, ‖v k‖ ^ 2 = eps ^ 2) : diagonal v n = (n : ℝ) * eps ^ 2 := by
  unfold diagonal
  calc
    ∑ k ∈ range n, ‖v k‖ ^ 2 = ∑ _k ∈ range n, eps ^ 2 :=
      sum_congr rfl (fun k hk => h k (mem_range.mp hk))
    _ = (n : ℝ) * eps ^ 2 := by simp

variable {T : Type*} [Fintype T]

noncomputable def mean (f : T → ℝ) : ℝ :=
  (∑ t, f t) / (Fintype.card T : ℝ)

/-- Exact finite-ensemble identity. It remains true when the ensemble happens
to have nonzero cross correlation; that term is not silently dropped. -/
theorem mean_square_ledger (v : T → ℕ → V) (n : ℕ) :
    mean (fun t => ‖total (v t) n‖ ^ 2) =
      mean (fun t => diagonal (v t) n) + 2 * mean (fun t => cross (v t) n) := by
  simp only [square_ledger, mean, sum_add_distrib, ← mul_sum]
  ring

/-- The usual root-n mean-square scaling follows once the cross correlations
cancel. This hypothesis must be justified for the intended ensemble/history. -/
theorem mean_square_of_zero_cross [Nonempty T] (v : T → ℕ → V)
    (eps : ℝ) (n : ℕ) (hsteps : ∀ t k, k < n → ‖v t k‖ ^ 2 = eps ^ 2)
    (hcross : mean (fun t => cross (v t) n) = 0) :
    mean (fun t => ‖total (v t) n‖ ^ 2) = (n : ℝ) * eps ^ 2 := by
  rw [mean_square_ledger, hcross]
  simp only [mul_zero, add_zero]
  have hdiag : (fun t => diagonal (v t) n) = fun _t => (n : ℝ) * eps ^ 2 := by
    funext t
    exact diagonal_of_equal_steps (v t) eps n (hsteps t)
  rw [hdiag]
  simp [mean, Fintype.card_ne_zero, mul_div_cancel_left₀]

/-- Equal step lengths permit coherent quadratic accumulation. This is an
explicit vector counterexample to deducing root-n scaling from lengths alone. -/
theorem aligned_square (u : V) (hu : ‖u‖ = 1) (eps : ℝ) (n : ℕ) :
    ‖total (fun _ => eps • u) n‖ ^ 2 = (n : ℝ) ^ 2 * eps ^ 2 := by
  simp [total, RCLike.norm_nsmul (K := ℝ), norm_smul, hu, mul_pow]

end Physics.CompositionStatistics

#print axioms Physics.CompositionStatistics.square_ledger
#print axioms Physics.CompositionStatistics.diagonal_of_equal_steps
#print axioms Physics.CompositionStatistics.mean_square_ledger
#print axioms Physics.CompositionStatistics.mean_square_of_zero_cross
#print axioms Physics.CompositionStatistics.aligned_square
