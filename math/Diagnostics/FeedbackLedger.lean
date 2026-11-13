import FTN
import BoundariesTranspiled

/- Ported from math/GRH/src/iterations/093-ftm/Feedback.lean.
Only the import, scope notes and axiom audit changed. -/

/-!
# The exact feedback ledger

Write sₙ = spin n and Fₙ = walk n. The rule says Fₙ₊₁ = Fₙ + sₙ₊₁.
Its signed feedback is Fₙ sₙ₊₁: positive when the next spin reinforces the
existing force, negative when it opposes it. No independence is assumed.

The exact identity F_N² = ∑ sₙ² + 2 ∑ Fₙ₋₁ sₙ isolates the missing estimate.
This file contains proved identities and counterexamples only. The diagonal is
at most N; the remaining signed estimate appears directly as an unresolved
goal in the original unconditional RH/GRH proof attempts.
-/

namespace N

open Finset

noncomputable def feedback (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, walk (k - 1) * spin k

noncomputable def spinSquares (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, spin k ^ 2

/-- The next-frame rule, read as a force update. -/
theorem walk_succ (n : ℕ) : walk (n + 1) = walk n + spin (n + 1) := by
  unfold walk
  rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- Exactly the term whose accumulated effect must be controlled. -/
theorem force_square_step (n : ℕ) :
    walk (n + 1) ^ 2 - walk n ^ 2 = spin (n + 1) ^ 2 + 2 * walk n * spin (n + 1) := by
  rw [walk_succ]
  ring

/-- Telescoping the rule exposes the diagonal and the signed feedback. -/
theorem force_square_ledger (n : ℕ) : walk n ^ 2 = spinSquares n + 2 * feedback n := by
  induction n with
  | zero => simp [walk, spinSquares, feedback]
  | succ n ih =>
    rw [walk_succ]
    have hf : feedback (n + 1) = feedback n + walk n * spin (n + 1) := by
      unfold feedback
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      simp
    have hd : spinSquares (n + 1) = spinSquares n + spin (n + 1) ^ 2 := by
      unfold spinSquares
      rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [hf, hd]
    nlinarith

theorem spinSquares_nonneg (n : ℕ) : 0 ≤ spinSquares n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem spinSquares_le (n : ℕ) : spinSquares n ≤ (n : ℤ) := by
  calc
    spinSquares n ≤ ∑ k ∈ Icc 1 n, (1 : ℤ) := by
      apply sum_le_sum
      intro k hk
      rw [spin_eq_moebius k (mem_Icc.mp hk).1]
      have h := abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := k))
      nlinarith [h.1, h.2]
    _ = n := by simp

theorem abs_walk_le (n : ℕ) : |walk n| ≤ (n : ℤ) := by
  calc
    |walk n| ≤ ∑ k ∈ Icc 1 n, |spin k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Icc 1 n, (1 : ℤ) := by
      apply sum_le_sum
      intro k hk
      rw [spin_eq_moebius k (mem_Icc.mp hk).1]
      exact ArithmeticFunction.abs_moebius_le_one
    _ = n := by simp

/-- The fixed-reach birth insertion process ends at the same force as the tick run. -/
theorem tally_bornBy_eq_walk (n : ℕ) : tally (bornBy n) n = walk n := by
  unfold tally walk
  apply sum_congr rfl
  intro k hk
  have hk1 := (mem_Icc.mp hk).1
  have hkn := (mem_Icc.mp hk).2
  have hk0 : k ≠ 0 := by omega
  have subk : k.primeFactors ⊆ bornBy k := by
    intro p hp
    obtain ⟨hpp, hpk, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_bornBy.mpr ⟨Nat.le_of_dvd (by omega) hpk, hpp⟩
  have subn : k.primeFactors ⊆ bornBy n := by
    intro p hp
    obtain ⟨hpk, hpp⟩ := mem_bornBy.mp (subk hp)
    exact mem_bornBy.mpr ⟨hpk.trans hkn, hpp⟩
  rw [spin_eq_classArrow,
    classArrow_eq_prod_primeFactors (fun _ hp => (mem_bornBy.mp hp).2) hk0 subn,
    classArrow_eq_prod_primeFactors (fun _ hp => (mem_bornBy.mp hp).2) hk0 subk]

/-- At a fixed reach, insert one birth. These are the mixed terms an induction
over births must control; the uncorrected force square is not monotone. -/
theorem birth_square_defect {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) (n : ℕ) :
    tally (insert p S) n ^ 2 - tally S n ^ 2 =
      4 * tally S (n / p) ^ 2 + tally S (n / p ^ 2) ^ 2
      - 4 * tally S n * tally S (n / p)
      + 2 * tally S n * tally S (n / p ^ 2)
      - 4 * tally S (n / p) * tally S (n / p ^ 2) := by
  rw [birth_update hS hp hpS]
  ring

private theorem moebius_four : ArithmeticFunction.moebius 4 = 0 := by
  have h := ArithmeticFunction.moebius_apply_prime_pow (p := 2) (k := 2) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private theorem walk_four : walk 4 = -1 := by
  rw [walk_eq_moebius]
  have h2 := ArithmeticFunction.moebius_apply_prime (p := 2) (by norm_num)
  have h3 := ArithmeticFunction.moebius_apply_prime (p := 3) (by norm_num)
  norm_num [Finset.sum_Icc_succ_top, h2, h3, moebius_four]

private theorem spin_five : spin 5 = -1 := by
  rw [spin_eq_moebius 5 (by norm_num)]
  exact ArithmeticFunction.moebius_apply_prime (by norm_num)

/-- A reached state with positive feedback: per-tick opposition is false. -/
theorem positive_feedback_at_five : walk 4 * spin 5 = 1 := by
  rw [walk_four, spin_five]
  norm_num

/-- A reached state defeats the stronger local square bound.
The desired estimate must control accumulated feedback, not delete it at each tick. -/
theorem force_square_outgrows_diagonal : walk 5 ^ 2 > walk 4 ^ 2 + spin 5 ^ 2 := by
  have h := walk_succ 4
  norm_num [walk_four, spin_five] at h
  rw [h, walk_four, spin_five]
  norm_num

#print axioms force_square_step
#print axioms force_square_ledger
#print axioms spinSquares_le
#print axioms tally_bornBy_eq_walk
#print axioms birth_square_defect
#print axioms positive_feedback_at_five
#print axioms force_square_outgrows_diagonal

/-- Connection to transpiled binary N3D boundary step identity (`Boundaries.ftn_run_1`). -/
theorem boundaries_step_identity :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1] :=
  Boundaries.ftn_run_1

/-- Connection to transpiled binary N3D opposite step cancellation (`Boundaries.ftn_run_2`). -/
theorem boundaries_step_cancellation :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 1, FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax1 1 1] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax2 FTN.Axis3D.ax0 1 1, FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax2 1 1] :=
  Boundaries.ftn_run_2

/-- Connection to transpiled binary N3D transverse phase neutrality (`Boundaries.ftn_run_5`). -/
theorem boundaries_phase_neutrality (s_2 s_3 s_1 : FTN.ForwardAmount)
    (h : FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax1 s_2.val s_3.val] =
         FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax1 s_3.val s_2.val]) :
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 s_1.val 1,
                     FTN.Step3D.mk FTN.Axis3D.ax0 FTN.Axis3D.ax1 s_2.val s_3.val,
                     FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax0 s_2.val s_3.val] =
    FTN.evalChain3D [FTN.Step3D.mk FTN.Axis3D.ax1 FTN.Axis3D.ax2 1 s_1.val] :=
  Boundaries.ftn_run_5 s_2 s_3 s_1 h

#print axioms boundaries_step_identity
#print axioms boundaries_step_cancellation
#print axioms boundaries_phase_neutrality

end N

#print axioms N.force_square_ledger
#print axioms N.positive_feedback_at_five
#print axioms N.boundaries_step_identity
#print axioms N.boundaries_step_cancellation
#print axioms N.boundaries_phase_neutrality
