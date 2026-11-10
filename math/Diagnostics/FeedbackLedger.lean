import FTN

/- Ported from math/GRH/src/iterations/093-ftm/Feedback.lean.
Only the import, scope notes and axiom audit changed. -/

/-!
# The exact feedback ledger and the force-bound target

Write sₙ = spin n and Fₙ = walk n. The rule says Fₙ₊₁ = Fₙ + sₙ₊₁.
Its signed feedback is Fₙ sₙ₊₁: positive when the next spin reinforces the
existing force, negative when it opposes it. No independence is assumed.

The exact identity F_N² = ∑ sₙ² + 2 ∑ Fₙ₋₁ sₙ isolates the missing estimate.
This file is a reduction toolbox, not a list of independent conjectures.
The historical block diagnostics remain in the GRH iteration tree. The diagonal is at most N. `FeedbackBound` asks for a bound on the remaining
signed sum. It is a conjecture (a Prop), not a new rule or an axiom.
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

/-- A fixed exponent's feedback estimate, on the actual birth-generated run. -/
def FeedbackAt (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    (feedback n : ℝ) ≤ C * (n : ℝ) ^ (1 + 2 * ε)

def ForceAt (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |(walk n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε)

/-- The full conjecture. Both signs of feedback must be retained. -/
def FeedbackBound : Prop := ∀ ε : ℝ, 0 < ε → FeedbackAt ε

def ForceBound : Prop := ∀ ε : ℝ, 0 < ε → ForceAt ε

theorem forceAt_of_feedbackAt {ε : ℝ} (hε : 0 ≤ ε) (h : FeedbackAt ε) : ForceAt ε := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C + 1, by linarith, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have he : (walk n : ℝ) ^ 2 = (spinSquares n : ℝ) + 2 * (feedback n : ℝ) := by
    exact_mod_cast force_square_ledger n
  have hd : (spinSquares n : ℝ) ≤ n := by exact_mod_cast spinSquares_le n
  have hp : (n : ℝ) ≤ (n : ℝ) ^ (1 + 2 * ε) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hn1 (show (1 : ℝ) ≤ 1 + 2 * ε by linarith)
  have hs : (n : ℝ) ^ (1 + 2 * ε) = ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    rw [pow_two, ← Real.rpow_add hn0]
    congr 1
    ring
  have hbound := hf n hn
  rw [hs] at hp hbound
  have hy : 0 ≤ (n : ℝ) ^ (1 / 2 + ε) := Real.rpow_nonneg hn0.le _
  have hi : (walk n : ℝ) ^ 2 ≤ (1 + 2 * C) * ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    nlinarith
  have hc : 1 + 2 * C ≤ (C + 1) ^ 2 := by nlinarith [sq_nonneg C]
  have hsquare : (walk n : ℝ) ^ 2 ≤ ((C + 1) * (n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    calc
      _ ≤ (1 + 2 * C) * ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := hi
      _ ≤ (C + 1) ^ 2 * ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 :=
        mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by ring
  exact abs_le_of_sq_le_sq hsquare (mul_nonneg (by linarith) hy)

theorem feedbackAt_of_forceAt {ε : ℝ} (h : ForceAt ε) : FeedbackAt ε := by
  obtain ⟨C, hC, hf⟩ := h
  refine ⟨C ^ 2 / 2, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (walk n : ℝ) ^ 2 = (spinSquares n : ℝ) + 2 * (feedback n : ℝ) := by
    exact_mod_cast force_square_ledger n
  have hd : (0 : ℝ) ≤ spinSquares n := by exact_mod_cast spinSquares_nonneg n
  have hb := pow_le_pow_left₀ (abs_nonneg (walk n : ℝ)) (hf n hn) 2
  rw [sq_abs, mul_pow] at hb
  have hs : (n : ℝ) ^ (1 + 2 * ε) = ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    rw [pow_two, ← Real.rpow_add hn0]
    congr 1
    ring
  rw [hs]
  nlinarith

theorem feedbackAt_iff_forceAt {ε : ℝ} (hε : 0 ≤ ε) : FeedbackAt ε ↔ ForceAt ε :=
  ⟨forceAt_of_feedbackAt hε, feedbackAt_of_forceAt⟩

theorem forceBound_of_feedbackBound (h : FeedbackBound) : ForceBound :=
  fun ε hε => forceAt_of_feedbackAt hε.le (h ε hε)

theorem feedbackBound_of_forceBound (h : ForceBound) : FeedbackBound :=
  fun ε hε => feedbackAt_of_forceAt (h ε hε)

theorem feedbackBound_iff_forceBound : FeedbackBound ↔ ForceBound :=
  ⟨forceBound_of_feedbackBound, feedbackBound_of_forceBound⟩

theorem abs_walk_le (n : ℕ) : |walk n| ≤ (n : ℤ) := by
  calc
    |walk n| ≤ ∑ k ∈ Icc 1 n, |spin k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Icc 1 n, (1 : ℤ) := by
      apply sum_le_sum
      intro k hk
      rw [spin_eq_moebius k (mem_Icc.mp hk).1]
      exact ArithmeticFunction.abs_moebius_le_one
    _ = n := by simp

/-- Baseline supplied by the rule alone: force at most N, feedback O(N²). -/
theorem feedbackAt_half : FeedbackAt (1 / 2) := by
  apply feedbackAt_of_forceAt
  refine ⟨1, by norm_num, fun n _ => ?_⟩
  have h : |(walk n : ℝ)| ≤ n := by exact_mod_cast abs_walk_le n
  convert h using 1 <;> norm_num

theorem feedbackAt_mono {ε η : ℝ} (hεη : ε ≤ η) (h : FeedbackAt ε) : FeedbackAt η := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun n hn => ?_⟩
  exact (hbound n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)) hC)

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
#print axioms feedbackBound_iff_forceBound
#print axioms feedbackAt_half
#print axioms tally_bornBy_eq_walk
#print axioms birth_square_defect
#print axioms positive_feedback_at_five
#print axioms force_square_outgrows_diagonal

end N

#print axioms N.force_square_ledger
#print axioms N.feedbackBound_iff_forceBound
#print axioms N.feedbackAt_half
#print axioms N.positive_feedback_at_five
