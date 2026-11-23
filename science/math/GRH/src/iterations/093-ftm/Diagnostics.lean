import Feedback

/-!
Two separate tests of the SAME birth-generated run. Neither proposition assumes
the other. The partition is fixed before observing the spins: consecutive blocks
of floor(sqrt N) ticks, with the last block truncated. An extra empty block is
harmless. See README.md for the native reading and the limitations of this route.

The conjectures are definitions, not axioms. The ledger and conditional reduction
below are algebraic cross-checks, not proofs of either conjecture or an N receipt.
-/

namespace N

open Finset

def blockWidth (n : ℕ) : ℕ := max 1 (Nat.sqrt n)
def blockCount (n : ℕ) : ℕ := n / blockWidth n + 1

noncomputable def blockForce (n j : ℕ) : ℤ :=
  walk (min n ((j + 1) * blockWidth n)) - walk (min n (j * blockWidth n))

noncomputable def blockEnergy (n : ℕ) : ℤ :=
  ∑ j ∈ range (blockCount n), blockForce n j ^ 2

/-- Each block interacts with the force accumulated BEFORE that block.
This is exactly the sum of B_i B_j over i < j, by telescoping. -/
noncomputable def blockAlignment (n : ℕ) : ℤ :=
  ∑ j ∈ range (blockCount n), walk (min n (j * blockWidth n)) * blockForce n j

/-- C1: square-root cancellation inside blocks, averaged over the blocks.
No alignment conjecture is a premise. -/
def BlockEnergyBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    (blockEnergy n : ℝ) ≤ C * (n : ℝ) ^ (1 + 2 * ε)

/-- C2: the residual block forces do not reinforce too much in aggregate.
No energy conjecture is a premise. This is a SIGNED upper bound. -/
def BlockAlignmentBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    (blockAlignment n : ℝ) ≤ C * (n : ℝ) ^ (1 + 2 * ε)

private theorem squared_increments (f : ℕ → ℤ) (m : ℕ) :
    f m ^ 2 - f 0 ^ 2 =
      (∑ j ∈ range m, (f (j + 1) - f j) ^ 2) +
        2 * ∑ j ∈ range m, f j * (f (j + 1) - f j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    nlinarith

theorem block_cover (n : ℕ) : n ≤ blockCount n * blockWidth n := by
  have hp : 0 < blockWidth n := by unfold blockWidth; omega
  have hm := Nat.mod_lt n hp
  have he := Nat.div_add_mod n (blockWidth n)
  unfold blockCount
  nlinarith

/-- Native derivation: sum the squared force update over the chosen blocks. -/
theorem block_ledger (n : ℕ) :
    walk n ^ 2 = blockEnergy n + 2 * blockAlignment n := by
  have h := squared_increments (fun j => walk (min n (j * blockWidth n))) (blockCount n)
  simpa only [Nat.min_eq_left (block_cover n), zero_mul, Nat.min_zero,
    walk, Icc_eq_empty_of_lt (by omega : 0 < 1), sum_empty, zero_pow (by omega : 2 ≠ 0),
    sub_zero, blockEnergy, blockAlignment, blockForce] using h

theorem blockEnergy_nonneg (n : ℕ) : 0 ≤ blockEnergy n :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Only the JOIN uses both conjectures. It gives the existing RH-strength
feedback target; it is not a proof of C1 or C2. -/
theorem feedbackBound_of_block_diagnostics
    (hE : BlockEnergyBound) (hX : BlockAlignmentBound) : FeedbackBound := by
  intro ε hε
  obtain ⟨CE, hCE, he⟩ := hE ε hε
  obtain ⟨CX, hCX, hx⟩ := hX ε hε
  refine ⟨CE / 2 + CX, by positivity, fun n hn => ?_⟩
  have hf : (walk n : ℝ) ^ 2 = (spinSquares n : ℝ) + 2 * (feedback n : ℝ) := by
    exact_mod_cast force_square_ledger n
  have hb : (walk n : ℝ) ^ 2 = (blockEnergy n : ℝ) + 2 * (blockAlignment n : ℝ) := by
    exact_mod_cast block_ledger n
  have hd : (0 : ℝ) ≤ spinSquares n := by exact_mod_cast spinSquares_nonneg n
  have he' := he n hn
  have hx' := hx n hn
  nlinarith

/-- Record the known implication, rather than claiming logical independence:
RH's force estimate implies C2, since block energy is nonnegative. -/
theorem blockAlignmentBound_of_forceBound (h : ForceBound) : BlockAlignmentBound := by
  intro ε hε
  obtain ⟨C, hC, hc⟩ := h ε hε
  refine ⟨C ^ 2 / 2, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hb : (walk n : ℝ) ^ 2 = (blockEnergy n : ℝ) + 2 * (blockAlignment n : ℝ) := by
    exact_mod_cast block_ledger n
  have he : (0 : ℝ) ≤ blockEnergy n := by exact_mod_cast blockEnergy_nonneg n
  have hh := pow_le_pow_left₀ (abs_nonneg (walk n : ℝ)) (hc n hn) 2
  rw [sq_abs, mul_pow] at hh
  have hp : (n : ℝ) ^ (1 + 2 * ε) = ((n : ℝ) ^ (1 / 2 + ε)) ^ 2 := by
    rw [pow_two, ← Real.rpow_add hn0]
    congr 1
    ring
  rw [hp]
  nlinarith

#print axioms block_ledger
#print axioms feedbackBound_of_block_diagnostics
#print axioms blockAlignmentBound_of_forceBound

end N
