import FTNBirthSource
import FTNContinuousProjection

/-! Checks prompted by the rejected four-letter presentation. These results
separate exact discrete readings from a candidate continuous projection
integral. No new FTN syntax or integration law is adopted. -/
namespace FTNBirthPresentationAudit
open FTNNative FTNBirthSource
open scoped FTNSurfaceSyntax

theorem example_before : N.tally {2} 10 = 2 := by decide
theorem example_first_read : N.tally {2} 3 = 1 := by decide
theorem example_second_read : N.tally {2} 1 = 1 := by decide
theorem example_after : N.tally {2, 3} 10 = 1 := by decide

theorem spin_three_whole_turns :
    Nat.floor (3^(((10 : ℝ)/3)·τ)).turns = 3 := by
  change Nat.floor ((10 : ℝ)/3) = 3
  norm_num

theorem spin_three_second_read :
    Nat.floor (3^(((3 : ℝ)/3)·τ)).turns = 1 := by
  change Nat.floor ((3 : ℝ)/3) = 1
  norm_num

/-- At ten epsilon turns, spin 2 has completed five full turns. The direct
continuous fixed-origin projection cancels, while its discrete local-arrow
tally is two. These are different quantities, despite sharing an endpoint. -/
theorem direct_projection_zero :
    (fixedOriginAccumulation ⟨2, Nat.prime_two⟩ 5).epsilonAmount = 0 := by
  rw [fixedOriginAccumulation_amount]
  have hs : Real.sin (N.τ * (5 : ℝ)) = 0 := by
    rw [show N.τ * (5 : ℝ) = (10 : ℕ) * Real.pi by unfold N.τ; ring]
    exact Real.sin_nat_mul_pi 10
  rw [hs, mul_zero]

theorem tally_not_direct_projection :
    ¬ DistanceEq (birthDistance {2} 10)
      (fixedOriginAccumulation ⟨2, Nat.prime_two⟩ 5) := by
  rw [DistanceEq, direct_projection_zero]
  simp only [birthDistance, epsilon_amount, example_before]
  norm_num

/-- The displayed power identifies the spin and its retained turn amount.
This reading counts completed turns in THAT base. It returns an integer
tally, not an asserted integral-distance expression. -/
noncomputable def tallyAtWholeTurns (spins : Finset ℕ) (location : Expression) : ℤ :=
  N.tally spins ⌊location.turns⌋₊

/-- All three read locations are explicit. Only the outer source set changes
at the birth; the earlier reads keep the old source set. This is a backend
arithmetic identity, not approval of a subtraction glyph in FTN. -/
theorem birth_step_at_locations {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    (p : PrimeBase) (hnew : p.val ∉ S) (n : ℕ) :
    tallyAtWholeTurns (insert p.val S) (ε^((n : ℝ)·τ)) =
      tallyAtWholeTurns S (ε^((n : ℝ)·τ)) -
      2 * tallyAtWholeTurns S (p^(((n : ℝ)/p)·τ)) +
      tallyAtWholeTurns S (p^((((n : ℝ)/p)/p)·τ)) := by
  change N.tally (insert p.val S) ⌊(n : ℝ)⌋₊ =
    N.tally S ⌊(n : ℝ)⌋₊ - 2 * N.tally S ⌊(n : ℝ)/(p.val : ℝ)⌋₊ +
      N.tally S ⌊((n : ℝ)/(p.val : ℝ))/(p.val : ℝ)⌋₊
  simp only [Nat.floor_div_natCast, Nat.floor_natCast,
    Nat.div_div_eq_div_mul, ← pow_two]
  exact N.birth_update hS p.property hnew n

/-- Normalization preserves distance, but own completed-turn counts differ.
This prevents using distance equality to substitute one read location for
another when the declared reading asks for the displayed base's whole turns. -/
theorem same_distance_different_tallies :
    DistanceEq (ε^(10·τ)) (3^(((10 : ℝ)/3)·τ)) ∧
    tallyAtWholeTurns {2} (ε^(10·τ)) = 2 ∧
    tallyAtWholeTurns {2} (3^(((10 : ℝ)/3)·τ)) = 1 := by
  constructor
  · exact (FTNSurfaceChecks.variable_shared_time ⟨3, by decide⟩ (10 : ℝ)).symm
  · constructor
    · change N.tally {2} ⌊(10 : ℝ)⌋₊ = 2
      norm_num only [Nat.floor_natCast]
      exact example_before
    · change N.tally {2} ⌊(10 : ℝ)/3⌋₊ = 1
      norm_num only [show Nat.floor ((10 : ℝ)/3) = 3 by norm_num]
      exact example_first_read

end FTNBirthPresentationAudit
#print axioms FTNBirthPresentationAudit.example_after
#print axioms FTNBirthPresentationAudit.tally_not_direct_projection

#print axioms FTNBirthPresentationAudit.birth_step_at_locations
#print axioms FTNBirthPresentationAudit.same_distance_different_tallies
