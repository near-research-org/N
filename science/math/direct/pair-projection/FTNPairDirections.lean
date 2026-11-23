import FTNProjectionCoordinates

/-! The pair step of the original proof, with explicit separation between
turn amount, angular position, and projection. No new surface operation and
no interpretation of ordinary multiplication as origin composition. -/
namespace FTNNative
open scoped FTNSurfaceSyntax

/-- Projection is a reading of the direction, not the retained turn amount. -/
theorem epsilon_projection (a : ℝ) :
    (ε^(a·τ)).originProjection = Real.cos (N.τ * a) := by
  unfold Expression.originProjection Expression.position
  rw [epsilon_amount]
  change (N.ball 1 a).re = _
  unfold N.ball
  simp only [Nat.cast_one]
  have h : Complex.I * (N.τ : ℂ) * (a : ℂ) / (1 : ℂ) =
      ((N.τ * a : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- Every expression retains its own turn count independently of its base. -/
theorem expression_position_in_turns (e : Expression) :
    e.position = N.ball 1 e.turns := by
  unfold Expression.position Expression.epsilonAmount N.ball
  have hp : (e.base.period : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt e.base.period_pos)
  congr 1
  push_cast
  field_simp

/-- Comparing directions subtracts turns. This is not origin composition. -/
theorem pair_direction_projection (e f : Expression) :
    (e.position * (starRingEnd ℂ) f.position).re =
      (ε^((e.turns - f.turns)·τ)).originProjection := by
  rw [expression_position_in_turns, expression_position_in_turns,
    epsilon_projection]
  unfold N.ball
  simp only [Nat.cast_one, div_one]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have h : Complex.I * (N.τ : ℂ) * (e.turns : ℂ) +
      (starRingEnd ℂ) (Complex.I * (N.τ : ℂ) * (f.turns : ℂ)) =
      ((N.τ * (e.turns - f.turns) : ℝ) : ℂ) * Complex.I := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

/-- Arbitrary prime bases use their own coefficients, not two new clocks. -/
theorem prime_pair_direction (p q : PrimeBase) (a b : ℝ) :
    ((p^(a·τ)).position * (starRingEnd ℂ) (q^(b·τ)).position).re =
      (ε^((a-b)·τ)).originProjection :=
  pair_direction_projection _ _

/-- The same comparison on the shared epsilon trajectory. -/
theorem shared_prime_pair_direction (p q : PrimeBase) (t : ℝ) :
    (((ε^(t·τ)).atPrime p).position *
      (starRingEnd ℂ) ((ε^(t·τ)).atPrime q).position).re =
      (ε^((t / (p.val : ℝ) - t / (q.val : ℝ))·τ)).originProjection := by
  rw [prime_at_shared_time, prime_at_shared_time]
  exact prime_pair_direction p q _ _

/-- The recovered pair projection uses the difference of turn fractions. -/
theorem original_pair_is_relative_projection (n a m b : ℕ) :
    (N.ball n a * (starRingEnd ℂ) (N.ball m b)).re =
      (ε^((((a : ℝ) / n) - ((b : ℝ) / m))·τ)).originProjection := by
  rw [N.ball_mul_conj, epsilon_projection]

/-- Full pair quantity, without introducing multiplication of FTN expressions. -/
theorem pairProjection_eq_relative_projections (t : ℕ) :
    N.pairProjection t =
      ∑ p ∈ N.arrows t, ∑ q ∈ N.arrows t,
        (ε^((((p.2 : ℝ) / p.1) - ((q.2 : ℝ) / q.1))·τ)).originProjection := by
  simp only [N.pairProjection, epsilon_projection]

/-- Distinguishes two readings of exactly the same displayed expression. -/
theorem zero_turn_readings :
    (ε^(0·τ)).epsilonAmount = 0 ∧ (ε^(0·τ)).originProjection = 1 := by
  simp [epsilon_amount, epsilon_projection]

theorem half_turn_projection : (ε^((1/2)·τ)).originProjection = -1 := by
  rw [epsilon_projection]
  have h : N.τ * (1 / 2 : ℝ) = Real.pi := by unfold N.τ; ring
  rw [h, Real.cos_pi]

theorem quarter_turn_projection : (ε^((1/4)·τ)).originProjection = 0 := by
  rw [epsilon_projection]
  have h : N.τ * (1 / 4 : ℝ) = Real.pi / 2 := by unfold N.τ; ring
  rw [h, Real.cos_pi_div_two]

end FTNNative
#print axioms FTNNative.original_pair_is_relative_projection
#print axioms FTNNative.pairProjection_eq_relative_projections
#print axioms FTNNative.zero_turn_readings
#print axioms FTNNative.half_turn_projection
#print axioms FTNNative.quarter_turn_projection

#print axioms FTNNative.prime_pair_direction
#print axioms FTNNative.shared_prime_pair_direction
