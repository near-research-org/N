import FTN
import MultiCalculus

namespace N

/-- Meeting at the origin is the simultaneous Home condition in the unchanged theory. -/
theorem origin_meeting_iff {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ) :
    (Home p (n : ℝ) ∧ Home q (n : ℝ)) ↔ Nat.lcm p q ∣ n := by
  rw [home_iff hp n, home_iff hq n, Nat.lcm_dvd_iff]

/-- Two opposite-to-origin positions can multiply to the origin without meeting there. -/
theorem position_product_is_not_origin_meeting :
    ball 2 1 * ball 2 1 = 1 ∧ ¬ (Home 2 1 ∧ Home 2 1) := by
  have hb : ball 2 1 = -1 := by
    have heq : ball 2 1 = ball 1 (1 / 2) := by
      unfold ball
      congr 1
      push_cast
      ring
    rw [heq, half_turn]
  constructor
  · rw [hb]; norm_num
  · have hh : ¬ Home 2 (1 : ℝ) := by
      have h := home_iff (by norm_num : 0 < (2 : ℕ)) (1 : ℕ)
      norm_num at h
      exact h
    exact fun h => hh h.1

/-- The phase of ε after a complete turn is the same as its initial phase. -/
theorem clock_position_zero_eq_one : ball 1 0 = ball 1 1 := by
  have h1 : ball 1 (1 : ℝ) = 1 := by
    have h := (home_iff (by norm_num : 0 < (1 : ℕ)) (1 : ℕ)).mpr (by norm_num)
    simpa only [Home, Nat.cast_one] using h
  rw [h1]
  simp [ball]

/-- An instantaneous clock position alone cannot encode accumulated angular distance.
This does not apply to syntax that separately retains its unwrapped time coefficient. -/
theorem no_distance_from_clock_position :
    ¬ ∃ distance : ℂ → ℝ, ∀ t : ℝ, 0 ≤ t → distance (ball 1 t) = t * τ := by
  rintro ⟨distance, h⟩
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  rw [← clock_position_zero_eq_one] at h1
  have hτ : 0 < τ := by unfold τ; positivity
  norm_num at h0 h1
  linarith

/-- Historical complex-phase identity at a shared time. This is not the
confirmed retained-distance normalization `p^(t·τ) = ε^((p t)·τ)`.
It does not decode other spins from an instantaneous position alone. -/
theorem prime_position_from_epsilon_coefficient (p : ℕ) (t : ℝ) :
    (spin' p t) = (ε : ℂ) ^ (Complex.I * τ * (t / p : ℝ)) := by
  rw [spin', ball_eq_eps]
  congr 1
  push_cast
  ring

/-- The source used in the auxiliary PDE is a derived observation, not a prime spin.
Its value on the interval beginning at 3 comes from the observation at 4; prime 2
is at the origin both there and at the existing rule's rescaled argument. -/
theorem pde_source_three_eq_zero : spinAt 3 = 0 := by
  have hs : spin 4 = 0 := by
    unfold spin
    refine Finset.prod_eq_zero (i := 2) ?_ ?_
    · exact mem_births.mpr ⟨by decide, Nat.prime_two⟩
    · have h4 : Home 2 (4 : ℝ) :=
        (home_iff (by norm_num : 0 < (2 : ℕ)) 4).mpr (by decide)
      have h2 : Home 2 ((4 : ℝ) / 2) := by
        norm_num
        exact (home_iff (by norm_num : 0 < (2 : ℕ)) 2).mpr (by decide)
      simp only [arrow, Nat.cast_ofNat, h4, h2, ite_true]
  norm_num [spinAt, hs]

/-- No choice of prime base can turn this PDE source into an individual position.
The stronger statement holds for every natural base, so no primality premise is needed. -/
theorem pde_source_ne_prime_position (p : ℕ) :
    (spinAt 3 : ℂ) ≠ spin' p (3 : ℝ) := by
  rw [pde_source_three_eq_zero]
  simpa [spin', ball] using (Complex.exp_ne_zero
    (Complex.I * τ * (3 : ℂ) / p)).symm

/-- The ordinary product in Claude's PDE cannot be identified with an ordinary
product of two prime positions by renaming the arguments. This checks the existing
PDE's multiplication; it makes no claim that multiplication is FTN composition. -/
theorem pde_source_product_ne_prime_position_product (p q : ℕ) :
    ((spinAt 3 : ℂ) * (spinAt 3 : ℂ)) ≠
      (spin' p (3 : ℝ)) * (spin' q (3 : ℝ)) := by
  rw [pde_source_three_eq_zero]
  simp only [Complex.ofReal_zero, zero_mul, ne_eq]
  exact Ne.symm (mul_ne_zero
    (Complex.exp_ne_zero (Complex.I * τ * (3 : ℂ) / p))
    (Complex.exp_ne_zero (Complex.I * τ * (3 : ℂ) / q)))

end N
#print axioms N.origin_meeting_iff
#print axioms N.position_product_is_not_origin_meeting
#print axioms N.no_distance_from_clock_position
#print axioms N.prime_position_from_epsilon_coefficient
#print axioms N.pde_source_three_eq_zero
#print axioms N.pde_source_ne_prime_position
#print axioms N.pde_source_product_ne_prime_position_product
