import FTNCalculus

/-!
Calculus of the continuous FTN spins. These statements distinguish integrating
position from integrating speed. FTN.lean and its definition of ball are unchanged.
-/
namespace N
open MeasureTheory

/-- Derivative with respect to the one shared time parameter. -/
theorem hasDerivAt_continuous_spin (p : ℕ) (t : ℝ) :
    HasDerivAt (spin' p) (spin' p t * (Complex.I * τ / p)) t := by
  have h := ((((hasDerivAt_id (t : ℂ)).const_mul (Complex.I * τ)).div_const
    (p : ℂ)).cexp).comp_ofReal
  simpa [spin', ball] using! h

/-- The speed of ε's rotating position is τ. -/
theorem epsilon_spin_speed (t : ℝ) : ‖deriv (spin' 1) t‖ = τ := by
  rw [(hasDerivAt_continuous_spin 1 t).deriv, norm_mul]
  simp only [spin', norm_ball, Nat.cast_one, div_one, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_pos (by unfold τ; positivity)

/-- Integrating ε's speed gives its accumulated angular distance. -/
theorem epsilon_spin_distance {t : ℝ} (ht : 0 ≤ t) :
    integral (fun x => ‖deriv (spin' 1) x‖) t = t * τ := by
  simp_rw [epsilon_spin_speed]
  exact integral_spin ht

/-- Integrating ε's rotating position over a complete turn instead gives zero. -/
theorem integral_epsilon_position_one :
    (∫ x : ℝ in (0 : ℝ)..1, spin' 1 x) = 0 := by
  have hc : Complex.I * (τ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (by exact_mod_cast (show τ ≠ 0 by unfold τ; positivity))
  have hend : Complex.exp (Complex.I * (τ : ℂ)) = 1 := by
    have h := (ball_eq_one_iff (by norm_num : 0 < (1 : ℕ)) (1 : ℝ)).mpr
      ⟨1, by norm_num⟩
    simpa [ball] using h
  simp only [spin', ball, Nat.cast_one, div_one]
  rw [integral_exp_mul_complex hc]
  simp [hend]

/-- Thus the position integral is not the accumulated angular distance. -/
theorem epsilon_position_integral_ne_distance :
    (∫ x : ℝ in (0 : ℝ)..1, spin' 1 x) ≠
      ((integral (fun x => ‖deriv (spin' 1) x‖) 1 : ℝ) : ℂ) := by
  rw [integral_epsilon_position_one, epsilon_spin_distance (by norm_num), one_mul]
  exact Ne.symm (by exact_mod_cast (show τ ≠ 0 by unfold τ; positivity))

end N
#print axioms N.hasDerivAt_continuous_spin
#print axioms N.epsilon_spin_distance
#print axioms N.epsilon_position_integral_ne_distance
