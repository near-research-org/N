import FTN

/-! The old suite's locking ODE is not the evolution of the literal FTN
clock phases. This tests the existing phase reading, not every possible
emergent interpretation of FTN. No subsystem simulation is used. -/
namespace Physics.PhaseLocking

/-- Difference of the unwrapped angular phases of FTN periods two and three. -/
noncomputable def phaseDifference (t : ℝ) : ℝ := N.τ*t/2 - N.τ*t/3

theorem phaseDifference_eq (t : ℝ) : phaseDifference t = (Real.pi/3)*t := by
  dsimp [phaseDifference, N.τ]
  ring

theorem phaseDifference_deriv (t : ℝ) : deriv phaseDifference t = Real.pi/3 := by
  have h : phaseDifference = fun t : ℝ => (Real.pi/3)*t := funext phaseDifference_eq
  rw [h]
  simp

/-- force_integral.py and Force.locks_iff use dφ/dt = D - 2K sin φ.
For K ≠ 0 that is incompatible with the unmodified angular clock reading,
whose relative rate remains the fixed detuning π/3. Both clocks have already been born on the tested interval. -/
theorem literal_clocks_do_not_obey_adler (K : ℝ) (hK : K ≠ 0) :
    ¬ ∀ t : ℝ, 3 ≤ t → deriv phaseDifference t =
      Real.pi/3 - 2*K*Real.sin (phaseDifference t) := by
  intro h
  have hh := h (9/2) (by norm_num)
  rw [phaseDifference_deriv, phaseDifference_eq] at hh
  have he : (Real.pi/3) * (9/2) = Real.pi/2 + Real.pi := by ring
  rw [he, Real.sin_add_pi, Real.sin_pi_div_two] at hh
  apply hK
  linarith

end Physics.PhaseLocking
#print axioms Physics.PhaseLocking.phaseDifference_deriv
#print axioms Physics.PhaseLocking.literal_clocks_do_not_obey_adler
