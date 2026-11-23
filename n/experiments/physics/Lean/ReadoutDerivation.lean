import ClockReadout

/-!
Derivations from the current FTN circle and the exact two-channel Parseval
identity already used by n/experiments/legacy-checker/N's energy.n. No proposed measurement law is
assumed and no FTN rule is changed.

The derived cos-squared quantity is an ENERGY FRACTION. Equality of physical
outcome frequencies to this fraction is a distinct, currently missing claim.
-/
namespace Physics.ReadoutDerivation

/-- The two old Fourier readings a+b and a-b obey this exact energy identity. -/
theorem two_channel_parseval (a b : ℂ) :
    ‖a+b‖^2 + ‖a-b‖^2 = 2*‖a‖^2 + 2*‖b‖^2 := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

noncomputable def plusEnergy (z : ℂ) : ℝ := ‖1+z‖^2
noncomputable def minusEnergy (z : ℂ) : ℝ := ‖1-z‖^2
noncomputable def energyFraction (z : ℂ) : ℝ :=
  plusEnergy z / (plusEnergy z + minusEnergy z)

theorem energy_total (z : ℂ) :
    plusEnergy z + minusEnergy z = 2*(1+‖z‖^2) := by
  have h := two_channel_parseval 1 z
  simpa [plusEnergy, minusEnergy, mul_add] using h

theorem plus_energy (z : ℂ) : plusEnergy z = 1 + 2*z.re + ‖z‖^2 := by
  simp [plusEnergy, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Conservation plus the actual channel definition determines its fraction. -/
theorem energy_fraction_unit (z : ℂ) (hz : ‖z‖ = 1) :
    energyFraction z = (1+z.re)/2 := by
  unfold energyFraction
  rw [energy_total, plus_energy, hz]
  norm_num
  ring

/-- A genuine current-FTN consequence, not an assumed Born probability law. -/
theorem clock_energy_fraction (t : ℝ) :
    energyFraction (N.ball 1 t) = Real.cos (Real.pi*t)^2 := by
  rw [energy_fraction_unit _ (N.norm_ball _ _)]
  exact Physics.ClockReadout.chance_half_angle t

/-- Multiplication by the existing clock increment is the phase evolution. -/
noncomputable def turn (p : ℕ) (u : ℝ) (z : ℂ) : ℂ := z * N.ball p u

/-- The proposed convex expression here is only a mathematical amplitude
combination. No identification with a physical mixed preparation is assumed. -/
noncomputable def amplitudeMix (w : ℝ) (z v : ℂ) : ℂ :=
  (w : ℂ)*z + ((1-w : ℝ) : ℂ)*v

theorem turn_compose (p : ℕ) (u v : ℝ) (z : ℂ) :
    turn p v (turn p u z) = turn p (u+v) z := by
  simp [turn, N.ball_add, mul_assoc]

theorem turn_preserves_norm (p : ℕ) (u : ℝ) (z : ℂ) :
    ‖turn p u z‖ = ‖z‖ := by
  simp [turn, norm_mul, N.norm_ball]

/-- Existing composition really does commute with amplitude mixtures. This
is an evolution statement, not an affine outcome-probability statement. -/
theorem turn_preserves_amplitude_mix (p : ℕ) (u w : ℝ) (z v : ℂ) :
    turn p u (amplitudeMix w z v) =
      amplitudeMix w (turn p u z) (turn p u v) := by
  unfold turn amplitudeMix
  ring

theorem antipodal_amplitude_mix :
    amplitudeMix (1/2) (N.ball 1 0) (N.ball 1 (1/2)) = 0 := by
  rw [N.half_turn]
  simp [amplitudeMix, N.ball]
  norm_num

/-- Mixtures require an interpretation beyond the pure clock circle: even
the midpoint of two actual clock states is no individual clock state. -/
theorem mixed_amplitude_is_not_a_clock :
    ¬ ∃ p : ℕ, ∃ t : ℝ,
      N.ball p t = amplitudeMix (1/2) (N.ball 1 0) (N.ball 1 (1/2)) := by
  rw [antipodal_amplitude_mix]
  rintro ⟨p,t,h⟩
  have hn := N.norm_ball p t
  rw [h] at hn
  norm_num at hn

/-- S3's multiplication of amplitudes cannot be read as multiplication of
binary outcome probabilities with these reference outcomes. -/
theorem endpoint_readout_cannot_be_multiplicative (f : ℂ → ℝ)
    (hpos : f 1 = 1) (hneg : f (-1) = 0) :
    ¬ ∀ z v : ℂ, f (z*v) = f z * f v := by
  intro h
  have hh := h (-1) (-1)
  norm_num [hpos,hneg] at hh

end Physics.ReadoutDerivation
#print axioms Physics.ReadoutDerivation.two_channel_parseval
#print axioms Physics.ReadoutDerivation.clock_energy_fraction
#print axioms Physics.ReadoutDerivation.turn_compose
#print axioms Physics.ReadoutDerivation.turn_preserves_norm
#print axioms Physics.ReadoutDerivation.turn_preserves_amplitude_mix
#print axioms Physics.ReadoutDerivation.mixed_amplitude_is_not_a_clock
#print axioms Physics.ReadoutDerivation.endpoint_readout_cannot_be_multiplicative
