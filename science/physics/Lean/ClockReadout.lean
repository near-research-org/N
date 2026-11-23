import FTN

/-!
A concrete candidate observation map from the existing FTN circle, with exact
calculation of the old single-spin target. This is NOT a derivation of the
measurement rule: the two-readout theorem identifies the remaining choice.
-/
namespace Physics.ClockReadout

/-- Candidate binary-outcome probability. The choice to identify this number
with an observed frequency is not supplied by the clock evolution. -/
noncomputable def chance (t : ℝ) : ℝ := (1 + (N.ball 1 t).re) / 2

theorem chance_bounds (t : ℝ) : 0 ≤ chance t ∧ chance t ≤ 1 := by
  have h := Complex.abs_re_le_norm (N.ball 1 t)
  rw [N.norm_ball] at h
  obtain ⟨hl,hr⟩ := abs_le.mp h
  constructor <;> dsimp [chance] <;> linarith

theorem chance_half_angle (t : ℝ) : chance t = Real.cos (Real.pi * t)^2 := by
  have hr : (N.ball 1 t).re = Real.cos (2 * (Real.pi * t)) := by
    simp [N.ball, N.τ, Complex.exp_re, mul_assoc]
  rw [chance, hr, Real.cos_two_mul]
  ring

theorem chance_zero : chance 0 = 1 := by simp [chance, N.ball]
theorem chance_half : chance (1/2) = 0 := by
  unfold chance
  rw [N.half_turn]
  norm_num

theorem chance_period (t : ℝ) : chance (t+1) = chance t := by
  have hb : N.ball 1 1 = 1 := (N.ball_eq_one_iff (by decide) 1).mpr ⟨1,by norm_num⟩
  simp [chance, N.ball_add, hb]

theorem chance_complement (t : ℝ) : chance t + chance (t+1/2) = 1 := by
  unfold chance
  rw [N.ball_add, N.half_turn]
  simp
  ring

/-- Normalization and the same reference outcomes, periodicity and reversal
law still do not uniquely select the readout. -/
def Admissible (P : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ P t ∧ P t ≤ 1) ∧ P 0 = 1 ∧ P (1/2) = 0 ∧
  (∀ t, P (t+1) = P t) ∧ (∀ t, P t + P (t+1/2) = 1)

theorem chance_admissible : Admissible chance :=
  ⟨chance_bounds, chance_zero, chance_half, chance_period, chance_complement⟩

noncomputable def thirdHarmonic (t : ℝ) : ℝ := chance (3*t)

theorem third_admissible : Admissible thirdHarmonic := by
  refine ⟨fun t => chance_bounds _, ?_, ?_, ?_, ?_⟩
  · simpa [thirdHarmonic] using chance_zero
  · change chance (3*(1/2)) = 0
    rw [show (3*(1/2):ℝ) = 1/2+1 by norm_num, chance_period, chance_half]
  · intro t
    change chance (3*(t+1)) = chance (3*t)
    rw [show 3*(t+1) = ((3*t+1)+1)+1 by ring]
    rw [chance_period, chance_period, chance_period]
  · intro t
    change chance (3*t) + chance (3*(t+1/2)) = 1
    rw [show 3*(t+1/2) = (3*t+1/2)+1 by ring, chance_period]
    exact chance_complement _

theorem third_differs : chance ≠ thirdHarmonic := by
  intro h
  have hh := congrFun h (1/3)
  norm_num [thirdHarmonic, chance_half_angle, Real.cos_pi_div_three,
    show Real.pi * (1/3) = Real.pi/3 by ring] at hh

theorem clock_constraints_do_not_select_readout :
    ∃ P Q, Admissible P ∧ Admissible Q ∧ P ≠ Q :=
  ⟨chance, thirdHarmonic, chance_admissible, third_admissible, third_differs⟩

end Physics.ClockReadout
#print axioms Physics.ClockReadout.chance_half_angle
#print axioms Physics.ClockReadout.chance_admissible
#print axioms Physics.ClockReadout.third_admissible
#print axioms Physics.ClockReadout.clock_constraints_do_not_select_readout
