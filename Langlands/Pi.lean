module

public import N
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# π and τ from a quarter turn

Mathlib supplies existence of a cosine zero in [1, 2]. Near’s Hypothesis
supplies the selection step. Strict decrease of cosine identifies the result
independently of the selection.
-/

open scoped Real

namespace N.Rotation

/-- A candidate quarter turn, specified without using π. -/
public abbrev QuarterTurn := {t : ℝ // t ∈ Set.Icc 1 2 ∧ Real.cos t = 0}

variable (near : PhaseTransport.{0, 1} (@Eq (Nonempty QuarterTurn)))

/-- Select the quarter turn from Mathlib's existence proof. -/
@[expose] public noncomputable def quarter : QuarterTurn :=
  let available : Nonempty QuarterTurn := by
    obtain ⟨t, bounds, zero⟩ := Real.exists_cos_eq_zero
    exact ⟨t, bounds, zero⟩
  near.choose (Eq.refl available) available

/-- Two quarter turns give a half turn. -/
@[expose] public noncomputable def halfTurn := 2 * (quarter near).val

/-- A full cycle consists of two half turns. -/
@[expose] public noncomputable def τ := 2 * halfTurn near

/-- Every admissible selection agrees with Mathlib's quarter turn. -/
public theorem quarter_eq : (quarter near).val = π / 2 :=
  let bounds := (quarter near).property.1
  Real.injOn_cos
    ⟨zero_le_one.trans bounds.1, bounds.2.trans Real.two_le_pi⟩
    ⟨Real.pi_div_two_pos.le, half_le_self Real.pi_pos.le⟩
    ((quarter near).property.2.trans Real.cos_pi_div_two.symm)

/-- Doubling the selected zero recovers Mathlib's π. -/
public theorem halfTurn_eq : halfTurn near = π := by
  rw [halfTurn, quarter_eq, mul_div_cancel₀ _ two_ne_zero]

/-- The full cycle agrees with Mathlib's period. -/
public theorem tau_eq : τ near = 2 * π := by
  rw [τ, halfTurn_eq]

/-- The quarter turn reaches the imaginary unit. -/
public theorem quarter_phase :
    Complex.exp ((quarter near).val * Complex.I) = Complex.I := by
  rw [quarter_eq, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- The half turn reaches the opposite phase. -/
public theorem half_phase : Complex.exp (halfTurn near * Complex.I) = -1 := by
  rw [halfTurn_eq, Complex.exp_pi_mul_I]

/-- Two rotations by the half turn recover every complex point. -/
public theorem halfTurn_roundTrip :
    let rotate := fun z : ℂ ↦ Complex.exp (halfTurn near * Complex.I) * z
    RoundTrip rotate rotate Eq :=
  fun z ↦ by simp [half_phase]

/-- At τ the complex exponential returns to one. -/
public theorem full_phase : Complex.exp (τ near * Complex.I) = 1 := by
  rw [tau_eq, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]

/-- τ is the first positive return to the initial phase. -/
public theorem first_return : IsLeast {t : ℝ | 0 < t ∧ Circle.exp t = 1} (τ near) := by
  rw [tau_eq]
  have pos : 0 < 2 * π := by positivity
  refine ⟨⟨pos, Circle.exp_two_pi⟩, ?_⟩
  rintro t ⟨ht, same⟩
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.mp same
  have hn : 0 < n := by exact_mod_cast pos_of_mul_pos_left ht pos.le
  exact le_mul_of_one_le_left pos.le (by exact_mod_cast (show 1 ≤ n by omega))

end N.Rotation
