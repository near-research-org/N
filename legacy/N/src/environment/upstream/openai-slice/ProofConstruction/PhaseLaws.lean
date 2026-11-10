import RHSerialization.NativePhase
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
General laws of the existing phase interpretation of signed ring clicks.
The fractional reading remains a separate complex scalar; its explicit map
to phase is an exponential. These are checked operational laws, not new glyphs
or an identification of fractional amounts with their complex endpoints.
-/
namespace ProofConstruction.PhaseLaws
open RHSerialization.Native
noncomputable section

theorem phase_as_exp (c : RingClick) :
    c.phase = Complex.exp ((2 * Real.pi * Complex.I) * (c.count : ℂ) /
      (c.denominator : ℂ)) := by
  unfold RingClick.phase
  congr 1
  push_cast
  ring

/-- The bridge is a function of the fraction, not equality with the fraction. -/
theorem phase_of_fractional (c : RingClick) :
    c.phase = Complex.exp ((2 * Real.pi * Complex.I) * c.fractional) := by
  rw [phase_as_exp, RingClick.fractional]
  congr 1
  ring

theorem phase_add_same_denominator (a b : RingClick)
    (h : a.denominator = b.denominator) :
    (⟨a.count + b.count, a.rings⟩ : RingClick).phase = a.phase * b.phase := by
  rw [phase_as_exp, phase_as_exp, phase_as_exp, ← Complex.exp_add]
  change Complex.exp ((2 * Real.pi * Complex.I) * ((a.count + b.count : ℤ) : ℂ) /
    (a.denominator : ℂ)) = _
  rw [Int.cast_add, ← h]
  congr 1
  ring

theorem phase_zero (rings : List RingLabel) :
    (⟨0, rings⟩ : RingClick).phase = 1 := by
  simp [RingClick.phase]

theorem phase_neg (c : RingClick) :
    (⟨-c.count, c.rings⟩ : RingClick).phase = c.phase⁻¹ := by
  rw [phase_as_exp, phase_as_exp, ← Complex.exp_neg]
  change Complex.exp ((2 * Real.pi * Complex.I) * ((-c.count : ℤ) : ℂ) /
    (c.denominator : ℂ)) = _
  rw [Int.cast_neg]
  congr 1
  ring

/-- Returning to the unit phase means a whole signed number of turns. -/
theorem phase_eq_one_iff (c : RingClick) :
    c.phase = 1 ↔ (c.denominator : ℤ) ∣ c.count := by
  have hd : (c.denominator : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt c.denominator_pos)
  rw [phase_as_exp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hq : (c.count : ℂ) / (c.denominator : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
      calc
        (2 * Real.pi * Complex.I) * ((c.count : ℂ) / (c.denominator : ℂ)) =
            (2 * Real.pi * Complex.I) * (c.count : ℂ) / (c.denominator : ℂ) := by ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 * Real.pi * Complex.I) * (m : ℂ) := mul_comm _ _
    have he : (c.count : ℂ) = (c.denominator : ℂ) * (m : ℂ) := by
      have ht := (div_eq_iff hd).mp hq
      simpa [mul_comm] using ht
    refine ⟨m, ?_⟩
    exact_mod_cast he
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [hm]
    push_cast
    field_simp

theorem phase_add_whole_turn (c : RingClick) :
    (⟨c.count + (c.denominator : ℤ), c.rings⟩ : RingClick).phase = c.phase := by
  let whole : RingClick := ⟨c.denominator, c.rings⟩
  have hw : whole.phase = 1 := (phase_eq_one_iff whole).mpr (dvd_refl _)
  simpa only [whole, hw, mul_one] using phase_add_same_denominator c whole rfl

theorem phase_add_multiple_turns (c : RingClick) (m : ℤ) :
    (⟨c.count + (c.denominator : ℤ) * m, c.rings⟩ : RingClick).phase = c.phase := by
  let whole : RingClick := ⟨(c.denominator : ℤ) * m, c.rings⟩
  have hw : whole.phase = 1 := (phase_eq_one_iff whole).mpr ⟨m, rfl⟩
  simpa only [whole, hw, mul_one] using phase_add_same_denominator c whole rfl

theorem phase_ne_zero (c : RingClick) : c.phase ≠ 0 := Complex.exp_ne_zero _

#print axioms phase_of_fractional
#print axioms phase_add_same_denominator
#print axioms phase_eq_one_iff
#print axioms phase_add_whole_turn
#print axioms phase_add_multiple_turns

end
end ProofConstruction.PhaseLaws
