import Step
import ShortReach

/-! **124: base case in place.** Positivity holds at a fixed small reach L₀ (folder 123), so reflection
positivity follows from the inductive step alone. -/

namespace N.Reflection

open N.Chain

/-- **The base case:** positivity at a positive reach. -/
theorem base : ∃ L₀ > 0, PosAt L₀ := by
  obtain ⟨L₀, hL₀, h⟩ := N.ShortReach.reflection_positive_short
  exact ⟨L₀, hL₀, fun f hf hfs => h f hf L₀ hL₀ le_rfl hfs⟩

/-- **Reflection positivity from the step alone.** -/
theorem reflection_of_step
    (hstep : ∀ L₀ > 0, ∃ δ > 0, ∀ L ≥ L₀, PosAt L → PosAt (L + δ)) : ReflectionPositive := by
  obtain ⟨L₀, hL₀, hbase⟩ := base
  obtain ⟨δ, hδ, h⟩ := hstep L₀ hL₀
  exact reflection_of_base_step hL₀ hδ hbase h

#print axioms base
#print axioms reflection_of_step

end N.Reflection
