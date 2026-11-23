import ParticleAlgebraColor
import ReadoutDerivationConjugation

/-!
An exact boundary between the old colour calculation and current reachable
states. The chosen diagonal turn cannot literally be any stored spin or force:
those fields are central integers, while the turn has a nonzero i component.
This does not exclude constructing a derived colour representation from the
history. It identifies what such a construction must actually do; importing
the quaternion type or conjugating the stored fields does not provide it.
-/
namespace Physics.ParticleAlgebra.Reachability

theorem twist_not_integer (z : ℤ) :
    Color.twist ≠ (z : Quaternion ℝ) := by
  intro h
  have hi := congrArg (fun x : Quaternion ℝ => x.imI) h
  norm_num [Color.twist] at hi

/-- The source's order-six turn is an externally constructed algebraic object,
not one of the current rule's literal spin or force entries. -/
theorem old_colour_twist_not_a_stored_field {q : ℕ}
    {χ : DirichletCharacter ℂ q}
    {history : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)}
    (h : N.Isomorphism χ history) (e) (he : e ∈ history) :
    e.2.1 ≠ Color.twist ∧ e.2.2.1 ≠ Color.twist := by
  obtain ⟨s,hs⟩ := Benchmarks.Structure.history_spins_integral h e he
  obtain ⟨f,hf⟩ := Physics.ReadoutDerivationConjugation.history_forces_integral h e he
  rw [hs,hf]
  exact ⟨(twist_not_integer s).symm, (twist_not_integer f).symm⟩

end Physics.ParticleAlgebra.Reachability

#print axioms Physics.ParticleAlgebra.Reachability.old_colour_twist_not_a_stored_field
