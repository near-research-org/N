import StructuralDiagnostics

/-!
Diagnostic of a possible Isomorphism-only change; no change is adopted.
Conjugating a stored spin/force by a unit quaternion is a natural proposed
norm-preserving feedback step. On every currently reachable spin and force it
is exactly the identity, even when the unit quaternion depends on the whole
history. This excludes that specific update, not richer state interpretations.
-/
namespace Physics.ReadoutDerivationConjugation

private theorem getD_satisfies {A : Type*} (P : A → Prop) (l : List A) (d : A)
    (hd : P d) (hl : ∀ a ∈ l, P a) (n : ℕ) : P (l.getD n d) := by
  rw [List.getD_eq_getElem?_getD]
  cases he : l[n]? with
  | none => simpa [he] using hd
  | some a => simpa [he] using hl a (List.mem_of_getElem? he)

theorem history_forces_integral {q : ℕ} {χ : DirichletCharacter ℂ q}
    {history : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)}
    (h : N.Isomorphism χ history) :
    ∀ e ∈ history, ∃ z : ℤ, e.2.2.1 = (z : Quaternion ℝ) := by
  induction h with
  | bigbang => simp
  | @next history before ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · simp only [List.mem_singleton] at he
      subst e
      obtain ⟨z,hz⟩ := getD_satisfies
        (fun e : ℕ × Quaternion ℝ × Quaternion ℝ × ℂ =>
          ∃ z : ℤ, e.2.2.1 = (z : Quaternion ℝ))
        history (0,0,0,0) ⟨0, by simp⟩ ih (history.length-1)
      refine ⟨z + N.spin (history.length+1), ?_⟩
      change (history.getD (history.length-1) (0,0,0,0)).2.2.1 +
        (N.spin (history.length+1) : Quaternion ℝ) = _
      rw [hz, Int.cast_add]

/-- Unit conjugation fixes the entire central real/integer copy. -/
theorem integer_unit_conjugation (z : ℤ) (u : Quaternion ℝ)
    (hu : Quaternion.normSq u = 1) : u * (z : Quaternion ℝ) * star u = z := by
  have hc : u * (z : Quaternion ℝ) = (z : Quaternion ℝ) * u := by
    rw [← Quaternion.coe_intCast]
    exact (Quaternion.coe_commutes (z : ℝ) u).symm
  rw [hc, mul_assoc, Quaternion.self_mul_star, hu]
  simp

/-- This candidate cannot cause any interaction in the existing stored fields.
The quaternion u may be chosen by any full-history-dependent prescription. -/
theorem reachable_conjugation_feedback_is_inert {q : ℕ} {χ : DirichletCharacter ℂ q}
    {history : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)}
    (h : N.Isomorphism χ history) (e) (he : e ∈ history)
    (u : Quaternion ℝ) (hu : Quaternion.normSq u = 1) :
    u * e.2.1 * star u = e.2.1 ∧ u * e.2.2.1 * star u = e.2.2.1 := by
  obtain ⟨s,hs⟩ := Benchmarks.Structure.history_spins_integral h e he
  obtain ⟨f,hf⟩ := history_forces_integral h e he
  rw [hs,hf]
  exact ⟨integer_unit_conjugation s u hu, integer_unit_conjugation f u hu⟩

end Physics.ReadoutDerivationConjugation
#print axioms Physics.ReadoutDerivationConjugation.history_forces_integral
#print axioms Physics.ReadoutDerivationConjugation.integer_unit_conjugation
#print axioms Physics.ReadoutDerivationConjugation.reachable_conjugation_feedback_is_inert
