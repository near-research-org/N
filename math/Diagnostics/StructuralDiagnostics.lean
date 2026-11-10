import FTN

/-!
Consequences of the actual full-system rule. These are proved diagnostics,
not empirical predictions or added laws of physics.
-/
namespace Benchmarks.Structure

theorem integer_quaternions_commute (a b : ℤ) :
    (a : Quaternion ℝ) * (b : Quaternion ℝ) = (b : Quaternion ℝ) * (a : Quaternion ℝ) := by
  rw [← Int.cast_mul, ← Int.cast_mul, mul_comm]

/-- The rule stores every spin in the central integer copy inside the quaternions. -/
theorem history_spins_integral {q : ℕ} {χ : DirichletCharacter ℂ q}
    {history : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)}
    (h : N.Isomorphism χ history) :
    ∀ e ∈ history, ∃ z : ℤ, e.2.1 = (z : Quaternion ℝ) := by
  induction h with
  | bigbang => simp
  | @next history before ih =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact ih e he
    · simp only [List.mem_singleton] at he
      subst e
      exact ⟨N.spin (history.length + 1), rfl⟩

/-- Merely using the type Quaternion does not supply noncommuting spin observables. -/
theorem history_spins_commute {q : ℕ} {χ : DirichletCharacter ℂ q}
    {history : List (ℕ × Quaternion ℝ × Quaternion ℝ × ℂ)}
    (h : N.Isomorphism χ history) (a b) (ha : a ∈ history) (hb : b ∈ history) :
    a.2.1 * b.2.1 = b.2.1 * a.2.1 := by
  obtain ⟨x, hx⟩ := history_spins_integral h a ha
  obtain ⟨y, hy⟩ := history_spins_integral h b hb
  rw [hx, hy]
  exact integer_quaternions_commute x y

/-- A literal identification of raw tickSpin with a measured spin of 1/2 fails.
This does not rule out a different, derived physical observable. -/
theorem raw_spin_not_half (n : ℕ) : (N.tickSpin n : ℝ) ≠ 1 / 2 := by
  intro h
  have hh : ((2 * N.tickSpin n : ℤ) : ℝ) = 1 := by
    push_cast
    linarith
  have hh' : 2 * N.tickSpin n = 1 := by exact_mod_cast hh
  omega

/-- Coherent unit increments satisfy the same algebraic square ledger. This is
a counterexample to inferring cancellation from that ledger alone, not to FTN. -/
theorem coherent_square_ledger (n : ℕ) :
    ((n + 1 : ℕ) : ℤ) ^ 2 - (n : ℤ) ^ 2 = 1 + 2 * (n : ℤ) := by
  push_cast
  ring

theorem coherent_no_uniform_linear_square_bound :
    ¬ ∃ C : ℕ, ∀ n : ℕ, (n : ℤ) ^ 2 ≤ (C : ℤ) * (n : ℤ) := by
  rintro ⟨C, h⟩
  have hn := h (C + 1)
  push_cast at hn
  have hC : (0 : ℤ) ≤ C := Int.natCast_nonneg C
  nlinarith

end Benchmarks.Structure

#print axioms Benchmarks.Structure.history_spins_commute
#print axioms Benchmarks.Structure.raw_spin_not_half
#print axioms Benchmarks.Structure.coherent_square_ledger
#print axioms Benchmarks.Structure.coherent_no_uniform_linear_square_bound
