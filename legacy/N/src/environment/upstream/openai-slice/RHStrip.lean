import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
The open-strip formulation is equivalent to mathlib's full Riemann hypothesis.
The implication back to the full statement proves the required zero location;
it does not assume that nontrivial zeros lie in the open strip.
-/

namespace RHSerialization

/-- The usual zero assertion restricted to the open critical strip. -/
def StripRiemannHypothesis : Prop :=
  ∀ z : ℂ, 0 < z.re → z.re < 1 → riemannZeta z = 0 → z.re = 1 / 2

/-- Every zero outside the explicitly excluded trivial zeros lies in the open strip. -/
theorem nontrivial_zero_mem_strip {z : ℂ} (hz : riemannZeta z = 0)
    (htrivial : ¬ ∃ n : ℕ, z = -2 * (n + 1)) :
    0 < z.re ∧ z.re < 1 := by
  have hz0 : z ≠ 0 := by
    intro h
    subst z
    norm_num [riemannZeta_zero] at hz
  have hgamma : Complex.Gammaℝ z ≠ 0 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp h
    cases n with
    | zero => exact hz0 (by simpa using hn)
    | succ n =>
      apply htrivial
      exact ⟨n, by simpa only [Nat.cast_add_one, neg_mul] using hn⟩
  have hcompleted : completedRiemannZeta z = 0 := by
    rw [riemannZeta_def_of_ne_zero hz0] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hgamma
  constructor
  · by_contra hpos
    have hmirror : 1 ≤ (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hmirror0 : 1 - z ≠ 0 := by
      intro h
      norm_num [h] at hmirror
    apply riemannZeta_ne_zero_of_one_le_re hmirror
    rw [riemannZeta_def_of_ne_zero hmirror0,
      completedRiemannZeta_one_sub, hcompleted, zero_div]
  · by_contra hlt
    exact riemannZeta_ne_zero_of_one_le_re (by linarith) hz

/-- This is an equivalence of conjecture statements, not a proof of RH. -/
theorem riemannHypothesis_iff_strip : RiemannHypothesis ↔ StripRiemannHypothesis := by
  constructor
  · intro h z hpos hlt hz
    apply h z hz
    · rintro ⟨n, rfl⟩
      simp at hpos
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro hz1
      simp [hz1] at hlt
  · intro h z hz htrivial _
    obtain ⟨hpos, hlt⟩ := nontrivial_zero_mem_strip hz htrivial
    exact h z hpos hlt hz

end RHSerialization
