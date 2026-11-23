import WalkToRH
import OAI.NumberTheory.DirichletL.Nonvanishing
import OAI.NumberTheory.TwoPointCorrelations.FinalMain

/-! Unconditional results inside the walls, from two theorems proved in the
OpenAI library (standard axioms only):

- `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re`: no zeros right of 7/8;
- `OAI.OrdinaryTwoPointCorrelations.liouville_log_saving`: two-point Liouville
  correlations with a log saving.

Combined with the strip lemma (Reflect), and read in N terms. -/

open ArithmeticFunction Finset

/-- **Every nontrivial zero lies in the strip 1/8 ≤ Re s ≤ 7/8.** The right edge is
OpenAI's quasi-RH; the left edge is its mirror under s ↔ 1 − s. -/
theorem zeros_in_eighths_strip (s : ℂ) (hz : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) :
    1 / 8 ≤ s.re ∧ s.re ≤ 7 / 8 := by
  have := zeros_in_strip (θ := 7 / 8) (by norm_num)
    (fun s hs _ => OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re hs) s hz htriv hs1
  constructor <;> linarith [this.1, this.2]

/-- **The shift law (032), unconditionally.** The direction of a word and the
direction of the next word are unrelated on average: Σ_{n ≤ N} λ(n) λ(n+1) is
smaller than N by a power of log N. This is the two-point case of the parity wall
(Chowla's conjecture for one shift, with a log saving). -/
theorem shift_law : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
    |(∑ n ∈ Icc 1 N, liouville n * liouville (n + 1) : ℤ)| ≤
      C * N / (Real.log N).rpow c := by
  obtain ⟨c, hc, h⟩ := OAI.OrdinaryTwoPointCorrelations.liouville_log_saving
  obtain ⟨C, hC, hX⟩ := h 1 1 0 1 one_pos one_pos (by norm_num)
  refine ⟨c, hc, C, hC, fun N hN => ?_⟩
  have := hX N (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at this
  have hsum : OAI.TwoPointCorrelations.affineSum OAI.TwoPointCorrelations.liouville
      OAI.TwoPointCorrelations.liouville 1 1 0 1 N =
      ((∑ n ∈ Icc 1 N, liouville n * liouville (n + 1) : ℤ) : ℂ) := by
    simp [OAI.TwoPointCorrelations.affineSum, OAI.TwoPointCorrelations.liouville]
  rw [hsum, Complex.norm_intCast] at this
  exact_mod_cast this

#print axioms zeros_in_eighths_strip
#print axioms shift_law
