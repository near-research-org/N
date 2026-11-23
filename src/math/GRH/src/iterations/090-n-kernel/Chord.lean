import Mathlib

/-! # 090 / T2 — The chord law's classical certificate

088's rule G3 (`chord.grow`, approved by Pedro 2026-11-06): on the `L`-clock, up to
half a turn, the squared chord grows with the turn. Classically the squared chord of
`K` clicks is `4 sin²(πK/L)`, and sine increases on `[0, π/2]`. This file is the
imported-fact cross-check 088 asked for. It certifies the RULE's classical shadow;
it proves nothing about Near's Hypothesis itself. -/

namespace NearRing

open Real

/-- The squared chord of `K` clicks on the `L`-clock: `|1 − w^K|² = 4 sin²(πK/L)`. -/
noncomputable def chord (K L : ℕ) : ℝ := 4 * Real.sin (π * K / L) ^ 2

/-- **chord.grow** (088 G3): up to half a turn, the chord grows with the turn. -/
theorem chord_grow {K L : ℕ} (h : 2 * (K + 1) ≤ L) :
    chord K L ≤ chord (K + 1) L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    have hL : (0 : ℕ) < L := by omega
    exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLpos
  have hcast : 2 * ((K : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast h
  have hpi := Real.pi_pos
  set x := π * (K : ℝ) / L with hx
  set y := π * ((K : ℝ) + 1) / L with hy
  have hxL : x * L = π * (K : ℝ) := by rw [hx]; field_simp
  have hyL : y * L = π * ((K : ℝ) + 1) := by rw [hy]; field_simp
  have h0x : 0 ≤ x := by rw [hx]; positivity
  have hxy : x ≤ y := by nlinarith [hxL, hyL, hLpos, hpi]
  have hhalf : π * ((K : ℝ) + 1) ≤ (π / 2) * L := by
    have := mul_le_mul_of_nonneg_left hcast (le_of_lt (half_pos hpi))
    nlinarith [this]
  have hy2 : y ≤ π / 2 := by nlinarith [hyL, hhalf, hLpos]
  have hmemx : x ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith, le_trans hxy hy2⟩
  have hmemy : y ∈ Set.Icc (-(π/2)) (π/2) := ⟨by linarith [h0x, hxy], hy2⟩
  have hsin : Real.sin x ≤ Real.sin y :=
    Real.strictMonoOn_sin.monotoneOn hmemx hmemy hxy
  have hsx : 0 ≤ Real.sin x :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0x (by linarith)
  have hsq : Real.sin x ^ 2 ≤ Real.sin y ^ 2 := by
    have := mul_self_le_mul_self hsx hsin
    simpa [pow_two] using this
  have e2 : π * ((K + 1 : ℕ) : ℝ) / L = y := by rw [hy]; push_cast; ring
  unfold chord
  rw [e2]
  have e1 : π * ((K : ℕ) : ℝ) / L = x := hx.symm
  rw [e1]
  linarith

#print axioms chord_grow

end NearRing
