import WalkToRH
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

open Finset ArithmeticFunction

namespace N.Semilocal

noncomputable def sawtoothSum (Y : ℕ) (X : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 Y, (moebius a : ℝ) * (Int.fract (X / a) - 1 / 2)

def commonMultiple (Y : ℕ) : ℕ := (Icc 1 Y).lcm id

theorem commonMultiple_pos (Y : ℕ) : 0 < commonMultiple Y := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro a ha
  have ha1 := (Finset.mem_Icc.mp ha).1
  simpa using (show a ≠ 0 by omega)

theorem le_commonMultiple {Y : ℕ} (hY : 1 ≤ Y) : Y ≤ commonMultiple Y := by
  apply Nat.le_of_dvd (commonMultiple_pos Y)
  exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hY, le_rfl⟩)

theorem sawtooth_at_common_multiple (Y X : ℕ)
    (hX : ∀ a ∈ Icc 1 Y, a ∣ X) :
    sawtoothSum Y X = -(M Y : ℝ) / 2 := by
  unfold sawtoothSum M
  push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  apply sum_congr rfl
  intro a ha
  rw [Int.fract_div_natCast_eq_div_natCast_mod, Nat.mod_eq_zero_of_dvd (hX a ha)]
  norm_num
  ring

theorem sawtooth_at_lcm (Y : ℕ) :
    sawtoothSum Y (commonMultiple Y) = -(M Y : ℝ) / 2 := by
  apply sawtooth_at_common_multiple
  intro a ha
  exact Finset.dvd_lcm ha

theorem mertens_bound_of_uniform_sawtooth {α C : ℝ}
    (h : ∀ Y : ℕ, 1 ≤ Y → ∀ X : ℝ, (Y : ℝ) ≤ X →
      |sawtoothSum Y X| ≤ C * (Y : ℝ) ^ α) :
    ∀ Y : ℕ, 1 ≤ Y → |(M Y : ℝ)| ≤ 2 * C * (Y : ℝ) ^ α := by
  intro Y hY
  have hy : (Y : ℝ) ≤ commonMultiple Y := by exact_mod_cast le_commonMultiple hY
  have hb := h Y hY (commonMultiple Y) hy
  rw [sawtooth_at_lcm, abs_div, abs_neg] at hb
  norm_num at hb
  linarith

theorem thetaBound_of_uniform_sawtooth {θ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ Y : ℕ, 1 ≤ Y → ∀ X : ℝ, (Y : ℝ) ≤ X →
      |sawtoothSum Y X| ≤ C * (Y : ℝ) ^ (θ + ε)) :
    ThetaBound θ M := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  exact ⟨2 * C, mertens_bound_of_uniform_sawtooth hC⟩

theorem uniform_sawtooth_implies_RH
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ,
      ∀ Y : ℕ, 1 ≤ Y → ∀ X : ℝ, (Y : ℝ) ≤ X →
      |sawtoothSum Y X| ≤ C * (Y : ℝ) ^ (1 / 2 + ε)) :
    RiemannHypothesis :=
  classBound_implies_RH (thetaBound_of_uniform_sawtooth h)

#print axioms sawtooth_at_lcm
#print axioms mertens_bound_of_uniform_sawtooth
#print axioms uniform_sawtooth_implies_RH

end N.Semilocal
