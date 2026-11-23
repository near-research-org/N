import Pair
import Lattice

/-! **117, Vasyunin milestone 2, part E: Euler's series for ψ and the gear-fraction sums.** -/

namespace N.Vasyunin

open MeasureTheory Filter Topology Real Finset

noncomputable section

/-- Digamma through Euler's series: ψ(z) = −γ + Σ_{m≥0} (1/(m+1) − 1/(m+z)). -/
def psi (z : ℝ) : ℝ := -eulerMascheroniConstant + ∑' m : ℕ, (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + z))

lemma psi_summable {z : ℝ} (hz : 0 < z) :
    Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + z)) := by
  set c := min 1 z
  have hc : 0 < c := lt_min one_pos hz
  have hbound : ∀ m : ℕ, ‖1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + z)‖ ≤ (|z - 1| / c) * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hmz : c * ((m : ℝ) + 1) ≤ (m : ℝ) + z := by
      rcases le_total z 1 with h | h
      · have : c = z := min_eq_right h
        rw [this]; nlinarith
      · have : c = 1 := min_eq_left h
        rw [this]; linarith
    have hpos : 0 < (m : ℝ) + z := by positivity
    have hden : 0 < ((m : ℝ) + 1) * ((m : ℝ) + z) := by positivity
    rw [Real.norm_eq_abs, div_sub_div _ _ (by positivity) hpos.ne', abs_div, abs_of_pos hden,
      show (1 * ((m : ℝ) + z) - ((m : ℝ) + 1) * 1) = z - 1 by ring, div_le_iff₀ hden]
    have : |z - 1| / c * (1 / ((m : ℝ) + 1) ^ 2) * (((m : ℝ) + 1) * ((m : ℝ) + z)) =
        |z - 1| * (((m : ℝ) + z) / (c * ((m : ℝ) + 1))) := by field_simp
    rw [this]
    have h1 : 1 ≤ ((m : ℝ) + z) / (c * ((m : ℝ) + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    nlinarith [abs_nonneg (z - 1)]
  refine Summable.of_norm_bounded ((summable_nat_add_iff 1 |>.mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left (|z - 1| / c) |> fun h => ?_) hbound
  simpa using h

/-- Σ_{m<N} 1/(m+z) − log N → −ψ(z). -/
lemma tendsto_sum_inv_sub_log {z : ℝ} (hz : 0 < z) :
    Tendsto (fun N : ℕ => ∑ m ∈ range N, 1 / ((m : ℝ) + z) - Real.log N) atTop (𝓝 (-psi z)) := by
  have hH : Tendsto (fun N : ℕ => (harmonic N : ℝ) - Real.log N) atTop (𝓝 eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log
  have hT := (psi_summable hz).hasSum.tendsto_sum_nat
  have h := hH.sub hT
  have hval : eulerMascheroniConstant - ∑' m : ℕ, (1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + z)) = -psi z := by
    unfold psi; ring
  rw [hval] at h
  refine h.congr fun N => ?_
  rw [sum_sub_distrib, harmonic_eq_sum_Icc]
  push_cast
  have : ∑ i ∈ Icc 1 N, ((i : ℝ))⁻¹ = ∑ m ∈ range N, 1 / ((m : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]; push_cast; rw [one_div]
  rw [this]; ring

lemma sum_Icc_eq_range (g : ℕ → ℝ) (M : ℕ) : ∑ j ∈ Icc 1 M, g j = ∑ k ∈ range M, g (k + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma sum_range_mul_split (h : ℕ → ℝ) (N b : ℕ) :
    ∑ i ∈ range (N * b), h i = ∑ m ∈ range N, ∑ r ∈ range b, h (m * b + r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [show (N + 1) * b = N * b + b by ring, sum_range_add, ih, sum_range_succ]

/-- The gear-fraction sum regrouped by residues. -/
lemma P_eq {a b : ℕ} (N : ℕ) :
    ∑ j ∈ Icc 1 (N * b), Int.fract ((j : ℝ) * a / b) / j =
      ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * ∑ m ∈ range N, 1 / ((m : ℝ) * b + r + 1) := by
  rw [sum_Icc_eq_range (fun j => Int.fract ((j : ℝ) * a / b) / j), sum_range_mul_split, sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hfr : Int.fract (((m * b + r + 1 : ℕ) : ℝ) * a / b) = Int.fract (((r : ℝ) + 1) * a / b) := by
    have : (((m * b + r + 1 : ℕ) : ℝ) * a / b) = ((r : ℝ) + 1) * a / b + ((m * a : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [this, Int.fract_add_natCast]
  rw [hfr]
  push_cast; ring_nf

/-- **The gear-fraction sum's asymptotics.** -/
lemma P_asymp {a b : ℕ} (hb : 1 ≤ b) :
    Tendsto (fun N : ℕ => ∑ j ∈ Icc 1 (N * b), Int.fract ((j : ℝ) * a / b) / j -
        (∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b)) / b * Real.log N) atTop
      (𝓝 (-(1 / b) * ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * psi (((r : ℝ) + 1) / b))) := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hterm : ∀ r ∈ range b, Tendsto (fun N : ℕ => Int.fract (((r : ℝ) + 1) * a / b) * (1 / b) *
      (∑ m ∈ range N, 1 / ((m : ℝ) + ((r : ℝ) + 1) / b) - Real.log N)) atTop
      (𝓝 (Int.fract (((r : ℝ) + 1) * a / b) * (1 / b) * (-psi (((r : ℝ) + 1) / b)))) := fun r _ =>
    (tendsto_sum_inv_sub_log (by positivity)).const_mul _
  have h := tendsto_finsetSum (range b) hterm
  have hval : ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * (1 / b) * (-psi (((r : ℝ) + 1) / b)) =
      -(1 / b) * ∑ r ∈ range b, Int.fract (((r : ℝ) + 1) * a / b) * psi (((r : ℝ) + 1) / b) := by
    rw [mul_sum]; refine sum_congr rfl fun r _ => ?_; ring
  rw [hval] at h
  refine h.congr fun N => ?_
  rw [P_eq, sum_div, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  have : ∑ m ∈ range N, 1 / ((m : ℝ) * b + r + 1) = (1 / b) * ∑ m ∈ range N, 1 / ((m : ℝ) + ((r : ℝ) + 1) / b) := by
    rw [mul_sum]; refine sum_congr rfl fun m _ => ?_; field_simp; ring
  rw [this]; ring

#print axioms tendsto_sum_inv_sub_log
#print axioms P_asymp

end
end N.Vasyunin
