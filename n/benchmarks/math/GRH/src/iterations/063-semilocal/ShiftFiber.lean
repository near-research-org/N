import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

open Finset

namespace N.Semilocal.ShiftFiber

noncomputable def finiteSum (z : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ range (n + 1), z ^ j

noncomputable def finiteEnergy (z : ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), Complex.normSq z ^ j

noncomputable def poisson (z : ℂ) : ℝ :=
  (1 - Complex.normSq z) / Complex.normSq (1 - z)

noncomputable def defect (z : ℂ) (n : ℕ) : ℝ :=
  1 - Complex.normSq (finiteSum z n) / finiteEnergy z n

theorem normSq_lt_one {z : ℂ} (hz : ‖z‖ < 1) : Complex.normSq z < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem normSq_one_sub (z : ℂ) :
    Complex.normSq (1 - z) = 1 - 2 * z.re + Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  ring

theorem finiteEnergy_pos (z : ℂ) (n : ℕ) : 0 < finiteEnergy z n := by
  unfold finiteEnergy
  apply sum_pos'
  · intro i hi
    positivity [Complex.normSq_nonneg z]
  · exact ⟨0, mem_range.mpr (by omega), by simp⟩

theorem exact_defect (z : ℂ) (n : ℕ) (hz : ‖z‖ < 1) :
    defect z n - (1 - poisson z) =
      2 * poisson z * ((z ^ (n + 1)).re - Complex.normSq (z ^ (n + 1))) /
        (1 - Complex.normSq (z ^ (n + 1))) := by
  have hq := normSq_lt_one hz
  have hw : ‖z ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hwq := normSq_lt_one hw
  have hd : Complex.normSq (1 - z) ≠ 0 := by
    intro he
    have he := Complex.normSq_eq_zero.mp he
    have hez : z = 1 := by linear_combination -he
    simp [hez] at hz
  have hs := congrArg Complex.normSq (geom_sum_mul_neg z (n + 1))
  simp only [map_mul] at hs
  have hs' : Complex.normSq (finiteSum z n) =
      Complex.normSq (1 - z ^ (n + 1)) / Complex.normSq (1 - z) := by
    apply (eq_div_iff hd).mpr
    exact hs
  have hh := geom_sum_mul_neg (Complex.normSq z) (n + 1)
  have hh' : finiteEnergy z n =
      (1 - Complex.normSq (z ^ (n + 1))) / (1 - Complex.normSq z) := by
    apply (eq_div_iff (by linarith : 1 - Complex.normSq z ≠ 0)).mpr
    simpa only [finiteEnergy, map_pow] using hh
  rw [defect, hs', hh', normSq_one_sub]
  unfold poisson
  generalize z ^ (n + 1) = w at *
  field_simp [hd, ne_of_gt (sub_pos.mpr hq), ne_of_gt (sub_pos.mpr hwq)]
  ring

theorem defect_bound (z : ℂ) (n : ℕ) (hz : ‖z‖ < 1) :
    |defect z n - (1 - poisson z)| ≤
      2 * poisson z * ‖z ^ (n + 1)‖ / (1 - ‖z ^ (n + 1)‖) := by
  let w := z ^ (n + 1)
  have hw : ‖w‖ < 1 := by
    dsimp [w]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
  have hwq := normSq_lt_one hw
  have hp : 0 ≤ poisson z := by
    exact div_nonneg (sub_nonneg.mpr (normSq_lt_one hz).le) (Complex.normSq_nonneg _)
  have hnum : |w.re - Complex.normSq w| ≤ ‖w‖ + ‖w‖ ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, abs_le]
    have hr := abs_le.mp (Complex.abs_re_le_norm w)
    constructor <;> nlinarith [sq_nonneg ‖w‖]
  rw [exact_defect z n hz]
  change |2 * poisson z * (w.re - Complex.normSq w) / (1 - Complex.normSq w)| ≤
    2 * poisson z * ‖w‖ / (1 - ‖w‖)
  rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hp),
    abs_of_pos (sub_pos.mpr hwq)]
  calc
    2 * poisson z * |w.re - Complex.normSq w| / (1 - Complex.normSq w) ≤
        2 * poisson z * (‖w‖ + ‖w‖ ^ 2) / (1 - Complex.normSq w) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnum (mul_nonneg (by norm_num) hp))
        (sub_nonneg.mpr hwq.le)
    _ = 2 * poisson z * ‖w‖ / (1 - ‖w‖) := by
      rw [Complex.normSq_eq_norm_sq]
      have hw2 : ‖w‖ ^ 2 < 1 := by
        simpa only [Complex.normSq_eq_norm_sq] using hwq
      field_simp [ne_of_gt (sub_pos.mpr hw), ne_of_gt (sub_pos.mpr hw2)]
      ring

#print axioms exact_defect
#print axioms defect_bound

end N.Semilocal.ShiftFiber
