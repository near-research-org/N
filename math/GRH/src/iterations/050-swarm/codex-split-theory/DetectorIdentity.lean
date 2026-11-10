import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open ArithmeticFunction Finset

namespace DetectorIdentity

variable {R : Type*} [CommRing R]

def twist (w : ℕ →* R) (f : ArithmeticFunction R) : ArithmeticFunction R :=
  ⟨fun n => w n * f n, by simp⟩

theorem twist_mul (w : ℕ →* R) (f g : ArithmeticFunction R) :
    twist w (f * g) = twist w f * twist w g := by
  ext n
  change w n * (f * g) n = (twist w f * twist w g) n
  rw [mul_apply, mul_apply, Finset.mul_sum]
  apply sum_congr rfl
  intro x hx
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
  change w n * (f x.1 * g x.2) = (w x.1 * f x.1) * (w x.2 * g x.2)
  rw [← hprod, map_mul]
  ring

theorem twist_one (w : ℕ →* R) : twist w (1 : ArithmeticFunction R) = 1 := by
  ext n
  change w n * (1 : ArithmeticFunction R) n = (1 : ArithmeticFunction R) n
  rw [one_apply]
  by_cases h : n = 1
  · subst n
    simp
  · simp [h]

theorem twisted_moebius_inverse (w : ℕ →* R) :
    twist w (moebius : ArithmeticFunction R) * twist w zeta = 1 := by
  rw [← twist_mul, coe_moebius_mul_coe_zeta, twist_one]

theorem inverse_hyperbola (f g : ArithmeticFunction R) (hfg : f * g = 1)
    {A : ℕ} (hA : 1 ≤ A) :
    (∑ d ∈ Ioc 0 A, f d * ∑ m ∈ Ioc 0 (A / d), g m) = 1 := by
  rw [← sum_Ioc_mul_eq_sum_sum, hfg]
  simp [one_apply, hA]

theorem inverse_hyperbola_extended (f g : ArithmeticFunction R) (hfg : f * g = 1)
    {K A : ℕ} (hK : 1 ≤ K) (hKA : K ≤ A) :
    (∑ d ∈ Ioc 0 A, f d * ∑ m ∈ Ioc 0 (K / d), g m) = 1 := by
  calc
    _ = ∑ d ∈ Ioc 0 K, f d * ∑ m ∈ Ioc 0 (K / d), g m := by
      symm
      apply sum_subset (Ioc_subset_Ioc (by rfl) hKA)
      intro d hd hdnot
      have hdK : K < d := by
        simp only [mem_Ioc] at hd hdnot
        omega
      simp [Nat.div_eq_of_lt hdK]
    _ = 1 := inverse_hyperbola f g hfg hK

theorem inverse_rectangle_boundary_at (f g : ArithmeticFunction R) (hfg : f * g = 1)
    {K A B : ℕ} (hK : 1 ≤ K) (hKA : K ≤ A) (hKB : K ≤ B) :
    (∑ d ∈ Ioc 0 A, f d) * (∑ m ∈ Ioc 0 B, g m) =
      1 + ∑ d ∈ Ioc 0 A, f d * ∑ m ∈ Ioc (K / d) B, g m := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ d ∈ Ioc 0 A,
        (f d * (∑ m ∈ Ioc 0 (K / d), g m) +
          f d * (∑ m ∈ Ioc (K / d) B, g m)) := by
      apply sum_congr rfl
      intro d hd
      rw [← mul_add, sum_Ioc_consecutive g (Nat.zero_le _) ((Nat.div_le_self K d).trans hKB)]
    _ = _ := by rw [sum_add_distrib, inverse_hyperbola_extended f g hfg hK hKA]

theorem inverse_rectangle_boundary (f g : ArithmeticFunction R) (hfg : f * g = 1)
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ d ∈ Ioc 0 A, f d) * (∑ m ∈ Ioc 0 B, g m) =
      1 + ∑ d ∈ Ioc 0 A, f d * ∑ m ∈ Ioc (A / d) B, g m := by
  rw [Finset.sum_mul]
  calc
    _ = ∑ d ∈ Ioc 0 A,
        (f d * (∑ m ∈ Ioc 0 (A / d), g m) +
          f d * (∑ m ∈ Ioc (A / d) B, g m)) := by
      apply sum_congr rfl
      intro d hd
      rw [← mul_add, sum_Ioc_consecutive g (Nat.zero_le _) ((Nat.div_le_self A d).trans hAB)]
    _ = _ := by rw [sum_add_distrib, inverse_hyperbola f g hfg hA]

theorem sum_twist_zeta (w : ℕ →* R) (a b : ℕ) :
    (∑ m ∈ Ioc a b, twist w (zeta : ArithmeticFunction R) m) =
      ∑ m ∈ Ioc a b, w m := by
  apply sum_congr rfl
  intro m hm
  have hm0 : m ≠ 0 := (Nat.lt_of_le_of_lt (Nat.zero_le a) (mem_Ioc.mp hm).1).ne'
  simp [twist, coe_mk, natCoe_apply, zeta_apply, hm0]

theorem twisted_rectangle_boundary (w : ℕ →* R) {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) :
    (∑ d ∈ Ioc 0 A, w d * (moebius d : R)) * (∑ m ∈ Ioc 0 B, w m) =
      1 + ∑ d ∈ Ioc 0 A, w d * (moebius d : R) * ∑ m ∈ Ioc (A / d) B, w m := by
  have h := inverse_rectangle_boundary (twist w (moebius : ArithmeticFunction R))
    (twist w zeta) (twisted_moebius_inverse w) hA hAB
  simp_rw [sum_twist_zeta] at h
  simpa only [twist, coe_mk, intCoe_apply] using h

theorem twisted_rectangle_boundary_at (w : ℕ →* R) {K A B : ℕ}
    (hK : 1 ≤ K) (hKA : K ≤ A) (hKB : K ≤ B) :
    (∑ d ∈ Ioc 0 A, w d * (moebius d : R)) * (∑ m ∈ Ioc 0 B, w m) =
      1 + ∑ d ∈ Ioc 0 A, w d * (moebius d : R) * ∑ m ∈ Ioc (K / d) B, w m := by
  have h := inverse_rectangle_boundary_at (twist w (moebius : ArithmeticFunction R))
    (twist w zeta) (twisted_moebius_inverse w) hK hKA hKB
  simp_rw [sum_twist_zeta] at h
  simpa only [twist, coe_mk, intCoe_apply] using h

theorem twisted_rectangle_boundary_min (w : ℕ →* R) {A B : ℕ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) :
    (∑ d ∈ Ioc 0 A, w d * (moebius d : R)) * (∑ m ∈ Ioc 0 B, w m) =
      1 + ∑ d ∈ Ioc 0 A, w d * (moebius d : R) * ∑ m ∈ Ioc (min A B / d) B, w m :=
  twisted_rectangle_boundary_at w (le_min hA hB) (min_le_left A B) (min_le_right A B)

theorem product_norm_sq_le_boundary {z w t : ℂ} (h : z * w = 1 + t) :
    ‖z‖ ^ 2 * ‖w‖ ^ 2 ≤ 2 + 2 * ‖t‖ ^ 2 := by
  have hn := norm_add_le (1 : ℂ) t
  rw [← h, norm_mul, norm_one] at hn
  have ht := norm_nonneg t
  have hzw := mul_nonneg (norm_nonneg z) (norm_nonneg w)
  nlinarith [sq_nonneg (‖t‖ - 1)]

theorem mixed_moment_le_boundary {ι : Type*} (S : Finset ι) (A B T : ι → ℂ)
    (h : ∀ i ∈ S, A i * B i = 1 + T i) :
    (∑ i ∈ S, ‖A i‖ ^ 2 * ‖B i‖ ^ 2) ≤
      2 * S.card + 2 * ∑ i ∈ S, ‖T i‖ ^ 2 := by
  calc
    _ ≤ ∑ i ∈ S, (2 + 2 * ‖T i‖ ^ 2) :=
      sum_le_sum fun i hi => product_norm_sq_le_boundary (h i hi)
    _ = _ := by simp [sum_add_distrib, mul_sum]; ring

end DetectorIdentity

#print axioms DetectorIdentity.twisted_moebius_inverse
#print axioms DetectorIdentity.inverse_rectangle_boundary
#print axioms DetectorIdentity.twisted_rectangle_boundary

#print axioms DetectorIdentity.mixed_moment_le_boundary

#print axioms DetectorIdentity.twisted_rectangle_boundary_at
#print axioms DetectorIdentity.twisted_rectangle_boundary_min
