import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace FTM.MertensTransform

open Finset ArithmeticFunction

noncomputable def divide (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => f n / (n : ℝ), by simp⟩

@[simp] theorem divide_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    divide f n = f n / (n : ℝ) := rfl

theorem divide_mul (f g : ArithmeticFunction ℝ) :
    divide (f * g) = divide f * divide g := by
  ext n
  simp only [divide_apply, ArithmeticFunction.mul_apply]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  rw [div_mul_div_comm, ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hx).1]

@[simp] theorem divide_one : divide (1 : ArithmeticFunction ℝ) = 1 := by
  ext n
  by_cases hn : n = 1
  · simp [divide, hn]
  · simp [divide, ArithmeticFunction.one_apply, hn]

noncomputable def harmonicWeight : ArithmeticFunction ℝ := divide (ArithmeticFunction.zeta : ArithmeticFunction ℝ)

noncomputable def inverseWeight : ArithmeticFunction ℝ := divide (ArithmeticFunction.moebius : ArithmeticFunction ℝ)

theorem weights_inverse : inverseWeight * harmonicWeight = 1 := by
  rw [inverseWeight, harmonicWeight, ← divide_mul, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    divide_one]

noncomputable def partialSum (f : ArithmeticFunction ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, f n

noncomputable def M (N : ℕ) : ℝ := partialSum (ArithmeticFunction.moebius : ArithmeticFunction ℝ) N

noncomputable def T (N : ℕ) : ℝ :=
  partialSum (harmonicWeight * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) N

theorem forward (N : ℕ) :
    T N = ∑ j ∈ Ioc 0 N, M (N / j) / (j : ℝ) := by
  rw [T, partialSum, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : j ≠ 0 := (Finset.mem_Ioc.mp hj).1.ne'
  simp [harmonicWeight, divide_apply, hj0, M, partialSum, div_eq_mul_inv,
    mul_comm]

theorem inverse (N : ℕ) :
    M N = ∑ j ∈ Ioc 0 N, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ) * T (N / j) := by
  have recovered : inverseWeight *
      (harmonicWeight * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) =
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) := by
    rw [← mul_assoc, weights_inverse, one_mul]
  rw [M, ← recovered, partialSum, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  rfl

theorem coefficient (n : ℕ) :
    (harmonicWeight * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)) n =
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * d) / (n : ℝ) := by
  rw [ArithmeticFunction.mul_apply]
  change (∑ x ∈ n.divisorsAntidiagonal, harmonicWeight x.1 * (ArithmeticFunction.moebius x.2 : ℝ)) = _
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => harmonicWeight a * (ArithmeticFunction.moebius b : ℝ))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hquot : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
    (Nat.mem_divisors.mp hd).1) (Nat.pos_of_ne_zero hd0)).ne'
  have product : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  simp only [harmonicWeight, divide_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne hquot, Nat.cast_one]
  have dn : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have qn : ((n / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hquot
  rw [← product]
  field_simp

theorem divisor_form (N : ℕ) :
    T N = ∑ n ∈ Ioc 0 N,
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * d) / (n : ℝ) := by
  simp only [T, partialSum, coefficient]

def PowerBound (F : ℕ → ℝ) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → |F N| ≤ C * (N : ℝ) ^ α

theorem transform_powerBound {F : ℕ → ℝ} {α : ℝ} (hα : 0 < α)
    (hF : PowerBound F α) (w : ℕ → ℝ) (hw : ∀ j : ℕ, 0 < j → |w j| ≤ 1 / (j : ℝ)) :
    PowerBound (fun N => ∑ j ∈ Ioc 0 N, w j * F (N / j)) α := by
  obtain ⟨C, hC, hbound⟩ := hF
  let b : ℕ → ℝ := fun j => 1 / (j : ℝ) ^ (α + 1)
  have hb : Summable b := by
    simpa only [b, one_div] using (Real.summable_nat_rpow_inv.mpr (show 1 < α + 1 by linarith))
  have hb0 (j : ℕ) : 0 ≤ b j := by dsimp [b]; positivity
  refine ⟨C * ∑' j, b j, mul_nonneg hC (tsum_nonneg hb0), ?_⟩
  intro N hN
  calc
    |∑ j ∈ Ioc 0 N, w j * F (N / j)| ≤
        ∑ j ∈ Ioc 0 N, |w j * F (N / j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Ioc 0 N, C * (N : ℝ) ^ α * b j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjp : 0 < j := (Finset.mem_Ioc.mp hj).1
      have hjle : j ≤ N := (Finset.mem_Ioc.mp hj).2
      have hjR : (0 : ℝ) < j := by exact_mod_cast hjp
      have hquot : 0 < N / j := Nat.div_pos hjle hjp
      calc
        |w j * F (N / j)| = |w j| * |F (N / j)| := abs_mul _ _
        _ ≤ (1 / (j : ℝ)) * (C * ((N / j : ℕ) : ℝ) ^ α) :=
          mul_le_mul (hw j hjp) (hbound (N / j) hquot) (abs_nonneg _) (by positivity)
        _ ≤ (1 / (j : ℝ)) * (C * ((N : ℝ) / j) ^ α) := by
          gcongr
          exact Nat.cast_div_le
        _ = C * (N : ℝ) ^ α * b j := by
          dsimp [b]
          rw [Real.div_rpow (by positivity) hjR.le, Real.rpow_add hjR, Real.rpow_one]
          ring
    _ = C * (N : ℝ) ^ α * ∑ j ∈ Ioc 0 N, b j := (Finset.mul_sum ..).symm
    _ ≤ C * (N : ℝ) ^ α * ∑' j, b j :=
      mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ (fun j _ => hb0 j)) (by positivity)
    _ = (C * ∑' j, b j) * (N : ℝ) ^ α := by ring

theorem powerBound_iff {α : ℝ} (hα : 0 < α) : PowerBound M α ↔ PowerBound T α := by
  have w1 : ∀ j : ℕ, 0 < j → |1 / (j : ℝ)| ≤ 1 / (j : ℝ) := by
    intro j hj
    rw [abs_of_nonneg (by positivity)]
  have wμ : ∀ j : ℕ, 0 < j → |(ArithmeticFunction.moebius j : ℝ) / (j : ℝ)| ≤ 1 / (j : ℝ) := by
    intro j hj
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    rw [abs_div, abs_of_pos hjR]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := j))
  constructor
  · intro h
    have htransfer := transform_powerBound hα h (fun j => 1 / (j : ℝ)) w1
    have eqT : (fun N : ℕ => ∑ j ∈ Ioc 0 N, (1 / (j : ℝ)) * M (N / j)) = T := by
      funext N
      rw [forward]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rwa [eqT] at htransfer
  · intro h
    have htransfer := transform_powerBound hα h (fun j => (ArithmeticFunction.moebius j : ℝ) / (j : ℝ)) wμ
    have eqM : (fun N : ℕ => ∑ j ∈ Ioc 0 N, (ArithmeticFunction.moebius j : ℝ) / (j : ℝ) * T (N / j)) = M := by
      funext N
      exact (inverse N).symm
    rwa [eqM] at htransfer

#print axioms forward
#print axioms inverse
#print axioms divisor_form
#print axioms powerBound_iff

end FTM.MertensTransform
