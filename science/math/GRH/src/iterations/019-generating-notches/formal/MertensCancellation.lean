import RH.F001BwdNative
import Mathlib.Tactic

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace RH.MertensCancellation

open RH.F001Bwd

theorem abs_mertens_le (N : ℕ) : |M N| ≤ (N : ℤ) := by
  calc
    |M N| ≤ ∑ n ∈ Icc 1 N, |μ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Icc 1 N, (1 : ℤ) :=
      Finset.sum_le_sum fun n _ => ArithmeticFunction.abs_moebius_le_one
    _ = (N : ℤ) := by simp

theorem native_case_one : ∀ N : ℕ, M N ^ (2 * 1) ≤ (1 : ℤ) * (N : ℤ) ^ (1 + 2) := by
  intro N
  have hb := abs_mertens_le N
  have hsq : M N ^ 2 ≤ (N : ℤ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (M N)) hb 2
  have hn : (N : ℤ) ^ 2 ≤ (N : ℤ) ^ 3 := by
    rcases N with _ | N
    · norm_num
    · have hN : (1 : ℤ) ≤ (N + 1 : ℕ) := by omega
      nlinarith [sq_nonneg ((N + 1 : ℕ) : ℤ)]
  norm_num only [Nat.reduceAdd, Nat.reduceMul, one_mul]
  exact hsq.trans hn

theorem native_case_two : ∀ N : ℕ, M N ^ (2 * 2) ≤ (1 : ℤ) * (N : ℤ) ^ (2 + 2) := by
  intro N
  have hb := abs_mertens_le N
  have hsq : M N ^ 2 ≤ (N : ℤ) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (M N)) hb 2
  have h := pow_le_pow_left₀ (sq_nonneg (M N)) hsq 2
  simpa only [← pow_mul, Nat.reduceAdd, Nat.reduceMul, one_mul] using h

def diagonal (N : ℕ) : ℤ := ∑ n ∈ Icc 1 N, (μ n) ^ 2

def offDiagonal (N : ℕ) : ℤ :=
  ∑ n ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).erase n, μ n * μ m

theorem square_decomposition (N : ℕ) : M N ^ 2 = diagonal N + offDiagonal N := by
  have hinner (n : ℕ) (hn : n ∈ Icc 1 N) :
      (μ n) ^ 2 + (∑ m ∈ (Icc 1 N).erase n, μ n * μ m) =
        ∑ m ∈ Icc 1 N, μ n * μ m := by
    rw [add_comm, pow_two]
    exact Finset.sum_erase_add _ _ hn
  rw [diagonal, offDiagonal, ← sum_add_distrib, sum_congr rfl hinner]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, M, pow_two]

theorem diagonal_nonneg (N : ℕ) : 0 ≤ diagonal N :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem diagonal_le (N : ℕ) : diagonal N ≤ (N : ℤ) := by
  calc
    diagonal N ≤ ∑ _n ∈ Icc 1 N, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro n _
      have h := ArithmeticFunction.abs_moebius_le_one (n := n)
      have hl := (abs_le.mp h).1
      have hu := (abs_le.mp h).2
      nlinarith
    _ = (N : ℤ) := by simp

theorem offDiagonal_lower (N : ℕ) : -(N : ℤ) ≤ offDiagonal N := by
  have h := square_decomposition N
  have hd := diagonal_le N
  nlinarith [sq_nonneg (M N)]

def CorrelationBound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    (offDiagonal N : ℝ) ≤ C * (N : ℝ) ^ (1 + δ)

theorem mertensNative_of_correlationBound (h : CorrelationBound) : MertensNative := by
  apply mertensNative_iff_real.mpr
  intro ε hε
  obtain ⟨C, hC, hb⟩ := h (2 * ε) (by positivity)
  refine ⟨Real.sqrt (C + 1), ?_⟩
  intro N hN
  have hNreal : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hd : (diagonal N : ℝ) ≤ N := by exact_mod_cast diagonal_le N
  have heq : (M N : ℝ) ^ 2 = (diagonal N : ℝ) + (offDiagonal N : ℝ) := by
    exact_mod_cast square_decomposition N
  have hp : (N : ℝ) ≤ (N : ℝ) ^ (1 + 2 * ε) := by
    calc
      (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hNreal (by linarith)
  have hsq : (M N : ℝ) ^ 2 ≤ (C + 1) * (N : ℝ) ^ (1 + 2 * ε) := by
    nlinarith [hb N hN]
  have hpow : ((N : ℝ) ^ ((1 : ℝ) / 2 + ε)) ^ 2 = (N : ℝ) ^ (1 + 2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1
    ring
  apply (sq_le_sq₀ (abs_nonneg (M N : ℝ)) (by positivity :
    0 ≤ Real.sqrt (C + 1) * (N : ℝ) ^ ((1 : ℝ) / 2 + ε))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ C + 1), hpow]
  exact hsq

theorem correlationBound_of_mertensNative (h : MertensNative) : CorrelationBound := by
  intro δ hδ
  obtain ⟨C, hb⟩ := mertensNative_iff_real.mp h (δ / 2) (by positivity)
  refine ⟨C ^ 2, sq_nonneg C, ?_⟩
  intro N hN
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hpow : ((N : ℝ) ^ ((1 : ℝ) / 2 + δ / 2)) ^ 2 = (N : ℝ) ^ (1 + δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0]
    congr 1
    ring
  have hsq := pow_le_pow_left₀ (abs_nonneg (M N : ℝ)) (hb N hN) 2
  rw [sq_abs, mul_pow, hpow] at hsq
  have hd : (0 : ℝ) ≤ diagonal N := by exact_mod_cast diagonal_nonneg N
  have heq : (M N : ℝ) ^ 2 = (diagonal N : ℝ) + (offDiagonal N : ℝ) := by
    exact_mod_cast square_decomposition N
  linarith

theorem mertensNative_iff_correlationBound : MertensNative ↔ CorrelationBound :=
  ⟨correlationBound_of_mertensNative, mertensNative_of_correlationBound⟩

theorem first_missing_case_of_native (h : MertensNative) :
    ∃ C : ℕ, ∀ N : ℕ, M N ^ 6 ≤ (C : ℤ) * (N : ℤ) ^ 5 := by
  simpa using h 3 (by norm_num)

#print axioms abs_mertens_le
#print axioms native_case_one
#print axioms native_case_two
#print axioms square_decomposition
#print axioms diagonal_nonneg
#print axioms diagonal_le
#print axioms offDiagonal_lower
#print axioms mertensNative_of_correlationBound
#print axioms correlationBound_of_mertensNative
#print axioms mertensNative_iff_correlationBound
#print axioms first_missing_case_of_native

end RH.MertensCancellation

namespace RH.MertensMoments

open RH.F001Bwd

theorem mertens_succ (N : ℕ) : M (N + 1) = M N + μ (N + 1) := by
  exact Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1) _

theorem natAbs_moebius_le_one (n : ℕ) : (μ n).natAbs ≤ 1 := by
  have h := ArithmeticFunction.abs_moebius_le_one (n := n)
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem natAbs_mertens_le_succ (N : ℕ) :
    (M N).natAbs ≤ 1 + (M (N + 1)).natAbs := by
  calc
    (M N).natAbs = (M (N + 1) - μ (N + 1)).natAbs := by rw [mertens_succ]; simp
    _ ≤ (M (N + 1)).natAbs + (μ (N + 1)).natAbs := Int.natAbs_sub_le _ _
    _ ≤ 1 + (M (N + 1)).natAbs := by have := natAbs_moebius_le_one (N + 1); omega

theorem peak_persistence (N j : ℕ) :
    (M N).natAbs ≤ j + (M (N + j)).natAbs := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := natAbs_mertens_le_succ (N + j)
    simpa only [Nat.add_assoc] using (show (M N).natAbs ≤ j + 1 + (M (N + j + 1)).natAbs by omega)

def moment (p X : ℕ) : ℕ := ∑ n ∈ Icc 1 X, (M n).natAbs ^ p

theorem peak_to_moment (N p : ℕ) (hN : 1 ≤ N) :
    (M N).natAbs ^ (p + 1) ≤ 2 ^ (p + 1) * moment p (2 * N) := by
  let H := (M N).natAbs
  let h := (H + 1) / 2
  have hHN : H ≤ N := by
    have hb := RH.MertensCancellation.abs_mertens_le N
    rw [← Int.natCast_natAbs] at hb
    exact_mod_cast hb
  have hHh : H ≤ 2 * h := by dsimp [h]; omega
  have hhH : h ≤ H := by dsimp [h]; omega
  have hlocal (j : ℕ) (hj : j ∈ range h) : H ≤ 2 * (M (N + j)).natAbs := by
    have hp := peak_persistence N j
    have hjh := Finset.mem_range.mp hj
    have hhalf : 2 * j ≤ H := by dsimp [h] at hjh; omega
    dsimp [H] at *
    omega
  have hsum : h * H ^ p ≤ 2 ^ p * ∑ j ∈ range h, (M (N + j)).natAbs ^ p := by
    have hp := Finset.sum_le_sum fun j hj => Nat.pow_le_pow_left (hlocal j hj) p
    simpa only [mul_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id,
      ← Finset.mul_sum] using hp
  have hsubset : (range h).image (fun j => N + j) ⊆ Icc 1 (2 * N) := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hjh := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have htotal : (∑ j ∈ range h, (M (N + j)).natAbs ^ p) ≤ moment p (2 * N) := by
    have himage : (∑ n ∈ (range h).image (fun j => N + j), (M n).natAbs ^ p) =
        ∑ j ∈ range h, (M (N + j)).natAbs ^ p := by
      rw [Finset.sum_image]
      intro i hi j hj hij
      exact Nat.add_left_cancel hij
    rw [← himage]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intro _ _ _; exact Nat.zero_le _)
  change H ^ (p + 1) ≤ _
  calc
    H ^ (p + 1) = H * H ^ p := by rw [pow_succ]; ring
    _ ≤ (2 * h) * H ^ p := Nat.mul_le_mul_right _ hHh
    _ = 2 * (h * H ^ p) := by ring
    _ ≤ 2 * (2 ^ p * ∑ j ∈ range h, (M (N + j)).natAbs ^ p) := Nat.mul_le_mul_left _ hsum
    _ ≤ 2 * (2 ^ p * moment p (2 * N)) := by gcongr
    _ = 2 ^ (p + 1) * moment p (2 * N) := by rw [pow_succ]; ring

#print axioms mertens_succ
#print axioms natAbs_moebius_le_one
#print axioms natAbs_mertens_le_succ
#print axioms peak_persistence
#print axioms peak_to_moment

end RH.MertensMoments
