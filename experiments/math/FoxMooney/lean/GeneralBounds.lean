import IntervalBound
import GeneralModel

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace PrimeSquare

open Real

theorem log128_ge_one : 1 ≤ log (128 : ℝ) := by
  have h := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have he : log (128 : ℝ) = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, log_pow]
    norm_num
  norm_num at h
  rw [he]
  linarith

theorem q_log_four_gt (q : ℝ) (hq : 128 ≤ q) : 36 * log q < q * log 4 := by
  have hqpos : 0 < q := by linarith
  have h128 : exp 1 ≤ (128 : ℝ) :=
    (le_log_iff_exp_le (by norm_num)).mp log128_ge_one
  have hmono := log_div_self_antitoneOn h128 (h128.trans hq) hq
  have hcross := (div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 128)).mp hmono
  have hl128 : log (128 : ℝ) = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, log_pow]
    norm_num
  have hl4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
    norm_num
  have hqp : 0 < q * log 2 := mul_pos hqpos (log_pos (by norm_num))
  rw [hl128] at hcross
  rw [hl4]
  nlinarith

theorem logarithmic_capacity (q k x : ℝ) (hq : 128 ≤ q) (hk : 1 ≤ k)
    (hkq : k ≤ q ^ 2) (hx : q * k ≤ x) :
    12 * k * log x < x * log 4 := by
  have hqpos : 0 < q := by linarith
  have hkpos : 0 < k := by linarith
  have hypos : 0 < q * k := mul_pos hqpos hkpos
  have hxpos : 0 < x := hypos.trans_le hx
  have hy128 : 128 ≤ q * k := by nlinarith
  have hexp : exp 1 ≤ q * k :=
    ((le_log_iff_exp_le (by norm_num : (0 : ℝ) < 128)).mp log128_ge_one).trans hy128
  have hmono := log_div_self_antitoneOn hexp (hexp.trans hx) hx
  have hcross := (div_le_div_iff₀ hxpos hypos).mp hmono
  have hqk : q * k ≤ q ^ 3 := by nlinarith
  have hlogs : log (q * k) ≤ 3 * log q := by
    have h := log_le_log hypos hqk
    rw [log_pow] at h
    norm_num at h
    exact h
  have hbase : 12 * log (q * k) < q * log 4 := by
    have h := q_log_four_gt q hq
    linarith
  have hmul := mul_lt_mul_of_pos_left hbase hxpos
  have hfinal : q * (12 * k * log x) < q * (x * log 4) := by
    nlinarith [hcross]
  exact (mul_lt_mul_iff_right₀ hqpos).mp hfinal

theorem upper_half_enough_large_q (p q : ℕ) (hp : 2 ≤ p) (hq : 128 ≤ q) :
    min (q ^ 2 - 2) (p + q - 3) ≤
      (upperHalfPrimes (q * (p + q - 1) - 1)).card := by
  let M := q * (p + q - 1) - 1
  let k := min (q ^ 2 - 2) (p + q - 3)
  let n := M / 2
  have hprod : 128 * 129 ≤ q * (p + q - 1) :=
    Nat.mul_le_mul hq (by omega)
  have hM : M + 1 = q * (p + q - 1) := by
    dsimp [M]
    omega
  have hn : 8192 ≤ n := by dsimp [n]; omega
  have hq2 : 4 ≤ q ^ 2 := by nlinarith
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hkq : k ≤ q ^ 2 := (min_le_left _ _).trans (Nat.sub_le _ _)
  have hkt : k + 2 ≤ p + q - 1 := by
    have h := min_le_right (q ^ 2 - 2) (p + q - 3)
    dsimp [k]
    omega
  have hMbig : q * k + 2 * q ≤ M + 1 := by
    have h := Nat.mul_le_mul_left q hkt
    nlinarith
  have hqn : q * k ≤ 2 * n := by
    dsimp [n]
    omega
  have hcapacity := logarithmic_capacity (q : ℝ) (k : ℝ) (2 * (n : ℝ))
    (by exact_mod_cast hq) (by exact_mod_cast hk1) (by exact_mod_cast hkq)
    (by exact_mod_cast hqn)
  have hlower := interval_prime_count_log_lower n hn
  have hlogpos : 0 < log (2 * (n : ℝ)) := by
    apply log_pos
    exact_mod_cast (show 1 < 2 * n by omega)
  have hcount : (k : ℝ) < intervalPrimeCount n := by
    apply (mul_lt_mul_iff_left₀ hlogpos).mp
    nlinarith
  have hkcount : k ≤ intervalPrimeCount n := by exact_mod_cast hcount.le
  exact hkcount.trans (intervalPrimeCount_le_upperHalfPrimes M)

theorem general_size_upper_half_enough (p q : ℕ) (hp : 2 ≤ p) (hq : 128 ≤ q) :
    min (q ^ 2 - 2) (p + q - 3) ≤ (upperHalfPrimes (General.size p q)).card := by
  have he : General.size p q = q * (p + q - 1) - 1 := by
    rw [General.size_eq p q (by omega)]
    have ht : p + q - 1 = (p - 1) + q := by omega
    rw [ht]
    congr 1
    ring
  rw [he]
  exact upper_half_enough_large_q p q hp hq

#print axioms upper_half_enough_large_q
#print axioms general_size_upper_half_enough

end PrimeSquare
