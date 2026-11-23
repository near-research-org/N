import IntervalBound
import Mathlib.Analysis.Complex.ExponentialBounds

set_option maxHeartbeats 0

namespace PrimeSquare

open Real

theorem interval_prime_count_tail (K t n : ℕ) (ht : 14 ≤ t)
    (hbase : 6 * t * K ≤ 2 ^ t) (hn : 2 ^ t ≤ 2 * n) :
    K ≤ intervalPrimeCount n := by
  have hpow : 16384 ≤ 2 ^ t := by
    calc
      16384 = 2 ^ (14 : ℕ) := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  have hnlarge : 8192 ≤ n := by omega
  have hPpos : 0 < (((2 ^ t : ℕ) : ℝ)) := by positivity
  have hnpos : 0 < 2 * (n : ℝ) := by exact_mod_cast (show 0 < 2 * n by omega)
  have hPbound : exp 1 ≤ ((2 ^ t : ℕ) : ℝ) := by
    have hp : (16384 : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hpow
    linarith [exp_one_lt_three]
  have hle : ((2 ^ t : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hn
  have hmono := log_div_self_antitoneOn hPbound (hPbound.trans hle) hle
  have hlog2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
  have hbaseR : (6 : ℝ) * t * K ≤ ((2 ^ t : ℕ) : ℝ) := by exact_mod_cast hbase
  have hlogP : log ((2 ^ t : ℕ) : ℝ) = (t : ℝ) * log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have hratio : (K : ℝ) * (log ((2 ^ t : ℕ) : ℝ) / ((2 ^ t : ℕ) : ℝ)) ≤ log 2 / 6 := by
    rw [hlogP, ← mul_div_assoc]
    apply (div_le_iff₀ hPpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right hbaseR hlog2]
  have hscaled := (mul_le_mul_of_nonneg_left hmono (show (0 : ℝ) ≤ K by positivity)).trans hratio
  rw [← mul_div_assoc] at hscaled
  have hsize := (div_le_iff₀ hnpos).mp hscaled
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    have h := log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  have hcount := interval_prime_count_log_lower n hnlarge
  rw [hlog4] at hcount
  have hstrict : (K : ℝ) * log (2 * (n : ℝ)) <
      (intervalPrimeCount n : ℝ) * log (2 * (n : ℝ)) := by
    nlinarith
  have hlogpos : 0 < log (2 * (n : ℝ)) := by
    apply log_pos
    exact_mod_cast (show 1 < 2 * n by omega)
  have hK := (mul_lt_mul_iff_left₀ hlogpos).mp hstrict
  exact_mod_cast hK.le

theorem upper_half_primes_tail (K t M : ℕ) (ht : 14 ≤ t)
    (hbase : 6 * t * K ≤ 2 ^ t) (hM : 2 ^ t ≤ M) :
    K ≤ (upperHalfPrimes M).card := by
  have hp : 2 ^ t = 2 * 2 ^ (t - 1) := by
    nth_rw 1 [show t = (t - 1) + 1 by omega]
    rw [pow_succ, Nat.mul_comm]
  have hn : 2 ^ t ≤ 2 * (M / 2) := by omega
  exact (interval_prime_count_tail K t (M / 2) ht hbase hn).trans
    (intervalPrimeCount_le_upperHalfPrimes M)

#print axioms interval_prime_count_tail
#print axioms upper_half_primes_tail

end PrimeSquare
