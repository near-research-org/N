import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 0

namespace PrimeSquare

open Real
open scoped Finset

def intervalPrimeCount (n : ℕ) : ℕ := ((Nat.primesLE (2 * n)).filter (n < ·)).card

open Nat in
theorem centralBinom_le_with_interval_count (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) *
      (2*n) ^ intervalPrimeCount n := by
  let S := Nat.primesLE (2*n)
  let f := fun p => p ^ n.centralBinom.factorization p
  have hpos : 0 < n := by omega
  have h2pos : 1 ≤ 2*n := by omega
  have hfactor : n.centralBinom = ∏ p ∈ S, f p := by
    rw [← n.prod_pow_factorization_centralBinom]
    symm
    change (∏ p ∈ (Finset.range (2*n+1)).filter Nat.Prime, f p) = _
    apply Finset.prod_filter_of_ne
    intro p _ hp
    contrapose hp
    simp only [f, factorization_eq_zero_of_not_prime _ hp, pow_zero]
  have hlow : (∏ p ∈ S.filter (· ≤ 2*n/3), f p) ≤
      (2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not (S.filter (· ≤ 2*n/3))
      (· ≤ Nat.sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ =>
        (show f p ≤ 2*n from pow_factorization_choose_le (by omega))).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ h2pos
      calc
        _ ≤ (Finset.Icc 1 (Nat.sqrt (2*n))).card := by
          apply Finset.card_le_card
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp, hsmall⟩
          have hprime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
          exact Finset.mem_Icc.mpr ⟨hprime.one_lt.le, hsmall⟩
        _ = Nat.sqrt (2*n) := by simp
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod fun p hp => (show f p ≤ p from ?_)).trans ?_
      · rcases Finset.mem_filter.mp hp with ⟨hp, hlarge⟩
        have hprime := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
        refine (pow_right_mono₀ hprime.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hlarge))
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp, _⟩
        rcases Finset.mem_filter.mp hp with ⟨hp, hsmall⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          (Nat.mem_primesLE.mp hp).2⟩
      · intro p hp _
        exact (Finset.mem_filter.mp hp).2.one_lt.le
  have htail : (∏ p ∈ S.filter (fun p => ¬p ≤ 2*n/3), f p) =
      ∏ p ∈ S.filter (n < ·), f p := by
    symm
    apply Finset.prod_subset
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp, hgt⟩
      exact Finset.mem_filter.mpr ⟨hp, by omega⟩
    · intro p hp hnot
      rcases Finset.mem_filter.mp hp with ⟨hp, hgt⟩
      have hle : p ≤ n := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hp, by omega⟩)
      dsimp [f]
      rw [factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle (by omega), pow_zero]
  have hhigh : (∏ p ∈ S.filter (n < ·), f p) ≤ (2*n) ^ intervalPrimeCount n := by
    calc
      _ ≤ ∏ p ∈ S.filter (n < ·), (2*n) := by
        apply Finset.prod_le_prod
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hp, hgt⟩
        rcases Nat.mem_primesLE.mp hp with ⟨hle, hprime⟩
        calc
          f p ≤ p := by
            refine (pow_right_mono₀ hprime.one_lt.le ?_).trans (pow_one p).le
            apply Nat.factorization_choose_le_one
            nlinarith
          _ ≤ 2*n := hle
      _ = _ := by simp [intervalPrimeCount, S]
  rw [hfactor, ← Finset.prod_filter_mul_prod_filter_not S (· ≤ 2*n/3), htail]
  exact mul_le_mul' hlow hhigh

theorem interval_overhead_le {x : ℝ} (hx : 8192 ≤ x) :
    log x + √(2 * x) * log (2 * x) ≤ log 4 / 6 * x := by
  let f : ℝ → ℝ := fun x => log x + √(2 * x) * log (2 * x) - log 4 / 6 * x
  have hf : ConcaveOn ℝ (Set.Ioi 0.5) f := by
    apply ConcaveOn.sub
    · apply ConcaveOn.add
      · exact strictConcaveOn_log_Ioi.concaveOn.subset
          (Set.Ioi_subset_Ioi (by norm_num)) (convex_Ioi 0.5)
      convert!
        ((strictConcaveOn_sqrt_mul_log_Ioi.concaveOn.comp_linearMap
          ((2 : ℝ) • LinearMap.id))) using 1
      ext x
      simp only [Set.mem_Ioi, Set.mem_preimage, LinearMap.smul_apply,
        LinearMap.id_coe, id_eq, smul_eq_mul]
      rw [← mul_lt_mul_iff_right₀ (two_pos)]
      norm_num
    apply ConvexOn.smul
    · exact div_nonneg (log_nonneg (by norm_num)) (by norm_num)
    · exact convexOn_id (convex_Ioi (0.5 : ℝ))
  have h18 : 0 ≤ f 18 := by
    have hs : √(2 * 18 : ℝ) = 6 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    have hl : log (4 : ℝ) ≤ log 18 := log_le_log (by norm_num) (by norm_num)
    have hl' : log (4 : ℝ) ≤ log 36 := log_le_log (by norm_num) (by norm_num)
    have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
    dsimp [f]
    rw [hs]
    norm_num only [show (2 * 18 : ℝ) = 36 by norm_num]
    nlinarith
  have h8192 : f 8192 ≤ 0 := by
    have hs : √(2 * 8192 : ℝ) = 128 :=
      (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr (by norm_num)
    have h2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
    have hlog1 : log (8192 : ℝ) = 13 * log 2 := by
      rw [show (8192 : ℝ) = 2 ^ (13 : ℕ) by norm_num, log_pow]
      norm_num
    have hlog2 : log (16384 : ℝ) = 14 * log 2 := by
      rw [show (16384 : ℝ) = 2 ^ (14 : ℕ) by norm_num, log_pow]
      norm_num
    have hlog4 : log (4 : ℝ) = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]
      norm_num
    dsimp [f]
    rw [hs]
    norm_num only [show (2 * 8192 : ℝ) = 16384 by norm_num]
    rw [hlog1, hlog2, hlog4]
    nlinarith
  have hfx : f x ≤ f 8192 :=
    hf.right_le_of_le_left'' (by norm_num : (0.5 : ℝ) < 18)
      (by linarith : (0.5 : ℝ) < x) (by norm_num : (18 : ℝ) < 8192)
      hx (h8192.trans h18)
  dsimp [f] at hfx h8192
  linarith

theorem interval_log_lower (n : ℕ) (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 4 <
      Real.log n + Real.sqrt (2*n) * Real.log (2*n) +
        (2*(n : ℝ)/3) * Real.log 4 +
        (intervalPrimeCount n : ℝ) * Real.log (2*n) := by
  have hnat := (Nat.four_pow_lt_mul_centralBinom n hn).trans_le
    (Nat.mul_le_mul_left n (centralBinom_le_with_interval_count n (by omega)))
  have hn0 : (0 : ℝ) < n := by positivity
  have h2n0 : (0 : ℝ) < 2*n := by positivity
  have hreal : (4 : ℝ) ^ n < (n : ℝ) *
      ((2 * (n : ℝ)) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) *
      (2 * (n : ℝ)) ^ intervalPrimeCount n) := by exact_mod_cast hnat
  have hlog := Real.log_lt_log (by positivity : (0 : ℝ) < 4 ^ n) hreal
  rw [Real.log_pow] at hlog
  have hrhs :
      Real.log ((n : ℝ) * ((2*n : ℝ) ^ Nat.sqrt (2*n) *
        4 ^ (2*n/3) * (2*n : ℝ) ^ intervalPrimeCount n)) =
      Real.log n + (Nat.sqrt (2*n) : ℝ) * Real.log (2*n) +
        ((2*n/3 : ℕ) : ℝ) * Real.log 4 +
        (intervalPrimeCount n : ℝ) * Real.log (2*n) := by
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow]
    ring
  rw [hrhs] at hlog
  apply hlog.trans_le
  have hfloor : ((2*n/3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) / 3 := by
    exact_mod_cast (Nat.cast_div_le (m := 2*n) (n := 3) (α := ℝ))
  have hsqrt : (Nat.sqrt (2*n) : ℝ) ≤ √(2 * (n : ℝ)) := by
    simpa using (Real.nat_sqrt_le_real_sqrt (a := 2*n))
  have h4 : 0 ≤ log (4 : ℝ) := log_nonneg (by norm_num)
  have h2n : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by norm_cast; omega)
  nlinarith

theorem interval_prime_count_log_lower (n : ℕ) (hn : 8192 ≤ n) :
    (n : ℝ) * log 4 / 6 < intervalPrimeCount n * log (2 * (n : ℝ)) := by
  have hlog := interval_log_lower n (by omega)
  have hover := interval_overhead_le (x := (n : ℝ)) (by exact_mod_cast hn)
  nlinarith

def upperHalfPrimes (M : ℕ) : Finset ℕ :=
  (Nat.primesLE M).filter (fun p => M < 2 * p)

theorem intervalPrimeCount_le_upperHalfPrimes (M : ℕ) :
    intervalPrimeCount (M / 2) ≤ (upperHalfPrimes M).card := by
  apply Finset.card_le_card
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp, hgt⟩
  rcases Nat.mem_primesLE.mp hp with ⟨hle, hprime⟩
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hprime⟩, by omega⟩

theorem upper_half_count_log_lower (M : ℕ) (hM : 16384 ≤ M) :
    ((M / 2 : ℕ) : ℝ) * log 4 / 6 < (upperHalfPrimes M).card * log M := by
  have h := interval_prime_count_log_lower (M / 2) (by omega)
  apply h.trans_le
  have hc := intervalPrimeCount_le_upperHalfPrimes M
  have hlog : log (2 * ((M / 2 : ℕ) : ℝ)) ≤ log M := by
    apply log_le_log
    · exact_mod_cast (show 0 < 2 * (M / 2) by omega)
    · exact_mod_cast (show 2 * (M / 2) ≤ M by omega)
  have hnonneg : 0 ≤ log (2 * ((M / 2 : ℕ) : ℝ)) := by
    apply log_nonneg
    exact_mod_cast (show 1 ≤ 2 * (M / 2) by omega)
  exact mul_le_mul (by exact_mod_cast hc) hlog hnonneg (by positivity)

theorem upper_half_primes_card_ge (M k : ℕ) (hM : 16384 ≤ M)
    (hsize : (k : ℝ) * log M ≤ ((M / 2 : ℕ) : ℝ) * log 4 / 6) :
    k ≤ (upperHalfPrimes M).card := by
  have h := hsize.trans_lt (upper_half_count_log_lower M hM)
  have hlog : 0 < log (M : ℝ) := log_pos (by exact_mod_cast (show 1 < M by omega))
  have hk : (k : ℝ) < ((upperHalfPrimes M).card : ℝ) :=
    (mul_lt_mul_iff_left₀ hlog).mp h
  exact_mod_cast hk.le

#print axioms interval_overhead_le
#print axioms centralBinom_le_with_interval_count
#print axioms interval_prime_count_log_lower
#print axioms upper_half_primes_card_ge

end PrimeSquare
