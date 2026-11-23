import FTN

/-! Deterministic cancellation in the actual growing FTN history.
Odd m cancels against 2m; multiples of four carry zero spin. The only
unpaired terms are odd ticks in the upper half of the interval. This is a
proved cancellation mechanism, weaker than the needed power-saving bound.
-/
namespace Benchmarks.ArithmeticCancellation
open Finset ArithmeticFunction

theorem moebius_twice (m : ℕ) :
    moebius (2 * m) = if Odd m then -moebius m else 0 := by
  by_cases ho : Odd m
  · rw [if_pos ho]
    have hc : Nat.Coprime 2 m := Nat.coprime_two_left.mpr ho
    rw [isMultiplicative_moebius.map_mul_of_coprime hc,
      moebius_apply_prime (by decide : Nat.Prime 2)]
    ring
  · rw [if_neg ho]
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    have hd : 2 ∣ m := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
    have h4 : 2 * 2 ∣ 2 * m := Nat.mul_dvd_mul_left 2 hd
    have hu := hs 2 h4
    norm_num at hu

noncomputable def oddPrefix (n : ℕ) : ℤ :=
  ∑ k ∈ Icc 1 n, if Odd k then moebius k else 0

/-- Exact cancellation removes every paired tick, with no randomness assumption. -/
theorem walk_eq_odd_prefix_difference (n : ℕ) :
    N.walk n = oddPrefix n - oddPrefix (n / 2) := by
  rw [N.walk_eq_moebius]
  have heven : (∑ k ∈ Icc 1 n, if 2 ∣ k then moebius k else 0) =
      -oddPrefix (n / 2) := by
    rw [N.sum_multiples (fun k => moebius k) (by decide : 0 < 2)]
    simp_rw [moebius_twice]
    unfold oddPrefix
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    split_ifs <;> simp
  have hsplit : (∑ k ∈ Icc 1 n, moebius k) = oddPrefix n +
      ∑ k ∈ Icc 1 n, if 2 ∣ k then moebius k else 0 := by
    unfold oddPrefix
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    by_cases ho : Odd k
    · have hn : ¬ 2 ∣ k := by
        intro hd
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
      simp [ho, hn]
    · have hd : 2 ∣ k := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)
      simp [ho, hd]
  rw [hsplit, heven]
  ring

/-- The actual accumulated force is supported on unpaired odd ticks in the
upper half interval after exact cancellation. -/
theorem walk_eq_odd_upper_half (n : ℕ) :
    N.walk n = ∑ k ∈ (Ioc (n / 2) n).filter Odd, moebius k := by
  have hu : Icc 1 n = Icc 1 (n / 2) ∪ Ioc (n / 2) n := by
    ext k
    simp only [mem_Icc, mem_union, mem_Ioc]
    have := Nat.div_le_self n 2
    omega
  have hd : Disjoint (Icc 1 (n / 2)) (Ioc (n / 2) n) := by
    apply Finset.disjoint_left.mpr
    intro k hk hl
    simp only [mem_Icc, mem_Ioc] at hk hl
    omega
  rw [walk_eq_odd_prefix_difference]
  unfold oddPrefix
  rw [hu, sum_union hd, add_sub_cancel_left, sum_filter]

theorem odd_upper_half_card_le (n : ℕ) :
    ((Ioc (n / 2) n).filter Odd).card ≤ n / 4 + 1 := by
  have hcard : ((Ioc (n / 2) n).filter Odd).card ≤
      (Icc ((n / 2 + 1) / 2) (n / 2)).card := by
    apply card_le_card_of_injOn (fun k => k / 2)
    · intro k hk
      simp only [mem_coe, mem_filter, mem_Ioc] at hk
      simp only [mem_coe, mem_Icc]
      omega
    · intro a ha b hb hab
      change a / 2 = b / 2 at hab
      simp only [mem_coe, mem_filter, mem_Ioc] at ha hb
      have ha1 := Nat.odd_iff.mp ha.2
      have hb1 := Nat.odd_iff.mp hb.2
      omega
  simp only [Nat.card_Icc] at hcard
  omega

/-- A genuine unconditional cancellation bound for the unchanged growing FTN
run. Its exponent is still one; no RH-strength power saving is claimed. -/
theorem tickForce_quarter_bound (n : ℕ) :
    |N.tickForce n| ≤ (n / 4 + 1 : ℕ) := by
  rw [N.tickForce_eq_walk, walk_eq_odd_upper_half]
  calc
    |∑ k ∈ (Ioc (n / 2) n).filter Odd, moebius k|
        ≤ ∑ k ∈ (Ioc (n / 2) n).filter Odd, |moebius k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ (Ioc (n / 2) n).filter Odd, (1 : ℤ) :=
      sum_le_sum fun k _ => abs_moebius_le_one
    _ = (((Ioc (n / 2) n).filter Odd).card : ℤ) := by simp
    _ ≤ (n / 4 + 1 : ℕ) := by exact_mod_cast odd_upper_half_card_le n

end Benchmarks.ArithmeticCancellation

#print axioms Benchmarks.ArithmeticCancellation.moebius_twice
#print axioms Benchmarks.ArithmeticCancellation.walk_eq_odd_prefix_difference
#print axioms Benchmarks.ArithmeticCancellation.walk_eq_odd_upper_half
#print axioms Benchmarks.ArithmeticCancellation.odd_upper_half_card_le
#print axioms Benchmarks.ArithmeticCancellation.tickForce_quarter_bound
