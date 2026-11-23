import FTN

namespace N
open Finset ArithmeticFunction Classical

/-- At a new prime factor the tick reading reverses. Repeating that factor kills it. -/
theorem spin_mul_prime_cancel {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    spin (p * n) = if p ∣ n then 0 else -spin n := by
  rw [spin_eq_moebius _ (Nat.mul_pos hp.pos hn), spin_eq_moebius _ hn]
  by_cases hd : p ∣ n
  · rw [if_pos hd, moebius_eq_zero_of_not_squarefree]
    intro hs
    have hsq : p ^ 2 ∣ p * n := by
      rw [pow_two]
      exact Nat.mul_dvd_mul_left p hd
    exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by simpa [pow_two] using hsq)
  · rw [if_neg hd, isMultiplicative_moebius.map_mul_of_coprime
      (hp.coprime_iff_not_dvd.mpr hd), moebius_apply_prime hp]
    ring

/-- All contributions divisible by p cancel the earlier contributions not divisible by p. -/
theorem walk_prime_cancellation {p : ℕ} (hp : p.Prime) (t : ℕ) :
    walk t = (∑ n ∈ Icc 1 t, if p ∣ n then 0 else spin n) -
      (∑ n ∈ Icc 1 (t / p), if p ∣ n then 0 else spin n) := by
  have hsplit : walk t = (∑ n ∈ Icc 1 t, if p ∣ n then spin n else 0) +
      (∑ n ∈ Icc 1 t, if p ∣ n then 0 else spin n) := by
    rw [← sum_add_distrib]
    unfold walk
    apply sum_congr rfl
    intro n hn
    split_ifs <;> simp
  rw [hsplit, sum_multiples spin hp.pos]
  have hmul : (∑ n ∈ Icc 1 (t / p), spin (p * n)) =
      -(∑ n ∈ Icc 1 (t / p), if p ∣ n then 0 else spin n) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro n hn
    rw [spin_mul_prime_cancel hp (mem_Icc.mp hn).1]
    split_ifs <;> simp
  rw [hmul]
  ring

/-- After exact cancellation only ticks in the final p-window, not divisible by p, remain. -/
theorem walk_eq_prime_window {p : ℕ} (hp : p.Prime) (t : ℕ) :
    walk t = ∑ n ∈ (Icc (t / p + 1) t).filter (fun n => ¬ p ∣ n), spin n := by
  rw [walk_prime_cancellation hp, sum_filter]
  have hunion : Icc 1 t = Icc 1 (t / p) ∪ Icc (t / p + 1) t := by
    ext n
    simp only [mem_Icc, mem_union]
    constructor
    · intro h
      by_cases hn : n ≤ t / p
      · exact Or.inl ⟨h.1, hn⟩
      · exact Or.inr ⟨Nat.succ_le_of_lt (lt_of_not_ge hn), h.2⟩
    · intro h
      rcases h with h | h
      · exact ⟨h.1, h.2.trans (Nat.div_le_self t p)⟩
      · exact ⟨(Nat.succ_le_succ (Nat.zero_le _)).trans h.1, h.2⟩
  have hdis : Disjoint (Icc 1 (t / p)) (Icc (t / p + 1) t) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_Icc] at h1 h2
    omega
  rw [hunion, sum_union hdis]
  have heq : (∑ n ∈ Icc (t / p + 1) t, if p ∣ n then 0 else spin n) =
      ∑ n ∈ Icc (t / p + 1) t, if ¬p ∣ n then spin n else 0 := by
    apply sum_congr rfl
    intro n _
    split_ifs <;> simp_all
  rw [heq]
  ring

/-- The full force equals the contribution of late ticks at which spin 2 is away from home.
All paired earlier contributions have been cancelled exactly. -/
theorem walk_eq_last_half_away_from_two (t : ℕ) :
    walk t = ∑ n ∈ (Icc (t / 2 + 1) t).filter (fun n : ℕ => ¬ Home 2 (n : ℝ)), spin n := by
  rw [walk_eq_prime_window Nat.prime_two]
  congr 1
  ext n
  simp only [mem_filter, home_iff (by norm_num : 0 < (2 : ℕ)) n]

end N

#print axioms N.walk_eq_last_half_away_from_two
