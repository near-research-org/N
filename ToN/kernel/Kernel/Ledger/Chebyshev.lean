import Kernel.Ledger.Adelic

/-! Primes between `n` and `2n` pay into the central binomial coefficient. -/

set_option autoImplicit false

namespace Kernel.Ledger

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [choose]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choose, ih (by omega), ih (by omega)]

@[ton_fold] theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

/-- Integer identity for both factorials in the binomial denominator. -/
theorem choose_mul_factorials (a b : Nat) :
    choose (a + b) a * Near.fact a * Near.fact b = Near.fact (a + b) := by
  induction a generalizing b with
  | zero => simp [choose, Near.fact]
  | succ a ih =>
    induction b with
    | zero => simp [Near.fact, choose_self]
    | succ b prev =>
      have h₁ := ih (b + 1)
      have h₂ := prev
      rw [show a + 1 + b = a + (b + 1) by omega] at h₂
      rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, choose]
      calc
        _ = (a+1) * (choose (a+(b+1)) a * Near.fact a * Near.fact (b+1)) +
            (b+1) * (choose (a+(b+1)) (a+1) * Near.fact (a+1) * Near.fact b) := by
          rw [Nat.add_mul, Nat.add_mul, Near.fact.eq_2 a, Near.fact.eq_2 b]
          congr 1 <;> ac_rfl
        _ = Near.fact (a + (b + 1) + 1) := by
          rw [h₁, h₂, ← Nat.add_mul, Near.fact.eq_2 (a+(b+1))]
          congr 1
          omega

/-- The prime divisors of `n!` are precisely the primes at most `n`. -/
theorem prime_dvd_factorial_iff {p : Nat} (hp : Near.IsPrime p) (n : Nat) :
    p ∣ Near.fact n ↔ p ≤ n := by
  constructor
  · induction n with
    | zero =>
      have hp2 := hp.1
      simp [Near.fact]
      omega
    | succ n ih =>
      intro h
      rcases Near.prime_dvd_mul hp h with h | h
      · exact Nat.le_of_dvd (Nat.zero_lt_succ n) h
      · exact Nat.le_trans (ih h) (Nat.le_succ n)
  · exact Near.dvd_fact (Nat.le_trans (by decide : 1 ≤ 2) hp.1)

/-- A carry across `p` contributes a prime factor when both summands are smaller than `p`. -/
@[ton_law] theorem prime_dvd_choose_of_carry {a b p : Nat} (hp : Near.IsPrime p)
    (ha : a < p) (hb : b < p) (hab : p ≤ a + b) : p ∣ choose (a + b) a := by
  have hd := (prime_dvd_factorial_iff hp (a + b)).mpr hab
  rw [← choose_mul_factorials a b] at hd
  have hnd (k : Nat) (hk : k < p) : ¬ p ∣ Near.fact k := fun h =>
    Nat.not_le_of_gt hk ((prime_dvd_factorial_iff hp k).mp h)
  exact (Near.prime_dvd_mul hp ((Near.prime_dvd_mul hp hd).resolve_right (hnd b hb))).resolve_right (hnd a ha)

/-- Chebyshev's dyadic prime-product estimate with the interval as its only arithmetic hypothesis. -/
@[ton_law] theorem chebyshev_interval_prod_le (n : Nat) (ps : List Nat) (hdup : ps.Nodup)
    (hp : ∀ p ∈ ps, Near.IsPrime p ∧ n < p ∧ p ≤ 2*n) : ps.prod ≤ 4^n := by
  apply chebyshev_no_arbitrage n ps _ hdup
  intro p hmem
  obtain ⟨hprime, hlow, hhi⟩ := hp p hmem
  rw [show 2*n = n+n by omega] at hhi ⊢
  exact ⟨hprime, prime_dvd_choose_of_carry hprime hlow hlow hhi⟩

end Kernel.Ledger
