import Factorial
import Mathlib.Tactic.Eval
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Linarith

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace PrimeSquare.Certificate

def smallFactorial : ℕ := eval% NCanonical.Factorial.Scope1.recCount 1449

-- Check the cached numeral against the N recurrence in the kernel.
example : smallFactorial = NCanonical.Factorial.Scope1.recCount 1449 := by decide +kernel

theorem smallFactorial_eq : smallFactorial = Nat.factorial 1449 := by
  norm_num [smallFactorial]

def primeCheck (n : ℕ) : Bool :=
  if n ≤ 1450 then 2 ≤ n && n.minFac == n
  else n ≤ 2100000 && n.gcd smallFactorial == 1

theorem primeCheck_sound (n : ℕ) (h : primeCheck n = true) : n.Prime := by
  by_cases hnsmall : n ≤ 1450
  · simp only [primeCheck, ite_eq_left hnsmall, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact Nat.prime_def_minFac.mpr h
  · simp only [primeCheck, ite_eq_right hnsmall, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨hnmax, hcheck⟩ := h
    by_contra hnprime
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hnprime
    have hpprime := Nat.minFac_prime (by omega : n ≠ 1)
    have hple : n.minFac ≤ 1449 := by nlinarith
    have hd : n.minFac ∣ smallFactorial := by
      rw [smallFactorial_eq]
      exact Nat.dvd_factorial hpprime.pos hple
    have hc := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    rw [hcheck] at hc
    exact hpprime.not_dvd_one hc

def indexCheck (pool : ℕ → ℕ) (i : ℕ) : Bool :=
  primeCheck (pool i) && (i == 0 || pool (i - 1) < pool i)

def checkChunk (pool : ℕ → ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all (fun i => indexCheck pool (lo + i))

theorem checkChunk_index (pool : ℕ → ℕ) (lo hi i : ℕ)
    (h : checkChunk pool lo hi = true) (hlo : lo ≤ i) (hhi : i < hi) :
    indexCheck pool i = true := by
  have hc := List.all_eq_true.mp h (i - lo) (List.mem_range.mpr (by omega))
  simpa only [show lo + (i - lo) = i by omega] using hc

theorem pool_primes_of_check (pool : ℕ → ℕ) (poolSize : ℕ)
    (h : ∀ i : Fin poolSize, indexCheck pool i.val = true) :
    ∀ i : Fin poolSize, Nat.Prime (pool i.val) := by
  intro i
  have hc := h i
  simp only [indexCheck, Bool.and_eq_true] at hc
  obtain ⟨hc, _⟩ := hc
  exact primeCheck_sound _ hc

theorem strictMono_fin_of_previous {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ i : Fin n, ∀ hp : 0 < i.val,
      f ⟨i.val - 1, by omega⟩ < f i) : StrictMono f := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    convert h i.succ (by simp) using 1
    simp
    apply congrArg f
    apply Fin.ext
    rfl

theorem pool_strictMono_of_check (pool : ℕ → ℕ) (poolSize : ℕ)
    (h : ∀ i : Fin poolSize, indexCheck pool i.val = true) :
    StrictMono (fun i : Fin poolSize => pool i.val) := by
  apply strictMono_fin_of_previous
  intro i hp
  have hc := h i
  simp only [indexCheck, Bool.and_eq_true] at hc
  obtain ⟨_, hc⟩ := hc
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  rcases hc with hc | hc
  · omega
  · exact hc

#print axioms primeCheck_sound
#print axioms pool_primes_of_check
#print axioms pool_strictMono_of_check

end PrimeSquare.Certificate
