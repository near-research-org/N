import TailBounds
import GeneralModel
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace PrimeSquare

def tailExponent (q : ℕ) : ℕ :=
  if q ≤ 13 then 14 else
  if q ≤ 19 then 15 else
  if q ≤ 23 then 16 else
  if q ≤ 31 then 17 else
  if q ≤ 47 then 18 else
  if q ≤ 67 then 19 else
  if q ≤ 89 then 20 else 21

def tailBound (q : ℕ) : ℕ := (2 ^ tailExponent q + q) / q - q + 1

theorem tail_exponent_ge (q : ℕ) : 14 ≤ tailExponent q := by
  unfold tailExponent
  split_ifs <;> norm_num

theorem tail_exponent_budget (q : ℕ) (hq : 2 ≤ q) (hq128 : q < 128) :
    6 * tailExponent q * (q ^ 2 - 2) ≤ 2 ^ tailExponent q := by
  interval_cases q <;> norm_num [tailExponent]

theorem size_ge_tail_power (p q : ℕ) (hq : 2 ≤ q) (hp : tailBound q ≤ p) :
    2 ^ tailExponent q ≤ General.size p q := by
  have hqpos : 0 < q := by omega
  simp only [tailBound, Nat.add_div_right _ hqpos] at hp
  have hp1 : 1 ≤ p := by omega
  have hc : 2 ^ tailExponent q / q + 1 ≤ (p - 1) + q := by omega
  have hstrict := (Nat.lt_mul_div_succ (2 ^ tailExponent q) hqpos).trans_le
    (Nat.mul_le_mul_left q hc)
  have heq : q * ((p - 1) + q) = q ^ 2 + (p - 1) * q := by ring
  rw [heq] at hstrict
  rw [General.size_eq p q (by omega)]
  omega

theorem small_q_tail_count (p q : ℕ) (hq : 2 ≤ q) (hq128 : q < 128)
    (hp : tailBound q ≤ p) :
    q ^ 2 - 2 ≤ (upperHalfPrimes (General.size p q)).card := by
  exact upper_half_primes_tail (q ^ 2 - 2) (tailExponent q) (General.size p q)
    (tail_exponent_ge q) (tail_exponent_budget q hq hq128)
    (size_ge_tail_power p q hq hp)

#print axioms tail_exponent_budget
#print axioms small_q_tail_count

end PrimeSquare
