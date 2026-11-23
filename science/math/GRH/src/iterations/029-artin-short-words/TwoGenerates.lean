import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Artin, short-word case. If p − 1 has the two-gear word `τ2τq` (p = 2q + 1)
and q is 1 mod 4, then 2 generates ring p.

Gear `τ2`: 2 is not a square on ring p, because p is 3 mod 8.
Gear `τq`: 2·2 does not land home, because 4 is not 1 on ring p. -/

theorem two_generates (q : ℕ) (hq : q.Prime) (hq4 : q % 4 = 1) (hp : (2 * q + 1).Prime) :
    orderOf (2 : ZMod (2 * q + 1)) = 2 * q := by
  haveI := Fact.mk hp
  have hq2 := hq.two_le
  have hp2 : 2 * q + 1 ≠ 2 := by omega
  -- the τ2 gear: 2 is not a square
  have hns : ¬ IsSquare (2 : ZMod (2 * q + 1)) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; omega
  have h20 : (2 : ZMod (2 * q + 1)) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod (2 * q + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hhalf : (2 * q + 1) / 2 = q := by omega
  have heuler : (2 : ZMod (2 * q + 1)) ^ q = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one (2 * q + 1) h20 with h | h
    · exact absurd ((ZMod.euler_criterion (2 * q + 1) h20).mpr h) hns
    · rwa [hhalf] at h
  have hq1 : (2 : ZMod (2 * q + 1)) ^ q ≠ 1 := by
    rw [heuler]
    intro h
    apply h20
    linear_combination (-1 : ZMod (2 * q + 1)) * h
  -- the τq gear: 2·2 is not home
  have h4 : (2 : ZMod (2 * q + 1)) ^ 2 ≠ 1 := by
    intro h
    have h3 : ((3 : ℕ) : ZMod (2 * q + 1)) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  -- full turn: 2^(p−1) = 1
  have hfermat : (2 : ZMod (2 * q + 1)) ^ (2 * q) = 1 := by
    have := ZMod.pow_card_sub_one_eq_one h20
    simpa using this
  have hd : orderOf (2 : ZMod (2 * q + 1)) ∣ 2 * q := orderOf_dvd_of_pow_eq_one hfermat
  have hqd : q ∣ orderOf (2 : ZMod (2 * q + 1)) := by
    by_contra hnd
    have hcop : Nat.Coprime (orderOf (2 : ZMod (2 * q + 1))) q :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnd).symm
    have h2 : orderOf (2 : ZMod (2 * q + 1)) ∣ 2 := hcop.dvd_of_dvd_mul_right hd
    exact h4 (orderOf_dvd_iff_pow_eq_one.mp h2)
  obtain ⟨k, hk⟩ := hqd
  have hk2 : k ∣ 2 := by
    rw [hk, mul_comm 2 q] at hd
    exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hk2 with rfl | rfl
  · exfalso
    apply hq1
    have ho : orderOf (2 : ZMod (2 * q + 1)) = q := by rw [hk, mul_one]
    calc (2 : ZMod (2 * q + 1)) ^ q = 2 ^ orderOf (2 : ZMod (2 * q + 1)) := by rw [ho]
      _ = 1 := pow_orderOf_eq_one _
  · rw [hk, mul_comm]

#print axioms two_generates
