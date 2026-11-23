import LargeFactors

namespace ArtinMedium

open ArtinTail

theorem rough_gt {n y : ℕ} (hn : 0 < n) (hn1 : n ≠ 1)
    (hrough : ∀ r, r.Prime → r ∣ n → y < r) : y < n := by
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hn1
  exact (hrough r hr hrd).trans_le (Nat.le_of_dvd hn hrd)

theorem rough_prime_of_lt_square {n y : ℕ} (hn : 1 < n)
    (hrough : ∀ r, r.Prime → r ∣ n → y < r)
    (hsmall : n < (y + 1) ^ 2) : n.Prime := by
  by_contra hnp
  have hr := hrough n.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd n)
  have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  nlinarith

theorem bad_factor_rough_cofactor (p q y : ℕ) (hel : Eligible y p)
    (hp8 : p % 8 = 3) (hbad : BadFactor p q) :
    ∃ m : ℕ, y < q ∧ y < m ∧ Odd m ∧ p - 1 = 2 * q * m ∧
      (2 : ZMod p) ^ m = -1 ∧ p ∣ 2 ^ m + 1 ∧
      ∀ r, r.Prime → r ∣ m → y < r := by
  obtain ⟨hp, hp2, hns, hsmall⟩ := hel
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hq, hqd, hpow⟩ := hbad
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact nonsquare_excludes_two p hp2 hns hpow
  have hyq : y < q := by
    by_contra hy
    exact hsmall q hq hq2 (by omega) hqd
  obtain ⟨m, hm, hodd, he, hminus, hdiv⟩ :=
    bad_factor_has_odd_plus_witness p q hp8 hns hq hqd hpow
  have hm1 : m ≠ 1 := by
    intro h
    subst m
    norm_num at hdiv
    have hp3 : p ≤ 3 := Nat.le_of_dvd (by decide) hdiv
    have hqpos := hq.two_le
    have hpm : p - 1 ≤ 2 := by omega
    nlinarith
  have hrough : ∀ r, r.Prime → r ∣ m → y < r := by
    intro r hr hrd
    have hro : Odd r := hodd.of_dvd_nat hrd
    have hr2 : r ≠ 2 := by
      intro h
      subst r
      norm_num at hro
    have hrp : r ∣ p - 1 := by
      rw [he]
      exact dvd_mul_of_dvd_right hrd _
    by_contra hyr
    exact hsmall r hr hr2 (by omega) hrp
  exact ⟨m, hyq, rough_gt hm hm1 hrough, hodd, he, hminus, hdiv, hrough⟩


theorem bad_factor_upper_bound (p q y : ℕ) (hel : Eligible y p)
    (hp8 : p % 8 = 3) (hbad : BadFactor p q) :
    q ≤ (p - 1) / (2 * (y + 1)) := by
  obtain ⟨m, _, hym, _, he, _, _, _⟩ :=
    bad_factor_rough_cofactor p q y hel hp8 hbad
  apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2 * (y + 1))).mpr
  have hm : q * (y + 1) ≤ q * m := Nat.mul_le_mul_left q (by omega)
  nlinarith

theorem failure_iff_bounded_obstruction (p y : ℕ) (hel : Eligible y p)
    (hp8 : p % 8 = 3) :
    orderOf (2 : ZMod p) ≠ p - 1 ↔
      ∃ q : ℕ, y < q ∧ q ≤ (p - 1) / (2 * (y + 1)) ∧ BadFactor p q := by
  let : Fact p.Prime := ⟨hel.1⟩
  constructor
  · intro hfail
    obtain ⟨q, hq, hyq, hqd, hpow⟩ :=
      (failure_iff_remaining_obstruction p y hel.2.1 hel.2.2.1 hel.2.2.2).mp hfail
    have hbad : BadFactor p q := ⟨hq, hqd, hpow⟩
    exact ⟨q, hyq, bad_factor_upper_bound p q y hel hp8 hbad, hbad⟩
  · rintro ⟨q, _, _, hbad⟩
    exact (failure_iff_prime_obstruction p hel.2.1).mpr ⟨q, hbad⟩

theorem failure_has_two_rough_factors (p y : ℕ) (hel : Eligible y p)
    (hp8 : p % 8 = 3) (hfail : orderOf (2 : ZMod p) ≠ p - 1) :
    ∃ q m : ℕ, q.Prime ∧ y < q ∧ y < m ∧ Odd m ∧ p - 1 = 2 * q * m ∧
      p ∣ 2 ^ m + 1 ∧ ∀ r, r.Prime → r ∣ m → y < r := by
  let : Fact p.Prime := ⟨hel.1⟩
  obtain ⟨q, hq, _, hqd, hpow⟩ :=
    (failure_iff_remaining_obstruction p y hel.2.1 hel.2.2.1 hel.2.2.2).mp hfail
  obtain ⟨m, hyq, hym, hodd, he, _, hdiv, hrough⟩ :=
    bad_factor_rough_cofactor p q y hel hp8 ⟨hq, hqd, hpow⟩
  exact ⟨q, m, hq, hyq, hym, hodd, he, hdiv, hrough⟩

theorem failure_lower_bound (p y : ℕ) (hel : Eligible y p)
    (hp8 : p % 8 = 3) (hfail : orderOf (2 : ZMod p) ≠ p - 1) :
    2 * (y + 1) ^ 2 ≤ p - 1 := by
  obtain ⟨q, m, _, hyq, hym, _, he, _, _⟩ :=
    failure_has_two_rough_factors p y hel hp8 hfail
  have hqm : (y + 1) * (y + 1) ≤ q * m :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem primitive_below_rough_square (p y : ℕ) (hel : Eligible y p)
    (hp8 : p % 8 = 3) (hsmall : p - 1 < 2 * (y + 1) ^ 2) :
    orderOf (2 : ZMod p) = p - 1 := by
  by_contra hfail
  exact (not_lt_of_ge (failure_lower_bound p y hel hp8 hfail)) hsmall

theorem failure_below_rough_cube_is_semiprime (p y : ℕ) (hy : 1 ≤ y)
    (hel : Eligible y p) (hp8 : p % 8 = 3)
    (hsmall : p - 1 < 2 * (y + 1) ^ 3)
    (hfail : orderOf (2 : ZMod p) ≠ p - 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ y < q ∧ y < r ∧
      p - 1 = 2 * q * r ∧ p ∣ 2 ^ r + 1 := by
  obtain ⟨q, m, hq, hyq, hym, _, he, hdiv, hrough⟩ :=
    failure_has_two_rough_factors p y hel hp8 hfail
  have hmSmall : m < (y + 1) ^ 2 := by
    by_contra h
    have hmul : (y + 1) * (y + 1) ^ 2 ≤ q * m :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith [show (y + 1) ^ 3 = (y + 1) * (y + 1) ^ 2 by ring]
  exact ⟨q, m, hq, rough_prime_of_lt_square (by omega) hrough hmSmall,
    hyq, hym, he, hdiv⟩

end ArtinMedium

#print axioms ArtinMedium.bad_factor_rough_cofactor
#print axioms ArtinMedium.failure_lower_bound
#print axioms ArtinMedium.primitive_below_rough_square
#print axioms ArtinMedium.failure_below_rough_cube_is_semiprime

#print axioms ArtinMedium.bad_factor_upper_bound
#print axioms ArtinMedium.failure_iff_bounded_obstruction
