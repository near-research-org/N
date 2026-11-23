import LargeFactors

namespace ArtinTail

theorem two_square_ne_one (p : ℕ) (hp : 3 < p) : (2 : ZMod p) ^ 2 ≠ 1 := by
  intro h
  have hd : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff 3 p).mp
    have he : (3 : ZMod p) = (2 : ZMod p) ^ 2 - 1 := by ring
    norm_num only [Nat.cast_ofNat]
    rw [he, h, sub_self]
  have := Nat.le_of_dvd (by decide : 0 < 3) hd
  omega

theorem badFactors_equal_of_twice_prime_product (p q r : ℕ)
    (hp : 3 < p) (he : p - 1 = 2 * q * r)
    (hq : BadFactor p q) (hr : BadFactor p r) : q = r := by
  by_contra hne
  have hcop : q.Coprime r := (Nat.coprime_primes hq.1 hr.1).mpr hne
  have hdivq : (p - 1) / q = 2 * r := by
    rw [he, show 2 * q * r = q * (2 * r) by ring]
    exact Nat.mul_div_right (2 * r) hq.1.pos
  have hdivr : (p - 1) / r = 2 * q := by
    rw [he, show 2 * q * r = r * (2 * q) by ring]
    exact Nat.mul_div_right (2 * q) hr.1.pos
  have hpowr : ((2 : ZMod p) ^ 2) ^ r = 1 := by
    rw [← pow_mul, ← hdivq]
    exact hq.2.2
  have hpowq : ((2 : ZMod p) ^ 2) ^ q = 1 := by
    rw [← pow_mul, ← hdivr]
    exact hr.2.2
  have hd : orderOf ((2 : ZMod p) ^ 2) ∣ 1 := by
    have hh := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpowq)
      (orderOf_dvd_of_pow_eq_one hpowr)
    simpa only [hcop.gcd_eq_one] using hh
  exact two_square_ne_one p hp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd))

theorem semiprime_failure_iff (p q r : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hns : ¬ IsSquare (2 : ZMod p))
    (he : p - 1 = 2 * q * r) (hq : q.Prime) (hr : r.Prime) :
    orderOf (2 : ZMod p) ≠ p - 1 ↔ BadFactor p q ∨ BadFactor p r := by
  constructor
  · intro hfail
    obtain ⟨s, hs, hsd, hpow⟩ := (failure_iff_prime_obstruction p hp2).mp hfail
    rw [he] at hsd
    rcases hs.dvd_mul.mp hsd with h | h
    · rcases hs.dvd_mul.mp h with h2 | hq'
      · have hs2 : s = 2 := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp h2
        subst s
        exact False.elim (nonsquare_excludes_two p hp2 hns hpow)
      · have hsq : s = q := (Nat.prime_dvd_prime_iff_eq hs hq).mp hq'
        subst s
        exact Or.inl ⟨hq, by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left q 2) r, hpow⟩
    · have hsr : s = r := (Nat.prime_dvd_prime_iff_eq hs hr).mp h
      subst s
      exact Or.inr ⟨hr, by rw [he]; exact dvd_mul_left r (2 * q), hpow⟩
  · rintro (h | h)
    · exact (failure_iff_prime_obstruction p hp2).mpr ⟨q, h.1, h.2.1, h.2.2⟩
    · exact (failure_iff_prime_obstruction p hp2).mpr ⟨r, h.1, h.2.1, h.2.2⟩

theorem semiprime_bad_events_disjoint (p q r : ℕ) (hp : 3 < p)
    (he : p - 1 = 2 * q * r) (hqr : q ≠ r) :
    ¬ (BadFactor p q ∧ BadFactor p r) := by
  rintro ⟨hq, hr⟩
  exact hqr (badFactors_equal_of_twice_prime_product p q r hp he hq hr)

theorem two_683_pow_eleven : (2 : ZMod 683) ^ 11 = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff 2049 683).mpr (by norm_num)
  norm_num only [Nat.cast_ofNat] at hz
  norm_num
  linear_combination hz

theorem bad_683_thirty_one : BadFactor 683 31 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  change (2 : ZMod 683) ^ 22 = 1
  rw [show 22 = 11 * 2 by decide, pow_mul, two_683_pow_eleven]
  norm_num

theorem not_bad_683_eleven : ¬ BadFactor 683 11 := by
  intro h
  have he := badFactors_equal_of_twice_prime_product 683 11 31
    (by norm_num) (by norm_num) h bad_683_thirty_one
  norm_num at he

theorem eligible_683_ten : Eligible 10 683 := by
  have hp : Nat.Prime 683 := by norm_num
  let : Fact (Nat.Prime 683) := ⟨hp⟩
  refine ⟨hp, by norm_num, ?_, ?_⟩
  · intro hs
    have hh := (ZMod.euler_criterion 683 (two_ne_zero 683 (by norm_num))).mp hs
    have hv : (2 : ZMod 683) ^ 341 = -1 := by
      rw [show 341 = 11 * 31 by decide, pow_mul, two_683_pow_eleven]
      norm_num
    change (2 : ZMod 683) ^ 341 = 1 at hh
    rw [hv] at hh
    apply two_ne_zero 683 (by norm_num)
    linear_combination -hh
  · intro q hq hq2 hqy hqd
    interval_cases q <;> norm_num at *

theorem not_full_order_683 : orderOf (2 : ZMod 683) ≠ 683 - 1 := by
  let : Fact (Nat.Prime 683) := ⟨by norm_num⟩
  exact (failure_iff_prime_obstruction 683 (by norm_num)).mpr
    ⟨31, bad_683_thirty_one.1, bad_683_thirty_one.2.1, bad_683_thirty_one.2.2⟩

end ArtinTail

#print axioms ArtinTail.badFactors_equal_of_twice_prime_product
#print axioms ArtinTail.semiprime_failure_iff
#print axioms ArtinTail.semiprime_bad_events_disjoint

#print axioms ArtinTail.bad_683_thirty_one
#print axioms ArtinTail.not_bad_683_eleven
#print axioms ArtinTail.eligible_683_ten
#print axioms ArtinTail.not_full_order_683
