import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ArtinTail

open Finset

def mersenneProduct (T : ℕ) : ℕ := ∏ m ∈ Icc 1 T, (2 ^ m - 1)

theorem mersenneProduct_pos (T : ℕ) : 0 < mersenneProduct T := by
  apply Finset.prod_pos
  intro m hm
  have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
  exact Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hm0)

theorem sum_Icc_id_two (T : ℕ) : 2 * (∑ m ∈ Icc 1 T, m) = T * (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    nlinarith

theorem sum_Icc_id (T : ℕ) : (∑ m ∈ Icc 1 T, m) = T * (T + 1) / 2 := by
  rw [← sum_Icc_id_two]
  omega

theorem mersenneProduct_le (T : ℕ) : mersenneProduct T ≤ 2 ^ (T * (T + 1) / 2) := by
  calc
    mersenneProduct T ≤ ∏ m ∈ Icc 1 T, 2 ^ m := by
      exact Finset.prod_le_prod (fun m _ => Nat.sub_le _ _)
    _ = 2 ^ (∑ m ∈ Icc 1 T, m) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = 2 ^ (T * (T + 1) / 2) := by rw [sum_Icc_id]

theorem prime_product_dvd (S : Finset ℕ) (M : ℕ) (hM : M ≠ 0)
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, p ∣ M) : (∏ p ∈ S, p) ∣ M := by
  have hsub : S ⊆ M.primeFactors := by
    intro p h
    exact Nat.mem_primeFactors.mpr ⟨hp p h, hd p h, hM⟩
  exact dvd_trans (Finset.prod_dvd_prod_of_subset S M.primeFactors id hsub)
    (Nat.prod_primeFactors_dvd M)

theorem primes_pow_card_le (S : Finset ℕ) (X T : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hX : ∀ p ∈ S, X ≤ p)
    (hd : ∀ p ∈ S, p ∣ mersenneProduct T) :
    X ^ S.card ≤ mersenneProduct T := by
  calc
    X ^ S.card = ∏ _ ∈ S, X := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hX
    _ ≤ mersenneProduct T := Nat.le_of_dvd (mersenneProduct_pos T)
      (prime_product_dvd S _ (Nat.ne_of_gt (mersenneProduct_pos T)) hp hd)

theorem primes_pow_card_bound (S : Finset ℕ) (X T : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hX : ∀ p ∈ S, X ≤ p)
    (hd : ∀ p ∈ S, p ∣ mersenneProduct T) :
    X ^ S.card ≤ 2 ^ (T * (T + 1) / 2) :=
  (primes_pow_card_le S X T hp hX hd).trans (mersenneProduct_le T)

theorem card_log_le (S : Finset ℕ) (X T : ℕ) (hX0 : 0 < X)
    (hp : ∀ p ∈ S, p.Prime) (hX : ∀ p ∈ S, X ≤ p)
    (hd : ∀ p ∈ S, p ∣ mersenneProduct T) :
    (S.card : ℝ) * Real.log X ≤ ((T * (T + 1) / 2 : ℕ) : ℝ) * Real.log 2 := by
  have h := primes_pow_card_bound S X T hp hX hd
  have hr : (X : ℝ) ^ S.card ≤ 2 ^ (T * (T + 1) / 2) := by exact_mod_cast h
  have hx : 0 < (X : ℝ) ^ S.card := pow_pos (by exact_mod_cast hX0) _
  have hl := Real.log_le_log hx hr
  simpa only [Real.log_pow] using hl

def plusProduct (R : Finset ℕ) : ℕ := ∏ m ∈ R, (2 ^ m + 1)

theorem plusProduct_pos (R : Finset ℕ) : 0 < plusProduct R :=
  Finset.prod_pos (fun _ _ => Nat.succ_pos _)

theorem plus_card_log_le (S R : Finset ℕ) (X : ℕ) (hX0 : 0 < X)
    (hp : ∀ p ∈ S, p.Prime) (hX : ∀ p ∈ S, X ≤ p)
    (hd : ∀ p ∈ S, p ∣ plusProduct R) :
    (S.card : ℝ) * Real.log X ≤ ((∑ m ∈ R, (m + 1) : ℕ) : ℝ) * Real.log 2 := by
  have h : X ^ S.card ≤ 2 ^ (∑ m ∈ R, (m + 1)) := by
    calc
      X ^ S.card = ∏ _ ∈ S, X := by simp
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod hX
      _ ≤ plusProduct R := Nat.le_of_dvd (plusProduct_pos R)
        (prime_product_dvd S _ (Nat.ne_of_gt (plusProduct_pos R)) hp hd)
      _ ≤ ∏ m ∈ R, 2 ^ (m + 1) := by
        apply Finset.prod_le_prod
        intro m _
        have hm : 0 < (2 : ℕ) ^ m := pow_pos (by decide) _
        rw [pow_succ]
        omega
      _ = 2 ^ (∑ m ∈ R, (m + 1)) := Finset.prod_pow_eq_pow_sum _ _ _
  have hr : (X : ℝ) ^ S.card ≤ 2 ^ (∑ m ∈ R, (m + 1)) := by exact_mod_cast h
  have hx : 0 < (X : ℝ) ^ S.card := pow_pos (by exact_mod_cast hX0) _
  have hl := Real.log_le_log hx hr
  simpa only [Real.log_pow] using hl

end ArtinTail



namespace ArtinTail

theorem order_failure_iff_prime_obstruction {M : Type*} [Monoid M]
    (a : M) (n : ℕ) (hn : 0 < n) (ha : a ^ n = 1) :
    orderOf a ≠ n ↔ ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ a ^ (n / q) = 1 := by
  constructor
  · intro hfail
    by_contra h
    push Not at h
    exact hfail (orderOf_eq_of_pow_and_pow_div_prime hn ha h)
  · rintro ⟨q, hq, hqd, hpow⟩ hord
    have hpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn hqd) hq.pos
    have hlt : n / q < orderOf a := by
      rw [hord]
      exact Nat.div_lt_self hn hq.one_lt
    exact pow_ne_one_of_lt_orderOf (Nat.ne_of_gt hpos) hlt hpow

theorem two_ne_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  intro h
  have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp hd)

theorem failure_iff_prime_obstruction (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    orderOf (2 : ZMod p) ≠ p - 1 ↔
      ∃ q : ℕ, q.Prime ∧ q ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / q) = 1 := by
  exact order_failure_iff_prime_obstruction (2 : ZMod p) (p - 1)
    (by have := hp.out.two_le; omega)
    (ZMod.pow_card_sub_one_eq_one (two_ne_zero p hp2))

theorem nonsquare_excludes_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (hns : ¬ IsSquare (2 : ZMod p)) :
    (2 : ZMod p) ^ ((p - 1) / 2) ≠ 1 := by
  intro h
  apply hns
  apply (ZMod.euler_criterion p (two_ne_zero p hp2)).mpr
  have hodd := hp.out.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  have he : (p - 1) / 2 = p / 2 := by omega
  rwa [← he]

theorem failure_iff_remaining_obstruction (p y : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hns : ¬ IsSquare (2 : ZMod p))
    (hsmall : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≤ y → ¬ q ∣ p - 1) :
    orderOf (2 : ZMod p) ≠ p - 1 ↔
      ∃ q : ℕ, q.Prime ∧ y < q ∧ q ∣ p - 1 ∧
        (2 : ZMod p) ^ ((p - 1) / q) = 1 := by
  constructor
  · intro hfail
    obtain ⟨q, hq, hqd, hpow⟩ := (failure_iff_prime_obstruction p hp2).mp hfail
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact nonsquare_excludes_two p hp2 hns hpow
    have hyq : y < q := by
      by_contra h
      exact hsmall q hq hq2 (by omega) hqd
    exact ⟨q, hq, hyq, hqd, hpow⟩
  · rintro ⟨q, hq, _, hqd, hpow⟩
    exact (failure_iff_prime_obstruction p hp2).mpr ⟨q, hq, hqd, hpow⟩

theorem bad_factor_has_odd_plus_witness (p q : ℕ) [hp : Fact p.Prime]
    (hp8 : p % 8 = 3) (hns : ¬ IsSquare (2 : ZMod p))
    (hq : q.Prime) (hqd : q ∣ p - 1)
    (hpow : (2 : ZMod p) ^ ((p - 1) / q) = 1) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ p - 1 = 2 * q * m ∧
      (2 : ZMod p) ^ m = -1 ∧ p ∣ 2 ^ m + 1 := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact nonsquare_excludes_two p hp2 hns hpow
  have hqo : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨r, hr⟩ := hqd
  have hr_even : Even r := by
    have h : Even (p - 1) := Nat.even_iff.mpr (by omega)
    rw [hr, Nat.even_mul] at h
    exact h.resolve_left (Nat.not_even_iff_odd.mpr hqo)
  obtain ⟨m, hrm⟩ := hr_even
  have he : p - 1 = 2 * q * m := by
    rw [hr, hrm]
    ring
  have he' : p - 1 = 2 * (q * m) := by simpa [mul_assoc] using he
  have hmp : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at he
    omega
  have hmo : Odd m := by
    have hqm : Odd (q * m) := Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp hqm).2
  have hdiv : (p - 1) / q = 2 * m := by
    have heq : p - 1 = q * (2 * m) := by rw [he]; ring
    rw [heq]
    exact Nat.mul_div_right (2 * m) hq.pos
  have hhalf : (p - 1) / 2 = q * m := by omega
  have hs : ((2 : ZMod p) ^ m) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm m 2, ← hdiv]
    exact hpow
  have hminus : (2 : ZMod p) ^ m = -1 := by
    rcases sq_eq_one_iff.mp hs with h | h
    · exfalso
      apply nonsquare_excludes_two p hp2 hns
      rw [hhalf, Nat.mul_comm q m, pow_mul, h, one_pow]
    · exact h
  refine ⟨m, hmp, hmo, he, hminus, ?_⟩
  apply (ZMod.natCast_eq_zero_iff (2 ^ m + 1) p).mp
  push_cast
  rw [hminus]
  ring

end ArtinTail

namespace ArtinTail

def BadFactor (p q : ℕ) : Prop :=
  q.Prime ∧ q ∣ p - 1 ∧ (2 : ZMod p) ^ ((p - 1) / q) = 1

theorem badFactor_exponent (p q : ℕ) (hp : 1 < p) (h : BadFactor p q) :
    0 < (p - 1) / q ∧ p ∣ 2 ^ ((p - 1) / q) - 1 := by
  obtain ⟨hq, hqd, hpow⟩ := h
  constructor
  · exact Nat.div_pos (Nat.le_of_dvd (by omega) hqd) hq.pos
  · rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      hpow, sub_self]

theorem badFactor_dvd_product (X Q p q : ℕ) (hQ : 0 < Q)
    (hp : 1 < p) (hpX : p ≤ 2 * X) (hQq : Q < q) (h : BadFactor p q) :
    p ∣ ∏ m ∈ Finset.Icc 1 (2 * X / Q), (2 ^ m - 1) := by
  have hm := badFactor_exponent p q hp h
  have hsmall : (p - 1) / q ≤ 2 * X / Q := by
    calc
      (p - 1) / q ≤ (2 * X) / q := Nat.div_le_div_right (by omega)
      _ ≤ (2 * X) / Q := Nat.div_le_div_left (by omega) hQ
  exact dvd_trans hm.2 (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨hm.1, hsmall⟩))

end ArtinTail

namespace ArtinTail

noncomputable def largeFailures (X Q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc X (2 * X)).filter fun p =>
    p.Prime ∧ ∃ q, Q < q ∧ BadFactor p q

theorem largeFailures_card_log (X Q : ℕ) (hX : 1 < X) (hQ : 0 < Q) :
    ((largeFailures X Q).card : ℝ) * Real.log X ≤
      (((2 * X / Q) * (2 * X / Q + 1) / 2 : ℕ) : ℝ) * Real.log 2 := by
  classical
  apply card_log_le (largeFailures X Q) X (2 * X / Q) (by omega)
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  · intro p hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp
    obtain ⟨hpI, _, q, hqQ, hbad⟩ := Finset.mem_filter.mp hp
    obtain ⟨hXp, hpX⟩ := Finset.mem_Icc.mp hpI
    exact badFactor_dvd_product X Q p q hQ (by omega) hpX hqQ hbad

end ArtinTail

#print axioms ArtinTail.largeFailures_card_log

namespace ArtinTail

noncomputable def failed (S : Finset ℕ) : Finset ℕ := by
  classical
  exact S.filter fun p => orderOf (2 : ZMod p) ≠ p - 1

noncomputable def mediumFailures (S : Finset ℕ) (y Q : ℕ) : Finset ℕ := by
  classical
  exact S.filter fun p => ∃ q, y < q ∧ q ≤ Q ∧ BadFactor p q

def Eligible (y p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ¬ IsSquare (2 : ZMod p) ∧
    ∀ q, q.Prime → q ≠ 2 → q ≤ y → ¬ q ∣ p - 1

theorem failed_subset_medium_union_large (S : Finset ℕ) (X y Q : ℕ)
    (hinterval : ∀ p ∈ S, X ≤ p ∧ p ≤ 2 * X)
    (heligible : ∀ p ∈ S, Eligible y p) :
    failed S ⊆ mediumFailures S y Q ∪ largeFailures X Q := by
  classical
  intro p hp
  obtain ⟨hpS, hfail⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpprime, hp2, hns, hsmall⟩ := heligible p hpS
  let : Fact p.Prime := ⟨hpprime⟩
  obtain ⟨q, hq, hyq, hqd, hpow⟩ :=
    (failure_iff_remaining_obstruction p y hp2 hns hsmall).mp hfail
  have hbad : BadFactor p q := ⟨hq, hqd, hpow⟩
  by_cases hqQ : q ≤ Q
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpS, q, hyq, hqQ, hbad⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (hinterval p hpS), hpprime, q, by omega, hbad⟩)

theorem remaining_medium_bound (S : Finset ℕ) (X y Q : ℕ)
    (hX : 1 < X) (hQ : 0 < Q)
    (hinterval : ∀ p ∈ S, X ≤ p ∧ p ≤ 2 * X)
    (heligible : ∀ p ∈ S, Eligible y p) :
    ((failed S).card : ℝ) * Real.log X ≤
      ((mediumFailures S y Q).card : ℝ) * Real.log X +
        (((2 * X / Q) * (2 * X / Q + 1) / 2 : ℕ) : ℝ) * Real.log 2 := by
  have hc : (failed S).card ≤ (mediumFailures S y Q).card + (largeFailures X Q).card :=
    (Finset.card_le_card (failed_subset_medium_union_large S X y Q hinterval heligible)).trans
      (Finset.card_union_le _ _)
  have hcr : ((failed S).card : ℝ) ≤
      ((mediumFailures S y Q).card : ℝ) + (largeFailures X Q).card := by exact_mod_cast hc
  have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX.le)
  have hm := mul_le_mul_of_nonneg_right hcr hlog
  have hl := largeFailures_card_log X Q hX hQ
  nlinarith

theorem exists_full_order_of_medium_bound (S : Finset ℕ) (X y Q : ℕ)
    (hX : 1 < X) (hQ : 0 < Q)
    (hinterval : ∀ p ∈ S, X ≤ p ∧ p ≤ 2 * X)
    (heligible : ∀ p ∈ S, Eligible y p)
    (hroom : ((mediumFailures S y Q).card : ℝ) * Real.log X +
      (((2 * X / Q) * (2 * X / Q + 1) / 2 : ℕ) : ℝ) * Real.log 2 <
        (S.card : ℝ) * Real.log X) :
    ∃ p ∈ S, orderOf (2 : ZMod p) = p - 1 := by
  classical
  by_contra h
  push Not at h
  have he : failed S = S := Finset.filter_eq_self.mpr h
  have hb := remaining_medium_bound S X y Q hX hQ hinterval heligible
  rw [he] at hb
  exact (not_lt_of_ge hb) hroom

end ArtinTail

#print axioms ArtinTail.failure_iff_remaining_obstruction
#print axioms ArtinTail.remaining_medium_bound
#print axioms ArtinTail.exists_full_order_of_medium_bound

namespace ArtinTail

noncomputable def roughOddExponents (O T : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 T).filter fun m => Odd m ∧ m.Coprime O

theorem badFactor_rough_plus (O X Q p q : ℕ) [hp : Fact p.Prime]
    (hQ : 0 < Q) (hpX : p ≤ 2 * X) (hp8 : p % 8 = 3)
    (hns : ¬ IsSquare (2 : ZMod p)) (hcop : (p - 1).Coprime O)
    (hQq : Q < q) (hbad : BadFactor p q) :
    ∃ m ∈ roughOddExponents O (X / Q), p ∣ 2 ^ m + 1 := by
  classical
  obtain ⟨hq, hqd, hpow⟩ := hbad
  obtain ⟨m, hm, hodd, he, _, hdiv⟩ :=
    bad_factor_has_odd_plus_witness p q hp8 hns hq hqd hpow
  have hmd : m ∣ p - 1 := by
    rw [he]
    exact dvd_mul_left m (2 * q)
  have hcopm : m.Coprime O := hcop.of_dvd_left hmd
  have hqm : Q * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
  have hmX : m ≤ X / Q := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    have hpminus : p - 1 ≤ 2 * X := (Nat.sub_le p 1).trans hpX
    nlinarith
  exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmX⟩, hodd, hcopm⟩, hdiv⟩

theorem rough_largeFactors_card_log (S : Finset ℕ) (O X Q : ℕ)
    (hX : 0 < X) (hQ : 0 < Q)
    (hinterval : ∀ p ∈ S, X ≤ p ∧ p ≤ 2 * X)
    (hfamily : ∀ p ∈ S, p.Prime ∧ p % 8 = 3 ∧
      ¬ IsSquare (2 : ZMod p) ∧ (p - 1).Coprime O)
    (hbad : ∀ p ∈ S, ∃ q, Q < q ∧ BadFactor p q) :
    (S.card : ℝ) * Real.log X ≤
      ((∑ m ∈ roughOddExponents O (X / Q), (m + 1) : ℕ) : ℝ) * Real.log 2 := by
  apply plus_card_log_le S (roughOddExponents O (X / Q)) X hX
  · intro p hp
    exact (hfamily p hp).1
  · intro p hp
    exact (hinterval p hp).1
  · intro p hp
    obtain ⟨hpprime, hp8, hns, hcop⟩ := hfamily p hp
    let : Fact p.Prime := ⟨hpprime⟩
    obtain ⟨q, hqQ, hq⟩ := hbad p hp
    obtain ⟨m, hm, hdiv⟩ := badFactor_rough_plus O X Q p q hQ
      (hinterval p hp).2 hp8 hns hcop hqQ hq
    exact dvd_trans hdiv (Finset.dvd_prod_of_mem _ hm)

end ArtinTail

#print axioms ArtinTail.bad_factor_has_odd_plus_witness
#print axioms ArtinTail.rough_largeFactors_card_log
