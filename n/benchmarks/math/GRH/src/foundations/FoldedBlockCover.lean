import FoldedSpin
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

namespace FTM.FoldedBlockCover

open ArithmeticFunction
open scoped BigOperators

def Lower (Q d : ℕ) : Prop := d ∣ Q ∧ d * d < Q

def Block (c Q x : ℕ) : Prop := ∃ d, Lower Q d ∧ x = c * d

def Contained (N c Q : ℕ) : Prop := ∀ x, Block c Q x → x ≤ N

theorem balanced_factors {Q : ℕ} (hQ : 1 < Q) (hsq : Squarefree Q)
    (hμ : moebius Q = 1) :
    ∃ a b : ℕ, 2 ≤ a ∧ a ≤ b ∧ a * b = Q ∧ a * a < Q := by
  have hnp : ¬ Q.Prime := by
    intro hp
    rw [moebius_apply_prime hp] at hμ
    norm_num at hμ
  obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hnp
  have ha2 : 2 ≤ a := by
    by_contra h
    have : a ≤ 1 := by omega
    interval_cases a <;> simp_all
  have hb2 : 2 ≤ b := by
    by_contra h
    have : b ≤ 1 := by omega
    interval_cases b <;> simp_all
  have hne : a ≠ b := by
    intro heq
    subst b
    have hc := (Nat.squarefree_mul_iff.mp (hab ▸ hsq)).1
    have : a = 1 := by simpa using hc
    omega
  rcases le_total a b with hle | hle
  · refine ⟨a, b, ha2, hle, hab, ?_⟩
    have hlt : a < b := lt_of_le_of_ne hle hne
    nlinarith
  · refine ⟨b, a, hb2, hle, by nlinarith [hab], ?_⟩
    have hlt : b < a := lt_of_le_of_ne hle hne.symm
    nlinarith

theorem large_prime_scale_one {N c Q p : ℕ} (hQ : 1 < Q)
    (hsq : Squarefree Q) (hμ : moebius Q = 1) (hc : Contained N c Q)
    (hp : p.Prime) (hlarge : N < 2 * p) (hmem : Block c Q p) : c = 1 := by
  obtain ⟨d, hd, heq⟩ := hmem
  rcases hp.eq_one_or_self_of_dvd c ⟨d, heq⟩ with h | h
  · exact h
  · subst c
    obtain ⟨a, b, ha, _, hab, haa⟩ := balanced_factors hQ hsq hμ
    have hdiv : a ∣ Q := ⟨b, hab.symm⟩
    have hbound := hc (p * a) ⟨a, ⟨hdiv, haa⟩, rfl⟩
    have hpa := Nat.mul_le_mul_left p ha
    nlinarith

theorem lower_large_prime_unique_ordered {N Q p q : ℕ}
    (hsq : Squarefree Q) (hμ : moebius Q = 1) (hc : Contained N 1 Q)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hlarge : N < 2 * p) (hpd : Lower Q p) (hqd : Lower Q q) : False := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  obtain ⟨R, hQR⟩ := hcop.mul_dvd_of_dvd_of_dvd hpd.1 hqd.1
  have hs : Squarefree (p * q * R) := hQR ▸ hsq
  obtain ⟨hcopR, _, hsR⟩ := Nat.squarefree_mul_iff.mp hs
  have hμR : moebius R = 1 := by
    rw [hQR, isMultiplicative_moebius.map_mul_of_coprime hcopR,
      isMultiplicative_moebius.map_mul_of_coprime hcop,
      moebius_apply_prime hp, moebius_apply_prime hq] at hμ
    simpa using hμ
  have hR : 1 < R := by
    by_contra h
    have hR1 : R ≤ 1 := by omega
    have hm := Nat.mul_le_mul_left (p * q) hR1
    have hqbound := hqd.2
    rw [hQR] at hqbound
    nlinarith [hp.pos, hq.pos]
  obtain ⟨a, b, ha, hab, heq, _⟩ := balanced_factors hR hsR hμR
  have hdiv : a * p ∣ Q := by
    refine ⟨q * b, ?_⟩
    rw [hQR, ← heq]
    ring
  have haa : a * a ≤ a * b := Nat.mul_le_mul_left a hab
  have hpp : p * p < p * q := Nat.mul_lt_mul_of_pos_left hpq hp.pos
  have hlow : (a * p) * (a * p) < Q := by
    calc
      (a * p) * (a * p) = (a * a) * (p * p) := by ring
      _ < (a * a) * (p * q) := Nat.mul_lt_mul_of_pos_left hpp (by positivity)
      _ ≤ (a * b) * (p * q) := Nat.mul_le_mul_right (p * q) haa
      _ = Q := by rw [hQR, ← heq]; ring
  have hbound := hc (a * p) ⟨a * p, ⟨hdiv, hlow⟩, by simp⟩
  have hpa := Nat.mul_le_mul_right p ha
  omega

theorem block_large_prime_unique {N c Q p q : ℕ} (hQ : 1 < Q)
    (hsq : Squarefree Q) (hμ : moebius Q = 1) (hc : Contained N c Q)
    (hp : p.Prime) (hq : q.Prime) (hpl : N < 2 * p) (hql : N < 2 * q)
    (hpm : Block c Q p) (hqm : Block c Q q) : p = q := by
  have hscale := large_prime_scale_one hQ hsq hμ hc hp hpl hpm
  subst c
  obtain ⟨dp, hdp, heqp⟩ := hpm
  obtain ⟨dq, hdq, heqq⟩ := hqm
  simp only [one_mul] at heqp heqq
  subst dp
  subst dq
  rcases lt_trichotomy p q with hlt | heq | hgt
  · exact False.elim (lower_large_prime_unique_ordered hsq hμ hc hp hq hlt hpl hdp hdq)
  · exact heq
  · exact False.elim (lower_large_prime_unique_ordered hsq hμ hc hq hp hgt hql hdq hdp)

theorem one_mem_of_large_prime {N c Q p : ℕ} (hQ : 1 < Q)
    (hsq : Squarefree Q) (hμ : moebius Q = 1) (hc : Contained N c Q)
    (hp : p.Prime) (hlarge : N < 2 * p) (hmem : Block c Q p) : Block c Q 1 := by
  have hscale := large_prime_scale_one hQ hsq hμ hc hp hlarge hmem
  subst c
  exact ⟨1, ⟨one_dvd Q, by simpa using hQ⟩, rfl⟩

noncomputable def coverage {ι : Type*} (I : Finset ι) (c Q : ι → ℕ)
    (weight : ι → ℝ) (x : ℕ) : ℝ := by
  classical
  exact ∑ i ∈ I, if Block (c i) (Q i) x then weight i else 0

theorem fractional_large_prime_coverage {ι : Type*} (I : Finset ι)
    (primes : Finset ℕ) (N : ℕ) (c Q : ι → ℕ) (weight : ι → ℝ)
    (hprimes : ∀ p ∈ primes, p.Prime ∧ N < 2 * p)
    (hblocks : ∀ i ∈ I, 1 < Q i ∧ Squarefree (Q i) ∧ moebius (Q i) = 1 ∧
      Contained N (c i) (Q i))
    (hweight : ∀ i ∈ I, 0 ≤ weight i) :
    (∑ p ∈ primes, coverage I c Q weight p) ≤ coverage I c Q weight 1 := by
  classical
  have hsingle (i : ι) (hi : i ∈ I) :
      (∑ p ∈ primes, if Block (c i) (Q i) p then weight i else 0) ≤
        if Block (c i) (Q i) 1 then weight i else 0 := by
    obtain ⟨hQ, hsq, hμ, hc⟩ := hblocks i hi
    by_cases hex : ∃ p ∈ primes, Block (c i) (Q i) p
    · obtain ⟨p, hpp, hpm⟩ := hex
      obtain ⟨hp, hpl⟩ := hprimes p hpp
      have h1 := one_mem_of_large_prime hQ hsq hμ hc hp hpl hpm
      rw [ite_eq_left h1]
      have heq : (∑ q ∈ primes, if Block (c i) (Q i) q then weight i else 0) = weight i := by
        rw [Finset.sum_eq_single p]
        · simp [hpm]
        · intro q hqp hne
          have hnot : ¬ Block (c i) (Q i) q := by
            intro hqm
            obtain ⟨hq, hql⟩ := hprimes q hqp
            exact hne (block_large_prime_unique hQ hsq hμ hc hq hp hql hpl hqm hpm)
          simp [hnot]
        · exact fun h => False.elim (h hpp)
      exact le_of_eq heq
    · have hz : (∑ p ∈ primes, if Block (c i) (Q i) p then weight i else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        have hnot : ¬ Block (c i) (Q i) p := fun h => hex ⟨p, hp, h⟩
        simp [hnot]
      rw [hz]
      split_ifs
      · exact hweight i hi
      · exact le_rfl
  unfold coverage
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum hsingle

theorem fractional_uncovered_lower_bound {ι : Type*} (I : Finset ι)
    (primes : Finset ℕ) (N : ℕ) (c Q : ι → ℕ) (weight : ι → ℝ)
    (hprimes : ∀ p ∈ primes, p.Prime ∧ N < 2 * p)
    (hblocks : ∀ i ∈ I, 1 < Q i ∧ Squarefree (Q i) ∧ moebius (Q i) = 1 ∧
      Contained N (c i) (Q i))
    (hweight : ∀ i ∈ I, 0 ≤ weight i)
    (horigin : coverage I c Q weight 1 ≤ 1) :
    (primes.card : ℝ) - 1 ≤ ∑ p ∈ primes, |1 - coverage I c Q weight p| := by
  have hcover := (fractional_large_prime_coverage I primes N c Q weight hprimes hblocks hweight).trans horigin
  have habs : (∑ p ∈ primes, (1 - coverage I c Q weight p)) ≤
      ∑ p ∈ primes, |1 - coverage I c Q weight p| :=
    Finset.sum_le_sum fun p _ => le_abs_self _
  rw [Finset.sum_sub_distrib] at habs
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at habs
  linarith

#print axioms fractional_large_prime_coverage
#print axioms fractional_uncovered_lower_bound
#print axioms balanced_factors
#print axioms large_prime_scale_one
#print axioms block_large_prime_unique
#print axioms one_mem_of_large_prime

end FTM.FoldedBlockCover
