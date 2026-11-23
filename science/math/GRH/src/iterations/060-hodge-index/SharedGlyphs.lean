import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! **A tower of exact positivities: the shared-glyph kernel.**

For σ ≥ 0, K_σ(m, n) = gcd(m, n)^(2σ) / (m n)^σ = e^(−σ·d(m,n)), where
d(m, n) = log(lcm/gcd) is the size of the glyphs the two words do not share. It is an exact
positive kernel: with the Jordan function J(d) = Σ_{e | d} μ(d/e) e^(2σ) ≥ 0,
gcd(m, n)^(2σ) = Σ_{d | m, d | n} J(d), so

  Σ_{m,n} a_m a_n K_σ(m, n) = Σ_d J(d) · (Σ_{d | m} a_m m^(−σ))² ≥ 0,

one square per common sub-word d (Smith's GCD-matrix argument). -/

open ArithmeticFunction Finset

namespace N.Hodge

/-- n ↦ n^α as a real arithmetic function. -/
noncomputable def rpowF (α : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (n : ℝ) ^ α, by simp⟩

theorem rpowF_apply (α : ℝ) {n : ℕ} (hn : n ≠ 0) : rpowF α n = (n : ℝ) ^ α := by
  simp [rpowF, hn]

theorem rpowF_mult (α : ℝ) : (rpowF α).IsMultiplicative := by
  refine ⟨by simp [rpowF], fun {m n} _ => ?_⟩
  rcases eq_or_ne m 0 with rfl | hm; · simp [rpowF]
  rcases eq_or_ne n 0 with rfl | hn; · simp [rpowF]
  rw [rpowF_apply α (mul_ne_zero hm hn), rpowF_apply α hm, rpowF_apply α hn]
  push_cast; exact Real.mul_rpow (by positivity) (by positivity)

/-- Jordan's function J_α = μ * n^α. -/
noncomputable def jordan (α : ℝ) : ArithmeticFunction ℝ := (moebius : ArithmeticFunction ℝ) * rpowF α

theorem jordan_sum (α : ℝ) {n : ℕ} (hn : n ≠ 0) : ∑ d ∈ n.divisors, jordan α d = (n : ℝ) ^ α := by
  have h : jordan α * (zeta : ArithmeticFunction ℝ) = rpowF α := by
    rw [jordan, mul_comm (moebius : ArithmeticFunction ℝ), mul_assoc, coe_moebius_mul_coe_zeta, mul_one]
  rw [← rpowF_apply α hn, ← h, coe_mul_zeta_apply]

theorem jordan_nonneg {α : ℝ} (hα : 0 ≤ α) (n : ℕ) : 0 ≤ jordan α n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hmul : (jordan α).IsMultiplicative :=
    isMultiplicative_moebius.intCast.mul (rpowF_mult α)
  rw [IsMultiplicative.multiplicative_factorization _ hmul hn]
  refine Finset.prod_nonneg fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  set k := n.factorization p
  have hk : 0 < k := Nat.Prime.factorization_pos_of_dvd hpp hn
    (Nat.dvd_of_mem_primeFactors (by simpa using hp))
  -- J(p^k) = p^(kα) − p^((k−1)α) ≥ 0
  have hsum := jordan_sum α (pow_ne_zero k hpp.ne_zero)
  have hsum' := jordan_sum α (pow_ne_zero (k - 1) hpp.ne_zero)
  rw [Nat.sum_divisors_prime_pow hpp, Finset.sum_range_succ] at hsum
  rw [Nat.sum_divisors_prime_pow hpp] at hsum'
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  rw [hk1] at hsum'
  have hle : ((p ^ (k - 1) : ℕ) : ℝ) ^ α ≤ ((p ^ k : ℕ) : ℝ) ^ α :=
    Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right hpp.pos (Nat.sub_le k 1)) hα
  linarith

/-- **The shared-glyph kernel is positive:** Σ a_m a_n gcd(m,n)^(2σ) (mn)^(−σ) ≥ 0. -/
theorem shared_glyph_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (S : Finset ℕ) (hS : ∀ m ∈ S, m ≠ 0)
    (a : ℕ → ℝ) :
    0 ≤ ∑ m ∈ S, ∑ n ∈ S, a m * a n * (((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ) *
      (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) := by
  set D := S.biUnion Nat.divisors
  set b : ℕ → ℕ → ℝ := fun d m => if d ∣ m then a m * (m : ℝ) ^ (-σ) else 0
  have key : ∀ m ∈ S, ∀ n ∈ S, ((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ) =
      ∑ d ∈ D, jordan (2 * σ) d * (if d ∣ m then 1 else 0) * (if d ∣ n then 1 else 0) := by
    intro m hm n hn
    have hg : Nat.gcd m n ≠ 0 := Nat.gcd_ne_zero_left (hS m hm)
    rw [← jordan_sum (2 * σ) hg]
    rw [← Finset.sum_subset (s₁ := (Nat.gcd m n).divisors) (s₂ := D)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      have hdg : d ∣ Nat.gcd m n := Nat.dvd_of_mem_divisors hd
      rw [if_pos (hdg.trans (Nat.gcd_dvd_left m n)), if_pos (hdg.trans (Nat.gcd_dvd_right m n))]
      ring
    · intro d hd
      exact Finset.mem_biUnion.mpr ⟨m, hm, Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.gcd_dvd_left m n), hS m hm⟩⟩
    · intro d _ hd
      by_cases h1 : d ∣ m
      · by_cases h2 : d ∣ n
        · exact absurd (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h1 h2, hg⟩) hd
        · simp [h2]
      · simp [h1]
  have expand : ∑ m ∈ S, ∑ n ∈ S, a m * a n * (((Nat.gcd m n : ℕ) : ℝ) ^ (2 * σ) *
      (m : ℝ) ^ (-σ) * (n : ℝ) ^ (-σ)) =
      ∑ m ∈ S, ∑ n ∈ S, ∑ d ∈ D, jordan (2 * σ) d * (b d m * b d n) := by
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    rw [key m hm n hn, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [b]
    split_ifs <;> ring
  have swap : ∑ m ∈ S, ∑ n ∈ S, ∑ d ∈ D, jordan (2 * σ) d * (b d m * b d n) =
      ∑ d ∈ D, jordan (2 * σ) d * (∑ m ∈ S, b d m) ^ 2 := by
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  rw [expand, swap]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (jordan_nonneg (by linarith) d) (sq_nonneg _)

#print axioms shared_glyph_nonneg

end N.Hodge
