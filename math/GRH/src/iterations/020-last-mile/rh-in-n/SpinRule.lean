import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The rule "zeta is the spin of all prime towers", and what it forces. -/

namespace SpinRule

/-- The turns of all prime towers at real part `σ` carry finite energy exactly when `σ > 1/2`. -/
theorem tower_energy_finite_iff (σ : ℝ) :
    Summable (fun p : Nat.Primes => ((p : ℝ) ^ (-σ)) ^ 2) ↔ 1 / 2 < σ := by
  have h : (fun p : Nat.Primes => ((p : ℝ) ^ (-σ)) ^ 2) =
      fun p : Nat.Primes => (p : ℝ) ^ (-2 * σ) := by
    funext p
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  rw [h, Nat.Primes.summable_rpow]
  constructor <;> intro h <;> linarith

theorem log_prod_pow (a : ℕ →₀ ℕ) (ha : ∀ p ∈ a.support, p.Prime) :
    Real.log ((a.prod (· ^ ·) : ℕ) : ℝ) = a.sum fun p k => (k : ℝ) * Real.log p := by
  unfold Finsupp.prod Finsupp.sum
  push_cast
  rw [Real.log_prod]
  · exact Finset.sum_congr rfl fun p _ => Real.log_pow _ _
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (ha p hp).ne_zero)

/-- Two spins of prime towers that turn by the same total angle are the same spin: the prime
spins are independent. This is unique factorization. -/
theorem prime_spins_independent (a b : ℕ →₀ ℕ) (ha : ∀ p ∈ a.support, p.Prime)
    (hb : ∀ p ∈ b.support, p.Prime)
    (h : (a.sum fun p k => (k : ℝ) * Real.log p) = b.sum fun p k => (k : ℝ) * Real.log p) :
    a = b := by
  have hA : 0 < a.prod (· ^ ·) := Finset.prod_pos fun p hp => pow_pos (ha p hp).pos _
  have hB : 0 < b.prod (· ^ ·) := Finset.prod_pos fun p hp => pow_pos (hb p hp).pos _
  have hAr : (0 : ℝ) < (a.prod (· ^ ·) : ℕ) := by exact_mod_cast hA
  have hBr : (0 : ℝ) < (b.prod (· ^ ·) : ℕ) := by exact_mod_cast hB
  have hreal : ((a.prod (· ^ ·) : ℕ) : ℝ) = (b.prod (· ^ ·) : ℕ) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr hAr) (Set.mem_Ioi.mpr hBr)
      (by rw [log_prod_pow a ha, log_prod_pow b hb, h])
  have hnat : a.prod (· ^ ·) = b.prod (· ^ ·) := by exact_mod_cast hreal
  have := congrArg Nat.factorization hnat
  rwa [Nat.prod_pow_factorization_eq_self ha, Nat.prod_pow_factorization_eq_self hb] at this

/-- On the edge `Re s = 1`: weights 3, 4, 1 on the notches at angles `0, θ, 2θ` add up to twice a
square, so they never go negative. -/
theorem three_four_one (θ : ℝ) :
    3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
  rw [Real.cos_two_mul]
  ring

/-- With smoothness, the real zeta has no zeros on or right of the edge. -/
theorem no_zero_from_edge (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs

/-- A fake zeta that obeys the spin rule right of 1 but is free elsewhere. -/
noncomputable def spinFake (s : ℂ) : ℂ :=
  if 1 < s.re then riemannZeta s else if s = 0 then -(1 / 2) else 0

theorem spinFake_spin_rule (s : ℂ) (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = spinFake s := by
  rw [spinFake, if_pos hs, riemannZeta_eulerProduct_tprod hs]

theorem spinFake_zero : spinFake 0 = -(1 / 2) := by
  simp [spinFake]

theorem spinFake_trivial_zero (n : ℕ) : spinFake (-(1 + 1) * ((n : ℂ) + 1)) = 0 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hre : ¬ 1 < (-(1 + 1) * ((n : ℂ) + 1)).re := by
    norm_num
    linarith
  have hne : (-(1 + 1) * ((n : ℂ) + 1)) ≠ 0 := by
    have : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact mul_ne_zero (by norm_num) this
  rw [spinFake, if_neg hre, if_neg hne]

theorem spinFake_claim_fails :
    ¬ ∀ s : ℂ, spinFake s = 0 → (∀ n : ℕ, s ≠ -(1 + 1) * ((n : ℂ) + 1)) → s ≠ 1 →
      s.re = 1 / 2 := by
  intro h
  have key := h (3 / 4) (by norm_num [spinFake])
    (by
      intro n hn
      have hre := congrArg Complex.re hn
      norm_num at hre
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
    (by norm_num)
  norm_num at key

end SpinRule

#print axioms SpinRule.tower_energy_finite_iff
#print axioms SpinRule.prime_spins_independent
#print axioms SpinRule.three_four_one
#print axioms SpinRule.no_zero_from_edge
#print axioms SpinRule.spinFake_spin_rule
#print axioms SpinRule.spinFake_trivial_zero
#print axioms SpinRule.spinFake_claim_fails
