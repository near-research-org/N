import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-! 081 — RH as "the births never lock above the equal split".
1. The prime clocks are independent: no two different collections of prime clocks turn at the same
   total rate (unique factorization in log form).
2. The doubling positivity: 3 + 4 cos θ + cos 2θ ≥ 0. Locking anti-phase at a rhythm forces locking in
   phase at the double rhythm.
3. Consequence (Mathlib, Mertens' argument): no locking on or right of the line Re s = 1.
4. RH restated: RH ⇔ no zero right of the equal split. -/
namespace N.Locking
open Complex

/-- The prime clocks are independent: equal total rates from prime clocks force equal collections. -/
theorem prime_clocks_independent (f g : ℕ →₀ ℕ) (hf : ∀ p ∈ f.support, p.Prime) (hg : ∀ p ∈ g.support, p.Prime)
    (h : (f.sum fun p k => (k : ℝ) * Real.log p) = g.sum fun p k => (k : ℝ) * Real.log p) : f = g := by
  have key : ∀ (u : ℕ →₀ ℕ), (∀ p ∈ u.support, p.Prime) →
      Real.log ((u.prod fun p k => p ^ k : ℕ) : ℝ) = u.sum fun p k => (k : ℝ) * Real.log p := by
    intro u hu
    rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
    · simp [Finsupp.sum, Real.log_pow]
    · intro p hp
      have := (hu p hp).pos
      positivity
  have hpos : ∀ (u : ℕ →₀ ℕ), (∀ p ∈ u.support, p.Prime) → (0 : ℝ) < (u.prod fun p k => p ^ k : ℕ) := by
    intro u hu
    exact_mod_cast Nat.pos_of_ne_zero (by
      rw [Finsupp.prod]; exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hu p hp).ne_zero)
  have heq : ((f.prod fun p k => p ^ k : ℕ) : ℝ) = (g.prod fun p k => p ^ k : ℕ) := by
    apply Real.log_injOn_pos (hpos f hf) (hpos g hg)
    rw [key f hf, key g hg, h]
  have hn : (f.prod fun p k => p ^ k) = g.prod fun p k => p ^ k := by exact_mod_cast heq
  rw [← Nat.prod_pow_factorization_eq_self hf, ← Nat.prod_pow_factorization_eq_self hg, hn]

/-- The doubling positivity (Mertens 1898). -/
theorem doubling_positivity (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
  have : 3 + 4 * Real.cos θ + Real.cos (2 * θ) = 2 * (1 + Real.cos θ) ^ 2 := by
    rw [Real.cos_two_mul]; ring
  rw [this]; positivity

/-- No locking on or right of the line Re s = 1. -/
theorem no_lock_from_one (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs


/-- RH restated: RH holds exactly when no zero lies right of the equal split (the mirror,
ζ's functional equation, carries any zero left of the line to one right of it). -/
theorem rh_iff_no_lock_above_half :
    RiemannHypothesis ↔ ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ 1 / 2 := by
  constructor
  · intro hRH s hs
    by_cases htriv : ∃ n : ℕ, s = -2 * (n + 1)
    · obtain ⟨n, rfl⟩ := htriv
      simp; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    · by_cases h1 : s = 1
      · exact absurd hs (no_lock_from_one s (by rw [h1]; simp))
      · exact (hRH s hs htriv h1).le
  · intro hno s hs htriv h1
    refine le_antisymm (hno s hs) ?_
    by_contra hlt
    push Not at hlt
    set t := 1 - s with ht
    have htre : 1 / 2 < t.re := by rw [ht]; simp; linarith
    have hs0 : s ≠ 0 := by
      rintro rfl; rw [riemannZeta_zero] at hs; norm_num at hs
    have htn : ∀ n : ℕ, t ≠ -n := by
      intro n hn; have := congrArg Complex.re hn; simp at this; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
    have ht1 : t ≠ 1 := by intro h; apply hs0; linear_combination -h + ht
    have hfe := riemannZeta_one_sub htn ht1
    rw [show 1 - t = s by rw [ht]; ring, hs] at hfe
    have hA : 2 * (2 * (Real.pi : ℂ)) ^ (-t) * Complex.Gamma t * Complex.cos ((Real.pi : ℂ) * t / 2) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_
      · exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (by
          intro h; have := congrArg Complex.re h; simp at this; linarith)).mpr (by
          exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      · exact Complex.Gamma_ne_zero_of_re_pos (by linarith)
      · intro hc
        obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hc
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        have htk : t = 2 * k + 1 := by
          have h2 : (Real.pi : ℂ) * (t - (2 * k + 1)) = 0 := by linear_combination 2 * hk
          have := (mul_eq_zero.mp h2).resolve_left hpi
          linear_combination this
        have hre : t.re = 2 * k + 1 := by rw [htk]; simp
        rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
          linarith
        · apply ht1; rw [htk, hk0]; simp
        · apply htriv
          refine ⟨(k - 1).toNat, ?_⟩
          have hk1 : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
          have : s = 1 - t := by rw [ht]; ring
          rw [this, htk]
          have hc : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
            have := congrArg (fun z : ℤ => (z : ℂ)) hk1; push_cast at this; exact this
          rw [hc]; ring
    have hzt : riemannZeta t = 0 := by
      rcases mul_eq_zero.mp hfe.symm with h | h
      · exact absurd h hA
      · exact h
    linarith [hno t hzt]

/-- The equal split is where unlocking can first hold: the births' coupling energy
Σ_p p^(−2σ) (the squared size of each prime clock's turn) is finite exactly when σ > 1/2. -/
theorem coupling_energy_finite_iff (σ : ℝ) :
    Summable (fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-2 * σ)) ↔ 1 / 2 < σ := by
  rw [Nat.Primes.summable_rpow]; constructor <;> intro h <;> linarith

end N.Locking
