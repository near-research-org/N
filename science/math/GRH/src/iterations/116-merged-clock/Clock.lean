import Chain

/-! **116: the merged clock, and where its energy conservation stops carrying over.**

1. **The births' clock.** Each birth p is a pure rotation at speed log p. Merged, the clock sits at
   `phase t p = t · log p` on all births at once; it composes (`phase_add`). A mode k (exponents k_p)
   turns with energy E(k) = Σ k_p log p, a real rate (`mode_reading`), so it never grows or decays
   (`mode_conserved`). The energy of the flower n is log n (`flower_energy`): merging.
2. **The dual clock.** Through Weil's explicit formula the zeros are the energies of the dual clock.
   It conserves energy (every rhythm real) **iff Weil's pairing is positive**:
   `RH_iff_weil : RiemannHypothesis ↔ ∀ f, PoleFree f → 0 ≤ Re W(f, f)`.
   (→, `weil_of_RH`): real rhythms make every term |F(γ)|² ≥ 0. (←): the chain (108, hbridge).

So conservation on the births' side is automatic (log n is real whatever RH says); it carries over
to the zeros' side exactly when Weil's pairing is positive: P4. -/

namespace N.MergedClock

open Complex Zeta23 Kadiri N.Chain
open scoped ComplexConjugate

noncomputable section

/-! ### 1. The births' clock -/

/-- Where the merged clock sits at time t: every birth p at angle t · log p. -/
def phase (t : ℝ) (p : ℕ) : ℝ := t * Real.log p

/-- **It composes:** running for t then s is running for t + s. -/
theorem phase_add (t s : ℝ) (p : ℕ) : phase (t + s) p = phase t p + phase s p := by
  unfold phase; ring

/-- The energy of a mode with exponents k: E(k) = Σ k_p · log p. -/
def energy (k : ℕ →₀ ℕ) : ℝ := ∑ p ∈ k.support, (k p : ℝ) * Real.log p

/-- **Each mode is a pure rotation at its energy.** -/
theorem mode_reading (k : ℕ →₀ ℕ) (t : ℝ) :
    cexp (I * ∑ p ∈ k.support, ((k p : ℝ) * phase t p : ℝ)) = cexp (I * (t * energy k : ℝ)) := by
  congr 2
  unfold energy phase
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- **Energy is conserved:** a mode's amplitude never grows or decays. -/
theorem mode_conserved (k : ℕ →₀ ℕ) (t : ℝ) : ‖cexp (I * (t * energy k : ℝ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **Merging:** the energy of the flower n (its exponents) is log n. -/
theorem flower_energy {n : ℕ} (hn : n ≠ 0) : energy n.factorization = Real.log n := by
  unfold energy
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Nat.cast_finsuppProd, Finsupp.prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have : 0 < p := (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)).pos
    positivity

/-! ### 2. The dual clock: conservation ⇔ Weil positivity -/

/-- **If every rhythm is real, Weil's pairing is positive** (every term is |F(γ)|²·order). -/
theorem weil_of_RH (hRH : RiemannHypothesis) (f : ℝ → ℂ) : 0 ≤ (zetaZeroConfig.W f f).re := by
  rw [N.HBridge.W_eq_sum]
  have hterm : ∀ ρ : NontrivialZeros,
      (paperFT f (gammaOf (ρ : ℂ)) * conj (paperFT f (conj (gammaOf (ρ : ℂ))))) *
        ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ) =
      ((normSq (paperFT f (gammaOf (ρ : ℂ))) * ((riemannZeta.order (ρ : ℂ) : ℤ) : ℝ) : ℝ) : ℂ) := by
    intro ρ
    have hre : (ρ : ℂ).re = 1 / 2 := by
      refine hRH (ρ : ℂ) (riemannZeta_nontrivialZero_zero ρ) ?_ (nontrivialZero_ne_one ρ)
      rintro ⟨n, hn⟩
      have h0 : 0 < (ρ : ℂ).re := ρ.property.1.1
      rw [hn] at h0
      simp at h0
      linarith
    have hγ : conj (gammaOf (ρ : ℂ)) = gammaOf (ρ : ℂ) := by
      rw [Complex.conj_eq_iff_im, N.HBridge.gammaOf_im, hre]; ring
    rw [hγ, Complex.mul_conj]
    push_cast
    ring
  rw [tsum_congr hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  refine tsum_nonneg fun ρ => mul_nonneg (normSq_nonneg _) ?_
  exact_mod_cast riemannZeta_order_nonneg (nontrivialZero_ne_one ρ)

/-- **The dual clock conserves energy exactly when Weil's pairing is positive.** -/
theorem RH_iff_weil :
    RiemannHypothesis ↔ ∀ f : ℝ → ℂ, PoleFree f → 0 ≤ (zetaZeroConfig.W f f).re := by
  constructor
  · intro hRH f _; exact weil_of_RH hRH f
  · intro h
    exact GaussianConverse.RH_of_zeroSide_nonneg (hbridge_proved h)

#print axioms phase_add
#print axioms mode_reading
#print axioms mode_conserved
#print axioms flower_energy
#print axioms weil_of_RH
#print axioms RH_iff_weil

end
end N.MergedClock
