import Price

/-! **125: the ledger at the zeros (Pedro's economics: apparent arbitrage is recursion).** By the explicit
formula, every energy is a ledger over the zeros: W(f, g) = Σ_ρ m_ρ F(γ_ρ) conj G(conj γ_ρ). For a curve
g and its mirror θg, the zero ρ books
  outside value   m_ρ G(γ) conj G(conj γ)      (in W(g)),
  self-dealing    m_ρ (G(γ)² + conj G(conj γ)²) (in X(g) = W(g, θg) + W(θg, g)).
A zero that is its own mirror (on the line, γ real) books self-dealing 2m Re G(γ)² against outside value
m|G(γ)|², and |Re G²| ≤ |G|²: at such a zero, recursion never earns more than the outside value. So if
every zero is its own mirror, |X(g)| ≤ 2W(g) for every curve, the step at every reach. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection
open scoped ComplexConjugate

noncomputable section

lemma Wsum_summable {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Summable (fun ρ : zetaZeroConfig.carrier => zetaZeroConfig.Wsummand f g ρ) :=
  (NWeilBridge.pair_explicit_formula hf hg hfc hgc).1

/-- **If every zero is its own mirror, self-dealing never beats outside value.** -/
theorem ledger_bound (hline : ∀ ρ ∈ zetaZeroConfig.carrier, ρ.re = 1 / 2)
    {g : ℝ → ℂ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    |X g| ≤ 2 * Wr g g := by
  have hm := contDiff_mirror hg
  have hmc := hcs_mirror hc
  have s1 := Wsum_summable hg hg hc hc
  have s2 := Wsum_summable hg hm hc hmc
  have s3 := Wsum_summable hm hg hmc hc
  have hmFT : ∀ z : ℂ, paperFT (mirror g) z = conj (paperFT g (conj z)) := fun z => EF.paperFT_tilde g z
  -- at a zero on the line, γ is real
  have hreal : ∀ ρ : zetaZeroConfig.carrier, conj (gammaOf (ρ : ℂ)) = gammaOf (ρ : ℂ) := by
    intro ρ
    have hre := hline ρ ρ.2
    apply Complex.ext
    · simp [gammaOf, Complex.div_re, Complex.div_im]
    · simp [gammaOf, Complex.div_re, Complex.div_im, hre]
  -- per-zero bookkeeping
  set a : zetaZeroConfig.carrier → ℝ := fun ρ => (zetaZeroConfig.Wsummand g g ρ).re
  set x : zetaZeroConfig.carrier → ℝ := fun ρ =>
    (zetaZeroConfig.Wsummand g (mirror g) ρ).re + (zetaZeroConfig.Wsummand (mirror g) g ρ).re
  have hpt : ∀ ρ, |x ρ| ≤ 2 * a ρ := by
    intro ρ
    simp only [x, a, ZeroConfig.Wsummand, hmFT, Complex.conj_conj, hreal ρ]
    set G := paperFT g (gammaOf (ρ : ℂ))
    set m : ℝ := (zetaZeroConfig.mult (ρ : ℂ) : ℝ)
    have hm0 : 0 ≤ m := Nat.cast_nonneg _
    have e1 : ((zetaZeroConfig.mult (ρ : ℂ) : ℂ) * G * conj G).re = m * ‖G‖ ^ 2 := by
      rw [mul_assoc, Complex.mul_conj', show ((zetaZeroConfig.mult (ρ : ℂ) : ℂ)) = ((m : ℝ) : ℂ) by simp [m]]
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have e2 : ((zetaZeroConfig.mult (ρ : ℂ) : ℂ) * G * G).re + ((zetaZeroConfig.mult (ρ : ℂ) : ℂ) * conj G * conj G).re =
        2 * m * (G * G).re := by
      rw [show ((zetaZeroConfig.mult (ρ : ℂ) : ℂ)) = ((m : ℝ) : ℂ) by simp [m], mul_assoc, mul_assoc,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← map_mul, Complex.conj_re]
      ring
    rw [e1, e2]
    have hGG : |(G * G).re| ≤ ‖G‖ ^ 2 := by
      calc |(G * G).re| ≤ ‖G * G‖ := Complex.abs_re_le_norm _
        _ = ‖G‖ ^ 2 := by rw [norm_mul, sq]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * m)]
    nlinarith
  -- sum the ledger
  have sa : Summable a := by simpa [a] using Complex.reCLM.summable s1
  have sx : Summable x := by
    simpa [x] using (Complex.reCLM.summable s2).add (Complex.reCLM.summable s3)
  have hX : X g = ∑' ρ, x ρ := by
    unfold X Wr ZeroConfig.W
    rw [Complex.re_tsum s2, Complex.re_tsum s3]
    rw [← Summable.tsum_add (by simpa using Complex.reCLM.summable s2) (by simpa using Complex.reCLM.summable s3)]
  have hW : Wr g g = ∑' ρ, a ρ := by
    unfold Wr ZeroConfig.W; rw [Complex.re_tsum s1]
  rw [hX, hW, abs_le]
  constructor
  · rw [← tsum_mul_left, ← tsum_neg]
    exact Summable.tsum_le_tsum (fun ρ => by have := abs_le.mp (hpt ρ); linarith) (sa.mul_left 2).neg sx
  · rw [← tsum_mul_left]
    exact Summable.tsum_le_tsum (fun ρ => (abs_le.mp (hpt ρ)).2) sx (sa.mul_left 2)

#print axioms ledger_bound

end
end N.Split
