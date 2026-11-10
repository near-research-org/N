import NWeilBridge
import GaussianConverse

/-! **The whole chain to the Riemann hypothesis, checked by Lean (108).**

Every proven piece enters as an imported theorem; every missing piece is a named hypothesis of
`RH_of_chain`. `#print axioms` at the end shows nothing else is used.

- Proven and imported: Weil's pairing as the zero sum (`NWeilBridge`, 093), and the criterion
  "Gaussian zero sums ≥ 0 ⇒ RiemannHypothesis" (`GaussianConverse.RH_of_zeroSide_nonneg`, 020).
- Proven here: Grothendieck's Hodge-index argument (`hodge_index`, 094), with real quantifiers.
- Hypotheses: h51 (5.1 Riemann–Roch growth on the square), h52 (5.2 effectivity), h53 (5.3 ampleness of
  the twist), hsquare (the square is a surface whose pairing is Weil's, on curves meeting neither fibre),
  hbridge (positivity on compactly supported curves meeting neither fibre ⇒ the Gaussian zero sums ≥ 0). -/

open Complex Zeta23

namespace N.Chain

/-- **Hodge index from 5.1, 5.2, 5.3** (Grothendieck; Hartshorne V.1.9). -/
theorem hodge_index {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (H : V) (Eff Ample : V → Prop)
    (h51 : ∀ D H', Ample H' → 0 < dot D D → 0 < dot D H' → ∃ m : ℕ, 0 < m ∧ Eff ((m : ℝ) • D))
    (h52 : ∀ E, Eff E → E ≠ 0 → 0 < dot E H)
    (h53 : ∀ D, dot D H = 0 → ∃ n : ℝ, Ample (D + n • H))
    (D : V) (hD : dot D H = 0) : dot D D ≤ 0 := by
  by_contra hpos
  push_neg at hpos
  obtain ⟨n, hn⟩ := h53 D hD
  have h1 : 0 < dot D (D + n • H) := by
    rw [map_add, map_smul, hD, smul_zero, add_zero]; exact hpos
  obtain ⟨m, hm, hE⟩ := h51 D _ hn hpos h1
  by_cases h0 : (m : ℝ) • D = 0
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hD0 : D = 0 := (smul_eq_zero.mp h0).resolve_left hm'
    rw [hD0] at hpos
    simp at hpos
  · have hpos2 := h52 _ hE h0
    rw [map_smul, LinearMap.smul_apply, hD, smul_zero] at hpos2
    exact lt_irrefl 0 hpos2

/-- Curves meeting neither fibre: compactly supported C² test functions with home and mirror zero. -/
def PoleFree (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ paperFT f (I / 2) = 0 ∧ paperFT f (-I / 2) = 0

/-- **The chain:** 5.1, 5.2, 5.3, the square carrying Weil's pairing, and the bridge to the Gaussian
probes imply Mathlib's Riemann hypothesis. -/
theorem RH_of_chain {V : Type*} [AddCommGroup V] [Module ℝ V]
    (dot : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (H : V) (Eff Ample : V → Prop)
    (h51 : ∀ D H', Ample H' → 0 < dot D D → 0 < dot D H' → ∃ m : ℕ, 0 < m ∧ Eff ((m : ℝ) • D))
    (h52 : ∀ E, Eff E → E ≠ 0 → 0 < dot E H)
    (h53 : ∀ D, dot D H = 0 → ∃ n : ℝ, Ample (D + n • H))
    (hsquare : ∀ f, PoleFree f → ∃ D : V, dot D H = 0 ∧ dot D D = -(zetaZeroConfig.W f f).re)
    (hbridge : (∀ f, PoleFree f → 0 ≤ (zetaZeroConfig.W f f).re) →
      ∀ a c : ℝ, 0 < a → 0 ≤ (WeilZetaProved.zeroSide a c).re) :
    RiemannHypothesis := by
  apply GaussianConverse.RH_of_zeroSide_nonneg
  apply hbridge
  intro f hf
  obtain ⟨D, hDH, hDD⟩ := hsquare f hf
  have := hodge_index dot H Eff Ample h51 h52 h53 D hDH
  linarith

#print axioms hodge_index
#print axioms RH_of_chain

end N.Chain
