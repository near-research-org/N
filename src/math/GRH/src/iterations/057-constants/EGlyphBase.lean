import PrimeNumberTheoremAnd.Erdos970.Consequences

/-! **e in N: the base where the glyphs keep pace with the chain.**

Weigh each glyph p by its size in base b, log_b p, and count the glyphs before x:
θ_b(x) = Σ_{p ≤ x} log_b p. This weighted glyph count runs level with the chain,
θ_b(x) ~ x, for exactly one base: b = e. (The prime number theorem, θ ~ x, is in the
slice's PrimeNumberTheoremAnd; this restates it as the definition of e.) -/

open Filter Asymptotics Topology
open scoped Chebyshev

namespace N.Constants

theorem e_is_the_glyph_base (b : ℝ) (hb : 1 < b) :
    (fun x => θ x / Real.log b) ~[atTop] id ↔ b = Real.exp 1 := by
  have hlog : 0 < Real.log b := Real.log_pos hb
  have hne : ∀ᶠ x : ℝ in atTop, id x ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx using hx.ne'
  have hθ : Tendsto (fun x => θ x / x) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hne).mp Erdos970.chebyshev_asymptotic
  have hlim : Tendsto (fun x => (θ x / Real.log b) / id x) atTop (𝓝 (1 / Real.log b)) := by
    have := hθ.div_const (Real.log b)
    refine this.congr fun x => ?_
    simp [id]; ring
  rw [isEquivalent_iff_tendsto_one hne]
  constructor
  · intro h
    have h1 := tendsto_nhds_unique hlim h
    have : Real.log b = 1 := by field_simp at h1; linarith
    rw [← this, Real.exp_log (by linarith)]
  · intro hbe
    have : Real.log b = 1 := by rw [hbe, Real.log_exp]
    rw [this, div_one] at hlim
    refine hlim.congr fun x => ?_
    simp [this, Pi.div_apply]

#print axioms e_is_the_glyph_base

end N.Constants
