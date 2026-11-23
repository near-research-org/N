import WeilHole
import ChainSide

/-! # The kernel stated in N alone

Both sides of Weil's inequality, in N's own objects:

- **chain side:** the log-derivative, on the critical line, of the Mellin transform of the
  first see-through word's Gaussian (`seeMellin`). Every see-through word m·m contributes
  seeMellin·m^(−s), and their sum is the completed zeta (057 `completedZeta_eq_sum_seeThrough`).
  The constant π inside is the self-duality constant of the see-through words (057).
- **glyph side:** Σ Λ(n) n^(−1/2) cos(t log n) over glyph words, with log forced by the
  chain (057 `additive_monotone_eq_log`).

`chainDensity_eq` proves that the chain side defined this way is exactly the classical
density Re ψ(1/4 + it/2) − log π used in 055's computations. -/

open Complex Real

namespace N.SeeThrough

/-- The see-through Mellin transform: Mellin of e^(−π t), at s/2. -/
noncomputable def seeMellin (s : ℂ) : ℂ := mellin (fun t : ℝ => ((Real.exp (-(π * t)) : ℝ) : ℂ)) (s / 2)

/-- The chain density, defined from the see-through words alone. -/
noncomputable def chainDensity (t : ℝ) : ℝ := 2 * (logDeriv seeMellin (1 / 2 + t * I)).re


/-- **The see-through chain density is the classical archimedean density.** -/
theorem chainDensity_eq (t : ℝ) :
    chainDensity t = (digamma (1 / 4 + t * I / 2)).re - Real.log π := by
  have hloc : seeMellin =ᶠ[nhds (1 / 2 + t * I)] Gammaℝ := by
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [hopen.mem_nhds (by simp)] with s hs
    exact (N.Constants.gammaR_eq_mellin_see hs).symm
  rw [chainDensity, N.Constants.chain_density_eq]
  congr 2
  rw [logDeriv_apply, logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]

/-- The glyph density at frequency t, over the glyph words below e^S. -/
noncomputable def glyphDensity (S t : ℝ) : ℝ :=
  ((N.Weil.intSystem S).map fun p => 2 * p.2 / Real.sqrt p.1 * Real.cos (t * Real.log p.1)).sum

/-- **The kernel in N alone (frequency form):** for every support S and every even
continuous test function f on [−S/2, S/2], with F its Fourier transform,
  2·F(i/2)² + (1/π) ∫_0^∞ F(t)² (chainDensity t − glyphDensity S t) dt ≥ 0. -/
def SeeThroughKernel : Prop :=
  ∀ S : ℝ, 0 < S → ∀ f : ℝ → ℝ, Continuous f → (∀ u, f (-u) = f u) → (∀ u, S / 2 < |u| → f u = 0) →
    let F : ℝ → ℝ := fun t => ∫ u, f u * Real.cos (t * u)
    let Fi : ℝ := ∫ u, f u * Real.exp (-u / 2)
    0 ≤ 2 * Fi ^ 2 + (1 / π) * ∫ t in Set.Ioi (0 : ℝ), F t ^ 2 * (chainDensity t - glyphDensity S t)

def fromSeeThrough : N.Verita RiemannHypothesis :=
  .use (.hole "Weil's criterion, frequency form (Weil 1952; Bombieri 2000): classical, not yet in Lean"
      (SeeThroughKernel → RiemannHypothesis))
    (.hole "KERNEL (N alone): see-through self-duality energy ≥ glyph energy, at every window"
      SeeThroughKernel)

#eval fromSeeThrough.trace
#print axioms chainDensity_eq

end N.SeeThrough
