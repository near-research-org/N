import FTN
import BSDRankSupport

/-!
Adapted from LeanMillenniumPrizeProblems (Apache-2.0), pinned in
`inventions/checker/benchmarks/upstream-sources.json`. This is the Clay rank statement, including
existence of the analytic continuation and finite rank. It does not assert the
refined leading-coefficient formula. No continuation is a theorem hypothesis.
-/
namespace Benchmarks.BSD

open scoped Classical

/-- The Clay incomplete Euler factor, omitting primes dividing twice the
discriminant. At every retained prime the reduction is nonsingular. -/
noncomputable def eulerFactor (W : WeierstrassCurve ℤ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  if ((p : ℕ) : ℤ) ∣ 2 * W.Δ then 1 else
    (1 - ((W.baseChange (ZMod (p : ℕ))).frobenius_trace : ℂ) * (p : ℂ) ^ (-s)
      + (p : ℂ) ^ (1 - 2 * s))⁻¹

/-- A witness must supply convergence, not just an equality to an unverified
infinite product with a junk default value. -/
def RankConjecture : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    ∃ L : ℂ → ℂ,
      (∀ s, AnalyticAt ℂ L s) ∧
      (∀ s : ℂ, (3 / 2 : ℝ) < s.re → HasProd (fun p => eulerFactor W p s) (L s)) ∧
      ∃ r : ℕ,
        WeierstrassCurve.rank (W.baseChange ℚ) = (r : ENat) ∧
        analyticOrderAt L 1 = (r : ENat)

end Benchmarks.BSD

#print axioms Benchmarks.BSD.RankConjecture
