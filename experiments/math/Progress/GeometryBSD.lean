import BSDDefinitions
import Mathlib.Analysis.Analytic.Uniqueness

/-!
Progress on the existing BSD target: the entire function requested by its
Euler-product clause is unique. Thus its order of vanishing is fixed by the
actual curve's Euler factors; a proof cannot freely choose an entire function
having the desired rank. This proves uniqueness, not existence or BSD.
-/

namespace Benchmarks.BSD

open Filter Topology

/-- Precisely the analytic/Euler-product clauses already required by RankConjecture. -/
def HasEulerContinuation (W : WeierstrassCurve ℤ) (L : ℂ → ℂ) : Prop :=
  (∀ s, AnalyticAt ℂ L s) ∧
    ∀ s : ℂ, (3 / 2 : ℝ) < s.re → HasProd (fun p => eulerFactor W p s) (L s)

/-- The prescribed Euler factors uniquely determine any entire continuation. -/
theorem eulerContinuation_unique (W : WeierstrassCurve ℤ) {L M : ℂ → ℂ}
    (hL : HasEulerContinuation W L) (hM : HasEulerContinuation W M) : L = M := by
  apply AnalyticOnNhd.eq_of_eventuallyEq (fun s _ => hL.1 s) (fun s _ => hM.1 s)
    (z₀ := (2 : ℂ))
  have hnhds : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), (3 / 2 : ℝ) < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hnhds] with s hs
  exact (hL.2 s hs).unique (hM.2 s hs)

/-- In particular, analytic rank cannot be changed by selecting another
continuation of the same curve's product. -/
theorem analyticOrder_independent_of_continuation (W : WeierstrassCurve ℤ)
    {L M : ℂ → ℂ} (hL : HasEulerContinuation W L) (hM : HasEulerContinuation W M) :
    analyticOrderAt L 1 = analyticOrderAt M 1 := by
  rw [eulerContinuation_unique W hL hM]

/-- A single nonzero value of an entire continuation is enough to ensure that
its order at 1 is finite. Obtaining such a value from the Euler product is a
separate obligation; it is not silently assumed in the benchmark. -/
theorem finite_order_of_nonzero_value (W : WeierstrassCurve ℤ) {L : ℂ → ℂ}
    (hL : HasEulerContinuation W L) {s : ℂ} (hs : L s ≠ 0) :
    analyticOrderAt L 1 ≠ ⊤ := by
  intro htop
  have hz : L = 0 :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL.1).mp htop
  exact hs (congrFun hz s)

/-- Once the actual entire continuation is constructed, the rank clause is
exactly a finite derivative certificate: all lower derivatives vanish, while
the derivative at the rational-point rank does not. This uses no assumed BSD
instance and does not assert those derivative values. -/
theorem rank_clause_iff_derivative_certificate (W : WeierstrassCurve ℤ)
    {L : ℂ → ℂ} (hL : HasEulerContinuation W L) :
    (∃ r : ℕ, WeierstrassCurve.rank (W.baseChange ℚ) = (r : ENat) ∧
      analyticOrderAt L 1 = (r : ENat)) ↔
    ∃ r : ℕ, WeierstrassCurve.rank (W.baseChange ℚ) = (r : ENat) ∧
      (∀ k < r, iteratedDeriv k L 1 = 0) ∧ iteratedDeriv r L 1 ≠ 0 := by
  simp only [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL.1 1)]

end Benchmarks.BSD

#print axioms Benchmarks.BSD.eulerContinuation_unique
#print axioms Benchmarks.BSD.analyticOrder_independent_of_continuation
#print axioms Benchmarks.BSD.finite_order_of_nonzero_value
#print axioms Benchmarks.BSD.rank_clause_iff_derivative_certificate
