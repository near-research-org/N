import PrimeNumberTheoremAnd.IEANTN.ZetaDefinitions
import ZetaPartialFractions
import WeilZeroSideProved
import GaussianConverse

/-! Gaussian positivity criterion on the zero side.

Convergence and both directions of the equivalence with Mathlib's Riemann hypothesis
are proved. Unconditional positivity of these zero sums is not established here.

A zero `ρ = 1/2 + i t` has frequency `t = -i (ρ - 1/2)`. Under RH each frequency is
real and each Gaussian probe contributes a nonnegative real number. Conversely,
an off-line zero creates a positive maximal exponential growth rate. An unbounded
sequence of simultaneous phase returns makes its finite maximizing contribution
negative; dominated convergence controls the full multiplicity-weighted zero sum.

Connecting this zero-side criterion to an independently positive prime-side formula
is a separate task. No explicit-formula bridge is asserted by this module. -/

namespace WeilZeta

open Complex

/-- The Weil probe on the frequency side, `z² e^{-z²}`: real and `≥ 0` on the real line. -/
noncomputable def probe (z : ℂ) : ℂ := z ^ 2 * exp (-z ^ 2)

/-- The frequency of a zero: `ρ = 1/2 + i t` with `t = -i (ρ - 1/2)`. -/
noncomputable def freq (ρ : ℂ) : ℂ := -I * (ρ - 1 / 2)

/-- The zero side of Weil's formula for the probe of width `a` centred at height `c`:
the sum over the zeros in the critical strip, counted with multiplicity. -/
noncomputable def zeroSide (a c : ℝ) : ℂ :=
  riemannZeta.zeroes_sum (.Ioo 0 1) (.univ : Set ℝ) (fun ρ ↦ probe (a * (freq ρ - c)))

theorem summable_zeroSide (a c : ℝ) :
    Summable (fun ρ : riemannZeta.zeroes_rect (.Ioo 0 1) (.univ : Set ℝ) ↦
      probe (a * (freq ρ.val - c)) * (riemannZeta.order ρ.val : ℂ)) := by
  exact WeilZetaProved.summable_zeroSide a c

theorem zeroSide_nonneg_of_RH (hRH : RiemannHypothesis) (a c : ℝ) :
    0 ≤ (zeroSide a c).re := by
  exact WeilZetaProved.zeroSide_nonneg_of_RH hRH a c

/-- The complete zero-side converse, including the infinite tail and all multiplicities. -/
theorem RH_of_zeroSide_nonneg (h : ∀ a c : ℝ, 0 < a → 0 ≤ (zeroSide a c).re) :
    RiemannHypothesis := by
  exact GaussianConverse.RH_of_zeroSide_nonneg h

theorem RH_iff_zeroSide_nonneg :
    RiemannHypothesis ↔ ∀ a c : ℝ, 0 < a → 0 ≤ (zeroSide a c).re :=
  ⟨fun hRH a c _ ↦ zeroSide_nonneg_of_RH hRH a c, RH_of_zeroSide_nonneg⟩

end WeilZeta

/-- info: 'WeilZeta.summable_zeroSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilZeta.summable_zeroSide
/-- info: 'WeilZeta.zeroSide_nonneg_of_RH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilZeta.zeroSide_nonneg_of_RH
/-- info: 'WeilZeta.RH_of_zeroSide_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilZeta.RH_of_zeroSide_nonneg
/-- info: 'WeilZeta.RH_iff_zeroSide_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeilZeta.RH_iff_zeroSide_nonneg
