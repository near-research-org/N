import EtaSeries
import RHSerialization.NativeEta

/-!
RH expressed through the finite arithmetic construction and its prime-stage limit.
The theorem proves equality of conjecture meanings. It neither proves RH nor
certifies a disputed/unimplemented flat native rendering.
-/
namespace RHSerialization.Native
noncomputable section
open Filter
open scoped Topology

theorem zero_value (z : ℂ) : zero.eval z = 0 := by
  simp [zero, unit, unitLabel, Expr.eval]

theorem unit_value (z : ℂ) : unit.eval z = 1 := by
  simp [unit, unitLabel, Expr.eval]

/-- Null completion of actual finite native windings at actual prime stages. -/
def PrimeNull (z : ℂ) : Prop :=
  Tendsto (fun k : ℕ => (etaPartial (primeStage k)).eval z) atTop (𝓝 (zero.eval z))

theorem primeNull_iff {z : ℂ} (hz : 0 < z.re) :
    PrimeNull z ↔ pairedEta z = 0 := by
  constructor
  · intro h
    have heq := tendsto_nhds_unique (etaPrimePartial_tendsto hz) h
    simpa only [zero_value] using heq
  · intro h
    unfold PrimeNull
    simpa only [h, zero_value] using etaPrimePartial_tendsto hz

/-- All numerical constants and the completed zero test are supplied by the
native construction; Lean supplies quantification, implication, order, and the
real component of the input expression. -/
def NativeRiemannHypothesis : Prop :=
  ∀ z : ℂ, (zero.eval z).re < z.re → z.re < (unit.eval z).re →
    PrimeNull z → z.re = (half.eval z).re

theorem nativeRiemannHypothesis_iff_pairedEta :
    NativeRiemannHypothesis ↔ PairedEtaRiemannHypothesis := by
  have hhalf (z : ℂ) : (half.eval z).re = 1 / 2 := by
    rw [half_value]
    norm_num
  simp only [NativeRiemannHypothesis, PairedEtaRiemannHypothesis,
    zero_value, unit_value, hhalf, Complex.zero_re, Complex.one_re]
  constructor
  · intro h z hpos hlt heta
    simpa using h z hpos hlt ((primeNull_iff hpos).mpr heta)
  · intro h z hpos hlt hnull
    simpa using h z hpos hlt ((primeNull_iff hpos).mp hnull)

/-- The semantic construction expresses precisely mathlib's full RH statement. -/
theorem nativeRiemannHypothesis_iff :
    NativeRiemannHypothesis ↔ RiemannHypothesis :=
  nativeRiemannHypothesis_iff_pairedEta.trans riemannHypothesis_iff_pairedEta.symm

#print axioms primeNull_iff
#print axioms nativeRiemannHypothesis_iff
end
end RHSerialization.Native
