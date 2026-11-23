import FTNSelfGap
import FTNSolvedRegion
import FTNSpinSymmetry
import FTNExistenceGap
import FTNLaplaceSymmetry
import FTNGapPDE

/-!
# The PDE gap on the two-variable range

`RangeGap` says that the integral's first part obeys the PDE of `FTNGapPDE`,

    ε^((g + h)·τ) = ε^(0·τ),

at every pair of variables in a range that leaves out two proved parts:

* `FTNLaplaceGap.laplaceAt_of_known` proves the PDE wherever `τ·t` exceeds one
  half (there the integral converges), with no hypothesis;
* `FTNLaplaceSymmetry.laplaceAt_neg` proves that the PDE at `u` gives it at `-u`;
* so only `0 < t`, `τ·t ≤ 1/2`, `0 ≤ u` remains.

The statement is about the integral itself; nothing is extended.
`RH_iff_rangeGap` proves that RH holds exactly when it is true. RH is not
proved here. `FTNGap` states this same range as the gap; `FTNNarrowing` shows
what narrower statements Lean's zero convention allows.
-/
namespace FTNRangeGap
open FTNSwayPDE FTNGapPDE FTNLaplaceGap

/-- The integral obeys the PDE at every pair with `0 < t`, `τ·t ≤ 1/2`, `0 ≤ u`. -/
def RangeGap : Prop :=
  ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → 0 ≤ u → PDE t u

/-- RH is exactly the PDE on the whole range `0 < t`. -/
theorem RH_iff_laplaceGap : RiemannHypothesis ↔ LaplaceGap :=
  FTNLaplaceGap.RH_iff_laplaceGap
    (fun hRH _ u ht => FTNSelfGap.swayIntegral_eq_filled_of_RH hRH ht u)

/-- The whole range follows from the remaining range: the rest is already proved. -/
theorem laplaceGap_iff_rangeGap : LaplaceGap ↔ RangeGap := by
  constructor
  · intro h t u ht _ _
    exact (pde_iff t u).mpr (h t u ht)
  · intro h
    rw [laplaceGap_iff_strip]
    intro t u ht hle
    rcases le_total 0 u with hu | hu
    · exact (pde_iff t u).mp (h t u ht hle hu)
    · have h' := FTNLaplaceSymmetry.laplaceAt_neg
        ((pde_iff t (-u)).mp (h t (-u) ht hle (neg_nonneg.mpr hu)))
      rwa [neg_neg] at h'

theorem RH_iff_rangeGap : RiemannHypothesis ↔ RangeGap :=
  RH_iff_laplaceGap.trans laplaceGap_iff_rangeGap

/-! ## Equivalent forms of the same gap -/

/-- The same range with the pair of first-derivative equalities between the two parts. -/
def RatePairGap : Prop :=
  ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → 0 ≤ u → RatePairPDE t u

theorem selfGap_iff_ratePairGap : SelfGap ↔ RatePairGap := by
  constructor
  · intro h t u ht _ _
    exact (ratePairPDE_iff t u).mpr (h t u ht)
  · intro h t u ht
    by_cases hs : (1 : ℝ) / 2 < N.τ * t
    · exact FTNSolvedRegion.pdeAt_of_half_lt t u hs
    · have hle : N.τ * t ≤ 1 / 2 := not_lt.mp hs
      rcases le_total 0 u with hu | hu
      · exact (ratePairPDE_iff t u).mp (h t u ht hle hu)
      · have h' := FTNSpinSymmetry.pdeAt_neg
          ((ratePairPDE_iff t (-u)).mp (h t (-u) ht hle (neg_nonneg.mpr hu)))
        rwa [neg_neg] at h'

theorem RH_iff_ratePairGap : RiemannHypothesis ↔ RatePairGap :=
  FTNSelfGap.RH_iff_selfGap.trans selfGap_iff_ratePairGap

/-- With no derivative at all: the integrand is integrable for every positive `t`. -/
theorem RH_iff_integral_exists : RiemannHypothesis ↔
    ∀ t : ℝ, 0 < t → MeasureTheory.IntegrableOn
      (fun x : ℝ => N.sway x * Real.exp (-(N.τ * t * x))) (Set.Ioi 0) :=
  FTNExistenceGap.RH_iff_integrable

end FTNRangeGap
#print axioms FTNRangeGap.RH_iff_rangeGap
#print axioms FTNRangeGap.RH_iff_ratePairGap
#print axioms FTNRangeGap.RH_iff_integral_exists
