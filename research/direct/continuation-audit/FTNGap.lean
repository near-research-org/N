import FTNGapConvention

/-!
# The RH gap: one PDE, in power form, on one integral of FTN.lean's sway

`Gap` says that the first part of the integral obeys the PDE of `FTNGapPDE`,

    ε^((g + h)·τ) = ε^(0·τ),

at every pair with `0 < t`, `τ·t ≤ 1/2` (τ the number 2π) and `0 ≤ u`.
`RH_iff_gap` proves that RH holds exactly when `Gap` is true.
RH is not proved here.

## What the gap really asks

"Obeys the PDE at a pair" includes that the first part is twice continuously
differentiable near the pair. The written equation is never the hard part:

* if the integral exists at some smaller `t`, the PDE holds at the pair
  (`pde_of_exists_below`), and the same is true with any measurable function
  in place of the sway (`FTNGapContent.anyLaplaceAt_of_exists_below`);
* if the integral fails to exist at some larger `t`, Lean's value zero makes
  the PDE hold at the pair for that reason only (`pde_of_not_exists_above`);
* so the PDE can fail only at the single value of `t` where existence starts
  (`edge_of_not_pde`);
* existence of the integral for every positive `t` gives the whole gap by
  calculus alone (`gap_of_integral_exists`).

Hence `Gap` is the same statement as "the integral exists for every positive
`t`" (`RH_iff_integral_exists`). It is all of RH, not a smaller piece of it.

## What the range is

Two variables are kept because, taken over every `u`, forward and reversed,
the equivalence does not depend on the value Lean gives a missing integral: it
holds for any quantity that equals the first part wherever the integral exists
(`RH_iff_gap_any_convention`, stated for all `u`). The cut from every `u` to
`0 ≤ u` uses the mirror symmetry of Lean's own value
(`FTNLaplaceSymmetry.laplaceAt_neg`). Under Lean's convention the single line
`u = 0` is already enough (`RH_iff_zeroTurnGap`), and so is one first
derivative there (`RH_iff_first_derivative`); Lean's proofs of both use the
value zero, and both only detect where the integral stops existing.
-/
namespace FTNGap
open FTNSwayPDE FTNGapPDE FTNNarrowing

/-- **The gap.** The integral obeys the PDE at every pair of the remaining
range: `0 < t`, `τ·t ≤ 1/2`, `0 ≤ u`. -/
def Gap : Prop :=
  ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → 0 ≤ u → PDE t u

/-- **RH holds exactly when the gap closes.** -/
theorem RH_iff_gap : RiemannHypothesis ↔ Gap :=
  FTNRangeGap.RH_iff_rangeGap

/-! ## The PDE is automatic away from one value of `t` -/

/-- Unconditional. If the integral exists at some smaller `t'`, the PDE holds
at `(t, u)` for every `u`. -/
theorem pde_of_exists_below {t' t : ℝ} (h : IntegralExists t') (htt : t' < t) (u : ℝ) :
    PDE t u :=
  (pde_iff t u).mpr (laplaceAt_of_exists_below h htt u)

/-- Unconditional. If the integral fails to exist at some larger `t'`, the PDE
holds at `(t, u)` for every `u`, only because Lean reads the missing integral
as zero near the pair. -/
theorem pde_of_not_exists_above {t t' : ℝ} (htt : t < t') (h : ¬ IntegralExists t') (u : ℝ) :
    PDE t u :=
  (pde_iff t u).mpr (laplaceAt_of_not_exists_above htt h u)

/-- Unconditional. If the PDE fails at a pair, then `t` is the edge of
existence: the integral exists at no smaller `t'` and at every larger `t'`. -/
theorem edge_of_not_pde {t u : ℝ} (h : ¬ PDE t u) :
    (∀ t' : ℝ, t' < t → ¬ IntegralExists t') ∧ (∀ t' : ℝ, t < t' → IntegralExists t') :=
  edge_of_not_laplaceAt fun hl => h ((pde_iff t u).mpr hl)

/-- Unconditional. Wherever `τ·t` exceeds one half the integral exists and the
PDE holds. -/
theorem pde_of_half_lt {t : ℝ} (ht : 1 / 2 < N.τ * t) (u : ℝ) : PDE t u :=
  (pde_iff t u).mpr (FTNLaplaceGap.laplaceAt_of_known ht)

/-- Existence of the integral for every positive `t` gives the whole gap, with
no use of RH or of zeta. -/
theorem gap_of_integral_exists (h : ∀ t : ℝ, 0 < t → IntegralExists t) : Gap :=
  FTNGapContent.gap_of_exists h

/-- Taken over all `u`, the equivalence does not depend on the value given to
a missing integral: for any `P` equal to the first part wherever the integral
exists, RH holds exactly when `P` obeys the Laplace statement on the strip,
for every `u` (not only `0 ≤ u`). -/
theorem RH_iff_gap_any_convention {P : ℝ → ℝ → ℝ}
    (hP : FTNGapConvention.AgreesWhereExists P) :
    RiemannHypothesis ↔
      ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → FTNGapConvention.GenLaplaceAt P t u :=
  FTNGapConvention.RH_iff_gap_any_convention hP

/-! ## Narrower statements that are the same gap -/

/-- Under Lean's zero convention the zero turn alone is enough. Lean's proof
uses the value zero given to a missing integral. -/
theorem RH_iff_zeroTurnGap :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → PDE t 0 :=
  FTNNarrowing.RH_iff_zeroTurnGap

/-- RH holds exactly when the integral exists for every positive `t`. -/
theorem RH_iff_integral_exists :
    RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → IntegralExists t :=
  FTNExistenceGap.RH_iff_integrable

/-- RH holds exactly when the integral exists at `t = 1, 1/2, 1/3, ...`. -/
theorem RH_iff_integral_exists_seq :
    RiemannHypothesis ↔ ∀ n : ℕ, IntegralExists (1 / ((n : ℝ) + 1)) :=
  FTNNarrowing.RH_iff_integral_exists_seq

/-- Under Lean's zero convention, RH holds exactly when the zero-turn first
part of the integral has a first derivative in `t` at every `t` with `0 < t`
and `τ·t ≤ 1/2`. No second derivative and no equation is needed. Lean's proof
uses the value zero given to a missing integral. -/
theorem RH_iff_first_derivative :
    RiemannHypothesis ↔
      ∀ t : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → DifferentiableAt ℝ (fun y => part₁ y 0) t :=
  FTNNarrowing.RH_iff_zeroTurn_rate

end FTNGap
#print axioms FTNGap.RH_iff_gap
#print axioms FTNGap.pde_of_exists_below
#print axioms FTNGap.pde_of_not_exists_above
#print axioms FTNGap.edge_of_not_pde
#print axioms FTNGap.gap_of_integral_exists
#print axioms FTNGap.RH_iff_gap_any_convention
#print axioms FTNGap.RH_iff_zeroTurnGap
#print axioms FTNGap.RH_iff_integral_exists
#print axioms FTNGap.RH_iff_integral_exists_seq
#print axioms FTNGap.RH_iff_first_derivative
