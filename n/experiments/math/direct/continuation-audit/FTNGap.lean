import FTNGapConvention
import FTNTurnPDE

/-!
# The RH gap: two equalities, in power form, on one integral of FTN.lean's sway

`Gap` says that the integral obeys the two equalities of
`FTNTurnPDE.QuarterTurnPDE`,

    ε^(c·τ) = ε^(e·τ)        ε^(d·τ) = ε^(a·τ),

at every pair with `0 < t`, `τ·t ≤ 1/2` (τ the number 2π) and `0 ≤ u`. The
integral is read after ball 1 has turned back a further fraction of a turn:
`ε^(v·τ)` at no further turn, `ε^(w·τ)` a quarter turn on, `ε^(x·τ)` three
quarters on. `ε^(a·τ)` and `ε^(e·τ)` are the derivatives of `ε^(v·τ)` and
`ε^(x·τ)` changing `t`; `ε^(c·τ)` and `ε^(d·τ)` are the derivatives of
`ε^(v·τ)` and `ε^(w·τ)` changing `u`. In words: changing `u` gives the same
derivative as changing `t`, read three quarters of a turn further on. Only
first derivatives and turns of one handedness are used; no amount is
reversed. The pair form with a reversed amount, `ε^(c·τ) = ε^((-b)·τ)`, is
the same statement (`FTNTurnPDE.quarterTurnPDE_iff`, `RH_iff_ratePairGap`). `RH_iff_gap` proves that RH holds exactly when `Gap` is true.
RH is not proved here.

## What the gap really asks

"Obeys the equalities at a pair" includes that the two parts have one joint
derivative there. The written equalities are never the hard part:

* if the integral exists at some smaller `t`, the equalities hold at the pair
  (`equalities_of_exists_below`);
* if the integral fails to exist at some larger `t`, Lean's value zero makes
  them hold at the pair for that reason only (`equalities_of_not_exists_above`);
* so they can fail only at the single value of `t` where existence starts
  (`edge_of_not_equalities`);
* existence of the integral for every positive `t` gives the whole gap by
  calculus alone (`gap_of_integral_exists`).

Hence `Gap` is the same statement as "the integral exists for every positive
`t`" (`RH_iff_integral_exists`). It is all of RH, not a smaller piece of it.

## Other forms of the same gap

* One equation for the first part alone, with second derivatives:
  `RH_iff_oneEquationGap` (`FTNGapPDE.PDE`). Taken over every `u`, forward and
  reversed, that form does not depend on the value Lean gives a missing
  integral (`RH_iff_gap_any_convention`, stated for all `u`).
* The two equalities for any two quantities that equal the integral's parts
  where `1/2 < τ·t`: `FTNSwayPDE.RH_iff_extensionGap`.
* Under Lean's zero convention the single line `u = 0` is enough
  (`RH_iff_zeroTurnGap`), and so is one first derivative there
  (`RH_iff_first_derivative`); Lean's proofs of both use the value zero, and
  both only detect where the integral stops existing.
-/
namespace FTNGap
open FTNSwayPDE FTNGapPDE FTNNarrowing FTNTurnPDE

/-- **The gap.** The integral obeys the two equalities at every pair of the
remaining range: `0 < t`, `τ·t ≤ 1/2`, `0 ≤ u`. -/
def Gap : Prop :=
  ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → 0 ≤ u → QuarterTurnPDE t u

/-- The same gap in the pair form, with one reversed amount. -/
theorem RH_iff_ratePairGap :
    RiemannHypothesis ↔ ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → 0 ≤ u → RatePairPDE t u :=
  FTNRangeGap.RH_iff_ratePairGap

/-- **RH holds exactly when the gap closes.** -/
theorem RH_iff_gap : RiemannHypothesis ↔ Gap :=
  RH_iff_ratePairGap.trans
    ⟨fun h t u ht hle hu => (quarterTurnPDE_iff t u).mpr (h t u ht hle hu),
     fun h t u ht hle hu => (quarterTurnPDE_iff t u).mp (h t u ht hle hu)⟩

/-! ## The equalities are automatic away from one value of `t`

These are stated for the pair form `RatePairPDE`; by
`FTNTurnPDE.quarterTurnPDE_iff` each holds for `QuarterTurnPDE` as well. -/

/-- Unconditional. If the integral exists at some smaller `t'`, the two
equalities hold at `(t, u)` for every `u`. -/
theorem equalities_of_exists_below {t' t : ℝ} (h : IntegralExists t') (htt : t' < t) (u : ℝ) :
    RatePairPDE t u :=
  (ratePairPDE_iff t u).mpr (pdeAt_of_exists_below h htt u)

/-- Unconditional. If the integral fails to exist at some larger `t'`, the two
equalities hold at `(t, u)` for every `u`, only because Lean reads the missing
integral as zero near the pair. -/
theorem equalities_of_not_exists_above {t t' : ℝ} (htt : t < t') (h : ¬ IntegralExists t')
    (u : ℝ) : RatePairPDE t u := by
  refine (ratePairPDE_iff t u).mpr ⟨0, 0, ?_⟩
  have hz : (fun p : ℝ × ℝ => (part₁ p.1 p.2, part₂ p.1 p.2)) =ᶠ[nhds (t, u)]
      fun _ => ((0 : ℝ), (0 : ℝ)) := by
    have hopen : IsOpen {p : ℝ × ℝ | p.1 < t'} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hopen.mem_nhds (show (t, u) ∈ {p : ℝ × ℝ | p.1 < t'} from htt)] with p hp
    have hn : ¬ IntegralExists p.1 := fun hI => h (integralExists_mono hI (le_of_lt hp))
    have h0 := swayIntegral_eq_zero_of_not_exists hn p.2
    simp [part₁, part₂, h0]
  have hr : rates 0 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext <;> simp [rates]
  rw [hr]
  exact (hasFDerivAt_const ((0 : ℝ), (0 : ℝ)) (t, u)).congr_of_eventuallyEq hz

/-- Unconditional. If the equalities fail at a pair, then `t` is the edge of
existence: the integral exists at no smaller `t'` and at every larger `t'`. -/
theorem edge_of_not_equalities {t u : ℝ} (h : ¬ RatePairPDE t u) :
    (∀ t' : ℝ, t' < t → ¬ IntegralExists t') ∧ (∀ t' : ℝ, t < t' → IntegralExists t') :=
  ⟨fun _ ht' hI => h (equalities_of_exists_below hI ht' u),
   fun _ ht' => by_contra fun hn => h (equalities_of_not_exists_above ht' hn u)⟩

/-- Unconditional. Wherever `τ·t` exceeds one half the integral exists and the
two equalities hold. -/
theorem equalities_of_half_lt {t : ℝ} (ht : 1 / 2 < N.τ * t) (u : ℝ) : RatePairPDE t u :=
  (ratePairPDE_iff t u).mpr (FTNSolvedRegion.pdeAt_of_half_lt t u ht)

/-- Unconditional. The equalities at `u` give them at the reversed turn. -/
theorem equalities_neg {t u : ℝ} (h : RatePairPDE t u) : RatePairPDE t (-u) :=
  (ratePairPDE_iff t (-u)).mpr (FTNSpinSymmetry.pdeAt_neg ((ratePairPDE_iff t u).mp h))

/-- Existence of the integral for every positive `t` gives the whole gap, with
no use of RH or of zeta. -/
theorem gap_of_integral_exists (h : ∀ t : ℝ, 0 < t → IntegralExists t) : Gap := by
  intro t u ht _ _
  exact (quarterTurnPDE_iff t u).mpr
    (equalities_of_exists_below (h (t / 2) (by linarith)) (by linarith) u)

/-! ## The one-equation form, with second derivatives -/

/-- The same gap as one equation for the first part alone. -/
theorem RH_iff_oneEquationGap :
    RiemannHypothesis ↔ ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → 0 ≤ u → PDE t u :=
  FTNRangeGap.RH_iff_rangeGap

/-- Unconditional. If the integral exists at some smaller `t'`, the one
equation holds at `(t, u)` for every `u`. -/
theorem pde_of_exists_below {t' t : ℝ} (h : IntegralExists t') (htt : t' < t) (u : ℝ) :
    PDE t u :=
  (pde_iff t u).mpr (laplaceAt_of_exists_below h htt u)

/-- Unconditional. If the integral fails to exist at some larger `t'`, the one
equation holds at `(t, u)` only because Lean reads the missing integral as
zero near the pair. -/
theorem pde_of_not_exists_above {t t' : ℝ} (htt : t < t') (h : ¬ IntegralExists t') (u : ℝ) :
    PDE t u :=
  (pde_iff t u).mpr (laplaceAt_of_not_exists_above htt h u)

/-- Unconditional. If the one equation fails at a pair, `t` is the edge of
existence. -/
theorem edge_of_not_pde {t u : ℝ} (h : ¬ PDE t u) :
    (∀ t' : ℝ, t' < t → ¬ IntegralExists t') ∧ (∀ t' : ℝ, t < t' → IntegralExists t') :=
  edge_of_not_laplaceAt fun hl => h ((pde_iff t u).mpr hl)

/-- Taken over all `u`, the one-equation form does not depend on the value
given to a missing integral: for any `P` equal to the first part wherever the
integral exists, RH holds exactly when `P` obeys the Laplace statement on the
strip, for every `u` (not only `0 ≤ u`). -/
theorem RH_iff_gap_any_convention {P : ℝ → ℝ → ℝ}
    (hP : FTNGapConvention.AgreesWhereExists P) :
    RiemannHypothesis ↔
      ∀ t u : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → FTNGapConvention.GenLaplaceAt P t u :=
  FTNGapConvention.RH_iff_gap_any_convention hP

/-! ## Narrower statements that are the same gap -/

/-- Under Lean's zero convention the zero turn alone is enough for the
one-equation form. Lean's proof uses the value zero given to a missing integral. -/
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
and `τ·t ≤ 1/2`. Lean's proof uses the value zero given to a missing integral. -/
theorem RH_iff_first_derivative :
    RiemannHypothesis ↔
      ∀ t : ℝ, 0 < t → N.τ * t ≤ 1 / 2 → DifferentiableAt ℝ (fun y => part₁ y 0) t :=
  FTNNarrowing.RH_iff_zeroTurn_rate

end FTNGap
#print axioms FTNGap.RH_iff_gap
#print axioms FTNGap.equalities_of_exists_below
#print axioms FTNGap.equalities_of_not_exists_above
#print axioms FTNGap.edge_of_not_equalities
#print axioms FTNGap.equalities_of_half_lt
#print axioms FTNGap.equalities_neg
#print axioms FTNGap.gap_of_integral_exists
#print axioms FTNGap.RH_iff_oneEquationGap
#print axioms FTNGap.pde_of_exists_below
#print axioms FTNGap.pde_of_not_exists_above
#print axioms FTNGap.edge_of_not_pde
#print axioms FTNGap.RH_iff_gap_any_convention
#print axioms FTNGap.RH_iff_zeroTurnGap
#print axioms FTNGap.RH_iff_integral_exists
#print axioms FTNGap.RH_iff_integral_exists_seq
#print axioms FTNGap.RH_iff_first_derivative
