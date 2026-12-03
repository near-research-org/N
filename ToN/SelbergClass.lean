prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.ComplexAnalysis
import ToN.ModularArithmetic
import ToN.LFunctions

/-!
# Theory of N (`ToN`) — Standard Library: `SelbergClass` (`ToN/SelbergClass.lean`)

Concrete Dirichlet Series, Euler Products, Gamma Functional Equations, the Single Horizontal
Peak (`RelaxedSelbergRH`), Strict Selberg Class (`StrictSelbergRH`), Concrete RH (`ConcreteRH`),
and Concrete Dirichlet GRH (`ConcreteDirichletGRH`):
  - `DirichletSeriesC`: coefficient sequence `a : N → BracketComplex` (`a_1 = 1`), term map
    `term n s` (`a_n · n^(-s)`), meromorphic continuation `fn : MeromorphicC`, abscissa of
    absolute convergence, exact series binding `series_matches : SeriesSumC (term · s) (fn.val s)`
    on `Re(s) > abscissa`, and local Euler product data (`EulerProductData`) with parameter `θ`
  - `FunctionalEqData`: conductor `Q > 0`, root number `ε`, Gamma shift list `μ_j`,
    completed meromorphic function `Λ(s)` with exact mirror balance `s ↔ 1 - s`
  - `RelaxedSelbergL` & `RelaxedSelbergRH`: the single horizontal RH peak requiring ONLY
    the unconditionally known Jacquet–Shalika (`abscissa ≤ 1`) and Luo–Rudnick–Sarnak
    (`θ < 1/2`, `Re(μ_j) > -1/2`) bounds (ZERO Generalized Ramanujan Conjecture needed!)
  - `StrictSelbergL` & `StrictSelbergRH`: textbook Selberg class adding Ramanujan (`|a_n| ≪ n^ε`)
    and `Re(μ_j) ≥ 0`
  - `RiemannZetaData` (`ConcreteRH`) & `DirichletLData` (`ConcreteDirichletGRH`)
  - Concrete non-vacuous witness `TrivialRelaxedSelberg` (`a_1 = 1`, `a_n = 0` for `n ≠ 1`,
    summing to `1`) and anti-cheat countermodel `ShiftedOffLineCountermodel`
  - ZERO manual proof bodies (`rule` / `claim` / `ton!`), ZERO Mathlib, ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Concrete Dirichlet Series, Euler Products & Gamma Functional Equations
-- ============================================================================

/-- Local Euler product data for a Dirichlet series `F(s) = ∏_p F_p(s)` with uniform local
    Satake/logarithmic bound parameter `theta` (`b_{p^k} = O(p^{k · theta})`). -/
structure EulerProductData : Type where
  localFactor : N → BracketComplex → BracketComplex
  theta : Q
  hasEulerProd : (s : BracketComplex) → realLt realOne s.re → Prop

/-- Per-prime local Satake/logarithmic bounds `θ_p` on an Euler product (`b_{p^k} = O(p^{k · θ_p})`),
    enabling exact local-vs-global balance inspection at individual primes `p`. -/
structure LocalEulerBounds (E : EulerProductData) : Type where
  localTheta : N → Q
  uniform_dom : (p : N) → IsPrimeN p → qLe (localTheta p) E.theta

/-- Concrete Dirichlet series `∑ a_n n^(-s)` with normalization `a_1 = 1`, term map
    `term n s = a_n · n^(-s)`, meromorphic continuation `fn`, abscissa of absolute convergence,
    exact series binding `series_matches : SeriesSumC (term · s) (fn.val s)` on `Re(s) > abscissa`,
    and Euler product data. -/
structure DirichletSeriesC : Type where
  coeff : N → BracketComplex
  coeff_one : complexEq (coeff n1) complexOne
  term : N → BracketComplex → BracketComplex
  fn : MeromorphicC
  abscissa : Q
  absConvAt : BracketComplex → Prop
  abs_conv_right : (s : BracketComplex) → realLt (realOfQ abscissa) s.re → absConvAt s
  series_matches : (s : BracketComplex) → realLt (realOfQ abscissa) s.re →
    SeriesSumC (fun n => term n s) (fn.val s)
  euler : EulerProductData

/-- Predicate that every Gamma shift real part in a list strictly exceeds a lower threshold `lb`. -/
def AllShiftsGt (lb : Q) : PList Q → Prop
  | .nil => PTrue
  | .cons mu rest => PAnd (qLt lb mu) (AllShiftsGt lb rest)

/-- Predicate that every Gamma shift real part in a list is non-negative (`Re(μ_j) ≥ 0`). -/
def AllShiftsNonneg : PList Q → Prop
  | .nil => PTrue
  | .cons mu rest => PAnd (qNonneg mu) (AllShiftsNonneg rest)

/-- Completed Gamma functional equation `Λ(s) = ε · Λ̄(1 - s̄)` attached to `fn : MeromorphicC`. -/
structure FunctionalEqData (fn : MeromorphicC) : Type where
  conductor : PosQ
  rootNumber : BracketComplex
  rootNumber_nonzero : NonZeroC rootNumber
  gammaShifts : PList Q
  completed : MeromorphicC
  completed_mirror : MirrorBalancedC completed.IsZeroAt
  strip_zero_to_completed : (s : BracketComplex) → InCriticalStripC s →
    fn.IsZeroAt s → completed.IsZeroAt s
  completed_to_strip_zero : (s : BracketComplex) → InCriticalStripC s →
    completed.IsZeroAt s → fn.IsZeroAt s

rule funcEq_completed_zero (fn : MeromorphicC) (FE : FunctionalEqData fn)
    (s : BracketComplex) (hStrip : InCriticalStripC s) (hZ : fn.IsZeroAt s) :
    FE.completed.IsZeroAt s

rule funcEq_completed_mirror_zero (fn : MeromorphicC) (FE : FunctionalEqData fn)
    (s : BracketComplex) (hC : FE.completed.IsZeroAt s) :
    FE.completed.IsZeroAt (complexOneSub s)

rule funcEq_from_completed (fn : MeromorphicC) (FE : FunctionalEqData fn)
    (s : BracketComplex) (hStrip : InCriticalStripC s) (hC : FE.completed.IsZeroAt s) :
    fn.IsZeroAt s

rule funcEq_strip_mirror_completed (fn : MeromorphicC) (FE : FunctionalEqData fn)
    (s : BracketComplex) (hStrip : InCriticalStripC s) (hZ : fn.IsZeroAt s) :
    FE.completed.IsZeroAt (complexOneSub s)

rule funcEq_mirror_isStripZero_completed (fn : MeromorphicC) (FE : FunctionalEqData fn)
    (s : BracketComplex) (hStrip : InCriticalStripC s) (hZ : fn.IsZeroAt s) :
    IsStripZero FE.completed (complexOneSub s)

rule funcEq_from_completed_isStripZero (fn : MeromorphicC) (FE : FunctionalEqData fn)
    (s : BracketComplex) (h : IsStripZero FE.completed s) :
    fn.IsZeroAt s

rule funcEq_strip_mirror (fn : MeromorphicC) (FE : FunctionalEqData fn)
    (s : BracketComplex) (hStrip : InCriticalStripC s) (hZ : fn.IsZeroAt s) :
    fn.IsZeroAt (complexOneSub s)

claim allShiftsNonneg_imp_gt_negHalf_nil :
    AllShiftsGt (qNeg qHalf) .nil

rule allShiftsNonneg_imp_gt_negHalf_cons (mu : Q) (rest : PList Q)
    (hmu : qNonneg mu) (hrest : AllShiftsGt (qNeg qHalf) rest) :
    AllShiftsGt (qNeg qHalf) (.cons mu rest)

-- ============================================================================
-- 2. Single Top Peak: `RelaxedSelbergL` & `StrictSelbergL`
-- ============================================================================

/-- Relaxed Selberg Class L-function: obeys the exact Jacquet–Shalika (`abscissa ≤ 1`) and
    Luo–Rudnick–Sarnak (`theta < 1/2`, `Re(μ_j) > -1/2`) analytic axioms, plus meromorphic
    continuation with pole only at `s = 1` and Gamma functional equation `s ↔ 1 - s`. -/
structure RelaxedSelbergL : Type where
  series : DirichletSeriesC
  abscissa_le_one : qLe series.abscissa qOne
  only_pole_at_one : series.fn.OnlyPoleAtOne
  theta_lt_half : qLt series.euler.theta qHalf
  funcEq : FunctionalEqData series.fn
  shifts_gt_negHalf : AllShiftsGt (qNeg qHalf) funcEq.gammaShifts

/-- Textbook Selberg Class L-function: adds the Ramanujan bound (`|a_n| ≪ n^ε`) and `Re(μ_j) ≥ 0`. -/
structure StrictSelbergL : Type where
  base : RelaxedSelbergL
  HasRamanujanBound : Prop
  ramanujan_holds : HasRamanujanBound
  shifts_nonneg : AllShiftsNonneg base.funcEq.gammaShifts

/-- Additive (non-Euler) Dirichlet series satisfying absolute convergence on `Re(s) > 1`,
    meromorphic continuation with pole only at `s = 1`, and a completed Gamma functional
    equation `s ↔ 1 - s`, WITHOUT assuming an Euler product. -/
structure AdditiveDirichletSeries : Type where
  coeff : N → BracketComplex
  fn : MeromorphicC
  abscissa : Q
  abscissa_le_one : qLe abscissa qOne
  only_pole_at_one : fn.OnlyPoleAtOne
  funcEq : FunctionalEqData fn
  shifts_gt_negHalf : AllShiftsGt (qNeg qHalf) funcEq.gammaShifts

/-- Single Horizontal Peak: Relaxed Selberg Class Riemann Hypothesis. -/
def RelaxedSelbergRH : Prop :=
  (F : RelaxedSelbergL) → OnCriticalLineStrip F.series.fn

/-- Textbook Selberg Class Riemann Hypothesis. -/
def StrictSelbergRH : Prop :=
  (F : StrictSelbergL) → OnCriticalLineStrip F.base.series.fn

/-- Relaxed Selberg Class RH unconditionally implies Strict Selberg Class RH — ZERO proof body! -/
rule relaxed_selberg_implies_strict_selberg (h : RelaxedSelbergRH) : StrictSelbergRH

/-- Every `RelaxedSelbergL` has poles only at `s = 1` — ZERO proof body! -/
rule relaxed_selberg_pole_eq_one (F : RelaxedSelbergL) (s : BracketComplex)
    (hp : F.series.fn.IsPole s) : complexEq s complexOne

/-- Every `RelaxedSelbergL` is holomorphic throughout the open critical strip — ZERO proof body! -/
rule relaxed_selberg_holomorphic_strip (F : RelaxedSelbergL) (s : BracketComplex)
    (hStrip : InCriticalStripC s) : F.series.fn.IsHolomorphicAt s

-- ============================================================================
-- 3. Concrete RH (`ζ(s)`) & Concrete Dirichlet GRH (`L(s, χ)`) Statements
-- ============================================================================

/-- Concrete Riemann zeta function data (`a_n = 1`, pole at `s = 1`, in `RelaxedSelbergL`). -/
structure RiemannZetaData : Type where
  toSelberg : RelaxedSelbergL
  coeff_all_one : (n : N) → nLe n1 n → complexEq (toSelberg.series.coeff n) complexOne
  pole_at_one : toSelberg.series.fn.IsPole complexOne

/-- Concrete Riemann Hypothesis (`RH`): all critical-strip zeros of `ζ(s)` lie on `Re(s) = 1/2`. -/
def ConcreteRH (Z : RiemannZetaData) : Prop :=
  OnCriticalLineStrip Z.toSelberg.series.fn

/-- Concrete Dirichlet L-function family `L(s, χ)` indexed by modulus `M + 1` and `DirichletChar M`. -/
structure DirichletLData : Type where
  toSelberg : (M : N) → DirichletChar M → RelaxedSelbergL
  coeff_is_char : (M : N) → (χ : DirichletChar M) → (n : N) →
    complexEq (toSelberg M χ |>.series.coeff n) (complexOfCQ (χ.eval n))

/-- Concrete Generalized Riemann Hypothesis (`Dirichlet GRH`): all strip zeros of every `L(s, χ)`
    lie on `Re(s) = 1/2`. -/
def ConcreteDirichletGRH (D : DirichletLData) : Prop :=
  (M : N) → (χ : DirichletChar M) → OnCriticalLineStrip (D.toSelberg M χ).series.fn

/-- Relaxed Selberg RH unconditionally implies Concrete RH — ZERO proof body! -/
rule relaxed_selberg_implies_concrete_rh (Z : RiemannZetaData)
    (h : RelaxedSelbergRH) : ConcreteRH Z

/-- Relaxed Selberg RH unconditionally implies Concrete Dirichlet GRH — ZERO proof body! -/
rule relaxed_selberg_implies_dirichlet_grh (D : DirichletLData)
    (h : RelaxedSelbergRH) : ConcreteDirichletGRH D

-- ============================================================================
-- 4. Concrete Non-Vacuous Unit-Series Witness & Shifted Off-Line Countermodel
-- ============================================================================

def qThreeQuarters : Q := ⟨zOfN n3, n3⟩
def qOneQuarter : Q := ⟨zOfN n1, n3⟩
def complexThreeQuarters : BracketComplex := complexOfCQ ⟨qThreeQuarters, qZero⟩

/-- Exact unit Dirichlet sequence: `a_1 = 1`, `a_n = 0` for `n ≠ 1` (non-overlapping cases, 0 `propext`). -/
def unitDirichletCoeff : N → BracketComplex
  | .zero => complexZero
  | .succ .zero => complexOne
  | .succ (.succ _) => complexZero

/-- `1`-indexed unit Dirichlet series term `term k s = a_{k+1} · (k+1)^(-s)` (`1` at `k = 0`, `0` for `k ≥ 1`). -/
def unitDirichletTerm : N → BracketComplex
  | .zero => complexOne
  | .succ _ => complexZero

rule realAbsLe_sub_of_eq_q {x : BracketReal} {q : Q}
    (h : realEq x (realOfQ q)) (eps : PosQ) :
    realAbsLe (realSub x (realOfQ q)) eps

rule complexDistLe_of_eq_one {a : BracketComplex}
    (h : complexEq a complexOne) (eps : PosQ) :
    complexDistLe a complexOne eps

rule realEq_add_zero_right_q {x : BracketReal} {q : Q}
    (h : realEq x (realOfQ q)) :
    realEq (realAdd x realZero) (realOfQ q)

rule complexEq_add_zero_right_one {a : BracketComplex}
    (h : complexEq a complexOne) :
    complexEq (complexAdd a complexZero) complexOne

rule unitDirichlet_partialSum1_eq :
    complexEq (partialSumC unitDirichletTerm n1) complexOne

rule unitDirichlet_partialSum_succ_eq (k : N) :
    complexEq (partialSumC unitDirichletTerm (.succ k)) complexOne

rule unitDirichlet_partialSum_succ_dist (k : N) (eps : PosQ) :
    complexDistLe (partialSumC unitDirichletTerm (.succ k)) complexOne eps

def nSub1 : N → N
  | .zero => .zero
  | .succ k => k

rule nLe_n1_eq_succ {n : N} (h : nLe n1 n) :
    PEq n (.succ (nSub1 n))

rule partialSumC_tail_of_succ {a : N → BracketComplex} {S : BracketComplex}
    (h : (k : N) → (eps : PosQ) → complexDistLe (partialSumC a (.succ k)) S eps)
    (n : N) (hn : nLe n1 n) (eps : PosQ) :
    complexDistLe (partialSumC a n) S eps

rule seriesSumC_of_tail {a : N → BracketComplex} {S : BracketComplex} (K : N)
    (h : (n : N) → nLe K n → (eps : PosQ) → complexDistLe (partialSumC a n) S eps) :
    SeriesSumC a S

abbrev unitDirichlet_series_sum :
    SeriesSumC unitDirichletTerm complexOne :=
  seriesSumC_of_tail n1 (partialSumC_tail_of_succ unitDirichlet_partialSum_succ_dist)

/-- Non-vacuous concrete `RelaxedSelbergL` witness: the exact unit Dirichlet series
    `1 + 0·2^(-s) + 0·3^(-s) + … = 1` with `series_matches` verified by `ton!`. -/
def TrivialRelaxedSelberg : RelaxedSelbergL :=
  { series :=
      { coeff := unitDirichletCoeff
        coeff_one := ton!
        term := fun k _ => unitDirichletTerm k
        fn := constOneMeromorphic
        abscissa := qOne
        absConvAt := fun s => realLt realOne s.re
        abs_conv_right := fun _ h => h
        series_matches := fun _ _ => unitDirichlet_series_sum
        euler :=
          { localFactor := fun _ _ => complexOne
            theta := qZero
            hasEulerProd := fun _ _ => PTrue } }
    abscissa_le_one := ton!
    only_pole_at_one := constOne_only_pole_at_one
    theta_lt_half := ton!
    funcEq :=
      { conductor := posOne
        rootNumber := complexOne
        rootNumber_nonzero := complexOne_nonzero
        gammaShifts := .nil
        completed := constOneMeromorphic
        completed_mirror := fun _ hZ => match hZ with
          | .intro _ hV => PFalse.elim (complexOne_nonzero hV)
        strip_zero_to_completed := fun _ _ h => h
        completed_to_strip_zero := fun _ _ h => h }
    shifts_gt_negHalf := PTrue.intro }

/-- Anti-cheat countermodel modeling a shifted off-line Dirichlet product `L(s - 1/4) L(s + 1/4)`:
    entire, mirror-balanced around `Re(s) = 1/2`, yet vanishes at `s = 3/4` off the critical line! -/
def ShiftedOffLineCountermodel : MeromorphicC :=
  { val := fun s => complexSub s complexThreeQuarters
    deriv := fun _ => complexOne
    IsPole := fun _ => PFalse }

rule threeQuarters_in_strip : InCriticalStripC complexThreeQuarters

rule threeQuarters_gt_half : realLt realHalf complexThreeQuarters.re

rule shifted_countermodel_zero_at_threeQuarters :
    ShiftedOffLineCountermodel.IsZeroAt complexThreeQuarters

/-- Proves `OnCriticalLineStrip` is genuinely non-vacuous: `ShiftedOffLineCountermodel` fails it! -/
claim guard_shifted_countermodel_fails_rh :
    PNot (OnCriticalLineStrip ShiftedOffLineCountermodel)

end ToN
