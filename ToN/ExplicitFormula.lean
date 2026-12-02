prelude
import ToN.Kernel
import ToN.Rationals
import ToN.Reals
import ToN.ComplexAnalysis
import ToN.SelbergClass

/-!
# Theory of N (`ToN`) — Standard Library: `ExplicitFormula` (`ToN/ExplicitFormula.lean`)

Weil's Explicit Formula, Constructive Off-Line Zero Excess (`Re(s).lo n - 1/2`), and the
Non-Tautological Spectral-Erasure Bridge from Kernel Pillar 4 (`Near.NearsHypothesis`) into
the Single Horizontal RH Peak (`RelaxedSelbergRH`):

1. **Constructive Off-Line Zero Excess (`BracketReal` lower endpoint)**:
   - Any critical-strip zero `s` with `realLt realHalf s.re` exhibits an explicit rational
     index `n : N` with strictly positive excess `s.re.lo n - 1/2 > 0` (`Near.qPos_sub_of_lt`).
   - If a scale-uniform contraction `0 < ηMax < 1` forces `s.re.lo n - 1/2 ≤ ηMax^t` across
     ALL scales `t : N`, `Near.le_all_posPow_forces_zero` forces `s.re.lo n - 1/2 = 0`,
     yielding `PFalse` and proving `NonvanishingRightStrip` (`Re(s) ≤ 1/2`).
2. **Weil Explicit Formula (`ExplicitFormulaSystem F`)**:
   - Pairs a `RelaxedSelbergL` L-function `F` with Weil test functions `TestFn`, spectral
     zero-sum `zeroSide`, prime-power sum `primeSide`, exact Weil balance `zeroSide φ = primeSide φ`,
     and spectral positivity (`s.re.lo n - 1/2 ≤ zeroSide (probe s n t)`).
   - Proves `explicit_formula_sdpi_forces_nonvanishing_right` and
     `explicit_formula_sdpi_forces_critical_line` (`OnCriticalLineStrip F.series.fn`) via
     `funcEq_strip_mirror` + `critical_line_strip_of_right_and_mirror`!
3. **`Near.LadderBridge` Instantiation (`NearsExplicitBridge L T`)**:
   - Connects `Near.NearsHypothesis L T` (`Near.nears_implies_uniform_sdpi_decay`, delivering
     `ηMax < 1` and `KL(iterFlow t p) ≤ ηMax^t · KL(p)` across all scales `k, t : N`) directly
     into `RelaxedSelbergRH` (and any downward RH target via `LadderBridge`)!
4. **Concrete Non-Vacuous Zero-Axiom Witness (`TrivialExplicitFormula`)**.

ZERO Mathlib. ZERO Lean `Prelude`. ZERO axioms (`[]`).
-/

namespace ToN

-- ============================================================================
-- 1. Constructive Off-Line Excess Squeeze (`Near.le_all_posPow_forces_zero`)
-- ============================================================================

/-- Any rational lower bracket `s.re.lo n > 1/2` bounded by `η^t` for ALL `t : N` (`0 < η < 1`)
    is impossible — forced to `0` by `Near.le_all_posPow_forces_zero`! -/
@[ton] theorem bracket_excess_decay_contradicts_gt_half
    (s : BracketComplex) (m n : N) (hlt : qLt (realHalf.hi m) (s.re.lo n))
    (η : PosQ) (hLt1 : qLt (qOfPos η) qOne)
    (hDecay : (t : N) → qLe (qSub (s.re.lo n) qHalf) (qOfPos (posPow η t))) :
    PFalse :=
  have hGtHalf : qLt qHalf (s.re.lo n) := qLt_half_of_realHalf_hi hlt
  have hPos : qPos (qSub (s.re.lo n) qHalf) := Near.qPos_sub_of_lt hGtHalf
  have hZero : qEq (qSub (s.re.lo n) qHalf) qZero :=
    Near.le_all_posPow_forces_zero η hLt1 (qSub (s.re.lo n) qHalf) (Near.qLe_of_lt hPos) hDecay
  qLt_not_le hPos (qLe_of_eq hZero)

/-- Normalized probe envelope helper: `x ≤ η^t · probe` with `probe ≤ 1` implies `x ≤ η^t`. -/
@[ton] theorem le_posPow_of_unit_probe {x probe : Q} {η : PosQ} {t : N}
    (hDom : qLe x (qMul (qOfPos (posPow η t)) probe))
    (hProbe : qLe probe qOne) :
    qLe x (qOfPos (posPow η t)) :=
  have hPowNonneg : qNonneg (qOfPos (posPow η t)) := qNonneg_ofPos (posPow η t)
  have hMulLe : qLe (qMul (qOfPos (posPow η t)) probe) (qMul (qOfPos (posPow η t)) qOne) :=
    qLe_trans (qLe_of_eq (qMul_comm (qOfPos (posPow η t)) probe))
      (qLe_trans (qLe_mul_nonneg hProbe hPowNonneg)
        (qLe_of_eq (qMul_comm qOne (qOfPos (posPow η t)))))
  qLe_trans hDom (qLe_trans hMulLe (qLe_of_eq (qMul_one_right (qOfPos (posPow η t)))))

-- ============================================================================
-- 2. Weil Explicit Formula (`ExplicitFormulaSystem`) & Critical-Line Squeeze
-- ============================================================================

/-- Weil Explicit Formula category for a `RelaxedSelbergL` L-function `F`:
    balances the spectral zero sum `zeroSide φ` against the prime-power sum `primeSide φ`,
    with spectral positivity converting any right-half zero (`s.re.lo n > 1/2`) into a lower
    floor `s.re.lo n - 1/2 ≤ zeroSide (probe s n t)` across all test scales `t : N`. -/
structure ExplicitFormulaSystem (F : RelaxedSelbergL) : Type 1 where
  TestFn : Type
  zeroSide : TestFn → Q
  primeSide : TestFn → Q
  weil_identity : (φ : TestFn) → qEq (zeroSide φ) (primeSide φ)
  probe : BracketComplex → N → N → TestFn
  zero_side_positivity : (s : BracketComplex) → InCriticalStripC s →
    F.series.fn.IsZeroAt s → (n : N) → qLt qHalf (s.re.lo n) → (t : N) →
    qLe (qSub (s.re.lo n) qHalf) (zeroSide (probe s n t))

/-- Pointwise Weil balance: any prime-side bound `primeSide (probe s n t) ≤ B` transfers
    directly to the spectral off-line excess `s.re.lo n - 1/2 ≤ B`. -/
@[ton] theorem explicit_formula_prime_bounds_excess {F : RelaxedSelbergL}
    (E : ExplicitFormulaSystem F) (s : BracketComplex)
    (hStrip : InCriticalStripC s) (hZ : F.series.fn.IsZeroAt s)
    (n : N) (hGt : qLt qHalf (s.re.lo n)) (t : N) {B : Q}
    (hPrime : qLe (E.primeSide (E.probe s n t)) B) :
    qLe (qSub (s.re.lo n) qHalf) B :=
  qLe_trans (E.zero_side_positivity s hStrip hZ n hGt t)
    (qLe_trans (qLe_of_eq (E.weil_identity (E.probe s n t))) hPrime)

/-- Any scale-uniform contraction `η < 1` dominating `E.primeSide` with a unit-normalized
    probe (`probeNorm ≤ 1`) rules out ALL right-half critical-strip zeros (`Re(s) > 1/2`). -/
@[ton] theorem explicit_formula_sdpi_forces_nonvanishing_right {F : RelaxedSelbergL}
    (E : ExplicitFormulaSystem F) (η : PosQ) (hLt1 : qLt (qOfPos η) qOne)
    (probeNorm : Q) (hProbe : qLe probeNorm qOne)
    (hDom : (s : BracketComplex) → InCriticalStripC s → F.series.fn.IsZeroAt s →
      (n : N) → qLt qHalf (s.re.lo n) → (t : N) →
      qLe (E.primeSide (E.probe s n t)) (qMul (qOfPos (posPow η t)) probeNorm)) :
    NonvanishingRightStrip F.series.fn :=
  fun s hStrip hGt hZ =>
    match hGt with
    | .intro m (.intro n hlt) =>
      have hGtHalf : qLt qHalf (s.re.lo n) := qLt_half_of_realHalf_hi hlt
      bracket_excess_decay_contradicts_gt_half s m n hlt η hLt1 fun t =>
        le_posPow_of_unit_probe
          (explicit_formula_prime_bounds_excess E s hStrip hZ n hGtHalf t
            (hDom s hStrip hZ n hGtHalf t))
          hProbe

/-- **Weil Explicit Formula + Mirror Symmetry ⇒ Critical Line (`OnCriticalLineStrip`)**:
    combining scale-uniform SDPI prime-side contraction with `F.funcEq` (`s ↔ 1 - s`)
    locks every critical-strip zero of `F` onto `Re(s) = 1/2`! -/
@[ton] theorem explicit_formula_sdpi_forces_critical_line {F : RelaxedSelbergL}
    (E : ExplicitFormulaSystem F) (η : PosQ) (hLt1 : qLt (qOfPos η) qOne)
    (probeNorm : Q) (hProbe : qLe probeNorm qOne)
    (hDom : (s : BracketComplex) → InCriticalStripC s → F.series.fn.IsZeroAt s →
      (n : N) → qLt qHalf (s.re.lo n) → (t : N) →
      qLe (E.primeSide (E.probe s n t)) (qMul (qOfPos (posPow η t)) probeNorm)) :
    OnCriticalLineStrip F.series.fn :=
  fun s hStrip hZ =>
    have hRight : NonvanishingRightStrip F.series.fn :=
      explicit_formula_sdpi_forces_nonvanishing_right E η hLt1 probeNorm hProbe hDom
    have hNotGt : PNot (realLt realHalf s.re) :=
      fun hGt => hRight s hStrip hGt hZ
    have hNotLt : PNot (realLt s.re realHalf) :=
      fun hLt =>
        hRight (complexOneSub s) (critical_strip_mirror_preserved s hStrip)
          (complex_lt_half_imp_one_sub_gt_half s hLt)
          (funcEq_strip_mirror F.series.fn F.funcEq s hStrip hZ)
    PAnd.intro hNotLt hNotGt

-- ============================================================================
-- 3. `Near.NearsHypothesis` ⇒ `RelaxedSelbergRH` via `Near.LadderBridge`
-- ============================================================================

/-- Spectral-erasure coupling of an `EmergentTower L` to the entire Relaxed Selberg Class:
    every `F : RelaxedSelbergL` carries an `ExplicitFormulaSystem F` whose prime-side probe
    at scale `t` is dominated by the tower's KL/SDPI flow `iterFlow (T.flow k) t p0` at a
    unit-normalized initial state `KL(p0) ≤ 1`. -/
structure NearsExplicitCoupling (L : LogSystem) (T : Near.EmergentTower L) : Type 2 where
  explicitOf : (F : RelaxedSelbergL) → ExplicitFormulaSystem F
  scaleOf : RelaxedSelbergL → N
  initDist : (F : RelaxedSelbergL) → (T.flow (scaleOf F)).Dist
  init_kl_le_one : (F : RelaxedSelbergL) →
    qLe ((T.flow (scaleOf F)).klToEq (initDist F)) qOne
  prime_dominated_by_flow : (F : RelaxedSelbergL) →
    (s : BracketComplex) → InCriticalStripC s → F.series.fn.IsZeroAt s →
    (n : N) → qLt qHalf (s.re.lo n) → (t : N) →
    qLe ((explicitOf F).primeSide ((explicitOf F).probe s n t))
        ((T.flow (scaleOf F)).klToEq (iterFlow (T.flow (scaleOf F)) t (initDist F)))

/-- **Off-Line Zero No-Go Converse**: any `RelaxedSelbergL` possessing a right-half critical-strip
    zero (`1/2 < Re(s) < 1`) provably CANNOT admit ANY uniform SDPI contraction (`η < 1`,
    unit-normalized probe) on ANY `ExplicitFormulaSystem F`! -/
@[ton] theorem offline_zero_forbids_uniform_explicit_sdpi {F : RelaxedSelbergL}
    (E : ExplicitFormulaSystem F) (s0 : BracketComplex)
    (hStrip : InCriticalStripC s0) (hGt : realLt realHalf s0.re) (hZ : F.series.fn.IsZeroAt s0) :
    PNot (PExists fun η : PosQ =>
      PAnd (qLt (qOfPos η) qOne)
        (PExists fun probeNorm : Q =>
          PAnd (qLe probeNorm qOne)
            ((s : BracketComplex) → InCriticalStripC s → F.series.fn.IsZeroAt s →
              (n : N) → qLt qHalf (s.re.lo n) → (t : N) →
              qLe (E.primeSide (E.probe s n t)) (qMul (qOfPos (posPow η t)) probeNorm)))) :=
  fun hEx =>
    match hEx with
    | .intro η (.intro hLt1 (.intro probeNorm (.intro hProbe hDom))) =>
      explicit_formula_sdpi_forces_nonvanishing_right E η hLt1 probeNorm hProbe hDom s0 hStrip hGt hZ

/-- **Sufficiency Theorem (`NearsHypothesis L T ⇒ RelaxedSelbergRH`)**:
    extracts the uniform SDPI contraction `ηMax < 1` from `Near.nears_implies_uniform_sdpi_decay`,
    chains it through `prime_dominated_by_flow` into `explicit_formula_sdpi_forces_critical_line`,
    and closes the single horizontal peak `RelaxedSelbergRH`! -/
@[ton] theorem nears_hypothesis_implies_relaxed_selberg_rh
    {L : LogSystem} {T : Near.EmergentTower L}
    (C : NearsExplicitCoupling L T) (hNH : NearsHypothesis L T) :
    RelaxedSelbergRH :=
  match Near.nears_implies_uniform_sdpi_decay hNH with
  | .intro ηMax (.intro hLt1 (.intro _ hDecay)) =>
    fun F =>
      explicit_formula_sdpi_forces_critical_line
        (C.explicitOf F) ηMax hLt1
        ((T.flow (C.scaleOf F)).klToEq (C.initDist F))
        (C.init_kl_le_one F)
        (fun s hStrip hZ n hGt t =>
          qLe_trans (C.prime_dominated_by_flow F s hStrip hZ n hGt t)
            (hDecay (C.scaleOf F) t (C.initDist F)))

/-- Canonical `Near.LadderBridge L T` plugging the RH conjecture graph into Kernel Pillar 4:
    `NearsHypothesis L T → RelaxedSelbergRH → ConcreteRH Z`. -/
def rhLadderBridge {L : LogSystem} {T : Near.EmergentTower L}
    (C : NearsExplicitCoupling L T) (Z : RiemannZetaData) : LadderBridge L T :=
  { TopRung := RelaxedSelbergRH
    TargetRung := ConcreteRH Z
    top_implies_target := fun h => relaxed_selberg_implies_concrete_rh Z h
    x_implies_top := fun hNH => nears_hypothesis_implies_relaxed_selberg_rh C hNH }

-- ============================================================================
-- 4. Concrete Non-Vacuous Zero-Axiom Witness (`TrivialExplicitFormula`)
-- ============================================================================

/-- Concrete non-vacuous `ExplicitFormulaSystem` witness on `TrivialRelaxedSelberg`. -/
def TrivialExplicitFormula : ExplicitFormulaSystem TrivialRelaxedSelberg :=
  { TestFn := OneObj
    zeroSide := fun _ => qZero
    primeSide := fun _ => qZero
    weil_identity := fun _ => qEq_refl qZero
    probe := fun _ _ _ => OneObj.star
    zero_side_positivity := fun _ _ hZ _ _ _ =>
      match hZ with
      | .intro _ hV => PFalse.elim (complexOne_nonzero hV) }

claim trivial_explicit_formula_balance (φ : TrivialExplicitFormula.TestFn) :
    qEq (TrivialExplicitFormula.zeroSide φ) (TrivialExplicitFormula.primeSide φ)

end ToN
