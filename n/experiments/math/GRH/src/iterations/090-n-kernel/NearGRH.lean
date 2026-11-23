import NearRing
import NearsHypothesis

/-! # 090/091 — Near's Hypothesis, generalized form (all clocks), and the chain tip

Pedro, 2026-11-06: the chain is re-pointed at the generalized Riemann hypothesis.
Near's Hypothesis in its natural strength quantifies over every clock — every
Dirichlet character — with the trivial clock (q = 1) recovering the plain form.
This file states the generalized family and proves the instantiation: the plain
Near's Hypothesis, hence Near's Ring Conjecture and the first step, are theorems
conditional on the generalized form. The per-character constant below uses the
untwisted κ as provisional normalization; its conductor-term calibration (the
log q of each clock) against the twisted explicit formula is 091's named open
link — accounting done here, calibration deliberately not claimed. -/

namespace NearRing

open MeasureTheory Real

/-- The χ-rolled mismatch: `‖τ_s h − χ(n)·h‖²` — the displacement of an
arrangement against its character-turned copy ("space twists the integers like
a character", 086). At `c = 1` this is the plain mismatch. -/
noncomputable def twistDiff (c : ℂ) (h : ℝ → ℂ) (s : ℝ) : ℝ :=
  ∫ u, ‖h (u - s) - c * h u‖ ^ 2

theorem twistDiff_nonneg (c : ℂ) (h : ℝ → ℂ) (s : ℝ) : 0 ≤ twistDiff c h s :=
  integral_nonneg fun u => by positivity

@[simp] theorem twistDiff_one (h : ℝ → ℂ) (s : ℝ) :
    twistDiff 1 h s = shiftDiff h s := by
  unfold twistDiff shiftDiff
  simp [one_mul]

/-- The births within reach, rolled by the character: each birth's displacement
is read against its turn `χ(n)`. -/
noncomputable def birthsTwisted {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ℝ → ℂ) (a : ℝ) : ℝ :=
  ∑ n ∈ inReach a,
    (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * twistDiff (χ (n : ZMod q)) h (Real.log n)

theorem birthsTwisted_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ℝ → ℂ) (a : ℝ) : 0 ≤ birthsTwisted χ h a :=
  Finset.sum_nonneg fun _n _ => mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
    (twistDiff_nonneg _ _ _)

/-- **Near's Hypothesis, generalized form**: the balance law on every clock — for
every modulus, every character, every reach, on arrangements with home, mirror
and the zero rhythm removed. The trivial clock (q = 1) is the plain form; the
per-character constant is the provisional untwisted κ (091 calibrates the
conductor term). OPEN; stronger than the plain form; GRH-natural. -/
def NearsHypothesisGeneral : Prop :=
  ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (a : ℝ), 0 < a → ∀ h : ℝ → ℂ, Continuous h →
    Function.support h ⊆ Set.Icc (-a) a →
    mirrorA h = 0 → homeB h = 0 → zeroRhythm h = 0 →
    kappa a * energy h ≤ jiggle h a + birthsTwisted χ h a

/-- Every element of `ZMod 1` is a unit, so the trivial character reads 1 on
every birth: the q = 1 clock is the plain roll. -/
theorem birthsTwisted_one (h : ℝ → ℂ) (a : ℝ) :
    birthsTwisted (1 : DirichletCharacter ℂ 1) h a = births h a := by
  unfold birthsTwisted births
  refine Finset.sum_congr rfl fun n _ => ?_
  have hu : IsUnit ((n : ZMod 1)) := isUnit_of_subsingleton _
  rw [MulChar.one_apply hu, twistDiff_one]

/-- **The instantiation**: the plain Near's Hypothesis is the generalized form
read on the trivial clock. After this, the single statement at the top of the
chain is the generalized form, and plain NH, NRC, and the first step are all
conditional theorems beneath it. -/
theorem nearsHypothesis_of_general (H : NearsHypothesisGeneral) : NearsHypothesis := by
  intro a ha h hc hsupp hA hB h0
  have := H 1 1 a ha h hc hsupp hA hB h0
  rwa [birthsTwisted_one] at this

/-- Near's Ring Conjecture, conditional on the generalized form alone. -/
theorem nearRingConjecture_of_general (H : NearsHypothesisGeneral) :
    NearRingConjecture :=
  nearRingConjecture_of_nearsHypothesis (nearsHypothesis_of_general H)

#print axioms nearsHypothesis_of_general
#print axioms nearRingConjecture_of_general

end NearRing
