import HoleGraph

/-! # The kernel in positivity form

The Weil quadratic form, with every term written out (055 computes it numerically):

  Q(φ) = 2·(∫ φ(u) e^(−u/2) du)² − log π · g(0) + Arch(g) − Σ_n 2·w(n)·n^(−1/2)·g(log n),
  g(x) = ∫ φ(u) φ(u − x) du,
  Arch(g) = ∫_0^∞ [g(0) e^(−2x)/x − 2 g(x) e^(−x/2)/(1 − e^(−2x))] dx.

A glyph system is the list of glyph words (size, weight) entering the glyph side; for the
integers it is n = p^k with weight log p. Resizing a glyph is changing one entry. -/

open MeasureTheory Real

namespace N.Weil

/-- A glyph system: glyph words with their sizes and weights. -/
abbrev GlyphSystem := List (ℝ × ℝ)

open Classical in
/-- The integers' glyph words below e^S: n = p^k with weight log p. -/
noncomputable def intSystem (S : ℝ) : GlyphSystem :=
  ((Finset.range (⌊Real.exp S⌋₊ + 1)).filter
      (fun n : ℕ => IsPrimePow n ∧ Real.log (n : ℝ) < S)).toList.map
    fun n : ℕ => ((n : ℝ), Real.log ((Nat.minFac n : ℕ) : ℝ))

/-- Autocorrelation of a test function. -/
noncomputable def auto (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u, φ u * φ (u - x)

/-- The archimedean (chain) term. -/
noncomputable def arch (g : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (g 0 * Real.exp (-2 * x) / x - 2 * g x * Real.exp (-x / 2) / (1 - Real.exp (-2 * x)))

/-- The Weil quadratic form of a glyph system. -/
noncomputable def weilForm (sys : GlyphSystem) (φ : ℝ → ℝ) : ℝ :=
  2 * (∫ u, φ u * Real.exp (-u / 2)) ^ 2 - Real.log π * auto φ 0 + arch (auto φ)
    - (sys.map fun p => 2 * p.2 / Real.sqrt p.1 * auto φ (Real.log p.1)).sum

/-- Positivity at support S: every even continuous test function on [−S/2, S/2]. -/
def WeilPositive (sys : GlyphSystem) (S : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ → (∀ u, φ (-u) = φ u) → (∀ u, S / 2 < |u| → φ u = 0) →
    0 ≤ weilForm sys φ

/-- The positivity kernel: the integers are Weil-positive at every support. -/
def PositivityKernel : Prop := ∀ S : ℝ, 0 < S → WeilPositive (intSystem S) S

/-- RH from positivity: one classical hole (Weil's criterion) and the kernel itself. -/
def fromPositivity : Verita RiemannHypothesis :=
  .use (.hole "Weil's criterion (Weil 1952, Bombieri 2000): positivity at every support ⇒ RH; classical, not yet in Lean"
      (PositivityKernel → RiemannHypothesis))
    (.hole "KERNEL (positivity form): every glyph sits as early as the chain allows, and the form stays ≥ 0"
      PositivityKernel)

#eval fromPositivity.trace

theorem fromPositivity_reduces :
    (PositivityKernel → RiemannHypothesis) → PositivityKernel → RiemannHypothesis :=
  fun hW hK => fromPositivity.sound ⟨hW, hK⟩

#print axioms fromPositivity_reduces

end N.Weil
