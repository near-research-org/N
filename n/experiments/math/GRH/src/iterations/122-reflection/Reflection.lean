import Clock

/-! **122: the gap as reflection positivity across home (the Big Bang).**

* `mirror f (x) = conj (f (−x))`: the configuration reflected through home, x = 0 (the universe before
  the Big Bang is our mirror image). It is Zeta23's `EF.tilde` exactly.
* `universeWeight k`: the universe's weight on a test function k: home and mirror (the pole terms at
  ±i/2), minus the births (each n read at ±log n with weight Λ(n)/√n), plus space's slowing (the Γ term).
  It is Zeta23's `EF.literatureRHS` exactly.

`RH_iff_reflection_positive`: RH holds iff every pole-free configuration, paired with its own mirror
image through the universe's weight, has energy ≥ 0. -/

namespace N.Reflection

open Complex Zeta23 N.Chain
open scoped ComplexConjugate Convolution

noncomputable section

/-- The mirror across home. -/
def mirror (f : ℝ → ℂ) : ℝ → ℂ := fun x => conj (f (-x))

lemma mirror_eq_tilde (f : ℝ → ℂ) : mirror f = EF.tilde f := rfl

/-- The mirror is its own inverse. -/
theorem mirror_mirror (f : ℝ → ℂ) : mirror (mirror f) = f := by
  funext x; simp [mirror]

/-- A configuration paired with another's mirror image. -/
def pairWithMirror (f g : ℝ → ℂ) : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℝ ℂ] mirror g

lemma pairWithMirror_eq (f g : ℝ → ℂ) : pairWithMirror f g = EF.weilTest f g := rfl

/-- The universe's weight. -/
def universeWeight (k : ℝ → ℂ) : ℂ := EF.literatureRHS k

/-- **The universe's weight, term by term:** home and mirror, minus the births, plus the slowing. -/
theorem universeWeight_eq (k : ℝ → ℂ) :
    universeWeight k =
      paperFT k (I / 2) + paperFT k (-I / 2)
      - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))
      + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * (EF.gammaBracket r : ℂ) := rfl

/-- Weil's pairing is the universe's weight on a configuration paired with its mirror. -/
theorem weil_eq_reflection {f : ℝ → ℂ} (hf : PoleFree f) :
    zetaZeroConfig.W f f = universeWeight (pairWithMirror f f) :=
  (NWeilBridge.pair_explicit_formula hf.1 hf.1 hf.2.1 hf.2.1).2

/-- Reflection positivity across home. -/
def ReflectionPositive : Prop :=
  ∀ f : ℝ → ℂ, PoleFree f → 0 ≤ (universeWeight (pairWithMirror f f)).re

/-- **The gap, exactly:** RH ⇔ the universe is reflection-positive across home. -/
theorem RH_iff_reflection_positive : RiemannHypothesis ↔ ReflectionPositive := by
  rw [N.MergedClock.RH_iff_weil]
  constructor
  · intro h f hf; rw [← weil_eq_reflection hf]; exact h f hf
  · intro h f hf; rw [weil_eq_reflection hf]; exact h f hf

/-- The mirror of a pole-free configuration is pole-free. -/
theorem mirror_poleFree {f : ℝ → ℂ} (hf : PoleFree f) : PoleFree (mirror f) := by
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hcd : ContDiff ℝ 2 (mirror f) := by
    unfold mirror
    exact (Complex.conjCLE.contDiff.comp (h1.comp contDiff_neg))
  refine ⟨hcd, ?_, ?_, ?_⟩
  · unfold mirror
    exact (h2.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (by simp)
  · -- the mirror's transform at i/2 is the conjugate of f's transform at −i/2
    have : paperFT (mirror f) (I / 2) = conj (paperFT f (-I / 2)) := by
      rw [paperFT_def, paperFT_def, ← integral_conj]
      rw [← MeasureTheory.integral_neg_eq_self]
      congr 1; funext u
      simp only [mirror, map_mul, neg_neg, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      push_cast; ring
    rw [this, h4, map_zero]
  · have : paperFT (mirror f) (-I / 2) = conj (paperFT f (I / 2)) := by
      rw [paperFT_def, paperFT_def, ← integral_conj]
      rw [← MeasureTheory.integral_neg_eq_self]
      congr 1; funext u
      simp only [mirror, map_mul, neg_neg, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_neg, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]
      congr 1
      push_cast; ring
    rw [this, h3, map_zero]

#print axioms mirror_mirror
#print axioms universeWeight_eq
#print axioms weil_eq_reflection
#print axioms RH_iff_reflection_positive
#print axioms mirror_poleFree

end
end N.Reflection
