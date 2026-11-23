import Split

/-! **125: the cross terms, piece by piece.** For pole-free f, g, Weil's cross pairing W(f, g) is the
universe's weight on f paired with g's mirror; home and mirror vanish, so the cross term is space's
cross energy minus the prime circles read across the two curves. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection
open scoped ComplexConjugate

noncomputable section

/-- The cross pairing is the universe's weight on f paired with g's mirror. -/
theorem cross_eq_weight {f g : ℝ → ℂ} (hf : PoleFree f) (hg : PoleFree g) :
    zetaZeroConfig.W f g = universeWeight (pairWithMirror f g) :=
  (NWeilBridge.pair_explicit_formula hf.1 hg.1 hf.2.1 hg.2.1).2

/-- Home and mirror vanish on a cross pairing of pole-free curves. -/
theorem homeMirror_cross_zero {f g : ℝ → ℂ} (hf : PoleFree f) (hg : PoleFree g) :
    homeMirror (pairWithMirror f g) = 0 := by
  unfold homeMirror
  rw [pairWithMirror_eq, EF.paperFT_weilTest hf.1.continuous hg.1.continuous hf.2.1 hg.2.1,
    EF.paperFT_weilTest hf.1.continuous hg.1.continuous hf.2.1 hg.2.1, hf.2.2.1, hf.2.2.2]
  simp

/-- **The cross term:** space's cross energy minus the prime circles read across the two curves. -/
theorem cross_pieces {f g : ℝ → ℂ} (hf : PoleFree f) (hg : PoleFree g) :
    zetaZeroConfig.W f g =
      space (pairWithMirror f g) - ∑' p : Nat.Primes, circle (pairWithMirror f g) p := by
  rw [cross_eq_weight hf hg, weight_pieces (k := pairWithMirror f g) (EF.weilTest_hasCompactSupport hf.2.1 hg.2.1),
    homeMirror_cross_zero hf hg]
  ring

/-- Space's cross energy: F conj G against space's slowing. -/
theorem space_cross {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    space (pairWithMirror f g) =
      (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT f r * conj (paperFT g r) * (EF.gammaBracket r : ℂ) := by
  unfold space
  rw [pairWithMirror_eq]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  simp only
  rw [EF.paperFT_weilTest hf.continuous hg.continuous hfc hgc, Complex.conj_ofReal]

#print axioms cross_pieces
#print axioms space_cross

end
end N.Split
