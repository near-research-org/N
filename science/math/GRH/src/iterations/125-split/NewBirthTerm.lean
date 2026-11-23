import NewBirths

/-! **125: what a newly reached birth reads.** For the split f = f₁ + f₂ (f₁ within [−W/2, w/2],
f₂ within [−w/2, W/2]) and a birth at distance x > (W+w)/2, the whole curve's tower term
k(x) + k(−x) is 2·Re of a single cross value, (f₂ paired with f₁'s mirror)(x). The pairing is
mirror-symmetric: (g with f's mirror)(x) = conj (f with g's mirror)(−x). -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory
open scoped ComplexConjugate Convolution

noncomputable section

/-- **The pairing is mirror-symmetric.** -/
theorem pair_swap (f g : ℝ → ℂ) (x : ℝ) :
    pairWithMirror g f x = conj (pairWithMirror f g (-x)) := by
  simp only [pairWithMirror, convolution_def, ContinuousLinearMap.mul_apply', mirror]
  rw [← integral_conj]
  have h := integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => g t * conj (f (t - x))) x
  simp only [add_sub_cancel_right] at h
  calc ∫ t, g t * conj (f (-(x - t))) = ∫ t, g t * conj (f (t - x)) := by
        congr 1; funext t; rw [show -(x - t) = t - x by ring]
    _ = ∫ t, g (t + x) * conj (f t) := h.symm
    _ = _ := by
        congr 1; funext t
        simp only [map_mul, Complex.conj_conj]
        rw [show -(-x - t) = t + x by ring]
        ring

lemma mirror_add (f₁ f₂ : ℝ → ℂ) : mirror (f₁ + f₂) = mirror f₁ + mirror f₂ := by
  funext u; simp [mirror]

lemma continuous_mirror {f : ℝ → ℂ} (hf : Continuous f) : Continuous (mirror f) := by
  unfold mirror; fun_prop

lemma hasCompactSupport_mirror {f : ℝ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (mirror f) := by
  have : mirror f = (starRingEnd ℂ) ∘ (f ∘ fun x => -x) := rfl
  rw [this]
  exact (hf.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)

/-- The pairing splits in four. -/
theorem pair_add {f₁ f₂ : ℝ → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (c₁ : HasCompactSupport f₁) (c₂ : HasCompactSupport f₂) :
    pairWithMirror (f₁ + f₂) (f₁ + f₂) = pairWithMirror f₁ f₁ + pairWithMirror f₂ f₂ +
      pairWithMirror f₁ f₂ + pairWithMirror f₂ f₁ := by
  have ex : ∀ f g : ℝ → ℂ, Continuous f → Continuous g → HasCompactSupport f →
      ConvolutionExists f (mirror g) (ContinuousLinearMap.mul ℝ ℂ) volume := fun f g hf hg hfc =>
    hfc.convolutionExists_left _ hf (continuous_mirror hg).locallyIntegrable
  unfold pairWithMirror
  rw [mirror_add, ConvolutionExists.distrib_add (ex (f₁ + f₂) f₁ (h₁.add h₂) h₁ (c₁.add c₂))
      (ex (f₁ + f₂) f₂ (h₁.add h₂) h₂ (c₁.add c₂)),
    ConvolutionExists.add_distrib (ex f₁ f₁ h₁ h₁ c₁) (ex f₂ f₁ h₂ h₁ c₂),
    ConvolutionExists.add_distrib (ex f₁ f₂ h₁ h₂ c₁) (ex f₂ f₂ h₂ h₂ c₂)]
  abel

/-- **A newly reached birth reads one cross value:** k(x) + k(−x) = 2·Re (f₂ with f₁'s mirror)(x). -/
theorem new_birth_term {f₁ f₂ : ℝ → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (c₁ : HasCompactSupport f₁) (c₂ : HasCompactSupport f₂) {W w : ℝ}
    (s₁ : tsupport f₁ ⊆ Set.Icc (-(W / 2)) (w / 2)) (s₂ : tsupport f₂ ⊆ Set.Icc (-(w / 2)) (W / 2))
    (hw : 0 ≤ w) (hwW : w ≤ W) {x : ℝ} (hx : (W + w) / 2 < x) :
    pairWithMirror (f₁ + f₂) (f₁ + f₂) x + pairWithMirror (f₁ + f₂) (f₁ + f₂) (-x) =
      ((2 * (pairWithMirror f₂ f₁ x).re : ℝ) : ℂ) := by
  have hxp : 0 < x := by linarith
  have hax : (W + w) / 2 < |x| := by rw [abs_of_pos hxp]; exact hx
  have hanx : (W + w) / 2 < |-x| := by rw [abs_neg, abs_of_pos hxp]; exact hx
  obtain ⟨a1, a2, a3, -⟩ := new_births_cross s₁ s₂ hax hw hwW
  obtain ⟨b1, b2, -, b4⟩ := new_births_cross s₁ s₂ hanx hw hwW
  rw [pair_add h₁ h₂ c₁ c₂]
  simp only [Pi.add_apply]
  rw [a1, a2, a3 hxp, b1, b2, b4 (by linarith), pair_swap f₂ f₁ (-x), neg_neg]
  rw [show (0 : ℂ) + 0 + 0 + pairWithMirror f₂ f₁ x + (0 + 0 + conj (pairWithMirror f₂ f₁ x) + 0) =
      pairWithMirror f₂ f₁ x + conj (pairWithMirror f₂ f₁ x) by ring, Complex.add_conj]

#print axioms pair_swap
#print axioms new_birth_term

end
end N.Split
