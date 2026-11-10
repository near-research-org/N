import Cross

/-! **125: where the newly reached births are read.** Split f = f₁ + f₂ with f₁ within
[−W/2, w/2] and f₂ within [−w/2, W/2]. Each piece's own pairing lives within (W+w)/2 of home, so a
birth at distance beyond (W+w)/2 is read only by the cross pairings, and each cross pairing reads
it on one side only: f₁ with f₂'s mirror lives in [−W, w], f₂ with f₁'s mirror in [−w, W]. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory
open scoped Convolution

noncomputable section

/-- A pairing lives between the gaps of the two curves: supp f ⊆ [a, b], supp g ⊆ [c, d] gives
supp (f paired with g's mirror) ⊆ [a − d, b − c]. -/
theorem tsupport_pair_subset {f g : ℝ → ℂ} {a b c d : ℝ}
    (hfs : tsupport f ⊆ Set.Icc a b) (hgs : tsupport g ⊆ Set.Icc c d) :
    tsupport (pairWithMirror f g) ⊆ Set.Icc (a - d) (b - c) := by
  rw [pairWithMirror_eq]
  refine closure_minimal ?_ isClosed_Icc
  refine (support_convolution_subset _).trans ?_
  rintro x ⟨u, hu, v, hv, rfl⟩
  have hu' := hfs (subset_tsupport _ hu)
  have hv' : -v ∈ Set.Icc c d := by
    apply hgs
    apply subset_tsupport
    intro h0
    apply hv
    simp [EF.tilde, h0]
  simp only [Set.mem_Icc] at hu' hv' ⊢
  constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]

lemma pair_zero {f g : ℝ → ℂ} {a b c d : ℝ}
    (hfs : tsupport f ⊆ Set.Icc a b) (hgs : tsupport g ⊆ Set.Icc c d) {x : ℝ}
    (hx : x < a - d ∨ b - c < x) : pairWithMirror f g x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have := Set.mem_Icc.mp (tsupport_pair_subset hfs hgs hmem)
  rcases hx with h | h <;> linarith [this.1, this.2]

/-- **The newly reached births are read only across the halves, one side each.** -/
theorem new_births_cross {f₁ f₂ : ℝ → ℂ} {W w : ℝ}
    (h₁ : tsupport f₁ ⊆ Set.Icc (-(W / 2)) (w / 2)) (h₂ : tsupport f₂ ⊆ Set.Icc (-(w / 2)) (W / 2))
    {x : ℝ} (hx : (W + w) / 2 < |x|) (hw : 0 ≤ w) (hwW : w ≤ W) :
    pairWithMirror f₁ f₁ x = 0 ∧ pairWithMirror f₂ f₂ x = 0 ∧
      (0 < x → pairWithMirror f₁ f₂ x = 0) ∧ (x < 0 → pairWithMirror f₂ f₁ x = 0) := by
  have hx' := lt_abs.mp hx
  refine ⟨pair_zero h₁ h₁ ?_, pair_zero h₂ h₂ ?_, fun hp => pair_zero h₁ h₂ ?_,
    fun hn => pair_zero h₂ h₁ ?_⟩
  · rcases hx' with h | h
    · right; linarith
    · left; linarith
  · rcases hx' with h | h
    · right; linarith
    · left; linarith
  · right
    rcases hx' with h | h
    · linarith
    · linarith
  · left
    rcases hx' with h | h
    · linarith
    · linarith

#print axioms new_births_cross

end
end N.Split
