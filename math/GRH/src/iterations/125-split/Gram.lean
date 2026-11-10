import NewBirthTerm

/-! **125: the step, exactly.** Positivity at reach L + δ holds iff, for every left curve f₁
(within [−(L+δ)/2, (L−δ)/2]) and right curve f₂ (within [−(L−δ)/2, (L+δ)/2]), the 2×2 energy table
of f₁, f₂ is positive: A = W(f₁) ≥ 0, B = W(f₂) ≥ 0 and the cross term C = W(f₁,f₂) + W(f₂,f₁)
satisfies C² ≤ 4AB. Necessity from t·f₁ + f₂ for every real t; sufficiency from the split. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory
open scoped ComplexConjugate

noncomputable section

/-- Real part of Weil's pairing. -/
def Wr (f g : ℝ → ℂ) : ℝ := (zetaZeroConfig.W f g).re

theorem posAt_iff_W (L : ℝ) : PosAt L ↔
    ∀ f : ℝ → ℂ, PoleFree f → tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) → 0 ≤ Wr f f := by
  unfold PosAt Wr
  constructor
  · intro h f hf hfs; rw [cross_eq_weight hf hf]; exact h f hf hfs
  · intro h f hf hfs; rw [← cross_eq_weight hf hf]; exact h f hf hfs

lemma W_smul_left (t : ℝ) (f g : ℝ → ℂ) :
    zetaZeroConfig.W (fun u => (t : ℂ) * f u) g = t * zetaZeroConfig.W f g := by
  unfold ZeroConfig.W ZeroConfig.Wsummand
  rw [← tsum_mul_left]; congr 1; funext ρ
  rw [N.HBridge.paperFT_const_mul]; ring

lemma W_smul_right (t : ℝ) (f g : ℝ → ℂ) :
    zetaZeroConfig.W f (fun u => (t : ℂ) * g u) = t * zetaZeroConfig.W f g := by
  unfold ZeroConfig.W ZeroConfig.Wsummand
  rw [← tsum_mul_left]; congr 1; funext ρ
  rw [N.HBridge.paperFT_const_mul, map_mul, Complex.conj_ofReal]; ring

lemma hcs_smul (t : ℝ) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun u => (t : ℂ) * f u) := by
  show HasCompactSupport ((fun _ : ℝ => (t : ℂ)) * f)
  exact HasCompactSupport.mul_left hf

/-- The energy of t·f₁ + f₂ is a quadratic in t. -/
theorem quad (t : ℝ) {f₁ f₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂)
    (c₁ : HasCompactSupport f₁) (c₂ : HasCompactSupport f₂) :
    Wr ((fun u => (t : ℂ) * f₁ u) + f₂) ((fun u => (t : ℂ) * f₁ u) + f₂) =
      Wr f₁ f₁ * (t * t) + (Wr f₁ f₂ + Wr f₂ f₁) * t + Wr f₂ f₂ := by
  unfold Wr
  rw [W_split (contDiff_const.mul h₁) h₂ (hcs_smul t c₁) c₂, W_smul_left, W_smul_right,
    W_smul_left, W_smul_right]
  simp only [Complex.add_re, Complex.re_ofReal_mul]; ring

lemma poleFree_comb (t : ℝ) {f₁ f₂ : ℝ → ℂ} (hf₁ : PoleFree f₁) (hf₂ : PoleFree f₂) :
    PoleFree ((fun u => (t : ℂ) * f₁ u) + f₂) := by
  have hc₁ : Continuous (fun u => (t : ℂ) * f₁ u) := continuous_const.mul hf₁.1.continuous
  refine ⟨(contDiff_const.mul hf₁.1).add hf₂.1, (hcs_smul t hf₁.2.1).add hf₂.2.1, ?_, ?_⟩
  · show paperFT (fun u => (t : ℂ) * f₁ u + f₂ u) (I / 2) = 0
    rw [paperFT_add' hc₁ (hcs_smul t hf₁.2.1) hf₂.1.continuous hf₂.2.1, N.HBridge.paperFT_const_mul,
      hf₁.2.2.1, hf₂.2.2.1]; simp
  · show paperFT (fun u => (t : ℂ) * f₁ u + f₂ u) (-I / 2) = 0
    rw [paperFT_add' hc₁ (hcs_smul t hf₁.2.1) hf₂.1.continuous hf₂.2.1, N.HBridge.paperFT_const_mul,
      hf₁.2.2.2, hf₂.2.2.2]; simp

/-- The step's exact content: every left/right pair has a positive 2×2 energy table. -/
def Gram (L δ : ℝ) : Prop :=
  ∀ f₁ f₂ : ℝ → ℂ, PoleFree f₁ → PoleFree f₂ →
    tsupport f₁ ⊆ Set.Icc (-((L + δ) / 2)) ((L - δ) / 2) →
    tsupport f₂ ⊆ Set.Icc (-((L - δ) / 2)) ((L + δ) / 2) →
    0 ≤ Wr f₁ f₁ ∧ 0 ≤ Wr f₂ f₂ ∧ (Wr f₁ f₂ + Wr f₂ f₁) ^ 2 ≤ 4 * Wr f₁ f₁ * Wr f₂ f₂

/-- **The step, exactly:** positivity at reach L + δ is the positivity of every left/right
energy table. -/
theorem posAt_iff_gram {L δ : ℝ} (hδ : 0 < δ) (hδL : δ < L) : PosAt (L + δ) ↔ Gram L δ := by
  rw [posAt_iff_W]
  have sub₁ : Set.Icc (-((L + δ) / 2)) ((L - δ) / 2) ⊆ Set.Icc (-((L + δ) / 2)) ((L + δ) / 2) :=
    Set.Icc_subset_Icc le_rfl (by linarith)
  have sub₂ : Set.Icc (-((L - δ) / 2)) ((L + δ) / 2) ⊆ Set.Icc (-((L + δ) / 2)) ((L + δ) / 2) :=
    Set.Icc_subset_Icc (by linarith) le_rfl
  constructor
  · intro h f₁ f₂ hf₁ hf₂ s₁ s₂
    have hA := h f₁ hf₁ (s₁.trans sub₁)
    have hB := h f₂ hf₂ (s₂.trans sub₂)
    refine ⟨hA, hB, ?_⟩
    have hq : ∀ t : ℝ, 0 ≤ Wr f₁ f₁ * (t * t) + (Wr f₁ f₂ + Wr f₂ f₁) * t + Wr f₂ f₂ := by
      intro t
      rw [← quad t hf₁.1 hf₂.1 hf₁.2.1 hf₂.2.1]
      refine h _ (poleFree_comb t hf₁ hf₂) ?_
      intro x hx
      rcases (tsupport_add _ _) hx with hx | hx
      · exact sub₁ (s₁ (tsupport_mul_subset_right hx))
      · exact sub₂ (s₂ hx)
    have := discrim_le_zero hq
    unfold discrim at this
    linarith
  · intro hg f hf hfs
    obtain ⟨f₁, f₂, hf₁, hf₂, rfl, s₁, s₂⟩ :=
      split_poleFree hf (W := L + δ) (w := L - δ) (by linarith) (by linarith) hfs
    obtain ⟨hA, hB, hC⟩ := hg f₁ f₂ hf₁ hf₂ s₁ s₂
    have hs : Wr (f₁ + f₂) (f₁ + f₂) = Wr f₁ f₁ + Wr f₂ f₂ + (Wr f₁ f₂ + Wr f₂ f₁) := by
      unfold Wr
      rw [W_split hf₁.1 hf₂.1 hf₁.2.1 hf₂.2.1]
      simp only [Complex.add_re]; ring
    rw [hs]
    set A := Wr f₁ f₁; set B := Wr f₂ f₂; set C := Wr f₁ f₂ + Wr f₂ f₁
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (A - B)]

#print axioms posAt_iff_gram

lemma poleFree_shift {f : ℝ → ℂ} (hf : PoleFree f) (s : ℝ) : PoleFree (fun u => f (u + s)) := by
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const), ?_, ?_, ?_⟩
  · show HasCompactSupport (f ∘ (Homeomorph.addRight s))
    exact hf.2.1.comp_homeomorph _
  · rw [N.HBridge.paperFT_comp_add, hf.2.2.1, mul_zero]
  · rw [N.HBridge.paperFT_comp_add, hf.2.2.2, mul_zero]

lemma tsupport_shift {f : ℝ → ℂ} {a b : ℝ} (hf : tsupport f ⊆ Set.Icc a b) (s : ℝ) :
    tsupport (fun u => f (u + s)) ⊆ Set.Icc (a - s) (b - s) := by
  refine closure_minimal ?_ isClosed_Icc
  intro u hu
  have := Set.mem_Icc.mp (hf (subset_tsupport _ hu))
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Positivity at reach L gives the diagonal of every left/right table (shift each curve home). -/
theorem diag_of_posAt {L : ℝ} (hL : PosAt L) {f : ℝ → ℂ} (hf : PoleFree f) {s : ℝ}
    (hfs : tsupport f ⊆ Set.Icc (-(L / 2) + s) (L / 2 + s)) : 0 ≤ Wr f f := by
  have h := (posAt_iff_W L).mp hL _ (poleFree_shift hf s) (by
    refine (tsupport_shift hfs s).trans (Set.Icc_subset_Icc (by linarith) (by linarith)))
  unfold Wr at h ⊢
  rwa [W_shift] at h

/-- The cross Cauchy–Schwarz between left and right curves. -/
def CrossCS (L δ : ℝ) : Prop :=
  ∀ f₁ f₂ : ℝ → ℂ, PoleFree f₁ → PoleFree f₂ →
    tsupport f₁ ⊆ Set.Icc (-((L + δ) / 2)) ((L - δ) / 2) →
    tsupport f₂ ⊆ Set.Icc (-((L - δ) / 2)) ((L + δ) / 2) →
    (Wr f₁ f₂ + Wr f₂ f₁) ^ 2 ≤ 4 * Wr f₁ f₁ * Wr f₂ f₂

/-- **The recursive step is the cross Cauchy–Schwarz:** given positivity at reach L, positivity at
L + δ holds iff the cross term between every left and right curve is bounded by their energies. -/
theorem step_iff_cross {L δ : ℝ} (hδ : 0 < δ) (hδL : δ < L) (hL : PosAt L) :
    PosAt (L + δ) ↔ CrossCS L δ := by
  rw [posAt_iff_gram hδ hδL]
  constructor
  · intro h f₁ f₂ hf₁ hf₂ s₁ s₂; exact (h f₁ f₂ hf₁ hf₂ s₁ s₂).2.2
  · intro h f₁ f₂ hf₁ hf₂ s₁ s₂
    refine ⟨diag_of_posAt hL hf₁ (s := -(δ / 2)) (s₁.trans (Set.Icc_subset_Icc
        (by linarith) (by linarith))),
      diag_of_posAt hL hf₂ (s := δ / 2) (s₂.trans (Set.Icc_subset_Icc
        (by linarith) (by linarith))), h f₁ f₂ hf₁ hf₂ s₁ s₂⟩

#print axioms step_iff_cross

end
end N.Split
