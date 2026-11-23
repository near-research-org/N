import Places

/-! **124: the inductive step, piece by piece.**

At reach L (a curve within L/2 of home, so its mirror pairing lives within L of home) only the
births n ≤ e^L are read. `tower_vanish`: every term of the circle of p beyond the reach vanishes.
So the step from one reach to the next adds exactly the newly reached births' terms. -/

namespace N.Reflection

open Complex Zeta23 N.Chain

noncomputable section

/-- **Beyond the reach, a birth is not read.** -/
theorem tower_vanish {f : ℝ → ℂ} {L : ℝ} (hfs : tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2))
    (p : Nat.Primes) (j : ℕ) (hj : L < (j + 1 : ℝ) * Real.log p) :
    pairWithMirror f f ((j + 1) * Real.log p) + pairWithMirror f f (-((j + 1) * Real.log p)) = 0 := by
  have hk := EF.tsupport_weilTest_subset (g := f) hfs hfs
  rw [← pairWithMirror_eq] at hk
  have hzero : ∀ x : ℝ, L < |x| → pairWithMirror f f x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := abs_le.mpr (Set.mem_Icc.mp (hk hmem))
    linarith
  have hpos : 0 ≤ (j + 1 : ℝ) * Real.log p := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast p.2.one_lt.le)
    positivity
  rw [hzero _ (by rw [abs_of_nonneg hpos]; exact hj),
    hzero _ (by rw [abs_neg, abs_of_nonneg hpos]; exact hj), add_zero]

/-- Positivity at reach L. -/
def PosAt (L : ℝ) : Prop :=
  ∀ f : ℝ → ℂ, PoleFree f → tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) →
    0 ≤ (universeWeight (pairWithMirror f f)).re

/-- Positivity at reach L, piece by piece: space beats the births read at that reach. -/
theorem posAt_iff (L : ℝ) : PosAt L ↔ ∀ f : ℝ → ℂ, PoleFree f → tsupport f ⊆ Set.Icc (-(L / 2)) (L / 2) →
    (∑' p : Nat.Primes, circle (pairWithMirror f f) p).re ≤ (space (pairWithMirror f f)).re := by
  constructor
  · intro h f hf hfs
    have := h f hf hfs
    rw [reflection_pieces hf, homeMirror_zero hf] at this
    simp only [zero_sub, Complex.add_re, Complex.neg_re] at this
    linarith
  · intro h f hf hfs
    rw [reflection_pieces hf, homeMirror_zero hf]
    simp only [zero_sub, Complex.add_re, Complex.neg_re]
    linarith [h f hf hfs]

/-- **Every reach, from base and step:** positivity at all reaches is reflection positivity. -/
theorem reflection_of_reaches (h : ∀ L > 0, PosAt L) : ReflectionPositive := by
  intro f hf
  obtain ⟨R, hR⟩ := hf.2.1.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine h (2 * (|R| + 1)) (by positivity) f hf ?_
  intro x hx
  have hb : |x| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR hx
  have := le_abs_self R
  have h2 := abs_le.mp hb
  constructor <;> linarith

/-- **Base and step give everything:** positivity below some reach L₀, plus a step that extends
positivity from each reach to a fixed larger one, give reflection positivity. -/
theorem reflection_of_base_step {L₀ δ : ℝ} (hL₀ : 0 < L₀) (hδ : 0 < δ) (hbase : PosAt L₀)
    (hstep : ∀ L ≥ L₀, PosAt L → PosAt (L + δ)) : ReflectionPositive := by
  have hmono : ∀ L L', L ≤ L' → PosAt L' → PosAt L := by
    intro L L' hLL' h f hf hfs
    refine h f hf (hfs.trans ?_)
    intro x hx; constructor <;> linarith [hx.1, hx.2]
  have hall : ∀ n : ℕ, PosAt (L₀ + n * δ) := by
    intro n
    induction n with
    | zero => simpa using hbase
    | succ n ih =>
      have := hstep _ (by have := n.cast_nonneg (α := ℝ); nlinarith) ih
      have e : L₀ + ((n + 1 : ℕ) : ℝ) * δ = L₀ + n * δ + δ := by push_cast; ring
      rw [e]; exact this
  refine reflection_of_reaches fun L hL => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt ((L - L₀) / δ)
  refine hmono L (L₀ + n * δ) ?_ (hall n)
  rw [div_lt_iff₀ hδ] at hn; linarith

/-- **Energy does not depend on where a curve sits:** shifting f leaves Weil's pairing unchanged. -/
theorem W_shift (f : ℝ → ℂ) (a : ℝ) :
    zetaZeroConfig.W (fun u => f (u + a)) (fun u => f (u + a)) = zetaZeroConfig.W f f := by
  rw [N.HBridge.W_eq_sum, N.HBridge.W_eq_sum]
  refine tsum_congr fun ρ => ?_
  rw [N.HBridge.paperFT_comp_add, N.HBridge.paperFT_comp_add, map_mul, ← Complex.exp_conj]
  have hc : (starRingEnd ℂ) (-(I * (starRingEnd ℂ) (gammaOf (ρ : ℂ)) * (a : ℂ))) = I * gammaOf (ρ : ℂ) * a := by
    simp [Complex.conj_ofReal]
  rw [hc]
  have he : cexp (-(I * gammaOf (ρ : ℂ) * a)) * cexp (I * gammaOf (ρ : ℂ) * a) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (paperFT f (gammaOf (ρ : ℂ)) * (starRingEnd ℂ) (paperFT f ((starRingEnd ℂ) (gammaOf (ρ : ℂ)))) *
    ((riemannZeta.order (ρ : ℂ) : ℤ) : ℂ)) * he

/-- **Splitting:** the energy of f₁ + f₂ is the two energies plus the cross terms. -/
theorem W_split {f₁ f₂ : ℝ → ℂ} (h₁ : ContDiff ℝ 2 f₁) (h₂ : ContDiff ℝ 2 f₂)
    (c₁ : HasCompactSupport f₁) (c₂ : HasCompactSupport f₂) :
    zetaZeroConfig.W (f₁ + f₂) (f₁ + f₂) = zetaZeroConfig.W f₁ f₁ + zetaZeroConfig.W f₂ f₂ +
      zetaZeroConfig.W f₁ f₂ + zetaZeroConfig.W f₂ f₁ := by
  have hlin : ∀ z : ℂ, paperFT (f₁ + f₂) z = paperFT f₁ z + paperFT f₂ z := by
    intro z
    have hc : Continuous fun u : ℝ => cexp (I * z * u) := by fun_prop
    have i1 : MeasureTheory.Integrable (fun u : ℝ => f₁ u * cexp (I * z * u)) :=
      (h₁.continuous.mul hc).integrable_of_hasCompactSupport c₁.mul_right
    have i2 : MeasureTheory.Integrable (fun u : ℝ => f₂ u * cexp (I * z * u)) :=
      (h₂.continuous.mul hc).integrable_of_hasCompactSupport c₂.mul_right
    rw [paperFT_def, paperFT_def, paperFT_def, ← MeasureTheory.integral_add i1 i2]
    congr 1; funext u; simp [add_mul]
  have hs := fun f g (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hfc : HasCompactSupport f)
    (hgc : HasCompactSupport g) => (NWeilBridge.pair_explicit_formula hf hg hfc hgc).1
  have S11 := hs _ _ h₁ h₁ c₁ c₁
  have S22 := hs _ _ h₂ h₂ c₂ c₂
  have S12 := hs _ _ h₁ h₂ c₁ c₂
  have S21 := hs _ _ h₂ h₁ c₂ c₁
  have key : ∀ ρ : zetaZeroConfig.carrier, zetaZeroConfig.Wsummand (f₁ + f₂) (f₁ + f₂) ρ =
      zetaZeroConfig.Wsummand f₁ f₁ ρ + zetaZeroConfig.Wsummand f₂ f₂ ρ +
        zetaZeroConfig.Wsummand f₁ f₂ ρ + zetaZeroConfig.Wsummand f₂ f₁ ρ := by
    intro ρ
    simp only [ZeroConfig.Wsummand, hlin, map_add]
    ring
  unfold ZeroConfig.W
  rw [tsum_congr key, Summable.tsum_add ((S11.add S22).add S12) S21, Summable.tsum_add (S11.add S22) S12,
    Summable.tsum_add S11 S22]

#print axioms tower_vanish
#print axioms posAt_iff
#print axioms reflection_of_base_step
#print axioms W_shift
#print axioms W_split

end
end N.Reflection
