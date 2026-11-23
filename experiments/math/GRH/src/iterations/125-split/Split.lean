import Step
import Mathlib

/-! **125: splitting a curve into two shorter pole-free curves — part 1, the correctors.**
Two disjoint bumps inside any interval have independent home and mirror values, so any home and
mirror values can be produced by a combination supported in that interval. -/

namespace N.Split

open Complex MeasureTheory Zeta23 N.Chain

noncomputable section

/-- home value (paperFT at i/2) of a real bump: ∫ φ e^{−u/2}. -/
lemma paperFT_real_home (φ : ℝ → ℝ) :
    paperFT (fun u => ((φ u : ℝ) : ℂ)) (I / 2) = ((∫ u, φ u * Real.exp (-u / 2) : ℝ) : ℂ) := by
  rw [paperFT_def, ← integral_complex_ofReal]
  congr 1; funext u
  rw [show I * (I / 2) * (u : ℂ) = ((-u / 2 : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring,
    ← Complex.ofReal_exp]; push_cast; ring

/-- mirror value (paperFT at −i/2) of a real bump: ∫ φ e^{u/2}. -/
lemma paperFT_real_mirror (φ : ℝ → ℝ) :
    paperFT (fun u => ((φ u : ℝ) : ℂ)) (-I / 2) = ((∫ u, φ u * Real.exp (u / 2) : ℝ) : ℂ) := by
  rw [paperFT_def, ← integral_complex_ofReal]
  congr 1; funext u
  rw [show I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by push_cast; ring_nf; rw [I_sq]; ring,
    ← Complex.ofReal_exp]; push_cast; ring_nf

/-- An exponential moment of a bump lies between the bump's mass times the exponential's extremes. -/
lemma moment_bounds {c : ℝ} (φ : ContDiffBump c) (s : ℝ) :
    Real.exp (s * c - |s| * φ.rOut) * ∫ u, φ u ≤ ∫ u, φ u * Real.exp (s * u) ∧
      ∫ u, φ u * Real.exp (s * u) ≤ Real.exp (s * c + |s| * φ.rOut) * ∫ u, φ u := by
  have hcont : Continuous (fun u => φ u) := φ.continuous
  have hsupp : HasCompactSupport (fun u => φ u) := φ.hasCompactSupport
  have hint : Integrable (fun u => φ u) := hcont.integrable_of_hasCompactSupport hsupp
  have hint2 : Integrable (fun u => φ u * Real.exp (s * u)) :=
    (hcont.mul (by fun_prop)).integrable_of_hasCompactSupport hsupp.mul_right
  have key : ∀ u, φ u ≠ 0 → |u - c| < φ.rOut := by
    intro u hu
    have : u ∈ Function.support (fun u => φ u) := hu
    rw [φ.support_eq, Metric.mem_ball, Real.dist_eq] at this
    exact this
  have hs : ∀ u, |u - c| < φ.rOut → |s * u - s * c| ≤ |s| * φ.rOut := by
    intro u hu
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hu.le (abs_nonneg s)
  constructor
  · rw [← integral_const_mul]
    refine integral_mono (hint.const_mul _) hint2 fun u => ?_
    by_cases hu : φ u = 0
    · simp [hu]
    · have h1 := abs_le.mp (hs u (key u hu))
      have : Real.exp (s * c - |s| * φ.rOut) ≤ Real.exp (s * u) := Real.exp_le_exp.mpr (by linarith)
      calc Real.exp (s * c - |s| * φ.rOut) * φ u ≤ Real.exp (s * u) * φ u :=
            mul_le_mul_of_nonneg_right this (φ.nonneg)
        _ = φ u * Real.exp (s * u) := by ring
  · rw [← integral_const_mul]
    refine integral_mono hint2 (hint.const_mul _) fun u => ?_
    by_cases hu : φ u = 0
    · simp [hu]
    · have h1 := abs_le.mp (hs u (key u hu))
      have : Real.exp (s * u) ≤ Real.exp (s * c + |s| * φ.rOut) := Real.exp_le_exp.mpr (by linarith)
      calc φ u * Real.exp (s * u) = Real.exp (s * u) * φ u := by ring
        _ ≤ Real.exp (s * c + |s| * φ.rOut) * φ u := mul_le_mul_of_nonneg_right this (φ.nonneg)

/-- **Correctors:** inside any interval [a, b], every pair of home and mirror values is produced by
a combination of two fixed bumps supported there. -/
theorem correctors {a b : ℝ} (hab : a < b) :
    ∃ ψ₁ ψ₂ : ℝ → ℂ, ContDiff ℝ 2 ψ₁ ∧ ContDiff ℝ 2 ψ₂ ∧
      tsupport ψ₁ ⊆ Set.Icc a b ∧ tsupport ψ₂ ⊆ Set.Icc a b ∧
      ∀ α β : ℂ, ∃ c₁ c₂ : ℂ,
        paperFT (fun u => c₁ * ψ₁ u + c₂ * ψ₂ u) (I / 2) = α ∧
        paperFT (fun u => c₁ * ψ₁ u + c₂ * ψ₂ u) (-I / 2) = β := by
  set d := (b - a) / 8
  have hd : 0 < d := by simp only [d]; linarith
  let φ₁ : ContDiffBump (a + 2 * d) := ⟨d / 2, d, by positivity, by linarith⟩
  let φ₂ : ContDiffBump (b - 2 * d) := ⟨d / 2, d, by positivity, by linarith⟩
  set ψ₁ : ℝ → ℂ := fun u => ((φ₁ u : ℝ) : ℂ)
  set ψ₂ : ℝ → ℂ := fun u => ((φ₂ u : ℝ) : ℂ)
  have hcd₁ : ContDiff ℝ 2 ψ₁ := Complex.ofRealCLM.contDiff.comp (φ₁.contDiff (n := 2))
  have hcd₂ : ContDiff ℝ 2 ψ₂ := Complex.ofRealCLM.contDiff.comp (φ₂.contDiff (n := 2))
  have hts : ∀ {c : ℝ} (φ : ContDiffBump c), tsupport (fun u => ((φ u : ℝ) : ℂ)) ⊆ Metric.closedBall c φ.rOut := by
    intro c φ
    rw [← φ.tsupport_eq]
    exact closure_mono (fun u hu => by simpa using hu)
  have hd8 : 8 * d = b - a := by simp only [d]; ring
  have hr₁ : φ₁.rOut = d := rfl
  have hr₂ : φ₂.rOut = d := rfl
  have hsub₁ : tsupport ψ₁ ⊆ Set.Icc a b := by
    refine (hts φ₁).trans fun u hu => ?_
    rw [Metric.mem_closedBall, Real.dist_eq, hr₁] at hu
    have := abs_le.mp hu
    constructor <;> linarith [this.1, this.2, hd8]
  have hsub₂ : tsupport ψ₂ ⊆ Set.Icc a b := by
    refine (hts φ₂).trans fun u hu => ?_
    rw [Metric.mem_closedBall, Real.dist_eq, hr₂] at hu
    have := abs_le.mp hu
    constructor <;> linarith [this.1, this.2, hd8]
  refine ⟨ψ₁, ψ₂, hcd₁, hcd₂, hsub₁, hsub₂, fun α β => ?_⟩
  -- the four moments
  set A₁ := ∫ u, φ₁ u * Real.exp (-u / 2)
  set B₁ := ∫ u, φ₁ u * Real.exp (u / 2)
  set A₂ := ∫ u, φ₂ u * Real.exp (-u / 2)
  set B₂ := ∫ u, φ₂ u * Real.exp (u / 2)
  set m₁ := ∫ u, φ₁ u
  set m₂ := ∫ u, φ₂ u
  have hm₁ : 0 < m₁ := φ₁.integral_pos (μ := volume)
  have hm₂ : 0 < m₂ := φ₂.integral_pos (μ := volume)
  have eA : ∀ {c : ℝ} (φ : ContDiffBump c), ∫ u, φ u * Real.exp (-u / 2) = ∫ u, φ u * Real.exp ((-1 / 2) * u) :=
    fun φ => by congr 1; funext u; ring_nf
  have eB : ∀ {c : ℝ} (φ : ContDiffBump c), ∫ u, φ u * Real.exp (u / 2) = ∫ u, φ u * Real.exp ((1 / 2) * u) :=
    fun φ => by congr 1; funext u; ring_nf
  have abs1 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have abs2 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  obtain ⟨hA₁, -⟩ := moment_bounds φ₁ (-1 / 2)
  obtain ⟨-, hB₁⟩ := moment_bounds φ₁ (1 / 2)
  obtain ⟨-, hA₂⟩ := moment_bounds φ₂ (-1 / 2)
  obtain ⟨hB₂, -⟩ := moment_bounds φ₂ (1 / 2)
  rw [← eA, abs1, hr₁] at hA₁
  rw [← eB, abs2, hr₁] at hB₁
  rw [← eA, abs1, hr₂] at hA₂
  rw [← eB, abs2, hr₂] at hB₂
  have hA₁0 : 0 ≤ A₁ := integral_nonneg fun u => mul_nonneg (φ₁.nonneg) (Real.exp_pos _).le
  have hB₁0 : 0 ≤ B₁ := integral_nonneg fun u => mul_nonneg (φ₁.nonneg) (Real.exp_pos _).le
  -- the determinant is positive
  set D := A₁ * B₂ - A₂ * B₁
  have hD : 0 < D := by
    have hlow := mul_le_mul hA₁ hB₂ (by positivity) hA₁0
    have hup := mul_le_mul hA₂ hB₁ hB₁0 (by positivity)
    have hexp : Real.exp ((-1 / 2) * (b - 2 * d) + 1 / 2 * d) * Real.exp (1 / 2 * (a + 2 * d) + 1 / 2 * d) <
        Real.exp ((-1 / 2) * (a + 2 * d) - 1 / 2 * d) * Real.exp (1 / 2 * (b - 2 * d) - 1 / 2 * d) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_exp]; simp only [d]; linarith
    simp only [D]
    nlinarith [mul_pos hm₁ hm₂]
  -- solve the 2×2 system
  refine ⟨(α * B₂ - β * A₂) / D, (β * A₁ - α * B₁) / D, ?_, ?_⟩
  all_goals
    have hlin : ∀ (c₁ c₂ : ℂ) (z : ℂ), paperFT (fun u => c₁ * ψ₁ u + c₂ * ψ₂ u) z =
        c₁ * paperFT ψ₁ z + c₂ * paperFT ψ₂ z := by
      intro c₁ c₂ z
      have hc : Continuous fun u : ℝ => cexp (I * z * u) := by fun_prop
      have i1 : Integrable (fun u => c₁ * ψ₁ u * cexp (I * z * u)) :=
        ((continuous_const.mul hcd₁.continuous).mul hc).integrable_of_hasCompactSupport
          ((φ₁.hasCompactSupport.comp_left (g := fun x : ℝ => ((x : ℝ) : ℂ)) (by simp)).mul_left.mul_right)
      have i2 : Integrable (fun u => c₂ * ψ₂ u * cexp (I * z * u)) :=
        ((continuous_const.mul hcd₂.continuous).mul hc).integrable_of_hasCompactSupport
          ((φ₂.hasCompactSupport.comp_left (g := fun x : ℝ => ((x : ℝ) : ℂ)) (by simp)).mul_left.mul_right)
      rw [paperFT_def, paperFT_def, paperFT_def]
      rw [show (fun u : ℝ => (c₁ * ψ₁ u + c₂ * ψ₂ u) * cexp (I * z * u)) =
        fun u => c₁ * ψ₁ u * cexp (I * z * u) + c₂ * ψ₂ u * cexp (I * z * u) by funext u; ring,
        integral_add i1 i2, ← integral_const_mul, ← integral_const_mul]
      congr 1 <;> (congr 1; funext u; ring)
    rw [hlin]
  · have e1 : paperFT ψ₁ (I / 2) = (A₁ : ℂ) := paperFT_real_home _
    have e2 : paperFT ψ₂ (I / 2) = (A₂ : ℂ) := paperFT_real_home _
    rw [e1, e2]
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
    simp only [D]; push_cast; ring
  · have e1 : paperFT ψ₁ (-I / 2) = (B₁ : ℂ) := paperFT_real_mirror _
    have e2 : paperFT ψ₂ (-I / 2) = (B₂ : ℂ) := paperFT_real_mirror _
    rw [e1, e2]
    have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
    simp only [D]; push_cast; ring

lemma paperFT_sub' {g ψ : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (z : ℂ) :
    paperFT (fun u => g u - ψ u) z = paperFT g z - paperFT ψ z := by
  have hc : Continuous fun u : ℝ => cexp (I * z * u) := by fun_prop
  have i1 : Integrable (fun u : ℝ => g u * cexp (I * z * u)) :=
    (hg.mul hc).integrable_of_hasCompactSupport hgc.mul_right
  have i2 : Integrable (fun u : ℝ => ψ u * cexp (I * z * u)) :=
    (hψ.mul hc).integrable_of_hasCompactSupport hψc.mul_right
  rw [paperFT_def, paperFT_def, paperFT_def, ← integral_sub i1 i2]
  congr 1; funext u; ring

lemma paperFT_add' {g ψ : ℝ → ℂ} (hg : Continuous g) (hgc : HasCompactSupport g)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (z : ℂ) :
    paperFT (fun u => g u + ψ u) z = paperFT g z + paperFT ψ z := by
  have hc : Continuous fun u : ℝ => cexp (I * z * u) := by fun_prop
  have i1 : Integrable (fun u : ℝ => g u * cexp (I * z * u)) :=
    (hg.mul hc).integrable_of_hasCompactSupport hgc.mul_right
  have i2 : Integrable (fun u : ℝ => ψ u * cexp (I * z * u)) :=
    (hψ.mul hc).integrable_of_hasCompactSupport hψc.mul_right
  rw [paperFT_def, paperFT_def, paperFT_def, ← integral_add i1 i2]
  congr 1; funext u; ring

/-- **Splitting a curve into two shorter pole-free curves.** A pole-free f within W/2 of home is
f₁ + f₂ with f₁, f₂ pole-free, f₁ within [−W/2, w/2] and f₂ within [−w/2, W/2]: each of width
(W + w)/2 < W. -/
theorem split_poleFree {f : ℝ → ℂ} (hf : PoleFree f) {W w : ℝ} (hw : 0 < w) (hwW : w < W)
    (hfs : tsupport f ⊆ Set.Icc (-(W / 2)) (W / 2)) :
    ∃ f₁ f₂ : ℝ → ℂ, PoleFree f₁ ∧ PoleFree f₂ ∧ f = f₁ + f₂ ∧
      tsupport f₁ ⊆ Set.Icc (-(W / 2)) (w / 2) ∧ tsupport f₂ ⊆ Set.Icc (-(w / 2)) (W / 2) := by
  obtain ⟨hcd, hcs, hh, hm⟩ := hf
  set χ : ℝ → ℝ := fun u => Real.smoothTransition ((u + w / 2) / w)
  have hχ : ContDiff ℝ 2 χ := Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _)
  have hχC : ContDiff ℝ 2 (fun u => ((χ u : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have h1χC : ContDiff ℝ 2 (fun u => ((1 - χ u : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hχ)
  set g₁ : ℝ → ℂ := fun u => ((1 - χ u : ℝ) : ℂ) * f u
  set g₂ : ℝ → ℂ := fun u => ((χ u : ℝ) : ℂ) * f u
  have hg₁ : ContDiff ℝ 2 g₁ := h1χC.mul hcd
  have hg₂ : ContDiff ℝ 2 g₂ := hχC.mul hcd
  have hg₁c : HasCompactSupport g₁ := hcs.mul_left
  have hg₂c : HasCompactSupport g₂ := hcs.mul_left
  have hsum : ∀ u, g₁ u + g₂ u = f u := by intro u; simp only [g₁, g₂]; push_cast; ring
  obtain ⟨ψ₁, ψ₂, hd₁, hd₂, hs₁, hs₂, hsolve⟩ := correctors (show -(w / 2) < w / 2 by linarith)
  obtain ⟨c₁, c₂, hc₁, hc₂⟩ := hsolve (paperFT g₁ (I / 2)) (paperFT g₁ (-I / 2))
  set ψ : ℝ → ℂ := fun u => c₁ * ψ₁ u + c₂ * ψ₂ u
  have hψ : ContDiff ℝ 2 ψ := (contDiff_const.mul hd₁).add (contDiff_const.mul hd₂)
  have hψs : tsupport ψ ⊆ Set.Icc (-(w / 2)) (w / 2) := by
    refine closure_minimal (fun u hu => ?_) isClosed_Icc
    by_contra hnot
    apply hu
    have h1 : ψ₁ u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hs₁ h))
    have h2 : ψ₂ u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hs₂ h))
    simp [ψ, h1, h2]
  have hψc : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hψs
  refine ⟨fun u => g₁ u - ψ u, fun u => g₂ u + ψ u, ⟨hg₁.sub hψ, ?_, ?_, ?_⟩, ⟨hg₂.add hψ, ?_, ?_, ?_⟩,
    ?_, ?_, ?_⟩
  · exact hg₁c.sub hψc
  · rw [paperFT_sub' hg₁.continuous hg₁c hψ.continuous hψc]; simp only [ψ]; rw [hc₁, sub_self]
  · rw [paperFT_sub' hg₁.continuous hg₁c hψ.continuous hψc]; simp only [ψ]; rw [hc₂, sub_self]
  · exact hg₂c.add hψc
  · rw [paperFT_add' hg₂.continuous hg₂c hψ.continuous hψc]
    simp only [ψ]; rw [hc₁]
    have := paperFT_add' hg₁.continuous hg₁c hg₂.continuous hg₂c (I / 2)
    simp only [hsum] at this
    rw [show (fun u => f u) = f from rfl, hh] at this
    rw [add_comm]; exact this.symm
  · rw [paperFT_add' hg₂.continuous hg₂c hψ.continuous hψc]
    simp only [ψ]; rw [hc₂]
    have := paperFT_add' hg₁.continuous hg₁c hg₂.continuous hg₂c (-I / 2)
    simp only [hsum] at this
    rw [show (fun u => f u) = f from rfl, hm] at this
    rw [add_comm]; exact this.symm
  · funext u; simp only [Pi.add_apply]; rw [← hsum u]; ring
  · refine closure_minimal (fun u hu => ?_) isClosed_Icc
    by_contra hnot
    apply hu
    simp only
    by_cases hin : u ∈ Set.Icc (-(w / 2)) (w / 2)
    · exfalso; apply hnot; exact ⟨by linarith [hin.1], hin.2⟩
    · have hψ0 : ψ u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hin (hψs h))
      rw [hψ0, sub_zero]
      simp only [g₁]
      rcases not_and_or.mp hnot with h | h
      · have hfu : f u = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h (hfs hm).1)
        simp [hfu]
      · push Not at h
        have : χ u = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hw]; linarith)
        simp [this]
  · refine closure_minimal (fun u hu => ?_) isClosed_Icc
    by_contra hnot
    apply hu
    simp only
    by_cases hin : u ∈ Set.Icc (-(w / 2)) (w / 2)
    · exfalso; apply hnot; exact ⟨hin.1, by linarith [hin.2]⟩
    · have hψ0 : ψ u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hin (hψs h))
      rw [hψ0, add_zero]
      simp only [g₂]
      rcases not_and_or.mp hnot with h | h
      · push Not at h
        have : χ u = 0 := Real.smoothTransition.zero_of_nonpos (by
          apply div_nonpos_of_nonpos_of_nonneg _ hw.le; linarith)
        simp [this]
      · have hfu : f u = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h (hfs hm).2)
        simp [hfu]

#print axioms split_poleFree
#print axioms correctors

end
end N.Split
