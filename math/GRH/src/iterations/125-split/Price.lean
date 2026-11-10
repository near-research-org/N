import Freq
import ShortReach

/-! **125: prices beyond the horizon (economics).** Prices are Lagrange multipliers: shadow prices that
certify an optimum, and a price can be changed for free by anything the market cannot trade. Here the
market is the curves within reach 2h. Adding to the weight the transform Ψ of anything ψ that vanishes
on [−2h, 2h] changes no curve's energy (`free_beyond`): information beyond the horizon is free. So if
some such Ψ makes slowing − births + Re Ψ non-negative everywhere (a positive price), positivity holds at
reach 2h (`posAt_of_price`). The negative band is cancelled by a price set beyond the horizon. -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory
open scoped ComplexConjugate FourierTransform

noncomputable section

/-- **Information beyond the horizon is free.** -/
theorem free_beyond {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) {h : ℝ}
    (hfs : tsupport f ⊆ Set.Icc (-h) h) (hgs : tsupport g ⊆ Set.Icc (-h) h)
    {ψ : ℝ → ℂ} (hψc : Continuous ψ) (hψi : Integrable ψ) (hψ0 : ∀ x, |x| ≤ 2 * h → ψ x = 0) :
    ∫ r : ℝ, paperFT f r * conj (paperFT g r) * paperFT ψ r = 0 := by
  set k := pairWithMirror f g
  have hk : ContDiff ℝ 2 k := by rw [show k = EF.weilTest f g from rfl]; exact EF.weilTest_contDiff hf hg.continuous hfc
  have hkc : HasCompactSupport k := EF.weilTest_hasCompactSupport hfc hgc
  have hks : tsupport k ⊆ Set.Icc (-(2 * h)) (2 * h) :=
    (tsupport_pair_subset hfs hgs).trans (Set.Icc_subset_Icc (le_of_eq (by ring)) (le_of_eq (by ring)))
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hF : Integrable (𝓕 k) := EF.integrable_fourier_of_contDiff_two hk hkc
  have hK : Integrable (fun r : ℝ => paperFT k r) := EF.integrable_paperFT_ofReal hF
  have hFT : ∀ r : ℝ, paperFT f r * conj (paperFT g r) = paperFT k r := by
    intro r
    rw [show k = EF.weilTest f g from rfl, EF.paperFT_weilTest hf.continuous hg.continuous hfc hgc,
      Complex.conj_ofReal]
  simp_rw [hFT]
  -- Fubini
  have hprod : Integrable (fun p : ℝ × ℝ => paperFT k (p.1 : ℂ) * (ψ p.2 * cexp (I * (p.1 : ℂ) * p.2)))
      (volume.prod volume) := by
    refine (hK.mul_prod hψi).mono ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (hK.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul ((show Continuous (fun p : ℝ × ℝ => ψ p.2 * cexp (I * (p.1 : ℂ) * p.2)) by
        have := hψc; fun_prop).aestronglyMeasurable)
    · rw [norm_mul, norm_mul, norm_mul, show I * (p.1 : ℂ) * p.2 = ((p.1 * p.2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have e1 : (fun r : ℝ => paperFT k (r : ℂ) * paperFT ψ (r : ℂ)) =
      fun r : ℝ => ∫ x : ℝ, paperFT k (r : ℂ) * (ψ x * cexp (I * (r : ℂ) * x)) := by
    funext r
    rw [show paperFT ψ (r : ℂ) = ∫ x : ℝ, ψ x * cexp (I * (r : ℂ) * x) by rw [paperFT_def],
      ← integral_const_mul]
  rw [e1, integral_integral_swap hprod]
  have e2 : ∀ x : ℝ, ∫ r : ℝ, paperFT k (r : ℂ) * (ψ x * cexp (I * (r : ℂ) * x)) =
      ψ x * ((2 * Real.pi : ℂ) * k (-x)) := by
    intro x
    rw [EF.paper_inversion hk.continuous hki hF (-x)]
    rw [← integral_const_mul, ← integral_const_mul]
    have hπ : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
    rw [← integral_const_mul]
    congr 1; funext r
    field_simp
    push_cast; ring_nf
  simp_rw [e2]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : |x| ≤ 2 * h
  · simp [hψ0 x hx]
  · have : k (-x) = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hx (by
      have := Set.mem_Icc.mp (hks hm); rw [abs_le]; constructor <;> linarith [this.1, this.2]))
    simp [this]

#print axioms free_beyond

/-- A positive price at reach 2h: some ψ vanishing on [−2h, 2h] (set beyond the horizon) whose
transform makes slowing − births + Re Ψ non-negative at every frequency. -/
def PriceAt (h : ℝ) (N : ℕ) : Prop :=
  ∃ ψ : ℝ → ℂ, Continuous ψ ∧ Integrable ψ ∧ (∀ x, |x| ≤ 2 * h → ψ x = 0) ∧
    ∀ r : ℝ, 0 ≤ EF.gammaBracket r - Bw N r + (paperFT ψ r).re

lemma continuous_Bw (N : ℕ) : Continuous (Bw N) := by
  unfold Bw; exact continuous_finset_sum _ fun n _ => by fun_prop

lemma abs_Bw_le (N : ℕ) (r : ℝ) :
    |Bw N r| ≤ ∑ n ∈ Finset.range N, |ArithmeticFunction.vonMangoldt n / Real.sqrt n| * 2 := by
  unfold Bw
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [abs_mul, abs_mul, abs_two]
  have := Real.abs_cos_le_one (r * Real.log n)
  have h0 := abs_nonneg (ArithmeticFunction.vonMangoldt n / Real.sqrt n)
  nlinarith

/-- **A positive price beyond the horizon certifies positivity.** (The integrability of
|F|²·slowing for pole-free curves is taken as a hypothesis, as in the explicit formula's source.) -/
theorem posAt_of_price {h : ℝ} (hh : 0 < h) (N : ℕ) (hN : 2 * h < Real.log N)
    (hint : ∀ f : ℝ → ℂ, PoleFree f → Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2 * EF.gammaBracket r))
    (hP : PriceAt h N) : PosAt (2 * h) := by
  obtain ⟨ψ, hψc, hψi, hψ0, hpos⟩ := hP
  rw [posAt_iff_W]
  intro f hf hfs
  have hfs' : tsupport f ⊆ Set.Icc (-h) h := by
    refine hfs.trans (Set.Icc_subset_Icc (le_of_eq ?_) (le_of_eq ?_)) <;> ring
  obtain ⟨hW, -⟩ := reflection_freq hf hfs' N hN
  have h0 := free_beyond hf.1 hf.1 hf.2.1 hf.2.1 hfs' hfs' hψc hψi hψ0
  have hF2 : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2) :=
    _root_.N.ShortReach.integrable_sq_paperFT (EF.integrable_fourier_of_contDiff_two hf.1 hf.2.1)
  have hΨb : ∀ r : ℝ, ‖paperFT ψ r‖ ≤ ∫ u, ‖ψ u‖ := fun r => _root_.N.ShortReach.norm_paperFT_real_le ψ r
  have hΨc : Continuous (fun r : ℝ => paperFT ψ r) := by
    have : (fun r : ℝ => paperFT ψ r) = fun r : ℝ => ∫ x : ℝ, ψ x * cexp (I * (r : ℂ) * x) := by
      funext r; rw [paperFT_def]
    rw [this]
    exact continuous_of_dominated (fun r => (hψc.mul (by fun_prop)).aestronglyMeasurable)
      (fun r => Filter.Eventually.of_forall fun x => by
        rw [norm_mul, show I * (r : ℂ) * x = ((r * x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]) hψi.norm
      (Filter.Eventually.of_forall fun x => by fun_prop)
  have iA := hint f hf
  have iB : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2 * Bw N r) :=
    hF2.mul_bdd (continuous_Bw N).aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact abs_Bw_le N r)
  have iC : Integrable (fun r : ℝ => ‖paperFT f r‖ ^ 2 * (paperFT ψ r).re) :=
    hF2.mul_bdd ((Complex.continuous_re.comp hΨc).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hΨb r))
  have hC0 : ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * (paperFT ψ r).re = 0 := by
    have e : ∀ r : ℝ, paperFT f r * conj (paperFT f r) * paperFT ψ r =
        ((‖paperFT f r‖ ^ 2 : ℝ) : ℂ) * paperFT ψ r := by
      intro r; rw [Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [e] at h0
    have iC' : Integrable (fun r : ℝ => ((‖paperFT f r‖ ^ 2 : ℝ) : ℂ) * paperFT ψ r) :=
      (hF2.ofReal).mul_bdd hΨc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => hΨb r)
    have := congrArg Complex.re h0
    have h2 := integral_re iC'
    simp only [RCLike.re_to_complex] at h2
    rw [Complex.zero_re, ← h2] at this
    simpa only [Complex.re_ofReal_mul] using this
  rw [hW]
  have hsum : (∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r) - (∫ r : ℝ, ‖paperFT f r‖ ^ 2 * Bw N r) =
      ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * (EF.gammaBracket r - Bw N r + (paperFT ψ r).re) := by
    have e3 : (∫ r : ℝ, ‖paperFT f r‖ ^ 2 * (EF.gammaBracket r - Bw N r + (paperFT ψ r).re)) =
        ∫ r : ℝ, ((‖paperFT f r‖ ^ 2 * EF.gammaBracket r - ‖paperFT f r‖ ^ 2 * Bw N r) +
          ‖paperFT f r‖ ^ 2 * (paperFT ψ r).re) :=
      integral_congr_ae (Filter.Eventually.of_forall fun r => by simp only; ring)
    have E1 : (∫ r : ℝ, ((‖paperFT f r‖ ^ 2 * EF.gammaBracket r - ‖paperFT f r‖ ^ 2 * Bw N r) +
          ‖paperFT f r‖ ^ 2 * (paperFT ψ r).re)) =
        (∫ r : ℝ, (‖paperFT f r‖ ^ 2 * EF.gammaBracket r - ‖paperFT f r‖ ^ 2 * Bw N r)) +
          ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * (paperFT ψ r).re := integral_add (iA.sub iB) iC
    have E2 : (∫ r : ℝ, (‖paperFT f r‖ ^ 2 * EF.gammaBracket r - ‖paperFT f r‖ ^ 2 * Bw N r)) =
        (∫ r : ℝ, ‖paperFT f r‖ ^ 2 * EF.gammaBracket r) - ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * Bw N r :=
      integral_sub iA iB
    rw [e3, E1, E2, hC0, add_zero]
  rw [hsum]
  have : 0 ≤ ∫ r : ℝ, ‖paperFT f r‖ ^ 2 * (EF.gammaBracket r - Bw N r + (paperFT ψ r).re) :=
    integral_nonneg fun r => mul_nonneg (by positivity) (hpos r)
  have hπ : 0 < 1 / (2 * Real.pi) := by positivity
  positivity

#print axioms posAt_of_price

end
end N.Split
