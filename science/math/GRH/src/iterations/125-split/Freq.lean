import Mirror

/-! **125: the births in frequency.** For a C² test k supported within [−L, L], every birth past e^L is
unread, and by Fourier inversion the read births are a frequency weight:
Σ_n Λ(n)/√n (k(log n) + k(−log n)) = (1/2π) ∫ K(r) B(r) dr, B(r) = Σ_{n<N} 2Λ(n)/√n cos(r log n). -/

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory Finset
open scoped ComplexConjugate FourierTransform

noncomputable section

/-- The births' frequency weight, reading every n < N. -/
def Bw (N : ℕ) (r : ℝ) : ℝ :=
  ∑ n ∈ range N, (ArithmeticFunction.vonMangoldt n / Real.sqrt n) * (2 * Real.cos (r * Real.log n))

lemma two_cos_eq (x : ℝ) : cexp (-I * x) + cexp (I * x) = ((2 * Real.cos x : ℝ) : ℂ) := by
  rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
    show I * (x : ℂ) = (x : ℂ) * I by ring, Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring

/-- **The births as a frequency weight.** -/
theorem births_freq {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {L : ℝ}
    (hks : tsupport k ⊆ Set.Icc (-L) L) (N : ℕ) (hN : L < Real.log N) :
    ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * (Bw N r : ℂ) := by
  have hc := hk.continuous
  have hki : Integrable k := hc.integrable_of_hasCompactSupport hkc
  have hF : Integrable (𝓕 k) := EF.integrable_fourier_of_contDiff_two hk hkc
  have hK : Integrable (fun r : ℝ => paperFT k r) := EF.integrable_paperFT_ofReal hF
  have hzero : ∀ x : ℝ, L < |x| → k x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => by
      have := abs_le.mpr (Set.mem_Icc.mp (hks h)); linarith)
  -- only n < N are read
  rw [tsum_eq_sum (s := range N)]
  swap
  · intro n hn
    rw [mem_range, not_lt] at hn
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hlogN : Real.log N ≤ Real.log n := by
        rcases Nat.eq_zero_or_pos N with hN0 | hNpos
        · subst hN0; simp; exact Real.log_nonneg (by exact_mod_cast hpos)
        · exact Real.log_le_log (by exact_mod_cast hNpos) (by exact_mod_cast hn)
      have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hpos)
      rw [hzero _ (by rw [abs_of_nonneg hl]; linarith), hzero _ (by rw [abs_neg, abs_of_nonneg hl]; linarith)]
      simp
  -- each read birth by inversion
  have hinv : ∀ x : ℝ, k x + k (-x) = (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * ((2 * Real.cos (r * x) : ℝ) : ℂ) := by
    intro x
    rw [EF.paper_inversion hc hki hF x, EF.paper_inversion hc hki hF (-x), ← mul_add, ← integral_add]
    · congr 1; congr 1; funext r
      rw [← two_cos_eq (r * x), mul_add]; push_cast; ring_nf
    · exact hK.mul_bdd (c := 1) ((show Continuous (fun r : ℝ => cexp (-I * r * x)) by fun_prop).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun r => by
          rw [show -I * (r : ℂ) * x = ((-(r * x)) : ℝ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    · exact hK.mul_bdd (c := 1) ((show Continuous (fun r : ℝ => cexp (-I * r * ((-x : ℝ) : ℂ))) by fun_prop).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun r => by
          rw [show -I * (r : ℂ) * ((-x : ℝ) : ℂ) = ((r * x) : ℝ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  simp_rw [hinv]
  have hint : ∀ n ∈ range N, Integrable (fun r : ℝ =>
      ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (paperFT k r * ((2 * Real.cos (r * Real.log n) : ℝ) : ℂ))) := by
    intro n _
    refine (hK.mul_bdd (c := 2) ((show Continuous (fun r : ℝ => ((2 * Real.cos (r * Real.log n) : ℝ) : ℂ)) by
      fun_prop).aestronglyMeasurable) (Filter.Eventually.of_forall fun r => ?_)).const_mul _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
    have := Real.abs_cos_le_one (r * Real.log n); nlinarith
  calc ∑ n ∈ range N, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
        ((1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * ((2 * Real.cos (r * Real.log n) : ℝ) : ℂ))
      = (1 / (2 * Real.pi) : ℂ) * ∑ n ∈ range N, ∫ r : ℝ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (paperFT k r * ((2 * Real.cos (r * Real.log n) : ℝ) : ℂ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_
        rw [integral_const_mul]; ring
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, ∑ n ∈ range N, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
          (paperFT k r * ((2 * Real.cos (r * Real.log n) : ℝ) : ℂ)) := by
        rw [integral_finset_sum _ hint]
    _ = _ := by
        congr 2; funext r; unfold Bw; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring

#print axioms births_freq

end
end N.Split

namespace N.Split

open Complex Zeta23 N.Chain N.Reflection MeasureTheory Finset
open scoped ComplexConjugate FourierTransform

noncomputable section

/-- **Weil's pairing in frequency.** For pole-free f, g within [−h, h] and every birth n < N read
(2h < log N): W(f, g) = (1/2π) ∫ F conj G · slowing − (1/2π) ∫ F conj G · B. -/
theorem W_freq {f g : ℝ → ℂ} (hf : PoleFree f) (hg : PoleFree g) {h : ℝ}
    (hfs : tsupport f ⊆ Set.Icc (-h) h) (hgs : tsupport g ⊆ Set.Icc (-h) h) (N : ℕ) (hN : 2 * h < Real.log N) :
    zetaZeroConfig.W f g =
      (1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT f r * conj (paperFT g r) * (EF.gammaBracket r : ℂ)) -
      (1 / (2 * Real.pi) : ℂ) * (∫ r : ℝ, paperFT f r * conj (paperFT g r) * (Bw N r : ℂ)) := by
  have hk : ContDiff ℝ 2 (pairWithMirror f g) := by
    rw [pairWithMirror_eq]; exact EF.weilTest_contDiff hf.1 hg.1.continuous hf.2.1
  have hkc : HasCompactSupport (pairWithMirror f g) := EF.weilTest_hasCompactSupport hf.2.1 hg.2.1
  have hks : tsupport (pairWithMirror f g) ⊆ Set.Icc (-(2 * h)) (2 * h) :=
    (tsupport_pair_subset hfs hgs).trans (Set.Icc_subset_Icc (le_of_eq (by ring)) (le_of_eq (by ring)))
  have hFT : ∀ r : ℝ, paperFT (pairWithMirror f g) r = paperFT f r * conj (paperFT g r) := by
    intro r
    rw [pairWithMirror_eq, EF.paperFT_weilTest hf.1.continuous hg.1.continuous hf.2.1 hg.2.1,
      Complex.conj_ofReal]
  rw [cross_eq_weight hf hg, universeWeight_eq]
  have h0 : paperFT (pairWithMirror f g) (I / 2) + paperFT (pairWithMirror f g) (-I / 2) = 0 :=
    homeMirror_cross_zero hf hg
  rw [h0, births_freq hk hkc hks N hN]
  simp only [hFT]
  ring

lemma int_ofReal (φ : ℝ → ℝ) : (∫ r : ℝ, ((φ r : ℝ) : ℂ)) = ((∫ r : ℝ, φ r : ℝ) : ℂ) := integral_complex_ofReal

/-- **The step in frequency.** For a pole-free curve g within [−h, h] and its mirror θg, with G its
transform: W(g, g) = (1/2π) ∫ |G|² (slowing − B), and the reflection pairing
X(g) = (1/π) Re ∫ G² (slowing − B) (each written as two integrals). -/
theorem reflection_freq {g : ℝ → ℂ} (hg : PoleFree g) {h : ℝ} (hgs : tsupport g ⊆ Set.Icc (-h) h)
    (N : ℕ) (hN : 2 * h < Real.log N) :
    Wr g g = (1 / (2 * Real.pi)) * ((∫ r : ℝ, ‖paperFT g r‖ ^ 2 * EF.gammaBracket r) -
        (∫ r : ℝ, ‖paperFT g r‖ ^ 2 * Bw N r)) ∧
    X g = (1 / Real.pi) * ((∫ r : ℝ, paperFT g r ^ 2 * (EF.gammaBracket r : ℂ)).re -
        (∫ r : ℝ, paperFT g r ^ 2 * (Bw N r : ℂ)).re) := by
  have hm := mirror_poleFree hg
  have hms : tsupport (mirror g) ⊆ Set.Icc (-h) h :=
    (tsupport_mirror_subset hgs).trans (Set.Icc_subset_Icc (le_of_eq (by ring)) (le_of_eq (by ring)))
  have hmFT : ∀ r : ℝ, paperFT (mirror g) r = conj (paperFT g r) := by
    intro r; rw [show mirror g = EF.tilde g from rfl, EF.paperFT_tilde, Complex.conj_ofReal]
  constructor
  · unfold Wr
    rw [W_freq hg hg hgs hgs N hN]
    have e : ∀ φ : ℝ → ℝ, (∫ r : ℝ, paperFT g r * conj (paperFT g r) * ((φ r : ℝ) : ℂ)) =
        ((∫ r : ℝ, ‖paperFT g r‖ ^ 2 * φ r : ℝ) : ℂ) := by
      intro φ; rw [← int_ofReal]; congr 1; funext r
      rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_pow]
    rw [e, e]
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    ring
  · unfold X Wr
    rw [W_freq hg hm hgs hms N hN, W_freq hm hg hms hgs N hN]
    simp only [hmFT, Complex.conj_conj]
    have e1 : ∀ φ : ℝ → ℝ, (∫ r : ℝ, conj (paperFT g r) * conj (paperFT g r) * ((φ r : ℝ) : ℂ)) =
        conj (∫ r : ℝ, paperFT g r ^ 2 * ((φ r : ℝ) : ℂ)) := by
      intro φ; rw [← integral_conj]; congr 1; funext r
      rw [map_mul, map_pow, Complex.conj_ofReal]; ring
    have e2 : ∀ φ : ℝ → ℝ, (∫ r : ℝ, paperFT g r * paperFT g r * ((φ r : ℝ) : ℂ)) =
        (∫ r : ℝ, paperFT g r ^ 2 * ((φ r : ℝ) : ℂ)) := by
      intro φ; congr 1; funext r; ring
    rw [e1, e1, e2, e2]
    set A := ∫ r : ℝ, paperFT g r ^ 2 * ((EF.gammaBracket r : ℝ) : ℂ)
    set B := ∫ r : ℝ, paperFT g r ^ 2 * ((Bw N r : ℝ) : ℂ)
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring]
    simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.conj_re]
    have : (0 : ℝ) < Real.pi := Real.pi_pos
    field_simp
    ring

#print axioms reflection_freq

/-- **The recursive step, in frequency.** With every birth n < N read (L + δ < log N):
positivity at reach L + δ holds iff every pole-free curve g in the left window satisfies
|Re ∫ G² (slowing − B)| ≤ ∫ |G|² (slowing − B), each side written as two integrals. -/
theorem posAt_iff_freq {L δ : ℝ} (hδ : 0 < δ) (hδL : δ < L) (N : ℕ) (hN : L + δ < Real.log N) :
    PosAt (L + δ) ↔ ∀ g : ℝ → ℂ, PoleFree g → tsupport g ⊆ Set.Icc (-((L + δ) / 2)) ((L - δ) / 2) →
      |(∫ r : ℝ, paperFT g r ^ 2 * (EF.gammaBracket r : ℂ)).re - (∫ r : ℝ, paperFT g r ^ 2 * (Bw N r : ℂ)).re| ≤
        (∫ r : ℝ, ‖paperFT g r‖ ^ 2 * EF.gammaBracket r) - (∫ r : ℝ, ‖paperFT g r‖ ^ 2 * Bw N r) := by
  rw [posAt_iff_reflection hδ hδL]
  have hπ : 0 < Real.pi := Real.pi_pos
  refine forall_congr' fun g => imp_congr_right fun hg => imp_congr_right fun hgs => ?_
  have hgs' : tsupport g ⊆ Set.Icc (-((L + δ) / 2)) ((L + δ) / 2) :=
    hgs.trans (Set.Icc_subset_Icc le_rfl (by linarith))
  obtain ⟨hW, hX⟩ := reflection_freq hg hgs' N (by linarith)
  rw [hW, hX, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.pi)]
  constructor
  · intro h
    have : 1 / Real.pi * |(∫ r : ℝ, paperFT g r ^ 2 * (EF.gammaBracket r : ℂ)).re -
        (∫ r : ℝ, paperFT g r ^ 2 * (Bw N r : ℂ)).re| ≤
        1 / Real.pi * ((∫ r : ℝ, ‖paperFT g r‖ ^ 2 * EF.gammaBracket r) - (∫ r : ℝ, ‖paperFT g r‖ ^ 2 * Bw N r)) := by
      convert h using 1; field_simp
    exact le_of_mul_le_mul_left this (by positivity)
  · intro h
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    convert this using 1; field_simp

#print axioms posAt_iff_freq

end
end N.Split
