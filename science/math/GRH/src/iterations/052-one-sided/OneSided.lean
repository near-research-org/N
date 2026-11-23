import MellinWalk
import Reflect

/-! **One side is enough.** If the direction walk never rises above C·N^(1/2+ε), RH holds.

Landau: the gap f(x) = C·x^a − L(⌊x⌋) is non-negative, so its Mellin transform keeps
converging until its first *real* singularity. Its transform is
  F(s) = C/(s − a) − ζ(2s)/(s·ζ(s)),
whose only real singularity right of 1/2 is the pole at a: ◆-alternation
(`riemannZeta_real_ne_zero`) clears the real axis. So F is holomorphic on Re s > a,
and a zero of ζ there would be a pole of F. Here Landau's lemma and holomorphy of
the Mellin transform are hypotheses; Codex's 052/codex-landau supplies them. -/

open ArithmeticFunction Complex MeasureTheory Set Filter Topology NoPriors

/-- Landau's lemma, as a hypothesis (supplied by codex-landau). -/
def LandauLemma : Prop :=
  ∀ (f : ℝ → ℝ), (∀ x, 1 ≤ x → 0 ≤ f x) → Measurable f →
    ∀ {σc : ℝ}, (∀ σ : ℝ, σc < σ → IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Ioi 1)) →
    ∀ (G : ℂ → ℂ) {r : ℝ}, 0 < r →
      DifferentiableOn ℂ G (Metric.ball (σc : ℂ) r ∪ {s | σc < s.re}) →
      (∀ s : ℂ, σc < s.re → G s = ∫ x in Ioi 1, (f x : ℂ) * (x : ℂ) ^ (-s - 1)) →
      ∃ σ' < σc, ∀ σ : ℝ, σ' < σ → IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Ioi 1)

/-- Holomorphy in the half-plane of convergence, as a hypothesis (codex-landau). -/
def MellinHolomorphy : Prop :=
  ∀ (f : ℝ → ℝ), Measurable f → ∀ {σ₀ : ℝ},
    (∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Ioi 1)) →
    DifferentiableOn ℂ (fun s : ℂ => ∫ x in Ioi 1, (f x : ℂ) * (x : ℂ) ^ (-s - 1)) {s | σ₀ < s.re}

/-- The one-sided walk hypothesis: the walk never rises above C·N^(1/2+ε). -/
def OneSidedWalkBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → (L N : ℝ) ≤ C * (N : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem zetaReg_ne_zero_real {σ : ℝ} (hσ : 0 < σ) : zetaReg σ ≠ 0 := by
  by_cases h1 : (σ : ℂ) = 1
  · rw [h1]; simp [zetaReg]
  · simp only [zetaReg, Function.update_of_ne h1]
    refine mul_ne_zero (sub_ne_zero.mpr h1) ?_
    rcases lt_or_gt_of_ne (fun h : σ = 1 => h1 (by rw [h]; simp)) with hl | hg
    · exact riemannZeta_real_ne_zero σ hσ hl
    · exact riemannZeta_ne_zero_of_one_lt_re (by simpa using hg)

theorem gap_nonneg {C₀ a : ℝ} (ha : 0 < a)
    (hb : ∀ N : ℕ, 1 ≤ N → (L N : ℝ) ≤ C₀ * (N : ℝ) ^ a) :
    ∀ x, 1 ≤ x → 0 ≤ walkGap (max C₀ 0) a x := by
  intro x hx
  have hN : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h1 := hb _ hN
  have h2 : C₀ * (⌊x⌋₊ : ℝ) ^ a ≤ max C₀ 0 * x ^ a :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hfl ha.le) (le_max_right _ _))
  simp only [walkGap]; linarith

theorem gap_measurable (C a : ℝ) : Measurable (walkGap C a) :=
  (measurable_const.mul (measurable_id.pow_const a)).sub measurable_walk

theorem gap_integrable {C a σ : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (ha1 : a < 1) (hσ : 1 < σ) :
    IntegrableOn (fun x => walkGap C a x * x ^ (-σ - 1)) (Ioi 1) := by
  have hdom : IntegrableOn (fun x : ℝ => C * x ^ (a - σ - 1) + x ^ (-σ)) (Ioi 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C).add
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos)
  refine hdom.mono' (((gap_measurable C a).mul (measurable_id.pow_const _)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
  have hL : |(L ⌊x⌋₊ : ℝ)| ≤ x := (abs_L_le _).trans (Nat.floor_le hx0.le)
  have hp : 0 < x ^ (-σ - 1) := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  have hgap : |walkGap C a x| ≤ C * x ^ a + x := by
    simp only [walkGap]
    have : 0 ≤ C * x ^ a := by positivity
    rw [abs_le]; constructor <;> [linarith [(abs_le.mp hL).2]; linarith [(abs_le.mp hL).1]]
  calc |walkGap C a x| * x ^ (-σ - 1) ≤ (C * x ^ a + x) * x ^ (-σ - 1) :=
        mul_le_mul_of_nonneg_right hgap hp.le
    _ = C * x ^ (a - σ - 1) + x ^ (-σ) := by
        rw [add_mul, mul_assoc, ← Real.rpow_add hx0,
          show x * x ^ (-σ - 1) = x ^ (1 : ℝ) * x ^ (-σ - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hx0]
        ring_nf

theorem one_sided_implies_RH (hL : LandauLemma) (hM : MellinHolomorphy)
    (h : OneSidedWalkBound) : RiemannHypothesis := by
  refine rh_of_no_zeros_right (fun ρ hρ hρ1 hz => ?_)
  -- the exponent a, strictly between 1/2 and Re ρ, below 1
  set a : ℝ := (1 / 2 + min ρ.re 1) / 2 with ha_def
  have hmin1 : min ρ.re 1 ≤ ρ.re := min_le_left _ _
  have hmin2 : min ρ.re 1 ≤ 1 := min_le_right _ _
  have hmin3 : 1 / 2 < min ρ.re 1 := lt_min hρ (by norm_num)
  have ha : 1 / 2 < a := by simp only [a]; linarith
  have haρ : a < ρ.re := by simp only [a]; linarith
  have ha1 : a < 1 := by simp only [a]; linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨C₀, hC₀⟩ := h (a - 1 / 2) (by linarith)
  have hb : ∀ N : ℕ, 1 ≤ N → (L N : ℝ) ≤ C₀ * (N : ℝ) ^ a := fun N hN => by
    simpa [show (1 : ℝ) / 2 + (a - 1 / 2) = a by ring] using hC₀ N hN
  set C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  set f := walkGap C a
  have hf0 := gap_nonneg ha0 hb
  have hfm := gap_measurable C a
  set F : ℂ → ℂ := fun s => ∫ x in Ioi 1, (f x : ℂ) * (x : ℂ) ^ (-s - 1)
  set K : ℂ → ℂ := fun s => C * s * zetaReg s / (s - a) - (s - 1) * riemannZeta (2 * s)
  have hK : DifferentiableOn ℂ K {s | a < s.re} := by
    intro s hs
    have hs' : a < s.re := hs
    have hsa : s - a ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have h2s : 2 * s ≠ 1 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.sub ?_ ?_
    · exact (((differentiableAt_const _).mul differentiableAt_id).mul
        ((zetaReg_differentiable s (mem_univ _)).differentiableAt univ_mem)).div
        (differentiableAt_id.sub_const _) hsa
    · exact (differentiableAt_id.sub_const 1).mul
        ((differentiableAt_riemannZeta h2s).comp s ((differentiableAt_const _).mul differentiableAt_id))
  -- on Re s > 1 the Mellin transform is the explicit function
  have hexplicit : ∀ w : ℂ, 1 < w.re → w * zetaReg w * F w = K w := by
    intro w hw
    have hw1 : w ≠ 1 := by rintro rfl; simp at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; linarith
    have hwa : w - a ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0; simp at this; linarith
    have hFw : F w = C / (w - a) - LSeries (fun n => (liouville n : ℂ)) w / w :=
      gap_mellin hw (by linarith)
    have hprod := LSeries_liouville_mul_zeta hw
    simp only [K, zetaReg, Function.update_of_ne hw1, hFw]
    field_simp
    rw [show w * 2 = 2 * w by ring]
    linear_combination (-(w - a)) * hprod
  -- identity theorem on any half-plane Re s > σ₀ ≥ a where F is holomorphic
  have hident : ∀ σ₀ : ℝ, a ≤ σ₀ → DifferentiableOn ℂ F {s | σ₀ < s.re} →
      ∀ s : ℂ, σ₀ < s.re → s * zetaReg s * F s = K s := by
    intro σ₀ hσ₀ hF s hs
    set H : Set ℂ := {s | σ₀ < s.re}
    have hHo : IsOpen H := isOpen_lt continuous_const continuous_re
    have hΦ : AnalyticOnNhd ℂ (fun s => s * zetaReg s * F s - K s) H := by
      refine DifferentiableOn.analyticOnNhd ?_ hHo
      exact ((differentiableOn_id.mul (zetaReg_differentiable.mono (subset_univ _))).mul hF).sub
        (hK.mono fun t ht => lt_of_le_of_lt hσ₀ ht)
    set z₀ : ℂ := ((max σ₀ 1 + 1 : ℝ) : ℂ)
    have hz₀ : z₀ ∈ H := by simp only [H, z₀, mem_setOf_eq, ofReal_re]; linarith [le_max_left σ₀ 1]
    have hev : (fun s => s * zetaReg s * F s - K s) =ᶠ[𝓝 z₀] 0 := by
      have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const continuous_re
      filter_upwards [hopen.mem_nhds (by simp only [z₀, mem_setOf_eq, ofReal_re]; linarith [le_max_right σ₀ 1])]
        with w hw
      simp [hexplicit w hw]
    have := hΦ.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt σ₀).isPreconnected hz₀ hev hs
    simpa [sub_eq_zero] using this
  -- the convergence set
  set T : Set ℝ := {τ | ∀ σ : ℝ, τ < σ → IntegrableOn (fun x => f x * x ^ (-σ - 1)) (Ioi 1)}
  have h1T : (1 : ℝ) ∈ T := fun σ hσ => gap_integrable hC ha0 ha1 hσ
  have haT : a ∈ T := by
    by_contra haT
    have hlow : ∀ τ ∈ T, a ≤ τ := by
      intro τ hτ
      by_contra hlt; push_neg at hlt
      exact haT (fun σ hσ => hτ σ (lt_trans hlt hσ))
    have hbdd : BddBelow T := ⟨a, hlow⟩
    set σc := sInf T
    have hσcT : σc ∈ T := by
      intro σ hσ
      obtain ⟨τ, hτT, hτσ⟩ := exists_lt_of_csInf_lt ⟨1, h1T⟩ hσ
      exact hτT σ hτσ
    have haσc : a ≤ σc := le_csInf ⟨1, h1T⟩ hlow
    have haσc' : a < σc := lt_of_le_of_ne haσc (fun he => haT (he ▸ hσcT))
    have hFc := hM f hfm hσcT
    have hidc := hident σc haσc hFc
    -- a ball around σc where zetaReg does not vanish
    have hcont : ContinuousAt zetaReg (σc : ℂ) :=
      ((zetaReg_differentiable _ (mem_univ _)).differentiableAt univ_mem).continuousAt
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp
      (hcont.eventually_ne (zetaReg_ne_zero_real (by linarith)))
    set r := min r₀ (σc - a)
    have hr : 0 < r := lt_min hr₀ (by linarith)
    have hballre : ∀ s ∈ Metric.ball (σc : ℂ) r, a < s.re := by
      intro s hs
      have hs' : dist s (σc : ℂ) < r := hs
      rw [dist_eq_norm] at hs'
      have hd : ‖s - σc‖ < σc - a := lt_of_lt_of_le hs' (min_le_right _ _)
      have := (abs_re_le_norm (s - σc)).trans_lt hd
      simp at this; linarith [(abs_lt.mp this).1]
    have hballz : ∀ s ∈ Metric.ball (σc : ℂ) r, zetaReg s ≠ 0 := fun s hs =>
      hball (lt_of_lt_of_le hs (min_le_left _ _))
    have hball0 : ∀ s ∈ Metric.ball (σc : ℂ) r, s ≠ 0 := fun s hs h0 => by
      have := hballre s hs; rw [h0] at this; simp at this; linarith
    set G : ℂ → ℂ := fun s => if σc < s.re then F s else K s / (s * zetaReg s)
    have hGball : ∀ s ∈ Metric.ball (σc : ℂ) r, G s = K s / (s * zetaReg s) := by
      intro s hs
      simp only [G]
      split_ifs with hre
      · rw [eq_div_iff (mul_ne_zero (hball0 s hs) (hballz s hs)), ← hidc s hre]; ring
      · rfl
    have hGdiff : DifferentiableOn ℂ G (Metric.ball (σc : ℂ) r ∪ {s | σc < s.re}) := by
      intro s hs
      refine DifferentiableAt.differentiableWithinAt ?_
      rcases hs with hb | hh
      · have hev : G =ᶠ[𝓝 s] fun t => K t / (t * zetaReg t) :=
          Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hb) hGball
        refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
        refine (hK.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds
          (hballre s hb))).div (differentiableAt_id.mul
          ((zetaReg_differentiable s (mem_univ _)).differentiableAt univ_mem))
          (mul_ne_zero (hball0 s hb) (hballz s hb))
      · have hopen : IsOpen {t : ℂ | σc < t.re} := isOpen_lt continuous_const continuous_re
        have hev : G =ᶠ[𝓝 s] F :=
          Filter.eventually_of_mem (hopen.mem_nhds hh) fun t ht => if_pos ht
        exact (hFc.differentiableAt (hopen.mem_nhds hh)).congr_of_eventuallyEq hev
    have hGF : ∀ s : ℂ, σc < s.re → G s = F s := fun s hs => if_pos hs
    obtain ⟨σ', hσ', hint'⟩ := hL f hf0 hfm hσcT G hr hGdiff hGF
    have := csInf_le hbdd (show σ' ∈ T from hint')
    linarith
  -- F is holomorphic on Re s > a; evaluate at the zero ρ
  have hida := hident a le_rfl (hM f hfm haT) ρ haρ
  have hzr : zetaReg ρ = 0 := by simp [zetaReg, Function.update_of_ne hρ1, hz]
  simp only [K, hzr, mul_zero, zero_mul, zero_div, zero_sub] at hida
  have h2ρ : riemannZeta (2 * ρ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  have hρ1' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  exact h2ρ (by
    have := hida.symm
    rw [neg_eq_zero, mul_eq_zero] at this
    exact this.resolve_left hρ1')

#print axioms zetaReg_ne_zero_real
#print axioms one_sided_implies_RH
