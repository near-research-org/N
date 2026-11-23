import Final

/-! **127: the dial — busts of size x^σ keep every zero at real part ≤ σ.** The same proof as `Final`,
with the exponent 1/2 replaced by any σ in [0, 1): if ψ(x) − x = O(x^θ) for every θ > σ, then ζ has no
zero with real part above σ. At σ = 1/2 this is `RH_of_law`. The bust exponent and the zeros' real
parts move together: the size of the booms and busts is where the zeros sit. -/

namespace N.BoomBust

open Complex Filter Topology MeasureTheory Asymptotics Set
open scoped Real

noncomputable section

/-- Booms and busts of size at most x^θ for every θ > σ. -/
def LawAbove (σ : ℝ) : Prop :=
  ∀ θ : ℝ, σ < θ → (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] (fun x => x ^ θ)

lemma law_of_lawAbove (h : LawAbove (1 / 2)) : Law := h

lemma E_bound' {σ : ℝ} (hσ : 0 ≤ σ) (hL : LawAbove σ) {θ : ℝ} (hθ : σ < θ) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ θ := by
  obtain ⟨C, hC⟩ := (hL θ hθ).bound
  obtain ⟨T, hT⟩ := eventually_atTop.mp hC
  set T' := max T 1
  set K := max C 0 + (Chebyshev.psi T' + T')
  have hψ0 : 0 ≤ Chebyshev.psi T' := Chebyshev.psi_nonneg _
  have hT'1 : 1 ≤ T' := le_max_right _ _
  refine ⟨K, by positivity, fun t ht => ?_⟩
  have h1 : 1 ≤ t ^ θ := Real.one_le_rpow ht (by linarith)
  unfold E
  by_cases htT : T ≤ t
  · have := hT t htT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ θ)] at this
    have : C * t ^ θ ≤ K * t ^ θ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have := le_max_left C 0; linarith
    linarith
  · push Not at htT
    have hψt : Chebyshev.psi t ≤ Chebyshev.psi T' := Chebyshev.psi_mono (by
      have := le_max_left T 1; linarith)
    have hψt0 : 0 ≤ Chebyshev.psi t := Chebyshev.psi_nonneg _
    have htT' : t ≤ T' := by have := le_max_left T 1; linarith
    have : |Chebyshev.psi t - t| ≤ Chebyshev.psi T' + T' := by
      rw [abs_le]; constructor <;> linarith
    have hK : Chebyshev.psi T' + T' ≤ K * 1 := by simp only [K]; have := le_max_right C 0; linarith
    calc |Chebyshev.psi t - t| ≤ K * 1 := this.trans hK
      _ ≤ K * t ^ θ := mul_le_mul_of_nonneg_left h1 (by positivity)


lemma integrable_E_cpow' {σ : ℝ} (hσ : 0 ≤ σ) (hL : LawAbove σ) {s : ℂ} (hs : σ < s.re) :
    IntegrableOn (fun t : ℝ => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  set θ := (σ + s.re) / 2
  have hθ : σ < θ := by simp only [θ]; linarith
  have hθs : θ < s.re := by simp only [θ]; linarith
  obtain ⟨C, hC0, hC⟩ := E_bound' hσ hL hθ
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (θ - s.re - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp measurable_E).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_trans one_pos ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [hre]
    calc |E t| * t ^ (-s.re - 1) ≤ C * t ^ θ * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hC t ht.le) (by positivity)
      _ = C * t ^ (θ - s.re - 1) := by
          rw [mul_assoc, ← Real.rpow_add ht0]; ring_nf



theorem M_differentiableAt' {σ : ℝ} (hσ : 0 ≤ σ) (hL : LawAbove σ) {s : ℂ} (hs : σ < s.re) : DifferentiableAt ℂ M s := by
  set θ := (σ + s.re) / 2
  have hθ : σ < θ := by simp only [θ]; linarith
  have hθs : θ < s.re := by simp only [θ]; linarith
  have hloc : LocallyIntegrableOn Fb (Ioi 0) := by
    have h1 : LocallyIntegrable (fun t : ℝ => Chebyshev.psi t) volume := Chebyshev.psi_mono.locallyIntegrable
    have h2 : LocallyIntegrable (fun t : ℝ => E t) volume := h1.sub continuous_id.locallyIntegrable
    have h3 : LocallyIntegrable (fun t : ℝ => (E t : ℂ)) volume := fun x => by
      obtain ⟨U, hU, hi⟩ := h2 x
      exact ⟨U, hU, hi.ofReal⟩
    exact (h3.indicator measurableSet_Ioi).locallyIntegrableOn _
  have htop : Fb =O[atTop] (fun t : ℝ => t ^ (-(-θ))) := by
    have hE : (fun t : ℝ => (E t : ℂ)) =O[atTop] (fun t : ℝ => t ^ θ) :=
      isBigO_ofReal_left.mpr (hL θ hθ : (fun x => E x) =O[atTop] _)
    simp only [neg_neg]
    refine hE.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [Fb, indicator_of_mem (show t ∈ Ioi (1 : ℝ) from ht)]
  have hbot : Fb =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    simp [Fb, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from fun h => by simp at h; linarith [ht.2])]
  have hm := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop (by simp; linarith) hbot (by simp)
  have : M = fun z => mellin Fb (-z) := funext M_eq_mellin
  rw [this]
  exact hm.comp s differentiableAt_id.neg



theorem zeroFree_of_identity' {σ : ℝ} {Φ : ℂ → ℂ} (hΦ : ∀ s : ℂ, σ < s.re → AnalyticAt ℂ Φ s)
    (hid : ∀ s : ℂ, σ < s.re → Zf s * Φ s + (s - 1) * deriv Zf s - Zf s = 0) :
    ∀ s : ℂ, σ < s.re → riemannZeta s ≠ 0 := by
  intro ρ hρ hz
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact riemannZeta_ne_zero_of_one_le_re (by simp) hz
  have hZρ : Zf ρ = 0 := by rw [Zf_eq hρ1, hz, mul_zero]
  have hZan : ∀ z, AnalyticAt ℂ Zf z := fun z => differentiable_Zf.analyticAt z
  -- Z is not identically zero near ρ
  have hne : ¬ (∀ᶠ z in 𝓝 ρ, Zf z = 0) := by
    intro hev
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := Zf) (U := Set.univ)
      (fun z _ => hZan z) isPreconnected_univ (Set.mem_univ ρ) hev (Set.mem_univ 2)
    exact Zf_two this
  obtain ⟨n, u, hu, hu0, hZeq⟩ := (hZan ρ).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  have hn : n ≠ 0 := by
    rintro rfl
    have := hZeq.self_of_nhds
    simp at this
    exact hu0 (this ▸ hZρ)
  -- derivative near ρ
  have huev : ∀ᶠ z in 𝓝 ρ, AnalyticAt ℂ u z := hu.eventually_analyticAt
  have hderiv : ∀ᶠ z in 𝓝 ρ, deriv Zf z =
      (n : ℂ) * (z - ρ) ^ (n - 1) * u z + (z - ρ) ^ n * deriv u z := by
    filter_upwards [hZeq.eventually_nhds, huev] with z hz hua
    have hEq : Zf =ᶠ[𝓝 z] fun w => (w - ρ) ^ n * u w := by
      filter_upwards [hz] with w hw; rw [hw, smul_eq_mul]
    rw [hEq.deriv_eq]
    have h1 : HasDerivAt (fun w : ℂ => (w - ρ) ^ n) ((n : ℂ) * (z - ρ) ^ (n - 1) * 1) z :=
      ((hasDerivAt_id z).sub_const ρ).pow n
    have h2 := h1.mul hua.differentiableAt.hasDerivAt
    rw [show (fun w => (w - ρ) ^ n * u w) = (fun w : ℂ => (w - ρ) ^ n) * u from rfl, h2.deriv]; ring
  -- the reduced identity q = 0 off ρ
  set q : ℂ → ℂ := fun z => (z - ρ) * u z * (Φ z - 1) + (z - 1) * ((n : ℂ) * u z + (z - ρ) * deriv u z)
  have hhalf : ∀ᶠ z in 𝓝 ρ, σ < z.re :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hρ
  have hq0 : ∀ᶠ z in 𝓝[≠] ρ, q z = 0 := by
    have hev : ∀ᶠ z in 𝓝 ρ, z ≠ ρ → q z = 0 := by
      filter_upwards [hZeq, hderiv, hhalf] with z hz hd hh
      intro hzρ
      have hidz := hid z hh
      rw [hz, hd, smul_eq_mul] at hidz
      have hpow : (z - ρ) ^ n = (z - ρ) ^ (n - 1) * (z - ρ) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
      rw [hpow] at hidz
      have hfac : (z - ρ) ^ (n - 1) * q z = 0 := by simp only [q]; linear_combination hidz
      exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hzρ))
    exact (eventually_nhdsWithin_iff.mpr (hev.mono fun z hz hz' => hz hz'))
  have hqc : ContinuousAt q ρ := by
    have h1 := hu.continuousAt
    have h2 := hu.deriv.continuousAt
    have h3 := (hΦ ρ hρ).continuousAt
    simp only [q]
    fun_prop
  have hlim : Tendsto q (𝓝[≠] ρ) (𝓝 0) := tendsto_const_nhds.congr' (hq0.mono fun z hz => hz.symm)
  have hqρ : q ρ = 0 := tendsto_nhds_unique (hqc.tendsto.mono_left nhdsWithin_le_nhds) hlim
  simp only [q, sub_self, zero_mul, zero_add, add_zero] at hqρ
  have : (ρ - 1) * ((n : ℂ) * u ρ) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hρ1) (mul_ne_zero (by exact_mod_cast hn) hu0)
  exact this hqρ




theorem LSeries_split' {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : LawAbove σ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = s / (s - 1) + s * M s := by
  -- partial sums are O(n)
  obtain ⟨C, hC0, hC⟩ := E_bound' hσ0 hL hσ1
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound (C + 1) (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
    have hsum : ∑ k ∈ Finset.Icc 1 n, ‖(ArithmeticFunction.vonMangoldt k : ℂ)‖ = Chebyshev.psi n := by
      have := sum_vonMangoldt_eq_psi (n : ℝ)
      rw [Nat.floor_natCast] at this
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact_mod_cast this
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb := hC n hn1
    rw [Real.rpow_one] at hb
    unfold E at hb
    rw [hsum, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg (Chebyshev.psi_nonneg _),
      abs_of_nonneg (by positivity)]
    linarith [(abs_le.mp hb).2]
  rw [LSeries_eq_mul_integral' _ zero_le_one (by linarith) (by simpa using hO)]
  congr 1
  -- split the integrand: ψ(t) = t + E(t)
  have hsplit : ∀ t ∈ Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
      (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) + (E t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (lt_trans one_pos ht).ne'
    rw [sum_vonMangoldt_eq_psi, show (Chebyshev.psi t : ℂ) = (t : ℂ) + (E t : ℂ) by simp [E], add_mul]
    congr 1
    rw [show -s = 1 + (-(s + 1)) by ring, cpow_add _ _ ht0, cpow_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit]
  have hi1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  rw [integral_add hi1 (integrable_E_cpow' hσ0 hL (by linarith)), integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  simp only [Complex.ofReal_one, one_cpow]
  unfold M
  field_simp
  ring


/-- The identity on Re s > 1, from the general law (via σ < 1 the ledger identity needs only θ = 1). -/


lemma identity_right' {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : LawAbove σ) {s : ℂ} (hs : 1 < s.re) :
    Zf s * Φ s + (s - 1) * deriv Zf s - Zf s = 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hL1 := LSeries_split' hσ0 hσ1 hL hs
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs] at hL1
  have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hd : deriv riemannZeta s = -(riemannZeta s * (s / (s - 1) + s * M s)) := by
    field_simp at hL1 ⊢; linear_combination -hL1
  rw [Zf_eq hs1, deriv_Zf hs1, hd, Φ]
  field_simp
  ring


/-- **The dial:** busts of size x^σ⁺ keep every zero at real part ≤ σ. -/
theorem zeroFree_of_lawAbove {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) (hL : LawAbove σ) :
    ∀ s : ℂ, σ < s.re → riemannZeta s ≠ 0 := by
  set H : Set ℂ := {s | σ < s.re}
  have hHo : IsOpen H := Complex.continuous_re.isOpen_preimage _ isOpen_Ioi
  have hΦ : ∀ s : ℂ, σ < s.re → AnalyticAt ℂ Φ s := by
    have hdiff : DifferentiableOn ℂ Φ H := fun s hs =>
      (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
        (M_differentiableAt' hσ0 hL hs))).differentiableWithinAt
    exact fun s hs => hdiff.analyticAt (hHo.mem_nhds hs)
  refine zeroFree_of_identity' hΦ ?_
  -- extend the identity from Re s > 1 to Re s > 1/2
  set A : ℂ → ℂ := fun s => Zf s * Φ s + (s - 1) * deriv Zf s - Zf s
  have hAan : AnalyticOnNhd ℂ A H := by
    intro s hs
    have hZ : AnalyticAt ℂ Zf s := differentiable_Zf.analyticAt s
    have hZ' : AnalyticAt ℂ (deriv Zf) s := hZ.deriv
    exact ((hZ.mul (hΦ s hs)).add ((analyticAt_id.sub analyticAt_const).mul hZ')).sub hZ
  have hconv : Convex ℝ H := convex_halfSpace_re_gt σ
  have hev : A =ᶠ[𝓝 2] 0 := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage (Set.Ioi 1) isOpen_Ioi).mem_nhds
      (show (2 : ℂ) ∈ Complex.re ⁻¹' Set.Ioi 1 by simp)] with s hs
    exact identity_right' hσ0 hσ1 hL hs
  intro s hs
  exact hAan.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconv.isPreconnected
    (show (2 : ℂ) ∈ H by simp [H]; linarith) hev hs


#print axioms zeroFree_of_lawAbove

end
end N.BoomBust
