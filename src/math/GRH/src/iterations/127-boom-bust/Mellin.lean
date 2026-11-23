import NoZero

/-! **127, pieces 1 and 2: the births' ledger as a Mellin transform.** Write ψ(t) = t + E(t), the trend
plus the booms and busts. For Re s > 1, Σ Λ(n) n^{−s} = s/(s − 1) + s·M(s) with
M(s) = ∫_1^∞ E(t) t^{−s−1} dt. Under the boom-and-bust law (E(t) = O(t^θ) for every θ > 1/2), M is
analytic on Re s > 1/2. -/

namespace N.BoomBust

open Complex Filter Topology MeasureTheory Asymptotics Set
open scoped Real

noncomputable section

/-- **Pedro's boom-and-bust law:** the births follow the trend x, with booms and busts of size at most
x^θ for every θ > 1/2. -/
def Law : Prop := ∀ θ : ℝ, 1 / 2 < θ → (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] (fun x => x ^ θ)

/-- The booms and busts around the trend. -/
def E (t : ℝ) : ℝ := Chebyshev.psi t - t

lemma measurable_E : Measurable E := Chebyshev.psi_mono.measurable.sub measurable_id

/-- The law as a bound for all t ≥ 1. -/
lemma E_bound (hL : Law) {θ : ℝ} (hθ : 1 / 2 < θ) : ∃ C, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → |E t| ≤ C * t ^ θ := by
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

lemma integrable_E_cpow (hL : Law) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  set θ := (1 / 2 + s.re) / 2
  have hθ : 1 / 2 < θ := by simp only [θ]; linarith
  have hθs : θ < s.re := by simp only [θ]; linarith
  obtain ⟨C, hC0, hC⟩ := E_bound hL hθ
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

#print axioms integrable_E_cpow

/-- The booms-and-busts transform. -/
def M (s : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), (E t : ℂ) * (t : ℂ) ^ (-(s + 1))

lemma sum_vonMangoldt_eq_psi (x : ℝ) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) = (Chebyshev.psi x : ℂ) := by
  rw [Chebyshev.psi_eq_sum_Icc, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  · push_cast
    simp only [ArithmeticFunction.map_zero, Complex.ofReal_zero, zero_add]
    rfl
  
/-- **Piece 1: the births' ledger.** For Re s > 1, Σ Λ(n) n^{−s} = s/(s − 1) + s·M(s). -/
theorem LSeries_split (hL : Law) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s = s / (s - 1) + s * M s := by
  -- partial sums are O(n)
  obtain ⟨C, hC0, hC⟩ := E_bound hL (show (1 : ℝ) / 2 < 1 by norm_num)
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
  rw [integral_add hi1 (integrable_E_cpow hL (by linarith)), integral_Ioi_cpow_of_lt (by simp; linarith) one_pos]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by intro h; apply hs1; linear_combination -h
  simp only [Complex.ofReal_one, one_cpow]
  unfold M
  field_simp
  ring

#print axioms LSeries_split

/-- The booms and busts after time 1, as a function on the half-line. -/
def Fb (t : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t => (E t : ℂ)) t

lemma M_eq_mellin (s : ℂ) : M s = mellin Fb (-s) := by
  unfold M mellin Fb
  have : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • (Ioi (1 : ℝ)).indicator (fun t => (E t : ℂ)) t =
      (Ioi (1 : ℝ)).indicator (fun t => (E t : ℂ) * (t : ℂ) ^ (-(s + 1))) t := by
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simp only [indicator_of_mem ht, smul_eq_mul]; rw [show -s - 1 = -(s + 1) by ring]; ring
    · simp [indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

/-- **Piece 2: under the law, the booms-and-busts transform is analytic on Re s > 1/2.** -/
theorem M_differentiableAt (hL : Law) {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ M s := by
  set θ := (1 / 2 + s.re) / 2
  have hθ : 1 / 2 < θ := by simp only [θ]; linarith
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

#print axioms M_differentiableAt

end
end N.BoomBust
