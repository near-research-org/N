import BoomReflect

/-! **127, pieces 3 and 5: an entire Z and the contradiction at a zero.** Z(s) = (s − 1)ζ(s) extends
to an entire function. If Z(s)Φ(s) + (s − 1)Z'(s) − Z(s) = 0 on the half-plane Re s > 1/2 for some Φ
analytic there, then ζ has no zero there: at a zero ρ of order n ≥ 1, dividing by (s − ρ)^{n−1} and
letting s → ρ leaves (ρ − 1)·n·u(ρ) = 0 with u(ρ) ≠ 0 and ρ ≠ 1. -/

namespace N.BoomBust

open Complex Filter Topology
open scoped Real

noncomputable section

/-- (s − 1)ζ(s), written so that it is visibly entire. -/
def Zf (s : ℂ) : ℂ :=
  ((s - 1) * (s * completedRiemannZeta₀ s - 1) + s) * (Gamma (s / 2 + 1))⁻¹ / (2 * (π : ℂ) ^ (-s / 2))

lemma differentiable_Zf : Differentiable ℂ Zf := by
  have hG : Differentiable ℂ (fun s : ℂ => (Gamma (s / 2 + 1))⁻¹) := by
    have := Complex.differentiable_one_div_Gamma.comp (show Differentiable ℂ (fun s : ℂ => s / 2 + 1) by fun_prop)
    simpa [Function.comp_def, one_div] using this
  have hpi : Differentiable ℂ (fun s : ℂ => (π : ℂ) ^ (-s / 2)) := fun s =>
    (differentiableAt_id.neg.div_const 2).const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hpi0 : ∀ s : ℂ, 2 * (π : ℂ) ^ (-s / 2) ≠ 0 := fun s =>
    mul_ne_zero two_ne_zero (by rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero))
  intro s
  unfold Zf
  exact (((((differentiableAt_id.sub_const 1).mul ((differentiableAt_id.mul
    (differentiable_completedZeta₀ s)).sub_const 1)).add differentiableAt_id).mul (hG s)).div
    ((hpi s).const_mul 2) (hpi0 s))

lemma Zf_eq {s : ℂ} (hs : s ≠ 1) : Zf s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_mul_completedRiemannZeta₀, Zf]
  have h1 : (1 - s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have e : (s - 1) * (s * completedRiemannZeta₀ s - 1 - s / (1 - s)) =
      (s - 1) * (s * completedRiemannZeta₀ s - 1) + s := by
    field_simp; ring
  rw [mul_div_assoc', e, div_mul_eq_div_div_swap]
  simp only [div_eq_mul_inv, mul_inv]
  ring

lemma Zf_two : Zf 2 ≠ 0 := by
  rw [Zf_eq (by norm_num)]
  exact mul_ne_zero (by norm_num) (riemannZeta_ne_zero_of_one_lt_re (by norm_num))

/-- **No zero in the half-plane, given the identity.** -/
theorem zeroFree_of_identity {Φ : ℂ → ℂ} (hΦ : ∀ s : ℂ, 1 / 2 < s.re → AnalyticAt ℂ Φ s)
    (hid : ∀ s : ℂ, 1 / 2 < s.re → Zf s * Φ s + (s - 1) * deriv Zf s - Zf s = 0) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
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
  have hhalf : ∀ᶠ z in 𝓝 ρ, 1 / 2 < z.re :=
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

#print axioms zeroFree_of_identity

end
end N.BoomBust
