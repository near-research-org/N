import Trig

/-! **126: helpers for the band assembly.** Moving the frequency inside a band (`kint_shift`),
the mirror symmetry of the kernel integral (`kint_neg`), a product lower bound (`prod_lower`), and
certified cosh, sinh at h = 69/200 (`hyp_cert`). -/

namespace N.Climb

open Complex MeasureTheory Set

noncomputable section

/-- The kernel energy over the support. -/
def Kint (h r p q : ℝ) : ℝ := ∫ u in Icc (-h) h, ‖kern r p q u‖ ^ 2

lemma kint_closed (r p q : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Kint h r p q = 2 * h + p ^ 2 * (h + Real.sinh h) + q ^ 2 * (Real.sinh h - h) -
      4 / (r ^ 2 + 1 / 4) * ((p * r + q / 2) * (Real.sin (r * h) * Real.cosh (h / 2)) +
        (p / 2 - q * r) * (Real.cos (r * h) * Real.sinh (h / 2))) := by
  unfold Kint; rw [kern_integral _ _ _ hh]; unfold Pk Qk
  have : r ^ 2 + 1 / 4 ≠ 0 := by positivity
  field_simp; ring

/-- The mirror: the kernel energy at −r with −q equals that at r with q. -/
lemma kint_neg (h r p q : ℝ) : Kint h (-r) p (-q) = Kint h r p q := by
  unfold Kint
  refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
  rw [norm_kern_sq, norm_kern_sq]
  simp only [neg_mul, Real.cos_neg, Real.sin_neg]
  ring

/-- **Moving the frequency inside a band.** -/
lemma kint_shift {h : ℝ} (hh : 0 ≤ h) (r ρ p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Kint h r p q ≤ (1 + ε) * Kint h ρ p q + (1 + 1 / ε) * (r - ρ) ^ 2 * (2 * h ^ 3 / 3) := by
  unfold Kint
  have hk := continuous_kern
  have hpt : ∀ u ∈ Icc (-h) h, ‖kern r p q u‖ ^ 2 ≤
      (1 + ε) * ‖kern ρ p q u‖ ^ 2 + (1 + 1 / ε) * ((r - ρ) ^ 2 * u ^ 2) := by
    intro u _
    have hd : kern r p q u = kern ρ p q u + (cexp (I * r * u) - cexp (I * ρ * u)) := by
      unfold kern; ring
    have hdn : ‖cexp (I * r * u) - cexp (I * ρ * u)‖ ≤ |r - ρ| * |u| := by
      have e : cexp (I * r * u) - cexp (I * ρ * u) = cexp (I * ρ * u) * (cexp (I * (((r - ρ) * u : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
      rw [e, norm_mul, show I * (ρ : ℂ) * u = ((ρ * u : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (r - ρ) * u)
      rw [Real.norm_eq_abs, abs_mul] at this
      exact this
    rw [hd]
    set a := kern ρ p q u
    set d := cexp (I * r * u) - cexp (I * ρ * u)
    have h1 : ‖a + d‖ ^ 2 ≤ (‖a‖ + ‖d‖) ^ 2 := by gcongr; exact norm_add_le _ _
    have h2 : (‖a‖ + ‖d‖) ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + 1 / ε) * ‖d‖ ^ 2 := by
      have : 2 * ‖a‖ * ‖d‖ ≤ ε * ‖a‖ ^ 2 + ‖d‖ ^ 2 / ε := by
        have := sq_nonneg (ε * ‖a‖ - ‖d‖)
        rw [div_eq_mul_inv]
        have hεi : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
        nlinarith [inv_pos.mpr hε]
      have : (1 + 1 / ε) * ‖d‖ ^ 2 = ‖d‖ ^ 2 + ‖d‖ ^ 2 / ε := by ring
      nlinarith
    have h3 : ‖d‖ ^ 2 ≤ (r - ρ) ^ 2 * u ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hdn 2
      rw [mul_pow, sq_abs, sq_abs] at this; exact this
    have h4 : 0 ≤ 1 + 1 / ε := by positivity
    nlinarith
  have hi1 : IntegrableOn (fun u => ‖kern r p q u‖ ^ 2) (Icc (-h) h) := ((hk r p q).norm.pow 2).integrableOn_Icc
  have hi2 : IntegrableOn (fun u => (1 + ε) * ‖kern ρ p q u‖ ^ 2 + (1 + 1 / ε) * ((r - ρ) ^ 2 * u ^ 2))
      (Icc (-h) h) := (Continuous.integrableOn_Icc (by have := hk ρ p q; fun_prop))
  refine (setIntegral_mono_on hi1 hi2 measurableSet_Icc hpt).trans (le_of_eq ?_)
  have j1 : IntegrableOn (fun u => (1 + ε) * ‖kern ρ p q u‖ ^ 2) (Icc (-h) h) :=
    Continuous.integrableOn_Icc (by have := hk ρ p q; fun_prop)
  have j2 : IntegrableOn (fun u : ℝ => (1 + 1 / ε) * ((r - ρ) ^ 2 * u ^ 2)) (Icc (-h) h) :=
    Continuous.integrableOn_Icc (by fun_prop)
  rw [integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul]
  have hu2 : ∫ u in Icc (-h) h, u ^ 2 = 2 * h ^ 3 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow]
    ring
  rw [hu2]; ring

/-- Lower bound for a product from intervals. -/
lemma prod_lower {x y x0 y0 ex ey : ℝ} (hx : |x - x0| ≤ ex) (hy : |y - y0| ≤ ey) :
    x0 * y0 - (|x0| * ey + |y0| * ex + ex * ey) ≤ x * y := by
  have e : x * y - x0 * y0 = x0 * (y - y0) + y0 * (x - x0) + (x - x0) * (y - y0) := by ring
  have h1 : |x0 * (y - y0)| ≤ |x0| * ey := by rw [abs_mul]; gcongr
  have h2 : |y0 * (x - x0)| ≤ |y0| * ex := by rw [abs_mul]; gcongr
  have h3 : |(x - x0) * (y - y0)| ≤ ex * ey := by rw [abs_mul]; gcongr; exact (abs_nonneg _).trans hx
  have := abs_le.mp h1; have := abs_le.mp h2; have := abs_le.mp h3
  linarith

def Ch8 (x : ℝ) : ℝ := 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720
def Sh8 (x : ℝ) : ℝ := x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040

lemma exp8 {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040)|
      ≤ |x| ^ 8 * (9 / 322560) := by
  have h := Real.exp_bound hx (n := 8) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h ⊢
  convert h using 2 <;> ring

/-- **Certified cosh and sinh** for |x| ≤ 1. -/
theorem hyp_cert {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - Ch8 x| ≤ |x| ^ 8 * (9 / 322560) ∧ |Real.sinh x - Sh8 x| ≤ |x| ^ 8 * (9 / 322560) := by
  have h1 := exp8 hx
  have h2 := exp8 (x := -x) (by rwa [abs_neg])
  rw [abs_neg] at h2
  rw [Real.cosh_eq, Real.sinh_eq]
  unfold Ch8 Sh8
  have a1 := abs_le.mp h1; have a2 := abs_le.mp h2
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [abs_nonneg x]

#print axioms kint_shift
#print axioms hyp_cert

end
end N.Climb
