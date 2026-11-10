import SlowC

/-! **126: the optimal frequency-by-frequency bound for pole-free curves.**

A pole-free curve f is orthogonal to e^{u/2} and e^{−u/2}, hence to cosh(u/2) and sinh(u/2). So for
any real p, q, F(r) = ∫ f(u) (e^{iru} − p cosh(u/2) − i q sinh(u/2)) du, and by Cauchy–Schwarz on the
support [−h, h], |F(r)|² ≤ ∫|f|² · ∫_{−h}^{h} ((cos ru − p cosh(u/2))² + (sin ru − q sinh(u/2))²) du.
That integral is 2h − 2pP + p²C − 2qQ + q²S with
  P(r) = 2(r sin(rh) cosh(h/2) + ½ cos(rh) sinh(h/2))/(r² + ¼),
  Q(r) = 2(½ sin(rh) cosh(h/2) − r cos(rh) sinh(h/2))/(r² + ¼),
  C = h + sinh h,  S = sinh h − h.
This file proves the first half: the Cauchy–Schwarz bound with the kernel. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain

noncomputable section

/-- The pole-free kernel at frequency r with corrections p, q. -/
def kern (r p q : ℝ) (u : ℝ) : ℂ :=
  cexp (I * r * u) - (p : ℂ) * (Real.cosh (u / 2) : ℂ) - I * (q : ℂ) * (Real.sinh (u / 2) : ℂ)

lemma continuous_kern (r p q : ℝ) : Continuous (kern r p q) := by
  unfold kern
  have h1 : Continuous fun u : ℝ => ((Real.cosh (u / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_id.div_const 2))
  have h2 : Continuous fun u : ℝ => ((Real.sinh (u / 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_sinh.comp (continuous_id.div_const 2))
  fun_prop

lemma norm_kern_sq (r p q u : ℝ) :
    ‖kern r p q u‖ ^ 2 = (Real.cos (r * u) - p * Real.cosh (u / 2)) ^ 2 +
      (Real.sin (r * u) - q * Real.sinh (u / 2)) ^ 2 := by
  have e : kern r p q u = ((Real.cos (r * u) - p * Real.cosh (u / 2) : ℝ) : ℂ) +
      ((Real.sin (r * u) - q * Real.sinh (u / 2) : ℝ) : ℂ) * I := by
    unfold kern
    rw [show I * (r : ℂ) * u = ((r * u : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- **Pole-free curves only see the kernel.** -/
theorem paperFT_eq_kern {f : ℝ → ℂ} (hf : PoleFree f) (r p q : ℝ) :
    paperFT f r = ∫ u : ℝ, f u * kern r p q u := by
  obtain ⟨hC2, hcs, hp1, hp2⟩ := hf
  have hc : Continuous f := hC2.continuous
  have hint : ∀ c : ℂ, Integrable (fun u : ℝ => f u * cexp (c * u)) := fun c =>
    (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have h1 : ∫ u : ℝ, f u * cexp ((-(1 / 2) : ℂ) * u) = 0 := by
    rw [← hp1, paperFT_def]
    congr 1 with u
    congr 2
    rw [show I * (I / 2) = I * I / 2 by ring, I_mul_I]
    ring
  have h2 : ∫ u : ℝ, f u * cexp ((1 / 2 : ℂ) * u) = 0 := by
    rw [← hp2, paperFT_def]
    congr 1 with u
    congr 2
    rw [show I * (-I / 2) = -(I * I) / 2 by ring, I_mul_I]
    ring
  have hch : ∀ u : ℝ, ((Real.cosh (u / 2) : ℝ) : ℂ) =
      (cexp ((1 / 2 : ℂ) * u) + cexp ((-(1 / 2) : ℂ) * u)) / 2 := by
    intro u
    rw [Complex.ofReal_cosh, Complex.cosh]
    congr 2 <;> push_cast <;> ring_nf
  have hsh : ∀ u : ℝ, ((Real.sinh (u / 2) : ℝ) : ℂ) =
      (cexp ((1 / 2 : ℂ) * u) - cexp ((-(1 / 2) : ℂ) * u)) / 2 := by
    intro u
    rw [Complex.ofReal_sinh, Complex.sinh]
    congr 2 <;> push_cast <;> ring_nf
  have hsplit : (fun u : ℝ => f u * kern r p q u) = fun u =>
      f u * cexp ((I * r) * u)
        - ((p : ℂ) / 2 + I * (q : ℂ) / 2) * (f u * cexp ((1 / 2 : ℂ) * u))
        - ((p : ℂ) / 2 - I * (q : ℂ) / 2) * (f u * cexp ((-(1 / 2) : ℂ) * u)) := by
    funext u; unfold kern; rw [hch, hsh]; ring_nf
  rw [hsplit, integral_sub, integral_sub, integral_const_mul, integral_const_mul, h1, h2, paperFT_def]
  · simp
  all_goals first
    | exact hint _
    | exact (hint _).const_mul _
    | exact (hint _).sub ((hint _).const_mul _)

/-- **Cauchy–Schwarz on the support with the kernel.** -/
theorem norm_paperFT_sq_le_kern {f : ℝ → ℂ} (hf : PoleFree f) {h : ℝ} (hh : 0 < h)
    (hfs : tsupport f ⊆ Icc (-h) h) (r p q : ℝ) :
    ‖paperFT f r‖ ^ 2 ≤ (∫ u, ‖f u‖ ^ 2) * ∫ u in Icc (-h) h, ‖kern r p q u‖ ^ 2 := by
  have hc : Continuous f := hf.1.continuous
  have hk := continuous_kern r p q
  set S := Icc (-h) h
  have hoff : ∀ u, u ∉ S → f u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport (fun h' => hu (hfs h'))
  set g : ℝ → ℝ := S.indicator (fun u => ‖kern r p q u‖)
  have hfg : ∀ u, ‖f u‖ * ‖kern r p q u‖ = ‖f u‖ * g u := by
    intro u
    by_cases hu : u ∈ S
    · simp [g, indicator_of_mem hu]
    · simp [g, indicator_of_notMem hu, hoff u hu]
  have hfi2 : Integrable (fun u => ‖f u‖ ^ 2) := by
    have : (fun u => ‖f u‖ ^ 2) = S.indicator (fun u => ‖f u‖ ^ 2) := by
      funext u; by_cases hu : u ∈ S
      · simp [hu]
      · simp [hu, hoff u hu]
    rw [this]; exact ((hc.norm.pow 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hgi : Integrable g := (hk.norm.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hg2i : Integrable (fun u => g u ^ 2) := by
    have : (fun u => g u ^ 2) = S.indicator (fun u => ‖kern r p q u‖ ^ 2) := by
      funext u; by_cases hu : u ∈ S <;> simp [g, hu]
    rw [this]; exact ((hk.norm.pow 2).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hfgi : Integrable (fun u => ‖f u‖ * g u) := by
    have hb : ∀ u, ‖f u‖ * g u = S.indicator (fun u => ‖f u‖ * ‖kern r p q u‖) u := by
      intro u; by_cases hu : u ∈ S <;> simp [g, hu]
    simp_rw [hb]
    exact ((hc.norm.mul hk.norm).integrableOn_Icc).integrable_indicator measurableSet_Icc
  set b := ∫ u, ‖f u‖ ^ 2
  set J := ∫ u, ‖f u‖ * g u
  set K := ∫ u, g u ^ 2
  have hK : K = ∫ u in S, ‖kern r p q u‖ ^ 2 := by
    have : (fun u => g u ^ 2) = S.indicator (fun u => ‖kern r p q u‖ ^ 2) := by
      funext u; by_cases hu : u ∈ S <;> simp [g, hu]
    simp only [K]; rw [this, integral_indicator measurableSet_Icc]
  -- |F| ≤ J
  have hF : ‖paperFT f r‖ ≤ J := by
    rw [paperFT_eq_kern hf r p q]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [J]
    congr 1; funext u; rw [norm_mul, hfg]
  have hJ0 : 0 ≤ J := integral_nonneg fun u => mul_nonneg (norm_nonneg _)
    (indicator_nonneg (fun _ _ => norm_nonneg _) _)
  -- J² ≤ b K by the discriminant
  have hq : ∀ s : ℝ, 0 ≤ b * (s * s) + (-2 * J) * s + K := by
    intro s
    have h0 : 0 ≤ ∫ u, (s * ‖f u‖ - g u) ^ 2 := integral_nonneg fun u => sq_nonneg _
    have hexp : (fun u => (s * ‖f u‖ - g u) ^ 2) =
        fun u => s ^ 2 * ‖f u‖ ^ 2 - 2 * s * (‖f u‖ * g u) + g u ^ 2 := by funext u; ring
    have i1 : Integrable (fun u => s ^ 2 * ‖f u‖ ^ 2) := hfi2.const_mul _
    have i2 : Integrable (fun u => 2 * s * (‖f u‖ * g u)) := hfgi.const_mul _
    have i12 : Integrable (fun u => s ^ 2 * ‖f u‖ ^ 2 - 2 * s * (‖f u‖ * g u)) := i1.sub i2
    rw [hexp, integral_add i12 hg2i, integral_sub i1 i2, integral_const_mul, integral_const_mul] at h0
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hJ2 : J ^ 2 ≤ b * K := by nlinarith
  rw [← hK]
  calc ‖paperFT f r‖ ^ 2 ≤ J ^ 2 := by gcongr
    _ ≤ b * K := hJ2

#print axioms norm_paperFT_sq_le_kern

end
end N.Climb
