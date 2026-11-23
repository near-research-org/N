import Climb8

/-! **126: a sharper second-order remainder for pole-free curves.** Without any restriction on the
frequency: ‖e^{ix} − 1 − ix‖ ≤ x²/2 for real x, and |e^s − 1 − s| ≤ (3/4) s² for |s| ≤ 1. So a
pole-free curve of reach L ≤ 2 has, at every real frequency r,
|F(r)| ≤ (L/2)² (r²/2 + (3/8)(1/2 + |r|)) ∫|f|. -/

namespace N.Climb

open Complex MeasureTheory Set Zeta23 N.Chain N.ShortReach N.Reflection

noncomputable section

lemma norm_cexp_I_taylor_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ‖cexp (I * x) - 1 - I * x‖ ≤ x ^ 2 / 2 := by
  set g : ℝ → ℂ := fun t => cexp (I * t) - 1 - I * t
  have hd : ∀ t : ℝ, HasDerivAt g (I * cexp (I * t) - I) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ)) I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul I
    have h2 := (h1.cexp)
    have := (h2.sub_const 1).sub h1
    convert this using 1; ring
  have hB : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
    intro t
    have := ((hasDerivAt_pow 2 t).div_const 2)
    convert this using 1; push_cast; ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := g) (a := 0) (b := x)
    (f' := fun t => I * cexp (I * t) - I)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt)
    (B := fun t => t ^ 2 / 2) (B' := fun t => t)
    (by simp [g]) hB
    (fun t ht => by
      have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)
      rw [show I * cexp (I * t) - I = I * (cexp (I * t) - 1) by ring, norm_mul, Complex.norm_I, one_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1] at h
      exact h)
  exact key ⟨hx, le_rfl⟩

/-- ‖e^{ix} − 1 − ix‖ ≤ x²/2 for every real x. -/
theorem norm_cexp_I_taylor (x : ℝ) : ‖cexp (I * x) - 1 - I * x‖ ≤ x ^ 2 / 2 := by
  rcases le_total 0 x with hx | hx
  · exact norm_cexp_I_taylor_nonneg hx
  · have h := norm_cexp_I_taylor_nonneg (x := -x) (by linarith)
    have e : cexp (I * ((-x : ℝ) : ℂ)) - 1 - I * ((-x : ℝ) : ℂ) =
        (starRingEnd ℂ) (cexp (I * x) - 1 - I * x) := by
      rw [map_sub, map_sub, ← Complex.exp_conj, map_mul, map_one, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring_nf
    rw [e, Complex.norm_conj] at h
    simpa using h

/-- |e^s − 1 − s| ≤ (3/4) s² for real |s| ≤ 1 (as a complex number). -/
lemma norm_cexp_real_taylor {s : ℝ} (hs : |s| ≤ 1) :
    ‖cexp (s : ℂ) - 1 - s‖ ≤ 3 / 4 * s ^ 2 := by
  have h := Complex.exp_bound (x := (s : ℂ)) (by simpa using hs) (n := 2) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  calc ‖cexp (s : ℂ) - 1 - s‖ = ‖cexp (s : ℂ) - (1 + s)‖ := by ring_nf
    _ ≤ |s| ^ 2 * (3 / 4) := by simpa [Complex.norm_real] using h
    _ = 3 / 4 * s ^ 2 := by rw [sq_abs]; ring

/-- **The sharp pole-free bound, at every frequency.** -/
theorem norm_paperFT_sharp {f : ℝ → ℂ} (hf : PoleFree f) {L : ℝ}
    (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) (hL : L / 2 ≤ 2) (r : ℝ) :
    ‖paperFT f r‖ ≤ (L / 2) ^ 2 * (r ^ 2 / 2 + 3 / 8 * (1 / 2 + |r|)) * ∫ u, ‖f u‖ := by
  obtain ⟨hC2, hcs, hp1, hp2⟩ := hf
  have hc : Continuous f := hC2.continuous
  have hfi : Integrable f := hc.integrable_of_hasCompactSupport hcs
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
  set A : ℂ := 1 / 2 + I * r with hA
  set B : ℂ := 1 / 2 - I * r with hB
  have key : paperFT f r = ∫ u : ℝ, f u * (cexp (I * r * u) - A * cexp ((1 / 2 : ℂ) * u)
      - B * cexp ((-(1 / 2) : ℂ) * u)) := by
    have hsplit : (fun u : ℝ => f u * (cexp (I * r * u) - A * cexp ((1 / 2 : ℂ) * u)
        - B * cexp ((-(1 / 2) : ℂ) * u))) = fun u => f u * cexp ((I * r) * u)
          - A * (f u * cexp ((1 / 2 : ℂ) * u)) - B * (f u * cexp ((-(1 / 2) : ℂ) * u)) := by
      funext u; ring
    rw [hsplit, integral_sub, integral_sub, integral_const_mul, integral_const_mul, h1, h2,
      paperFT_def]
    all_goals first
      | exact hint _
      | exact (hint _).const_mul _
      | exact (hint _).sub ((hint _).const_mul _)
      | simp
  have hAn : ‖A‖ ≤ 1 / 2 + |r| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hBn : ‖B‖ ≤ 1 / 2 + |r| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  rw [key, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hfi.norm.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : f u = 0
  · simp only [hu, zero_mul, norm_zero]
    have : 0 ≤ r ^ 2 / 2 + 3 / 8 * (1 / 2 + |r|) := by positivity
    positivity
  have hus : |u| ≤ L / 2 := abs_le.mpr (hfs (subset_tsupport f hu))
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hbr : cexp (I * r * u) - A * cexp ((1 / 2 : ℂ) * u) - B * cexp ((-(1 / 2) : ℂ) * u) =
      (cexp (I * ((r * u : ℝ) : ℂ)) - 1 - I * ((r * u : ℝ) : ℂ))
        - A * (cexp ((u / 2 : ℝ) : ℂ) - 1 - ((u / 2 : ℝ) : ℂ))
        - B * (cexp ((-(u / 2) : ℝ) : ℂ) - 1 - ((-(u / 2) : ℝ) : ℂ)) := by
    simp only [hA, hB]; push_cast; ring_nf
  have hu0 : 0 ≤ |u| := abs_nonneg u
  have e1 := norm_cexp_I_taylor (r * u)
  have e2 := norm_cexp_real_taylor (s := u / 2) (by rw [abs_div]; norm_num; linarith)
  have e3 := norm_cexp_real_taylor (s := -(u / 2)) (by rw [abs_neg, abs_div]; norm_num; linarith)
  rw [hbr]
  calc ‖(cexp (I * ((r * u : ℝ) : ℂ)) - 1 - I * ((r * u : ℝ) : ℂ))
        - A * (cexp ((u / 2 : ℝ) : ℂ) - 1 - ((u / 2 : ℝ) : ℂ))
        - B * (cexp ((-(u / 2) : ℝ) : ℂ) - 1 - ((-(u / 2) : ℝ) : ℂ))‖
      ≤ ‖cexp (I * ((r * u : ℝ) : ℂ)) - 1 - I * ((r * u : ℝ) : ℂ)‖
        + ‖A‖ * ‖cexp ((u / 2 : ℝ) : ℂ) - 1 - ((u / 2 : ℝ) : ℂ)‖
        + ‖B‖ * ‖cexp ((-(u / 2) : ℝ) : ℂ) - 1 - ((-(u / 2) : ℝ) : ℂ)‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul (B), add_le_add_iff_right]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ (r * u) ^ 2 / 2 + (1 / 2 + |r|) * (3 / 4 * (u / 2) ^ 2)
        + (1 / 2 + |r|) * (3 / 4 * (-(u / 2)) ^ 2) := by
        gcongr
    _ = |u| ^ 2 * (r ^ 2 / 2 + 3 / 8 * (1 / 2 + |r|)) := by
        rw [sq_abs]; ring
    _ ≤ (L / 2) ^ 2 * (r ^ 2 / 2 + 3 / 8 * (1 / 2 + |r|)) := by
        have : 0 ≤ r ^ 2 / 2 + 3 / 8 * (1 / 2 + |r|) := by positivity
        gcongr

#print axioms norm_paperFT_sharp

end
end N.Climb
