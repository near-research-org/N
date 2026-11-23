import Tail

/-! **126: the first birth only couples the two edges.** For a curve f within [−h, h] and a distance
0 ≤ x ≤ 2h, the pairing k(x) = ∫ f(t) conj f(t − x) dt only sees f on the right edge [x − h, h] and on the
left edge [−h, h − x], and |k(x)|² ≤ ∫_{right edge} |f|² · ∫_{left edge} |f|². At reach 2h = log 2 + w,
the first birth reads k(log 2), so it only couples the two edges, each of width w. -/

namespace N.Climb

open Complex MeasureTheory Set N.Reflection
open scoped ComplexConjugate

noncomputable section

/-- Cauchy–Schwarz on an interval. -/
theorem cs_Icc {φ ψ : ℝ → ℂ} (hφ : Continuous φ) (hψ : Continuous ψ) (a b : ℝ) :
    ‖∫ t in Icc a b, φ t * ψ t‖ ^ 2 ≤ (∫ t in Icc a b, ‖φ t‖ ^ 2) * ∫ t in Icc a b, ‖ψ t‖ ^ 2 := by
  set B := ∫ t in Icc a b, ‖φ t‖ ^ 2
  set J := ∫ t in Icc a b, ‖φ t‖ * ‖ψ t‖
  set K := ∫ t in Icc a b, ‖ψ t‖ ^ 2
  have i1 : IntegrableOn (fun t => ‖φ t‖ ^ 2) (Icc a b) := (hφ.norm.pow 2).integrableOn_Icc
  have i2 : IntegrableOn (fun t => ‖φ t‖ * ‖ψ t‖) (Icc a b) := (hφ.norm.mul hψ.norm).integrableOn_Icc
  have i3 : IntegrableOn (fun t => ‖ψ t‖ ^ 2) (Icc a b) := (hψ.norm.pow 2).integrableOn_Icc
  have hF : ‖∫ t in Icc a b, φ t * ψ t‖ ≤ J := by
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [J]; congr 1; funext t; rw [norm_mul]
  have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Icc fun t _ => by positivity
  have hq : ∀ s : ℝ, 0 ≤ B * (s * s) + (-2 * J) * s + K := by
    intro s
    have h0 : 0 ≤ ∫ t in Icc a b, (s * ‖φ t‖ - ‖ψ t‖) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun t _ => sq_nonneg _
    have hexp : (fun t => (s * ‖φ t‖ - ‖ψ t‖) ^ 2) =
        fun t => s ^ 2 * ‖φ t‖ ^ 2 - 2 * s * (‖φ t‖ * ‖ψ t‖) + ‖ψ t‖ ^ 2 := by funext t; ring
    have j1 : IntegrableOn (fun t => s ^ 2 * ‖φ t‖ ^ 2) (Icc a b) := i1.const_mul _
    have j2 : IntegrableOn (fun t => 2 * s * (‖φ t‖ * ‖ψ t‖)) (Icc a b) := i2.const_mul _
    have j12 : IntegrableOn (fun t => s ^ 2 * ‖φ t‖ ^ 2 - 2 * s * (‖φ t‖ * ‖ψ t‖)) (Icc a b) := j1.sub j2
    rw [hexp, integral_add j12 i3, integral_sub j1 j2, integral_const_mul, integral_const_mul] at h0
    nlinarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  calc ‖∫ t in Icc a b, φ t * ψ t‖ ^ 2 ≤ J ^ 2 := by gcongr
    _ ≤ B * K := by nlinarith

/-- **The pairing at distance x only couples the two edges.** -/
theorem pair_edges {f : ℝ → ℂ} (hc : Continuous f) {h x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * h)
    (hfs : tsupport f ⊆ Icc (-h) h) :
    ‖pairWithMirror f f x‖ ^ 2 ≤
      (∫ t in Icc (x - h) h, ‖f t‖ ^ 2) * ∫ t in Icc (-h) (h - x), ‖f t‖ ^ 2 := by
  have hoff : ∀ u, u ∉ Icc (-h) h → f u = 0 := fun u hu =>
    image_eq_zero_of_notMem_tsupport (fun h' => hu (hfs h'))
  have hk : pairWithMirror f f x = ∫ t in Icc (x - h) h, f t * conj (f (t - x)) := by
    simp only [pairWithMirror, convolution_def, ContinuousLinearMap.mul_apply', mirror]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · congr 1; funext t; rw [show -(x - t) = t - x by ring]
    · intro t ht
      simp only [mem_Icc, not_and_or, not_le] at ht
      rcases ht with ht | ht
      · have : f (t - x) = 0 := hoff _ (by simp only [mem_Icc, not_and_or, not_le]; left; linarith)
        simp [this]
      · simp [hoff t (by simp only [mem_Icc, not_and_or, not_le]; right; exact ht)]
  rw [hk]
  have hψ : Continuous (fun t : ℝ => conj (f (t - x))) :=
    Complex.continuous_conj.comp (hc.comp (continuous_id.sub continuous_const))
  have hcs := cs_Icc hc hψ (x - h) h
  refine hcs.trans (le_of_eq ?_)
  congr 1
  simp only [Complex.norm_conj]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right (fun t => ‖f t‖ ^ 2)]
  ring_nf

#print axioms pair_edges

end
end N.Climb
