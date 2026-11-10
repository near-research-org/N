import PiSeeThrough

/-! **Riemann–Roch on the line (step 5, first classical step).**

An Arakelov divisor of degree d on the line (Spec ℤ with its ruler) has
h⁰(D) = log Θ(e^(−2d)), Θ the see-through generating function of 057 (van der Geer–Schoof).
The canonical divisor has degree 0, and Θ's self-duality gives Riemann–Roch:
h⁰(D) − h⁰(K − D) = deg D. -/

open Real

namespace N.RiemannRoch

open N.Constants

theorem seeTheta_summable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2 * t)) := by
  have h := (summable_jacobiTheta₂_term_iff 0 (Complex.I * t)).mpr (by simpa using ht)
  refine (h.norm).congr fun n => ?_
  rw [jacobiTheta₂_term, Complex.norm_exp]
  congr 1
  simp only [mul_zero, zero_add, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  push_cast
  simp [sq]

theorem seeTheta_pos {t : ℝ} (ht : 0 < t) : 0 < seeTheta t := by
  unfold seeTheta
  exact (seeTheta_summable ht).tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-- h⁰ of the degree-d divisor on the line. -/
noncomputable def h0 (d : ℝ) : ℝ := Real.log (seeTheta (Real.exp (-2 * d)))

/-- **Riemann–Roch on the line:** h⁰(D) − h⁰(K − D) = deg D, with deg K = 0. -/
theorem riemann_roch (d : ℝ) : h0 d - h0 (-d) = d := by
  have ht : 0 < Real.exp (-2 * d) := Real.exp_pos _
  have hsd := seeTheta_self_dual ht
  have h1 : 1 / Real.exp (-2 * d) = Real.exp (-2 * (-d)) := by
    rw [one_div, ← Real.exp_neg]; ring_nf
  have h2 : Real.sqrt (Real.exp (-2 * d)) = Real.exp (-d) := by
    rw [show -2 * d = -d + -d by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [h1, h2] at hsd
  unfold h0
  rw [hsd, Real.log_mul (Real.exp_pos _).ne' (seeTheta_pos ht).ne', Real.log_exp]
  ring

#print axioms riemann_roch

end N.RiemannRoch
