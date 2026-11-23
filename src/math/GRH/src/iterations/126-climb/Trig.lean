import KernInt

/-! **126: certified sine and cosine.** Taylor polynomials of degree 17 with the error bound
‖e^x − Σ_{m<18} x^m/m!‖ ≤ ‖x‖^18/18! · 2 (valid for ‖x‖ ≤ 9.5), at x = iθ with |θ| ≤ 4. -/

namespace N.Climb

open Complex Finset

noncomputable section

def Tc (θ : ℝ) : ℝ := 1 - θ ^ 2 / 2 + θ ^ 4 / 24 - θ ^ 6 / 720 + θ ^ 8 / 40320 - θ ^ 10 / 3628800 +
  θ ^ 12 / 479001600 - θ ^ 14 / 87178291200 + θ ^ 16 / 20922789888000
def Ts (θ : ℝ) : ℝ := θ - θ ^ 3 / 6 + θ ^ 5 / 120 - θ ^ 7 / 5040 + θ ^ 9 / 362880 - θ ^ 11 / 39916800 +
  θ ^ 13 / 6227020800 - θ ^ 15 / 1307674368000 + θ ^ 17 / 355687428096000

lemma taylor_sum (θ : ℝ) :
    ∑ m ∈ range 18, (I * θ) ^ m / (m.factorial : ℂ) = (Tc θ : ℂ) + I * (Ts θ : ℂ) := by
  apply Complex.ext <;>
    simp [sum_range_succ, Nat.factorial, pow_succ, Tc, Ts, Complex.div_re, Complex.div_im] <;> ring

/-- **Certified cosine and sine** for |θ| ≤ 4, to within 1/40000. -/
theorem trig_cert {θ : ℝ} (hθ : |θ| ≤ 4) :
    |Real.cos θ - Tc θ| ≤ 1 / 40000 ∧ |Real.sin θ - Ts θ| ≤ 1 / 40000 := by
  have hx : ‖I * (θ : ℂ)‖ = |θ| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb := Complex.exp_bound' (x := I * (θ : ℂ)) (n := 18) (by rw [hx]; norm_num; linarith)
  rw [taylor_sum, hx] at hb
  have hE : cexp (I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hE] at hb
  have h0 : |θ| ^ 18 / (Nat.factorial 18 : ℝ) * 2 ≤ 1 / 40000 := by
    have : |θ| ^ 18 ≤ 4 ^ 18 := pow_le_pow_left₀ (abs_nonneg θ) hθ 18
    rw [Nat.factorial]; norm_num [Nat.factorial]
    nlinarith
  have e : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I - ((Tc θ : ℂ) + I * (Ts θ : ℂ)) =
      ((Real.cos θ - Tc θ : ℝ) : ℂ) + ((Real.sin θ - Ts θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [e] at hb
  have hre := Complex.abs_re_le_norm (((Real.cos θ - Tc θ : ℝ) : ℂ) + ((Real.sin θ - Ts θ : ℝ) : ℂ) * I)
  have him := Complex.abs_im_le_norm (((Real.cos θ - Tc θ : ℝ) : ℂ) + ((Real.sin θ - Ts θ : ℝ) : ℂ) * I)
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
    zero_add] at hre him
  constructor <;> linarith

#print axioms trig_cert

end
end N.Climb
