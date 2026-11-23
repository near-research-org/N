import FTN
import BirthProduct

/-!
# Limits, derivatives and integrals in FTN

Proposal. `FTN.lean` is unchanged. Nothing here is a renamed outside object: the limit is the one
ε is defined by, and the derivative and the integral are defined from it.

* `limit s`: what the readings `s 0, s 1, s 2, …` settle to. ε is `limit` of the root of the product.
* `derivative f t`: the limit of the change of `f` over a shrinking step of time.
* `integral f a b`: the limit of the sums of `f` over finer and finer steps of time from `a` to `b`.

Proved: ε is a limit; ε is its own derivative and its own integral; and for anything that is a
difference of two rising readings (the births' power minus the time is one) the integral defined
here is the standard one. Standard axioms only.
-/

namespace N

open Filter Topology Finset

/-- **The limit:** what the readings `s 0, s 1, s 2, …` settle to. -/
noncomputable def limit (s : ℕ → ℝ) : ℝ := limUnder atTop s

theorem limit_eq {s : ℕ → ℝ} {l : ℝ} (h : Tendsto s atTop (𝓝 l)) : limit s = l := h.limUnder_eq

/-- **ε is a limit:** of the `t`-th root of the product. -/
theorem eps_eq_limit : ε = limit (fun t : ℕ => (product t : ℝ) ^ (1 / (t : ℝ))) := rfl

/-- **The derivative:** the limit of the change of `f` over a shrinking step of time. -/
noncomputable def derivative (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  limit (fun n : ℕ => (f (t + 1 / ((n : ℝ) + 1)) - f t) * ((n : ℝ) + 1))

/-- **The integral:** the limit of the sums of `f` over finer and finer steps of time from `a` to
`b`. With `n + 1` steps, each step is `(b − a) / (n + 1)` long. -/
noncomputable def integral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  limit (fun n : ℕ => ∑ k ∈ range (n + 1),
    f (a + k * ((b - a) / ((n : ℝ) + 1))) * ((b - a) / ((n : ℝ) + 1)))

/-- The derivative defined here is the standard one wherever that exists. -/
theorem derivative_eq {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) : derivative f t = f' := by
  apply limit_eq
  have hs := hasDerivAt_iff_tendsto_slope_zero.mp h
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact (one_div_pos.mpr this).ne'
  refine (hs.comp hseq).congr fun n => ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp only [Function.comp, smul_eq_mul, one_div, inv_inv]
  ring

/-- **ε is its own derivative.** -/
theorem derivative_eps (t : ℝ) : derivative (fun t => ε ^ t) t = ε ^ t :=
  derivative_eq (eps_hasDerivAt t)

/-- For a rising reading, the sums over `n + 1` steps are within one step's worth of the standard
integral. -/
theorem sum_le_integral_le {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∑ k ∈ range (n + 1), f (a + k * ((b - a) / ((n : ℝ) + 1))) * ((b - a) / ((n : ℝ) + 1))
      ≤ ∫ x in a..b, f x ∧
    ∫ x in a..b, f x ≤
      ∑ k ∈ range (n + 1), f (a + k * ((b - a) / ((n : ℝ) + 1))) * ((b - a) / ((n : ℝ) + 1))
        + (f b - f a) * ((b - a) / ((n : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  set h : ℝ := (b - a) / ((n : ℝ) + 1) with hh
  have hpos : 0 < h := div_pos (by linarith) hN
  have hend : a + h * ((n + 1 : ℕ) : ℝ) = b := by
    rw [hh]; push_cast; field_simp; ring
  set g : ℝ → ℝ := fun y => f (a + h * y) with hg
  have hgm : Monotone g := fun x y hxy => hf (by nlinarith)
  have h1 := (hgm.monotoneOn (Set.Icc (0 : ℝ) (0 + ((n + 1 : ℕ) : ℝ)))).sum_le_integral
  have h2 := (hgm.monotoneOn (Set.Icc (0 : ℝ) (0 + ((n + 1 : ℕ) : ℝ)))).integral_le_sum
  have hint : ∫ y in (0 : ℝ)..0 + ((n + 1 : ℕ) : ℝ), g y = h⁻¹ * ∫ x in a..b, f x := by
    rw [hg, intervalIntegral.integral_comp_add_mul (fun x => f x) hpos.ne' a, smul_eq_mul]
    congr 2
    · ring
    · rw [zero_add]; exact hend
  rw [hint] at h1 h2
  have hI : ∫ x in a..b, f x = h * (h⁻¹ * ∫ x in a..b, f x) := by field_simp
  have hL : ∑ k ∈ range (n + 1), f (a + k * h) * h = h * ∑ i ∈ range (n + 1), g (0 + (i : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hg, zero_add]; ring_nf
  have htel : ∑ i ∈ range (n + 1), g (0 + ((i + 1 : ℕ) : ℝ))
      = ∑ i ∈ range (n + 1), g (0 + (i : ℝ)) + (f b - f a) := by
    have := Finset.sum_range_sub (fun i : ℕ => g (0 + (i : ℝ))) (n + 1)
    simp only [hg] at this ⊢
    have e1 : f (a + h * (0 + ((n + 1 : ℕ) : ℝ))) = f b := by rw [zero_add, hend]
    have e0 : f (a + h * (0 + ((0 : ℕ) : ℝ))) = f a := by simp
    rw [e1, e0] at this
    rw [← this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_⟩
  · rw [hL, hI]; exact mul_le_mul_of_nonneg_left h1 hpos.le
  · rw [hL, hI, ← mul_comm h (f b - f a), ← mul_add, ← htel]
    exact mul_le_mul_of_nonneg_left h2 hpos.le

/-- For a rising reading, the sums settle to the standard integral. -/
theorem tendsto_sums {f : ℝ → ℝ} (hf : Monotone f) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n + 1),
      f (a + k * ((b - a) / ((n : ℝ) + 1))) * ((b - a) / ((n : ℝ) + 1))) atTop
      (𝓝 (∫ x in a..b, f x)) := by
  have hgap : Tendsto (fun n : ℕ => (f b - f a) * ((b - a) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ((f b - f a) * (b - a))
    simp only [mul_zero] at this
    refine this.congr fun n => ?_
    ring
  have hlow : Tendsto (fun n : ℕ => (∫ x in a..b, f x) - (f b - f a) * ((b - a) / ((n : ℝ) + 1)))
      atTop (𝓝 (∫ x in a..b, f x)) := by
    simpa using tendsto_const_nhds.sub hgap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => ?_) (fun n => (sum_le_integral_le hf hab n).1)
  have := (sum_le_integral_le hf hab n).2
  linarith

/-- **The integral defined here is the standard one** for a difference of two rising readings. -/
theorem integral_eq {g₁ g₂ : ℝ → ℝ} (h₁ : Monotone g₁) (h₂ : Monotone g₂) {a b : ℝ} (hab : a ≤ b) :
    integral (fun x => g₁ x - g₂ x) a b = ∫ x in a..b, (g₁ x - g₂ x) := by
  apply limit_eq
  rw [intervalIntegral.integral_sub h₁.intervalIntegrable h₂.intervalIntegrable]
  refine ((tendsto_sums h₁ hab).sub (tendsto_sums h₂ hab)).congr fun n => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **ε is its own integral:** from `a` to `b` it gives `ε^b − ε^a`. -/
theorem integral_eps {a b : ℝ} (hab : a ≤ b) : integral (fun t => ε ^ t) a b = ε ^ b - ε ^ a := by
  have hmono : Monotone fun t : ℝ => ε ^ t := fun x y hxy => by
    simp only [eps_rpow]; exact Real.exp_le_exp.mpr hxy
  have h := integral_eq hmono (monotone_const (c := (0 : ℝ))) hab
  simp only [sub_zero] at h
  rw [h]
  simp only [eps_rpow]
  exact integral_exp

/-- **The births' integral is the standard one:** the births' power minus the time is a difference
of two rising readings. -/
theorem integral_birth {a b : ℝ} (hab : a ≤ b) :
    integral (fun x : ℝ => birthPower ⌊x⌋₊ - x) a b
      = ∫ x in a..b, (Chebyshev.theta x - x) := by
  have hfun : (fun x : ℝ => birthPower ⌊x⌋₊ - x) = fun x => Chebyshev.theta x - x := by
    funext x
    rw [birthPower_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor]
  rw [hfun]
  exact integral_eq Chebyshev.theta_mono monotone_id hab

end N

#print axioms N.derivative_eps
#print axioms N.integral_eps
#print axioms N.integral_birth
