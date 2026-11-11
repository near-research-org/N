import MultiCalculus

namespace N
open Set MeasureTheory

/-- Exact integration of the existing PDE source within one tick interval. -/
theorem integral_partial_tick (n : ℕ) {t : ℝ}
    (hn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1) :
    (∫ x in (n : ℝ)..t, spinAt x) = (t - n) * (spin (n + 1) : ℝ) := by
  rw [intervalIntegral.integral_of_le hn, integral_Ioc_eq_integral_Ioo]
  have hcongr : EqOn spinAt (fun _ => (spin (n + 1) : ℝ)) (Ioo (n : ℝ) t) := by
    intro x hx
    have hfloor : ⌊x⌋₊ = n := (Nat.floor_eq_iff (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])).mpr
      ⟨hx.1.le, hx.2.trans_le ht⟩
    simp only [spinAt, hfloor]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  simp [hn, smul_eq_mul]

/-- The force solving the PDE is affine between successive ticks. -/
theorem force_affine_on_tick (n : ℕ) {t : ℝ}
    (hn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1) :
    force t = force n + (t - n) * (spin (n + 1) : ℝ) := by
  have ht0 : 0 ≤ t := (Nat.cast_nonneg n).trans hn
  rw [force_eq ht0, force_eq (Nat.cast_nonneg n)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_spinAt 0 n) (intervalIntegrable_spinAt n t)]
  rw [integral_partial_tick n hn ht]

/-- The PDE solution between ticks is determined by its two endpoint values. -/
theorem force_interpolate_tick (n : ℕ) {t : ℝ}
    (hn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1) :
    force t = ((n : ℝ) + 1 - t) * force n +
      (t - n) * force ((n : ℝ) + 1) := by
  rw [force_affine_on_tick n hn ht,
    force_affine_on_tick n (by linarith) le_rfl]
  ring

/-- The squared force cannot exceed both endpoint values inside a tick interval. -/
theorem force_sq_le_tick_endpoints (n : ℕ) {t : ℝ}
    (hn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1) :
    force t ^ 2 ≤ max (force n ^ 2) (force ((n : ℝ) + 1) ^ 2) := by
  have hw := force_interpolate_tick n hn ht
  have hu : 0 ≤ t - n := sub_nonneg.mpr hn
  have hv : 0 ≤ (n : ℝ) + 1 - t := sub_nonneg.mpr ht
  have herr : 0 ≤ ((n : ℝ) + 1 - t) * (t - n) *
      (force n - force ((n : ℝ) + 1)) ^ 2 :=
    mul_nonneg (mul_nonneg hv hu) (sq_nonneg _)
  have hconvex : force t ^ 2 ≤ ((n : ℝ) + 1 - t) * force n ^ 2 +
      (t - n) * force ((n : ℝ) + 1) ^ 2 := by
    rw [hw]
    nlinarith [herr]
  have hleft := mul_le_mul_of_nonneg_left
    (le_max_left (force n ^ 2) (force ((n : ℝ) + 1) ^ 2)) hv
  have hright := mul_le_mul_of_nonneg_left
    (le_max_right (force n ^ 2) (force ((n : ℝ) + 1) ^ 2)) hu
  nlinarith

/-- There are no hidden between-tick maxima of the diagonal PDE solution. -/
theorem pde_diagonal_le_tick_endpoints (n : ℕ) {t : ℝ}
    (hn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1) :
    integral₂ (fun a b => spinAt a * spinAt b) t t ≤
      max (integral₂ (fun a b => spinAt a * spinAt b) n n)
        (integral₂ (fun a b => spinAt a * spinAt b) ((n : ℝ) + 1) ((n : ℝ) + 1)) := by
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have ht0 := hn0.trans hn
  have hn1 : 0 ≤ (n : ℝ) + 1 := by positivity
  simp only [integral₂_spin ht0 ht0, integral₂_spin hn0 hn0, integral₂_spin hn1 hn1]
  simpa [pow_two] using force_sq_le_tick_endpoints n hn ht

/-- Concavity of the comparison power preserves the force inequality between ticks. -/
theorem force_power_between_ticks (n : ℕ) {t C β : ℝ}
    (hn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1)
    (hC : 0 ≤ C) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hleft : |force n| ≤ C * (n : ℝ) ^ β)
    (hright : |force ((n : ℝ) + 1)| ≤ C * ((n : ℝ) + 1) ^ β) :
    |force t| ≤ C * t ^ β := by
  have ha : 0 ≤ (n : ℝ) + 1 - t := sub_nonneg.mpr ht
  have hb : 0 ≤ t - n := sub_nonneg.mpr hn
  have hab : ((n : ℝ) + 1 - t) + (t - n) = 1 := by ring
  have hconc := (Real.concaveOn_rpow hβ0 hβ1).2
    (show (n : ℝ) ∈ Ici 0 by exact Nat.cast_nonneg (α := ℝ) n)
    (show (n : ℝ) + 1 ∈ Ici 0 by simp only [mem_Ici]; positivity) ha hb hab
  simp only [smul_eq_mul] at hconc
  have htime : ((n : ℝ) + 1 - t) * n + (t - n) * ((n : ℝ) + 1) = t := by ring
  rw [htime] at hconc
  rw [force_interpolate_tick n hn ht]
  calc
    |((n : ℝ) + 1 - t) * force n + (t - n) * force ((n : ℝ) + 1)|
        ≤ |((n : ℝ) + 1 - t) * force n| + |(t - n) * force ((n : ℝ) + 1)| := abs_add_le _ _
    _ = ((n : ℝ) + 1 - t) * |force n| + (t - n) * |force ((n : ℝ) + 1)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ ((n : ℝ) + 1 - t) * (C * (n : ℝ) ^ β) +
        (t - n) * (C * ((n : ℝ) + 1) ^ β) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft ha) (mul_le_mul_of_nonneg_left hright hb)
    _ = C * (((n : ℝ) + 1 - t) * (n : ℝ) ^ β +
        (t - n) * ((n : ℝ) + 1) ^ β) := by ring
    _ ≤ C * t ^ β := mul_le_mul_of_nonneg_left hconc hC

/-- For the exponents in the RH inequality, the same C works between ticks.
This is an implication between inequalities for the existing PDE solution. -/
theorem pde_inequality_between_ticks (n : ℕ) {t C γ : ℝ}
    (hn : (n : ℝ) ≤ t) (ht : t ≤ (n : ℝ) + 1)
    (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2)
    (hleft : force n ^ 2 ≤ C * (n : ℝ) ^ γ)
    (hright : force ((n : ℝ) + 1) ^ 2 ≤ C * ((n : ℝ) + 1) ^ γ) :
    force t ^ 2 ≤ C * t ^ γ := by
  have hroot : ∀ x : ℝ, 0 ≤ x → (Real.sqrt C * x ^ (γ / 2)) ^ 2 = C * x ^ γ := by
    intro x hx
    rw [mul_pow, Real.sq_sqrt hC, ← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 2
    push_cast
    ring
  have hb : ∀ x : ℝ, 0 ≤ x → force x ^ 2 ≤ C * x ^ γ →
      |force x| ≤ Real.sqrt C * x ^ (γ / 2) := by
    intro x hx hh
    have he := hroot x hx
    have hp : 0 ≤ Real.sqrt C * x ^ (γ / 2) := by positivity
    nlinarith [sq_abs (force x)]
  have hinter := force_power_between_ticks n hn ht (Real.sqrt_nonneg C)
    (by linarith : 0 ≤ γ / 2) (by linarith : γ / 2 ≤ 1)
    (hb n (Nat.cast_nonneg n) hleft)
    (hb ((n : ℝ) + 1) (by positivity) hright)
  have ht0 := (Nat.cast_nonneg (α := ℝ) n).trans hn
  have hsquare := pow_le_pow_left₀ (abs_nonneg (force t)) hinter 2
  rwa [sq_abs, hroot t ht0] at hsquare

/-- A bound at tick endpoints controls the PDE solution at every real time.
The constant changes by at most `2^α`; the exponent does not change. -/
theorem pde_bound_of_tick_bound (α : ℝ) (hα : 0 ≤ α)
    (h : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      integral₂ (fun a b => spinAt a * spinAt b) n n ≤ C * (n : ℝ) ^ α) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      integral₂ (fun a b => spinAt a * spinAt b) t t ≤ C * t ^ α := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C| * 2 ^ α, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  let n := ⌊t⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr ht
  have hnlo : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hnhi : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have hpoint : ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 * t →
      integral₂ (fun a b => spinAt a * spinAt b) k k ≤ (|C| * 2 ^ α) * t ^ α := by
    intro k hk hkt
    calc
      integral₂ (fun a b => spinAt a * spinAt b) k k ≤ C * (k : ℝ) ^ α := hC k hk
      _ ≤ |C| * (k : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
      _ ≤ |C| * (2 * t) ^ α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg k) hkt hα) (abs_nonneg C)
      _ = (|C| * 2 ^ α) * t ^ α := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0]
        ring
  apply (pde_diagonal_le_tick_endpoints n hnlo hnhi).trans
  apply max_le
  · exact hpoint n hn (by linarith)
  · have hnext := hpoint (n + 1) (by omega) (by push_cast; linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using hnext

/-- For exponents from zero to two, the same inequality at ticks implies it
at all real times, with exactly the same constant. -/
theorem pde_inequality_all_times {γ C : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2)
    (h : ∀ n : ℕ, 1 ≤ n →
      integral₂ (fun a b => spinAt a * spinAt b) n n ≤ C * (n : ℝ) ^ γ) :
    ∀ t : ℝ, 1 ≤ t → integral₂ (fun a b => spinAt a * spinAt b) t t ≤ C * t ^ γ := by
  have hC : 0 ≤ C := by
    have h1 := h 1 (by omega)
    have hp := integral₂_spin_nonneg (by norm_num : (0 : ℝ) ≤ 1)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
    exact hp.trans h1
  intro t ht
  have ht0 : 0 ≤ t := by linarith
  let n := ⌊t⌋₊
  have hn : 1 ≤ n := Nat.floor_pos.mpr ht
  have hnlo : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hnhi : t ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have hleft : force n ^ 2 ≤ C * (n : ℝ) ^ γ := by
    have hh := h n hn
    rw [integral₂_spin (Nat.cast_nonneg n) (Nat.cast_nonneg n)] at hh
    simpa [pow_two] using hh
  have hright : force ((n : ℝ) + 1) ^ 2 ≤ C * ((n : ℝ) + 1) ^ γ := by
    have hh := h (n + 1) (by omega)
    rw [integral₂_spin (Nat.cast_nonneg (n + 1)) (Nat.cast_nonneg (n + 1))] at hh
    simpa [pow_two] using hh
  rw [integral₂_spin ht0 ht0]
  simpa [pow_two] using pde_inequality_between_ticks n hnlo hnhi hC hγ0 hγ2 hleft hright

theorem pde_inequality_of_ticks {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ2 : γ ≤ 2)
    (h : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      integral₂ (fun a b => spinAt a * spinAt b) n n ≤ C * (n : ℝ) ^ γ) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      integral₂ (fun a b => spinAt a * spinAt b) t t ≤ C * t ^ γ := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, pde_inequality_all_times hγ0 hγ2 hC⟩

end N

#print axioms N.force_affine_on_tick
#print axioms N.pde_diagonal_le_tick_endpoints
#print axioms N.pde_bound_of_tick_bound
#print axioms N.pde_inequality_between_ticks
#print axioms N.pde_inequality_of_ticks
