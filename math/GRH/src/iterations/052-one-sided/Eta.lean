import NoZerosRight

/-! **◆-alternation clears the real axis.** The chain law "W contains ◆ ⇔ 𝒩W does not"
pairs each odd word with the next (even) word. Pairing the series of ζ that way gives
  η(s) = Σ_m ((2m+1)^(−s) − (2m+2)^(−s)) = (1 − 2^(1−s)) ζ(s),
which converges on Re s > 0 and is a sum of positive terms on the real axis. So ζ has
no zeros on (0, 1). -/

open Complex Filter Topology Set

/-- One pair of consecutive words: an odd word and the even word after it. -/
noncomputable def etaTerm (m : ℕ) (s : ℂ) : ℂ :=
  (((2 * m + 1 : ℕ) : ℝ) : ℂ) ^ (-s) - (((2 * m + 2 : ℕ) : ℝ) : ℂ) ^ (-s)

/-- The alternating series, summed in ◆-pairs. -/
noncomputable def diamondEta (s : ℂ) : ℂ := ∑' m, etaTerm m s

theorem etaTerm_differentiable (m : ℕ) : Differentiable ℂ (etaTerm m) := by
  intro s
  have h1 : (((2 * m + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * m + 1 ≠ 0 by omega)
  have h2 : (((2 * m + 2 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * m + 2 ≠ 0 by omega)
  exact (differentiableAt_id.neg.const_cpow (Or.inl h1)).sub
    (differentiableAt_id.neg.const_cpow (Or.inl h2))

theorem etaTerm_bound {σ₀ R : ℝ} (hσ₀ : 0 < σ₀) (m : ℕ) (s : ℂ) (hs : σ₀ < s.re)
    (hsR : ‖s‖ < R) : ‖etaTerm m s‖ ≤ R * ((m + 1 : ℕ) : ℝ) ^ (-σ₀ - 1) := by
  have hx : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
  have hstep := cpow_step_bound ((2 * m + 1 : ℕ) : ℝ) hx s (by linarith)
  rw [show (((2 * m + 1 : ℕ) : ℝ) + 1 : ℝ) = ((2 * m + 2 : ℕ) : ℝ) by push_cast; ring] at hstep
  refine hstep.trans (mul_le_mul hsR.le ?_ (by positivity) (by linarith [norm_nonneg s]))
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  calc ((2 * m + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤ ((2 * m + 1 : ℕ) : ℝ) ^ (-σ₀ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ (-σ₀ - 1) :=
        Real.rpow_le_rpow_of_nonpos hm (by exact_mod_cast (by omega : m + 1 ≤ 2 * m + 1))
          (by linarith)

theorem etaBound_summable {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (R : ℝ) :
    Summable (fun m : ℕ => R * ((m + 1 : ℕ) : ℝ) ^ (-σ₀ - 1)) := by
  refine Summable.mul_left _ ?_
  have := (Real.summable_nat_rpow (p := -σ₀ - 1)).mpr (by linarith)
  exact (summable_nat_add_iff 1).mpr this

theorem eta_differentiableOn : DifferentiableOn ℂ diamondEta {s | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  set σ₀ := s.re / 2
  have hσ₀ : 0 < σ₀ := by positivity
  set U : Set ℂ := {w | σ₀ < w.re} ∩ {w | ‖w‖ < ‖s‖ + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hd : DifferentiableOn ℂ diamondEta U :=
    differentiableOn_tsum_of_summable_norm (etaBound_summable hσ₀ (‖s‖ + 1))
      (fun m => (etaTerm_differentiable m).differentiableOn) hU
      (fun m w hw => etaTerm_bound hσ₀ m w hw.1 hw.2)
  have hsU : s ∈ U := ⟨by simp only [σ₀, mem_setOf_eq]; linarith, by simp⟩
  exact (hd.differentiableAt (hU.mem_nhds hsU)).differentiableWithinAt

theorem eta_summable {s : ℂ} (hs : 0 < s.re) : Summable (fun m => etaTerm m s) :=
  Summable.of_norm_bounded (etaBound_summable (σ₀ := s.re / 2) (by positivity) (‖s‖ + 1))
    (fun m => etaTerm_bound (by positivity) m s (by linarith) (by linarith))

/-- On the real axis every ◆-pair is positive, so η(σ) > 0. -/
theorem eta_real_pos (σ : ℝ) (hσ : 0 < σ) : 0 < (diamondEta σ).re := by
  have hterm : ∀ m : ℕ, etaTerm m σ = (((2 * m + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * m + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) := by
    intro m
    rw [etaTerm, ← ofReal_neg, ← ofReal_cpow (by positivity), ← ofReal_cpow (by positivity),
      ofReal_sub]
  have hpos : ∀ m : ℕ, 0 < ((2 * m + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * m + 2 : ℕ) : ℝ) ^ (-σ) := by
    intro m
    have h1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m + 1)
    have h12 : ((2 * m + 1 : ℕ) : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg h1 h12 (by linarith))
  have hsum := eta_summable (s := (σ : ℂ)) (by simpa using hσ)
  rw [diamondEta, Complex.re_tsum hsum]
  simp_rw [hterm, ofReal_re]
  have hsumR : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℝ) ^ (-σ) - ((2 * m + 2 : ℕ) : ℝ) ^ (-σ)) := by
    have := (Complex.reCLM.summable hsum)
    simpa [hterm] using this
  exact hsumR.tsum_pos (fun m => (hpos m).le) 0 (hpos 0)

#print axioms eta_differentiableOn
#print axioms eta_real_pos
