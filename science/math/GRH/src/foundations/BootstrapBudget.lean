import ProbeCentering
import SixRingResonance

set_option autoImplicit false

namespace FTM.BootstrapBudget

open scoped BigOperators

section ProductTurn

open scoped Classical

/-- The six-ring spun by `e` clicks: the complete two-column mean is a whole turn exactly when
`6 ∣ e`. For the Gram frequency `C·k` the clicks are `c + j`, so a resonance moves between the
common block and the frequency but never disappears. -/
theorem product_turn_mean {F : Type*} [Field F] [Fintype F]
    (χ : MulChar F ℂ) (hχ : orderOf χ = 6) (e : ℕ) (he : 0 < e) :
    ∑ x : F, ∑ y : F, χ x ^ e * star (χ y ^ e) =
      if 6 ∣ e then ((Fintype.card F : ℂ) - 1) ^ 2 else 0 := by
  have h6 : χ ^ 6 = 1 := by rw [← hχ]; exact pow_orderOf_eq_one χ
  split_ifs with hd
  · obtain ⟨k, rfl⟩ := hd
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact FTM.SixRingResonance.field_resonant_complete_sum χ h6 j
  · have hne : χ ^ e ≠ 1 := by
      intro h
      exact hd (hχ ▸ orderOf_dvd_of_pow_eq_one h)
    have hsum : ∑ x : F, χ x ^ e = 0 := by
      have h0 := MulChar.sum_eq_zero_of_ne_one hne
      rw [← h0]
      exact Finset.sum_congr rfl (fun x _ => (MulChar.pow_apply' χ he.ne' x).symm)
    rw [← Finset.sum_mul_sum, hsum, zero_mul]

end ProductTurn

section ScaleSpin

open OAI.SevenEighths.ProbePhysical

/-- The principal weight of the actual OAI probe under the scale spin `(X,Y) ↦ (ρX, Y/ρ)`
turns by `ρ^(1/3)` at the residues `w = 1`, `z = 1/6`. -/
theorem signal_scale (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z ρ : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hρ : 0 < ρ) (x : ℂ) :
    sourceMellinWeight W0 W1 (ρ * X) (Y / ρ) Z x 1 (1 / 6) =
      (ρ : ℂ) ^ (1 / 3 : ℂ) * sourceMellinWeight W0 W1 X Y Z x 1 (1 / 6) := by
  rw [FTM.ProbeCentering.scale_change W0 W1 X Y Z ρ hX hY hρ]
  norm_num

/-- The three Gram branches of OAI Proposition 15.2 at `Q = XY`, `P_a = Y^2/Q`. -/
noncomputable def resonantGram (Q Y : ℝ) : ℝ := Q / Y * (Y ^ 2 / Q) ^ (1 / 6 : ℝ)

noncomputable def diagonalGram (Q Y : ℝ) : ℝ := Q / Y

noncomputable def genericGram (Q Y : ℝ) : ℝ := Q / Y * ((Y ^ 2 / Q) ^ 2 / Y)

theorem resonantGram_scale (Q Y ρ : ℝ) (hQ : 0 < Q) (hY : 0 < Y) (hρ : 0 < ρ) :
    resonantGram Q (Y / ρ) = ρ ^ (2 / 3 : ℝ) * resonantGram Q Y := by
  unfold resonantGram
  have hP : 0 ≤ Y ^ 2 / Q := by positivity
  have h1 : (Y / ρ) ^ 2 / Q = (Y ^ 2 / Q) / ρ ^ 2 := by field_simp
  have h2 : ((Y ^ 2 / Q) / ρ ^ 2) ^ (1 / 6 : ℝ) = (Y ^ 2 / Q) ^ (1 / 6 : ℝ) / ρ ^ (1 / 3 : ℝ) := by
    rw [Real.div_rpow hP (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  have h3 : ρ ^ (2 / 3 : ℝ) * ρ ^ (1 / 3 : ℝ) = ρ := by
    rw [← Real.rpow_add hρ]
    norm_num
  have h4 : ρ ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
  rw [h1, h2]
  calc Q / (Y / ρ) * ((Y ^ 2 / Q) ^ (1 / 6 : ℝ) / ρ ^ (1 / 3 : ℝ))
      = (ρ / ρ ^ (1 / 3 : ℝ)) * (Q / Y * (Y ^ 2 / Q) ^ (1 / 6 : ℝ)) := by
        rw [div_div_eq_mul_div]
        ring
    _ = ρ ^ (2 / 3 : ℝ) * (Q / Y * (Y ^ 2 / Q) ^ (1 / 6 : ℝ)) := by
        congr 1
        rw [div_eq_iff h4, h3]

theorem diagonalGram_scale (Q Y ρ : ℝ) (hY : 0 < Y) (hρ : 0 < ρ) :
    diagonalGram Q (Y / ρ) = ρ * diagonalGram Q Y := by
  unfold diagonalGram
  field_simp

theorem genericGram_scale (Q Y ρ : ℝ) (hQ : 0 < Q) (hY : 0 < Y) (hρ : 0 < ρ) :
    genericGram Q (Y / ρ) = ρ⁻¹ ^ 2 * genericGram Q Y := by
  unfold genericGram
  field_simp

/-- After Cauchy–Schwarz the direct bound is the square root of the Gram branch (the factor
`Q^(-1/2)` and the theta mean square depend on `Q = XY` only, which the scale spin fixes).
The resonant branch turns by `ρ^(1/3)`, exactly as the signal does; the diagonal turns by
`ρ^(1/2)`. -/
theorem resonance_turns_with_signal (Q Y ρ : ℝ) (hQ : 0 < Q) (hY : 0 < Y) (hρ : 0 < ρ) :
    resonantGram Q (Y / ρ) ^ (1 / 2 : ℝ) = ρ ^ (1 / 3 : ℝ) * resonantGram Q Y ^ (1 / 2 : ℝ) ∧
      diagonalGram Q (Y / ρ) ^ (1 / 2 : ℝ) = ρ ^ (1 / 2 : ℝ) * diagonalGram Q Y ^ (1 / 2 : ℝ) := by
  have hR : 0 ≤ resonantGram Q Y := by unfold resonantGram; positivity
  have hD : 0 ≤ diagonalGram Q Y := by unfold diagonalGram; positivity
  constructor
  · rw [resonantGram_scale Q Y ρ hQ hY hρ, Real.mul_rpow (by positivity) hR,
      ← Real.rpow_mul hρ.le]
    norm_num
  · rw [diagonalGram_scale Q Y ρ hY hρ, Real.mul_rpow hρ.le hD]

end ScaleSpin

section Budget

/-- The direct branch of the comparison with resonant exponent `θa` in the Gram term:
`5/6 + l_x/6 + θa·b/2 - ℓ/6`, `l_x = (M - b)/2`. -/
noncomputable def directBranch (θa M b ℓ : ℝ) : ℝ := 5 / 6 + (M - b) / 2 / 6 + θa * b / 2 - ℓ / 6

theorem directBranch_b_coefficient (θa M b ℓ : ℝ) :
    directBranch θa M b ℓ = (5 / 6 + M / 12 - ℓ / 6) + (θa / 2 - 1 / 12) * b := by
  unfold directBranch
  ring

/-- With the six-ring resonance `θa = 1/6` the length difference `b` leaves the direct
comparison: this is the inequality `G ≥ b/12` of Liu's optimality proof. -/
theorem directBranch_resonant (M b b' ℓ : ℝ) :
    directBranch (1 / 6) M b ℓ = directBranch (1 / 6) M b' ℓ := by
  unfold directBranch
  ring

/-- At the OAI parameters the resonant Gram exponent `b/6` beats the generic one for every
rescaled length `d ∈ [0, 1/6]`, and the comparison closes exactly at `7/8`; deleting the
resonant term at the same parameters would give `83/96`. -/
theorem oai_resonant_active (d : ℝ) (hd : d ≤ 1 / 6) :
    (0 : ℝ) < (1 / 6) * (1 / 8) ∧ 2 * (1 / 8 : ℝ) - (23 / 48 - d) < (1 / 6) * (1 / 8) ∧
      directBranch (1 / 6) (5 / 6) (1 / 8) (1 / 6) = 7 / 8 ∧
      directBranch 0 (5 / 6) (1 / 8) (1 / 6) = 83 / 96 := by
  refine ⟨by norm_num, by linarith, ?_, ?_⟩ <;> (unfold directBranch; norm_num)

noncomputable def L0 (M ℓ : ℝ) : ℝ := 5 / 6 + M / 12 - ℓ / 6

noncomputable def LK (M ℓ : ℝ) : ℝ := 1 / 3 + 7 * M / 12 + ℓ / 3

noncomputable def Hxi (ξ M ℓ : ℝ) : ℝ := 1 + ξ - (1 + ξ) * M / 2 + ξ * ℓ

noncomputable def bound (ξ : ℝ) : ℝ := (18 * ξ + 7) / (18 * ξ + 9)

noncomputable def w0 (ξ : ℝ) : ℝ := (4 + 18 * ξ) / (9 + 18 * ξ)

noncomputable def wK (ξ : ℝ) : ℝ := 2 / (9 + 18 * ξ)

noncomputable def wH (ξ : ℝ) : ℝ := 3 / (9 + 18 * ξ)

/-- Liu's positive weighted combination: it eliminates the lengths `M, ℓ`. -/
theorem dual_identity (ξ M ℓ : ℝ) (hξ : 0 ≤ ξ) :
    w0 ξ * L0 M ℓ + wK ξ * LK M ℓ + wH ξ * Hxi ξ M ℓ = bound ξ := by
  have h : (9 + 18 * ξ) ≠ 0 := by positivity
  have h' : (18 * ξ + 9) ≠ 0 := by positivity
  unfold w0 wK wH L0 LK Hxi bound
  field_simp
  ring

theorem weights_pos (ξ : ℝ) (hξ : 0 ≤ ξ) : 0 < w0 ξ ∧ 0 < wK ξ ∧ 0 < wH ξ := by
  unfold w0 wK wH
  refine ⟨by positivity, by positivity, by positivity⟩

/-- The bootstrap with the task premise. Mollified probe columns multiply the signal by
`Z^(-μS)` and the resonant Gram by `Z^(-2μR)` with `μR ≤ μS`; every comparison is relative to
the signal, and the nonprincipal side gains the extra `ν ≥ 0`. The bound only rises. -/
theorem bootstrap_no_gain (ξ M ℓ B μS μR ν : ℝ) (hξ : 0 ≤ ξ) (hμS : 0 ≤ μS) (hμ : μR ≤ μS)
    (hν : 0 ≤ ν)
    (h0 : L0 M ℓ + μS - μR ≤ B) (hK : LK M ℓ + μS - μR ≤ B) (hH : Hxi ξ M ℓ + μS + ν ≤ B) :
    bound ξ + wH ξ * μS ≤ B := by
  obtain ⟨a0, aK, aH⟩ := weights_pos ξ hξ
  have hsum : w0 ξ + wK ξ + wH ξ = 1 := by
    have : (9 + 18 * ξ) ≠ 0 := by positivity
    unfold w0 wK wH
    field_simp
    ring
  have hid := dual_identity ξ M ℓ hξ
  have hB : w0 ξ * B + wK ξ * B + wH ξ * B = B := by
    rw [← add_mul, ← add_mul, hsum, one_mul]
  have e0 := mul_le_mul_of_nonneg_left h0 a0.le
  have eK := mul_le_mul_of_nonneg_left hK aK.le
  have eH := mul_le_mul_of_nonneg_left hH aH.le
  have p0 := mul_nonneg a0.le (sub_nonneg.mpr hμ)
  have pK := mul_nonneg aK.le (sub_nonneg.mpr hμ)
  have pH := mul_nonneg aH.le hν
  have pS := mul_nonneg aH.le hμS
  linarith [mul_add (w0 ξ) (L0 M ℓ) (μS - μR), mul_add (wK ξ) (LK M ℓ) (μS - μR),
    mul_add (wH ξ) (Hxi ξ M ℓ + μS) ν, mul_add (wH ξ) (Hxi ξ M ℓ) μS,
    add_sub_assoc (L0 M ℓ) μS μR, add_sub_assoc (LK M ℓ) μS μR]

/-- The ceiling if the resonance could shrink by `Z^(-2μ)` without touching the signal. -/
theorem free_lunch_ceiling (ξ M ℓ B μ : ℝ) (hξ : 0 ≤ ξ)
    (h0 : L0 M ℓ - μ ≤ B) (hK : LK M ℓ - μ ≤ B) (hH : Hxi ξ M ℓ ≤ B) :
    bound ξ - (w0 ξ + wK ξ) * μ ≤ B := by
  obtain ⟨a0, aK, aH⟩ := weights_pos ξ hξ
  have hsum : w0 ξ + wK ξ + wH ξ = 1 := by
    have : (9 + 18 * ξ) ≠ 0 := by positivity
    unfold w0 wK wH
    field_simp
    ring
  have hid := dual_identity ξ M ℓ hξ
  have hB : w0 ξ * B + wK ξ * B + wH ξ * B = B := by
    rw [← add_mul, ← add_mul, hsum, one_mul]
  have e0 := mul_le_mul_of_nonneg_left h0 a0.le
  have eK := mul_le_mul_of_nonneg_left hK aK.le
  have eH := mul_le_mul_of_nonneg_left hH aH.le
  linarith [mul_sub (w0 ξ) (L0 M ℓ) μ, mul_sub (wK ξ) (LK M ℓ) μ, add_mul (w0 ξ) (wK ξ) μ]

/-- The moment-compatibility fixed point `κ(ξ) = 2·bound(ξ) - 1` is Liu's cubic. -/
theorem fixed_point_cubic (ξ : ℝ) :
    (18 * ξ ^ 2 - 57 * ξ + 20) * (18 * ξ + 9) - 6 * (36 * ξ ^ 2 - 78 * ξ + 25) * (18 * ξ + 5) =
      -3 * (1188 * ξ ^ 3 - 2160 * ξ ^ 2 + 171 * ξ + 190) := by
  ring

theorem cubic_bracket :
    (0 : ℝ) < 1188 * (38858 / 100000) ^ 3 - 2160 * (38858 / 100000) ^ 2 + 171 * (38858 / 100000) + 190 ∧
      1188 * (38859 / 100000 : ℝ) ^ 3 - 2160 * (38859 / 100000) ^ 2 + 171 * (38859 / 100000) + 190 < 0 := by
  constructor <;> norm_num

end Budget

#print axioms product_turn_mean
#print axioms signal_scale
#print axioms resonantGram_scale
#print axioms diagonalGram_scale
#print axioms genericGram_scale
#print axioms resonance_turns_with_signal
#print axioms directBranch_b_coefficient
#print axioms directBranch_resonant
#print axioms oai_resonant_active
#print axioms dual_identity
#print axioms weights_pos
#print axioms bootstrap_no_gain
#print axioms free_lunch_ceiling
#print axioms fixed_point_cubic
#print axioms cubic_bracket

end FTM.BootstrapBudget
