import FTN

/-!
Exact mathematical port of `physics/ToE/src/suite/weak.py`.

Inputs retained from that script: three equal-strength leptonic channels,
two accessible quark-pair channels, three colours, up/down charges 2/3 and
-1/3, active flavours uds or udscb, and the supplied correction factors
1 + alpha_s/pi at alpha_s = .118, .2, .14. The intervals below are the
historical intervals printed by the script, not newly sourced observations.

These calculations neither derive those inputs from FTN nor independently
test the script's assertions of left-only transitions and colour-preserving
flips. Importing the shared foundation makes the distinction explicit.
-/
namespace Physics.ParticleAlgebra.Weak

def bareChargeCount (colours : ℚ) (charges : List ℚ) : ℚ :=
  colours * (charges.map (fun q => q^2)).sum

theorem bare_charge_counts :
    bareChargeCount 3 [2/3, -1/3, -1/3] = 2 ∧
    bareChargeCount 3 [2/3, -1/3, -1/3, 2/3, -1/3] = 11/3 := by
  norm_num [bareChargeCount]

noncomputable def wBranching (colours : ℕ) : ℝ :=
  1 / (3 + (colours : ℝ)*2*(1 + 0.118/Real.pi))

noncomputable def rUds : ℝ := 2*(1 + 0.2/Real.pi)
noncomputable def rUdscb : ℝ := (11/3)*(1 + 0.14/Real.pi)

/-- Certified interval bounds; no floating-point approximation enters proofs. -/
theorem correction_bounds (a : ℝ) (ha : 0 ≤ a) :
    a/3.15 ≤ a/Real.pi ∧ a/Real.pi ≤ a/3 := by
  constructor
  · exact div_le_div_of_nonneg_left ha Real.pi_pos Real.pi_lt_d2.le
  · exact div_le_div_of_nonneg_left ha (by norm_num) Real.pi_gt_three.le

theorem w_in_historical_band :
    0.1077 ≤ wBranching 3 ∧ wBranching 3 ≤ 0.1095 := by
  obtain ⟨hlo, hhi⟩ := correction_bounds 0.118 (by norm_num)
  norm_num at hlo hhi
  have hd : 0 < 3 + (3 : ℝ)*2*(1 + 0.118/Real.pi) := by positivity
  unfold wBranching
  norm_num only [Nat.cast_ofNat] at hd ⊢
  constructor
  · apply (le_div_iff₀ hd).2
    nlinarith
  · apply (div_le_iff₀ hd).2
    nlinarith

theorem r_uds_in_historical_band : 2.05 ≤ rUds ∧ rUds ≤ 2.25 := by
  obtain ⟨hlo, hhi⟩ := correction_bounds 0.2 (by norm_num)
  norm_num at hlo hhi
  unfold rUds
  constructor <;> nlinarith

theorem r_udscb_in_historical_band : 3.8 ≤ rUdscb ∧ rUdscb ≤ 3.9 := by
  obtain ⟨hlo, hhi⟩ := correction_bounds 0.14 (by norm_num)
  norm_num at hlo hhi
  unfold rUdscb
  constructor <;> nlinarith

theorem all_three_in_historical_bands :
    (0.1077 ≤ wBranching 3 ∧ wBranching 3 ≤ 0.1095) ∧
    (2.05 ≤ rUds ∧ rUds ≤ 2.25) ∧
    (3.8 ≤ rUdscb ∧ rUdscb ≤ 3.9) :=
  ⟨w_in_historical_band, r_uds_in_historical_band, r_udscb_in_historical_band⟩

theorem one_colour_misses_w_band : 0.1095 < wBranching 1 := by
  obtain ⟨hlo, hhi⟩ := correction_bounds 0.118 (by norm_num)
  norm_num at hlo hhi
  have hd : 0 < 3 + (1 : ℝ)*2*(1 + 0.118/Real.pi) := by positivity
  unfold wBranching
  norm_num only [Nat.cast_ofNat] at hd ⊢
  apply (lt_div_iff₀ hd).2
  nlinarith

/-- Within the supplied channel/correction model the W interval identifies
three colours. This does not derive that model or those channels from FTN. -/
theorem w_band_selects_three (colours : ℕ) :
    (0.1077 ≤ wBranching colours ∧ wBranching colours ≤ 0.1095) ↔ colours = 3 := by
  constructor
  · intro ⟨hl, hu⟩
    have hd : 0 < 3 + (colours : ℝ)*2*(1 + 0.118/Real.pi) := by positivity
    unfold wBranching at hl hu
    have hl' := (le_div_iff₀ hd).mp hl
    have hu' := (div_le_iff₀ hd).mp hu
    obtain ⟨hlo, hhi⟩ := correction_bounds 0.118 (by norm_num)
    norm_num at hlo hhi
    have hc : (0 : ℝ) ≤ colours := Nat.cast_nonneg _
    have hsmall : ¬ colours ≤ 2 := by
      intro h
      have hh : (colours : ℝ) ≤ 2 := by exact_mod_cast h
      nlinarith
    have hlarge : ¬ 4 ≤ colours := by
      intro h
      have hh : (4 : ℝ) ≤ colours := by exact_mod_cast h
      nlinarith
    omega
  · rintro rfl
    exact w_in_historical_band

/-- Executable historical formulas, kept separate from exact real proofs. -/
def historicalNumbers : List (String × Float) :=
  let pi : Float := 3.141592653589793
  [("W", 1/(3 + 3*2*(1 + 0.118/pi))),
   ("W with one colour", 1/(3 + 2*(1 + 0.118/pi))),
   ("R uds", 2*(1 + 0.2/pi)),
   ("R udscb", (11/3)*(1 + 0.14/pi))]

end Physics.ParticleAlgebra.Weak

#print axioms Physics.ParticleAlgebra.Weak.bare_charge_counts
#print axioms Physics.ParticleAlgebra.Weak.all_three_in_historical_bands
#print axioms Physics.ParticleAlgebra.Weak.one_colour_misses_w_band
#print axioms Physics.ParticleAlgebra.Weak.w_band_selects_three
#eval Physics.ParticleAlgebra.Weak.historicalNumbers
