import ProbeCentering
import OAI.NumberTheory.DirichletL.Detector.LowRowMellin

/-!
# Finite scale combinations of the probe: low-row profiles and principal weight

Scope: finite linear combinations `∑ᵢ cᵢ · I(ρᵢ X, Y / ρᵢ, Z)` with the same `W₀`, `W₁`, the
same `Z`, and the same product `XY`. Comparisons of norms, anchor profiles that change, and
nonlinear comparisons are not covered. Nothing here is a Gram norm estimate.

Kernel-checked against OAI's definitions:
* `lowAdditiveCoefficient_copy`, `lowRowMellinIntegrand_family`, `physicalRowWeight_family`:
  the family's actual physical row weights are the separated base formula
  (`physicalRowWeight_low_mellin`) at `(X, Y)` with column profile `∑ᵢ lowRowCopy W₁ cᵢ ρᵢ v`,
  where `lowRowCopy W₁ c ρ v r = c ρ^(1/2 + iv) W₁(ρ r)`. The factor `ρ^(iv)` is the coupled
  `W₀` dilation.
* `family_principal_weight`: the combined source Mellin weight at the double residue
  `(w, z) = (1, 1/6)` is the base weight times `κ = ∑ cᵢ ρᵢ^(1/3)`.
* `family_main_functional`, `main_functional_mul_principal`: `mellin (·) (1/6 + iv)` applied to the
  combined column profile is `κ · mellin W₁ (1/6 + iv)` for every `v`. Hence
  `Λ_v · S₀ = P · m_v`.

External interpretation (not kernel-checked): `mainFunctional v` is the profile functional of the
rank-one Gram main term. In Xu–Sang (arXiv:2610.17675v2, Prop. 3.1) that functional is
`I(U) = ∫ U(t) t^(-5/6) dt`, and the OAI column profile at height `v` is `U(t) = W₁(t) t^(iv)`.
Under that reading, such a combination cancels the Gram main term at a height carrying
`m_v ≠ 0` exactly when it cancels the reciprocal double-residue signal.
`FTM.ProbeCentering.principal_weight_cancelled` is the two-term case.
-/

namespace FTM.AnchoredCentering

open OAI.SevenEighths.ProbePhysical
open scoped ContDiff

theorem family_weight {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (x w z : ℂ) :
    ∑ i ∈ s, c i * sourceMellinWeight W0 W1 (ρ i * X) (Y / ρ i) Z x w z =
      (∑ i ∈ s, c i * (ρ i : ℂ) ^ (3 / 2 - z - w)) *
        sourceMellinWeight W0 W1 X Y Z x w z := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [FTM.ProbeCentering.scale_change W0 W1 X Y Z (ρ i) hX hY (hρ i hi)]
  ring

/-- The combined principal weight is `κ = ∑ cᵢ ρᵢ^(1/3)` times the base principal weight. -/
theorem family_principal_weight {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (x : ℂ) :
    ∑ i ∈ s, c i * sourceMellinWeight W0 W1 (ρ i * X) (Y / ρ i) Z x 1 (1 / 6) =
      (∑ i ∈ s, c i * (ρ i : ℂ) ^ (1 / 3 : ℂ)) *
        sourceMellinWeight W0 W1 X Y Z x 1 (1 / 6) := by
  rw [family_weight s c ρ hρ W0 W1 X Y Z hX hY x 1 (1 / 6)]
  norm_num

/-- Low-row column profile of the copy `c · I(ρX, Y/ρ, Z)` at separation height `ν`. -/
noncomputable def lowRowCopy (W1 : ℝ → ℂ) (c : ℂ) (ρ ν : ℝ) : ℝ → ℂ :=
  fun r => (c * (ρ : ℂ) ^ ((1 / 2 : ℂ) + ν * Complex.I)) • W1 (ρ * r)

/-- Gram main functional at separation height `ν` (Xu–Sang's `I` on the profile `W₁(t) t^(iν)`). -/
noncomputable def mainFunctional (ν : ℝ) (U : ℝ → ℂ) : ℂ :=
  mellin U (1 / 6 + ν * Complex.I)

theorem copy_main_functional (W1 : ℝ → ℂ) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (ν : ℝ) :
    mainFunctional ν (lowRowCopy W1 c ρ ν) =
      (c * (ρ : ℂ) ^ (1 / 3 : ℂ)) * mainFunctional ν W1 := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  unfold mainFunctional lowRowCopy
  rw [mellin_const_smul (fun r => W1 (ρ * r)), mellin_comp_mul_left W1 _ hρ, smul_eq_mul,
    smul_eq_mul]
  have hpow : (ρ : ℂ) ^ ((1 / 2 : ℂ) + ν * Complex.I) *
      (ρ : ℂ) ^ (-(1 / 6 + ν * Complex.I)) = (ρ : ℂ) ^ (1 / 3 : ℂ) := by
    rw [← Complex.cpow_add _ _ hρc]
    congr 1
    ring
  calc c * (ρ : ℂ) ^ ((1 / 2 : ℂ) + ν * Complex.I) *
        ((ρ : ℂ) ^ (-(1 / 6 + ν * Complex.I)) * mellin W1 (1 / 6 + ν * Complex.I))
      = c * ((ρ : ℂ) ^ ((1 / 2 : ℂ) + ν * Complex.I) *
          (ρ : ℂ) ^ (-(1 / 6 + ν * Complex.I))) * mellin W1 (1 / 6 + ν * Complex.I) := by ring
    _ = _ := by rw [hpow]

theorem copy_mellinConvergent (W1 : ℝ → ℂ) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (ν : ℝ)
    (hW : MellinConvergent W1 (1 / 6 + ν * Complex.I)) :
    MellinConvergent (lowRowCopy W1 c ρ ν) (1 / 6 + ν * Complex.I) := by
  unfold lowRowCopy
  exact ((MellinConvergent.comp_mul_left hρ).mpr hW).const_smul _

/-- **Main functional of an anchored family.** For every height `ν`, the combined low-row profile
has Gram main functional `κ · mellin W₁ (1/6 + iν)` with the same `κ = ∑ cᵢ ρᵢ^(1/3)` as the
principal weight. -/
theorem family_main_functional {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i) (W1 : ℝ → ℂ) (ν : ℝ)
    (hW : MellinConvergent W1 (1 / 6 + ν * Complex.I)) :
    mainFunctional ν (fun r => ∑ i ∈ s, lowRowCopy W1 (c i) (ρ i) ν r) =
      (∑ i ∈ s, c i * (ρ i : ℂ) ^ (1 / 3 : ℂ)) * mainFunctional ν W1 := by
  have hsum : mainFunctional ν (fun r => ∑ i ∈ s, lowRowCopy W1 (c i) (ρ i) ν r) =
      ∑ i ∈ s, mainFunctional ν (lowRowCopy W1 (c i) (ρ i) ν) := by
    unfold mainFunctional mellin
    simp_rw [Finset.smul_sum]
    exact MeasureTheory.integral_finsetSum s fun i hi =>
      copy_mellinConvergent W1 (c i) (hρ i hi) ν hW
  rw [hsum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i hi => copy_main_functional W1 (c i) (hρ i hi) ν

/-- **Exact rejection identity.** At every height `ν`, (main functional of the family) · (base
principal weight) = (principal weight of the family) · (main functional of `W₁`). -/
theorem main_functional_mul_principal {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ s, 0 < ρ i) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (x : ℂ) (ν : ℝ)
    (hW : MellinConvergent (W1 : ℝ → ℂ) (1 / 6 + ν * Complex.I)) :
    mainFunctional ν (fun r => ∑ i ∈ s, lowRowCopy W1 (c i) (ρ i) ν r) *
        sourceMellinWeight W0 W1 X Y Z x 1 (1 / 6) =
      (∑ i ∈ s, c i * sourceMellinWeight W0 W1 (ρ i * X) (Y / ρ i) Z x 1 (1 / 6)) *
        mainFunctional ν W1 := by
  rw [family_main_functional s c ρ hρ W1 ν hW, family_principal_weight s c ρ hρ W0 W1 X Y Z hX hY x]
  ring

/-! ## Link to the actual OAI low-row coefficients

In OAI's separated physical row weight (`physicalRowWeight_low_mellin`), the copy
`I(ρX, Y/ρ, Z)` has the same row scale `lowPhysicalScale` and the same height weight
`mellin W₀ (iv)`. Its coupled `W₀` dilation shows up only as the factor `ρ^(iv)` in the column
coefficient. The lemmas below check, against OAI's own definitions, that copy `i` enters with the
column profile `lowRowCopy W₁ cᵢ ρᵢ v`. -/

theorem lowPhysicalScale_copy (C : CalibrationData) (X Y : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    lowPhysicalScale C (ρ * X) (Y / ρ) = lowPhysicalScale C X Y := by
  unfold lowPhysicalScale
  field_simp

theorem lowAdditiveCoefficient_copy (C : CalibrationData) (W1 : ℝ → ℂ) {Y ρ : ℝ}
    (hY : 0 < Y) (hρ : 0 < ρ) (c : ℂ) (r : PhysicalRowIndex) (v : ℝ) :
    c * lowAdditiveCoefficient C W1 (Y / ρ) r.1 r.2 v =
      lowAdditiveCoefficient C (lowRowCopy W1 c ρ v) Y r.1 r.2 v := by
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hq : (0 : ℝ) ≤ (Ideal.absNorm r.1.val : ℝ) / Y := div_nonneg (Nat.cast_nonneg _) hY.le
  rw [lowAdditiveCoefficient_eq, lowAdditiveCoefficient_eq]
  unfold lowRowCopy
  have h1 : (Ideal.absNorm r.1.val : ℝ) / (Y / ρ) = ρ * ((Ideal.absNorm r.1.val : ℝ) / Y) := by
    field_simp
  rw [h1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hρ.le hq, Complex.ofReal_div]
  have hpow : (ρ : ℂ) ^ ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) =
      (ρ : ℂ) * (ρ : ℂ) ^ (-(1 / 2 : ℂ) + (v : ℂ) * Complex.I) := by
    rw [show (1 / 2 : ℂ) + (v : ℂ) * Complex.I = 1 + (-(1 / 2 : ℂ) + (v : ℂ) * Complex.I) by ring,
      Complex.cpow_add _ _ hρc, Complex.cpow_one]
  rw [smul_eq_mul, hpow]
  field_simp

theorem lowAdditiveCoefficient_sum {ι : Type*} (t : Finset ι) (C : CalibrationData)
    (f : ι → ℝ → ℂ) (Y : ℝ) (r : PhysicalRowIndex) (v : ℝ) :
    lowAdditiveCoefficient C (fun x => ∑ i ∈ t, f i x) Y r.1 r.2 v =
      ∑ i ∈ t, lowAdditiveCoefficient C (f i) Y r.1 r.2 v := by
  simp only [lowAdditiveCoefficient_eq, Finset.mul_sum, Finset.sum_mul]

/-- **Kernel-checked link.** At every height `v`, the family's actual low-row Mellin integrands
add up to the base integrand at the original scales `(X, Y)`, with column profile
`∑ᵢ lowRowCopy W₁ cᵢ ρᵢ v`. -/
theorem lowRowMellinIntegrand_family {ι : Type*} (t : Finset ι) (c : ι → ℂ) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ t, 0 < ρ i) (C : CalibrationData) (W0 W1 Ω : ℝ → ℂ) (X Y : ℝ) (hY : 0 < Y)
    (r : PhysicalRowIndex) (v : ℝ) :
    ∑ i ∈ t, c i * lowRowMellinIntegrand C W0 W1 Ω (ρ i * X) (Y / ρ i) r v =
      lowRowMellinIntegrand C W0 (fun x => ∑ i ∈ t, lowRowCopy W1 (c i) (ρ i) v x) Ω X Y r v := by
  unfold lowRowMellinIntegrand
  rw [lowAdditiveCoefficient_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lowPhysicalScale_copy C X Y (hρ i hi),
    ← lowAdditiveCoefficient_copy C W1 hY (hρ i hi) (c i) r v]
  ring

/-- **The physical family.** OAI's actual physical row weights of the copies `I(ρᵢX, Y/ρᵢ, Z)`,
combined with coefficients `cᵢ`, equal the separated base formula of
`physicalRowWeight_low_mellin` at `(X, Y)` with the height-dependent column profile
`∑ᵢ lowRowCopy W₁ cᵢ ρᵢ v`. -/
theorem physicalRowWeight_family {ι : Type*} (t : Finset ι) (c : ι → ℂ) (ρ : ι → ℝ)
    (hρ : ∀ i ∈ t, 0 < ρ i) (C : CalibrationData) (W0 W1 : ℝ → ℂ)
    (a0 b0 a1 b1 : ℝ) (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hWs : ContDiff ℝ ∞ W0) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (r : PhysicalRowIndex) :
    ∑ i ∈ t, c i * physicalRowWeight C W0 W1 (ρ i * X) (Y / ρ i) r =
      (Real.sqrt (lowPhysicalScale C X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, lowRowMellinIntegrand C W0
          (fun x => ∑ i ∈ t, lowRowCopy W1 (c i) (ρ i) v x)
          (lowOuterCutoff (a0 * a1) (max 1 (b0 * b1))) X Y r v := by
  set Ω := lowOuterCutoff (a0 * a1) (max 1 (b0 * b1)) with hΩdef
  have hΩ : Ω 0 = 0 := lowOuterCutoff_small _ _ (mul_pos ha0 ha1) 0 (by positivity)
  have hcopy : ∀ i ∈ t, c i * physicalRowWeight C W0 W1 (ρ i * X) (Y / ρ i) r =
      (Real.sqrt (lowPhysicalScale C X Y) : ℂ)⁻¹ * (1 / (2 * Real.pi) : ℂ) *
        ∫ v : ℝ, c i * lowRowMellinIntegrand C W0 W1 Ω (ρ i * X) (Y / ρ i) r v := by
    intro i hi
    rw [physicalRowWeight_low_mellin C W0 W1 a0 b0 a1 b1 ha0 ha1 hW0 hW1 hWs (ρ i * X) (Y / ρ i)
      (mul_pos (hρ i hi) hX) (div_pos hY (hρ i hi)) r, lowPhysicalScale_copy C X Y (hρ i hi),
      MeasureTheory.integral_const_mul]
    ring
  rw [Finset.sum_congr rfl hcopy, ← Finset.mul_sum, ← MeasureTheory.integral_finsetSum]
  · congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    exact lowRowMellinIntegrand_family t c ρ hρ C W0 W1 Ω X Y hY r v
  · intro i hi
    exact (lowRowMellinIntegrand_integrable C W0 W1 Ω a0 b0 ha0 hW0 hWs hΩ (ρ i * X) (Y / ρ i)
      (mul_pos (hρ i hi) hX) (div_pos hY (hρ i hi)) r).const_mul (c i)

#print axioms lowAdditiveCoefficient_copy
#print axioms lowRowMellinIntegrand_family
#print axioms physicalRowWeight_family
#print axioms family_weight
#print axioms family_principal_weight
#print axioms copy_main_functional
#print axioms family_main_functional
#print axioms main_functional_mul_principal

end FTM.AnchoredCentering
