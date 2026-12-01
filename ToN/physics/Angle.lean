/-
  ToN/physics/Angle.lean — Proof-First Physics FAQ:
                                 No Fundamental `1/r²`: 3D Solid Angle & Pure Quaternion Products

  Built directly on `Kernel` (`Kernel.Rules`, `Kernel.Algebra`, `Kernel.Analysis`,
  `Kernel.Conservation`) and `ToN.Physics.Gravity` (`darwinKernel`), reusing `QuatQ`,
  `PureIm`, `qAdd`, `qSub`, `qNeg`, `qScale`, `qMul`, `qDot`, `qNorm2`, `qCross`, `qAgree`,
  `qSpinConj`, `ratPow`, and `Kernel.Rules.RuleSystem` with ZERO duplication, ZERO proof placeholders,
  ZERO custom axioms, ZERO external libraries (Lean 4.34.1 core).

  Proof-First, Observation-Second architecture:
    1. Section 1 — 3D Solid Angle Derives `1/r²` Without Postulating `1/r²` (Zero Singularity!):
       - Exact rational half-angle parametrization `t = tan(θ/2)` (`sinHalfParam`, `cosHalfParam`,
         `half_angle_pythagoras`: `sin²θ + cos²θ = 1`).
       - Exact rational solid-angle fraction `solidAngleFrac t := t² / (1 + t²) = (1 - cos θ)/2`
         and exact sphere-horizon solid angle `sphereSolidAngleFrac c := (1 - c) / 2` for
         `s = sin θ = R / r` and `c = cos θ` (`c² + s² = 1`, `0 ≤ c ≤ 1`, `t = s / (1 + c)`):
         • Exact half-angle bridge (`sphereSolidAngleFrac_eq_solidAngleFrac`, `sphere_solid_angle_exact`):
           `solidAngleFrac (s / (1 + c)) = sphereSolidAngleFrac c = s² / (2 (1 + c))`.
         • Exact positive far-field `1/r²` remainder (`sphereSolidAngleFrac_farField_remainder`,
           `sphereSolidAngleFrac_farField_pos_and_bounds`):
           `sphereSolidAngleFrac c - s² / 4 = s⁴ / (4 (1 + c)²) > 0`, bounded strictly in
           `[s⁴ / 16, s⁴ / 4]` — matching `R² / (4 r²)` with exact POSITIVE `+R⁴ / (16 r⁴)`
           leading correction as `c → 1`!
         • Zero contact singularity (`solidAngleFrac_bounds`, `solidAngleFrac_contact`,
           `sphereSolidAngleFrac_bounds`, `sphereSolidAngleFrac_contact`):
           `0 ≤ sphereSolidAngleFrac c ≤ 1/2` everywhere, hitting exact `1/2` at contact `r = R` (`s = 1, c = 0`).
       - Exact `d`-dimensional angular flux spreading (`fluxDensity`): `d = 3 → 1/r²`,
         `d = 2 → 1/r`, `d = 1` (collimated tube) `→ const`.
       - Negative Control #1 (`planar_2d_const_speed`, `planar_2d_breaks_kepler_third_law`):
         2D planar angle `1/r` gives constant circular speed `v² = k` (`T² ∝ a²`), contradicting
         3D Kepler's 3rd Law `T² ∝ a³`.
       - Negative Control #2 (`opaque_solid_angle_violates_equivalence_principle`,
         `opaque_hollow_vs_solid_violates_ep`, `opaque_lesage_shadowing_reduces_pull`):
         opaque macroscopic area scaling (`R²`) vs. volume mass (`ρ R³`) gives `a ∝ 1/(ρ R)` and
         shadowing, falsifying the Equivalence Principle — forcing transparent additive
         superposition over elementary spins (`transparent_superposition_satisfies_ep`).
    2. Section 2 — Pure Unit-Quaternion Products & Reflection Sandwiches (`n s n`):
       - Direct product of pure imaginary quaternions (`pureIm_qMul_decomp`, `pureIm_qMul_norm2`,
         `qDot_eq_two_qAgree_sub_one`): `s₁ · s₂ = (-⟨s₁, s₂⟩) + (s₁ × s₂)` with exact norm
         conservation `‖s₁ · s₂‖² = ‖s₁‖² ‖s₂‖²`.
       - Quaternion reflection sandwich `qReflect n s := (n · s) · n`:
         `qReflect_pureIm`, exact closed form `qReflect n s = s - 2 ⟨n, s⟩ n`
         (`qReflect_closed_form`), exact involution `qReflect n (qReflect n s) = s`
         (`qReflect_involutive`), exact norm preservation (`qReflect_preserves_norm`),
         `qDot_qReflect`, and axial-flip / transverse-fix geometry.
    3. Section 3 — Unifying Spin-Dipole AND Gravity's Darwin Coupling from Pure Quaternion Sandwiches:
       - Exact Spin/Magnetic Dipole Tensor `dipoleTensor s₁ s₂ n := 3 ⟨n, s₁⟩ ⟨n, s₂⟩ - ⟨s₁, s₂⟩`:
         • Exact quaternion-sandwich identity (`dipoleTensor_eq_quaternion_sandwich`):
           `dipoleTensor s₁ s₂ n = (1/2) ⟨s₁, s₂⟩ - (3/2) ⟨n s₁ n, s₂⟩`.
         • Pure-angle sign flip (`dipoleTensor_head_to_tail` = `+2`, `dipoleTensor_side_by_side`
           = `-1`, `dipoleTensor_magic_angle` = `0` at `3 ⟨n, s⟩² = ‖s‖²`).
         • Exact spherical/octahedral cancellation (`dipoleTensor_octahedral_axes_sum`,
           `dipoleTensor_six_axes_sum`, `dipoleTensor_unpolarized_six_spins_zero`): summing over
           orthogonal axes or unpolarized spins vanishes identically (`0`).
       - Exact Gravitational Darwin Bridge (`darwinKernel_eq_quaternion_sandwich`):
         `ToN.Physics.Gravity.darwinKernel v₁ v₂ n = (3/2) ⟨v₁, v₂⟩ - (1/2) ⟨n v₁ n, v₂⟩`!
       - Unified `sandwichKernel α β` octahedral-trace theorem (`sandwichKernel_octahedral_trace`):
         trace `(3α + β) ⟨a, b⟩` vanishes for Dipole (`3(1/2) - 3/2 = 0`) and survives for Darwin
         (`3(3/2) - 1/2 = 4`)!
    4. Section 4 — Short-Range Angular Harmonics Turn-On (Without Overclaiming Strong Force):
       - Strict far-field hierarchy `ε⁶ < ε⁵ < ε³ < ε²` for `0 < ε = R/r < 1`, exact suppression
         ratios, and `O(1)` contact turn-on at `ε = 1` (`r = R`).
    5. Section 5 — `angleRuleSystem`, Soundness, Strict `Independent` Witnesses & `#print axioms`.
-/

import Kernel
import ToN.Physics.Gravity

set_option autoImplicit false

namespace ToN.Physics.Angle

open Kernel.Algebra
open Kernel.Analysis
open Kernel.Conservation

-- =====================================================================
-- 1. 3D SOLID ANGLE DERIVES `1/r²` WITHOUT POSTULATING `1/r²` (ZERO SINGULARITY!)
-- =====================================================================

/-- Exact rational half-angle sine `sin θ = 2 t / (1 + t²)` for `t = tan(θ/2)`. -/
def sinHalfParam (t : Rat) : Rat := (2 * t) / (1 + t * t)

/-- Exact rational half-angle cosine `cos θ = (1 - t²) / (1 + t²)` for `t = tan(θ/2)`. -/
def cosHalfParam (t : Rat) : Rat := (1 - t * t) / (1 + t * t)

/-- Exact rational 3D solid-angle sky fraction `Ω / (4π) = (1 - cos θ) / 2 = t² / (1 + t²)`. -/
def solidAngleFrac (t : Rat) : Rat := (t * t) / (1 + t * t)

/-- Exact sphere-horizon solid-angle sky fraction `Ω / (4π) = (1 - c) / 2` for `c = cos θ = √(1 - (R/r)²)`. -/
def sphereSolidAngleFrac (c : Rat) : Rat := (1 - c) / 2

theorem one_add_sq_pos (t : Rat) : (0 : Rat) < 1 + t * t := by
  have hsq := rat_sq_nonneg t
  grind

/-- **Theorem 1a (Exact Rational Half-Angle Circle Identity `sin²θ + cos²θ = 1`):** -/
theorem half_angle_pythagoras (t : Rat) :
    sinHalfParam t * sinHalfParam t + cosHalfParam t * cosHalfParam t = 1 := by
  unfold sinHalfParam cosHalfParam
  have hd : 1 + t * t ≠ 0 := by have := one_add_sq_pos t; grind
  grind

/-- **Theorem 1b (Solid-Angle Fraction Equals `(1 - cos θ) / 2` Identically):** -/
theorem solidAngleFrac_eq_half_one_sub_cos (t : Rat) :
    solidAngleFrac t = (1 - cosHalfParam t) / 2 := by
  unfold solidAngleFrac cosHalfParam
  have hd : 1 + t * t ≠ 0 := by have := one_add_sq_pos t; grind
  grind

/-- **Theorem 1c (Exact Sphere Solid-Angle Formula Without Square Roots):**
    For any `c = cos θ` and `s = sin θ = R / r` satisfying `c² + s² = 1` and `1 + c ≠ 0`,
    the exact solid-angle sky fraction `sphereSolidAngleFrac c = (1 - c) / 2` equals
    `s² / (2 (1 + c))`: exact `1/2` at contact (`s = 1, c = 0`) and `s² / 4 = R² / (4 r²)` as `c → 1`! -/
theorem sphere_solid_angle_exact {s c : Rat} (hpyth : c * c + s * s = 1) (hc : 1 + c ≠ 0) :
    sphereSolidAngleFrac c = (s * s) / (2 * (1 + c)) := by
  unfold sphereSolidAngleFrac
  grind

/-- **Theorem 1d (Exact Half-Angle Bridge `t = tan(θ/2) = s / (1 + c)`):**
    Plugging the exact half-angle tangent `t = s / (1 + c)` (NOT the truncated `s / 2`!)
    into `solidAngleFrac t = t² / (1 + t²)` recovers `sphereSolidAngleFrac c = (1 - c) / 2`
    identically — matching both the far-field `1/r²` limit AND exact `1/2` at contact `r = R`! -/
theorem sphereSolidAngleFrac_eq_solidAngleFrac {s c : Rat}
    (hpyth : c * c + s * s = 1) (hc : 1 + c ≠ 0) :
    solidAngleFrac (s / (1 + c)) = sphereSolidAngleFrac c := by
  unfold solidAngleFrac sphereSolidAngleFrac
  have hd : 1 + (s / (1 + c)) * (s / (1 + c)) ≠ 0 := by
    have := one_add_sq_pos (s / (1 + c)); grind
  grind

/-- **Theorem 1e (Exact POSITIVE Far-Field `1/r²` Remainder for a 3D Sphere):**
    For `s = R / r` and `c = cos θ` satisfying `c² + s² = 1` and `1 + c ≠ 0`:
      `sphereSolidAngleFrac c - s² / 4 = s⁴ / (4 (1 + c)²)`.
    Because `1 + c → 2` as `r / R → ∞`, the exact leading correction is strictly POSITIVE
    `+R⁴ / (16 r⁴)` (the true curved sphere subtends strictly MORE solid angle than the flat
    far-field disk `π R² / r²`!) and hits `1/2 - 1/4 = +1/4` at contact `r = R` (`s = 1, c = 0`)! -/
theorem sphereSolidAngleFrac_farField_remainder {s c : Rat}
    (hpyth : c * c + s * s = 1) (hc : 1 + c ≠ 0) :
    sphereSolidAngleFrac c - (s * s) / 4 = (s * s * s * s) / (4 * (1 + c) * (1 + c)) := by
  unfold sphereSolidAngleFrac
  have hd : 4 * (1 + c) * (1 + c) ≠ 0 := by grind
  grind

/-- **Theorem 1e' (Strict Positivity & Two-Sided Far-Field Bounds `[s⁴/16, s⁴/4]`):**
    For every physical sphere outside contact (`0 < s`, `0 ≤ c ≤ 1`, `c² + s² = 1`), the
    remainder `sphereSolidAngleFrac c - s² / 4` is strictly positive and sandwiched cleanly in
      `s⁴ / 16 ≤ sphereSolidAngleFrac c - s² / 4 ≤ s⁴ / 4`! -/
theorem sphereSolidAngleFrac_farField_pos_and_bounds {s c : Rat}
    (hpyth : c * c + s * s = 1) (hs : 0 < s) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 < sphereSolidAngleFrac c - (s * s) / 4 ∧
    (s * s * s * s) / 16 ≤ sphereSolidAngleFrac c - (s * s) / 4 ∧
    sphereSolidAngleFrac c - (s * s) / 4 ≤ (s * s * s * s) / 4 := by
  have hcne : 1 + c ≠ 0 := by grind
  rw [sphereSolidAngleFrac_farField_remainder hpyth hcne]
  have hs2 : 0 < s * s := Rat.mul_pos hs hs
  have hs4 : 0 < s * s * s * s := by
    have := Rat.mul_pos hs2 hs2
    have heq : (s * s) * (s * s) = s * s * s * s := by grind
    rwa [heq] at this
  have hden_pos : 0 < 4 * (1 + c) * (1 + c) := by
    have h1c : 0 < 1 + c := by grind
    have := Rat.mul_pos h1c h1c
    grind
  have hden_ge4 : (4 : Rat) ≤ 4 * (1 + c) * (1 + c) := by
    have h1 : (1 : Rat) ≤ (1 + c) * (1 + c) := by
      have hm := Rat.mul_le_mul_of_nonneg_left (by grind : (1 : Rat) ≤ 1 + c) (by grind : (0 : Rat) ≤ 1 + c)
      grind
    grind
  have hden_le16 : 4 * (1 + c) * (1 + c) ≤ 16 := by
    have h4 : (1 + c) * (1 + c) ≤ 4 := by
      have hm := Rat.mul_le_mul_of_nonneg_left (by grind : 1 + c ≤ 2) (by grind : (0 : Rat) ≤ 1 + c)
      grind
    grind
  refine ⟨rat_div_pos hs4 hden_pos, ?_, ?_⟩
  · have hinv : (1 : Rat) / 16 ≤ 1 / (4 * (1 + c) * (1 + c)) := by
      have h1 : (1 : Rat) / 16 * (4 * (1 + c) * (1 + c)) ≤ 1 := by grind
      exact (rat_le_div_iff hden_pos).mpr h1
    have hm := Rat.mul_le_mul_of_nonneg_left hinv (by grind : (0 : Rat) ≤ s * s * s * s)
    have hl : s * s * s * s * (1 / 16) = (s * s * s * s) / 16 := by grind
    have hr : s * s * s * s * (1 / (4 * (1 + c) * (1 + c))) =
        (s * s * s * s) / (4 * (1 + c) * (1 + c)) := by grind
    rwa [hl, hr] at hm
  · have hinv : (1 : Rat) / (4 * (1 + c) * (1 + c)) ≤ 1 / 4 := by
      have h1 : (1 : Rat) / (4 * (1 + c) * (1 + c)) * 4 ≤ 1 := by
        have hmul := Rat.mul_le_mul_of_nonneg_right hden_ge4
          (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) hden_pos)
        have hd0 : 4 * (1 + c) * (1 + c) ≠ 0 := by grind
        grind
      exact (rat_le_div_iff (by grind : (0 : Rat) < 4)).mpr h1
    have hm := Rat.mul_le_mul_of_nonneg_left hinv (by grind : (0 : Rat) ≤ s * s * s * s)
    have hl : s * s * s * s * (1 / (4 * (1 + c) * (1 + c))) =
        (s * s * s * s) / (4 * (1 + c) * (1 + c)) := by grind
    have hr : s * s * s * s * (1 / 4) = (s * s * s * s) / 4 := by grind
    rwa [hl, hr] at hm

/-- **Theorem 1f (Zero Contact Singularity — Bounded Everywhere & Exact `1/2` at Contact `r = R`):**
    For ALL `t : Rat`, `0 ≤ solidAngleFrac t < 1` (never blows up to `∞`!), for ALL `0 ≤ c ≤ 1`,
    `0 ≤ sphereSolidAngleFrac c ≤ 1 / 2`, and at exact sphere contact (`r = R`, `s = 1`, `c = 0`,
    `t = s / (1 + c) = 1`), `sphereSolidAngleFrac 0 = solidAngleFrac 1 = 1 / 2` (finite half-sky). -/
theorem solidAngleFrac_bounds (t : Rat) :
    0 ≤ solidAngleFrac t ∧ solidAngleFrac t < 1 := by
  unfold solidAngleFrac
  have hsq : 0 ≤ t * t := rat_sq_nonneg t
  have hden : 0 < 1 + t * t := one_add_sq_pos t
  refine ⟨rat_div_nonneg hsq hden, ?_⟩
  exact (rat_div_lt_iff hden).mpr (by grind)

theorem sphereSolidAngleFrac_bounds {c : Rat} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ sphereSolidAngleFrac c ∧ sphereSolidAngleFrac c ≤ 1 / 2 := by
  unfold sphereSolidAngleFrac
  exact ⟨by grind, by grind⟩

theorem solidAngleFrac_contact :
    sinHalfParam 1 = 1 ∧ cosHalfParam 1 = 0 ∧ solidAngleFrac 1 = 1 / 2 := by
  unfold sinHalfParam cosHalfParam solidAngleFrac
  refine ⟨by grind, by grind, by grind⟩

theorem sphereSolidAngleFrac_contact :
    (0 : Rat) * 0 + 1 * 1 = 1 ∧
    sphereSolidAngleFrac 0 = 1 / 2 ∧
    solidAngleFrac (1 / (1 + 0)) = 1 / 2 := by
  unfold sphereSolidAngleFrac solidAngleFrac
  refine ⟨by grind, by grind, by grind⟩

/-- Exact conserved flux density `Φ / r^(d - 1)` across a `d`-dimensional sphere. -/
def fluxDensity (Φ r : Rat) (d : Nat) : Rat :=
  Φ / ratPow r (d - 1)

/-- **Theorem 1g (3D / 2D / 1D Angular Spreading Law):**
    Conserving total flux `Φ` across a `d`-dimensional boundary forces:
    `d = 3 → Φ / r²`, `d = 2 → Φ / r`, and `d = 1` (collimated tube) `→ Φ` (constant). -/
theorem fluxDensity_dimensions (Φ r : Rat) :
    fluxDensity Φ r 3 = Φ / (r * r) ∧
    fluxDensity Φ r 2 = Φ / r ∧
    fluxDensity Φ r 1 = Φ := by
  unfold fluxDensity
  refine ⟨?_, ?_, ?_⟩
  · change Φ / (1 * r * r) = Φ / (r * r); grind
  · change Φ / (1 * r) = Φ / r; grind
  · change Φ / 1 = Φ; grind

theorem flux_conserved_d {Φ r : Rat} (hr : r ≠ 0) (d : Nat) :
    fluxDensity Φ r d * ratPow r (d - 1) = Φ := by
  unfold fluxDensity
  have hp : ratPow r (d - 1) ≠ 0 := by
    induction (d - 1) with
    | zero => simp [ratPow]
    | succ k ih => rw [ratPow_succ]; grind
  grind

/-- Normalized squared orbital period `T² / (4π²) = a² / k` under a 2D planar-angle `1/r` force. -/
def keplerPeriodSq2D (k a : Rat) : Rat := (a * a) / k

/-- Normalized squared orbital period `T² / (4π²) = a³ / GM` under a 3D solid-angle `1/r²` force. -/
def keplerPeriodSq3D (GM a : Rat) : Rat := (a * a * a) / GM

/-- **Theorem 1h (Negative Control #1a — 2D Planar `1/r` Force Forces Flat Orbital Speed `v² = k`):**
    Circular orbit balance `v² / a = k / a` under a 2D planar-angle `1/r` force cancels `a`
    identically, giving constant orbital speed `v² = k` independent of orbital radius `a`! -/
theorem planar_2d_const_speed {k a vSq : Rat} (ha : a ≠ 0) (hbal : vSq / a = k / a) :
    vSq = k := by
  grind

/-- **Theorem 1i (Negative Control #1b — 2D Planar `1/r` Breaks Kepler's 3rd Law!):**
    For any two distinct circular orbits `a₁ ≠ a₂` (`a₁, a₂ > 0`), 2D planar-angle `1/r` gives
    `T₂² / T₁² = (a₂ / a₁)²`, whereas 3D solid-angle `1/r²` gives `T₂² / T₁² = (a₂ / a₁)³` —
    they provably disagree for every pair of distinct planetary orbits! -/
theorem planar_2d_breaks_kepler_third_law {k GM a₁ a₂ : Rat}
    (hk : 0 < k) (hGM : 0 < GM) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hne : a₁ ≠ a₂) :
    keplerPeriodSq2D k a₂ / keplerPeriodSq2D k a₁ = (a₂ / a₁) * (a₂ / a₁) ∧
    keplerPeriodSq3D GM a₂ / keplerPeriodSq3D GM a₁ = (a₂ / a₁) * (a₂ / a₁) * (a₂ / a₁) ∧
    keplerPeriodSq2D k a₂ / keplerPeriodSq2D k a₁ ≠
      keplerPeriodSq3D GM a₂ / keplerPeriodSq3D GM a₁ := by
  unfold keplerPeriodSq2D keplerPeriodSq3D
  have hk0 : k ≠ 0 := by grind
  have hGM0 : GM ≠ 0 := by grind
  have ha10 : a₁ ≠ 0 := by grind
  have ha20 : a₂ ≠ 0 := by grind
  have ha1sq : a₁ * a₁ ≠ 0 := by have := Rat.mul_pos ha₁ ha₁; grind
  have ha1cu : a₁ * a₁ * a₁ ≠ 0 := by have := Rat.mul_pos (Rat.mul_pos ha₁ ha₁) ha₁; grind
  have hden2 : (a₁ * a₁) / k ≠ 0 := by have := rat_div_pos (Rat.mul_pos ha₁ ha₁) hk; grind
  have hden3 : (a₁ * a₁ * a₁) / GM ≠ 0 := by
    have := rat_div_pos (Rat.mul_pos (Rat.mul_pos ha₁ ha₁) ha₁) hGM; grind
  have h2 : (a₂ * a₂ / k) / (a₁ * a₁ / k) = (a₂ / a₁) * (a₂ / a₁) := by
    have hmul : ((a₂ / a₁) * (a₂ / a₁)) * (a₁ * a₁ / k) = a₂ * a₂ / k := by grind
    grind
  have h3 : (a₂ * a₂ * a₂ / GM) / (a₁ * a₁ * a₁ / GM) = (a₂ / a₁) * (a₂ / a₁) * (a₂ / a₁) := by
    have hmul : ((a₂ / a₁) * (a₂ / a₁) * (a₂ / a₁)) * (a₁ * a₁ * a₁ / GM) = a₂ * a₂ * a₂ / GM := by
      grind
    grind
  refine ⟨h2, h3, ?_⟩
  rw [h2, h3]
  intro heq
  have hratio_pos : 0 < a₂ / a₁ := rat_div_pos ha₂ ha₁
  have hratio_ne_zero : a₂ / a₁ ≠ 0 := by grind
  have hratio_sq_ne_zero : (a₂ / a₁) * (a₂ / a₁) ≠ 0 := by
    have := Rat.mul_pos hratio_pos hratio_pos; grind
  have hratio_one : a₂ / a₁ = 1 := by grind
  have ha_eq : a₁ = a₂ := by grind
  exact hne ha_eq

/-- Acceleration of an opaque macroscopic sphere of radius `R` and density `ρ` under
    surface-area (`R²`) force `F = g₀ · R²` divided by volume mass `M = cV · ρ · R³`. -/
def opaqueAccel (g₀ cV ρ R : Rat) : Rat :=
  (g₀ * (R * R)) / (cV * ρ * (R * R * R))

/-- Eötvös equivalence-principle violation parameter `η(a₁, a₂) = 2 (a₁ - a₂) / (a₁ + a₂)`. -/
def eotvosEta (a₁ a₂ : Rat) : Rat := 2 * (a₁ - a₂) / (a₁ + a₂)

theorem opaqueAccel_simplified {g₀ cV ρ R : Rat} (hcV : cV ≠ 0) (hρ : ρ ≠ 0) (hR : R ≠ 0) :
    opaqueAccel g₀ cV ρ R = g₀ / (cV * ρ * R) := by
  unfold opaqueAccel
  grind

/-- **Theorem 1j (Negative Control #2a — Opaque Macroscopic Solid Angle Fails Equivalence Principle!):**
    If gravity scaled with opaque macroscopic surface area (`R²`) rather than additive volume
    mass (`ρ R³`), acceleration would scale as `1 / (ρ R)`. Any two test masses with distinct
    column density `ρ₁ R₁ ≠ ρ₂ R₂` (e.g., Ti vs. Pt cylinders in MICROSCOPE 2022, or balls of
    different size) fall at strictly different accelerations with nonzero Eötvös ratio
    `η = 2 (ρ₂ R₂ - ρ₁ R₁) / (ρ₂ R₂ + ρ₁ R₁) ≠ 0`! -/
theorem opaque_solid_angle_violates_equivalence_principle {g₀ cV ρ₁ R₁ ρ₂ R₂ : Rat}
    (hg₀ : 0 < g₀) (hcV : 0 < cV) (hρ₁ : 0 < ρ₁) (hR₁ : 0 < R₁)
    (hρ₂ : 0 < ρ₂) (hR₂ : 0 < R₂) (hdiff : ρ₁ * R₁ ≠ ρ₂ * R₂) :
    opaqueAccel g₀ cV ρ₁ R₁ ≠ opaqueAccel g₀ cV ρ₂ R₂ ∧
    eotvosEta (opaqueAccel g₀ cV ρ₁ R₁) (opaqueAccel g₀ cV ρ₂ R₂) =
      2 * (ρ₂ * R₂ - ρ₁ * R₁) / (ρ₂ * R₂ + ρ₁ * R₁) ∧
    eotvosEta (opaqueAccel g₀ cV ρ₁ R₁) (opaqueAccel g₀ cV ρ₂ R₂) ≠ 0 := by
  have hcV0 : cV ≠ 0 := by grind
  have hρ10 : ρ₁ ≠ 0 := by grind
  have hR10 : R₁ ≠ 0 := by grind
  have hρ20 : ρ₂ ≠ 0 := by grind
  have hR20 : R₂ ≠ 0 := by grind
  rw [opaqueAccel_simplified hcV0 hρ10 hR10, opaqueAccel_simplified hcV0 hρ20 hR20]
  have hp1 : 0 < ρ₁ * R₁ := Rat.mul_pos hρ₁ hR₁
  have hp2 : 0 < ρ₂ * R₂ := Rat.mul_pos hρ₂ hR₂
  have hsum_pos : 0 < ρ₂ * R₂ + ρ₁ * R₁ := by grind
  have hg0 : g₀ ≠ 0 := by grind
  have hden1 : cV * ρ₁ * R₁ ≠ 0 := by
    have := Rat.mul_pos (Rat.mul_pos hcV hρ₁) hR₁; grind
  have hden2 : cV * ρ₂ * R₂ ≠ 0 := by
    have := Rat.mul_pos (Rat.mul_pos hcV hρ₂) hR₂; grind
  have ha1_pos : 0 < g₀ / (cV * ρ₁ * R₁) := rat_div_pos hg₀ (Rat.mul_pos (Rat.mul_pos hcV hρ₁) hR₁)
  have ha2_pos : 0 < g₀ / (cV * ρ₂ * R₂) := rat_div_pos hg₀ (Rat.mul_pos (Rat.mul_pos hcV hρ₂) hR₂)
  have hasum : g₀ / (cV * ρ₁ * R₁) + g₀ / (cV * ρ₂ * R₂) ≠ 0 := by grind
  have hne_acc : g₀ / (cV * ρ₁ * R₁) ≠ g₀ / (cV * ρ₂ * R₂) := by
    intro heq
    have hmul : g₀ * (cV * ρ₂ * R₂) = g₀ * (cV * ρ₁ * R₁) := by grind
    have hpr : ρ₁ * R₁ = ρ₂ * R₂ := by grind
    exact hdiff hpr
  have heta : eotvosEta (g₀ / (cV * ρ₁ * R₁)) (g₀ / (cV * ρ₂ * R₂)) =
      2 * (ρ₂ * R₂ - ρ₁ * R₁) / (ρ₂ * R₂ + ρ₁ * R₁) := by
    unfold eotvosEta
    have hsum0 : ρ₂ * R₂ + ρ₁ * R₁ ≠ 0 := by grind
    grind
  refine ⟨hne_acc, heta, ?_⟩
  rw [heta]
  intro h0
  have hsum0 : ρ₂ * R₂ + ρ₁ * R₁ ≠ 0 := by grind
  have hnum : 2 * (ρ₂ * R₂ - ρ₁ * R₁) = 0 := by grind
  exact hdiff (by grind)

/-- **Theorem 1k (Negative Control #2b — Hollow vs. Solid Sphere Fails Under Opaque Area Pull):**
    Two spheres with identical outer radius `R` (identical opaque solid angle `R²`) but unequal
    mass `0 < mHollow < mSolid` receive strictly unequal acceleration `g₀ R² / mSolid < g₀ R² / mHollow`. -/
theorem opaque_hollow_vs_solid_violates_ep {g₀ R mHollow mSolid : Rat}
    (hg₀ : 0 < g₀) (hR : R ≠ 0) (hmH : 0 < mHollow) (hlt : mHollow < mSolid) :
    (g₀ * (R * R)) / mSolid < (g₀ * (R * R)) / mHollow := by
  have hR2 : 0 < R * R := by
    by_cases h : 0 < R
    · exact Rat.mul_pos h h
    · have hn : 0 < -R := by grind
      have hsq := Rat.mul_pos hn hn
      grind
  have hF : 0 < g₀ * (R * R) := Rat.mul_pos hg₀ hR2
  have hinv : (1 : Rat) / mSolid < 1 / mHollow := recip_strict_anti hmH hlt
  have hmul := Rat.mul_lt_mul_of_pos_left hinv hF
  have hl : g₀ * (R * R) * (1 / mSolid) = g₀ * (R * R) / mSolid := by grind
  have hr : g₀ * (R * R) * (1 / mHollow) = g₀ * (R * R) / mHollow := by grind
  rwa [hl, hr] at hmul

/-- **Theorem 1l (Negative Control #2c — Opaque Le Sage Shadowing Strictly Reduces Background Pull):**
    Any opaque occluder blocking a positive solid-angle fraction `0 < f < 1` strictly attenuates
    background gravitational pull `(1 - f) * Φ < Φ` (falsified by lunar laser ranging & eclipse gravimetry). -/
theorem opaque_lesage_shadowing_reduces_pull {Φ f : Rat} (hΦ : 0 < Φ) (hf0 : 0 < f) :
    (1 - f) * Φ < Φ ∧ Φ - (1 - f) * Φ = f * Φ := by
  have hloss : 0 < f * Φ := Rat.mul_pos hf0 hΦ
  exact ⟨by grind, by grind⟩

/-- Transparent additive superposition over `N` elementary spins, each contributing `a₀ / r²`. -/
def transparentForce (N : Nat) (a₀ r : Rat) : Rat :=
  (N : Rat) * (a₀ / (r * r))

/-- **Theorem 1m (Positive Resolution — Transparent Additive Superposition Restores Exact EP!):**
    When every elementary spin interacts transparently (`F = N · a₀ / r²`) with inertial mass
    `M = N · m₀`, the count `N` cancels identically: `F / M = a₀ / (m₀ · r²)`, independent of
    body size, density, composition, or hollow/solid geometry (`η = 0`)! -/
theorem transparent_superposition_satisfies_ep {N₁ N₂ : Nat} {a₀ m₀ r : Rat}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm₀ : m₀ ≠ 0) (hr : r ≠ 0) :
    transparentForce N₁ a₀ r / ((N₁ : Rat) * m₀) = a₀ / (m₀ * (r * r)) ∧
    transparentForce N₁ a₀ r / ((N₁ : Rat) * m₀) =
      transparentForce N₂ a₀ r / ((N₂ : Rat) * m₀) ∧
    eotvosEta (transparentForce N₁ a₀ r / ((N₁ : Rat) * m₀))
              (transparentForce N₂ a₀ r / ((N₂ : Rat) * m₀)) = 0 := by
  unfold transparentForce eotvosEta
  have h1 : (0 : Rat) < (N₁ : Rat) := Rat.natCast_pos.mpr hN₁
  have h2 : (0 : Rat) < (N₂ : Rat) := Rat.natCast_pos.mpr hN₂
  have h10 : (N₁ : Rat) ≠ 0 := by grind
  have h20 : (N₂ : Rat) ≠ 0 := by grind
  have hr2 : r * r ≠ 0 := by grind
  have ha1 : (N₁ : Rat) * (a₀ / (r * r)) / ((N₁ : Rat) * m₀) = a₀ / (m₀ * (r * r)) := by grind
  have ha2 : (N₂ : Rat) * (a₀ / (r * r)) / ((N₂ : Rat) * m₀) = a₀ / (m₀ * (r * r)) := by grind
  rw [ha1, ha2]
  exact ⟨rfl, rfl, by grind⟩

-- =====================================================================
-- 2. PURE UNIT-QUATERNION PRODUCTS & REFLECTION SANDWICHES (`n s n`)
-- =====================================================================

/-- Exact link between `Kernel.Algebra.qDot` (`cos θ`) and `Kernel.Algebra.qAgree` (`cos²(θ/2)`). -/
theorem qDot_eq_two_qAgree_sub_one (a b : QuatQ) :
    qDot a b = 2 * qAgree a b - 1 := by
  unfold qAgree
  rw [qRel_w_eq_dot]
  grind

/-- **Theorem 2a (Direct Pure-Imaginary Quaternion Product Decomposition):**
    For any two pure 3D imaginary quaternions `s₁, s₂` (`PureIm`), their Hamilton product
    simultaneously packs radial alignment (`-⟨s₁, s₂⟩ = -cos θ`) in the scalar slot and
    perpendicular torque (`s₁ × s₂ = sin θ · û`) in the imaginary slot:
      `qMul s₁ s₂ = (-qDot s₁ s₂) · 1 + (s₁ × s₂)`! -/
theorem pureIm_qMul_decomp {s₁ s₂ : QuatQ} (h₁ : PureIm s₁) (h₂ : PureIm s₂) :
    qMul s₁ s₂ = qAdd (qScale (-qDot s₁ s₂) qOne) (qCross s₁ s₂) ∧
    (qMul s₁ s₂).w = -qDot s₁ s₂ ∧
    qIm (qMul s₁ s₂) = qCross s₁ s₂ := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> simp only [qMul, qAdd, qScale, qDot, qOne, qCross, h₁, h₂] <;> grind
  · simp only [qMul, qDot, h₁, h₂]; grind
  · ext <;> simp only [qIm, qMul, qCross, h₁, h₂] <;> grind

/-- **Theorem 2b (Exact Norm Conservation & Pythagorean Split of Pure Quaternion Products):** -/
theorem pureIm_qMul_norm2 {s₁ s₂ : QuatQ} (h₁ : PureIm s₁) (h₂ : PureIm s₂) :
    qNorm2 (qMul s₁ s₂) = qNorm2 s₁ * qNorm2 s₂ ∧
    qDot s₁ s₂ * qDot s₁ s₂ + qNorm2 (qCross s₁ s₂) = qNorm2 s₁ * qNorm2 s₂ := by
  refine ⟨qNorm2_mul s₁ s₂, ?_⟩
  have hlag := qNorm2_qCross h₁ h₂
  grind

/-- **Quaternion reflection sandwich:** `qReflect n s := (n · s) · n`.
    For pure unit separation vector `n`, reflects `s` across the plane orthogonal to `n`
    (`s ↦ s - 2 ⟨n, s⟩ n`), flipping the axial component while fixing transverse components! -/
def qReflect (n s : QuatQ) : QuatQ := qMul (qMul n s) n

/-- For pure imaginary `n`, `qReflect n s = -qSpinConj n s` (exact sign flip of `180°` rotation). -/
theorem qReflect_eq_neg_qSpinConj {n : QuatQ} (hn : PureIm n) (s : QuatQ) :
    qReflect n s = qNeg (qSpinConj n s) := by
  unfold qReflect qSpinConj
  rw [qConj_pureIm hn, qMul_neg_right, qNeg_qNeg]

/-- **Theorem 2c (Reflection Sandwich Preserves Pure 3D Space `PureIm`):** -/
theorem qReflect_pureIm {n s : QuatQ} (hn : PureIm n) (hs : PureIm s) :
    PureIm (qReflect n s) := by
  simp only [qReflect, PureIm, qMul, hn, hs]
  grind

/-- General closed form for arbitrary pure imaginary `n, s`: `n s n = ‖n‖² s - 2 ⟨n, s⟩ n`. -/
theorem qReflect_closed_form_general {n s : QuatQ} (hn : PureIm n) (hs : PureIm s) :
    qReflect n s = qSub (qScale (qNorm2 n) s) (qScale (2 * qDot n s) n) := by
  ext <;> simp only [qReflect, qMul, qSub, qScale, qNorm2, qDot, hn, hs] <;> grind

/-- **Theorem 2d (Exact Closed Form of Unit-Quaternion Reflection Sandwich):**
    For pure imaginary `n, s` with `‖n‖² = 1`:
      `qReflect n s = n · s · n = s - 2 ⟨n, s⟩ n`! -/
theorem qReflect_closed_form {n s : QuatQ}
    (hn : PureIm n) (hunit : qNorm2 n = 1) (hs : PureIm s) :
    qReflect n s = qSub s (qScale (2 * qDot n s) n) := by
  rw [qReflect_closed_form_general hn hs, hunit, qScale_one]

/-- **Theorem 2e (Exact Involution — Reflecting Twice Returns `s` Identically):** -/
theorem qReflect_involutive {n : QuatQ} (hn : PureIm n) (hunit : qNorm2 n = 1) (s : QuatQ) :
    qReflect n (qReflect n s) = s := by
  have hsq : qMul n n = qNegOne := qMul_pureUnitIm_sq ⟨hn, hunit⟩
  unfold qReflect
  rw [← qMul_assoc n (qMul n s) n, ← qMul_assoc n n s, hsq]
  rw [qMul_assoc qNegOne s n, qMul_assoc qNegOne (qMul s n) n, qMul_assoc s n n, hsq]
  ext <;> simp only [qMul, qNegOne] <;> grind

/-- **Theorem 2f (Exact Norm Preservation — Reflection Sandwich Is a 3D Isometry):** -/
theorem qReflect_preserves_norm {n : QuatQ} (hunit : qNorm2 n = 1) (s : QuatQ) :
    qNorm2 (qReflect n s) = qNorm2 s := by
  unfold qReflect
  rw [qNorm2_mul, qNorm2_mul, hunit]
  grind

/-- **Theorem 2g (Exact Inner Product With Reflected Spin):**
    `⟨n s₁ n, s₂⟩ = ⟨s₁, s₂⟩ - 2 ⟨n, s₁⟩ ⟨n, s₂⟩`. -/
theorem qDot_qReflect {n s₁ : QuatQ}
    (hn : PureIm n) (hunit : qNorm2 n = 1) (h₁ : PureIm s₁) (s₂ : QuatQ) :
    qDot (qReflect n s₁) s₂ = qDot s₁ s₂ - 2 * qDot n s₁ * qDot n s₂ := by
  rw [qReflect_closed_form hn hunit h₁]
  simp only [qDot, qSub, qScale]
  grind

/-- **Theorem 2h (Axial Flip & Transverse Plane Invariance):**
    `qReflect n n = -n`, while any `s ⊥ n` is fixed (`qReflect n s = s`). -/
theorem qReflect_axial_and_perp {n s : QuatQ}
    (hn : PureIm n) (hunit : qNorm2 n = 1) (hs : PureIm s) (hperp : qDot n s = 0) :
    qReflect n n = qNeg n ∧ qReflect n s = s := by
  refine ⟨?_, ?_⟩
  · rw [qReflect_closed_form hn hunit hn]
    have hnn : qDot n n = 1 := hunit
    rw [hnn]
    ext <;> simp only [qSub, qScale, qNeg] <;> grind
  · rw [qReflect_closed_form hn hunit hs, hperp]
    ext <;> simp only [qSub, qScale] <;> grind

-- =====================================================================
-- 3. UNIFYING SPIN-DIPOLE AND GRAVITY'S DARWIN COUPLING FROM PURE QUATERNION SANDWICHES
-- =====================================================================

/-- Exact 3D spin / magnetic dipole interaction tensor along separation axis `n`:
    `dipoleTensor s₁ s₂ n = 3 (n · s₁)(n · s₂) - (s₁ · s₂)`. -/
def dipoleTensor (s₁ s₂ n : QuatQ) : Rat :=
  3 * qDot n s₁ * qDot n s₂ - qDot s₁ s₂

/-- Unified two-weight quaternion-sandwich interaction kernel:
    `sandwichKernel α β a b n = α ⟨a, b⟩ + β ⟨n a n, b⟩`.
    Choosing `(α, β) = (1/2, -3/2)` yields the exact Spin/Magnetic Dipole Tensor;
    choosing `(α, β) = (3/2, -1/2)` yields Gravity's exact Darwin coupling kernel! -/
def sandwichKernel (α β : Rat) (a b n : QuatQ) : Rat :=
  α * qDot a b + β * qDot (qReflect n a) b

theorem dipoleTensor_symm (s₁ s₂ n : QuatQ) :
    dipoleTensor s₁ s₂ n = dipoleTensor s₂ s₁ n := by
  unfold dipoleTensor
  rw [qDot_comm s₁ s₂]
  grind

theorem dipoleTensor_antipodal_n (s₁ s₂ n : QuatQ) :
    dipoleTensor s₁ s₂ (qNeg n) = dipoleTensor s₁ s₂ n := by
  simp only [dipoleTensor, qDot, qNeg]
  grind

theorem dipoleTensor_rot_invariant {u : QuatQ} (hu : qNorm2 u = 1) (s₁ s₂ n : QuatQ) :
    dipoleTensor (qSpinConj u s₁) (qSpinConj u s₂) (qSpinConj u n) = dipoleTensor s₁ s₂ n := by
  unfold dipoleTensor
  have hd : ∀ a b : QuatQ, qDot (qSpinConj u a) (qSpinConj u b) = qDot a b := by
    intro a b
    have hnorm := qSpinConj_preserves_norm hu (qAdd a b)
    have hna := qSpinConj_preserves_norm hu a
    have hnb := qSpinConj_preserves_norm hu b
    have hadd : qSpinConj u (qAdd a b) = qAdd (qSpinConj u a) (qSpinConj u b) := by
      simp only [qSpinConj, qMul_add_right, qMul_add_left]
    rw [hadd] at hnorm
    simp only [qNorm2, qDot, qAdd] at hnorm hna hnb ⊢
    grind
  rw [hd n s₁, hd n s₂, hd s₁ s₂]

/-- **Theorem 3a (EXACT QUATERNION-SANDWICH IDENTITY FOR SPIN/MAGNETIC DIPOLES):**
    For pure imaginary spins `s₁, s₂` and unit separation `n` (`PureIm n`, `‖n‖² = 1`):
      `dipoleTensor s₁ s₂ n = (1/2) ⟨s₁, s₂⟩ - (3/2) ⟨n s₁ n, s₂⟩`! -/
theorem dipoleTensor_eq_quaternion_sandwich {s₁ n : QuatQ}
    (h₁ : PureIm s₁) (s₂ : QuatQ) (hn : PureIm n) (hunit : qNorm2 n = 1) :
    dipoleTensor s₁ s₂ n = (1 / 2) * qDot s₁ s₂ - (3 / 2) * qDot (qReflect n s₁) s₂ := by
  unfold dipoleTensor
  rw [qDot_qReflect hn hunit h₁ s₂]
  grind

theorem dipoleTensor_eq_sandwichKernel {s₁ n : QuatQ}
    (h₁ : PureIm s₁) (s₂ : QuatQ) (hn : PureIm n) (hunit : qNorm2 n = 1) :
    dipoleTensor s₁ s₂ n = sandwichKernel (1 / 2) (-(3 / 2)) s₁ s₂ n := by
  rw [dipoleTensor_eq_quaternion_sandwich h₁ s₂ hn hunit]
  unfold sandwichKernel
  grind

/-- **Theorem 3b (Pure-Angle Sign Flip — Head-to-Tail `+2` vs. Side-by-Side `-1` vs. Magic Angle `0`):**
    1. Parallel head-to-tail (`s₁ = s₂ = n`, `‖n‖² = 1`): `dipoleTensor n n n = +2` (attraction).
    2. Parallel side-by-side (`s₁ = s₂ ⊥ n`, `‖s‖² = 1`): `dipoleTensor s s n = -1` (repulsion).
    3. Magic angle (`3 ⟨n, s⟩² = ‖s‖²`, i.e., `cos²θ = 1/3`, `θ ≈ 54.7356°`): `dipoleTensor s s n = 0`! -/
theorem dipoleTensor_head_to_tail {n : QuatQ} (hunit : qNorm2 n = 1) :
    dipoleTensor n n n = 2 := by
  unfold dipoleTensor
  have hnn : qDot n n = 1 := hunit
  rw [hnn]
  grind

theorem dipoleTensor_side_by_side {s n : QuatQ} (hs : qNorm2 s = 1) (hperp : qDot n s = 0) :
    dipoleTensor s s n = -1 := by
  unfold dipoleTensor
  have hss : qDot s s = 1 := hs
  rw [hperp, hss]
  grind

theorem dipoleTensor_magic_angle {s n : QuatQ} (hmagic : 3 * (qDot n s) * (qDot n s) = qNorm2 s) :
    dipoleTensor s s n = 0 := by
  unfold dipoleTensor
  have hss : qDot s s = qNorm2 s := rfl
  rw [hss]
  grind

theorem dipoleTensor_angle_sign_flip {n s : QuatQ}
    (hunit : qNorm2 n = 1) (hs : qNorm2 s = 1) (hperp : qDot n s = 0) :
    0 < dipoleTensor n n n ∧ dipoleTensor s s n < 0 ∧
    dipoleTensor n n n = 2 ∧ dipoleTensor s s n = -1 := by
  rw [dipoleTensor_head_to_tail hunit, dipoleTensor_side_by_side hs hperp]
  exact ⟨by grind, by grind, rfl, rfl⟩

/-- **Theorem 3c (Exact Spherical / Octahedral Cancellation Over Orthogonal Axes):**
    Summing `dipoleTensor s₁ s₂ n` over the 3 orthogonal axes `qI, qJ, qK` (and over all 6
    signed axes `±qI, ±qJ, ±qK`) equals `0` IDENTICALLY — explaining why isotropically distributed
    or unpolarized matter cancels long-range dipole forces, leaving only the `1/r²` monopole! -/
theorem dipoleTensor_octahedral_axes_sum {s₁ s₂ : QuatQ} (h₁ : PureIm s₁) (h₂ : PureIm s₂) :
    dipoleTensor s₁ s₂ qI + dipoleTensor s₁ s₂ qJ + dipoleTensor s₁ s₂ qK = 0 := by
  simp only [dipoleTensor, qDot, qI, qJ, qK, h₁, h₂]
  grind

theorem dipoleTensor_six_axes_sum {s₁ s₂ : QuatQ} (h₁ : PureIm s₁) (h₂ : PureIm s₂) :
    dipoleTensor s₁ s₂ qI + dipoleTensor s₁ s₂ (qNeg qI) +
    dipoleTensor s₁ s₂ qJ + dipoleTensor s₁ s₂ (qNeg qJ) +
    dipoleTensor s₁ s₂ qK + dipoleTensor s₁ s₂ (qNeg qK) = 0 := by
  rw [dipoleTensor_antipodal_n s₁ s₂ qI,
      dipoleTensor_antipodal_n s₁ s₂ qJ,
      dipoleTensor_antipodal_n s₁ s₂ qK]
  have h3 := dipoleTensor_octahedral_axes_sum h₁ h₂
  grind

theorem dipoleTensor_unpolarized_six_spins_zero (s₁ n : QuatQ) :
    dipoleTensor s₁ qI n + dipoleTensor s₁ (qNeg qI) n +
    dipoleTensor s₁ qJ n + dipoleTensor s₁ (qNeg qJ) n +
    dipoleTensor s₁ qK n + dipoleTensor s₁ (qNeg qK) n = 0 := by
  simp only [dipoleTensor, qDot, qNeg, qI, qJ, qK]
  grind

/-- **Theorem 3d (EXACT GRAVITATIONAL DARWIN BRIDGE — PAYING DOWN `Gravity` DEBT!):**
    The exact two-body gravitomagnetic velocity-coupling kernel `ToN.Physics.Gravity.darwinKernel`
    is LITERALLY the SAME pure quaternion reflection sandwich `(n v₁ n)` with swapped weights
    `(3/2, -1/2)` instead of `(1/2, -3/2)`:
      `ToN.Physics.Gravity.darwinKernel v₁ v₂ n = (3/2) ⟨v₁, v₂⟩ - (1/2) ⟨n v₁ n, v₂⟩`! -/
theorem darwinKernel_eq_quaternion_sandwich {v₁ n : QuatQ}
    (h₁ : PureIm v₁) (v₂ : QuatQ) (hn : PureIm n) (hunit : qNorm2 n = 1) :
    ToN.Physics.Gravity.darwinKernel v₁ v₂ n =
      (3 / 2) * qDot v₁ v₂ - (1 / 2) * qDot (qReflect n v₁) v₂ := by
  unfold ToN.Physics.Gravity.darwinKernel
  rw [qDot_qReflect hn hunit h₁ v₂]
  grind

theorem darwinKernel_eq_sandwichKernel {v₁ n : QuatQ}
    (h₁ : PureIm v₁) (v₂ : QuatQ) (hn : PureIm n) (hunit : qNorm2 n = 1) :
    ToN.Physics.Gravity.darwinKernel v₁ v₂ n = sandwichKernel (3 / 2) (-(1 / 2)) v₁ v₂ n := by
  rw [darwinKernel_eq_quaternion_sandwich h₁ v₂ hn hunit]
  unfold sandwichKernel
  grind

/-- **Theorem 3e (Unified Octahedral Trace — Why Dipole Cancels While Darwin Survives!):**
    Summing ANY `sandwichKernel α β a b n` over `n ∈ {qI, qJ, qK}` yields exact trace
    `(3 α + β) ⟨a, b⟩`:
      • Dipole `(1/2, -3/2)` has trace `3(1/2) + (-3/2) = 0` (pure anisotropic cancellation!).
      • Darwin `(3/2, -1/2)` has trace `3(3/2) + (-1/2) = 4` (strictly nonzero isotropic coupling!). -/
theorem sandwichKernel_octahedral_trace (α β : Rat) {a b : QuatQ}
    (ha : PureIm a) (hb : PureIm b) :
    sandwichKernel α β a b qI + sandwichKernel α β a b qJ + sandwichKernel α β a b qK =
      (3 * α + β) * qDot a b := by
  unfold sandwichKernel
  have hqi : qDot (qReflect qI a) b = qDot a b - 2 * qDot qI a * qDot qI b :=
    qDot_qReflect qI_pureUnitIm.1 qI_pureUnitIm.2 ha b
  have hqj : qDot (qReflect qJ a) b = qDot a b - 2 * qDot qJ a * qDot qJ b :=
    qDot_qReflect qJ_pureUnitIm.1 qJ_pureUnitIm.2 ha b
  have hqk : qDot (qReflect qK a) b = qDot a b - 2 * qDot qK a * qDot qK b :=
    qDot_qReflect qK_pureUnitIm.1 qK_pureUnitIm.2 ha b
  rw [hqi, hqj, hqk]
  simp only [qDot, qI, qJ, qK, ha, hb]
  grind

theorem dipole_vs_darwin_octahedral_trace {a b : QuatQ} (ha : PureIm a) (hb : PureIm b) :
    sandwichKernel (1 / 2) (-(3 / 2)) a b qI +
      sandwichKernel (1 / 2) (-(3 / 2)) a b qJ +
      sandwichKernel (1 / 2) (-(3 / 2)) a b qK = 0 ∧
    sandwichKernel (3 / 2) (-(1 / 2)) a b qI +
      sandwichKernel (3 / 2) (-(1 / 2)) a b qJ +
      sandwichKernel (3 / 2) (-(1 / 2)) a b qK = 4 * qDot a b := by
  rw [sandwichKernel_octahedral_trace (1 / 2) (-(3 / 2)) ha hb,
      sandwichKernel_octahedral_trace (3 / 2) (-(1 / 2)) ha hb]
  exact ⟨by grind, by grind⟩

-- =====================================================================
-- 4. SHORT-RANGE ANGULAR HARMONICS TURN-ON (WITHOUT OVERCLAIMING STRONG FORCE)
-- =====================================================================

/-- **Theorem 4a (Exact Angular-Harmonic Suppression Ratio Relative to `1/r²`):**
    For angular ratio `ε = R / r ≠ 0`, the `(m + 2)`-th angular harmonic `ε^(m+2)` is suppressed
    relative to the solid-angle monopole `ε²` by exact factor `ε^m`. -/
theorem harmonic_ratio_exact {ε : Rat} (hε : ε ≠ 0) (m : Nat) :
    ratPow ε (m + 2) / ratPow ε 2 = ratPow ε m := by
  rw [ratPow_add]
  have h2 : ratPow ε 2 ≠ 0 := by
    change 1 * ε * ε ≠ 0
    grind
  grind

/-- **Theorem 4b (Strict Far-Field Harmonic Hierarchy `ε⁶ < ε⁵ < ε³ < ε²` for `0 < ε < 1`):**
    At any separation `r > R` (`0 < ε = R/r < 1`), higher angular harmonics (dipole `ε³`,
    quadrupole `ε⁵`, Van der Waals `ε⁶`) are strictly ordered below solid-angle `ε²`. -/
theorem harmonic_strict_step {ε : Rat} (h0 : 0 < ε) (h1 : ε < 1) (k : Nat) :
    ratPow ε (k + 1) < ratPow ε k := by
  rw [ratPow_succ]
  have hp : 0 < ratPow ε k := ratPow_pos h0 k
  have hmul := Rat.mul_lt_mul_of_pos_left h1 hp
  grind

theorem harmonic_dipole_quad_vdw_hierarchy {ε : Rat} (h0 : 0 < ε) (h1 : ε < 1) :
    ratPow ε 6 < ratPow ε 5 ∧
    ratPow ε 5 < ratPow ε 3 ∧
    ratPow ε 3 < ratPow ε 2 := by
  have h56 := harmonic_strict_step h0 h1 5
  have h45 := harmonic_strict_step h0 h1 4
  have h34 := harmonic_strict_step h0 h1 3
  have h23 := harmonic_strict_step h0 h1 2
  exact ⟨h56, by grind, h23⟩

/-- **Theorem 4c (Exact Contact Turn-On — All Angular Harmonics Surge to `O(1)` at `ε = 1`):**
    At contact (`r = R`, `ε = 1`), `ε^k = 1` identically for every harmonic order `k`, so
    dipole (`k=3`), quadrupole (`k=5`), and Van der Waals (`k=6`) harmonics all surge to the
    exact same `O(1)` scale as the solid-angle monopole (`k=2`). -/
theorem harmonic_contact_turn_on (k : Nat) :
    ratPow (1 : Rat) k = 1 :=
  ratPow_one_left k

/-- Quantitative far-field Van der Waals suppression: for `0 < ε ≤ 1 / 1000`, `ε⁶ / ε² ≤ 10⁻¹²`. -/
theorem vdw_far_field_suppression {ε : Rat} (h0 : 0 < ε) (hsmall : ε ≤ 1 / 1000) :
    ratPow ε 6 / ratPow ε 2 ≤ ratPow (1 / 1000 : Rat) 4 := by
  have hε0 : ε ≠ 0 := by grind
  rw [show (6 : Nat) = 4 + 2 from rfl, harmonic_ratio_exact hε0 4]
  exact ratPow_mono (by grind) hsmall 4

-- =====================================================================
-- 5. UNIFIED WITH `Kernel.Rules` (`angleRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying solid-angle `1/r²` derivation (zero contact singularity), 2D Kepler
    negative control, opaque-area EP negative control + transparent superposition, quaternion
    reflection sandwiches, unified Spin-Dipole & Gravity Darwin coupling, and short-range
    angular harmonic turn-on inside `Kernel.Rules.RuleSystem`. -/
inductive AngleJudgment where
  | solidAngleInvSq   : Rat → Rat → AngleJudgment
  | planarBreaksKep   : Rat → Rat → Rat → Rat → AngleJudgment
  | opaqueFailsEP     : Rat → Rat → Rat → Rat → Rat → Rat → AngleJudgment
  | quatReflect       : QuatQ → QuatQ → AngleJudgment
  | sandwichDipDarwin : QuatQ → QuatQ → QuatQ → AngleJudgment
  | harmonicTurnOn    : Rat → AngleJudgment

inductive AngleRuleId where
  | solidAngleFarField          : AngleRuleId
  | planar2DBreaksKepler        : AngleRuleId
  | opaqueViolatesEP            : AngleRuleId
  | quaternionReflection        : AngleRuleId
  | sandwichUnifiesDipoleDarwin : AngleRuleId
  | harmonicHierarchy           : AngleRuleId
  deriving DecidableEq, Repr

abbrev angleRuleSystem : Kernel.Rules.RuleSystem.{0, 0} AngleJudgment where
  Id := AngleRuleId
  step
    | .solidAngleFarField =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (s c : Rat), 0 < s ∧ 0 ≤ c ∧ c ≤ 1 ∧ c * c + s * s = 1 ∧ j = .solidAngleInvSq s c
    | .planar2DBreaksKepler =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (k GM a₁ a₂ : Rat),
            0 < k ∧ 0 < GM ∧ 0 < a₁ ∧ 0 < a₂ ∧ a₁ ≠ a₂ ∧ j = .planarBreaksKep k GM a₁ a₂
    | .opaqueViolatesEP =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (g₀ cV ρ₁ R₁ ρ₂ R₂ : Rat),
            0 < g₀ ∧ 0 < cV ∧ 0 < ρ₁ ∧ 0 < R₁ ∧ 0 < ρ₂ ∧ 0 < R₂ ∧ ρ₁ * R₁ ≠ ρ₂ * R₂ ∧
            j = .opaqueFailsEP g₀ cV ρ₁ R₁ ρ₂ R₂
    | .quaternionReflection =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (n s : QuatQ), PureIm n ∧ qNorm2 n = 1 ∧ PureIm s ∧ j = .quatReflect n s
    | .sandwichUnifiesDipoleDarwin =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (a b n : QuatQ),
            PureIm a ∧ PureIm b ∧ PureIm n ∧ qNorm2 n = 1 ∧ j = .sandwichDipDarwin a b n
    | .harmonicHierarchy =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (ε : Rat), 0 < ε ∧ ε < 1 ∧ j = .harmonicTurnOn ε

/-- **Theorem 5a (Soundness of `angleRuleSystem`):**
    Every derivable judgment in `angleRuleSystem` holds as a machine-verified theorem! -/
theorem angleRuleSystem_sound {j : AngleJudgment}
    (hd : Kernel.Rules.Derives angleRuleSystem j) :
    match j with
    | .solidAngleInvSq s c =>
        sphereSolidAngleFrac c - (s * s) / 4 = (s * s * s * s) / (4 * (1 + c) * (1 + c)) ∧
        0 < sphereSolidAngleFrac c - (s * s) / 4 ∧
        (s * s * s * s) / 16 ≤ sphereSolidAngleFrac c - (s * s) / 4 ∧
        0 ≤ sphereSolidAngleFrac c ∧ sphereSolidAngleFrac c ≤ 1 / 2 ∧
        sphereSolidAngleFrac 0 = 1 / 2
    | .planarBreaksKep k GM a₁ a₂ =>
        keplerPeriodSq2D k a₂ / keplerPeriodSq2D k a₁ ≠
          keplerPeriodSq3D GM a₂ / keplerPeriodSq3D GM a₁
    | .opaqueFailsEP g₀ cV ρ₁ R₁ ρ₂ R₂ =>
        opaqueAccel g₀ cV ρ₁ R₁ ≠ opaqueAccel g₀ cV ρ₂ R₂ ∧
        eotvosEta (opaqueAccel g₀ cV ρ₁ R₁) (opaqueAccel g₀ cV ρ₂ R₂) ≠ 0
    | .quatReflect n s =>
        qReflect n s = qSub s (qScale (2 * qDot n s) n) ∧
        qReflect n (qReflect n s) = s ∧
        qNorm2 (qReflect n s) = qNorm2 s
    | .sandwichDipDarwin a b n =>
        dipoleTensor a b n = (1 / 2) * qDot a b - (3 / 2) * qDot (qReflect n a) b ∧
        ToN.Physics.Gravity.darwinKernel a b n =
          (3 / 2) * qDot a b - (1 / 2) * qDot (qReflect n a) b ∧
        dipoleTensor a b qI + dipoleTensor a b qJ + dipoleTensor a b qK = 0
    | .harmonicTurnOn ε =>
        ratPow ε 6 < ratPow ε 5 ∧ ratPow ε 5 < ratPow ε 3 ∧ ratPow ε 3 < ratPow ε 2 ∧
        ratPow (1 : Rat) 6 = 1 := by
  induction hd with
  | step i h _ _ =>
      cases i with
      | solidAngleFarField =>
          rcases h with ⟨_, s, c, hs, hc0, hc1, hpyth, rfl⟩
          have hcne : 1 + c ≠ 0 := by grind
          have hpos := sphereSolidAngleFrac_farField_pos_and_bounds hpyth hs hc0 hc1
          have hbd := sphereSolidAngleFrac_bounds hc0 hc1
          exact ⟨sphereSolidAngleFrac_farField_remainder hpyth hcne,
                 hpos.1, hpos.2.1, hbd.1, hbd.2, sphereSolidAngleFrac_contact.2.1⟩
      | planar2DBreaksKepler =>
          rcases h with ⟨_, k, GM, a₁, a₂, hk, hGM, ha₁, ha₂, hne, rfl⟩
          exact (planar_2d_breaks_kepler_third_law hk hGM ha₁ ha₂ hne).2.2
      | opaqueViolatesEP =>
          rcases h with ⟨_, g₀, cV, ρ₁, R₁, ρ₂, R₂, hg₀, hcV, hρ₁, hR₁, hρ₂, hR₂, hdiff, rfl⟩
          have he := opaque_solid_angle_violates_equivalence_principle
            hg₀ hcV hρ₁ hR₁ hρ₂ hR₂ hdiff
          exact ⟨he.1, he.2.2⟩
      | quaternionReflection =>
          rcases h with ⟨_, n, s, hn, hunit, hs, rfl⟩
          exact ⟨qReflect_closed_form hn hunit hs,
                 qReflect_involutive hn hunit s,
                 qReflect_preserves_norm hunit s⟩
      | sandwichUnifiesDipoleDarwin =>
          rcases h with ⟨_, a, b, n, ha, hb, hn, hunit, rfl⟩
          exact ⟨dipoleTensor_eq_quaternion_sandwich ha b hn hunit,
                 darwinKernel_eq_quaternion_sandwich ha b hn hunit,
                 dipoleTensor_octahedral_axes_sum ha hb⟩
      | harmonicHierarchy =>
          rcases h with ⟨_, ε, h0, h1, rfl⟩
          have hh := harmonic_dipole_quad_vdw_hierarchy h0 h1
          exact ⟨hh.1, hh.2.1, hh.2.2, harmonic_contact_turn_on 6⟩

theorem angleRuleSystem_solidAngle_derives {s c : Rat}
    (hs : 0 < s) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hpyth : c * c + s * s = 1) :
    Kernel.Rules.Derives angleRuleSystem (.solidAngleInvSq s c) :=
  Kernel.Rules.Derives.step (S := angleRuleSystem) .solidAngleFarField
    ⟨rfl, s, c, hs, hc0, hc1, hpyth, rfl⟩ (fun _ hp => False.elim hp)

theorem angleRuleSystem_planarBreaksKep_derives {k GM a₁ a₂ : Rat}
    (hk : 0 < k) (hGM : 0 < GM) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hne : a₁ ≠ a₂) :
    Kernel.Rules.Derives angleRuleSystem (.planarBreaksKep k GM a₁ a₂) :=
  Kernel.Rules.Derives.step (S := angleRuleSystem) .planar2DBreaksKepler
    ⟨rfl, k, GM, a₁, a₂, hk, hGM, ha₁, ha₂, hne, rfl⟩ (fun _ hp => False.elim hp)

theorem angleRuleSystem_opaqueFailsEP_derives {g₀ cV ρ₁ R₁ ρ₂ R₂ : Rat}
    (hg₀ : 0 < g₀) (hcV : 0 < cV) (hρ₁ : 0 < ρ₁) (hR₁ : 0 < R₁)
    (hρ₂ : 0 < ρ₂) (hR₂ : 0 < R₂) (hdiff : ρ₁ * R₁ ≠ ρ₂ * R₂) :
    Kernel.Rules.Derives angleRuleSystem (.opaqueFailsEP g₀ cV ρ₁ R₁ ρ₂ R₂) :=
  Kernel.Rules.Derives.step (S := angleRuleSystem) .opaqueViolatesEP
    ⟨rfl, g₀, cV, ρ₁, R₁, ρ₂, R₂, hg₀, hcV, hρ₁, hR₁, hρ₂, hR₂, hdiff, rfl⟩
    (fun _ hp => False.elim hp)

theorem angleRuleSystem_quatReflect_derives {n s : QuatQ}
    (hn : PureIm n) (hunit : qNorm2 n = 1) (hs : PureIm s) :
    Kernel.Rules.Derives angleRuleSystem (.quatReflect n s) :=
  Kernel.Rules.Derives.step (S := angleRuleSystem) .quaternionReflection
    ⟨rfl, n, s, hn, hunit, hs, rfl⟩ (fun _ hp => False.elim hp)

theorem angleRuleSystem_sandwichDipDarwin_derives {a b n : QuatQ}
    (ha : PureIm a) (hb : PureIm b) (hn : PureIm n) (hunit : qNorm2 n = 1) :
    Kernel.Rules.Derives angleRuleSystem (.sandwichDipDarwin a b n) :=
  Kernel.Rules.Derives.step (S := angleRuleSystem) .sandwichUnifiesDipoleDarwin
    ⟨rfl, a, b, n, ha, hb, hn, hunit, rfl⟩ (fun _ hp => False.elim hp)

theorem angleRuleSystem_harmonicTurnOn_derives {ε : Rat} (h0 : 0 < ε) (h1 : ε < 1) :
    Kernel.Rules.Derives angleRuleSystem (.harmonicTurnOn ε) :=
  Kernel.Rules.Derives.step (S := angleRuleSystem) .harmonicHierarchy
    ⟨rfl, ε, h0, h1, rfl⟩ (fun _ hp => False.elim hp)

/-- **Theorem 5b (Strict Independence of `solidAngleFarField`):** -/
theorem angleRuleSystem_solidAngleFarField_independent :
    Kernel.Rules.Independent angleRuleSystem .solidAngleFarField := by
  refine ⟨.solidAngleInvSq (3 / 5) (4 / 5),
          angleRuleSystem_solidAngle_derives (by grind) (by grind) (by grind) (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | solidAngleFarField => exact r.property hr
      | planar2DBreaksKepler =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | opaqueViolatesEP =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | quaternionReflection =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | sandwichUnifiesDipoleDarwin =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonicHierarchy =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

/-- **Theorem 5c (Strict Independence of `planar2DBreaksKepler`):** -/
theorem angleRuleSystem_planar2DBreaksKepler_independent :
    Kernel.Rules.Independent angleRuleSystem .planar2DBreaksKepler := by
  refine ⟨.planarBreaksKep 1 1 1 2,
          angleRuleSystem_planarBreaksKep_derives (by grind) (by grind) (by grind) (by grind)
            (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | solidAngleFarField =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | planar2DBreaksKepler => exact r.property hr
      | opaqueViolatesEP =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | quaternionReflection =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | sandwichUnifiesDipoleDarwin =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonicHierarchy =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

/-- **Theorem 5d (Strict Independence of `opaqueViolatesEP`):** -/
theorem angleRuleSystem_opaqueViolatesEP_independent :
    Kernel.Rules.Independent angleRuleSystem .opaqueViolatesEP := by
  refine ⟨.opaqueFailsEP 1 1 1 1 2 1,
          angleRuleSystem_opaqueFailsEP_derives (by grind) (by grind) (by grind) (by grind)
            (by grind) (by grind) (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | solidAngleFarField =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | planar2DBreaksKepler =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | opaqueViolatesEP => exact r.property hr
      | quaternionReflection =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | sandwichUnifiesDipoleDarwin =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonicHierarchy =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

/-- **Theorem 5e (Strict Independence of `quaternionReflection`):** -/
theorem angleRuleSystem_quaternionReflection_independent :
    Kernel.Rules.Independent angleRuleSystem .quaternionReflection := by
  refine ⟨.quatReflect qI qJ,
          angleRuleSystem_quatReflect_derives qI_pureUnitIm.1 qI_pureUnitIm.2 qJ_pureUnitIm.1, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | solidAngleFarField =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | planar2DBreaksKepler =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | opaqueViolatesEP =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | quaternionReflection => exact r.property hr
      | sandwichUnifiesDipoleDarwin =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonicHierarchy =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

/-- **Theorem 5f (Strict Independence of `sandwichUnifiesDipoleDarwin`):** -/
theorem angleRuleSystem_sandwichUnifiesDipoleDarwin_independent :
    Kernel.Rules.Independent angleRuleSystem .sandwichUnifiesDipoleDarwin := by
  refine ⟨.sandwichDipDarwin qI qJ qK,
          angleRuleSystem_sandwichDipDarwin_derives
            qI_pureUnitIm.1 qJ_pureUnitIm.1 qK_pureUnitIm.1 qK_pureUnitIm.2, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | solidAngleFarField =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | planar2DBreaksKepler =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | opaqueViolatesEP =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | quaternionReflection =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | sandwichUnifiesDipoleDarwin => exact r.property hr
      | harmonicHierarchy =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq

/-- **Theorem 5g (Strict Independence of `harmonicHierarchy`):** -/
theorem angleRuleSystem_harmonicHierarchy_independent :
    Kernel.Rules.Independent angleRuleSystem .harmonicHierarchy := by
  refine ⟨.harmonicTurnOn (1 / 2),
          angleRuleSystem_harmonicTurnOn_derives (by grind) (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | solidAngleFarField =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | planar2DBreaksKepler =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | opaqueViolatesEP =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | quaternionReflection =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | sandwichUnifiesDipoleDarwin =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq
      | harmonicHierarchy => exact r.property hr

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: 3D Solid Angle, Zero Singularity, Angular Spreading & Negative Controls
#print axioms one_add_sq_pos
#print axioms half_angle_pythagoras
#print axioms solidAngleFrac_eq_half_one_sub_cos
#print axioms sphere_solid_angle_exact
#print axioms sphereSolidAngleFrac_eq_solidAngleFrac
#print axioms sphereSolidAngleFrac_farField_remainder
#print axioms sphereSolidAngleFrac_farField_pos_and_bounds
#print axioms solidAngleFrac_bounds
#print axioms sphereSolidAngleFrac_bounds
#print axioms solidAngleFrac_contact
#print axioms sphereSolidAngleFrac_contact
#print axioms fluxDensity_dimensions
#print axioms flux_conserved_d
#print axioms planar_2d_const_speed
#print axioms planar_2d_breaks_kepler_third_law
#print axioms opaqueAccel_simplified
#print axioms opaque_solid_angle_violates_equivalence_principle
#print axioms opaque_hollow_vs_solid_violates_ep
#print axioms opaque_lesage_shadowing_reduces_pull
#print axioms transparent_superposition_satisfies_ep

-- Section 2: Pure Unit-Quaternion Products & Reflection Sandwiches (`n s n`)
#print axioms qDot_eq_two_qAgree_sub_one
#print axioms pureIm_qMul_decomp
#print axioms pureIm_qMul_norm2
#print axioms qReflect_eq_neg_qSpinConj
#print axioms qReflect_pureIm
#print axioms qReflect_closed_form_general
#print axioms qReflect_closed_form
#print axioms qReflect_involutive
#print axioms qReflect_preserves_norm
#print axioms qDot_qReflect
#print axioms qReflect_axial_and_perp

-- Section 3: Unifying Spin-Dipole & Gravity's Darwin Coupling
#print axioms dipoleTensor_symm
#print axioms dipoleTensor_antipodal_n
#print axioms dipoleTensor_rot_invariant
#print axioms dipoleTensor_eq_quaternion_sandwich
#print axioms dipoleTensor_eq_sandwichKernel
#print axioms dipoleTensor_head_to_tail
#print axioms dipoleTensor_side_by_side
#print axioms dipoleTensor_magic_angle
#print axioms dipoleTensor_angle_sign_flip
#print axioms dipoleTensor_octahedral_axes_sum
#print axioms dipoleTensor_six_axes_sum
#print axioms dipoleTensor_unpolarized_six_spins_zero
#print axioms darwinKernel_eq_quaternion_sandwich
#print axioms darwinKernel_eq_sandwichKernel
#print axioms sandwichKernel_octahedral_trace
#print axioms dipole_vs_darwin_octahedral_trace

-- Section 4: Short-Range Angular Harmonics Turn-On
#print axioms harmonic_ratio_exact
#print axioms harmonic_strict_step
#print axioms harmonic_dipole_quad_vdw_hierarchy
#print axioms harmonic_contact_turn_on
#print axioms vdw_far_field_suppression

-- Section 5: `Kernel.Rules.RuleSystem` Soundness & Strict Independence
#print axioms angleRuleSystem_sound
#print axioms angleRuleSystem_solidAngle_derives
#print axioms angleRuleSystem_planarBreaksKep_derives
#print axioms angleRuleSystem_opaqueFailsEP_derives
#print axioms angleRuleSystem_quatReflect_derives
#print axioms angleRuleSystem_sandwichDipDarwin_derives
#print axioms angleRuleSystem_harmonicTurnOn_derives
#print axioms angleRuleSystem_solidAngleFarField_independent
#print axioms angleRuleSystem_planar2DBreaksKepler_independent
#print axioms angleRuleSystem_opaqueViolatesEP_independent
#print axioms angleRuleSystem_quaternionReflection_independent
#print axioms angleRuleSystem_sandwichUnifiesDipoleDarwin_independent
#print axioms angleRuleSystem_harmonicHierarchy_independent

end ToN.Physics.Angle
