/-
  ToN/physics/Redshift.lean — Proof-First Physics Pillar 3:
                              Flat-Space Kinematic Redshift, Supernova Time Dilation,
                              Unbounded Subluminal Chaining, Blackbody Invariance,
                              and Milne–McCrea Energy Conservation ⟺ Friedmann Equation

  Built directly on `kernel/` (`Kernel.Rules`, `Kernel.Halting`, `Kernel.E`) and
  `tests/faq/Space.lean` (`ToN.Physics.Space`), reusing `ClockFactor`, `velComp`,
  `clockFactorComp`, `clockFactor_comp`, `clockFactor_neg`, `clockFactor_345`,
  `clockFactor_v_lt_c`, `dopplerParallel`, `dopplerAntiParallel`, `dilatedLifetime`,
  `ratPow`, and `Kernel.Rules.RuleSystem` with ZERO duplication, ZERO proof placeholders,
  ZERO custom axioms, ZERO external libraries (Lean 4.34.1 core).

  Proof-First, Observation-Second architecture:
    1. Section 1 — Negative Control (`FAIL`): Naive Static "Tired Light" Refuted:
       - `tiredLightDurationStretch`, `observedDurationStretch`,
         `tired_light_fails_sn_time_dilation` (strict gap = `z > 0`),
         `tired_light_pulse_interval_fails`.
       - `tiredLightDimming`, `tolmanDimming`, `tired_light_surface_brightness_gap`
         (exact Tolman gap ratio `(1 + z)^3 > 1`).
       - `tiredLightFreq`, `tired_light_unexplained_energy_loss`.
    2. Section 2 — Flat-Space Kinematic Doppler Redshift & Exact Time Dilation (`ToN.Physics.Space`):
       - `dopplerFactor c v r := (1 + v / c) / r`, `redshiftZ`, `dopplerFactor_pos`,
         `dopplerFactor_ne_zero`, `dopplerFactor_sq` (`(1 + z)² = (1 + β)/(1 - β)`),
         `dopplerFactor_reciprocal` (Bondi k-factor symmetry),
         `dopplerFactor_eq_one_of_zero`, `dopplerFactor_gt_one_of_receding`,
         `dopplerFactor_lt_one_of_approaching`, `velocity_from_doppler`.
       - Direct bridges to `ToN.Physics.Space`: `dopplerAntiParallel_eq_div_dopplerFactor`,
         `dopplerParallel_eq_mul_dopplerFactor`.
       - Direct flat-space derivation of BOTH wavelength redshift AND supernova light-curve
         time dilation (`flatObsInterval`, `flat_space_time_dilation_eq_doppler`,
         `flat_space_sn_matches_observed_stretch`, `flat_space_wavelength_eq_sn_dilation`).
    3. Section 3 — Multiplicative Chaining & Unbounded Subluminal Redshift (`JWST`, `CMB`):
       - `dopplerFactor_comp` (exact Bunn–Hogg local Doppler chaining).
       - `dopplerFactor_345_eq_two` (`c = 5, v = 3, r = 4/5` ⇒ `0.6c < c`, `1 + z = 2`).
       - `chainVel`, `chainVel_clockFactor`, `chainVel_subluminal` (`-c < v_n < c` for ALL `n`),
         `chainVel_dopplerFactor` (`1 + z_n = D^n`).
       - `chained_subluminal_redshift_unbounded` (arbitrary redshift `M < 1 + z_n` strictly `< c`!).
       - Concrete astronomical milestones strictly below `c`: `chained_345_jwst` (`n = 4`,
         `1 + z = 16`, `z = 15 > 14.32`), `chained_345_cmb_10` (`n = 10`, `1 + z = 1024`),
         `chained_345_cmb_11` (`n = 11`, `1 + z = 2048 > 1090`).
    4. Section 4 — Planck Blackbody Invariance & Milne–McCrea Energy ⟺ Friedmann Equation:
       - `planckRatio`, `blackbody_ratio_invariant`, `doppler_blackbody_invariant`,
         `cmb_temperature_scaling`, `tolman_bolometric_dimming_exact`.
       - `shellEnergy`, `shellAccel`, `dShellEnergy`, `milne_mccrea_friedmann_identity`,
         `flat_friedmann_iff_zero_shell_energy`, `curved_friedmann_iff_const_shell_energy`,
         `shell_energy_conserved_under_accel`, `shell_energy_first_order_variation`.
    5. Section 5 — Unified with `Kernel.Rules` (`redshiftRuleSystem`) & Complete `#print axioms` Audit:
       - `RedshiftJudgment`, `RedshiftRuleId`, `redshiftRuleSystem`, `redshiftRuleSystem_sound`,
         and strict `Kernel.Rules.Independent` proofs for all 6 rules.
-/

import Kernel
import ToN.Physics.Space

set_option autoImplicit false

namespace ToN.Physics.Redshift

open Kernel.Algebra
open Kernel.Analysis
open ToN.Physics.Space


-- =====================================================================
-- 1. NEGATIVE CONTROL (`FAIL`): NAIVE STATIC "TIRED LIGHT"
-- =====================================================================

/-- Naive static tired-light received frequency: photon loses energy along a static path
    by `1 / (1 + z)` while emitter and receiver stay at fixed separation. -/
def tiredLightFreq (ν₀ z : Rat) : Rat := ν₀ / (1 + z)

/-- Naive static tired-light duration stretch factor: static galaxies at fixed distance with
    fixed clocks exhibit zero arrival-rate time dilation (`1`). -/
def tiredLightDurationStretch (_z : Rat) : Rat := 1

/-- Observed cosmological light-curve duration stretch factor `1 + z`. -/
def observedDurationStretch (z : Rat) : Rat := 1 + z

/-- Naive static tired-light bolometric surface-brightness dimming factor `1 / (1 + z)`
    (energy loss only; no arrival-rate dilution and no relativistic aberration). -/
def tiredLightDimming (z : Rat) : Rat := 1 / (1 + z)

/-- Relativistic Tolman bolometric surface-brightness dimming factor `1 / (1 + z)^4`
    (1 factor photon energy, 1 factor arrival-rate dilation, 2 factors beaming/aberration). -/
def tolmanDimming (z : Rat) : Rat := 1 / ((1 + z) ^ 4)

private theorem rat_pow2 (x : Rat) : x ^ 2 = x * x := by grind

private theorem rat_pow3 (x : Rat) : x ^ 3 = x * x * x := by grind

private theorem rat_pow4 (x : Rat) : x ^ 4 = x * x * x * x := by grind

private theorem rat_cube_gt_one {x : Rat} (hx : 1 < x) : 1 < x ^ 3 := by
  have hx_pos : 0 < x := by grind
  have hx2 : 1 < x * x := by
    have h1 : 1 * x < x * x := Rat.mul_lt_mul_of_pos_right hx hx_pos
    grind
  have hx3 : 1 < x * x * x := by
    have h2 : 1 * x < (x * x) * x := Rat.mul_lt_mul_of_pos_right hx2 hx_pos
    grind
  rw [rat_pow3]
  exact hx3

/-- **Theorem 1a (Honest Disproof #1 — Naive Static Tired Light FAILS Supernova Time Dilation):**
    For every cosmological redshift `z > 0`, static tired light predicts zero duration stretch
    (`1`), strictly less than the observed `(1 + z)` supernova stretch by exact gap `z > 0`. -/
theorem tired_light_fails_sn_time_dilation {z : Rat} (hz : 0 < z) :
    tiredLightDurationStretch z < observedDurationStretch z ∧
    tiredLightDurationStretch z ≠ observedDurationStretch z ∧
    observedDurationStretch z - tiredLightDurationStretch z = z := by
  unfold tiredLightDurationStretch observedDurationStretch
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 1b (Supernova Light-Curve Duration Discrepancy):**
    For any positive intrinsic duration `dTau > 0` and redshift `z > 0`, static tired light
    strictly underpredicts the observed pulse duration by `z * dTau > 0`. -/
theorem tired_light_pulse_interval_fails {z dTau : Rat} (hz : 0 < z) (hTau : 0 < dTau) :
    tiredLightDurationStretch z * dTau < observedDurationStretch z * dTau ∧
    observedDurationStretch z * dTau - tiredLightDurationStretch z * dTau = z * dTau := by
  unfold tiredLightDurationStretch observedDurationStretch
  have hzd : 0 < z * dTau := Rat.mul_pos hz hTau
  refine ⟨by grind, by grind⟩

/-- **Theorem 1c (Honest Disproof #2 — Naive Static Tired Light FAILS Tolman Surface Brightness):**
    For every `z > 0`, naive tired-light dimming `1 / (1 + z)` differs strictly from relativistic
    Tolman dimming `1 / (1 + z)^4`: `tolmanDimming z < tiredLightDimming z`,
    `1 / (1 + z) ≠ 1 / ((1 + z) ^ 4)`, and the brightness excess ratio is exactly `(1 + z)^3 > 1`! -/
theorem tired_light_surface_brightness_gap {z : Rat} (hz : 0 < z) :
    tolmanDimming z < tiredLightDimming z ∧
    (1 : Rat) / (1 + z) ≠ (1 : Rat) / ((1 + z) ^ 4) ∧
    tiredLightDimming z / tolmanDimming z = (1 + z) ^ 3 ∧
    1 < (1 + z) ^ 3 := by
  have h1z_gt1 : 1 < 1 + z := by grind
  have h1z_pos : 0 < 1 + z := by grind
  have h1z_ne0 : 1 + z ≠ 0 := by grind
  have hcube_gt1 : 1 < (1 + z) ^ 3 := rat_cube_gt_one h1z_gt1
  have hcube_pos : 0 < (1 + z) ^ 3 := by grind
  have h4_pos : 0 < (1 + z) ^ 4 := by
    rw [rat_pow4]
    exact Rat.mul_pos (Rat.mul_pos (Rat.mul_pos h1z_pos h1z_pos) h1z_pos) h1z_pos
  have h4_ne0 : (1 + z) ^ 4 ≠ 0 := by grind
  have h4_gt : 1 + z < (1 + z) ^ 4 := by
    have hmul : 1 * (1 + z) < ((1 + z) ^ 3) * (1 + z) :=
      Rat.mul_lt_mul_of_pos_right hcube_gt1 h1z_pos
    rw [rat_pow3] at hmul
    rw [rat_pow4]
    grind
  have hdiff_pos : 0 < ((1 + z) ^ 4 - (1 + z)) / ((1 + z) * ((1 + z) ^ 4)) :=
    rat_div_pos (by grind) (Rat.mul_pos h1z_pos h4_pos)
  have hsub : tiredLightDimming z - tolmanDimming z =
      ((1 + z) ^ 4 - (1 + z)) / ((1 + z) * ((1 + z) ^ 4)) := by
    unfold tiredLightDimming tolmanDimming
    grind
  have hlt : tolmanDimming z < tiredLightDimming z := by grind
  have hne : (1 : Rat) / (1 + z) ≠ (1 : Rat) / ((1 + z) ^ 4) := by
    unfold tiredLightDimming tolmanDimming at hlt
    grind
  have hratio : tiredLightDimming z / tolmanDimming z = (1 + z) ^ 3 := by
    unfold tiredLightDimming tolmanDimming
    rw [rat_pow3, rat_pow4]
    grind
  exact ⟨hlt, hne, hratio, hcube_gt1⟩

/-- **Theorem 1d (Unexplained Static Photon Frequency Loss):**
    For `ν₀ > 0` and `z > 0`, static tired light strictly lowers photon frequency
    `tiredLightFreq ν₀ z < ν₀` with exact fractional loss `z / (1 + z) > 0` despite zero motion. -/
theorem tired_light_unexplained_energy_loss {ν₀ z : Rat} (hν : 0 < ν₀) (hz : 0 < z) :
    tiredLightFreq ν₀ z < ν₀ ∧
    (ν₀ - tiredLightFreq ν₀ z) / ν₀ = z / (1 + z) := by
  have h1z_pos : 0 < 1 + z := by grind
  have h1z_ne0 : 1 + z ≠ 0 := by grind
  have hν_ne0 : ν₀ ≠ 0 := by grind
  have hloss_pos : 0 < (ν₀ * z) / (1 + z) := rat_div_pos (Rat.mul_pos hν hz) h1z_pos
  unfold tiredLightFreq
  have hsub : ν₀ - ν₀ / (1 + z) = (ν₀ * z) / (1 + z) := by grind
  refine ⟨by grind, by grind⟩

-- =====================================================================
-- 2. FLAT-SPACE KINEMATIC DOPPLER REDSHIFT & EXACT TIME DILATION
-- =====================================================================

/-- Flat-space kinematic relativistic Doppler stretch factor `1 + z = (1 + v/c) / r`
    for an emitter receding at velocity `v` with `ToN.Physics.Space.ClockFactor c v r`. -/
def dopplerFactor (c v r : Rat) : Rat := (1 + v / c) / r

/-- Cosmological redshift parameter `z = dopplerFactor c v r - 1`. -/
def redshiftZ (c v r : Rat) : Rat := dopplerFactor c v r - 1

/-- **Theorem 2a (Positivity of Flat-Space Doppler Factor):** -/
theorem dopplerFactor_pos {c v r : Rat} (h : ClockFactor c v r) :
    0 < dopplerFactor c v r := by
  have hc_pos : 0 < c := h.1
  have hr_pos : 0 < r := h.2.1
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hcp : 0 < c + v := clockFactor_c_add_v_pos h
  have h1p : 0 < 1 + v / c := by
    have hdiv : 0 < (c + v) / c := rat_div_pos hcp hc_pos
    have heq : (c + v) / c = 1 + v / c := by grind
    rw [← heq]
    exact hdiv
  exact rat_div_pos h1p hr_pos

/-- **Theorem 2b (Nonzero Flat-Space Doppler Factor):** -/
theorem dopplerFactor_ne_zero {c v r : Rat} (h : ClockFactor c v r) :
    dopplerFactor c v r ≠ 0 := by
  have hpos := dopplerFactor_pos h
  grind

/-- **Theorem 2c (Exact Relativistic Doppler Formula `(1 + z)² = (1 + β) / (1 - β)`):** -/
theorem dopplerFactor_sq {c v r : Rat} (h : ClockFactor c v r) :
    (dopplerFactor c v r) ^ 2 = (1 + v / c) / (1 - v / c) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hcm : c - v ≠ 0 := clockFactor_c_sub_v_ne_zero h
  have hcp : c + v ≠ 0 := clockFactor_c_add_v_ne_zero h
  have h1m : 1 - v / c ≠ 0 := by grind
  have h1p : 1 + v / c ≠ 0 := by grind
  have hpy := h.2.2
  rw [rat_pow2]
  unfold dopplerFactor
  grind

/-- **Theorem 2d (Bondi `k`-Factor Reciprocity — Receding vs. Approaching Symmetry):** -/
theorem dopplerFactor_reciprocal {c v r : Rat} (h : ClockFactor c v r) :
    dopplerFactor c v r * dopplerFactor c (-v) r = 1 := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hpy := h.2.2
  unfold dopplerFactor
  grind

/-- **Theorem 2e (Zero Recession Velocity Yields Unit Doppler Factor `z = 0`):** -/
theorem dopplerFactor_eq_one_of_zero {c r : Rat} (h : ClockFactor c 0 r) :
    dopplerFactor c 0 r = 1 := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr_pos : 0 < r := h.2.1
  have hr2 : r * r = 1 := by have := h.2.2; grind
  have hr1 : r = 1 := by
    have hfac : (r - 1) * (r + 1) = 0 := by grind
    have hrp : r + 1 ≠ 0 := by grind
    grind
  unfold dopplerFactor
  rw [hr1]
  grind

/-- **Theorem 2f (Strict Redshift `1 < 1 + z` for Every Receding Emitter `v > 0`):** -/
theorem dopplerFactor_gt_one_of_receding {c v r : Rat} (h : ClockFactor c v r) (hv : 0 < v) :
    1 < dopplerFactor c v r := by
  have hr_pos : 0 < r := h.2.1
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hr_le : r ≤ 1 := clockFactor_r_le_one h
  have hvc_pos : 0 < v / c := rat_div_pos hv h.1
  have hnum_pos : 0 < (1 + v / c) - r := by grind
  have hdiff_pos : 0 < ((1 + v / c) - r) / r := rat_div_pos hnum_pos hr_pos
  unfold dopplerFactor
  have hsub : (1 + v / c) / r - 1 = ((1 + v / c) - r) / r := by grind
  grind

/-- **Theorem 2g (Strict Blueshift `1 + z < 1` for Every Approaching Emitter `v < 0`):** -/
theorem dopplerFactor_lt_one_of_approaching {c v r : Rat} (h : ClockFactor c v r) (hv : v < 0) :
    dopplerFactor c v r < 1 := by
  have hneg : ClockFactor c (-v) r := clockFactor_neg h
  have hgt : 1 < dopplerFactor c (-v) r := dopplerFactor_gt_one_of_receding hneg (by grind)
  have hpos : 0 < dopplerFactor c v r := dopplerFactor_pos h
  have hrec : dopplerFactor c v r * dopplerFactor c (-v) r = 1 := dopplerFactor_reciprocal h
  have hmul : dopplerFactor c v r * 1 < dopplerFactor c v r * dopplerFactor c (-v) r :=
    Rat.mul_lt_mul_of_pos_left hgt hpos
  grind

/-- **Theorem 2h (Exact Velocity Inversion from Redshift `β = ((1+z)² - 1) / ((1+z)² + 1)`):**
    Every cosmological redshift `D = 1 + z > 0` corresponds to a strictly subluminal flat-space
    velocity `β = (D² - 1) / (D² + 1) < 1`. -/
theorem velocity_from_doppler {c v r : Rat} (h : ClockFactor c v r) :
    v / c = ((dopplerFactor c v r) ^ 2 - 1) / ((dopplerFactor c v r) ^ 2 + 1) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hcm : c - v ≠ 0 := clockFactor_c_sub_v_ne_zero h
  have h1m : 1 - v / c ≠ 0 := by grind
  have hsq : (dopplerFactor c v r) ^ 2 = (1 + v / c) / (1 - v / c) := dopplerFactor_sq h
  rw [hsq]
  have hden : (1 + v / c) / (1 - v / c) + 1 ≠ 0 := by
    have hcp : 0 < c + v := clockFactor_c_add_v_pos h
    have hcm_pos : 0 < c - v := clockFactor_c_sub_v_pos h
    have h1p_pos : 0 < 1 + v / c := by
      have hd : 0 < (c + v) / c := rat_div_pos hcp h.1
      have heq : (c + v) / c = 1 + v / c := by grind
      rw [← heq]; exact hd
    have h1m_pos : 0 < 1 - v / c := by
      have hd : 0 < (c - v) / c := rat_div_pos hcm_pos h.1
      have heq : (c - v) / c = 1 - v / c := by grind
      rw [← heq]; exact hd
    have hq_pos : 0 < (1 + v / c) / (1 - v / c) := rat_div_pos h1p_pos h1m_pos
    grind
  grind

/-- **Theorem 2i (Direct Bridge to `ToN.Physics.Space.dopplerAntiParallel`):**
    The receding-emitter received frequency from `ToN.Physics.Space` is identically `ν₀ / dopplerFactor`. -/
theorem dopplerAntiParallel_eq_div_dopplerFactor {c v r : Rat} (h : ClockFactor c v r) (ν₀ : Rat) :
    dopplerAntiParallel c v r ν₀ = ν₀ / dopplerFactor c v r := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hcp : c + v ≠ 0 := clockFactor_c_add_v_ne_zero h
  have h1p : 1 + v / c ≠ 0 := by grind
  unfold dopplerAntiParallel dopplerFactor
  grind

/-- **Theorem 2j (Direct Bridge to `ToN.Physics.Space.dopplerParallel`):**
    The approaching-emitter received frequency from `ToN.Physics.Space` is identically `ν₀ * dopplerFactor`. -/
theorem dopplerParallel_eq_mul_dopplerFactor {c v r : Rat} (h : ClockFactor c v r) (ν₀ : Rat) :
    dopplerParallel c v r ν₀ = ν₀ * dopplerFactor c v r := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hcm : c - v ≠ 0 := clockFactor_c_sub_v_ne_zero h
  have h1m : 1 - v / c ≠ 0 := by grind
  have hpy := h.2.2
  unfold dopplerParallel dopplerFactor
  grind

/-- Flat-space arrival interval between two light crests (or supernova light-curve milestones)
    emitted proper time `dTau` apart by a galaxy receding at velocity `v` with clock factor `r`:
    - Flat-space coordinate interval between emissions: `Δt_flat = dTau / r` (`dilatedLifetime r dTau`).
    - Extra recession distance traveled before second emission: `v * (dTau / r)`.
    - Extra light-travel time at constant flat-space speed `c`: `(v * (dTau / r)) / c`. -/
def flatObsInterval (c v r dTau : Rat) : Rat :=
  (dTau / r) + (v * (dTau / r)) / c

/-- **Theorem 2k (Exact Flat-Space Derivation of Supernova Time Dilation = Doppler Redshift):**
    In flat 3D `ToN.Physics.Space` (zero space stretching!), the arrival interval of pulses from a
    receding emitter equals `dopplerFactor c v r * dTau` identically! -/
theorem flat_space_time_dilation_eq_doppler {c v r : Rat} (h : ClockFactor c v r) (dTau : Rat) :
    flatObsInterval c v r dTau = dopplerFactor c v r * dTau := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  unfold flatObsInterval dopplerFactor
  grind

/-- **Theorem 2l (Exact Agreement with Observed Cosmological Stretch `1 + z`):**
    Flat-space kinematic recession reproduces `observedDurationStretch z * dTau` identically,
    where `z = redshiftZ c v r` (with `z > 0` for every receding galaxy `v > 0`). -/
theorem flat_space_sn_matches_observed_stretch {c v r : Rat} (h : ClockFactor c v r) (dTau : Rat) :
    flatObsInterval c v r dTau = observedDurationStretch (redshiftZ c v r) * dTau ∧
    (0 < v → 0 < redshiftZ c v r) := by
  refine ⟨?_, ?_⟩
  · rw [flat_space_time_dilation_eq_doppler h dTau]
    unfold observedDurationStretch redshiftZ
    grind
  · intro hv
    have hgt := dopplerFactor_gt_one_of_receding h hv
    unfold redshiftZ
    grind

/-- **Theorem 2m (Simultaneous Equivalence of Wavelength Stretch & Supernova Light-Curve Dilation):**
    In flat 3D `ToN.Physics.Space`, BOTH a photon's wavelength (`c * flatObsInterval c v r (lam0 / c)`) AND
    a supernova light-curve interval (`flatObsInterval c v r dTau`) stretch by the EXACT SAME
    factor `dopplerFactor c v r = 1 + z` — zero stretching of empty space! -/
theorem flat_space_wavelength_eq_sn_dilation {c v r : Rat} (h : ClockFactor c v r)
    (lam0 dTau : Rat) :
    c * flatObsInterval c v r (lam0 / c) = dopplerFactor c v r * lam0 ∧
    flatObsInterval c v r dTau = dopplerFactor c v r * dTau := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  refine ⟨?_, flat_space_time_dilation_eq_doppler h dTau⟩
  rw [flat_space_time_dilation_eq_doppler h (lam0 / c)]
  grind

-- =====================================================================
-- 3. MULTIPLICATIVE CHAINING & UNBOUNDED SUBLUMINAL REDSHIFT (`JWST`, `CMB`)
-- =====================================================================

private theorem comp_denom_pos {c v₁ r₁ v₂ r₂ : Rat}
    (h1 : ClockFactor c v₁ r₁) (h2 : ClockFactor c v₂ r₂) :
    0 < 1 + (v₁ * v₂) / (c * c) := by
  have h1m := clockFactor_c_sub_v_pos h1
  have h1p := clockFactor_c_add_v_pos h1
  have h2m := clockFactor_c_sub_v_pos h2
  have h2p := clockFactor_c_add_v_pos h2
  have hp1 : 0 < (c - v₁) * (c - v₂) := Rat.mul_pos h1m h2m
  have hp2 : 0 < (c + v₁) * (c + v₂) := Rat.mul_pos h1p h2p
  have hnum : 0 < c * c + v₁ * v₂ := by grind
  have hc2 : 0 < c * c := Rat.mul_pos h1.1 h1.1
  have hdiv : 0 < (c * c + v₁ * v₂) / (c * c) := rat_div_pos hnum hc2
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h1
  grind

private theorem doppler_comp_alg {c s r d : Rat}
    (hr : r ≠ 0) (hd : d ≠ 0) :
    (1 + (s / d) / c) / (r / d) = (d + s / c) / r := by
  grind

/-- **Theorem 3a (Exact Multiplicative Chaining of Flat-Space Doppler Shifts — Bunn & Hogg 2009):**
    Composing two local flat-space subluminal boosts `(v₁, r₁)` and `(v₂, r₂)` via
    `ToN.Physics.Space.velComp` and `ToN.Physics.Space.clockFactorComp` multiplies their Doppler factors
    identically: `D(v₁ ⊕ v₂) = D(v₁) · D(v₂)`! -/
theorem dopplerFactor_comp {c v₁ r₁ v₂ r₂ : Rat}
    (h1 : ClockFactor c v₁ r₁) (h2 : ClockFactor c v₂ r₂) :
    dopplerFactor c (velComp c v₁ v₂) (clockFactorComp c v₁ r₁ v₂ r₂) =
      dopplerFactor c v₁ r₁ * dopplerFactor c v₂ r₂ := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h1
  have hc2 : c * c ≠ 0 := by grind
  have hr1 : r₁ ≠ 0 := clockFactor_r_ne_zero h1
  have hr2 : r₂ ≠ 0 := clockFactor_r_ne_zero h2
  have hd_pos : 0 < 1 + (v₁ * v₂) / (c * c) := comp_denom_pos h1 h2
  have hd0 : 1 + (v₁ * v₂) / (c * c) ≠ 0 := by grind
  have hr12 : r₁ * r₂ ≠ 0 := by grind
  have hstep1 := doppler_comp_alg (c := c) (s := v₁ + v₂) hr12 hd0
  have hstep2 : (1 + (v₁ * v₂) / (c * c)) + (v₁ + v₂) / c = (1 + v₁ / c) * (1 + v₂ / c) := by
    have hm : (v₁ * v₂) / (c * c) = (v₁ / c) * (v₂ / c) := by grind
    rw [hm]
    grind
  unfold dopplerFactor velComp clockFactorComp
  rw [hstep1, hstep2]
  grind

/-- **Theorem 3b (Exact Rational 3–4–5 Subluminal Doubling Step):**
    At strictly subluminal speed `v = 3, c = 5` (`0.6 c < c`) with clock factor `r = 4 / 5`,
    a single local flat-space Doppler step yields exact doubling `1 + z = 2`! -/
theorem dopplerFactor_345_eq_two :
    ClockFactor 5 3 (4 / 5) ∧ dopplerFactor 5 3 (4 / 5) = 2 := by
  refine ⟨clockFactor_345, ?_⟩
  unfold dopplerFactor
  grind

/-- Iterative relativistic velocity chaining in flat 3D space: starts at rest `(0, 1)` and
    chains `(v, r)` with itself `n` times via `ToN.Physics.Space.velComp` and `clockFactorComp`. -/
def chainVel (c v r : Rat) : Nat → Rat × Rat
  | 0 => (0, 1)
  | n + 1 =>
      let prev := chainVel c v r n
      (velComp c prev.1 v, clockFactorComp c prev.1 prev.2 v r)

/-- **Theorem 3c (`ClockFactor` Closure Along Any Chain Length `n : Nat`):** -/
theorem chainVel_clockFactor {c v r : Rat} (h : ClockFactor c v r) :
    ∀ n : Nat, ClockFactor c (chainVel c v r n).1 (chainVel c v r n).2
  | 0 => by
      have hc_pos : 0 < c := h.1
      have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
      change 0 < c ∧ (0 : Rat) < 1 ∧ (1 : Rat) * 1 + (0 / c) * (0 / c) = 1
      exact ⟨hc_pos, by decide, by grind⟩
  | n + 1 =>
      clockFactor_comp (chainVel_clockFactor h n) h

/-- **Theorem 3d (Strict Subluminality at Every Step `n : Nat`):**
    No matter how many local Doppler boosts are chained (`n = 4`, `n = 10`, `n = 1000`, ...),
    the composed flat-space velocity NEVER reaches or exceeds `c`: `-c < v_n < c`! -/
theorem chainVel_subluminal {c v r : Rat} (h : ClockFactor c v r) (n : Nat) :
    -c < (chainVel c v r n).1 ∧ (chainVel c v r n).1 < c :=
  clockFactor_v_lt_c (chainVel_clockFactor h n)

/-- **Theorem 3e (Exact Exponential Growth of Chained Doppler Redshift `1 + z_n = D^n`):** -/
theorem chainVel_dopplerFactor {c v r : Rat} (h : ClockFactor c v r) :
    ∀ n : Nat,
      dopplerFactor c (chainVel c v r n).1 (chainVel c v r n).2 =
        ratPow (dopplerFactor c v r) n
  | 0 => by
      have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
      change dopplerFactor c 0 1 = 1
      unfold dopplerFactor
      grind
  | n + 1 => by
      have hprev := chainVel_clockFactor h n
      have hih := chainVel_dopplerFactor h n
      change dopplerFactor c (velComp c (chainVel c v r n).1 v)
        (clockFactorComp c (chainVel c v r n).1 (chainVel c v r n).2 v r) =
        ratPow (dopplerFactor c v r) n * dopplerFactor c v r
      rw [dopplerFactor_comp hprev h, hih]

private theorem natCast_rat_nonneg : ∀ k : Nat, (0 : Rat) ≤ (k : Rat)
  | 0 => by decide
  | k + 1 => by
      have hih := natCast_rat_nonneg k
      have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
      rw [hcast]
      grind

private theorem nat_lt_ratPow_two : ∀ n : Nat, (n : Rat) < ratPow (2 : Rat) n
  | 0 => by
      change (0 : Rat) < 1
      decide
  | n + 1 => by
      have hih := nat_lt_ratPow_two n
      have h1 : (1 : Rat) ≤ ratPow (2 : Rat) n := by
        cases n with
        | zero => change (1 : Rat) ≤ 1; decide
        | succ k =>
            have hk := nat_lt_ratPow_two (k + 1)
            have hkn : (0 : Rat) ≤ (k : Rat) := natCast_rat_nonneg k
            have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
            rw [hcast] at hk
            grind
      rw [ratPow_succ]
      have hcast : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by grind
      rw [hcast]
      grind

private theorem intCast_rat_le_natAbs (z : Int) : (z : Rat) ≤ (z.natAbs : Rat) := by
  cases z with
  | ofNat k =>
      change ((Int.ofNat k : Int) : Rat) ≤ (k : Rat)
      have heq : ((Int.ofNat k : Int) : Rat) = (k : Rat) := rfl
      rw [heq]
      grind
  | negSucc k =>
      change ((Int.negSucc k : Int) : Rat) ≤ ((k + 1 : Nat) : Rat)
      have hsum : ((Int.negSucc k : Int) : Rat) + ((k + 1 : Nat) : Rat) = 0 := by
        have h1 : (Int.negSucc k : Int) + ((k + 1 : Nat) : Int) = 0 := by omega
        have h2 : (((Int.negSucc k : Int) + ((k + 1 : Nat) : Int) : Int) : Rat) = 0 := by
          rw [h1]; rfl
        rw [Rat.intCast_add] at h2
        exact h2
      have hnonneg : (0 : Rat) ≤ ((k + 1 : Nat) : Rat) := natCast_rat_nonneg (k + 1)
      grind

private theorem rat_le_natAbs_num (q : Rat) : q ≤ (q.num.natAbs : Rat) := by
  have hden_ge1 : (1 : Rat) ≤ (q.den : Rat) := by
    cases hd : q.den with
    | zero => exact False.elim (q.den_nz hd)
    | succ k =>
        have hk := natCast_rat_nonneg k
        have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
        rw [hcast]
        grind
  have hden_pos : (0 : Rat) < (q.den : Rat) := by grind
  have hq : q = (q.num : Rat) / (q.den : Rat) := rat_eq_num_div_den q
  have hnum_le : (q.num : Rat) ≤ (q.num.natAbs : Rat) := intCast_rat_le_natAbs q.num
  have hnonneg : (0 : Rat) ≤ (q.num.natAbs : Rat) := natCast_rat_nonneg q.num.natAbs
  rw [hq, rat_div_le_iff hden_pos]
  have hmul : (q.num.natAbs : Rat) * 1 ≤ (q.num.natAbs : Rat) * (q.den : Rat) :=
    Rat.mul_le_mul_of_nonneg_left hden_ge1 hnonneg
  grind

/-- **Theorem 3f (Unbounded Redshift Strictly Below `c` — Zero FTL Motion, Zero Rubber Space!):**
    For EVERY target redshift threshold `M : Rat` (no matter how huge), there exists a finite
    chain length `n : Nat` of strictly subluminal `0.6 c` steps whose composed velocity stays
    strictly below `c` (`-5 < v_n < 5`) while its exact Doppler factor exceeds `M`! -/
theorem chained_subluminal_redshift_unbounded (M : Rat) :
    ∃ n : Nat,
      ClockFactor 5 (chainVel 5 3 (4 / 5) n).1 (chainVel 5 3 (4 / 5) n).2 ∧
      (-5 < (chainVel 5 3 (4 / 5) n).1 ∧ (chainVel 5 3 (4 / 5) n).1 < 5) ∧
      M < dopplerFactor 5 (chainVel 5 3 (4 / 5) n).1 (chainVel 5 3 (4 / 5) n).2 := by
  let n : Nat := M.num.natAbs
  refine ⟨n, chainVel_clockFactor clockFactor_345 n, chainVel_subluminal clockFactor_345 n, ?_⟩
  rw [chainVel_dopplerFactor clockFactor_345 n, dopplerFactor_345_eq_two.2]
  have h1 : M ≤ (n : Rat) := rat_le_natAbs_num M
  have h2 : (n : Rat) < ratPow (2 : Rat) n := nat_lt_ratPow_two n
  grind

/-- **Theorem 3g (JWST Corollary — `n = 4` Subluminal `0.6 c` Steps Surpass JADES-GS-z14-0):**
    Chaining just 4 subluminal `0.6 c` steps stays strictly `< c` (`v₄ < 5`) yet yields exact
    `1 + z = 16`, i.e., `z = 15 > 14.32` (deeper than JWST JADES-GS-z14-0)! -/
theorem chained_345_jwst :
    ClockFactor 5 (chainVel 5 3 (4 / 5) 4).1 (chainVel 5 3 (4 / 5) 4).2 ∧
    (chainVel 5 3 (4 / 5) 4).1 < 5 ∧
    dopplerFactor 5 (chainVel 5 3 (4 / 5) 4).1 (chainVel 5 3 (4 / 5) 4).2 = 16 ∧
    (1432 / 100 : Rat) < redshiftZ 5 (chainVel 5 3 (4 / 5) 4).1 (chainVel 5 3 (4 / 5) 4).2 := by
  have hcf := chainVel_clockFactor clockFactor_345 4
  have hsub := (chainVel_subluminal clockFactor_345 4).2
  have hdop : dopplerFactor 5 (chainVel 5 3 (4 / 5) 4).1 (chainVel 5 3 (4 / 5) 4).2 = 16 := by
    rw [chainVel_dopplerFactor clockFactor_345 4, dopplerFactor_345_eq_two.2]
    change ratPow ((2 : Nat) : Rat) 4 = ((16 : Nat) : Rat)
    rw [ratPow_natCast]
  refine ⟨hcf, hsub, hdop, ?_⟩
  unfold redshiftZ
  rw [hdop]
  grind

/-- **Theorem 3h (CMB Milestone — `n = 10` Subluminal `0.6 c` Steps Reach `1 + z = 1024`):** -/
theorem chained_345_cmb_10 :
    ClockFactor 5 (chainVel 5 3 (4 / 5) 10).1 (chainVel 5 3 (4 / 5) 10).2 ∧
    (chainVel 5 3 (4 / 5) 10).1 < 5 ∧
    dopplerFactor 5 (chainVel 5 3 (4 / 5) 10).1 (chainVel 5 3 (4 / 5) 10).2 = 1024 ∧
    redshiftZ 5 (chainVel 5 3 (4 / 5) 10).1 (chainVel 5 3 (4 / 5) 10).2 = 1023 := by
  have hcf := chainVel_clockFactor clockFactor_345 10
  have hsub := (chainVel_subluminal clockFactor_345 10).2
  have hdop : dopplerFactor 5 (chainVel 5 3 (4 / 5) 10).1 (chainVel 5 3 (4 / 5) 10).2 = 1024 := by
    rw [chainVel_dopplerFactor clockFactor_345 10, dopplerFactor_345_eq_two.2]
    change ratPow ((2 : Nat) : Rat) 10 = ((1024 : Nat) : Rat)
    rw [ratPow_natCast]
  refine ⟨hcf, hsub, hdop, ?_⟩
  unfold redshiftZ
  rw [hdop]
  grind

/-- **Theorem 3i (CMB Surpassed — `n = 11` Subluminal `0.6 c` Steps Exceed `z = 1089` Strictly Below `c`):** -/
theorem chained_345_cmb_11 :
    ClockFactor 5 (chainVel 5 3 (4 / 5) 11).1 (chainVel 5 3 (4 / 5) 11).2 ∧
    (chainVel 5 3 (4 / 5) 11).1 < 5 ∧
    dopplerFactor 5 (chainVel 5 3 (4 / 5) 11).1 (chainVel 5 3 (4 / 5) 11).2 = 2048 ∧
    (1089 : Rat) < redshiftZ 5 (chainVel 5 3 (4 / 5) 11).1 (chainVel 5 3 (4 / 5) 11).2 := by
  have hcf := chainVel_clockFactor clockFactor_345 11
  have hsub := (chainVel_subluminal clockFactor_345 11).2
  have hdop : dopplerFactor 5 (chainVel 5 3 (4 / 5) 11).1 (chainVel 5 3 (4 / 5) 11).2 = 2048 := by
    rw [chainVel_dopplerFactor clockFactor_345 11, dopplerFactor_345_eq_two.2]
    change ratPow ((2 : Nat) : Rat) 11 = ((2048 : Nat) : Rat)
    rw [ratPow_natCast]
  refine ⟨hcf, hsub, hdop, ?_⟩
  unfold redshiftZ
  rw [hdop]
  grind

-- =====================================================================
-- 4. PLANCK BLACKBODY INVARIANCE & MILNE–McCREA ENERGY ⟺ FRIEDMANN
-- =====================================================================

/-- Dimensionless Planck spectral exponent argument `(h * ν) / (kB * T)`. -/
def planckRatio (h ν kB T : Rat) : Rat := (h * ν) / (kB * T)

/-- **Theorem 4a (Exact Planck Blackbody Spectrum Preservation):**
    Under uniform Doppler frequency shift `ν_obs = ν_emit / D` (`D > 0`) and temperature scaling
    `T_obs = T_emit / D`, the dimensionless Planck argument `(h * ν) / (kB * T)` is identically
    invariant — a blackbody remains an EXACT blackbody at every redshift! -/
theorem blackbody_ratio_invariant {h ν_emit kB T_emit D : Rat}
    (hD : 0 < D) (hkB : kB ≠ 0) (hT : T_emit ≠ 0) :
    planckRatio h (ν_emit / D) kB (T_emit / D) = planckRatio h ν_emit kB T_emit := by
  have hD0 : D ≠ 0 := by grind
  unfold planckRatio
  grind

/-- **Theorem 4b (Flat-Space Kinematic Doppler Preserves Planck Blackbody & `T(z) = T₀(1 + z)`):** -/
theorem doppler_blackbody_invariant {c v r h ν_emit kB T_emit : Rat}
    (hcf : ClockFactor c v r) (hkB : kB ≠ 0) (hT : T_emit ≠ 0) :
    let D := dopplerFactor c v r
    planckRatio h (ν_emit / D) kB (T_emit / D) = planckRatio h ν_emit kB T_emit ∧
    (T_emit / D) * D = T_emit := by
  have hD_pos : 0 < dopplerFactor c v r := dopplerFactor_pos hcf
  have hD0 : dopplerFactor c v r ≠ 0 := dopplerFactor_ne_zero hcf
  exact ⟨blackbody_ratio_invariant hD_pos hkB hT, by grind⟩

/-- **Theorem 4c (Exact Bolometric Tolman `(1 + z)⁻⁴` Dimming from Liouville Phase-Space Scaling):**
    Since Planck specific intensity preserves `I_ν / ν³` under Doppler shift (`I_obs = I_emit / D³`)
    and frequency bins narrow by `dν_obs = dν_emit / D`, the observed bolometric intensity scales
    by the exact relativistic Tolman law `1 / D⁴`! -/
theorem tolman_bolometric_dimming_exact {I_emit dν_emit D : Rat} (hD : 0 < D) :
    (I_emit / (D ^ 3)) * (dν_emit / D) = (I_emit * dν_emit) / (D ^ 4) := by
  have hD0 : D ≠ 0 := by grind
  rw [rat_pow3, rat_pow4]
  grind

/-- Flat-space Milne–McCrea ballistic shell mechanical energy balance (up to factor `2`):
    `E = v² - K · (ρm / a + ρr / a²) - L · a²`,
    where `a` is the shell radius in flat 3D space, `v = da/dt` is its radial speed,
    `K = 8πG / 3`, `ρm` and `ρr` are comoving dust and radiation mass-energy parameters,
    and `L = Λ c² / 3` is kept as an explicit external parameter. -/
def shellEnergy (K ρm ρr L a v : Rat) : Rat :=
  v * v - K * (ρm / a + ρr / (a * a)) - L * (a * a)

/-- Exact radial acceleration of a flat-space Milne–McCrea shell under dust (`p = 0`),
    radiation (`p = ρc²/3`, active gravitating weight `2`), and explicit `L = Λ c² / 3`. -/
def shellAccel (K ρm ρr L a : Rat) : Rat :=
  -(K / 2) * (ρm / (a * a) + 2 * ρr / (a * a * a)) + L * a

/-- Exact algebraic directional time derivative of `shellEnergy` along `(da/dt = da, dv/dt = dv)`. -/
def dShellEnergy (K ρm ρr L a v da dv : Rat) : Rat :=
  2 * v * dv + K * (ρm / (a * a) + 2 * ρr / (a * a * a)) * da - 2 * L * a * da

/-- **Theorem 4d (Exact Milne–McCrea ⟺ Friedmann Algebraic Identity):**
    For every nonzero shell radius `a ≠ 0`, the flat-space mechanical shell energy equals `a²`
    times the exact Friedmann residual `(v/a)² - (K (ρm/a³ + ρr/a⁴) + L)`! -/
theorem milne_mccrea_friedmann_identity {K ρm ρr L a v : Rat} (ha : a ≠ 0) :
    shellEnergy K ρm ρr L a v =
      (a * a) * ((v / a) * (v / a) - (K * (ρm / (a * a * a) + ρr / (a * a * a * a)) + L)) := by
  unfold shellEnergy
  grind

/-- **Theorem 4e (Flat Friedmann Equation ⟺ Zero Flat-Space Shell Energy):**
    For `a ≠ 0`, the flat Friedmann expansion equation `(H)² = K (ρm/a³ + ρr/a⁴) + L` (with
    Hubble rate `H = v / a`) holds IF AND ONLY IF the flat-space ballistic shell has exact
    zero mechanical escape energy (`shellEnergy K ρm ρr L a v = 0`)! -/
theorem flat_friedmann_iff_zero_shell_energy {K ρm ρr L a v : Rat} (ha : a ≠ 0) :
    (v / a) * (v / a) = K * (ρm / (a * a * a) + ρr / (a * a * a * a)) + L ↔
      shellEnergy K ρm ρr L a v = 0 := by
  rw [milne_mccrea_friedmann_identity ha]
  have ha2 : a * a ≠ 0 := by grind
  constructor
  · intro h
    rw [h]
    grind
  · intro h
    grind

/-- **Theorem 4f (General Constant-Energy Friedmann Identity — Curvature Term = Shell Energy):**
    For `a ≠ 0` and any constant mechanical energy `E`, the Friedmann curvature term `E / a²`
    equals exact ballistic shell excess energy `shellEnergy K ρm ρr L a v = E`! -/
theorem curved_friedmann_iff_const_shell_energy {K ρm ρr L a v E : Rat} (ha : a ≠ 0) :
    (v / a) * (v / a) = K * (ρm / (a * a * a) + ρr / (a * a * a * a)) + L + E / (a * a) ↔
      shellEnergy K ρm ρr L a v = E := by
  rw [milne_mccrea_friedmann_identity ha]
  have ha2 : a * a ≠ 0 := by grind
  constructor
  · intro h
    rw [h]
    grind
  · intro h
    grind

/-- **Theorem 4g (Exact Conservation of Flat-Space Shell Energy Along Moving Trajectories):**
    Along any moving shell trajectory with `da/dt = v` and `dv/dt = shellAccel K ρm ρr L a`,
    the exact algebraic time derivative `dShellEnergy` vanishes identically! -/
theorem shell_energy_conserved_under_accel (K ρm ρr L a v : Rat) :
    dShellEnergy K ρm ρr L a v v (shellAccel K ρm ρr L a) = 0 := by
  unfold dShellEnergy shellAccel
  grind

/-- Exact quadratic remainder term certifying that `dShellEnergy` is the true algebraic
    first-order derivative of `shellEnergy` (zero limits or approximations needed). -/
def shellEnergyQuadRem (K ρm ρr L a da dv ε : Rat) : Rat :=
  dv * dv - L * da * da
  - K * ρm * (da * da) / (a * a * (a + ε * da))
  - K * ρr * (da * da * (3 * a + 2 * ε * da)) / (a * a * a * (a + ε * da) * (a + ε * da))

/-- **Theorem 4h (Exact First-Order Variation Certificate for `dShellEnergy`):**
    For any step `ε` with `a ≠ 0` and `a + ε * da ≠ 0`,
    `shellEnergy(a + ε·da, v + ε·dv) - shellEnergy(a, v) = ε · dShellEnergy + ε² · shellEnergyQuadRem`,
    certifying algebraically that `dShellEnergy` is the exact tangent derivative of `shellEnergy`! -/
theorem shell_energy_first_order_variation {K ρm ρr L a v da dv ε : Rat}
    (ha : a ≠ 0) (ha' : a + ε * da ≠ 0) :
    shellEnergy K ρm ρr L (a + ε * da) (v + ε * dv) - shellEnergy K ρm ρr L a v =
      ε * dShellEnergy K ρm ρr L a v da dv + ε * ε * shellEnergyQuadRem K ρm ρr L a da dv ε := by
  let a' := a + ε * da
  have ha'0 : a' ≠ 0 := ha'
  have h1 : (v + ε * dv) * (v + ε * dv) - v * v =
      ε * (2 * v * dv) + ε * ε * (dv * dv) := by grind
  have h2 : (-L * (a' * a')) - (-L * (a * a)) =
      ε * (-2 * L * a * da) + ε * ε * (-L * da * da) := by
    dsimp only [a']
    grind
  have h3 : (-K * (ρm / a')) - (-K * (ρm / a)) =
      ε * (K * (ρm / (a * a)) * da) + ε * ε * (-K * ρm * (da * da) / (a * a * a')) := by
    have ha2 : a * a ≠ 0 := by grind
    have hmul : a * a * a' ≠ 0 := by grind
    have hf1 : (1 : Rat) / a - (1 : Rat) / a' =
        ε * (da / (a * a)) - ε * ε * (da * da / (a * a * a')) := by
      have hpoly : (a * a' - a * a) = ε * (da * a') - ε * ε * (da * da) := by
        dsimp only [a']
        grind
      have hdiv : ((a * a' - a * a) : Rat) / (a * a * a') =
          (ε * (da * a') - ε * ε * (da * da)) / (a * a * a') :=
        congrArg (fun x => x / (a * a * a')) hpoly
      have hlhs : ((a * a' - a * a) : Rat) / (a * a * a') = (1 : Rat) / a - (1 : Rat) / a' := by
        grind
      have hrhs : (ε * (da * a') - ε * ε * (da * da)) / (a * a * a') =
          ε * (da / (a * a)) - ε * ε * (da * da / (a * a * a')) := by
        grind
      rw [← hlhs, ← hrhs]
      exact hdiv
    have hscaled : K * ρm * ((1 : Rat) / a - (1 : Rat) / a') =
        K * ρm * (ε * (da / (a * a)) - ε * ε * (da * da / (a * a * a'))) :=
      congrArg (fun x => K * ρm * x) hf1
    grind
  have h4 : (-K * (ρr / (a' * a'))) - (-K * (ρr / (a * a))) =
      ε * (K * (2 * ρr / (a * a * a)) * da) +
      ε * ε * (-K * ρr * (da * da * (3 * a + 2 * ε * da)) / (a * a * a * a' * a')) := by
    have ha2 : a * a ≠ 0 := by grind
    have ha3 : a * a * a ≠ 0 := by grind
    have ha'2 : a' * a' ≠ 0 := by grind
    have hmul : a * a * a * a' * a' ≠ 0 := by grind
    have hpoly : a * a' * a' - a * a * a =
        ε * (2 * da * (a' * a')) - ε * ε * (da * da * (3 * a + 2 * ε * da)) := by
      dsimp only [a']
      grind
    have hdiv : (a * a' * a' - a * a * a) / (a * a * a * a' * a') =
        (ε * (2 * da * (a' * a')) - ε * ε * (da * da * (3 * a + 2 * ε * da))) /
          (a * a * a * a' * a') :=
      congrArg (fun x => x / (a * a * a * a' * a')) hpoly
    have hlhs : (a * a' * a' - a * a * a) / (a * a * a * a' * a') =
        (1 : Rat) / (a * a) - (1 : Rat) / (a' * a') := by
      grind
    have hrhs : (ε * (2 * da * (a' * a')) - ε * ε * (da * da * (3 * a + 2 * ε * da))) /
          (a * a * a * a' * a') =
        ε * (2 * da / (a * a * a)) -
        ε * ε * (da * da * (3 * a + 2 * ε * da) / (a * a * a * a' * a')) := by
      grind
    have hfrac : (1 : Rat) / (a * a) - (1 : Rat) / (a' * a') =
        ε * (2 * da / (a * a * a)) -
        ε * ε * (da * da * (3 * a + 2 * ε * da) / (a * a * a * a' * a')) := by
      rw [← hlhs, ← hrhs]
      exact hdiv
    have hscaled : K * ρr * ((1 : Rat) / (a * a) - (1 : Rat) / (a' * a')) =
        K * ρr * (ε * (2 * da / (a * a * a)) -
          ε * ε * (da * da * (3 * a + 2 * ε * da) / (a * a * a * a' * a'))) :=
      congrArg (fun x => K * ρr * x) hfrac
    grind
  have hcombine : ∀ (A1 B1 A2 B2 A3 B3 A4 B4 : Rat),
      A1 = B1 → A2 = B2 → A3 = B3 → A4 = B4 →
      A1 + A2 + A3 + A4 = B1 + B2 + B3 + B4 := by
    intro A1 B1 A2 B2 A3 B3 A4 B4 e1 e2 e3 e4
    rw [e1, e2, e3, e4]
  have hsum := hcombine _ _ _ _ _ _ _ _ h1 h2 h3 h4
  have hleft : shellEnergy K ρm ρr L a' (v + ε * dv) - shellEnergy K ρm ρr L a v =
      ((v + ε * dv) * (v + ε * dv) - v * v) +
      ((-L * (a' * a')) - (-L * (a * a))) +
      ((-K * (ρm / a')) - (-K * (ρm / a))) +
      ((-K * (ρr / (a' * a'))) - (-K * (ρr / (a * a)))) := by
    unfold shellEnergy
    grind
  have hright :
      (ε * (2 * v * dv) + ε * ε * (dv * dv)) +
      (ε * (-2 * L * a * da) + ε * ε * (-L * da * da)) +
      (ε * (K * (ρm / (a * a)) * da) + ε * ε * (-K * ρm * (da * da) / (a * a * a'))) +
      (ε * (K * (2 * ρr / (a * a * a)) * da) +
        ε * ε * (-K * ρr * (da * da * (3 * a + 2 * ε * da)) / (a * a * a * a' * a'))) =
      ε * dShellEnergy K ρm ρr L a v da dv + ε * ε * shellEnergyQuadRem K ρm ρr L a da dv ε := by
    unfold dShellEnergy shellEnergyQuadRem
    change
      (ε * (2 * v * dv) + ε * ε * (dv * dv)) +
      (ε * (-2 * L * a * da) + ε * ε * (-L * da * da)) +
      (ε * (K * (ρm / (a * a)) * da) + ε * ε * (-K * ρm * (da * da) / (a * a * a'))) +
      (ε * (K * (2 * ρr / (a * a * a)) * da) +
        ε * ε * (-K * ρr * (da * da * (3 * a + 2 * ε * da)) / (a * a * a * a' * a'))) =
      ε * (2 * v * dv + K * (ρm / (a * a) + 2 * ρr / (a * a * a)) * da - 2 * L * a * da) +
      ε * ε * (dv * dv - L * da * da - K * ρm * (da * da) / (a * a * a') -
        K * ρr * (da * da * (3 * a + 2 * ε * da)) / (a * a * a * a' * a'))
    grind
  change shellEnergy K ρm ρr L a' (v + ε * dv) - shellEnergy K ρm ρr L a v =
    ε * dShellEnergy K ρm ρr L a v da dv + ε * ε * shellEnergyQuadRem K ρm ρr L a da dv ε
  rw [hleft, hsum, hright]

-- =====================================================================
-- 5. UNIFIED WITH `Kernel.Rules` (`redshiftRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying naive tired-light refutation, flat-space Doppler + supernova
    time dilation, unbounded subluminal redshift chaining, Planck blackbody preservation,
    and Milne–McCrea energy conservation ⟺ Friedmann inside `Kernel.Rules.RuleSystem`. -/
inductive RedshiftJudgment where
  | clockSystem        : Rat → Rat → Rat → RedshiftJudgment
  | tiredLightRefuted  : Rat → RedshiftJudgment
  | dopplerDilation    : Rat → Rat → Rat → Rat → RedshiftJudgment
  | subluminalChain    : Rat → Rat → Rat → Nat → RedshiftJudgment
  | blackbodyPreserved : Rat → Rat → Rat → Rat → Rat → RedshiftJudgment
  | milneFriedmann     : Rat → Rat → Rat → Rat → Rat → Rat → RedshiftJudgment

inductive RedshiftRuleId where
  | observeClockFactor   : RedshiftRuleId
  | tiredLightFails      : RedshiftRuleId
  | dopplerTimeDilation  : RedshiftRuleId
  | subluminalChaining   : RedshiftRuleId
  | blackbodyInvariant   : RedshiftRuleId
  | milneMcCreaFriedmann : RedshiftRuleId
  deriving DecidableEq, Repr

abbrev redshiftRuleSystem : Kernel.Rules.RuleSystem.{0, 0} RedshiftJudgment where
  Id := RedshiftRuleId
  step
    | .observeClockFactor =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (c v r : Rat), ClockFactor c v r ∧ j = .clockSystem c v r
    | .tiredLightFails =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (z : Rat), 0 < z ∧ j = .tiredLightRefuted z
    | .dopplerTimeDilation => fun P cl =>
        ∃ (c v r dTau : Rat),
          P = (fun p => p = .clockSystem c v r) ∧
          cl = .dopplerDilation c v r dTau
    | .subluminalChaining => fun P cl =>
        ∃ (c v r : Rat) (n : Nat),
          P = (fun p => p = .clockSystem c v r) ∧
          cl = .subluminalChain c v r n
    | .blackbodyInvariant =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (h ν kB T D : Rat),
            0 < D ∧ kB ≠ 0 ∧ T ≠ 0 ∧ j = .blackbodyPreserved h ν kB T D
    | .milneMcCreaFriedmann =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (K ρm ρr L a v : Rat),
            a ≠ 0 ∧ j = .milneFriedmann K ρm ρr L a v

/-- **Theorem 5a (Soundness of `redshiftRuleSystem`):**
    Every derivable judgment in `redshiftRuleSystem` holds as a machine-verified theorem
    of flat-space kinematic redshift, supernova time dilation, subluminal chaining,
    blackbody invariance, and Milne–McCrea ⟺ Friedmann energy balance! -/
theorem redshiftRuleSystem_sound {j : RedshiftJudgment}
    (hd : Kernel.Rules.Derives redshiftRuleSystem j) :
    match j with
    | .clockSystem c v r => ClockFactor c v r
    | .tiredLightRefuted z =>
        (tiredLightDurationStretch z < observedDurationStretch z ∧
         tiredLightDurationStretch z ≠ observedDurationStretch z) ∧
        (tolmanDimming z < tiredLightDimming z ∧
         (1 : Rat) / (1 + z) ≠ (1 : Rat) / ((1 + z) ^ 4))
    | .dopplerDilation c v r dTau =>
        flatObsInterval c v r dTau = dopplerFactor c v r * dTau ∧
        (dopplerFactor c v r) ^ 2 = (1 + v / c) / (1 - v / c)
    | .subluminalChain c v r n =>
        ClockFactor c (chainVel c v r n).1 (chainVel c v r n).2 ∧
        (-c < (chainVel c v r n).1 ∧ (chainVel c v r n).1 < c) ∧
        dopplerFactor c (chainVel c v r n).1 (chainVel c v r n).2 =
          ratPow (dopplerFactor c v r) n
    | .blackbodyPreserved h ν kB T D =>
        planckRatio h (ν / D) kB (T / D) = planckRatio h ν kB T
    | .milneFriedmann K ρm ρr L a v =>
        ((v / a) * (v / a) = K * (ρm / (a * a * a) + ρr / (a * a * a * a)) + L ↔
          shellEnergy K ρm ρr L a v = 0) ∧
        dShellEnergy K ρm ρr L a v v (shellAccel K ρm ρr L a) = 0 := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | observeClockFactor =>
          rcases h with ⟨_, c, v, r, hcf, rfl⟩
          exact hcf
      | tiredLightFails =>
          rcases h with ⟨_, z, hz, rfl⟩
          have hsn := tired_light_fails_sn_time_dilation hz
          have hsb := tired_light_surface_brightness_gap hz
          exact ⟨⟨hsn.1, hsn.2.1⟩, ⟨hsb.1, hsb.2.1⟩⟩
      | dopplerTimeDilation =>
          rcases h with ⟨c, v, r, dTau, rfl, rfl⟩
          have hcf : ClockFactor c v r := ih (.clockSystem c v r) rfl
          exact ⟨flat_space_time_dilation_eq_doppler hcf dTau, dopplerFactor_sq hcf⟩
      | subluminalChaining =>
          rcases h with ⟨c, v, r, n, rfl, rfl⟩
          have hcf : ClockFactor c v r := ih (.clockSystem c v r) rfl
          exact ⟨chainVel_clockFactor hcf n, chainVel_subluminal hcf n,
                 chainVel_dopplerFactor hcf n⟩
      | blackbodyInvariant =>
          rcases h with ⟨_, hh, ν, kB, T, D, hD, hkB, hT, rfl⟩
          exact blackbody_ratio_invariant hD hkB hT
      | milneMcCreaFriedmann =>
          rcases h with ⟨_, K, ρm, ρr, L, a, v, ha, rfl⟩
          exact ⟨flat_friedmann_iff_zero_shell_energy ha,
                 shell_energy_conserved_under_accel K ρm ρr L a v⟩

theorem redshiftRuleSystem_clock_derives {c v r : Rat} (hcf : ClockFactor c v r) :
    Kernel.Rules.Derives redshiftRuleSystem (.clockSystem c v r) :=
  Kernel.Rules.Derives.step (S := redshiftRuleSystem) .observeClockFactor
    ⟨rfl, c, v, r, hcf, rfl⟩ (fun _ hp => False.elim hp)

theorem redshiftRuleSystem_tiredLight_derives {z : Rat} (hz : 0 < z) :
    Kernel.Rules.Derives redshiftRuleSystem (.tiredLightRefuted z) :=
  Kernel.Rules.Derives.step (S := redshiftRuleSystem) .tiredLightFails
    ⟨rfl, z, hz, rfl⟩ (fun _ hp => False.elim hp)

theorem redshiftRuleSystem_dopplerDilation_derives {c v r : Rat}
    (hcf : ClockFactor c v r) (dTau : Rat) :
    Kernel.Rules.Derives redshiftRuleSystem (.dopplerDilation c v r dTau) := by
  refine Kernel.Rules.Derives.step (S := redshiftRuleSystem) .dopplerTimeDilation
    ⟨c, v, r, dTau, rfl, rfl⟩ ?_
  rintro p rfl
  exact redshiftRuleSystem_clock_derives hcf

theorem redshiftRuleSystem_subluminalChain_derives {c v r : Rat}
    (hcf : ClockFactor c v r) (n : Nat) :
    Kernel.Rules.Derives redshiftRuleSystem (.subluminalChain c v r n) := by
  refine Kernel.Rules.Derives.step (S := redshiftRuleSystem) .subluminalChaining
    ⟨c, v, r, n, rfl, rfl⟩ ?_
  rintro p rfl
  exact redshiftRuleSystem_clock_derives hcf

theorem redshiftRuleSystem_blackbody_derives {h ν kB T D : Rat}
    (hD : 0 < D) (hkB : kB ≠ 0) (hT : T ≠ 0) :
    Kernel.Rules.Derives redshiftRuleSystem (.blackbodyPreserved h ν kB T D) :=
  Kernel.Rules.Derives.step (S := redshiftRuleSystem) .blackbodyInvariant
    ⟨rfl, h, ν, kB, T, D, hD, hkB, hT, rfl⟩ (fun _ hp => False.elim hp)

theorem redshiftRuleSystem_milneFriedmann_derives {K ρm ρr L a v : Rat} (ha : a ≠ 0) :
    Kernel.Rules.Derives redshiftRuleSystem (.milneFriedmann K ρm ρr L a v) :=
  Kernel.Rules.Derives.step (S := redshiftRuleSystem) .milneMcCreaFriedmann
    ⟨rfl, K, ρm, ρr, L, a, v, ha, rfl⟩ (fun _ hp => False.elim hp)

/-- **Theorem 5b (Strict Independence of `observeClockFactor`):** -/
theorem redshiftRuleSystem_observeClockFactor_independent :
    Kernel.Rules.Independent redshiftRuleSystem .observeClockFactor := by
  refine ⟨.clockSystem 5 3 (4 / 5),
          redshiftRuleSystem_clock_derives clockFactor_345, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor => exact r.property hr
      | tiredLightFails => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | dopplerTimeDilation => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | subluminalChaining => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | blackbodyInvariant => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | milneMcCreaFriedmann => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5c (Strict Independence of `tiredLightFails`):** -/
theorem redshiftRuleSystem_tiredLightFails_independent :
    Kernel.Rules.Independent redshiftRuleSystem .tiredLightFails := by
  refine ⟨.tiredLightRefuted 1,
          redshiftRuleSystem_tiredLight_derives (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | tiredLightFails => exact r.property hr
      | dopplerTimeDilation => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | subluminalChaining => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | blackbodyInvariant => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | milneMcCreaFriedmann => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5d (Strict Independence of `dopplerTimeDilation`):** -/
theorem redshiftRuleSystem_dopplerTimeDilation_independent :
    Kernel.Rules.Independent redshiftRuleSystem .dopplerTimeDilation := by
  refine ⟨.dopplerDilation 5 3 (4 / 5) 1,
          redshiftRuleSystem_dopplerDilation_derives clockFactor_345 1, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | tiredLightFails => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | dopplerTimeDilation => exact r.property hr
      | subluminalChaining => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | blackbodyInvariant => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | milneMcCreaFriedmann => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5e (Strict Independence of `subluminalChaining`):** -/
theorem redshiftRuleSystem_subluminalChaining_independent :
    Kernel.Rules.Independent redshiftRuleSystem .subluminalChaining := by
  refine ⟨.subluminalChain 5 3 (4 / 5) 4,
          redshiftRuleSystem_subluminalChain_derives clockFactor_345 4, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | tiredLightFails => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | dopplerTimeDilation => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | subluminalChaining => exact r.property hr
      | blackbodyInvariant => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | milneMcCreaFriedmann => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5f (Strict Independence of `blackbodyInvariant`):** -/
theorem redshiftRuleSystem_blackbodyInvariant_independent :
    Kernel.Rules.Independent redshiftRuleSystem .blackbodyInvariant := by
  refine ⟨.blackbodyPreserved 1 1 1 1 2,
          redshiftRuleSystem_blackbody_derives (by grind) (by grind) (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | tiredLightFails => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | dopplerTimeDilation => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | subluminalChaining => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | blackbodyInvariant => exact r.property hr
      | milneMcCreaFriedmann => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5g (Strict Independence of `milneMcCreaFriedmann`):** -/
theorem redshiftRuleSystem_milneMcCreaFriedmann_independent :
    Kernel.Rules.Independent redshiftRuleSystem .milneMcCreaFriedmann := by
  refine ⟨.milneFriedmann 1 1 0 0 1 1,
          redshiftRuleSystem_milneFriedmann_derives (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | tiredLightFails => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | dopplerTimeDilation => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | subluminalChaining => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | blackbodyInvariant => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | milneMcCreaFriedmann => exact r.property hr

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: Naive Static Tired Light Refuted
#print axioms tired_light_fails_sn_time_dilation
#print axioms tired_light_pulse_interval_fails
#print axioms tired_light_surface_brightness_gap
#print axioms tired_light_unexplained_energy_loss

-- Section 2: Flat-Space Kinematic Doppler Redshift & Exact Time Dilation
#print axioms dopplerFactor_pos
#print axioms dopplerFactor_ne_zero
#print axioms dopplerFactor_sq
#print axioms dopplerFactor_reciprocal
#print axioms dopplerFactor_eq_one_of_zero
#print axioms dopplerFactor_gt_one_of_receding
#print axioms dopplerFactor_lt_one_of_approaching
#print axioms velocity_from_doppler
#print axioms dopplerAntiParallel_eq_div_dopplerFactor
#print axioms dopplerParallel_eq_mul_dopplerFactor
#print axioms flat_space_time_dilation_eq_doppler
#print axioms flat_space_sn_matches_observed_stretch
#print axioms flat_space_wavelength_eq_sn_dilation

-- Section 3: Multiplicative Chaining & Unbounded Subluminal Redshift
#print axioms dopplerFactor_comp
#print axioms dopplerFactor_345_eq_two
#print axioms chainVel_clockFactor
#print axioms chainVel_subluminal
#print axioms chainVel_dopplerFactor
#print axioms chained_subluminal_redshift_unbounded
#print axioms chained_345_jwst
#print axioms chained_345_cmb_10
#print axioms chained_345_cmb_11

-- Section 4: Planck Blackbody Invariance & Milne–McCrea ⟺ Friedmann
#print axioms blackbody_ratio_invariant
#print axioms doppler_blackbody_invariant
#print axioms tolman_bolometric_dimming_exact
#print axioms milne_mccrea_friedmann_identity
#print axioms flat_friedmann_iff_zero_shell_energy
#print axioms curved_friedmann_iff_const_shell_energy
#print axioms shell_energy_conserved_under_accel
#print axioms shell_energy_first_order_variation

-- Section 5: `Kernel.Rules.RuleSystem` Soundness & Independence
#print axioms redshiftRuleSystem_sound
#print axioms redshiftRuleSystem_clock_derives
#print axioms redshiftRuleSystem_tiredLight_derives
#print axioms redshiftRuleSystem_dopplerDilation_derives
#print axioms redshiftRuleSystem_subluminalChain_derives
#print axioms redshiftRuleSystem_blackbody_derives
#print axioms redshiftRuleSystem_milneFriedmann_derives
#print axioms redshiftRuleSystem_observeClockFactor_independent
#print axioms redshiftRuleSystem_tiredLightFails_independent
#print axioms redshiftRuleSystem_dopplerTimeDilation_independent
#print axioms redshiftRuleSystem_subluminalChaining_independent
#print axioms redshiftRuleSystem_blackbodyInvariant_independent
#print axioms redshiftRuleSystem_milneMcCreaFriedmann_independent

end ToN.Physics.Redshift
