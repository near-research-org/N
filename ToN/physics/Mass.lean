/-
  ToN/physics/Mass.lean — Proof-First Physics FAQ:
                                Mass Isn't Stuff: Trapped Speed-`c` Energy (`E = mc²` & `m_i = m_g`)

  Built directly on `Kernel` (`Kernel.Algebra`), `ToN.Physics.Space` (`ClockFactor`,
  `eventBiQuat`, `eventInterval`), `ToN.Physics.Redshift` (`dopplerFactor`),
  `ToN.Physics.Gravity` (`activeWeight`, `von_laue_bound_clock`, `von_laue_free_light_3d`),
  and `ToN.Physics.C` (`orthogonality_speed_ceiling`, `clockFactor_is_orthogonal_loop_speed`),
  pure Lean 4.34.1 core only, ZERO external libraries, ZERO proof placeholders, ZERO custom axioms.

  Proof-First, Observation-Second architecture:
    1. Section 1 — 4-Momentum `BiQuatQ` / `(E, p)` Invariant & Speed vs. Momentum Split:
       - `FourMom` `(E, p)` with `invMassSq c fm := E² - c² ‖p‖²` bridged directly to
         `Kernel.Algebra.BiQuatQ` (`fourMom_biQuat_interval`) and `ToN.Physics.Space.eventBiQuat`.
       - Single free photon has exact zero invariant mass (`photon_zero_invMassSq`), fixed
         speed `c`, and unbounded energy & momentum (`photon_energy_momentum_unbounded_at_speed_c`).
       - **Trapped Opposite-Photon Theorem (`trapped_opposite_photons_rest_mass`):** combining
         two strictly zero-mass opposite photons `(c k, +k n)` and `(c k, -k n)` produces zero
         net momentum, total energy `2 c k`, and strictly positive invariant mass-squared
         `(2 c k)² > 0`, refuting naive additive "mass is stuff"
         (`mass_strictly_nonadditive_two_photons`).
       - Exact general 2-photon angle law (`two_photon_invMassSq_angle`):
         `invMassSq c (γ₁ + γ₂) = 2 E₁ E₂ (1 - ⟨n₁, n₂⟩)`, vanishing iff collinear (`n₁ = n₂`)
         and attaining its exact maximum `4 E₁ E₂` iff head-on (`n₂ = -n₁`).
    2. Section 2 — Boosting Einstein's Trapped-Photon Box via `Redshift` Doppler
       (`E = γ M c²`, `P = γ M v`, `m_i = E_trapped / c²`):
       - Forward/backward Doppler-shifted photons via `ToN.Physics.Redshift.dopplerFactor` under
         `ToN.Physics.Space.ClockFactor c v r`:
           `E_tot = (2 E₀) / r = γ M c²`,
           `P_tot = ((2 E₀) / (r c²)) v = γ M v` (`m_i = 2 E₀ / c²`),
           `E_tot² - c² P_tot² = (2 E₀)²` (exact `BiQuatQ` boost invariance!),
           `c² P_tot / E_tot = v`.
       - Exact low-speed kinetic expansion `E_tot - 2 E₀ = M v² / (r (1 + r))`
         (`box_kinetic_energy_exact_expansion`), strictly `≥ (1/2) M v²` with exact remainder
         proportional to `(1 - r) = (v/c)² / (1 + r)`.
       - Constructive Pythagorean rational boost family (`pythagorean_clockFactor`,
         `box_high_speed_energy_momentum_unbounded`): energy and momentum exceed ANY ceiling `B`
         while velocity remains strictly `< c`!
       - Direct bridge to `ToN.Physics.C` orthogonal loop speed (`box_boost_eq_c_over_loop_speed`).
    3. Section 3 — Exact Equivalence Principle `m_g = m_i` & Honest Negative Controls:
       - Direct bridge to `ToN.Physics.Gravity.von_laue_bound_clock`: trapped light in holding
         walls (`pHold = -pRad`) has `m_g = E_trapped / c² = m_i` (`equivalence_principle_mg_eq_mi`)
         and exact zero Eötvös parameter `η = 0` (`eotvos_eta_zero_for_trapped_energy`), contrasted
         with `2×` unbound 3D free light (`bound_box_vs_unbound_light_2x`).
       - Negative Control #1 (`newtonian_kinetic_exceeds_c`): classical `E_k = (1/2) m v²` exceeds
         `c` whenever `E_k > (1/2) m c²`, violating `ToN.Physics.C`'s orthogonality ceiling, while
         relativistic kinetic energy stays strictly subluminal (`relativistic_kinetic_exceeds_half_mc2_subluminal`).
       - Negative Control #2 (`additive_mass_contradicts_two_photon_decay`,
         `additive_mass_contradicts_binding_defect`): additive constituent mass `M = m₁ + m₂`
         contradicts both `π⁰ → γ + γ` invariant mass and nuclear binding-energy mass defect!
-/

import Kernel
import ToN.Physics.Space
import ToN.Physics.Redshift
import ToN.Physics.Gravity
import ToN.Physics.C

set_option autoImplicit false

namespace ToN.Physics.Mass

open Kernel.Algebra
open ToN.Physics.Space
open ToN.Physics.Redshift
open ToN.Physics.Gravity
open ToN.Physics.C

-- =====================================================================
-- 1. 4-MOMENTUM `BiQuatQ` / `(E, p)` INVARIANT & TRAPPED ZERO-MASS PHOTONS
-- =====================================================================

/-- Relativistic energy-momentum 4-vector `(E, p)` with scalar energy `E` and
    3-momentum `p ∈ Im(ℍ)` (`PureIm p`). -/
@[ext]
structure FourMom where
  E : Rat
  p : QuatQ

/-- Spatial 3-momentum condition (`p.w = 0`, i.e., `p ∈ Im(ℍ)`). -/
abbrev IsSpatialMom (fm : FourMom) : Prop := PureIm fm.p

/-- Componentwise addition of two 4-momenta (conservation of total energy and 3-momentum). -/
def addFourMom (a b : FourMom) : FourMom :=
  ⟨a.E + b.E, qAdd a.p b.p⟩

/-- Minkowski invariant mass-squared `(M c²)² = E² - c² ‖p‖²`. -/
def invMassSq (c : Rat) (fm : FourMom) : Rat :=
  fm.E * fm.E - c * c * qNorm2 fm.p

/-- Rest mass extracted from trapped energy via `m = E / c²`. -/
def restMassFromEnergy (c E : Rat) : Rat :=
  E / (c * c)

/-- Direct `Kernel.Algebra.BiQuatQ` encoding of 4-momentum: `P = E + I · (c · p)`. -/
def fourMomBiQuat (c : Rat) (fm : FourMom) : BiQuatQ :=
  ⟨qScale fm.E qOne, qScale c fm.p⟩

/-- Free massless photon 4-momentum with wavenumber magnitude `k` along direction `n`:
    `E = c · k`, `p = k · n`. -/
def photonFourMom (c k : Rat) (n : QuatQ) : FourMom :=
  ⟨c * k, qScale k n⟩

theorem addFourMom_spatial {a b : FourMom} (ha : IsSpatialMom a) (hb : IsSpatialMom b) :
    IsSpatialMom (addFourMom a b) := by
  simp only [IsSpatialMom, PureIm, addFourMom, qAdd, ha, hb]
  grind

theorem photonFourMom_spatial (c k : Rat) {n : QuatQ} (hn : PureIm n) :
    IsSpatialMom (photonFourMom c k n) := by
  simp only [IsSpatialMom, PureIm, photonFourMom, qScale, hn]
  grind

/-- **Theorem 1a (Exact Bridge to `Kernel.Algebra.BiQuatQ` and `ToN.Physics.Space`):**
    For any 4-momentum `fm = (E, p)` with `p ∈ Im(ℍ)`:
      1. Its biquaternion norm `P · qConj(P)` equals `invMassSq c fm` directly via
         `Kernel.Algebra.biQuat_minkowski_interval`.
      2. Its `BiQuatQ` representation matches `ToN.Physics.Space.eventBiQuat 1 E (c p_x) (c p_y) (c p_z)`
         and `invMassSq c fm` matches `ToN.Physics.Space.eventInterval`. -/
theorem fourMom_biQuat_interval (c : Rat) {fm : FourMom} (hp : IsSpatialMom fm) :
    bqMul (fourMomBiQuat c fm) (bqQConj (fourMomBiQuat c fm)) =
      ⟨qScale (invMassSq c fm) qOne, qZero⟩ ∧
    fourMomBiQuat c fm =
      eventBiQuat 1 fm.E (c * fm.p.x) (c * fm.p.y) (c * fm.p.z) ∧
    invMassSq c fm =
      eventInterval 1 fm.E (c * fm.p.x) (c * fm.p.y) (c * fm.p.z) := by
  have hcp : (qScale c fm.p).w = 0 := by
    simp only [qScale, hp]; grind
  have hbm := biQuat_minkowski_interval fm.E hcp
  have h1 : bqMul (fourMomBiQuat c fm) (bqQConj (fourMomBiQuat c fm)) =
      ⟨qScale (invMassSq c fm) qOne, qZero⟩ := by
    unfold fourMomBiQuat invMassSq
    rw [hbm, qNorm2_scale]
  have h2 : fourMomBiQuat c fm =
      eventBiQuat 1 fm.E (c * fm.p.x) (c * fm.p.y) (c * fm.p.z) := by
    unfold fourMomBiQuat eventBiQuat
    ext1
    · ext <;> simp only [qScale, qOne] <;> grind
    · ext <;> simp only [qScale, hp] <;> grind
  have h3 : invMassSq c fm =
      eventInterval 1 fm.E (c * fm.p.x) (c * fm.p.y) (c * fm.p.z) := by
    unfold invMassSq eventInterval
    simp only [qNorm2, qDot, hp]
    grind
  exact ⟨h1, h2, h3⟩

/-- Exact Minkowski cross-term formula for the invariant mass-squared of any composite system:
    `invMassSq(a + b) = invMassSq(a) + invMassSq(b) + 2 (E_a E_b - c² ⟨p_a, p_b⟩)`. -/
theorem invMassSq_add_general (c : Rat) (a b : FourMom) :
    invMassSq c (addFourMom a b) =
      invMassSq c a + invMassSq c b + 2 * (a.E * b.E - c * c * qDot a.p b.p) := by
  unfold invMassSq addFourMom
  simp only [qNorm2, qDot, qAdd]
  grind

/-- **Theorem 1b (Single Free Photon Has Exact Zero Invariant Mass):**
    Any free photon `(E, p)` with `E = c · k` and `‖p‖² = k²` has `invMassSq c fm = 0`! -/
theorem photon_zero_invMassSq (c k : Rat) {fm : FourMom}
    (hE : fm.E = c * k) (hp : qNorm2 fm.p = k * k) :
    invMassSq c fm = 0 := by
  unfold invMassSq
  rw [hE, hp]
  grind

theorem photonFourMom_zero_invMassSq (c k : Rat) {n : QuatQ} (hn : qNorm2 n = 1) :
    invMassSq c (photonFourMom c k n) = 0 := by
  apply photon_zero_invMassSq c k rfl
  simp only [photonFourMom, qNorm2_scale, hn]
  grind

/-- **Theorem 1c (Speed vs. Momentum Split — Unbounded Energy & Momentum at Fixed Speed `c`):**
    For a free photon along unit direction `n` (`qNorm2 n = 1`) at light speed `c > 0`:
      1. Every wavenumber `k > 0` has exact zero invariant mass and exact speed `E / k = c`
         (matching `ToN.Physics.C.orthogonality_speed_ceiling` with `v_loop = qZero`).
      2. Yet for ANY ceiling `B : Rat`, there exists explicit `k > 0` such that BOTH
         photon energy `E > B` AND momentum-squared `‖p‖² > B`! -/
theorem photon_energy_momentum_unbounded_at_speed_c {c : Rat} (hc : 0 < c)
    {n : QuatQ} (hn : qNorm2 n = 1) (B : Rat) :
    (∀ k : Rat, 0 < k →
      invMassSq c (photonFourMom c k n) = 0 ∧
      (photonFourMom c k n).E / k = c ∧
      qNorm2 (qScale c n) = c * c) ∧
    (∃ k : Rat, 0 < k ∧
      B < (photonFourMom c k n).E ∧
      B < qNorm2 (photonFourMom c k n).p) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · refine ⟨photonFourMom_zero_invMassSq c k hn, ?_, ?_⟩
    · simp only [photonFourMom]; grind
    · rw [qNorm2_scale, hn]; grind
  · rcases archimedean_nat (ratAbs B / c + ratAbs B + 1) with ⟨m, hm⟩
    let k : Rat := (m : Rat) + 1
    have hm_nn : (0 : Rat) ≤ (m : Rat) := Rat.natCast_nonneg
    have hk_ge1 : (1 : Rat) ≤ k := by dsimp only [k]; grind
    have hk_pos : (0 : Rat) < k := by grind
    have hB_le_abs : B ≤ ratAbs B := by unfold ratAbs; split <;> grind
    have habs_nn : (0 : Rat) ≤ ratAbs B := ratAbs_nonneg B
    have hdiv_nn : (0 : Rat) ≤ ratAbs B / c := rat_div_nonneg habs_nn hc
    have hB_div_lt_k : ratAbs B / c < k := by dsimp only [k]; grind
    have hB_lt_k : ratAbs B < k := by dsimp only [k]; grind
    have hmul_c := Rat.mul_lt_mul_of_pos_left hB_div_lt_k hc
    have hc0 : c ≠ 0 := by grind
    have hcancel : c * (ratAbs B / c) = ratAbs B := by grind
    rw [hcancel] at hmul_c
    have hE_gt : B < (photonFourMom c k n).E := by
      simp only [photonFourMom]; grind
    have hk_le_k2 : k ≤ k * k := by
      have := Rat.mul_le_mul_of_nonneg_right hk_ge1 (by grind : (0 : Rat) ≤ k)
      grind
    have hp_gt : B < qNorm2 (photonFourMom c k n).p := by
      simp only [photonFourMom, qNorm2_scale, hn]
      grind
    exact ⟨k, hk_pos, hE_gt, hp_gt⟩

/-- **Theorem 1d (TRAPPED OPPOSITE-PHOTON THEOREM — REST MASS FROM ZERO-MASS PARTS!):**
    Combine two strictly massless opposite photons `γ₁ = (c k, +k n)` and `γ₂ = (c k, -k n)`
    with `qNorm2 n = 1`, `c > 0`, `k > 0`:
      1. Both individual photons have exact `invMassSq = 0`.
      2. Their composite 3-momentum cancels to `qZero` (trapped at rest!).
      3. Their composite energy adds to `2 c k`.
      4. Their composite invariant mass-squared is EXACTLY `(2 c k)² > 0`! -/
theorem trapped_opposite_photons_rest_mass {c k : Rat} (hc : 0 < c) (hk : 0 < k)
    {n : QuatQ} (hn : qNorm2 n = 1) :
    let γ₁ := photonFourMom c k n
    let γ₂ := photonFourMom c k (qNeg n)
    let tot := addFourMom γ₁ γ₂
    invMassSq c γ₁ = 0 ∧
    invMassSq c γ₂ = 0 ∧
    tot.p = qZero ∧
    tot.E = 2 * c * k ∧
    invMassSq c tot = (2 * c * k) * (2 * c * k) ∧
    0 < invMassSq c tot := by
  have hneg_n : qNorm2 (qNeg n) = 1 := by
    simp only [qNorm2, qDot, qNeg] at hn ⊢; grind
  have h1 : invMassSq c (photonFourMom c k n) = 0 :=
    photonFourMom_zero_invMassSq c k hn
  have h2 : invMassSq c (photonFourMom c k (qNeg n)) = 0 :=
    photonFourMom_zero_invMassSq c k hneg_n
  have hp : (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))).p = qZero := by
    ext <;> simp only [addFourMom, photonFourMom, qAdd, qScale, qNeg, qZero] <;> grind
  have hE : (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))).E = 2 * c * k := by
    simp only [addFourMom, photonFourMom]; grind
  have hmsq : invMassSq c (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))) =
      (2 * c * k) * (2 * c * k) := by
    unfold invMassSq
    rw [hp, hE]
    simp only [qNorm2, qDot, qZero]
    grind
  have h2ck_pos : 0 < 2 * c * k := Rat.mul_pos (by grind : (0 : Rat) < 2 * c) hk
  have hpos : 0 < invMassSq c (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))) := by
    rw [hmsq]
    exact Rat.mul_pos h2ck_pos h2ck_pos
  exact ⟨h1, h2, hp, hE, hmsq, hpos⟩

/-- **Theorem 1e (Mass Is Strictly Non-Additive — Refuting "Mass Is Stuff"):**
    Two `m = 0` opposite photons trap total rest mass `M_tot = (2 c k) / c² = 2 k / c > 0 = 0 + 0`,
    satisfying exact `E = M_tot c²` and `(M_tot c²)² = invMassSq c (γ₁ + γ₂)`. -/
theorem mass_strictly_nonadditive_two_photons {c k : Rat} (hc : 0 < c) (hk : 0 < k)
    {n : QuatQ} (hn : qNorm2 n = 1) :
    let γ₁ := photonFourMom c k n
    let γ₂ := photonFourMom c k (qNeg n)
    let m_tot := restMassFromEnergy c (addFourMom γ₁ γ₂).E
    m_tot = 2 * k / c ∧
    m_tot * (c * c) = (addFourMom γ₁ γ₂).E ∧
    (m_tot * (c * c)) * (m_tot * (c * c)) = invMassSq c (addFourMom γ₁ γ₂) ∧
    (0 : Rat) + 0 < m_tot := by
  have htr := trapped_opposite_photons_rest_mass hc hk hn
  have hc0 : c ≠ 0 := by grind
  have hm_eq : restMassFromEnergy c (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))).E =
      2 * k / c := by
    unfold restMassFromEnergy
    rw [htr.2.2.2.1]
    grind
  have hEmc2 : restMassFromEnergy c (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))).E *
      (c * c) = (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))).E := by
    unfold restMassFromEnergy
    have hc2 : c * c ≠ 0 := by grind
    grind
  have hsq : (restMassFromEnergy c (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))).E *
      (c * c)) * (restMassFromEnergy c (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))).E *
      (c * c)) = invMassSq c (addFourMom (photonFourMom c k n) (photonFourMom c k (qNeg n))) := by
    rw [hEmc2, htr.2.2.2.1, htr.2.2.2.2.1]
  have hgt : (0 : Rat) + 0 < 2 * k / c := by
    have h2k : 0 < 2 * k := by grind
    have hdiv := rat_div_pos h2k hc
    grind
  exact ⟨hm_eq, hEmc2, hsq, by rw [hm_eq]; exact hgt⟩

/-- **Theorem 1f (Exact General Two-Photon Invariant Mass Angle Formula):**
    For ANY two massless photons `γ₁ = (c k₁, k₁ n₁)` and `γ₂ = (c k₂, k₂ n₂)` along unit
    directions `n₁, n₂` (`‖n₁‖² = ‖n₂‖² = 1`):
      `invMassSq c (γ₁ + γ₂) = 2 E₁ E₂ (1 - ⟨n₁, n₂⟩)`. -/
theorem two_photon_invMassSq_angle (c k₁ k₂ : Rat) {n₁ n₂ : QuatQ}
    (hn₁ : qNorm2 n₁ = 1) (hn₂ : qNorm2 n₂ = 1) :
    let γ₁ := photonFourMom c k₁ n₁
    let γ₂ := photonFourMom c k₂ n₂
    invMassSq c (addFourMom γ₁ γ₂) =
      2 * γ₁.E * γ₂.E * (1 - qDot n₁ n₂) := by
  dsimp only
  rw [invMassSq_add_general,
      photonFourMom_zero_invMassSq c k₁ hn₁,
      photonFourMom_zero_invMassSq c k₂ hn₂]
  simp only [photonFourMom, qDot_scale_left, qDot_scale_right]
  grind

/-- Exact unit-vector cosine characterization: for unit `n₁, n₂`,
    `-1 ≤ ⟨n₁, n₂⟩ ≤ 1`, `⟨n₁, n₂⟩ = 1 ↔ n₁ = n₂`, and `⟨n₁, n₂⟩ = -1 ↔ n₂ = -n₁`. -/
theorem unit_dot_bounds_and_poles {n₁ n₂ : QuatQ} (hn₁ : qNorm2 n₁ = 1) (hn₂ : qNorm2 n₂ = 1) :
    (-1 : Rat) ≤ qDot n₁ n₂ ∧
    qDot n₁ n₂ ≤ 1 ∧
    (qDot n₁ n₂ = 1 ↔ n₁ = n₂) ∧
    (qDot n₁ n₂ = -1 ↔ n₂ = qNeg n₁) := by
  have hsub_id : qNorm2 (qSub n₁ n₂) = 2 - 2 * qDot n₁ n₂ := by
    simp only [qNorm2, qDot, qSub] at hn₁ hn₂ ⊢; grind
  have hadd_id : qNorm2 (qAdd n₁ n₂) = 2 + 2 * qDot n₁ n₂ := by
    simp only [qNorm2, qDot, qAdd] at hn₁ hn₂ ⊢; grind
  have hsub_nn : 0 ≤ qNorm2 (qSub n₁ n₂) := qNorm2_nonneg _
  have hadd_nn : 0 ≤ qNorm2 (qAdd n₁ n₂) := qNorm2_nonneg _
  refine ⟨by grind, by grind, ?_, ?_⟩
  · constructor
    · intro h1
      have h0 : qNorm2 (qSub n₁ n₂) = 0 := by grind
      have hq := (qNorm2_eq_zero_iff (qSub n₁ n₂)).mp h0
      ext <;>
        (have hw := congrArg QuatQ.w hq;
         have hx := congrArg QuatQ.x hq;
         have hy := congrArg QuatQ.y hq;
         have hz := congrArg QuatQ.z hq;
         simp only [qSub, qZero] at hw hx hy hz; grind)
    · rintro rfl
      simp only [qNorm2] at hn₁; exact hn₁
  · constructor
    · intro hm1
      have h0 : qNorm2 (qAdd n₁ n₂) = 0 := by grind
      have hq := (qNorm2_eq_zero_iff (qAdd n₁ n₂)).mp h0
      ext <;>
        (have hw := congrArg QuatQ.w hq;
         have hx := congrArg QuatQ.x hq;
         have hy := congrArg QuatQ.y hq;
         have hz := congrArg QuatQ.z hq;
         simp only [qAdd, qNeg, qZero] at hw hx hy hz ⊢; grind)
    · rintro rfl
      rw [qDot_neg_right]
      simp only [qNorm2] at hn₁; grind

/-- **Theorem 1g (Collinear Zero Mass vs. Head-On Maximum `4 E₁ E₂`):**
    For two positive-energy photons (`c > 0, k₁ > 0, k₂ > 0`) along unit `n₁, n₂`:
      1. `0 ≤ invMassSq c (γ₁ + γ₂) ≤ 4 E₁ E₂`.
      2. `invMassSq c (γ₁ + γ₂) = 0 ↔ n₁ = n₂` (massless iff collinear!).
      3. `invMassSq c (γ₁ + γ₂) = 4 E₁ E₂ ↔ n₂ = -n₁` (maximal rest mass iff head-on!). -/
theorem two_photon_invMassSq_extrema {c k₁ k₂ : Rat} (hc : 0 < c) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {n₁ n₂ : QuatQ} (hn₁ : qNorm2 n₁ = 1) (hn₂ : qNorm2 n₂ = 1) :
    let γ₁ := photonFourMom c k₁ n₁
    let γ₂ := photonFourMom c k₂ n₂
    0 ≤ invMassSq c (addFourMom γ₁ γ₂) ∧
    invMassSq c (addFourMom γ₁ γ₂) ≤ 4 * γ₁.E * γ₂.E ∧
    (invMassSq c (addFourMom γ₁ γ₂) = 0 ↔ n₁ = n₂) ∧
    (invMassSq c (addFourMom γ₁ γ₂) = 4 * γ₁.E * γ₂.E ↔ n₂ = qNeg n₁) := by
  have hang := two_photon_invMassSq_angle c k₁ k₂ hn₁ hn₂
  have hb := unit_dot_bounds_and_poles hn₁ hn₂
  have hE1 : 0 < (photonFourMom c k₁ n₁).E := Rat.mul_pos hc hk₁
  have hE2 : 0 < (photonFourMom c k₂ n₂).E := Rat.mul_pos hc hk₂
  have h2E : 0 < 2 * (photonFourMom c k₁ n₁).E * (photonFourMom c k₂ n₂).E :=
    Rat.mul_pos (by grind) hE2
  dsimp only at hang ⊢
  rw [hang]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Rat.mul_nonneg (by grind) (by grind)
  · have hle2 : 1 - qDot n₁ n₂ ≤ 2 := by grind
    have hmul := Rat.mul_le_mul_of_nonneg_left hle2 (by grind : 0 ≤ 2 * (photonFourMom c k₁ n₁).E * (photonFourMom c k₂ n₂).E)
    grind
  · rw [← hb.2.2.1]
    have h2E_ne : 2 * (photonFourMom c k₁ n₁).E * (photonFourMom c k₂ n₂).E ≠ 0 := by grind
    constructor
    · intro h
      have h1m : 1 - qDot n₁ n₂ = 0 := by
        have hmul : (2 * (photonFourMom c k₁ n₁).E * (photonFourMom c k₂ n₂).E) *
            (1 - qDot n₁ n₂) = 0 := h
        grind
      grind
    · intro h; rw [h]; grind
  · rw [← hb.2.2.2]
    have h2E_ne : 2 * (photonFourMom c k₁ n₁).E * (photonFourMom c k₂ n₂).E ≠ 0 := by grind
    constructor
    · intro h
      have hdiff : (2 * (photonFourMom c k₁ n₁).E * (photonFourMom c k₂ n₂).E) *
          (1 - qDot n₁ n₂ - 2) = 0 := by grind
      grind
    · intro h; rw [h]; grind


-- =====================================================================
-- 2. BOOSTING EINSTEIN'S TRAPPED-PHOTON BOX VIA `Redshift` DOPPLER
--    (`E = γ M c²`, `P = γ M v`, `m_i = E_trapped / c²`)
-- =====================================================================

/-- Forward Doppler-shifted trapped photon energy in a box boosted at speed `v`:
    `E_+ = dopplerFactor c v r * E₀ = ((c + v) / (r c)) * E₀`. -/
def boxForwardEnergy (c v r E₀ : Rat) : Rat :=
  dopplerFactor c v r * E₀

/-- Backward Doppler-shifted trapped photon energy in a box boosted at speed `v`:
    `E_- = dopplerFactor c (-v) r * E₀ = ((c - v) / (r c)) * E₀`. -/
def boxBackwardEnergy (c v r E₀ : Rat) : Rat :=
  dopplerFactor c (-v) r * E₀

/-- Total boosted energy of the two-photon box: `E_tot = E_+ + E_-`. -/
def boxBoostedEnergy (c v r E₀ : Rat) : Rat :=
  boxForwardEnergy c v r E₀ + boxBackwardEnergy c v r E₀

/-- Total boosted momentum along the boost axis of the two-photon box: `P_tot = (E_+ - E_-) / c`. -/
def boxBoostedMom (c v r E₀ : Rat) : Rat :=
  (boxForwardEnergy c v r E₀ - boxBackwardEnergy c v r E₀) / c

/-- Full boosted 4-momentum of Einstein's two-photon box moving along unit axis `n`. -/
def boxBoostedFourMom (c v r E₀ : Rat) (n : QuatQ) : FourMom :=
  addFourMom
    ⟨boxForwardEnergy c v r E₀, qScale (boxForwardEnergy c v r E₀ / c) n⟩
    ⟨boxBackwardEnergy c v r E₀, qScale (boxBackwardEnergy c v r E₀ / c) (qNeg n)⟩

/-- Exact Doppler ratio form `(c ± v) / (r c)` bridged to `ToN.Physics.Redshift.dopplerFactor`. -/
theorem box_doppler_fraction_forms {c v r : Rat} (hcf : ClockFactor c v r) (E₀ : Rat) :
    boxForwardEnergy c v r E₀ = ((c + v) / (r * c)) * E₀ ∧
    boxBackwardEnergy c v r E₀ = ((c - v) / (r * c)) * E₀ := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero hcf
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero hcf
  unfold boxForwardEnergy boxBackwardEnergy dopplerFactor
  exact ⟨by grind, by grind⟩

/-- **Theorem 2a (EXACT RELATIVISTIC ENERGY, MOMENTUM & INERTIAL MASS `m_i = E_trapped / c²`!):**
    Under `ToN.Physics.Space.ClockFactor c v r`, boosting a rest-frame trapped-photon box
    (two photons of rest energy `E₀` each, total trapped energy `E_rest = 2 E₀`, inertial
    mass `M = (2 E₀) / c²`, Lorentz factor `γ = 1 / r`) yields:
      1. `E_tot = (2 E₀) / r = (1 / r) * (M * c²)` (`E = γ M c²`!),
      2. `P_tot = ((2 E₀) / (r c²)) * v = (1 / r) * M * v` (`P = γ M v`, proving `m_i = E_trapped / c²`!),
      3. `E_tot² - c² P_tot² = (2 E₀)²` (exact relativistic dispersion `E² - c² P² = (M c²)²`!),
      4. `c² P_tot = E_tot * v` (exact velocity-momentum relation `v = c² P / E`!). -/
theorem boosted_photon_box_exact {c v r : Rat} (hcf : ClockFactor c v r) (E₀ : Rat) :
    let M := restMassFromEnergy c (2 * E₀)
    let E_tot := boxBoostedEnergy c v r E₀
    let P_tot := boxBoostedMom c v r E₀
    E_tot = (2 * E₀) / r ∧
    E_tot = (1 / r) * (M * (c * c)) ∧
    P_tot = ((2 * E₀) / (r * c * c)) * v ∧
    P_tot = (1 / r) * M * v ∧
    E_tot * E_tot - c * c * (P_tot * P_tot) = (2 * E₀) * (2 * E₀) ∧
    c * c * P_tot = E_tot * v := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero hcf
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero hcf
  have hpy := hcf.2.2
  have hE : boxBoostedEnergy c v r E₀ = (2 * E₀) / r := by
    unfold boxBoostedEnergy boxForwardEnergy boxBackwardEnergy dopplerFactor
    grind
  have hP : boxBoostedMom c v r E₀ = ((2 * E₀) / (r * c * c)) * v := by
    unfold boxBoostedMom boxForwardEnergy boxBackwardEnergy dopplerFactor
    grind
  dsimp only
  unfold restMassFromEnergy
  refine ⟨hE, ?_, hP, ?_, ?_, ?_⟩
  · rw [hE]; grind
  · rw [hP]; grind
  · rw [hE, hP]
    have hsp := clockFactor_speed_sq hcf
    have hr2 : r * r ≠ 0 := by grind
    have hc2 : c * c ≠ 0 := by grind
    grind
  · rw [hE, hP]; grind

/-- **Theorem 2b (Exact `BiQuatQ` Invariant Mass Preservation Under Boost):**
    The full 4-momentum `boxBoostedFourMom c v r E₀ n` along any unit axis `n ∈ Im(ℍ)`
    has the EXACT same `invMassSq` and exact same `BiQuatQ` norm `(2 E₀)²` as the rest box! -/
theorem boosted_photon_box_biQuat_invariant {c v r : Rat} (hcf : ClockFactor c v r) (E₀ : Rat)
    {n : QuatQ} (hn_im : PureIm n) (hn_unit : qNorm2 n = 1) :
    let fm_boost := boxBoostedFourMom c v r E₀ n
    let fm_rest  := ⟨2 * E₀, qZero⟩
    fm_boost.E = boxBoostedEnergy c v r E₀ ∧
    fm_boost.p = qScale (boxBoostedMom c v r E₀) n ∧
    invMassSq c fm_boost = (2 * E₀) * (2 * E₀) ∧
    bqMul (fourMomBiQuat c fm_boost) (bqQConj (fourMomBiQuat c fm_boost)) =
      bqMul (fourMomBiQuat c fm_rest) (bqQConj (fourMomBiQuat c fm_rest)) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero hcf
  have hbox := boosted_photon_box_exact hcf E₀
  have hE_eq : (boxBoostedFourMom c v r E₀ n).E = boxBoostedEnergy c v r E₀ := rfl
  have hp_eq : (boxBoostedFourMom c v r E₀ n).p = qScale (boxBoostedMom c v r E₀) n := by
    ext <;> simp only [boxBoostedFourMom, addFourMom, boxBoostedMom, qAdd, qScale, qNeg] <;> grind
  have hsp_boost : IsSpatialMom (boxBoostedFourMom c v r E₀ n) := by
    rw [IsSpatialMom, hp_eq]
    simp only [PureIm, qScale, hn_im]; grind
  have hsp_rest : IsSpatialMom ⟨2 * E₀, qZero⟩ := rfl
  have hinv_boost : invMassSq c (boxBoostedFourMom c v r E₀ n) = (2 * E₀) * (2 * E₀) := by
    unfold invMassSq
    rw [hE_eq, hp_eq, qNorm2_scale, hn_unit]
    have hdisp := hbox.2.2.2.2.1
    grind
  have hinv_rest : invMassSq c ⟨2 * E₀, qZero⟩ = (2 * E₀) * (2 * E₀) := by
    unfold invMassSq
    simp only [qNorm2, qDot, qZero]; grind
  refine ⟨hE_eq, hp_eq, hinv_boost, ?_⟩
  rw [(fourMom_biQuat_interval c hsp_boost).1,
      (fourMom_biQuat_interval c hsp_rest).1,
      hinv_boost, hinv_rest]

/-- **Theorem 2c (Exact Low-Speed Kinetic Expansion `E_tot - 2 E₀ = M v² / (r (1 + r))`):**
    Let `M = 2 E₀ / c²`. Under `ClockFactor c v r`:
      1. Exact kinetic energy: `E_tot - 2 E₀ = M v² / (r (1 + r))`.
      2. Exact relativistic excess over Newtonian `(1/2) M v²`:
         `(E_tot - 2 E₀) - (1/2) M v² = ((1 - r) * (2 + r)) / (2 * r * (1 + r)) * M v²`,
         which is ALWAYS `≥ 0` for `E₀ > 0`, and vanishes iff `v = 0` (`r = 1`)! -/
theorem box_kinetic_energy_exact_expansion {c v r : Rat} (hcf : ClockFactor c v r) (E₀ : Rat) :
    let M := restMassFromEnergy c (2 * E₀)
    let Ek := boxBoostedEnergy c v r E₀ - 2 * E₀
    Ek = M * (v * v) / (r * (1 + r)) ∧
    Ek - (1 / 2) * M * (v * v) =
      ((1 - r) * (2 + r)) / (2 * r * (1 + r)) * (M * (v * v)) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero hcf
  have hr_pos : 0 < r := hcf.2.1
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero hcf
  have hr1 : 1 + r ≠ 0 := by grind
  have hpy := hcf.2.2
  have hE := (boosted_photon_box_exact hcf E₀).1
  dsimp only
  rw [hE]
  unfold restMassFromEnergy
  have h1 : (2 * E₀) / r - 2 * E₀ = (2 * E₀) / (c * c) * (v * v) / (r * (1 + r)) := by
    have hnum : 1 - r * r = (v * v) / (c * c) := by grind
    have hden : r * (1 + r) ≠ 0 := by grind
    have hmul : ((2 * E₀) / r - 2 * E₀) * (r * (1 + r)) =
        (2 * E₀) * (1 - r * r) := by grind
    rw [hnum] at hmul
    grind
  refine ⟨h1, ?_⟩
  rw [h1]
  have hden1 : r * (1 + r) ≠ 0 := by grind
  have hden2 : 2 * r * (1 + r) ≠ 0 := by grind
  grind

theorem box_kinetic_energy_ge_newtonian {c v r E₀ : Rat} (hcf : ClockFactor c v r) (hE₀ : 0 < E₀) :
    let M := restMassFromEnergy c (2 * E₀)
    (1 / 2) * M * (v * v) ≤ boxBoostedEnergy c v r E₀ - 2 * E₀ := by
  have hexp := box_kinetic_energy_exact_expansion hcf E₀
  have hr_pos : 0 < r := hcf.2.1
  have hr_le : r ≤ 1 := clockFactor_r_le_one hcf
  have hc2_pos : 0 < c * c := Rat.mul_pos hcf.1 hcf.1
  have hM_pos : 0 < restMassFromEnergy c (2 * E₀) :=
    rat_div_pos (by grind : (0 : Rat) < 2 * E₀) hc2_pos
  have hv2_nn : 0 ≤ v * v := rat_sq_nonneg v
  have hMv2_nn : 0 ≤ restMassFromEnergy c (2 * E₀) * (v * v) :=
    Rat.mul_nonneg (by grind) hv2_nn
  have hnum_nn : 0 ≤ (1 - r) * (2 + r) :=
    Rat.mul_nonneg (by grind) (by grind)
  have hden_pos : 0 < 2 * r * (1 + r) :=
    Rat.mul_pos (by grind : (0 : Rat) < 2 * r) (by grind)
  have hfrac_nn : 0 ≤ ((1 - r) * (2 + r)) / (2 * r * (1 + r)) :=
    rat_div_nonneg hnum_nn hden_pos
  have hdiff_nn : 0 ≤ ((1 - r) * (2 + r)) / (2 * r * (1 + r)) *
      (restMassFromEnergy c (2 * E₀) * (v * v)) :=
    Rat.mul_nonneg hfrac_nn hMv2_nn
  dsimp only at hexp ⊢
  grind

/-- Constructive rational Pythagorean boost family: for any `c > 0` and integer `m ≥ 2`,
    `v = c (m² - 1) / (m² + 1)` and `r = 2 m / (m² + 1)` satisfy exact `ClockFactor c v r`
    with `0 < v < c` and arbitrarily small `r` (`1 / r > m / 2`)! -/
theorem pythagorean_clockFactor {c : Rat} (hc : 0 < c) (n : Nat) :
    let m : Rat := (n : Rat) + 2
    let v : Rat := c * (m * m - 1) / (m * m + 1)
    let r : Rat := (2 * m) / (m * m + 1)
    ClockFactor c v r ∧ 0 < v ∧ v < c ∧ m / 2 < 1 / r := by
  dsimp only
  let m : Rat := (n : Rat) + 2
  have hn_nn : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have hm_ge2 : (2 : Rat) ≤ m := by dsimp only [m]; grind
  have hm_pos : (0 : Rat) < m := by grind
  have hm2_ge4 : (4 : Rat) ≤ m * m := by
    have := Rat.mul_le_mul_of_nonneg_left hm_ge2 (by grind : (0 : Rat) ≤ 2)
    have := Rat.mul_le_mul_of_nonneg_right hm_ge2 (by grind : (0 : Rat) ≤ m)
    grind
  have hden_pos : (0 : Rat) < m * m + 1 := by grind
  have hden_ne : m * m + 1 ≠ 0 := by grind
  have hc0 : c ≠ 0 := by grind
  have hr_pos : 0 < (2 * m) / (m * m + 1) := rat_div_pos (by grind) hden_pos
  have hpyth : ((2 * m) / (m * m + 1)) * ((2 * m) / (m * m + 1)) +
      (c * (m * m - 1) / (m * m + 1) / c) * (c * (m * m - 1) / (m * m + 1) / c) = 1 := by
    have hvc : c * (m * m - 1) / (m * m + 1) / c = (m * m - 1) / (m * m + 1) := by grind
    rw [hvc]
    grind
  have hcf : ClockFactor c (c * (m * m - 1) / (m * m + 1)) ((2 * m) / (m * m + 1)) :=
    ⟨hc, hr_pos, hpyth⟩
  have hv_pos : 0 < c * (m * m - 1) / (m * m + 1) :=
    rat_div_pos (Rat.mul_pos hc (by grind)) hden_pos
  have hv_lt_c : c * (m * m - 1) / (m * m + 1) < c :=
    (clockFactor_v_lt_c hcf).2
  have hinv_r : 1 / ((2 * m) / (m * m + 1)) = (m * m + 1) / (2 * m) := by
    have h2m : 2 * m ≠ 0 := by grind
    grind
  have hgt : m / 2 < 1 / ((2 * m) / (m * m + 1)) := by
    rw [hinv_r]
    have h2m_pos : 0 < 2 * m := by grind
    have hdiff : (m * m + 1) / (2 * m) - m / 2 = 1 / (2 * m) := by grind
    have hpos_diff : 0 < 1 / (2 * m) := rat_div_pos (by grind) h2m_pos
    grind
  exact ⟨hcf, hv_pos, hv_lt_c, hgt⟩

private theorem pyth_mom_alg {x y z d : Rat} (hx : x ≠ 0) (hy : y ≠ 0) (hd : d ≠ 0) :
    (2 * z) / ((2 * y / d) * x * x) * (x * (y * y - 1) / d) =
      (z / x) * ((y * y - 1) / y) := by
  have h1 : 2 * y / d ≠ 0 := by grind
  have h2 : (2 * y / d) * x * x ≠ 0 := by grind
  grind

private theorem pyth_ratio_gt_half {m : Rat} (hm : 2 ≤ m) :
    m / 2 < (m * m - 1) / m := by
  have hm_pos : 0 < m := by grind
  have hm2 : 4 ≤ m * m := by
    have := Rat.mul_le_mul_of_nonneg_right hm (by grind : (0 : Rat) ≤ m)
    grind
  have hdiff : (m * m - 1) / m - m / 2 = (m * m - 2) / (2 * m) := by grind
  have hpos : 0 < (m * m - 2) / (2 * m) := rat_div_pos (by grind) (by grind)
  grind

/-- **Theorem 2d (High-Speed Unbounded Energy & Momentum Strictly Below `c`!):**
    For ANY `c > 0`, `E₀ > 0`, and ANY target ceiling `B : Rat`, there exist explicit
    rational `v, r` satisfying `ClockFactor c v r` with `0 < v < c` such that BOTH
    boosted energy `E_tot > B` AND boosted momentum `P_tot > B`! -/
theorem box_high_speed_energy_momentum_unbounded {c E₀ : Rat} (hc : 0 < c) (hE₀ : 0 < E₀)
    (B : Rat) :
    ∃ v r : Rat, ClockFactor c v r ∧ 0 < v ∧ v < c ∧
      B < boxBoostedEnergy c v r E₀ ∧
      B < boxBoostedMom c v r E₀ := by
  have hc0 : c ≠ 0 := by grind
  have hE0_ne : E₀ ≠ 0 := by grind
  let target : Rat := ratAbs B / E₀ + 2 * (ratAbs B * c / E₀) + 4
  rcases archimedean_nat target with ⟨n, hn⟩
  have hpcf := pythagorean_clockFactor hc n
  let m : Rat := (n : Rat) + 2
  let v : Rat := c * (m * m - 1) / (m * m + 1)
  let r : Rat := (2 * m) / (m * m + 1)
  have hcf : ClockFactor c v r := hpcf.1
  have hv_pos : 0 < v := hpcf.2.1
  have hv_lt : v < c := hpcf.2.2.1
  have hinv_gt : m / 2 < 1 / r := hpcf.2.2.2
  have hbox := boosted_photon_box_exact hcf E₀
  have habs_ge : B ≤ ratAbs B := by unfold ratAbs; split <;> grind
  have habs_nn : 0 ≤ ratAbs B := ratAbs_nonneg B
  have hBc_nn : 0 ≤ ratAbs B * c := Rat.mul_nonneg habs_nn (by grind)
  have h1_nn : 0 ≤ ratAbs B / E₀ := rat_div_nonneg habs_nn hE₀
  have h2_nn : 0 ≤ ratAbs B * c / E₀ := rat_div_nonneg hBc_nn hE₀
  have hm_gt_B_E0 : ratAbs B / E₀ < m := by
    dsimp only [m, target] at hn ⊢; grind
  have hE_gt : B < boxBoostedEnergy c v r E₀ := by
    rw [hbox.1]
    have hmul : (2 * E₀) * (m / 2) < (2 * E₀) * (1 / r) :=
      Rat.mul_lt_mul_of_pos_left hinv_gt (by grind : (0 : Rat) < 2 * E₀)
    have hleft : (2 * E₀) * (m / 2) = E₀ * m := by grind
    have hright : (2 * E₀) * (1 / r) = (2 * E₀) / r := by grind
    have hEm : ratAbs B < E₀ * m := by
      have hm2 := Rat.mul_lt_mul_of_pos_left hm_gt_B_E0 hE₀
      have hcan : E₀ * (ratAbs B / E₀) = ratAbs B := by grind
      grind
    grind
  have hm_ge2 : (2 : Rat) ≤ m := by
    have : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
    dsimp only [m]; grind
  have hm_ne : m ≠ 0 := by grind
  have hden_ne : m * m + 1 ≠ 0 := by
    have : (0 : Rat) ≤ m * m := rat_sq_nonneg m
    grind
  have hP_exact : boxBoostedMom c v r E₀ = (E₀ / c) * ((m * m - 1) / m) := by
    rw [hbox.2.2.1]
    exact pyth_mom_alg hc0 hm_ne hden_ne
  have hratio_ge : m / 2 < (m * m - 1) / m := pyth_ratio_gt_half hm_ge2
  have hP_gt : B < boxBoostedMom c v r E₀ := by
    rw [hP_exact]
    have hEc_pos : 0 < E₀ / c := rat_div_pos hE₀ hc
    have hmul1 : (E₀ / c) * (m / 2) < (E₀ / c) * ((m * m - 1) / m) :=
      Rat.mul_lt_mul_of_pos_left hratio_ge hEc_pos
    have hm2_gt : ratAbs B * c / E₀ < m / 2 := by
      dsimp only [m, target] at hn ⊢; grind
    have hmul2 : (E₀ / c) * (ratAbs B * c / E₀) < (E₀ / c) * (m / 2) :=
      Rat.mul_lt_mul_of_pos_left hm2_gt hEc_pos
    have hcan : (E₀ / c) * (ratAbs B * c / E₀) = ratAbs B := by grind
    grind
  exact ⟨v, r, hcf, hv_pos, hv_lt, hE_gt, hP_gt⟩

/-- **Theorem 2e (Direct Bridge to `ToN.Physics.C` Orthogonal Loop Speed):**
    Under `ClockFactor c v r`, internal loop speed `v_loop = r · c` satisfies
    `v² + v_loop² = c²`, and the boosted energy is `E_tot = (2 E₀) · (c / v_loop)`:
    the same geometric ratio `c / v_loop = 1 / r` governs BOTH clock slowing AND inertial boost! -/
theorem box_boost_eq_c_over_loop_speed {c v r : Rat} (hcf : ClockFactor c v r) (E₀ : Rat) :
    let v_loop := r * c
    v * v + v_loop * v_loop = c * c ∧
    boxBoostedEnergy c v r E₀ = (2 * E₀) * (c / v_loop) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero hcf
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero hcf
  have horth := clockFactor_is_orthogonal_loop_speed hcf
  have hE := (boosted_photon_box_exact hcf E₀).1
  refine ⟨horth.1, ?_⟩
  rw [hE]
  grind


-- =====================================================================
-- 3. EXACT EQUIVALENCE PRINCIPLE `m_g = m_i` & NEGATIVE CONTROLS
-- =====================================================================

/-- Active gravitational mass `m_g = activeWeight / c²` built directly on
    `ToN.Physics.Gravity.activeWeight`. -/
def gravMass (c E pRad pHold V d : Rat) : Rat :=
  activeWeight E pRad pHold V d / (c * c)

/-- Eötvös equivalence-principle ratio `η(A, B) = 2 (r_A - r_B) / (r_A + r_B)`
    where `r_X = m_g(X) / m_i(X)`. -/
def eotvosEta (mg1 mi1 mg2 mi2 : Rat) : Rat :=
  2 * (mg1 / mi1 - mg2 / mi2) / (mg1 / mi1 + mg2 / mi2)

/-- **Theorem 3a (EXACT EQUIVALENCE PRINCIPLE `m_g = m_i` VIA VON LAUE BOUND CLOCK):**
    For a static trapped-light box (`pHold = -pRad`) with trapped energy `E_trapped = 2 E₀`:
      1. `activeWeight (2 E₀) pRad (-pRad) V 3 = 2 E₀` (`ToN.Physics.Gravity.von_laue_bound_clock`),
      2. Gravitational mass equals inertial mass identically: `m_g = m_i = (2 E₀) / c²`,
      3. `m_g - m_i = 0`! -/
theorem equivalence_principle_mg_eq_mi (c E₀ pRad V : Rat) :
    let E_trapped := 2 * E₀
    activeWeight E_trapped pRad (-pRad) V 3 = E_trapped ∧
    gravMass c E_trapped pRad (-pRad) V 3 = restMassFromEnergy c E_trapped ∧
    gravMass c E_trapped pRad (-pRad) V 3 - restMassFromEnergy c E_trapped = 0 := by
  have hvl := von_laue_bound_clock (2 * E₀) pRad V 3
  refine ⟨hvl, ?_, ?_⟩
  · unfold gravMass restMassFromEnergy
    rw [hvl]
  · unfold gravMass restMassFromEnergy
    rw [hvl]
    grind

/-- **Theorem 3b (Exact Zero Eötvös Parameter `η = 0` Across Arbitrary Trapped-Energy Bodies):**
    Any two bound trapped-energy bodies with positive energies `E₁, E₂ > 0` (regardless of
    internal radiation pressure `p₁, p₂` or volume `V₁, V₂`) have identical `m_g / m_i = 1`
    and exact `eotvosEta = 0` (MICROSCOPE universality of free fall)! -/
theorem eotvos_eta_zero_for_trapped_energy {c E₁ E₂ : Rat} (hc : c ≠ 0) (hE₁ : E₁ ≠ 0) (hE₂ : E₂ ≠ 0)
    (p₁ V₁ p₂ V₂ : Rat) :
    let mg1 := gravMass c E₁ p₁ (-p₁) V₁ 3
    let mi1 := restMassFromEnergy c E₁
    let mg2 := gravMass c E₂ p₂ (-p₂) V₂ 3
    let mi2 := restMassFromEnergy c E₂
    mg1 / mi1 = 1 ∧ mg2 / mi2 = 1 ∧ eotvosEta mg1 mi1 mg2 mi2 = 0 := by
  have h1 : gravMass c E₁ p₁ (-p₁) V₁ 3 = restMassFromEnergy c E₁ := by
    unfold gravMass restMassFromEnergy; rw [von_laue_bound_clock]
  have h2 : gravMass c E₂ p₂ (-p₂) V₂ 3 = restMassFromEnergy c E₂ := by
    unfold gravMass restMassFromEnergy; rw [von_laue_bound_clock]
  have hc2 : c * c ≠ 0 := by grind
  have hmi1 : restMassFromEnergy c E₁ ≠ 0 := by
    unfold restMassFromEnergy
    grind
  have hmi2 : restMassFromEnergy c E₂ ≠ 0 := by
    unfold restMassFromEnergy
    grind
  dsimp only
  rw [h1, h2]
  have hr1 : restMassFromEnergy c E₁ / restMassFromEnergy c E₁ = 1 := by grind
  have hr2 : restMassFromEnergy c E₂ / restMassFromEnergy c E₂ = 1 := by grind
  refine ⟨hr1, hr2, ?_⟩
  unfold eotvosEta
  rw [hr1, hr2]
  grind

/-- **Theorem 3c (Bound Trapped Box `1×` vs. Unbound Free 3D Light `2×`):**
    While wall-trapped light (`pHold = -pRad`) gravitates at `1× E` (`m_g = m_i`), unbound free
    3D radiation (`pHold = 0`, `3 pRad V = E`) gravitates at exact `2× E` (`von_laue_free_light_3d`)! -/
theorem bound_box_vs_unbound_light_2x {c E pRad V : Rat} (hc : c ≠ 0) (hfree : 3 * pRad * V = E) :
    gravMass c E pRad (-pRad) V 3 = restMassFromEnergy c E ∧
    gravMass c E pRad 0 V 3 = 2 * restMassFromEnergy c E := by
  unfold gravMass restMassFromEnergy
  rw [von_laue_bound_clock, von_laue_free_light_3d hfree]
  have hc2 : c * c ≠ 0 := by grind
  exact ⟨rfl, by grind⟩

/-- Classical Newtonian velocity-squared from kinetic energy `E_k = (1/2) m v²`: `v_N² = 2 E_k / m`. -/
def newtonianVelSq (m Ek : Rat) : Rat :=
  (2 * Ek) / m

/-- **Theorem 3d (NEGATIVE CONTROL #1 — Classical Newtonian `E_k = (1/2) m v²` Violates Speed `c`!):**
    Whenever kinetic energy `Ek > (1/2) m c²` (`m > 0`):
      1. Newtonian speed-squared strictly exceeds `c²`: `c² < newtonianVelSq m Ek`.
      2. NO orthogonal drift/loop decomposition (`v_drift ⊥ v_loop`, `‖v_drift + v_loop‖² = c²`)
         in `ToN.Physics.C` can ever realize `‖v_drift‖² = newtonianVelSq m Ek`! -/
theorem newtonian_kinetic_exceeds_c {m c Ek : Rat} (hm : 0 < m)
    (hEk : (1 / 2) * m * (c * c) < Ek) :
    c * c < newtonianVelSq m Ek ∧
    (¬ ∃ v_drift v_loop : QuatQ,
      qDot v_drift v_loop = 0 ∧
      qNorm2 (qAdd v_drift v_loop) = c * c ∧
      qNorm2 v_drift = newtonianVelSq m Ek) := by
  have hgt : c * c < newtonianVelSq m Ek := by
    unfold newtonianVelSq
    have h1 : 0 < 2 * Ek - c * c * m := by grind
    have h2 : 0 < (2 * Ek - c * c * m) / m := rat_div_pos h1 hm
    have h3 : (2 * Ek) / m - c * c = (2 * Ek - c * c * m) / m := by
      have hm0 : m ≠ 0 := by grind
      grind
    grind
  refine ⟨hgt, ?_⟩
  rintro ⟨vd, vl, horth, hsp, hvd⟩
  have hceil := (orthogonality_speed_ceiling horth hsp).2.1
  grind

/-- Constructive relativistic contrast to Negative Control #1: at `v = 4/5 c` (`ClockFactor 5 4 (3/5)`),
    relativistic kinetic energy `E_tot - 2 E₀ = (2/3) M c² > (1/2) M c²`, yet speed stays strictly `< c`! -/
theorem relativistic_kinetic_exceeds_half_mc2_subluminal {E₀ : Rat} (hE₀ : 0 < E₀) :
    let c : Rat := 5
    let v : Rat := 4
    let r : Rat := 3 / 5
    let M := restMassFromEnergy c (2 * E₀)
    ClockFactor c v r ∧
    (1 / 2) * M * (c * c) < boxBoostedEnergy c v r E₀ - 2 * E₀ ∧
    v * v < c * c := by
  have hcf : ClockFactor 5 4 (3 / 5) := ⟨by grind, by grind, by grind⟩
  have hE := (boosted_photon_box_exact hcf E₀).1
  dsimp only
  refine ⟨hcf, ?_, by grind⟩
  rw [hE]
  unfold restMassFromEnergy
  grind

/-- **Theorem 3e (NEGATIVE CONTROL #2a — Additive Constituent Mass Contradicts `π⁰ → γ + γ`!):**
    If total mass were simply the sum of constituent rest masses `M_add = m₁ + m₂`, then any
    two massless photons (`m₁ = m₂ = 0`) would force `(M_add c²)² = 0`, contradicting
    `invMassSq c (γ₁ + γ₂) > 0` for EVERY pair of non-collinear photons (`n₁ ≠ n₂`)! -/
theorem additive_mass_contradicts_two_photon_decay {c k₁ k₂ : Rat}
    (hc : 0 < c) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {n₁ n₂ : QuatQ} (hn₁ : qNorm2 n₁ = 1) (hn₂ : qNorm2 n₂ = 1) (hnc : n₁ ≠ n₂) :
    let γ₁ := photonFourMom c k₁ n₁
    let γ₂ := photonFourMom c k₂ n₂
    let M_add : Rat := 0 + 0
    invMassSq c γ₁ = 0 ∧
    invMassSq c γ₂ = 0 ∧
    0 < invMassSq c (addFourMom γ₁ γ₂) ∧
    (M_add * c * c) * (M_add * c * c) ≠ invMassSq c (addFourMom γ₁ γ₂) := by
  have h1 := photonFourMom_zero_invMassSq c k₁ hn₁
  have h2 := photonFourMom_zero_invMassSq c k₂ hn₂
  have hext := two_photon_invMassSq_extrema hc hk₁ hk₂ hn₁ hn₂
  have hne0 : invMassSq c (addFourMom (photonFourMom c k₁ n₁) (photonFourMom c k₂ n₂)) ≠ 0 := by
    intro h0
    exact hnc (hext.2.2.1.mp h0)
  have hpos : 0 < invMassSq c (addFourMom (photonFourMom c k₁ n₁) (photonFourMom c k₂ n₂)) := by
    have hnn := hext.1
    grind
  refine ⟨h1, h2, hpos, ?_⟩
  grind

/-- **Theorem 3f (NEGATIVE CONTROL #2b — Additive Constituent Mass Contradicts Binding Defect!):**
    For a bound system of constituents `(m₁, m₂)` with positive binding energy `B > 0`
    (`E_bound = (m₁ + m₂) c² - B`, e.g., `⁴He` losing `28.296 MeV`), the true bound mass
    `M_bound = E_bound / c²` is strictly LESS than `m₁ + m₂` by exact defect `B / c² > 0`! -/
theorem additive_mass_contradicts_binding_defect {c m₁ m₂ B : Rat}
    (hc : 0 < c) (hB : 0 < B) :
    let E_bound := (m₁ + m₂) * (c * c) - B
    let M_bound := restMassFromEnergy c E_bound
    M_bound = (m₁ + m₂) - B / (c * c) ∧
    M_bound < m₁ + m₂ ∧
    M_bound ≠ m₁ + m₂ := by
  have hc2_pos : 0 < c * c := Rat.mul_pos hc hc
  have hc2_ne : c * c ≠ 0 := by grind
  have hdefect_pos : 0 < B / (c * c) := rat_div_pos hB hc2_pos
  have heq : restMassFromEnergy c ((m₁ + m₂) * (c * c) - B) = (m₁ + m₂) - B / (c * c) := by
    unfold restMassFromEnergy
    grind
  dsimp only
  rw [heq]
  exact ⟨rfl, by grind, by grind⟩


-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: 4-Momentum `BiQuatQ` Invariant & Trapped Opposite-Photon Rest Mass
#print axioms addFourMom_spatial
#print axioms photonFourMom_spatial
#print axioms fourMom_biQuat_interval
#print axioms invMassSq_add_general
#print axioms photon_zero_invMassSq
#print axioms photonFourMom_zero_invMassSq
#print axioms photon_energy_momentum_unbounded_at_speed_c
#print axioms trapped_opposite_photons_rest_mass
#print axioms mass_strictly_nonadditive_two_photons
#print axioms two_photon_invMassSq_angle
#print axioms unit_dot_bounds_and_poles
#print axioms two_photon_invMassSq_extrema

-- Section 2: Boosting Einstein's Trapped-Photon Box via `Redshift` Doppler
#print axioms box_doppler_fraction_forms
#print axioms boosted_photon_box_exact
#print axioms boosted_photon_box_biQuat_invariant
#print axioms box_kinetic_energy_exact_expansion
#print axioms box_kinetic_energy_ge_newtonian
#print axioms pythagorean_clockFactor
#print axioms box_high_speed_energy_momentum_unbounded
#print axioms box_boost_eq_c_over_loop_speed

-- Section 3: Exact Equivalence Principle `m_g = m_i` & Negative Controls
#print axioms equivalence_principle_mg_eq_mi
#print axioms eotvos_eta_zero_for_trapped_energy
#print axioms bound_box_vs_unbound_light_2x
#print axioms newtonian_kinetic_exceeds_c
#print axioms relativistic_kinetic_exceeds_half_mc2_subluminal
#print axioms additive_mass_contradicts_two_photon_decay
#print axioms additive_mass_contradicts_binding_defect

end ToN.Physics.Mass
