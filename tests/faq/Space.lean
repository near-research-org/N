/-
  tests/faq/Space.lean — Proof-First Physics Pillar 1:
                           Flat 3D Euclidean Space, Michelson–Morley / Kennedy–Thorndike,
                           and the Exact Lorentz–Bell Equivalence Theorem

  Built directly on `kernel/` (`Kernel.Axioms`, `Kernel.Halting`, `Kernel.E`, `Kernel.Calculus`,
  `Kernel.Spin`), reusing `QuatQ`, `DualQ`, `BiQuatQ`, `PureIm`, `qNorm2`, `qDot`, `qSpinConj`,
  `rigidFrame`, `rigidFrame_comp`, `rigidFrame_conj_eq_inv`, `biQuat_minkowski_interval`, etc.
  with ZERO duplication, ZERO `sorry`, ZERO custom axioms, ZERO Mathlib (Lean 4.34.1 core).

  Proof-First, Observation-Second architecture:
    1. Section 1 — Flat 3D Euclidean Space (`Im ℍ` + `DualQ` `SE(3)`):
       - `distSq`, `rigidAct`, preservation of `PureIm`, symmetry, nonnegativity, definiteness.
       - Zero preferred origin (`distSq_translate`), exact 3D isotropy (`distSq_rotate`),
         full `SE(3)` distance invariance (`distSq_rigidAct`), composition (`rigidAct_comp`,
         bridged directly to `Kernel.Calculus.rigidFrame_comp`), two-sided inverse (`rigidAct_inv`,
         matching `Kernel.Calculus.rigidFrame_conj_eq_inv`), and exact zero-curvature Euclidean
         geometry (`law_of_cosines_3d`, `pythagoras_3d`).
    2. Section 2 — Gotcha #1: Michelson–Morley & Kennedy–Thorndike Inside Flat 3D Space:
       - Explicit kinematic postulate `ClockFactor c v r` (`0 < c`, `0 < r`, `r² + (v/c)² = 1`).
       - Exact subluminal bounds (`-c < v < c`), strict dilation iff motion (`v ≠ 0 ↔ r < 1`).
       - Exact Pythagorean diagonal light path (`tPerp_pythagorean_exact`) and closed-form
         parallel round-trip time (`tPar_closed_form`, `rigid_rod_ratio`).
       - Honest Disproof #1 (`rigid_rod_fails_michelson_morley`): rigid uncontracted rods in
         flat space provably violate Michelson–Morley (`tPerp < tPar`, hence `tPar ≠ tPerp`).
       - Physical rod contraction (`contracted_rod_passes_michelson_morley`): `Lpar = r · L`
         restores exact isotropy `tPar (r * L) c v = tPerp L c r` inside flat space.
       - Kennedy–Thorndike (`kennedy_thorndike_proper_time`): unequal arms `L₁, L₂` yield
         velocity-independent proper times `2 L₁ / c` and `2 L₂ / c` when BOTH rod contraction
         and clock slowing (`dτ = r dt`) hold; Honest Disproof #2
         (`kennedy_thorndike_needs_clock_dilation`): rod contraction without clock slowing fails.
    3. Section 3 — Exact Lorentz–Bell Equivalence Theorem:
       - Midpoint light-flash synchronization inside flat space produces the exact desync
         `tFront - tRear = v L / (r c²)` and ship-clock offset `r (tFront - tRear) = v L / c²`
         (`light_sync_desync_exact`).
       - Moving-observer coordinates `(lorentzT, lorentzX)` built from flat-space contraction,
         clock slowing, and light-sync preserve the 3+1D Minkowski interval
         (`flat_space_preserves_minkowski_interval`), the `Kernel.Calculus.BiQuatQ` interval
         (`flat_space_preserves_biQuat_interval`), exact reciprocity (`flat_space_lorentz_inv`),
         invariant light speed ±c (`flat_space_preserves_light_speed_pos/neg`), exact group
         composition with Einstein velocity addition (`clockFactor_comp`,
         `flat_space_lorentz_comp`), and exact Ives–Stilwell Doppler invariance
         (`ives_stilwell_exact`).
    4. Section 4 — Unified with `Kernel.Axioms` (`spaceRuleSystem`) & Complete `#print axioms` Audit:
       - `SpaceJudgment`, `SpaceRuleId`, `spaceRuleSystem`, `spaceRuleSystem_sound`, and
         strict `Kernel.Axioms.Independent` proofs for all core rules.
-/

import Kernel.Axioms
import Kernel.Halting
import Kernel.E
import Kernel.Calculus
import Kernel.Spin

set_option autoImplicit false

namespace FAQ.Space

open Kernel.Halting
open Kernel.E
open Kernel.Numbers
open Kernel.Limits
open Kernel.Calculus
open Kernel.Spin

-- =====================================================================
-- 1. FLAT 3D EUCLIDEAN SPACE (`Im ℍ` + `DualQ` `SE(3)`)
-- =====================================================================

/-- Squared Euclidean distance between two points in `ℍ` (and in flat 3D space `Im ℍ`). -/
def distSq (p q : QuatQ) : Rat := qNorm2 (qSub p q)

/-- Rigid-body `SE(3)` action on points in `Im ℍ`: rotate by spin `u ∈ S³`, then translate by `t`. -/
def rigidAct (u t p : QuatQ) : QuatQ := qAdd t (qSpinConj u p)

private theorem qSub_eq_add_neg (a b : QuatQ) : qSub a b = qAdd a (qNeg b) := by
  ext <;> simp only [qSub, qAdd, qNeg] <;> grind

private theorem qSpinConj_add (u a b : QuatQ) :
    qSpinConj u (qAdd a b) = qAdd (qSpinConj u a) (qSpinConj u b) := by
  simp only [qSpinConj, qMul_add_right, qMul_add_left]

private theorem qSpinConj_neg (u a : QuatQ) :
    qSpinConj u (qNeg a) = qNeg (qSpinConj u a) := by
  simp only [qSpinConj, qMul_neg_right, qMul_neg_left]

private theorem qSpinConj_sub (u a b : QuatQ) :
    qSpinConj u (qSub a b) = qSub (qSpinConj u a) (qSpinConj u b) := by
  rw [qSub_eq_add_neg, qSpinConj_add, qSpinConj_neg, ← qSub_eq_add_neg]

private theorem qAdd_neg_left_cancel (a : QuatQ) : qAdd (qNeg a) a = qZero := by
  ext <;> simp only [qAdd, qNeg, qZero] <;> grind

/-- **Theorem 1a (Closure in Flat 3D Space `Im ℍ`):**
    Every rigid motion with pure 3D translation `t ∈ Im ℍ` keeps every 3D point `p ∈ Im ℍ`
    inside flat 3D space `Im ℍ`. -/
theorem rigidAct_preserves_pureIm (u : QuatQ) {t p : QuatQ}
    (ht : PureIm t) (hp : PureIm p) :
    PureIm (rigidAct u t p) := by
  simp only [rigidAct, PureIm, qAdd, ht, qSpinConj_preserves_im u p hp]
  grind

/-- **Theorem 1b (Symmetry of Squared Euclidean Distance):** -/
theorem distSq_symm (p q : QuatQ) : distSq p q = distSq q p := by
  simp only [distSq, qNorm2, qDot, qSub]
  grind

/-- **Theorem 1c (Nonnegativity of Squared Euclidean Distance):** -/
theorem distSq_nonneg (p q : QuatQ) : 0 ≤ distSq p q :=
  qNorm2_nonneg (qSub p q)

/-- **Theorem 1d (Definiteness of Squared Euclidean Distance):** -/
theorem distSq_eq_zero_iff (p q : QuatQ) : distSq p q = 0 ↔ p = q := by
  rw [distSq, qNorm2_eq_zero_iff]
  constructor
  · intro h
    have hw := congrArg QuatQ.w h
    have hx := congrArg QuatQ.x h
    have hy := congrArg QuatQ.y h
    have hz := congrArg QuatQ.z h
    simp only [qSub, qZero] at hw hx hy hz
    ext <;> grind
  · intro h
    subst h
    exact qSub_self p

/-- **Theorem 1e (Zero Preferred Origin — Exact Translation Invariance):**
    Shifting every point by any `t` preserves all pairwise distances identically. -/
theorem distSq_translate (t p q : QuatQ) :
    distSq (qAdd t p) (qAdd t q) = distSq p q := by
  have hsub : qSub (qAdd t p) (qAdd t q) = qSub p q := by
    ext <;> simp only [qSub, qAdd] <;> grind
  simp only [distSq, hsub]

/-- **Theorem 1f (Exact 3D Isotropy — Rotation Invariance):**
    Any unit spin rotation `u ∈ S³` (`qNorm2 u = 1`) preserves all pairwise distances identically. -/
theorem distSq_rotate {u : QuatQ} (hu : qNorm2 u = 1) (p q : QuatQ) :
    distSq (qSpinConj u p) (qSpinConj u q) = distSq p q := by
  simp only [distSq, ← qSpinConj_sub, qSpinConj_preserves_norm hu]

/-- **Theorem 1g (Full `SE(3)` Distance Invariance):** -/
theorem distSq_rigidAct {u : QuatQ} (hu : qNorm2 u = 1) (t p q : QuatQ) :
    distSq (rigidAct u t p) (rigidAct u t q) = distSq p q := by
  unfold rigidAct
  rw [distSq_translate, distSq_rotate hu]

/-- **Theorem 1h (Direct `DualQ` `rigidFrame` Point-Action Bridge):**
    Left-multiplying a point frame `rigidFrame qOne p` by `rigidFrame u t` applies `rigidAct u t p`
    directly via `Kernel.Calculus.rigidFrame_comp`. -/
theorem rigidFrame_act_point {u : QuatQ} (hu : qNorm2 u = 1) (t p : QuatQ) :
    dMul (rigidFrame u t) (rigidFrame qOne p) = rigidFrame u (rigidAct u t p) := by
  rw [rigidFrame_comp hu t qOne p, qMul_one_right]
  rfl

/-- **Theorem 1i (`SE(3)` Action Composition — Matching `Kernel.Calculus.rigidFrame_comp`):** -/
theorem rigidAct_comp {u₁ : QuatQ} (_hu₁ : qNorm2 u₁ = 1) (t₁ u₂ t₂ p : QuatQ) :
    rigidAct u₁ t₁ (rigidAct u₂ t₂ p) =
      rigidAct (qMul u₁ u₂) (qAdd t₁ (qSpinConj u₁ t₂)) p := by
  unfold rigidAct
  rw [qSpinConj_add, ← qAdd_assoc, qSpinConj_comp]
  rfl

/-- **Theorem 1j (`SE(3)` Action Inverse — Matching `Kernel.Calculus.rigidFrame_conj_eq_inv`):** -/
theorem rigidAct_inv {u : QuatQ} (hu : qNorm2 u = 1) (t p : QuatQ) :
    rigidAct (qConj u) (qNeg (qSpinConj (qConj u) t)) (rigidAct u t p) = p := by
  have hcu : qNorm2 (qConj u) = 1 := by
    have : qNorm2 (qConj u) = qNorm2 u := by simp only [qNorm2, qDot, qConj]; grind
    rw [this, hu]
  have hmul : qMul (qConj u) u = qOne := by
    have hnorm : qMul (qConj u) u = qScale (qNorm2 u) qOne := by
      ext <;> simp only [qMul, qConj, qScale, qNorm2, qDot, qOne] <;> grind
    rw [hnorm, hu, qScale_one]
  rw [rigidAct_comp hcu, qAdd_neg_left_cancel, hmul]
  unfold rigidAct
  rw [qAdd_zero_left, congrFun qSpinConj_one p]
  rfl

/-- **Theorem 1k (Direct `DualQ` Inverse Frame Bridge via `Kernel.Calculus.rigidFrame_conj_eq_inv`):**
    Conjugating `rigidFrame u t` produces the exact inverse `DualQ` frame whose point action
    undoes `rigidAct u t p` back to `p`. -/
theorem rigidFrame_inv_act_point {u t : QuatQ} (hu : qNorm2 u = 1) (ht : PureIm t) (p : QuatQ) :
    dMul (dConj (rigidFrame u t)) (rigidFrame qOne (rigidAct u t p)) =
      rigidFrame (qConj u) p := by
  have hcu : qNorm2 (qConj u) = 1 := by
    have : qNorm2 (qConj u) = qNorm2 u := by simp only [qNorm2, qDot, qConj]; grind
    rw [this, hu]
  rw [rigidFrame_conj_eq_inv hu ht, rigidFrame_act_point hcu, rigidAct_inv hu t p]

/-- **Theorem 1l (Exact 3D Euclidean Law of Cosines — Zero Spatial Curvature):** -/
theorem law_of_cosines_3d (a b c : QuatQ) :
    distSq b c = distSq b a + distSq c a - 2 * qDot (qSub b a) (qSub c a) := by
  simp only [distSq, qNorm2, qDot, qSub]
  grind

/-- **Theorem 1m (Exact 3D Pythagorean Theorem in Flat Space):** -/
theorem pythagoras_3d {a b c : QuatQ} (horth : qDot (qSub b a) (qSub c a) = 0) :
    distSq b c = distSq b a + distSq c a := by
  rw [law_of_cosines_3d a b c, horth]
  grind

-- =====================================================================
-- 2. GOTCHA #1: MICHELSON–MORLEY & KENNEDY–THORNDIKE INSIDE FLAT 3D SPACE
-- =====================================================================

/-- Explicit physical kinematic postulate inside flat 3D space:
    light travels at constant speed `c > 0`, and a system drifting at velocity `v`
    carries a positive clock-rate factor `r > 0` satisfying `r² + (v/c)² = 1`. -/
def ClockFactor (c v r : Rat) : Prop :=
  0 < c ∧ 0 < r ∧ r * r + (v / c) * (v / c) = 1

theorem clockFactor_c_ne_zero {c v r : Rat} (h : ClockFactor c v r) : c ≠ 0 := by
  have := h.1
  grind

theorem clockFactor_r_ne_zero {c v r : Rat} (h : ClockFactor c v r) : r ≠ 0 := by
  have := h.2.1
  grind

theorem clockFactor_speed_sq {c v r : Rat} (h : ClockFactor c v r) :
    c * c - v * v = (c * r) * (c * r) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hpy := h.2.2
  grind

theorem clockFactor_r_le_one {c v r : Rat} (h : ClockFactor c v r) : r ≤ 1 := by
  have hsq : 0 ≤ (v / c) * (v / c) := rat_sq_nonneg (v / c)
  have hr2 : r * r ≤ 1 := by have := h.2.2; grind
  apply Decidable.byContradiction
  intro hnot
  have hgt : 1 < r := by grind
  have h1 : 1 * r < r * r := Rat.mul_lt_mul_of_pos_right hgt h.2.1
  grind

theorem clockFactor_v_lt_c {c v r : Rat} (h : ClockFactor c v r) : -c < v ∧ v < c := by
  have hcr_pos : 0 < c * r := Rat.mul_pos h.1 h.2.1
  have hcr_sq_pos : 0 < (c * r) * (c * r) := Rat.mul_pos hcr_pos hcr_pos
  have hdiff : c * c - v * v = (c * r) * (c * r) := clockFactor_speed_sq h
  have hv2_lt : v * v < c * c := by grind
  constructor
  · apply Decidable.byContradiction
    intro hnot
    have hge : c ≤ -v := by grind
    have hneg_pos : 0 < -v := by have := h.1; grind
    have hm1 : c * c ≤ (-v) * c := Rat.mul_le_mul_of_nonneg_right hge (by have := h.1; grind)
    have hm2 : (-v) * c ≤ (-v) * (-v) := Rat.mul_le_mul_of_nonneg_left hge (by grind)
    grind
  · apply Decidable.byContradiction
    intro hnot
    have hge : c ≤ v := by grind
    have hm1 : c * c ≤ v * c := Rat.mul_le_mul_of_nonneg_right hge (by have := h.1; grind)
    have hm2 : v * c ≤ v * v := Rat.mul_le_mul_of_nonneg_left hge (by have := h.1; grind)
    grind

theorem clockFactor_c_sub_v_pos {c v r : Rat} (h : ClockFactor c v r) : 0 < c - v := by
  have := (clockFactor_v_lt_c h).2
  grind

theorem clockFactor_c_add_v_pos {c v r : Rat} (h : ClockFactor c v r) : 0 < c + v := by
  have := (clockFactor_v_lt_c h).1
  grind

theorem clockFactor_c_sub_v_ne_zero {c v r : Rat} (h : ClockFactor c v r) : c - v ≠ 0 := by
  have := clockFactor_c_sub_v_pos h
  grind

theorem clockFactor_c_add_v_ne_zero {c v r : Rat} (h : ClockFactor c v r) : c + v ≠ 0 := by
  have := clockFactor_c_add_v_pos h
  grind

/-- **Theorem 2a (Motion ↔ Strict Clock Slowing):**
    Under `ClockFactor c v r`, the system moves (`v ≠ 0`) if and only if `r < 1`. -/
theorem clockFactor_v_ne_zero_iff_r_lt_one {c v r : Rat} (h : ClockFactor c v r) :
    v ≠ 0 ↔ r < 1 := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr_le : r ≤ 1 := clockFactor_r_le_one h
  have hpy := h.2.2
  constructor
  · intro hv
    have hvc : v / c ≠ 0 := by grind
    have hpos : 0 < (v / c) * (v / c) := by
      by_cases hp : 0 < v / c
      · exact Rat.mul_pos hp hp
      · have hn : 0 < -(v / c) := by grind
        have hsq := Rat.mul_pos hn hn
        grind
    have hr2_lt : r * r < 1 := by grind
    apply Decidable.byContradiction
    intro hnot
    have hr1 : r = 1 := by grind
    rw [hr1] at hr2_lt
    grind
  · intro hr_lt hv0
    rw [hv0] at hpy
    have h1 : r * r < 1 * r := Rat.mul_lt_mul_of_pos_right hr_lt h.2.1
    grind

/-- Flat-space round-trip coordinate travel time for a light pulse along a perpendicular arm
    of length `L` moving orthogonally at speed `v` (with clock factor `r`). -/
def tPerp (L c r : Rat) : Rat := (2 * L) / (c * r)

/-- Flat-space round-trip coordinate travel time for a light pulse along a parallel arm
    of physical length `Lpar` moving along its own axis at speed `v`. -/
def tPar (Lpar c v : Rat) : Rat := Lpar / (c - v) + Lpar / (c + v)

/-- **Theorem 2b (Exact Flat-Space Pythagorean Diagonal Light Path):**
    In one half-leg `tPerp L c r / 2`, the transverse mirror advances by `v · (tPerp / 2)`
    while light crosses transverse distance `L` along a hypotenuse of length `c · (tPerp / 2)`. -/
theorem tPerp_pythagorean_exact {c v r : Rat} (h : ClockFactor c v r) (L : Rat) :
    (v * (tPerp L c r / 2)) ^ 2 + L ^ 2 = (c * (tPerp L c r / 2)) ^ 2 := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hcr0 : c * r ≠ 0 := by grind
  have hsq : c * c - v * v = (c * r) * (c * r) := clockFactor_speed_sq h
  have hpow : ∀ x : Rat, x ^ 2 = x * x := fun x => by grind
  rw [hpow, hpow, hpow]
  unfold tPerp
  grind

/-- **Theorem 2c (Exact Closed Form of Flat-Space Parallel Round-Trip Time):** -/
theorem tPar_closed_form {c v r : Rat} (h : ClockFactor c v r) (Lpar : Rat) :
    tPar Lpar c v = (2 * Lpar) / (c * (r * r)) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hcm : c - v ≠ 0 := clockFactor_c_sub_v_ne_zero h
  have hcp : c + v ≠ 0 := clockFactor_c_add_v_ne_zero h
  have hsq : c * c - v * v = (c * r) * (c * r) := clockFactor_speed_sq h
  unfold tPar
  grind

/-- **Theorem 2d (Exact Rigid-Rod Anisotropy Ratio):**
    For an uncontracted rigid rod (`Lpar = L`), `tPar L c v = (1 / r) · tPerp L c r`. -/
theorem rigid_rod_ratio {c v r : Rat} (h : ClockFactor c v r) (L : Rat) :
    tPar L c v = (1 / r) * tPerp L c r := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  rw [tPar_closed_form h L]
  unfold tPerp
  grind

/-- **Theorem 2e (Honest Disproof #1 — Rigid Uncontracted Rods FAIL Michelson–Morley!):**
    Inside flat 3D space with constant light speed `c`, if both arms remain rigidly equal
    (`Lpar = L > 0`) at any nonzero drift `v ≠ 0`, the parallel round-trip time is strictly
    longer than the perpendicular round-trip time (`tPerp < tPar`, hence `tPar ≠ tPerp`). -/
theorem rigid_rod_fails_michelson_morley {c v r L : Rat}
    (h : ClockFactor c v r) (hL : 0 < L) (hv : v ≠ 0) :
    tPerp L c r < tPar L c v ∧ tPar L c v ≠ tPerp L c r := by
  have hr_lt : r < 1 := (clockFactor_v_ne_zero_iff_r_lt_one h).mp hv
  have hcr_pos : 0 < c * r := Rat.mul_pos h.1 h.2.1
  have htp_pos : 0 < tPerp L c r := rat_div_pos (by grind) hcr_pos
  have hdiff_pos : 0 < (1 - r) / r := rat_div_pos (by grind) h.2.1
  have hmul_pos : 0 < ((1 - r) / r) * tPerp L c r := Rat.mul_pos hdiff_pos htp_pos
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hratio : tPar L c v = (1 / r) * tPerp L c r := rigid_rod_ratio h L
  have hsub : tPar L c v - tPerp L c r = ((1 - r) / r) * tPerp L c r := by
    rw [hratio]
    grind
  have hlt : tPerp L c r < tPar L c v := by grind
  exact ⟨hlt, by grind⟩

/-- **Theorem 2f (Flat-Space Physical Rod Contraction PASSES Michelson–Morley Identically):**
    Contracting the moving parallel arm by the exact clock factor `Lpar = r · L` restores
    exact round-trip isotropy `tPar (r * L) c v = tPerp L c r` inside flat 3D space! -/
theorem contracted_rod_passes_michelson_morley {c v r : Rat}
    (h : ClockFactor c v r) (L : Rat) :
    tPar (r * L) c v = tPerp L c r := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  rw [tPar_closed_form h (r * L)]
  unfold tPerp
  grind

/-- **Theorem 2g (Kennedy–Thorndike Proper-Time Invariance for Arbitrary Unequal Arms):**
    On the moving ship's own slowed clock (`dτ = r · dt`), BOTH unequal arms `L₁, L₂` yield
    proper round-trip times `2 L₁ / c` and `2 L₂ / c` — 100% independent of velocity `v`! -/
theorem kennedy_thorndike_proper_time {c v r : Rat}
    (h : ClockFactor c v r) (L₁ L₂ : Rat) :
    r * tPar (r * L₁) c v = 2 * L₁ / c ∧ r * tPerp L₂ c r = 2 * L₂ / c := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  rw [contracted_rod_passes_michelson_morley h L₁]
  unfold tPerp
  constructor <;> grind

/-- **Theorem 2h (Honest Disproof #2 — Kennedy–Thorndike Strictly Requires Clock Dilation!):**
    Even with a physically contracted rod (`Lpar = r · L`), an undilated lab clock measures
    velocity-dependent round-trip time `tPar (r * L) c v > 2 L / c` whenever `L > 0` and `v ≠ 0`. -/
theorem kennedy_thorndike_needs_clock_dilation {c v r L : Rat}
    (h : ClockFactor c v r) (hL : 0 < L) (hv : v ≠ 0) :
    2 * L / c < tPar (r * L) c v ∧ tPar (r * L) c v ≠ 2 * L / c := by
  have hr_lt : r < 1 := (clockFactor_v_ne_zero_iff_r_lt_one h).mp hv
  have hbase_pos : 0 < 2 * L / c := rat_div_pos (by grind) h.1
  have hdiff_pos : 0 < (1 - r) / r := rat_div_pos (by grind) h.2.1
  have hmul_pos : 0 < ((1 - r) / r) * (2 * L / c) := Rat.mul_pos hdiff_pos hbase_pos
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hpar : tPar (r * L) c v = (2 * L) / (c * r) := by
    rw [contracted_rod_passes_michelson_morley h L]
    rfl
  have hsub : tPar (r * L) c v - 2 * L / c = ((1 - r) / r) * (2 * L / c) := by
    rw [hpar]
    grind
  have hlt : 2 * L / c < tPar (r * L) c v := by grind
  exact ⟨hlt, by grind⟩

-- =====================================================================
-- 3. EXACT LORENTZ–BELL EQUIVALENCE THEOREM
--    (Flat 3D Space + Contraction/Clock/Sync ⟺ 3+1D Minkowski `BiQuatQ`)
-- =====================================================================

/-- Flat-space arrival time at the rear wall of a light pulse fired from the midpoint
    of a contracted ship (physical length `r · L`) drifting at velocity `v`. -/
def tRear (L c v r : Rat) : Rat := (r * L) / (2 * (c + v))

/-- Flat-space arrival time at the front wall of a light pulse fired from the midpoint
    of a contracted ship (physical length `r · L`) drifting at velocity `v`. -/
def tFront (L c v r : Rat) : Rat := (r * L) / (2 * (c - v))

/-- **Theorem 3a (Exact Midpoint Light-Sync Offset Inside Flat Space):**
    Inside flat 3D space, a midpoint light flash reaches the front wall later than the rear wall
    by `Δt = (v · L) / (r · c²)`; on the ship's own slowed clock (`dτ = r · dt`), this equals the
    exact Einstein relativity-of-simultaneity offset `r · Δt = (v · L) / c²`! -/
theorem light_sync_desync_exact {c v r : Rat} (h : ClockFactor c v r) (L : Rat) :
    tFront L c v r - tRear L c v r = (v * L) / (r * c * c) ∧
    r * (tFront L c v r - tRear L c v r) = (v * L) / (c * c) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hcm : c - v ≠ 0 := clockFactor_c_sub_v_ne_zero h
  have hcp : c + v ≠ 0 := clockFactor_c_add_v_ne_zero h
  have h2cm : 2 * (c - v) ≠ 0 := by grind
  have h2cp : 2 * (c + v) ≠ 0 := by grind
  have hc2 : c * c ≠ 0 := by grind
  have hrc2 : r * c * c ≠ 0 := by grind
  have hsq : c * c - v * v = (c * r) * (c * r) := clockFactor_speed_sq h
  unfold tFront tRear
  have h1 : (r * L) / (2 * (c - v)) - (r * L) / (2 * (c + v)) = (v * L) / (r * c * c) := by
    grind
  refine ⟨h1, ?_⟩
  rw [h1]
  grind

/-- Moving-observer time coordinate built inside flat space from slowed clocks (`1/r`)
    and midpoint light-flash synchronization (`- v·x / c²`). -/
def lorentzT (c v r t x : Rat) : Rat := (t - (v * x) / (c * c)) / r

/-- Moving-observer spatial coordinate built inside flat space from Galilean drift (`x - v·t`)
    measured with contracted rods (`1/r`). -/
def lorentzX (v r t x : Rat) : Rat := (x - v * t) / r

/-- Exact 3+1D Minkowski quadratic interval `(c·t)² - (x² + y² + z²)`. -/
def eventInterval (c t x y z : Rat) : Rat :=
  (c * t) * (c * t) - (x * x + y * y + z * z)

/-- Direct `Kernel.Calculus.BiQuatQ` encoding of a 3+1D spacetime event `(c·t) + I·(x i + y j + z k)`. -/
def eventBiQuat (c t x y z : Rat) : BiQuatQ :=
  ⟨qScale (c * t) qOne, ⟨0, x, y, z⟩⟩

theorem eventBiQuat_interval (c t x y z : Rat) :
    bqMul (eventBiQuat c t x y z) (bqQConj (eventBiQuat c t x y z)) =
      ⟨qScale (eventInterval c t x y z) qOne, qZero⟩ := by
  have hm := biQuat_minkowski_interval (c * t) (v := ⟨0, x, y, z⟩) rfl
  unfold eventBiQuat eventInterval
  rw [hm]
  congr 1
  congr 1
  simp only [qNorm2, qDot]
  grind

/-- **Theorem 3b (Exact Flat-Space → Minkowski Interval Invariance):**
    Moving-observer coordinates `(lorentzT, lorentzX)` built from flat-space rod contraction,
    clock slowing, and light synchronization preserve `eventInterval` identically! -/
theorem flat_space_preserves_minkowski_interval {c v r : Rat} (h : ClockFactor c v r)
    (t x y z : Rat) :
    eventInterval c (lorentzT c v r t x) (lorentzX v r t x) y z = eventInterval c t x y z := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hpy := h.2.2
  unfold eventInterval lorentzT lorentzX
  grind

/-- **Theorem 3c (Exact `BiQuatQ` Interval Invariance via `Kernel.Calculus.biQuat_minkowski_interval`):**
    The `BiQuatQ` norm `X · X̄` is identically invariant under flat-space moving-observer boosts! -/
theorem flat_space_preserves_biQuat_interval {c v r : Rat} (h : ClockFactor c v r)
    (t x y z : Rat) :
    bqMul (eventBiQuat c (lorentzT c v r t x) (lorentzX v r t x) y z)
      (bqQConj (eventBiQuat c (lorentzT c v r t x) (lorentzX v r t x) y z)) =
    bqMul (eventBiQuat c t x y z) (bqQConj (eventBiQuat c t x y z)) := by
  rw [eventBiQuat_interval, eventBiQuat_interval, flat_space_preserves_minkowski_interval h t x y z]

/-- Opposite drift velocity `-v` shares the exact same `ClockFactor`. -/
theorem clockFactor_neg {c v r : Rat} (h : ClockFactor c v r) : ClockFactor c (-v) r := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hpy := h.2.2
  grind

/-- **Theorem 3d (Complete Observational Reciprocity — Exact Two-Sided Boost Inverse):**
    Applying `-v` with the same clock factor `r` is the exact two-sided inverse of `(lorentzT, lorentzX)`:
    no internal experiment can distinguish the rest frame from any inertial moving frame! -/
theorem flat_space_lorentz_inv {c v r : Rat} (h : ClockFactor c v r) (t x : Rat) :
    lorentzT c (-v) r (lorentzT c v r t x) (lorentzX v r t x) = t ∧
    lorentzX (-v) r (lorentzT c v r t x) (lorentzX v r t x) = x ∧
    lorentzT c v r (lorentzT c (-v) r t x) (lorentzX (-v) r t x) = t ∧
    lorentzX v r (lorentzT c (-v) r t x) (lorentzX (-v) r t x) = x := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  have hpy := h.2.2
  unfold lorentzT lorentzX
  refine ⟨by grind, by grind, by grind, by grind⟩

/-- **Theorem 3e (Exact Invariance of Forward Light Speed `+c`):** -/
theorem flat_space_preserves_light_speed_pos {c v r t x : Rat} (h : ClockFactor c v r)
    (hx : x = c * t) :
    lorentzX v r t x = c * lorentzT c v r t x := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  subst hx
  unfold lorentzX lorentzT
  grind

/-- **Theorem 3f (Exact Invariance of Backward Light Speed `-c`):** -/
theorem flat_space_preserves_light_speed_neg {c v r t x : Rat} (h : ClockFactor c v r)
    (hx : x = -c * t) :
    lorentzX v r t x = -(c * lorentzT c v r t x) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  subst hx
  unfold lorentzX lorentzT
  grind

/-- Einstein velocity composition law emerging directly from chaining two flat-space boosts. -/
def velComp (c v₁ v₂ : Rat) : Rat := (v₁ + v₂) / (1 + (v₁ * v₂) / (c * c))

/-- Exact composed clock factor emerging from chaining two flat-space boosts. -/
def clockFactorComp (c v₁ r₁ v₂ r₂ : Rat) : Rat :=
  (r₁ * r₂) / (1 + (v₁ * v₂) / (c * c))

private theorem clockFactor_comp_denom_pos {c v₁ r₁ v₂ r₂ : Rat}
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

/-- **Theorem 3g (Closure of `ClockFactor` Under Relativistic Velocity Composition):** -/
theorem clockFactor_comp {c v₁ r₁ v₂ r₂ : Rat}
    (h1 : ClockFactor c v₁ r₁) (h2 : ClockFactor c v₂ r₂) :
    ClockFactor c (velComp c v₁ v₂) (clockFactorComp c v₁ r₁ v₂ r₂) := by
  have hd_pos : 0 < 1 + (v₁ * v₂) / (c * c) := clockFactor_comp_denom_pos h1 h2
  have hd0 : 1 + (v₁ * v₂) / (c * c) ≠ 0 := by grind
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h1
  have hc2 : c * c ≠ 0 := by grind
  have hpy1 := h1.2.2
  have hpy2 := h2.2.2
  refine ⟨h1.1, rat_div_pos (Rat.mul_pos h1.2.1 h2.2.1) hd_pos, ?_⟩
  unfold velComp clockFactorComp
  let d := 1 + (v₁ * v₂) / (c * c)
  have hd : d ≠ 0 := hd0
  have hnum : (r₁ * r₂) * (r₁ * r₂) + ((v₁ + v₂) / c) * ((v₁ + v₂) / c) = d * d := by
    have hr1 : r₁ * r₁ = 1 - (v₁ / c) * (v₁ / c) := by grind
    have hr2 : r₂ * r₂ = 1 - (v₂ / c) * (v₂ / c) := by grind
    have hmul : (r₁ * r₂) * (r₁ * r₂) = (r₁ * r₁) * (r₂ * r₂) := by grind
    rw [hmul, hr1, hr2]
    dsimp only [d]
    grind
  have hdiv : ((r₁ * r₂) / d) * ((r₁ * r₂) / d) +
      (((v₁ + v₂) / d) / c) * (((v₁ + v₂) / d) / c) =
      ((r₁ * r₂) * (r₁ * r₂) + ((v₁ + v₂) / c) * ((v₁ + v₂) / c)) / (d * d) := by
    have hd2 : d * d ≠ 0 := by grind
    grind
  change ((r₁ * r₂) / d) * ((r₁ * r₂) / d) +
    (((v₁ + v₂) / d) / c) * (((v₁ + v₂) / d) / c) = 1
  rw [hdiv, hnum]
  have hd2 : d * d ≠ 0 := by grind
  grind

/-- **Theorem 3h (Exact Boost Group Composition Law Inside Flat Space):**
    Chaining flat-space boosts `(v₁, r₁)` and `(v₂, r₂)` equals a single boost at Einstein
    composed velocity `velComp c v₁ v₂` with clock factor `clockFactorComp c v₁ r₁ v₂ r₂`! -/
theorem flat_space_lorentz_comp {c v₁ r₁ v₂ r₂ : Rat}
    (h1 : ClockFactor c v₁ r₁) (h2 : ClockFactor c v₂ r₂) (t x : Rat) :
    lorentzT c v₂ r₂ (lorentzT c v₁ r₁ t x) (lorentzX v₁ r₁ t x) =
      lorentzT c (velComp c v₁ v₂) (clockFactorComp c v₁ r₁ v₂ r₂) t x ∧
    lorentzX v₂ r₂ (lorentzT c v₁ r₁ t x) (lorentzX v₁ r₁ t x) =
      lorentzX (velComp c v₁ v₂) (clockFactorComp c v₁ r₁ v₂ r₂) t x := by
  have hd_pos : 0 < 1 + (v₁ * v₂) / (c * c) := clockFactor_comp_denom_pos h1 h2
  have hd0 : 1 + (v₁ * v₂) / (c * c) ≠ 0 := by grind
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h1
  have hr1 : r₁ ≠ 0 := clockFactor_r_ne_zero h1
  have hr2 : r₂ ≠ 0 := clockFactor_r_ne_zero h2
  unfold lorentzT lorentzX velComp clockFactorComp
  exact ⟨by grind, by grind⟩

/-- Flat-space relativistic parallel Doppler frequency `ν_p = ν₀ · r / (1 - v/c)`. -/
def dopplerParallel (c v r ν₀ : Rat) : Rat := ν₀ * r / (1 - v / c)

/-- Flat-space relativistic anti-parallel Doppler frequency `ν_a = ν₀ · r / (1 + v/c)`. -/
def dopplerAntiParallel (c v r ν₀ : Rat) : Rat := ν₀ * r / (1 + v / c)

/-- **Theorem 3i (Exact Ives–Stilwell Optical Doppler Identity):**
    The geometric product `ν_p · ν_a` of parallel and anti-parallel Doppler-shifted frequencies
    from a slowed moving clock equals `ν₀²` identically (pure transverse clock dilation cancels
    first-order classical Doppler shift)! -/
theorem ives_stilwell_exact {c v r : Rat} (h : ClockFactor c v r) (ν₀ : Rat) :
    dopplerParallel c v r ν₀ * dopplerAntiParallel c v r ν₀ = ν₀ * ν₀ := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hcm : c - v ≠ 0 := clockFactor_c_sub_v_ne_zero h
  have hcp : c + v ≠ 0 := clockFactor_c_add_v_ne_zero h
  have h1m : 1 - v / c ≠ 0 := by grind
  have h1p : 1 + v / c ≠ 0 := by grind
  have hpy := h.2.2
  unfold dopplerParallel dopplerAntiParallel
  grind

/-- Lab lifetime `τ_lab = τ₀ / r` of an unstable particle whose internal clock runs at rate `r`. -/
def dilatedLifetime (r τ₀ : Rat) : Rat := τ₀ / r

/-- **Theorem 3j (Exact Time-Dilation Lifetime Law):**
    A particle with proper lifetime `τ₀` whose clock runs at rate `r` survives `τ_lab = τ₀ / r`
    in the lab frame, with strict lifetime extension `τ₀ < dilatedLifetime r τ₀` whenever `v ≠ 0`. -/
theorem dilated_lifetime_exact {c v r τ₀ : Rat} (h : ClockFactor c v r) :
    r * dilatedLifetime r τ₀ = τ₀ ∧
    (0 < τ₀ → v ≠ 0 → τ₀ < dilatedLifetime r τ₀) := by
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  refine ⟨by unfold dilatedLifetime; grind, ?_⟩
  intro hτ hv
  have hr_lt : r < 1 := (clockFactor_v_ne_zero_iff_r_lt_one h).mp hv
  have hdiff : 0 < (1 - r) / r := rat_div_pos (by grind) h.2.1
  have hmul : 0 < ((1 - r) / r) * τ₀ := Rat.mul_pos hdiff hτ
  unfold dilatedLifetime
  have hsub : τ₀ / r - τ₀ = ((1 - r) / r) * τ₀ := by grind
  grind

-- =====================================================================
-- 4. UNIFIED WITH `Kernel.Axioms` (`spaceRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying flat 3D `SE(3)` geometry, Michelson–Morley disproof & resolution,
    Kennedy–Thorndike proper-time invariance, and Lorentz–Bell Minkowski equivalence
    inside `Kernel.Axioms.RuleSystem`. -/
inductive SpaceJudgment where
  | clockSystem        : Rat → Rat → Rat → SpaceJudgment
  | se3Flat            : QuatQ → QuatQ → QuatQ → QuatQ → SpaceJudgment
  | rigidFailsMM       : Rat → Rat → Rat → Rat → SpaceJudgment
  | contractedPassesMM : Rat → Rat → Rat → Rat → SpaceJudgment
  | lorentzBell        : Rat → Rat → Rat → Rat → Rat → Rat → Rat → SpaceJudgment

inductive SpaceRuleId where
  | observeClockFactor    : SpaceRuleId
  | se3Flatness           : SpaceRuleId
  | rigidRodFailsMM       : SpaceRuleId
  | contractedRodPassesMM : SpaceRuleId
  | lorentzBellEquiv      : SpaceRuleId
  deriving DecidableEq, Repr

abbrev spaceRuleSystem : Kernel.Axioms.RuleSystem.{0, 0} SpaceJudgment where
  Id := SpaceRuleId
  step
    | .observeClockFactor =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ (c v r : Rat), ClockFactor c v r ∧ j = .clockSystem c v r
    | .se3Flatness =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ (u t p q : QuatQ), qNorm2 u = 1 ∧ j = .se3Flat u t p q
    | .rigidRodFailsMM => fun P cl =>
        ∃ (c v r L : Rat),
          0 < L ∧ v ≠ 0 ∧
          P = (fun p => p = .clockSystem c v r) ∧
          cl = .rigidFailsMM c v r L
    | .contractedRodPassesMM => fun P cl =>
        ∃ (c v r L : Rat),
          P = (fun p => p = .clockSystem c v r) ∧
          cl = .contractedPassesMM c v r L
    | .lorentzBellEquiv => fun P cl =>
        ∃ (c v r t x y z : Rat),
          P = (fun p => p = .clockSystem c v r) ∧
          cl = .lorentzBell c v r t x y z

/-- **Theorem 4a (Soundness of `spaceRuleSystem`):**
    Every derivable judgment in `spaceRuleSystem` holds as a machine-verified theorem
    of flat-space kinematics and Lorentz–Bell equivalence! -/
theorem spaceRuleSystem_sound {j : SpaceJudgment}
    (hd : Kernel.Axioms.Derives spaceRuleSystem j) :
    match j with
    | .clockSystem c v r => ClockFactor c v r
    | .se3Flat u t p q =>
        distSq (rigidAct u t p) (rigidAct u t q) = distSq p q
    | .rigidFailsMM c v r L =>
        tPerp L c r < tPar L c v ∧ tPar L c v ≠ tPerp L c r
    | .contractedPassesMM c v r L =>
        tPar (r * L) c v = tPerp L c r ∧ r * tPar (r * L) c v = 2 * L / c
    | .lorentzBell c v r t x y z =>
        eventInterval c (lorentzT c v r t x) (lorentzX v r t x) y z = eventInterval c t x y z ∧
        bqMul (eventBiQuat c (lorentzT c v r t x) (lorentzX v r t x) y z)
          (bqQConj (eventBiQuat c (lorentzT c v r t x) (lorentzX v r t x) y z)) =
        bqMul (eventBiQuat c t x y z) (bqQConj (eventBiQuat c t x y z)) := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | observeClockFactor =>
          rcases h with ⟨_, c, v, r, hcf, rfl⟩
          exact hcf
      | se3Flatness =>
          rcases h with ⟨_, u, t, p, q, hu, rfl⟩
          exact distSq_rigidAct hu t p q
      | rigidRodFailsMM =>
          rcases h with ⟨c, v, r, L, hL, hv, rfl, rfl⟩
          have hcf : ClockFactor c v r := ih (.clockSystem c v r) rfl
          exact rigid_rod_fails_michelson_morley hcf hL hv
      | contractedRodPassesMM =>
          rcases h with ⟨c, v, r, L, rfl, rfl⟩
          have hcf : ClockFactor c v r := ih (.clockSystem c v r) rfl
          exact ⟨contracted_rod_passes_michelson_morley hcf L,
                 (kennedy_thorndike_proper_time hcf L L).1⟩
      | lorentzBellEquiv =>
          rcases h with ⟨c, v, r, t, x, y, z, rfl, rfl⟩
          have hcf : ClockFactor c v r := ih (.clockSystem c v r) rfl
          exact ⟨flat_space_preserves_minkowski_interval hcf t x y z,
                 flat_space_preserves_biQuat_interval hcf t x y z⟩

theorem spaceRuleSystem_clock_derives {c v r : Rat} (hcf : ClockFactor c v r) :
    Kernel.Axioms.Derives spaceRuleSystem (.clockSystem c v r) :=
  Kernel.Axioms.Derives.step (S := spaceRuleSystem) .observeClockFactor
    ⟨rfl, c, v, r, hcf, rfl⟩ (fun _ hp => False.elim hp)

theorem spaceRuleSystem_se3Flat_derives {u : QuatQ} (hu : qNorm2 u = 1) (t p q : QuatQ) :
    Kernel.Axioms.Derives spaceRuleSystem (.se3Flat u t p q) :=
  Kernel.Axioms.Derives.step (S := spaceRuleSystem) .se3Flatness
    ⟨rfl, u, t, p, q, hu, rfl⟩ (fun _ hp => False.elim hp)

theorem spaceRuleSystem_rigidFailsMM_derives {c v r L : Rat}
    (hcf : ClockFactor c v r) (hL : 0 < L) (hv : v ≠ 0) :
    Kernel.Axioms.Derives spaceRuleSystem (.rigidFailsMM c v r L) := by
  refine Kernel.Axioms.Derives.step (S := spaceRuleSystem) .rigidRodFailsMM
    ⟨c, v, r, L, hL, hv, rfl, rfl⟩ ?_
  rintro p rfl
  exact spaceRuleSystem_clock_derives hcf

theorem spaceRuleSystem_contractedPassesMM_derives {c v r : Rat}
    (hcf : ClockFactor c v r) (L : Rat) :
    Kernel.Axioms.Derives spaceRuleSystem (.contractedPassesMM c v r L) := by
  refine Kernel.Axioms.Derives.step (S := spaceRuleSystem) .contractedRodPassesMM
    ⟨c, v, r, L, rfl, rfl⟩ ?_
  rintro p rfl
  exact spaceRuleSystem_clock_derives hcf

theorem spaceRuleSystem_lorentzBell_derives {c v r : Rat}
    (hcf : ClockFactor c v r) (t x y z : Rat) :
    Kernel.Axioms.Derives spaceRuleSystem (.lorentzBell c v r t x y z) := by
  refine Kernel.Axioms.Derives.step (S := spaceRuleSystem) .lorentzBellEquiv
    ⟨c, v, r, t, x, y, z, rfl, rfl⟩ ?_
  rintro p rfl
  exact spaceRuleSystem_clock_derives hcf

/-- Exact 3-4-5 rational witness of `ClockFactor`: `c = 5, v = 3, r = 4/5`. -/
theorem clockFactor_345 : ClockFactor 5 3 (4 / 5) := by
  refine ⟨by grind, by grind, by grind⟩

/-- **Theorem 4b (Strict Independence of `se3Flatness`):** -/
theorem spaceRuleSystem_se3Flatness_independent :
    Kernel.Axioms.Independent spaceRuleSystem .se3Flatness := by
  have hu : qNorm2 qOne = 1 := by simp only [qNorm2, qDot, qOne]; grind
  refine ⟨.se3Flat qOne qZero qI qJ,
          spaceRuleSystem_se3Flat_derives hu qZero qI qJ, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | se3Flatness =>
          exact r.property hr
      | rigidRodFailsMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | contractedRodPassesMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | lorentzBellEquiv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 4c (Strict Independence of `rigidRodFailsMM`):** -/
theorem spaceRuleSystem_rigidRodFailsMM_independent :
    Kernel.Axioms.Independent spaceRuleSystem .rigidRodFailsMM := by
  refine ⟨.rigidFailsMM 5 3 (4 / 5) 1,
          spaceRuleSystem_rigidFailsMM_derives clockFactor_345 (by grind) (by grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | se3Flatness =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | rigidRodFailsMM =>
          exact r.property hr
      | contractedRodPassesMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | lorentzBellEquiv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 4d (Strict Independence of `contractedRodPassesMM`):** -/
theorem spaceRuleSystem_contractedRodPassesMM_independent :
    Kernel.Axioms.Independent spaceRuleSystem .contractedRodPassesMM := by
  refine ⟨.contractedPassesMM 5 3 (4 / 5) 1,
          spaceRuleSystem_contractedPassesMM_derives clockFactor_345 1, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | se3Flatness =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | rigidRodFailsMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | contractedRodPassesMM =>
          exact r.property hr
      | lorentzBellEquiv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 4e (Strict Independence of `lorentzBellEquiv`):** -/
theorem spaceRuleSystem_lorentzBellEquiv_independent :
    Kernel.Axioms.Independent spaceRuleSystem .lorentzBellEquiv := by
  refine ⟨.lorentzBell 5 3 (4 / 5) 1 0 0 0,
          spaceRuleSystem_lorentzBell_derives clockFactor_345 1 0 0 0, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | se3Flatness =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | rigidRodFailsMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | contractedRodPassesMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | lorentzBellEquiv =>
          exact r.property hr

/-- **Theorem 4f (Strict Independence of the Explicit Kinematic Postulate `observeClockFactor`):** -/
theorem spaceRuleSystem_observeClockFactor_independent :
    Kernel.Axioms.Independent spaceRuleSystem .observeClockFactor := by
  refine ⟨.clockSystem 5 3 (4 / 5),
          spaceRuleSystem_clock_derives clockFactor_345, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeClockFactor =>
          exact r.property hr
      | se3Flatness =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | rigidRodFailsMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, heq⟩; cases heq
      | contractedRodPassesMM =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | lorentzBellEquiv =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, heq⟩; cases heq

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: Flat 3D Euclidean Space (`Im ℍ` + `SE(3)`)
#print axioms rigidAct_preserves_pureIm
#print axioms distSq_symm
#print axioms distSq_nonneg
#print axioms distSq_eq_zero_iff
#print axioms distSq_translate
#print axioms distSq_rotate
#print axioms distSq_rigidAct
#print axioms rigidFrame_act_point
#print axioms rigidAct_comp
#print axioms rigidAct_inv
#print axioms rigidFrame_inv_act_point
#print axioms law_of_cosines_3d
#print axioms pythagoras_3d

-- Section 2: Michelson–Morley & Kennedy–Thorndike Inside Flat 3D Space
#print axioms clockFactor_c_ne_zero
#print axioms clockFactor_r_ne_zero
#print axioms clockFactor_speed_sq
#print axioms clockFactor_r_le_one
#print axioms clockFactor_v_lt_c
#print axioms clockFactor_c_sub_v_pos
#print axioms clockFactor_c_add_v_pos
#print axioms clockFactor_c_sub_v_ne_zero
#print axioms clockFactor_c_add_v_ne_zero
#print axioms clockFactor_v_ne_zero_iff_r_lt_one
#print axioms tPerp_pythagorean_exact
#print axioms tPar_closed_form
#print axioms rigid_rod_ratio
#print axioms rigid_rod_fails_michelson_morley
#print axioms contracted_rod_passes_michelson_morley
#print axioms kennedy_thorndike_proper_time
#print axioms kennedy_thorndike_needs_clock_dilation

-- Section 3: Exact Lorentz–Bell Equivalence Theorem
#print axioms light_sync_desync_exact
#print axioms eventBiQuat_interval
#print axioms flat_space_preserves_minkowski_interval
#print axioms flat_space_preserves_biQuat_interval
#print axioms clockFactor_neg
#print axioms flat_space_lorentz_inv
#print axioms flat_space_preserves_light_speed_pos
#print axioms flat_space_preserves_light_speed_neg
#print axioms clockFactor_comp
#print axioms flat_space_lorentz_comp
#print axioms ives_stilwell_exact
#print axioms dilated_lifetime_exact

-- Section 4: `Kernel.Axioms.RuleSystem` Soundness & Independence
#print axioms spaceRuleSystem_sound
#print axioms spaceRuleSystem_clock_derives
#print axioms spaceRuleSystem_se3Flat_derives
#print axioms spaceRuleSystem_rigidFailsMM_derives
#print axioms spaceRuleSystem_contractedPassesMM_derives
#print axioms spaceRuleSystem_lorentzBell_derives
#print axioms clockFactor_345
#print axioms spaceRuleSystem_se3Flatness_independent
#print axioms spaceRuleSystem_rigidRodFailsMM_independent
#print axioms spaceRuleSystem_contractedRodPassesMM_independent
#print axioms spaceRuleSystem_lorentzBellEquiv_independent
#print axioms spaceRuleSystem_observeClockFactor_independent

end FAQ.Space
