/-
  tests/faq/Slit.lean — Proof-First Physics Pillar 4:
                          Dissolving Double-Slit "Wave–Particle Duality",
                          "Conscious Observer Collapse", Complementarity (`V² + D² = 1`),
                          and "Retrocausal Quantum Eraser" Myths via Continuous Quaternion
                          Spin-Flows, Quadratic Energy Readout, and 4D Orthogonality

  Built directly on `kernel/` (`Kernel.Axioms`, `Kernel.Halting`, `Kernel.E`, `Kernel.Spin`)
  and Pillars 1–2 (`FAQ.Space`, `FAQ.Spooky`), reusing `QuatQ`, `PureIm`, `InComplexPlane`,
  `qZero`, `qOne`, `qNegOne`, `qI`, `qJ`, `qK`, `qAdd`, `qSub`, `qNeg`, `qScale`, `qConj`,
  `qMul`, `qRel`, `qIm`, `qDot`, `qNorm2`, `qCross`, `qSpinConj`, `ratAbs`, `qNorm2_qCross`,
  `UnitDir`, `unitDir_qI`, `unitDir_qJ`, `unitDir_qK`, `dir345Pos`, `qDot_spinConj`, and
  `Kernel.Axioms.RuleSystem` with ZERO duplication, ZERO `sorry`, ZERO custom axioms,
  ZERO Mathlib (Lean 4.34.1 core).

  Proof-First, Observation-Second architecture:
    1. Section 1 — Continuous Spin-Flow Interference vs. Classical Marble Failure:
       - `classicalIntensity`, `flowIntensity`, `interferenceTerm`.
       - `flowIntensity_decomp` (`‖q₁ + q₂‖² = ‖q₁‖² + ‖q₂‖² + 2⟨q₁, q₂⟩`),
         `flowIntensity_nonneg`, `flowIntensity_rot_invariant`,
         `flowIntensity_right_phase_invariant`.
       - **Honest Negative Control #1 (`classical_forbids_dark_fringe`):**
         Whenever `q₁ ≠ 0` or `q₂ ≠ 0`, `0 < classicalIntensity q₁ q₂` — classical marble
         addition can NEVER cancel to a dark fringe (`0`) when both slits are open!
       - `flow_constructive_bright_fringe` (`4 × ‖q‖²`, strictly exceeding classical `2 × ‖q‖²`),
         `flow_destructive_dark_fringe` (`‖q + (-q)‖² = 0` exact dead-zero dark fringe),
         `flow_phase_turn_interference` (`2 a² (1 + p.w) = 2 a² (1 + cos Δφ)`), and
         `flow_phase_turn_half_angle` (`4 a² (h.w)² = 4 a² cos²(Δφ/2)`).
    2. Section 2 — Which-Way Fringe Destruction = Pure 4D Orthogonality (Zero Consciousness!):
       - Direct 4D quaternion orthogonality: `InComplexPlane` (`{1, i}`) vs. `InTagPlane`
         (`{j, k}`), `qMul_qJ_maps_complex_to_tag`, `whichWay_orthogonality_kills_fringes`,
         and `whichWay_tag_qJ_kills_fringes` (`flowIntensity q₁ (q₂ · j) = classicalIntensity q₁ q₂`).
       - General partial tag overlap: `taggedIntensity` (`‖a₁ ⊗ u₁ + a₂ ⊗ u₂‖²`),
         `taggedIntensity_eq_sum_qNorm2`, `taggedIntensity_nonneg` (exact sum of 4 norms),
         `taggedIntensity_same_tag`, `taggedIntensity_opposite_tag`,
         `taggedIntensity_orthogonal_tags`, `taggedIntensity_rot_invariant`, and
         `taggedIntensity_phase_turn` (`2 a² (1 + p.w · ⟨u₁, u₂⟩)`).
    3. Section 3 — Englert's Wave–Particle Complementarity (`V² + D² = 1`) = Exact
       `Kernel.Spin` Lagrange Identity:
       - 4D Cauchy–Schwarz (`qDot_cauchy_schwarz_4d`) directly from `Kernel.Halting.qRel`.
       - `vis u₁ u₂ := ratAbs (qDot u₁ u₂)` and `distSqTag u₁ u₂ := qNorm2 (qCross u₁ u₂)`.
       - `fringeMax`, `fringeMin`, `taggedIntensity_bounds`, `taggedIntensity_attains_extrema`,
         `fringe_visibility_formula` (`(I_max - I_min)/(I_max + I_min) = vis u₁ u₂`).
       - **`englert_duality_exact`**: `(vis u₁ u₂) ^ 2 + distSqTag u₁ u₂ = 1` in 3 lines
         straight from `Kernel.Spin.qNorm2_qCross`!
       - `englert_mixed_inequality` (`V² + D² ≤ 1` for imperfect/noisy lab tags),
         `englert_endpoints` (`D² = 1 ↔ V = 0`, `V = 1 ↔ D² = 0`),
         `englert_rot_invariant`, and exact rational partial-tradeoff witness
         `englert_345_witness` (`(3/5)² + (4/5)² = 1`).
    4. Section 4 — Quantum Eraser = Zero Retrocausality (Pure Orthogonal Basis Re-Projection!):
       - `tagProject`, `diagPlus`, `diagMinus`, `eraserPlus`, `eraserMinus`.
       - `eraserPlus_eq_diag_proj`, `eraserMinus_eq_diag_proj`,
         `eraser_plus_recovers_fringes`, `eraser_minus_recovers_antifringes`.
       - **Zero Retrocausality Theorem (`eraser_sum_cancels_to_classical` &
         `eraser_sum_eq_tagged_total`):**
         `eraserPlus a₁ a₂ + eraserMinus a₁ a₂ = classicalIntensity a₁ a₂ = taggedIntensity a₁ a₂ qI qJ`!
       - Generalized arbitrary-basis zero retrocausality (`eraser_any_basis_zero_retrocausality`
         and `eraser_total_independent_of_basis`): NO analyzer choice (even delayed-choice)
         ever alters the total screen intensity distribution!
    5. Section 5 — Unified with `Kernel.Axioms` (`slitRuleSystem`) & Complete `#print axioms` Audit:
       - `SlitJudgment`, `SlitRuleId`, `slitRuleSystem`, `slitRuleSystem_sound`, and strict
         `Kernel.Axioms.Independent` proofs for all 5 core rules (`.classicalNoDark`,
         `.flowInterference`, `.whichWayOrtho`, `.englertDuality`, `.quantumEraserSum`).
-/

import Kernel.Axioms
import Kernel.Halting
import Kernel.E
import Kernel.Spin
import FAQ.Space
import FAQ.Spooky

set_option autoImplicit false

namespace FAQ.Slit

open Kernel.Halting
open Kernel.E
open Kernel.Numbers
open Kernel.Calculus
open Kernel.Spin
open FAQ.Space
open FAQ.Spooky

-- =====================================================================
-- 1. CONTINUOUS SPIN-FLOW INTERFERENCE vs. CLASSICAL MARBLE FAILURE
-- =====================================================================

/-- Classical marble / billiard-ball two-slit intensity: incoherent sum `‖q₁‖² + ‖q₂‖²`
    with zero cross-term. -/
def classicalIntensity (q₁ q₂ : QuatQ) : Rat :=
  qNorm2 q₁ + qNorm2 q₂

/-- Continuous quaternion spin-flow two-slit intensity: quadratic readout `‖q₁ + q₂‖²`
    of the superposed field `q₁ + q₂`. -/
def flowIntensity (q₁ q₂ : QuatQ) : Rat :=
  qNorm2 (qAdd q₁ q₂)

/-- Interference cross-term `2 ⟨q₁, q₂⟩` distinguishing continuous spin-flow superposition
    from classical marble addition. -/
def interferenceTerm (q₁ q₂ : QuatQ) : Rat :=
  2 * qDot q₁ q₂

theorem classicalIntensity_nonneg (q₁ q₂ : QuatQ) :
    0 ≤ classicalIntensity q₁ q₂ := by
  unfold classicalIntensity
  have h1 := qNorm2_nonneg q₁
  have h2 := qNorm2_nonneg q₂
  grind

theorem classicalIntensity_eq_zero_iff (q₁ q₂ : QuatQ) :
    classicalIntensity q₁ q₂ = 0 ↔ q₁ = qZero ∧ q₂ = qZero := by
  unfold classicalIntensity
  have h1 := qNorm2_nonneg q₁
  have h2 := qNorm2_nonneg q₂
  constructor
  · intro h0
    have hn1 : qNorm2 q₁ = 0 := by grind
    have hn2 : qNorm2 q₂ = 0 := by grind
    exact ⟨(qNorm2_eq_zero_iff q₁).mp hn1, (qNorm2_eq_zero_iff q₂).mp hn2⟩
  · rintro ⟨rfl, rfl⟩
    have hz := (qNorm2_eq_zero_iff qZero).mpr rfl
    rw [hz]
    grind

/-- **Theorem 1a (Exact Spin-Flow Interference Decomposition):**
    `‖q₁ + q₂‖² = (‖q₁‖² + ‖q₂‖²) + 2 ⟨q₁, q₂⟩`. -/
theorem flowIntensity_decomp (q₁ q₂ : QuatQ) :
    flowIntensity q₁ q₂ = classicalIntensity q₁ q₂ + interferenceTerm q₁ q₂ := by
  simp only [flowIntensity, classicalIntensity, interferenceTerm, qNorm2, qDot, qAdd]
  grind

/-- **Theorem 1b (Quadratic Readout Nonnegativity):**
    Continuous spin-flow intensity `‖q₁ + q₂‖²` is strictly nonnegative everywhere. -/
theorem flowIntensity_nonneg (q₁ q₂ : QuatQ) :
    0 ≤ flowIntensity q₁ q₂ :=
  qNorm2_nonneg (qAdd q₁ q₂)

theorem flowIntensity_comm (q₁ q₂ : QuatQ) :
    flowIntensity q₁ q₂ = flowIntensity q₂ q₁ := by
  unfold flowIntensity
  rw [qAdd_comm]

/-- Global 3D spin rotation (`u ∈ S³`) leaves two-slit interference intensity invariant. -/
theorem flowIntensity_rot_invariant {u : QuatQ} (hu : qNorm2 u = 1) (q₁ q₂ : QuatQ) :
    flowIntensity (qSpinConj u q₁) (qSpinConj u q₂) = flowIntensity q₁ q₂ := by
  unfold flowIntensity
  have hadd : qAdd (qSpinConj u q₁) (qSpinConj u q₂) = qSpinConj u (qAdd q₁ q₂) := by
    simp only [qSpinConj, qMul_add_right, qMul_add_left]
  rw [hadd, qSpinConj_preserves_norm hu]

/-- Global right phase turn (`u ∈ S³`) leaves two-slit interference intensity invariant
    (exact `U(1)` / `SU(2)` global phase gauge symmetry). -/
theorem flowIntensity_right_phase_invariant {u : QuatQ} (hu : qNorm2 u = 1) (q₁ q₂ : QuatQ) :
    flowIntensity (qMul q₁ u) (qMul q₂ u) = flowIntensity q₁ q₂ := by
  unfold flowIntensity
  rw [← qMul_add_left, qNorm2_mul, hu]
  grind

/-- **Theorem 1c (Honest Negative Control #1 — Classical Marbles Can NEVER Make a Dark Fringe):**
    Whenever either slit is open with nonzero intensity (`q₁ ≠ 0` or `q₂ ≠ 0`), classical
    billiard-ball addition stays strictly positive (`0 < classicalIntensity q₁ q₂`) —
    it can NEVER cancel to a zero-intensity dark fringe! -/
theorem classical_forbids_dark_fringe {q₁ q₂ : QuatQ} (h : q₁ ≠ qZero ∨ q₂ ≠ qZero) :
    0 < classicalIntensity q₁ q₂ := by
  have hnn : 0 ≤ classicalIntensity q₁ q₂ := classicalIntensity_nonneg q₁ q₂
  have hne : classicalIntensity q₁ q₂ ≠ 0 := by
    intro h0
    have ⟨h1, h2⟩ := (classicalIntensity_eq_zero_iff q₁ q₂).mp h0
    rcases h with hne1 | hne2
    · exact hne1 h1
    · exact hne2 h2
  grind

/-- **Theorem 1d (Constructive Bright Fringe = `4×` Single-Slit Intensity):**
    When both slits arrive in phase (`q₂ = q₁`), continuous spin-flow intensity equals
    `4 ‖q₁‖²` — strictly exceeding classical marble addition (`2 ‖q₁‖²`) whenever `q₁ ≠ 0`! -/
theorem flow_constructive_bright_fringe (q : QuatQ) :
    flowIntensity q q = 4 * qNorm2 q ∧
    classicalIntensity q q = 2 * qNorm2 q ∧
    (q ≠ qZero → classicalIntensity q q < flowIntensity q q) := by
  have hf : flowIntensity q q = 4 * qNorm2 q := by
    simp only [flowIntensity, qNorm2, qDot, qAdd]; grind
  have hc : classicalIntensity q q = 2 * qNorm2 q := by
    simp only [classicalIntensity]; grind
  refine ⟨hf, hc, fun hne => ?_⟩
  have hnn := qNorm2_nonneg q
  have hnz : qNorm2 q ≠ 0 := fun h0 => hne ((qNorm2_eq_zero_iff q).mp h0)
  rw [hf, hc]
  grind

/-- **Theorem 1e (Destructive Dark Fringe = Exact Dead-Zero Cancellation):**
    When Slit 2 arrives `180°` out of phase (`q₂ = -q₁`), continuous spin-flow intensity
    drops to **exact `0`** — refuting classical marble addition (`0 < classicalIntensity`)
    at every nonzero slit amplitude! -/
theorem flow_destructive_dark_fringe (q : QuatQ) :
    flowIntensity q (qNeg q) = 0 := by
  simp only [flowIntensity, qNorm2, qDot, qAdd, qNeg]
  grind

/-- Direct contrast corollary: for any nonzero slit flow `q ≠ 0`, opening both slits out of
    phase yields `0` flow intensity while classical marbles predict strictly positive `2 ‖q‖²`. -/
theorem flow_refutes_classical_at_dark_fringe {q : QuatQ} (hq : q ≠ qZero) :
    flowIntensity q (qNeg q) = 0 ∧ 0 < classicalIntensity q (qNeg q) :=
  ⟨flow_destructive_dark_fringe q, classical_forbids_dark_fringe (Or.inl hq)⟩

/-- Exact quaternion projection identity for a right phase turn `p`:
    `⟨u, u · p⟩ = ‖u‖² · p.w` (for `p = cos Δφ + sin Δφ · ω`, `p.w = cos Δφ`). -/
theorem qDot_mul_right_eq_norm2_mul_w (u p : QuatQ) :
    qDot u (qMul u p) = qNorm2 u * p.w := by
  simp only [qDot, qMul, qNorm2]
  grind

/-- **Theorem 1f (Exact Double-Slit Phase-Turn Fringe Law — `2 a² (1 + cos Δφ)`):**
    For two equal-amplitude slit flows `q₁ = a · u` and `q₂ = a · (u · p)` where `u ∈ S³`
    is any unit spin and `p ∈ S³` is a unit phase turn (`p = cos Δφ + sin Δφ · ω`, so `p.w = cos Δφ`),
    the screen intensity is identically `2 a² (1 + p.w)`. -/
theorem flow_phase_turn_interference {u p : QuatQ} (a : Rat)
    (hu : qNorm2 u = 1) (hp : qNorm2 p = 1) :
    flowIntensity (qScale a u) (qScale a (qMul u p)) = 2 * (a * a) * (1 + p.w) := by
  rw [flowIntensity_decomp]
  unfold classicalIntensity interferenceTerm
  have h1 : qNorm2 (qScale a u) = a * a := by
    rw [qNorm2_scale, hu]; grind
  have h2 : qNorm2 (qScale a (qMul u p)) = a * a := by
    rw [qNorm2_scale, qNorm2_mul, hu, hp]; grind
  have hd : qDot (qScale a u) (qScale a (qMul u p)) = (a * a) * p.w := by
    rw [qDot_scale_left, qDot_scale_right, qDot_mul_right_eq_norm2_mul_w, hu]
    grind
  rw [h1, h2, hd]
  grind

/-- **Theorem 1g (Exact Half-Angle Fringe Law — `4 a² cos²(Δφ/2)`):**
    Writing the phase turn as the square of a unit half-phase turn `p = h · h` (`‖h‖² = 1`,
    `h.w = cos(Δφ/2)`), `1 + (h · h).w = 2 (h.w)²`, recovering the classic double-slit
    fringe formula `4 a² cos²(Δφ/2)` identically over `Rat` with zero square roots! -/
theorem flow_phase_turn_half_angle {u h : QuatQ} (a : Rat)
    (hu : qNorm2 u = 1) (hh : qNorm2 h = 1) :
    flowIntensity (qScale a u) (qScale a (qMul u (qMul h h))) =
      4 * (a * a) * (h.w * h.w) := by
  have hp : qNorm2 (qMul h h) = 1 := by rw [qNorm2_mul, hh]; grind
  rw [flow_phase_turn_interference a hu hp]
  have hw : 1 + (qMul h h).w = 2 * (h.w * h.w) := by
    simp only [qNorm2, qDot] at hh
    simp only [qMul]
    grind
  rw [hw]
  grind

-- =====================================================================
-- 2. WHICH-WAY FRINGE DESTRUCTION = PURE 4D ORTHOGONALITY
--    (ZERO "CONSCIOUS OBSERVER" MAGIC!)
-- =====================================================================

/-- The orthogonal `{j, k}` tag plane inside 4D `ℍ`, complementary to `Kernel.Spin.InComplexPlane`
    (`{1, i}`). -/
def InTagPlane (q : QuatQ) : Prop := q.w = 0 ∧ q.x = 0

/-- Tagging a complex-plane `{1, i}` slit wave by right-multiplying by `qJ` rotates it
    isometrically onto the orthogonal `{j, k}` tag plane inside 4D `ℍ`. -/
theorem qMul_qJ_maps_complex_to_tag {q : QuatQ} (hq : InComplexPlane q) :
    InTagPlane (qMul q qJ) ∧ qNorm2 (qMul q qJ) = qNorm2 q := by
  rcases hq with ⟨hy, hz⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [qMul, qJ, hy, hz]; grind
  · simp only [qMul, qJ, hy, hz]; grind
  · rw [qNorm2_mul, unitDir_qJ.2]; grind

theorem qDot_complex_tag_zero {q₁ q₂ : QuatQ}
    (h₁ : InComplexPlane q₁) (h₂ : InTagPlane q₂) :
    qDot q₁ q₂ = 0 := by
  rcases h₁ with ⟨h1y, h1z⟩
  rcases h₂ with ⟨h2w, h2x⟩
  simp only [qDot, h1y, h1z, h2w, h2x]
  grind

/-- **Theorem 2a (Direct 4D Quaternion Orthogonality Kills Fringes — Zero Consciousness!):**
    When Slit 1 stays in the `{1, i}` plane and Slit 2 is tagged into the orthogonal
    `{j, k}` plane, their 4D inner product vanishes identically (`⟨q₁, q₂⟩ = 0`), forcing
    `flowIntensity q₁ q₂ = classicalIntensity q₁ q₂` purely by 4D geometry — ZERO
    conscious observer, ZERO mystical wavefunction collapse! -/
theorem whichWay_orthogonality_kills_fringes {q₁ q₂ : QuatQ}
    (h₁ : InComplexPlane q₁) (h₂ : InTagPlane q₂) :
    qDot q₁ q₂ = 0 ∧
    interferenceTerm q₁ q₂ = 0 ∧
    flowIntensity q₁ q₂ = classicalIntensity q₁ q₂ := by
  have hd : qDot q₁ q₂ = 0 := qDot_complex_tag_zero h₁ h₂
  have hi : interferenceTerm q₁ q₂ = 0 := by unfold interferenceTerm; rw [hd]; grind
  refine ⟨hd, hi, ?_⟩
  rw [flowIntensity_decomp, hi]
  grind

/-- **Theorem 2b (Local Spin-Tag Operation `q₂ ↦ q₂ · j` Kills Fringes Isometrically):**
    Starting from ANY two interfering `{1, i}` slit flows `q₁, q₂`, applying a local
    orthogonal tag `qJ` at Slit 2 preserves Slit 2's energy while annihilating the
    interference term identically. -/
theorem whichWay_tag_qJ_kills_fringes {q₁ q₂ : QuatQ}
    (h₁ : InComplexPlane q₁) (h₂ : InComplexPlane q₂) :
    flowIntensity q₁ (qMul q₂ qJ) = classicalIntensity q₁ q₂ := by
  have ⟨htag, hnorm⟩ := qMul_qJ_maps_complex_to_tag h₂
  rw [(whichWay_orthogonality_kills_fringes h₁ htag).2.2]
  unfold classicalIntensity
  rw [hnorm]

/-- Exact quadratic intensity of a path-tagged two-slit field `a₁ ⊗ u₁ + a₂ ⊗ u₂`,
    coupling slit amplitudes `a₁, a₂` to internal path-tag spins `u₁, u₂`:
    `‖a₁ ⊗ u₁ + a₂ ⊗ u₂‖² = ‖a₁‖² ‖u₁‖² + ‖a₂‖² ‖u₂‖² + 2 ⟨a₁, a₂⟩ ⟨u₁, u₂⟩`. -/
def taggedIntensity (a₁ a₂ u₁ u₂ : QuatQ) : Rat :=
  qNorm2 a₁ * qNorm2 u₁ + qNorm2 a₂ * qNorm2 u₂ + 2 * qDot a₁ a₂ * qDot u₁ u₂

/-- Exact tensor-norm decomposition of `taggedIntensity` into a sum of four quaternion
    squared norms (corresponding to the four `w, x, y, z` components of `a₁ ⊗ u₁ + a₂ ⊗ u₂`). -/
theorem taggedIntensity_eq_sum_qNorm2 (a₁ a₂ u₁ u₂ : QuatQ) :
    taggedIntensity a₁ a₂ u₁ u₂ =
      qNorm2 (qAdd (qScale a₁.w u₁) (qScale a₂.w u₂)) +
      qNorm2 (qAdd (qScale a₁.x u₁) (qScale a₂.x u₂)) +
      qNorm2 (qAdd (qScale a₁.y u₁) (qScale a₂.y u₂)) +
      qNorm2 (qAdd (qScale a₁.z u₁) (qScale a₂.z u₂)) := by
  simp only [taggedIntensity, qNorm2, qDot, qAdd, qScale]
  grind

/-- **Theorem 2c (Unconditional Nonnegativity of Tagged Spin-Flow Intensity):**
    `0 ≤ taggedIntensity a₁ a₂ u₁ u₂` for ALL `a₁, a₂, u₁, u₂ : QuatQ`. -/
theorem taggedIntensity_nonneg (a₁ a₂ u₁ u₂ : QuatQ) :
    0 ≤ taggedIntensity a₁ a₂ u₁ u₂ := by
  rw [taggedIntensity_eq_sum_qNorm2]
  have hw := qNorm2_nonneg (qAdd (qScale a₁.w u₁) (qScale a₂.w u₂))
  have hx := qNorm2_nonneg (qAdd (qScale a₁.x u₁) (qScale a₂.x u₂))
  have hy := qNorm2_nonneg (qAdd (qScale a₁.y u₁) (qScale a₂.y u₂))
  have hz := qNorm2_nonneg (qAdd (qScale a₁.z u₁) (qScale a₂.z u₂))
  grind

/-- **Theorem 2d (Identical Path Tags Preserve Full Fringes):**
    When both slits share the same unit tag (`u₂ = u₁`), `taggedIntensity` reduces
    identically to full continuous spin-flow interference `flowIntensity a₁ a₂`. -/
theorem taggedIntensity_same_tag (a₁ a₂ : QuatQ) {u : QuatQ} (hu : UnitDir u) :
    taggedIntensity a₁ a₂ u u = flowIntensity a₁ a₂ := by
  unfold taggedIntensity
  rw [flowIntensity_decomp]
  unfold classicalIntensity interferenceTerm
  have hn : qNorm2 u = 1 := hu.2
  have hd : qDot u u = 1 := hu.2
  rw [hn, hd]
  grind

/-- Opposite unit path tags (`u₂ = -u₁`) invert the interference fringes into exact anti-fringes. -/
theorem taggedIntensity_opposite_tag (a₁ a₂ : QuatQ) {u : QuatQ} (hu : UnitDir u) :
    taggedIntensity a₁ a₂ u (qNeg u) = flowIntensity a₁ (qNeg a₂) := by
  unfold taggedIntensity
  rw [flowIntensity_decomp]
  unfold classicalIntensity interferenceTerm
  have hn1 : qNorm2 u = 1 := hu.2
  have hn2 : qNorm2 (qNeg u) = 1 := (unitDir_neg hu).2
  have hdu : qDot u (qNeg u) = -1 := by rw [qDot_neg_right]; exact congrArg Neg.neg hu.2
  have hna2 : qNorm2 (qNeg a₂) = qNorm2 a₂ := by simp only [qNorm2, qDot, qNeg]; grind
  rw [hn1, hn2, hdu, hna2, qDot_neg_right]
  grind

/-- **Theorem 2e (Orthogonal Path Tags Kill Fringes Identically):**
    When Slit 1 and Slit 2 carry orthogonal unit tags (`u₁ · u₂ = 0`), the cross-term
    vanishes identically and `taggedIntensity` collapses to the fringe-free classical sum! -/
theorem taggedIntensity_orthogonal_tags (a₁ a₂ : QuatQ) {u₁ u₂ : QuatQ}
    (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) (hortho : qDot u₁ u₂ = 0) :
    taggedIntensity a₁ a₂ u₁ u₂ = classicalIntensity a₁ a₂ := by
  unfold taggedIntensity classicalIntensity
  rw [h₁.2, h₂.2, hortho]
  grind

/-- Global `SO(3)` / `S³` rotation of the internal tag spins leaves `taggedIntensity` invariant. -/
theorem taggedIntensity_rot_invariant {r : QuatQ} (hr : qNorm2 r = 1)
    (a₁ a₂ u₁ u₂ : QuatQ) :
    taggedIntensity a₁ a₂ (qSpinConj r u₁) (qSpinConj r u₂) =
      taggedIntensity a₁ a₂ u₁ u₂ := by
  unfold taggedIntensity
  rw [qSpinConj_preserves_norm hr, qSpinConj_preserves_norm hr, qDot_spinConj hr]

/-- Exact phase-turn fringe formula with partial tag overlap `⟨u₁, u₂⟩`:
    `taggedIntensity (a·e) (a·(e·p)) u₁ u₂ = 2 a² (1 + p.w · ⟨u₁, u₂⟩)`. -/
theorem taggedIntensity_phase_turn {e p u₁ u₂ : QuatQ} (a : Rat)
    (he : qNorm2 e = 1) (hp : qNorm2 p = 1)
    (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) :
    taggedIntensity (qScale a e) (qScale a (qMul e p)) u₁ u₂ =
      2 * (a * a) * (1 + p.w * qDot u₁ u₂) := by
  unfold taggedIntensity
  have h1 : qNorm2 (qScale a e) = a * a := by rw [qNorm2_scale, he]; grind
  have h2 : qNorm2 (qScale a (qMul e p)) = a * a := by rw [qNorm2_scale, qNorm2_mul, he, hp]; grind
  have hd : qDot (qScale a e) (qScale a (qMul e p)) = (a * a) * p.w := by
    rw [qDot_scale_left, qDot_scale_right, qDot_mul_right_eq_norm2_mul_w, he]; grind
  rw [h1, h2, h₁.2, h₂.2, hd]
  grind

-- =====================================================================
-- 3. ENGLERT'S WAVE–PARTICLE COMPLEMENTARITY (`V² + D² = 1`)
--    = EXACT `Kernel.Spin` LAGRANGE IDENTITY
-- =====================================================================

/-- Exact 4D Cauchy–Schwarz inequality in `ℍ` proved in 3 lines straight from
    `Kernel.Halting.qRel` (`‖a · b̄‖² = ‖a‖² ‖b‖²` and `(a · b̄).w = ⟨a, b⟩`). -/
theorem qDot_cauchy_schwarz_4d (a b : QuatQ) :
    qDot a b * qDot a b ≤ qNorm2 a * qNorm2 b := by
  have hmul : qNorm2 (qRel a b) = qNorm2 a * qNorm2 b := by
    have hcb : qNorm2 (qConj b) = qNorm2 b := by simp only [qNorm2, qDot, qConj]; grind
    simp only [qRel, qNorm2_mul, hcb]
  have him : 0 ≤ qNorm2 (qIm (qRel a b)) := qNorm2_nonneg (qIm (qRel a b))
  have hsplit : qNorm2 (qRel a b) = (qRel a b).w * (qRel a b).w + qNorm2 (qIm (qRel a b)) := by
    simp only [qNorm2, qDot, qIm]; grind
  rw [qRel_w_eq_dot] at hsplit
  grind

/-- Fringe visibility induced by two path-tag unit spins `u₁, u₂`: `V = |⟨u₁, u₂⟩|`. -/
def vis (u₁ u₂ : QuatQ) : Rat :=
  ratAbs (qDot u₁ u₂)

/-- Squared which-way distinguishability induced by two 3D unit tag spins `u₁, u₂`:
    `D² = ‖u₁ × u₂‖²` (`= 1 - ⟨u₁, u₂⟩² = sin² θ`). -/
def distSqTag (u₁ u₂ : QuatQ) : Rat :=
  qNorm2 (qCross u₁ u₂)

/-- Maximum constructive fringe intensity for equal-intensity slits (`I₀`) with tag spins `u₁, u₂`. -/
def fringeMax (I₀ : Rat) (u₁ u₂ : QuatQ) : Rat :=
  2 * I₀ * (1 + vis u₁ u₂)

/-- Minimum destructive fringe intensity for equal-intensity slits (`I₀`) with tag spins `u₁, u₂`. -/
def fringeMin (I₀ : Rat) (u₁ u₂ : QuatQ) : Rat :=
  2 * I₀ * (1 - vis u₁ u₂)

theorem vis_bounds {u₁ u₂ : QuatQ} (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) :
    0 ≤ vis u₁ u₂ ∧ vis u₁ u₂ ≤ 1 := by
  have ⟨hlo, hhi⟩ := unitDir_dot_bound h₁ h₂
  refine ⟨ratAbs_nonneg _, ?_⟩
  exact (ratAbs_le_iff _ _).mpr ⟨hlo, hhi⟩

/-- **Theorem 3a (Exact Fringe Envelope Bounds):**
    For ANY equal-intensity slit flows (`‖a₁‖² = ‖a₂‖² = I₀`) and unit tags `u₁, u₂`,
    the screen intensity `taggedIntensity a₁ a₂ u₁ u₂` lies strictly inside
    `[fringeMin I₀ u₁ u₂, fringeMax I₀ u₁ u₂]`. -/
theorem taggedIntensity_bounds {a₁ a₂ u₁ u₂ : QuatQ} {I₀ : Rat}
    (ha₁ : qNorm2 a₁ = I₀) (ha₂ : qNorm2 a₂ = I₀)
    (hu₁ : UnitDir u₁) (hu₂ : UnitDir u₂) :
    fringeMin I₀ u₁ u₂ ≤ taggedIntensity a₁ a₂ u₁ u₂ ∧
    taggedIntensity a₁ a₂ u₁ u₂ ≤ fringeMax I₀ u₁ u₂ := by
  have hI0 : 0 ≤ I₀ := by rw [← ha₁]; exact qNorm2_nonneg a₁
  have hcs : qDot a₁ a₂ * qDot a₁ a₂ ≤ I₀ * I₀ := by
    have h := qDot_cauchy_schwarz_4d a₁ a₂
    rwa [ha₁, ha₂] at h
  have ha_abs : ratAbs (qDot a₁ a₂) ≤ I₀ := ratAbs_le_of_sq_le hI0 hcs
  have hprod_le : ratAbs (qDot a₁ a₂ * qDot u₁ u₂) ≤ I₀ * vis u₁ u₂ := by
    rw [ratAbs_mul]
    exact Rat.mul_le_mul_of_nonneg_right ha_abs (ratAbs_nonneg _)
  have ⟨hlo, hhi⟩ := (ratAbs_le_iff _ _).mp hprod_le
  unfold fringeMin fringeMax taggedIntensity
  rw [ha₁, ha₂, hu₁.2, hu₂.2]
  grind

/-- **Theorem 3b (Exact Attainment of Constructive Peak & Destructive Trough):**
    For any slit flow `a₁` with `‖a₁‖² = I₀` and any unit tags `u₁, u₂`, setting `a₂ = ±a₁`
    attains BOTH `fringeMax I₀ u₁ u₂` and `fringeMin I₀ u₁ u₂` identically! -/
theorem taggedIntensity_attains_extrema {a₁ u₁ u₂ : QuatQ} {I₀ : Rat}
    (ha₁ : qNorm2 a₁ = I₀) (hu₁ : UnitDir u₁) (hu₂ : UnitDir u₂) :
    (∃ a₂ : QuatQ, qNorm2 a₂ = I₀ ∧ taggedIntensity a₁ a₂ u₁ u₂ = fringeMax I₀ u₁ u₂) ∧
    (∃ a₂ : QuatQ, qNorm2 a₂ = I₀ ∧ taggedIntensity a₁ a₂ u₁ u₂ = fringeMin I₀ u₁ u₂) := by
  have hneg_norm : qNorm2 (qNeg a₁) = I₀ := by
    rw [← ha₁]; simp only [qNorm2, qDot, qNeg]; grind
  have hpos_val : taggedIntensity a₁ a₁ u₁ u₂ = 2 * I₀ * (1 + qDot u₁ u₂) := by
    unfold taggedIntensity
    have hd : qDot a₁ a₁ = I₀ := ha₁
    rw [ha₁, hu₁.2, hu₂.2, hd]; grind
  have hneg_val : taggedIntensity a₁ (qNeg a₁) u₁ u₂ = 2 * I₀ * (1 - qDot u₁ u₂) := by
    unfold taggedIntensity
    have hd : qDot a₁ (qNeg a₁) = -I₀ := by rw [qDot_neg_right]; exact congrArg Neg.neg ha₁
    rw [ha₁, hneg_norm, hu₁.2, hu₂.2, hd]; grind
  by_cases hsign : 0 ≤ qDot u₁ u₂
  · have hvis : vis u₁ u₂ = qDot u₁ u₂ := by unfold vis ratAbs; simp only [hsign, ite_true]
    refine ⟨⟨a₁, ha₁, ?_⟩, ⟨qNeg a₁, hneg_norm, ?_⟩⟩
    · rw [hpos_val]; unfold fringeMax; rw [hvis]
    · rw [hneg_val]; unfold fringeMin; rw [hvis]
  · have hvis : vis u₁ u₂ = -qDot u₁ u₂ := by unfold vis ratAbs; simp only [hsign, ite_false]
    refine ⟨⟨qNeg a₁, hneg_norm, ?_⟩, ⟨a₁, ha₁, ?_⟩⟩
    · rw [hneg_val]; unfold fringeMax; rw [hvis]; grind
    · rw [hpos_val]; unfold fringeMin; rw [hvis]; grind

/-- **Theorem 3c (Michelson Fringe Visibility Formula):**
    For any positive equal slit intensity `I₀ > 0`, the Michelson fringe contrast
    `(I_max - I_min) / (I_max + I_min)` equals `vis u₁ u₂ = |⟨u₁, u₂⟩|` identically! -/
theorem fringe_visibility_formula {I₀ : Rat} (hI₀ : 0 < I₀) (u₁ u₂ : QuatQ) :
    (fringeMax I₀ u₁ u₂ - fringeMin I₀ u₁ u₂) / (fringeMax I₀ u₁ u₂ + fringeMin I₀ u₁ u₂) =
      vis u₁ u₂ := by
  unfold fringeMax fringeMin
  have hne : I₀ ≠ 0 := by grind
  grind

/-- **Theorem 3d (Englert's Wave–Particle Complementarity `V² + D² = 1` = Exact `Kernel.Spin` Lagrange Identity!):**
    For ALL 3D unit path-tag spins `u₁, u₂`, fringe visibility `V = |⟨u₁, u₂⟩|` and
    distinguishability `D² = ‖u₁ × u₂‖²` obey `V² + D² = 1` identically — proved in
    three lines straight from `Kernel.Spin.qNorm2_qCross`! -/
theorem englert_duality_exact {u₁ u₂ : QuatQ} (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) :
    (vis u₁ u₂) ^ 2 + distSqTag u₁ u₂ = 1 := by
  have hlag := qNorm2_qCross h₁.1 h₂.1
  rw [h₁.2, h₂.2] at hlag
  have hsq : (vis u₁ u₂) ^ 2 = qDot u₁ u₂ * qDot u₁ u₂ := by
    unfold vis ratAbs; split <;> grind
  unfold distSqTag
  grind

theorem distSqTag_bounds {u₁ u₂ : QuatQ} (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) :
    0 ≤ distSqTag u₁ u₂ ∧ distSqTag u₁ u₂ ≤ 1 := by
  have hnn : 0 ≤ distSqTag u₁ u₂ := qNorm2_nonneg (qCross u₁ u₂)
  have hdu := englert_duality_exact h₁ h₂
  have hvsq : 0 ≤ (vis u₁ u₂) ^ 2 := by
    have : (vis u₁ u₂) ^ 2 = vis u₁ u₂ * vis u₁ u₂ := by grind
    rw [this]; exact rat_sq_nonneg _
  grind

/-- **Theorem 3e (Mixed/Noisy Lab Inequality `V² + D² ≤ 1`):**
    Any real experiment with decoherence/noise reducing visibility (`0 ≤ V ≤ vis u₁ u₂`)
    and distinguishability (`D² ≤ distSqTag u₁ u₂`) obeys Englert's inequality `V² + D² ≤ 1`. -/
theorem englert_mixed_inequality {u₁ u₂ : QuatQ} {V D : Rat}
    (h₁ : UnitDir u₁) (h₂ : UnitDir u₂)
    (hV_nn : 0 ≤ V) (hV_le : V ≤ vis u₁ u₂) (hD_le : D ^ 2 ≤ distSqTag u₁ u₂) :
    V ^ 2 + D ^ 2 ≤ 1 := by
  have hdu := englert_duality_exact h₁ h₂
  have hVsq : V ^ 2 ≤ (vis u₁ u₂) ^ 2 := by
    have hmul := rat_mul_le_mul hV_nn hV_nn hV_le hV_le
    grind
  grind

/-- **Theorem 3f (Englert Endpoints — Full Which-Way Kills Fringes; Full Fringes Kill Which-Way):**
    - Full distinguishability (`distSqTag u₁ u₂ = 1`, orthogonal tags) ⟺ zero fringes (`vis = 0`).
    - Full visibility (`vis u₁ u₂ = 1`, collinear/identical-up-to-sign tags) ⟺ zero which-way
      information (`distSqTag = 0`, `u₁ × u₂ = 0`). -/
theorem englert_endpoints {u₁ u₂ : QuatQ} (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) :
    (distSqTag u₁ u₂ = 1 ↔ vis u₁ u₂ = 0) ∧
    (vis u₁ u₂ = 1 ↔ distSqTag u₁ u₂ = 0) ∧
    (vis u₁ u₂ = 0 ↔ qDot u₁ u₂ = 0) ∧
    (distSqTag u₁ u₂ = 0 ↔ qCross u₁ u₂ = qZero) := by
  have hdu := englert_duality_exact h₁ h₂
  have hvb := vis_bounds h₁ h₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hd1
      have hsq0 : (vis u₁ u₂) ^ 2 = 0 := by grind
      have hmul0 : vis u₁ u₂ * vis u₁ u₂ = 0 := by grind
      grind
    · intro hv0
      rw [hv0] at hdu; grind
  · constructor
    · intro hv1
      rw [hv1] at hdu; grind
    · intro hd0
      have hpow : (vis u₁ u₂) ^ 2 = vis u₁ u₂ * vis u₁ u₂ := by grind
      have hsq1 : vis u₁ u₂ * vis u₁ u₂ = 1 := by grind
      have hfac : (vis u₁ u₂ - 1) * (vis u₁ u₂ + 1) = 0 := by grind
      have hpos : vis u₁ u₂ + 1 ≠ 0 := by grind
      grind
  · unfold vis ratAbs
    split <;> grind
  · exact qNorm2_eq_zero_iff (qCross u₁ u₂)

/-- Global `SO(3)` / `S³` rotation preserves both visibility `vis` and distinguishability `distSqTag`. -/
theorem englert_rot_invariant {r u₁ u₂ : QuatQ}
    (hr : qNorm2 r = 1) (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) :
    vis (qSpinConj r u₁) (qSpinConj r u₂) = vis u₁ u₂ ∧
    distSqTag (qSpinConj r u₁) (qSpinConj r u₂) = distSqTag u₁ u₂ := by
  have hvis : vis (qSpinConj r u₁) (qSpinConj r u₂) = vis u₁ u₂ := by
    unfold vis; rw [qDot_spinConj hr]
  have hdu1 := englert_duality_exact h₁ h₂
  have hdu2 := englert_duality_exact (unitDir_spinConj hr h₁) (unitDir_spinConj hr h₂)
  rw [hvis] at hdu2
  exact ⟨hvis, by grind⟩

/-- **Theorem 3g (Exact Rational Partial-Tradeoff Witness — 3-4-5 Triangle):**
    With `u₁ = qI` and `u₂ = (3/5)i + (4/5)j` (`FAQ.Spooky.dir345Pos`), ZERO square roots
    are needed to exhibit simultaneous partial fringes (`V = 3/5`) and partial which-way
    distinguishability (`D = 4/5`, `D² = 16/25`), obeying `(3/5)² + (4/5)² = 1` identically! -/
theorem englert_345_witness :
    UnitDir qI ∧ UnitDir dir345Pos ∧
    vis qI dir345Pos = 3 / 5 ∧
    distSqTag qI dir345Pos = (4 / 5) ^ 2 ∧
    (vis qI dir345Pos) ^ 2 + distSqTag qI dir345Pos = 1 := by
  have hu2 : UnitDir dir345Pos := by
    refine ⟨rfl, ?_⟩
    simp only [qNorm2, qDot, dir345Pos]
    grind
  have hdot : qDot qI dir345Pos = 3 / 5 := by
    simp only [qDot, qI, dir345Pos]
    grind
  have hv : vis qI dir345Pos = 3 / 5 := by
    unfold vis
    rw [hdot]
    unfold ratAbs
    split <;> grind
  have hd : distSqTag qI dir345Pos = (4 / 5) ^ 2 := by
    unfold distSqTag
    simp only [qNorm2, qDot, qCross, qI, dir345Pos]
    grind
  exact ⟨unitDir_qI, hu2, hv, hd, englert_duality_exact unitDir_qI hu2⟩

-- =====================================================================
-- 4. QUANTUM ERASER = ZERO RETROCAUSALITY
--    (PURE ORTHOGONAL BASIS RE-PROJECTION!)
-- =====================================================================

/-- Projecting a tagged two-slit field `a₁ ⊗ u₁ + a₂ ⊗ u₂` onto a tag-analyzer vector `e`
    yields the post-selected screen amplitude `⟨u₁, e⟩ a₁ + ⟨u₂, e⟩ a₂`. -/
def tagProject (a₁ a₂ u₁ u₂ e : QuatQ) : QuatQ :=
  qAdd (qScale (qDot u₁ e) a₁) (qScale (qDot u₂ e) a₂)

/-- Unnormalized `+45°` diagonal tag analyzer `i + j` (`‖diagPlus‖² = 2`). -/
def diagPlus : QuatQ := qAdd qI qJ

/-- Unnormalized `-45°` diagonal tag analyzer `i - j` (`‖diagMinus‖² = 2`). -/
def diagMinus : QuatQ := qSub qI qJ

theorem diag_basis_ortho :
    qNorm2 diagPlus = 2 ∧ qNorm2 diagMinus = 2 ∧ qDot diagPlus diagMinus = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [qNorm2, qDot, diagPlus, diagMinus, qAdd, qSub, qI, qJ] <;> grind

/-- Quantum-eraser `+45°` diagonal post-selected intensity: `(1/2) ‖a₁ + a₂‖²`. -/
def eraserPlus (a₁ a₂ : QuatQ) : Rat :=
  (1 / 2) * flowIntensity a₁ a₂

/-- Quantum-eraser `-45°` diagonal post-selected intensity: `(1/2) ‖a₁ - a₂‖²`. -/
def eraserMinus (a₁ a₂ : QuatQ) : Rat :=
  (1 / 2) * flowIntensity a₁ (qNeg a₂)

theorem eraserPlus_nonneg (a₁ a₂ : QuatQ) : 0 ≤ eraserPlus a₁ a₂ := by
  unfold eraserPlus
  have h := flowIntensity_nonneg a₁ a₂
  grind

theorem eraserMinus_nonneg (a₁ a₂ : QuatQ) : 0 ≤ eraserMinus a₁ a₂ := by
  unfold eraserMinus
  have h := flowIntensity_nonneg a₁ (qNeg a₂)
  grind

/-- Exact derivation of `eraserPlus` as the normalized projection of the orthogonal-tagged
    field `a₁ ⊗ i + a₂ ⊗ j` onto the `+45°` diagonal analyzer `diagPlus = i + j`. -/
theorem eraserPlus_eq_diag_proj (a₁ a₂ : QuatQ) :
    eraserPlus a₁ a₂ = qNorm2 (tagProject a₁ a₂ qI qJ diagPlus) / qNorm2 diagPlus := by
  have hproj : tagProject a₁ a₂ qI qJ diagPlus = qAdd a₁ a₂ := by
    unfold tagProject
    have h1 : qDot qI diagPlus = 1 := by simp only [qDot, qI, diagPlus, qAdd, qJ]; grind
    have h2 : qDot qJ diagPlus = 1 := by simp only [qDot, qJ, diagPlus, qAdd, qI]; grind
    rw [h1, h2, qScale_one, qScale_one]
  rw [hproj, diag_basis_ortho.1]
  unfold eraserPlus flowIntensity
  grind

/-- Exact derivation of `eraserMinus` as the normalized projection of the orthogonal-tagged
    field `a₁ ⊗ i + a₂ ⊗ j` onto the `-45°` diagonal analyzer `diagMinus = i - j`. -/
theorem eraserMinus_eq_diag_proj (a₁ a₂ : QuatQ) :
    eraserMinus a₁ a₂ = qNorm2 (tagProject a₁ a₂ qI qJ diagMinus) / qNorm2 diagMinus := by
  have hproj : tagProject a₁ a₂ qI qJ diagMinus = qAdd a₁ (qNeg a₂) := by
    unfold tagProject
    have h1 : qDot qI diagMinus = 1 := by simp only [qDot, qI, diagMinus, qSub, qJ]; grind
    have h2 : qDot qJ diagMinus = -1 := by simp only [qDot, qJ, diagMinus, qSub, qI]; grind
    rw [h1, h2, qScale_one]
    ext <;> simp only [qAdd, qScale, qNeg] <;> grind
  rw [hproj, diag_basis_ortho.2.1]
  unfold eraserMinus flowIntensity
  grind

/-- **Theorem 4a (`+45°` Diagonal Post-Selection Recovers Full Bright/Dark Fringes):**
    `eraserPlus a₁ a₂ = (1/2)(‖a₁‖² + ‖a₂‖² + 2⟨a₁, a₂⟩)`, vanishing at `a₂ = -a₁` and
    peaking at `2‖a₁‖²` when `a₂ = +a₁`. -/
theorem eraser_plus_recovers_fringes (a₁ a₂ : QuatQ) :
    eraserPlus a₁ a₂ = (1 / 2) * (classicalIntensity a₁ a₂ + interferenceTerm a₁ a₂) ∧
    eraserPlus a₁ (qNeg a₁) = 0 ∧
    eraserPlus a₁ a₁ = 2 * qNorm2 a₁ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold eraserPlus; rw [flowIntensity_decomp]
  · unfold eraserPlus; rw [flow_destructive_dark_fringe]; grind
  · unfold eraserPlus; rw [(flow_constructive_bright_fringe a₁).1]; grind

/-- **Theorem 4b (`-45°` Diagonal Post-Selection Recovers Exact Complementary Anti-Fringes):**
    `eraserMinus a₁ a₂ = (1/2)(‖a₁‖² + ‖a₂‖² - 2⟨a₁, a₂⟩)`, vanishing at `a₂ = +a₁` and
    peaking at `2‖a₁‖²` when `a₂ = -a₁`. -/
theorem eraser_minus_recovers_antifringes (a₁ a₂ : QuatQ) :
    eraserMinus a₁ a₂ = (1 / 2) * (classicalIntensity a₁ a₂ - interferenceTerm a₁ a₂) ∧
    eraserMinus a₁ a₁ = 0 ∧
    eraserMinus a₁ (qNeg a₁) = 2 * qNorm2 a₁ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold eraserMinus
    rw [flowIntensity_decomp]
    unfold classicalIntensity interferenceTerm
    have hn : qNorm2 (qNeg a₂) = qNorm2 a₂ := by simp only [qNorm2, qDot, qNeg]; grind
    rw [hn, qDot_neg_right]
    grind
  · unfold eraserMinus; rw [flow_destructive_dark_fringe]; grind
  · unfold eraserMinus; rw [qNeg_qNeg, (flow_constructive_bright_fringe a₁).1]; grind

/-- **Theorem 4c (Zero Retrocausality Theorem — Fringes + Anti-Fringes Cancel Identically!):**
    Summing the `+45°` fringe sub-pattern and `-45°` anti-fringe sub-pattern cancels the
    interference term identically back to the smooth, fringe-free `classicalIntensity a₁ a₂`:
    sorting clicks by diagonal tag projection NEVER changes the total screen pattern, so
    ZERO signal or influence ever travels backward in time! -/
theorem eraser_sum_cancels_to_classical (a₁ a₂ : QuatQ) :
    eraserPlus a₁ a₂ + eraserMinus a₁ a₂ = classicalIntensity a₁ a₂ := by
  rw [(eraser_plus_recovers_fringes a₁ a₂).1, (eraser_minus_recovers_antifringes a₁ a₂).1]
  grind

/-- The sum of the two diagonal eraser sub-patterns equals the exact unprojected orthogonal-tag
    screen intensity `taggedIntensity a₁ a₂ qI qJ` identically. -/
theorem eraser_sum_eq_tagged_total (a₁ a₂ : QuatQ) :
    eraserPlus a₁ a₂ + eraserMinus a₁ a₂ = taggedIntensity a₁ a₂ qI qJ := by
  have hortho : qDot qI qJ = 0 := by simp only [qDot, qI, qJ]; grind
  rw [eraser_sum_cancels_to_classical,
      taggedIntensity_orthogonal_tags a₁ a₂ unitDir_qI unitDir_qJ hortho]

/-- **Theorem 4d (Generalized Arbitrary-Angle Zero Retrocausality — Parseval Completeness):**
    For EVERY orthonormal analyzer pair `e₁ = (0, c, s, 0)` and `e₂ = (0, -s, c, 0)`
    (`c² + s² = 1`) — whether which-way (`c = 1, s = 0`), partial eraser (`3/5, 4/5`),
    or arbitrary delayed-choice rotation — the sum of the two projected sub-patterns
    equals `classicalIntensity a₁ a₂` identically! -/
theorem eraser_any_basis_zero_retrocausality (a₁ a₂ : QuatQ) {c s : Rat}
    (hunit : c * c + s * s = 1) :
    let e₁ : QuatQ := ⟨0, c, s, 0⟩
    let e₂ : QuatQ := ⟨0, -s, c, 0⟩
    qNorm2 (tagProject a₁ a₂ qI qJ e₁) + qNorm2 (tagProject a₁ a₂ qI qJ e₂) =
      classicalIntensity a₁ a₂ := by
  simp only [tagProject, classicalIntensity, qNorm2, qDot, qAdd, qScale, qI, qJ]
  grind

/-- Delayed-choice basis independence: any two orthonormal tag-analyzer orientations
    `(c₁, s₁)` and `(c₂, s₂)` partition the EXACT SAME total screen intensity distribution! -/
theorem eraser_total_independent_of_basis (a₁ a₂ : QuatQ) {c₁ s₁ c₂ s₂ : Rat}
    (h₁ : c₁ * c₁ + s₁ * s₁ = 1) (h₂ : c₂ * c₂ + s₂ * s₂ = 1) :
    qNorm2 (tagProject a₁ a₂ qI qJ ⟨0, c₁, s₁, 0⟩) +
      qNorm2 (tagProject a₁ a₂ qI qJ ⟨0, -s₁, c₁, 0⟩) =
    qNorm2 (tagProject a₁ a₂ qI qJ ⟨0, c₂, s₂, 0⟩) +
      qNorm2 (tagProject a₁ a₂ qI qJ ⟨0, -s₂, c₂, 0⟩) := by
  rw [eraser_any_basis_zero_retrocausality a₁ a₂ h₁,
      eraser_any_basis_zero_retrocausality a₁ a₂ h₂]

-- =====================================================================
-- 5. UNIFIED WITH `Kernel.Axioms` (`slitRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying the classical no-dark-fringe wall, continuous spin-flow interference,
    4D orthogonal which-way fringe destruction, Englert complementarity (`V² + D² = 1`),
    and quantum-eraser zero retrocausality inside `Kernel.Axioms.RuleSystem`. -/
inductive SlitJudgment where
  | noDarkClassical : QuatQ → QuatQ → SlitJudgment
  | spinFlowFringe  : QuatQ → QuatQ → SlitJudgment
  | orthoNoFringe   : QuatQ → QuatQ → SlitJudgment
  | englertBound    : QuatQ → QuatQ → SlitJudgment
  | eraserNoRetro   : QuatQ → QuatQ → SlitJudgment

inductive SlitRuleId where
  | classicalNoDark  : SlitRuleId
  | flowInterference : SlitRuleId
  | whichWayOrtho    : SlitRuleId
  | englertDuality   : SlitRuleId
  | quantumEraserSum : SlitRuleId
  deriving DecidableEq, Repr

abbrev slitRuleSystem : Kernel.Axioms.RuleSystem.{0, 0} SlitJudgment where
  Id := SlitRuleId
  step
    | .classicalNoDark =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ q₁ q₂ : QuatQ, (q₁ ≠ qZero ∨ q₂ ≠ qZero) ∧ j = .noDarkClassical q₁ q₂
    | .flowInterference =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ q₁ q₂ : QuatQ, j = .spinFlowFringe q₁ q₂
    | .whichWayOrtho =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ q₁ q₂ : QuatQ, InComplexPlane q₁ ∧ InTagPlane q₂ ∧ j = .orthoNoFringe q₁ q₂
    | .englertDuality =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ u₁ u₂ : QuatQ, UnitDir u₁ ∧ UnitDir u₂ ∧ j = .englertBound u₁ u₂
    | .quantumEraserSum =>
        Kernel.Axioms.axiomSchemaRule fun j =>
          ∃ a₁ a₂ : QuatQ, j = .eraserNoRetro a₁ a₂

/-- **Theorem 5a (Soundness of `slitRuleSystem`):**
    Every derivable judgment in `slitRuleSystem` holds as a machine-verified theorem! -/
theorem slitRuleSystem_sound {j : SlitJudgment}
    (hd : Kernel.Axioms.Derives slitRuleSystem j) :
    match j with
    | .noDarkClassical q₁ q₂ =>
        0 < classicalIntensity q₁ q₂
    | .spinFlowFringe q₁ q₂ =>
        flowIntensity q₁ q₂ = classicalIntensity q₁ q₂ + interferenceTerm q₁ q₂ ∧
        flowIntensity q₁ (qNeg q₁) = 0 ∧
        flowIntensity q₁ q₁ = 4 * qNorm2 q₁
    | .orthoNoFringe q₁ q₂ =>
        qDot q₁ q₂ = 0 ∧ flowIntensity q₁ q₂ = classicalIntensity q₁ q₂
    | .englertBound u₁ u₂ =>
        (vis u₁ u₂) ^ 2 + distSqTag u₁ u₂ = 1
    | .eraserNoRetro a₁ a₂ =>
        eraserPlus a₁ a₂ + eraserMinus a₁ a₂ = classicalIntensity a₁ a₂ ∧
        eraserPlus a₁ a₂ + eraserMinus a₁ a₂ = taggedIntensity a₁ a₂ qI qJ := by
  induction hd with
  | step i h _ _ =>
      cases i with
      | classicalNoDark =>
          rcases h with ⟨_, q₁, q₂, hne, rfl⟩
          exact classical_forbids_dark_fringe hne
      | flowInterference =>
          rcases h with ⟨_, q₁, q₂, rfl⟩
          exact ⟨flowIntensity_decomp q₁ q₂,
                 flow_destructive_dark_fringe q₁,
                 (flow_constructive_bright_fringe q₁).1⟩
      | whichWayOrtho =>
          rcases h with ⟨_, q₁, q₂, h₁, h₂, rfl⟩
          have hw := whichWay_orthogonality_kills_fringes h₁ h₂
          exact ⟨hw.1, hw.2.2⟩
      | englertDuality =>
          rcases h with ⟨_, u₁, u₂, h₁, h₂, rfl⟩
          exact englert_duality_exact h₁ h₂
      | quantumEraserSum =>
          rcases h with ⟨_, a₁, a₂, rfl⟩
          exact ⟨eraser_sum_cancels_to_classical a₁ a₂, eraser_sum_eq_tagged_total a₁ a₂⟩

theorem slitRuleSystem_classicalNoDark_derives {q₁ q₂ : QuatQ}
    (hne : q₁ ≠ qZero ∨ q₂ ≠ qZero) :
    Kernel.Axioms.Derives slitRuleSystem (.noDarkClassical q₁ q₂) :=
  Kernel.Axioms.Derives.step (S := slitRuleSystem) .classicalNoDark
    ⟨rfl, q₁, q₂, hne, rfl⟩ (fun _ hp => False.elim hp)

theorem slitRuleSystem_flowInterference_derives (q₁ q₂ : QuatQ) :
    Kernel.Axioms.Derives slitRuleSystem (.spinFlowFringe q₁ q₂) :=
  Kernel.Axioms.Derives.step (S := slitRuleSystem) .flowInterference
    ⟨rfl, q₁, q₂, rfl⟩ (fun _ hp => False.elim hp)

theorem slitRuleSystem_whichWayOrtho_derives {q₁ q₂ : QuatQ}
    (h₁ : InComplexPlane q₁) (h₂ : InTagPlane q₂) :
    Kernel.Axioms.Derives slitRuleSystem (.orthoNoFringe q₁ q₂) :=
  Kernel.Axioms.Derives.step (S := slitRuleSystem) .whichWayOrtho
    ⟨rfl, q₁, q₂, h₁, h₂, rfl⟩ (fun _ hp => False.elim hp)

theorem slitRuleSystem_englertDuality_derives {u₁ u₂ : QuatQ}
    (h₁ : UnitDir u₁) (h₂ : UnitDir u₂) :
    Kernel.Axioms.Derives slitRuleSystem (.englertBound u₁ u₂) :=
  Kernel.Axioms.Derives.step (S := slitRuleSystem) .englertDuality
    ⟨rfl, u₁, u₂, h₁, h₂, rfl⟩ (fun _ hp => False.elim hp)

theorem slitRuleSystem_quantumEraserSum_derives (a₁ a₂ : QuatQ) :
    Kernel.Axioms.Derives slitRuleSystem (.eraserNoRetro a₁ a₂) :=
  Kernel.Axioms.Derives.step (S := slitRuleSystem) .quantumEraserSum
    ⟨rfl, a₁, a₂, rfl⟩ (fun _ hp => False.elim hp)

/-- **Theorem 5b (Strict Independence of `classicalNoDark`):** -/
theorem slitRuleSystem_classicalNoDark_independent :
    Kernel.Axioms.Independent slitRuleSystem .classicalNoDark := by
  have hne : qI ≠ qZero := by
    intro h
    have hx := congrArg QuatQ.x h
    simp only [qI, qZero] at hx
    grind
  refine ⟨.noDarkClassical qI qI, slitRuleSystem_classicalNoDark_derives (Or.inl hne), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | classicalNoDark => exact r.property hr
      | flowInterference => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | whichWayOrtho => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | englertDuality => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | quantumEraserSum => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq

/-- **Theorem 5c (Strict Independence of `flowInterference`):** -/
theorem slitRuleSystem_flowInterference_independent :
    Kernel.Axioms.Independent slitRuleSystem .flowInterference := by
  refine ⟨.spinFlowFringe qOne qI, slitRuleSystem_flowInterference_derives qOne qI, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | classicalNoDark => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | flowInterference => exact r.property hr
      | whichWayOrtho => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | englertDuality => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | quantumEraserSum => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq

/-- **Theorem 5d (Strict Independence of `whichWayOrtho`):** -/
theorem slitRuleSystem_whichWayOrtho_independent :
    Kernel.Axioms.Independent slitRuleSystem .whichWayOrtho := by
  have h1 : InComplexPlane qI := ⟨rfl, rfl⟩
  have h2 : InTagPlane qJ := ⟨rfl, rfl⟩
  refine ⟨.orthoNoFringe qI qJ, slitRuleSystem_whichWayOrtho_derives h1 h2, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | classicalNoDark => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | flowInterference => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | whichWayOrtho => exact r.property hr
      | englertDuality => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | quantumEraserSum => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq

/-- **Theorem 5e (Strict Independence of `englertDuality`):** -/
theorem slitRuleSystem_englertDuality_independent :
    Kernel.Axioms.Independent slitRuleSystem .englertDuality := by
  refine ⟨.englertBound qI dir345Pos,
          slitRuleSystem_englertDuality_derives englert_345_witness.1 englert_345_witness.2.1, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | classicalNoDark => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | flowInterference => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | whichWayOrtho => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | englertDuality => exact r.property hr
      | quantumEraserSum => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq

/-- **Theorem 5f (Strict Independence of `quantumEraserSum`):** -/
theorem slitRuleSystem_quantumEraserSum_independent :
    Kernel.Axioms.Independent slitRuleSystem .quantumEraserSum := by
  refine ⟨.eraserNoRetro qOne qI, slitRuleSystem_quantumEraserSum_derives qOne qI, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Axioms.RuleSystem.without] at hstep
      cases hr : r.val with
      | classicalNoDark => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | flowInterference => rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | whichWayOrtho => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | englertDuality => rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | quantumEraserSum => exact r.property hr

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: Continuous Spin-Flow Interference vs. Classical Marble Failure
#print axioms classicalIntensity_nonneg
#print axioms classicalIntensity_eq_zero_iff
#print axioms flowIntensity_decomp
#print axioms flowIntensity_nonneg
#print axioms flowIntensity_comm
#print axioms flowIntensity_rot_invariant
#print axioms flowIntensity_right_phase_invariant
#print axioms classical_forbids_dark_fringe
#print axioms flow_constructive_bright_fringe
#print axioms flow_destructive_dark_fringe
#print axioms flow_refutes_classical_at_dark_fringe
#print axioms qDot_mul_right_eq_norm2_mul_w
#print axioms flow_phase_turn_interference
#print axioms flow_phase_turn_half_angle

-- Section 2: Which-Way Fringe Destruction = Pure 4D Orthogonality
#print axioms qMul_qJ_maps_complex_to_tag
#print axioms qDot_complex_tag_zero
#print axioms whichWay_orthogonality_kills_fringes
#print axioms whichWay_tag_qJ_kills_fringes
#print axioms taggedIntensity_eq_sum_qNorm2
#print axioms taggedIntensity_nonneg
#print axioms taggedIntensity_same_tag
#print axioms taggedIntensity_opposite_tag
#print axioms taggedIntensity_orthogonal_tags
#print axioms taggedIntensity_rot_invariant
#print axioms taggedIntensity_phase_turn

-- Section 3: Englert's Wave–Particle Complementarity (`V² + D² = 1`)
#print axioms qDot_cauchy_schwarz_4d
#print axioms vis_bounds
#print axioms taggedIntensity_bounds
#print axioms taggedIntensity_attains_extrema
#print axioms fringe_visibility_formula
#print axioms englert_duality_exact
#print axioms distSqTag_bounds
#print axioms englert_mixed_inequality
#print axioms englert_endpoints
#print axioms englert_rot_invariant
#print axioms englert_345_witness

-- Section 4: Quantum Eraser = Zero Retrocausality
#print axioms diag_basis_ortho
#print axioms eraserPlus_nonneg
#print axioms eraserMinus_nonneg
#print axioms eraserPlus_eq_diag_proj
#print axioms eraserMinus_eq_diag_proj
#print axioms eraser_plus_recovers_fringes
#print axioms eraser_minus_recovers_antifringes
#print axioms eraser_sum_cancels_to_classical
#print axioms eraser_sum_eq_tagged_total
#print axioms eraser_any_basis_zero_retrocausality
#print axioms eraser_total_independent_of_basis

-- Section 5: `Kernel.Axioms.RuleSystem` Soundness & Strict Independence
#print axioms slitRuleSystem_sound
#print axioms slitRuleSystem_classicalNoDark_derives
#print axioms slitRuleSystem_flowInterference_derives
#print axioms slitRuleSystem_whichWayOrtho_derives
#print axioms slitRuleSystem_englertDuality_derives
#print axioms slitRuleSystem_quantumEraserSum_derives
#print axioms slitRuleSystem_classicalNoDark_independent
#print axioms slitRuleSystem_flowInterference_independent
#print axioms slitRuleSystem_whichWayOrtho_independent
#print axioms slitRuleSystem_englertDuality_independent
#print axioms slitRuleSystem_quantumEraserSum_independent

end FAQ.Slit
