/-
  physics/general-relativity/FlatSpaceClocks.lean — Non-Foundational Physics Module:
                                                    Relativistic Clock Dilation in Flat Space
                                                    (Zero Space Deformity + Speed Budget `c`)

  Demonstrates how non-foundational physics imports the core `FTN` library
  (`FTN.Halting` and `FTN.E`), with zero duplicated arithmetic helpers.
  Zero `sorry`, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Honest scope:
    - Proves that a circular spin of internal speed `u` plus flat-space translational drift
      `(a, b, v)` maintaining constant total speed `c` must have orthogonal drift (`a = b = 0`)
      and satisfy the Pythagorean speed partition `u² + v² = c²`.
    - Derives `r² + β² = 1` (proper-time rate `r = dτ/dt = u/c`, speed fraction `β = v/c`),
      causal speed limit `|v| ≤ c`, strict proper-time dilation for `v ≠ 0`, Lorentz factor
      `γ²(1 - β²) = 1`, direct embedding on `S³` (`kinematicSpin`), subluminal closure of
      `relVelAdd`, and exact Bondi multiplicative homomorphism `bondiK`.
    - Connects directly to `FTN.E`:
      • `flat_space_internal_clock_unit_circle`: the internal clock `FTN.E.qExp (qScale θ ω)`
        stays on the unit circle (`‖qExp‖² = 1`, zero explosion).
      • `bondiK_rapidity_additive`: in `FTN.E`'s logarithmic coordinates (`K(β) = e^{2φ}`),
        relativistic velocity composition `β₁ ⊕ β₂` becomes pure additive rapidity `φ₁ + φ₂`!
    - For a single worldline, `r² + β² = 1` is algebraically identical to Minkowski proper time
      `dτ² = dt² - (dx/c)²`, while keeping Euclidean space rigid (no length contraction /
      preferred global "now").
-/

import FTN.Halting
import FTN.E

set_option autoImplicit false

namespace Physics.FlatSpaceClocks

open FTN.Halting
open FTN.E

-- =====================================================================
-- 1. RELATIVISTIC TIME WITH NO SPACE DEFORMITY (FLAT SPACE + SPEED `c`)
-- =====================================================================

/-- Squared velocity of an internal circular spin (speed `u`, phase `(cx, sx)`) plus
    a flat-space translational drift `(a, b, v)` (`a, b` in-plane, `v` orthogonal). -/
def helixSpeedSq (a b v u cx sx : Rat) : Rat :=
  (a + u * cx) * (a + u * cx) + (b + u * sx) * (b + u * sx) + v * v

/-- **Theorem 1a (Flat-Space Constant-Speed Partition):**
    If a spin of speed `u ≠ 0` plus translation `(a, b, v)` keeps constant total speed `c`
    at the four exact rational quadrature phases `(±1, 0), (0, ±1)`, then:
    1. `a = 0 ∧ b = 0` (translation MUST be orthogonal to the spin plane!),
    2. `u² + v² = c²` (exact Pythagorean split between internal clock speed `u` and drift `v`!). -/
theorem flat_space_drift_orthogonal_and_partition {a b v u c : Rat} (hu : u ≠ 0)
    (h0 : helixSpeedSq a b v u 1 0 = c * c)
    (hp : helixSpeedSq a b v u (-1) 0 = c * c)
    (hq : helixSpeedSq a b v u 0 1 = c * c)
    (hn : helixSpeedSq a b v u 0 (-1) = c * c) :
    a = 0 ∧ b = 0 ∧ u * u + v * v = c * c := by
  simp only [helixSpeedSq] at h0 hp hq hn
  have hau : 4 * a * u = 0 := by grind
  have hbu : 4 * b * u = 0 := by grind
  have ha : a = 0 := by
    have : a * u = 0 := by grind
    grind
  have hb : b = 0 := by
    have : b * u = 0 := by grind
    grind
  subst ha hb
  exact ⟨rfl, rfl, by grind⟩

/-- **Theorem 1b (Relativistic Time Dilation With ZERO Space Deformity!):**
    From the flat-space constant-speed partition `u² + v² = c²` (`c > 0`), with proper-time
    rate `r = dτ/dt = u/c` and spatial speed fraction `β = v/c`:
    1. `r² + β² = 1` (the EXACT same Pythagorean law as `FTN.Halting.qRel_unit_pythagoras`!),
    2. `|β| ≤ 1` (`|v| ≤ c` — the causal speed limit is PROVED!),
    3. `v ≠ 0 → r² < 1` (strict proper-time dilation with rigid undeformed space!),
    4. `r ≠ 0 → (1/r)² (1 - β²) = 1` (exact Lorentz factor identity `γ²(1 - β²) = 1`!). -/
theorem relativistic_time_no_space_deformity {u v c : Rat} (hc : 0 < c)
    (hpart : u * u + v * v = c * c) :
    let r := u / c
    let β := v / c
    r * r + β * β = 1 ∧
    ratAbs β ≤ 1 ∧
    (v ≠ 0 → r * r < 1) ∧
    (r ≠ 0 → (1 / r) * (1 / r) * (1 - β * β) = 1) := by
  intro r β
  have hc0 : c ≠ 0 := by grind
  have hpy : r * r + β * β = 1 := by
    simp only [r, β]
    grind
  have hβ_le : ratAbs β ≤ 1 := by
    have hr2 : 0 ≤ r * r := rat_sq_nonneg r
    have hβ2 : β * β ≤ 1 := by grind
    rw [ratAbs_le_iff]
    constructor
    · apply Decidable.byContradiction
      intro hlt
      have hgt : 1 < -β := by grind
      have := Rat.mul_lt_mul_of_pos_left hgt (by grind : (0 : Rat) < -β)
      have := Rat.mul_lt_mul_of_pos_right hgt (by grind : (0 : Rat) < 1)
      grind
    · apply Decidable.byContradiction
      intro hgt
      have h1 : 1 < β := by grind
      have := Rat.mul_lt_mul_of_pos_left h1 (by grind : (0 : Rat) < β)
      grind
  have hdil : v ≠ 0 → r * r < 1 := by
    intro hv
    have hβ0 : β ≠ 0 := by simp only [β]; grind
    have hβpos : 0 < β * β := by
      by_cases hp : 0 < β
      · exact Rat.mul_pos hp hp
      · have hn : 0 < -β := by grind
        have := Rat.mul_pos hn hn; grind
    grind
  have hlor : r ≠ 0 → (1 / r) * (1 / r) * (1 - β * β) = 1 := by
    intro hr
    grind
  exact ⟨hpy, hβ_le, hdil, hlor⟩

/-- Direct unification of flat-space relativistic kinematics with `FTN.Halting`'s `S³` spins:
    real part = proper-time rate `r = dτ/dt`, imaginary part = spatial speed `β = v/c`! -/
def kinematicSpin {u v c : Rat} (hc : 0 < c) (hpart : u * u + v * v = c * c) : UnitSpinQ :=
  ⟨⟨u / c, v / c, 0, 0⟩, by
    have hpy := (relativistic_time_no_space_deformity hc hpart).1
    simp only [qNorm2, qDot]
    grind⟩

/-- Exact relativistic velocity composition law `β₁ ⊕ β₂ = (β₁ + β₂) / (1 + β₁ β₂)`. -/
def relVelAdd (β₁ β₂ : Rat) : Rat := (β₁ + β₂) / (1 + β₁ * β₂)

/-- Exact Bondi Doppler `k`-factor `K(β) = (1 + β) / (1 - β)`. -/
def bondiK (β : Rat) : Rat := (1 + β) / (1 - β)

/-- **Theorem 1c (Subluminal Closure & Exact Bondi Multiplicative Homomorphism):**
    1. Composing any two subluminal speeds `|β₁| < 1, |β₂| < 1` stays strictly `< 1` (never passes `c`!).
    2. `bondiK (β₁ ⊕ β₂) = bondiK β₁ * bondiK β₂`. -/
theorem relVelAdd_subluminal {β₁ β₂ : Rat} (h1 : ratAbs β₁ < 1) (h2 : ratAbs β₂ < 1) :
    ratAbs (relVelAdd β₁ β₂) < 1 := by
  have hb1 : -1 < β₁ ∧ β₁ < 1 := by unfold ratAbs at h1; split at h1 <;> grind
  have hb2 : -1 < β₂ ∧ β₂ < 1 := by unfold ratAbs at h2; split at h2 <;> grind
  have hpos1 : 0 < (1 - β₁) * (1 - β₂) := Rat.mul_pos (by grind) (by grind)
  have hpos2 : 0 < (1 + β₁) * (1 + β₂) := Rat.mul_pos (by grind) (by grind)
  have hden : 0 < 1 + β₁ * β₂ := by grind
  unfold relVelAdd
  have hlt1 : (β₁ + β₂) / (1 + β₁ * β₂) < 1 := (rat_div_lt_iff hden).mpr (by grind)
  have hgt1 : -1 < (β₁ + β₂) / (1 + β₁ * β₂) := by
    have hneg : (-(β₁ + β₂)) / (1 + β₁ * β₂) < 1 := (rat_div_lt_iff hden).mpr (by grind)
    grind
  unfold ratAbs
  split <;> grind

theorem bondiK_hom {β₁ β₂ : Rat} (h1 : ratAbs β₁ < 1) (h2 : ratAbs β₂ < 1) :
    bondiK (relVelAdd β₁ β₂) = bondiK β₁ * bondiK β₂ := by
  have hb1 : -1 < β₁ ∧ β₁ < 1 := by unfold ratAbs at h1; split at h1 <;> grind
  have hb2 : -1 < β₂ ∧ β₂ < 1 := by unfold ratAbs at h2; split at h2 <;> grind
  have hpos1 : 0 < (1 - β₁) * (1 - β₂) := Rat.mul_pos (by grind) (by grind)
  have hpos2 : 0 < (1 + β₁) * (1 + β₂) := Rat.mul_pos (by grind) (by grind)
  have hden : 1 + β₁ * β₂ ≠ 0 := by grind
  have h1m1 : 1 - β₁ ≠ 0 := by grind
  have h1m2 : 1 - β₂ ≠ 0 := by grind
  have h1mr : 1 - (β₁ + β₂) / (1 + β₁ * β₂) ≠ 0 := by
    intro h0
    have : 1 + β₁ * β₂ = β₁ + β₂ := by grind
    grind
  unfold bondiK relVelAdd
  grind

-- =====================================================================
-- 2. DIRECT CONNECTION TO `FTN.E` (UNIT-CIRCLE CLOCKS & ADDITIVE RAPIDITY)
-- =====================================================================

/-- **Theorem 2a (Internal Clock Is Pure Imaginary Unit Motion on `S³`):**
    Driving an internal flat-space clock along any pure imaginary unit axis `ω` (`ω.w = 0`)
    via `FTN.E.qExp` preserves unit radius `‖exp(θ · ω)‖² = 1` identically (zero explosion). -/
theorem flat_space_internal_clock_unit_circle {ω : QuatQ} (hω : IsPureUnitIm ω) (θ : Rat) :
    CauchyEq (fun N => qNorm2 (qExp (qScale θ ω) N)) (fun _ => 1) := by
  have h0 : (qScale θ ω).w = 0 := by simp [qScale, hω.1]
  exact qExp_pureIm_unit_norm h0

/-- **Theorem 2b (Additive Rapidity in `FTN.E`'s Logarithmic Coordinates):**
    When subluminal velocities `β₁, β₂` are expressed in `FTN.E` logarithmic (rapidity)
    coordinates (`K(βᵢ) = e^{2φᵢ}`), relativistic velocity addition `β₁ ⊕ β₂` becomes
    pure linear addition `φ₁ + φ₂` (`K(β₁ ⊕ β₂) = e^{2(φ₁ + φ₂)}`)! -/
theorem bondiK_rapidity_additive {β₁ β₂ φ₁ φ₂ : Rat}
    (h1 : ratAbs β₁ < 1) (h2 : ratAbs β₂ < 1)
    (hφ1 : CauchyEq (expSeries (2 * φ₁)) (fun _ => bondiK β₁))
    (hφ2 : CauchyEq (expSeries (2 * φ₂)) (fun _ => bondiK β₂)) :
    CauchyEq (expSeries (2 * (φ₁ + φ₂))) (fun _ => bondiK (relVelAdd β₁ β₂)) := by
  have hsum : 2 * (φ₁ + φ₂) = 2 * φ₁ + 2 * φ₂ := by grind
  rw [hsum, bondiK_hom h1 h2]
  have hmul_exp := cauchyEq_symm (expSeries_mul_add (2 * φ₁) (2 * φ₂))
  have hmul_val := cauchyEq_mul (expSeries_cauchy (2 * φ₁)) (isCauchy_const (bondiK β₂)) hφ1 hφ2
  exact cauchyEq_trans hmul_exp hmul_val

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms flat_space_drift_orthogonal_and_partition
#print axioms relativistic_time_no_space_deformity
#print axioms relVelAdd_subluminal
#print axioms bondiK_hom
#print axioms flat_space_internal_clock_unit_circle
#print axioms bondiK_rapidity_additive

end Physics.FlatSpaceClocks
