/-
  ToN/physics/Spooky.lean — Proof-First Physics Pillar 2:
                            Dissolving "Spooky Action at a Distance" (Bell–CHSH & Tsirelson)
                            via Conservation-Coupled Opposite Spins in Flat `ToN.Physics.Space`

  Built directly on `kernel/` (`Kernel.Rules`, `Kernel.Halting`, `Kernel.E`, `Kernel.Spin`)
  and Pillar 1 (`ToN.Physics.Space`), reusing `QuatQ`, `PureIm`, `qDot`, `qNorm2`, `qAdd`, `qNeg`,
  `qSub`, `qScale`, `qCross`, `qNorm2_qCross`, `qAgree`, `qRel_w_eq_dot`, `qSpinConj`,
  `sumFirst`, `ratAbs`, `totalSpin_conserved`, `rigidAct`, `distSq_rigidAct`, `ClockFactor`,
  `lorentzT`, and `Kernel.Rules.RuleSystem` with ZERO duplication, ZERO proof placeholders, ZERO custom
  axioms, ZERO external libraries (Lean 4.34.1 core).

  Proof-First, Observation-Second architecture:
    1. Section 1 — Why Local Pre-Snapped `Bool` Hidden Variables Fail (Bell–CHSH Wall `|S| ≤ 2`):
       - `IsSpinSign`, `boolToSpin`, `chshVal`, `localCorr`.
       - `local_chsh_deterministic_bound`: every local `±1` instruction gives `S ∈ {-2, 2}`,
         `|S| ≤ 2`, `S² = 4`.
       - `local_chsh_mixture_bound`: EVERY finite probability mixture of local `±1` hidden
         variables obeys `|S| ≤ 2` and `S² ≤ 4` (plus `local_bool_hv_bound` tying directly to
         `Kernel.Halting`'s `Bool`-snapping wall).
    2. Section 2 — Dissolving "Spooky": Conservation-Coupled Opposite Spins (`Kernel.Halting` + `Kernel.Spin`):
       - `UnitDir`, `SingletPair`, `singletPair_opposite`, `singletPair_of_unitDir`,
         `singletPair_rot_invariant`, and `singlet_two_body_torque_balanced` (via
         `Kernel.Conservation.totalSpin_conserved`).
       - Continuous relational spin agreement `spinAgree := Kernel.Algebra.qAgree` (`(1 + ⟨u, v⟩)/2`)
         combined with exact conservation `sA + sB = 0` yields joint outcome probabilities
         `pPP, pPM, pMP, pMM` and correlation `singletCorr`.
       - `unitDir_dot_bound`, `singlet_probs_valid`, `singlet_same_axis_anticorrelated`,
         `singlet_opposite_axis_correlated`, `singlet_corr_eq_neg_dot` (`E(a, b) = -a · b`),
         and `singlet_corr_rot_invariant` (exact `SO(3)` / `S³` rotational invariance).
    3. Section 3 — Breaking Bell Constructively & Exact 4-Line Tsirelson Ceiling (`S² ≤ 8`):
       - `spooky_beats_bell_345`: exact rational 3-4-5 unit axes give `S = -14/5`, `|S| = 2.8 > 2`
         with zero square roots (`spooky_rules_out_all_local_hv` — formal Bell's Theorem).
       - `spooky_beats_bell_20_21_29`: exact rational 20-21-29 unit axes give `|S| = 82/29`
         (`S² = 6724/841 ≈ 7.995`, within 0.03% of `2√2`).
       - `spooky_tsirelson_ceiling`: exact 4-line proof via `Kernel.Algebra.qNorm2_qCross` (Cauchy–Schwarz)
         and the 3D parallelogram identity showing `S² ≤ 8` for ALL unit directions!
       - `spooky_diagonal_chsh_defect`: for ANY rational Pythagorean unit split `c² + s² = 1`,
         `S² = 4(c + s)² = 8 - 4(c - s)²` identically (giving exact `6724/841 = 8 - 4/841` at `21/29, 20/29`).
       - `spooky_tsirelson_rat_approach`: constructive Pell-Silver rational unit axes approach
         Tsirelson's `S² = 8` ceiling within ANY `ε > 0` (`8 - ε < S² < 8`) without vacuous `√2 ∈ ℚ`.
    4. Section 4 — Exact No-Signaling & Flat-Space Global-"Now" Causal Consistency (`ToN.Physics.Space`):
       - `spooky_no_signaling_bob` & `spooky_no_signaling_alice`: marginals are strictly `1/2`,
         100% independent of the remote detector setting.
       - `FlatEvent`, `CausalStep` (strictly forward in global time OR instantaneous across
         distinct flat-space points at the same global "now"), `CausalChain`,
         `causalStep_rigidAct_invariant` (full `SE(3)` invariance via `ToN.Physics.Space.distSq_rigidAct`),
         `flat_space_causal_monotone` (`e₁.t ≤ e₂.t`), `flat_space_no_time_travel_loop`
         (zero grandfather-paradox closed causal loops), and
         `lorentzT_apparent_offset_of_global_now` (explaining why light-synced moving clocks
         `ToN.Physics.Space.lorentzT` show an apparent coordinate offset without real backward travel).
    5. Section 5 — Unified with `Kernel.Rules` (`spookyRuleSystem`) & Complete `#print axioms` Audit:
       - `SpookyJudgment`, `SpookyRuleId`, `spookyRuleSystem`, `spookyRuleSystem_sound`, and
         strict `Kernel.Rules.Independent` proofs for all 5 core rules.
-/

import Kernel
import ToN.Physics.Space

set_option autoImplicit false

namespace ToN.Physics.Spooky

open Kernel.Algebra
open Kernel.Analysis
open Kernel.Conservation
open ToN.Physics.Space


-- =====================================================================
-- 1. WHY LOCAL PRE-SNAPPED `Bool` HIDDEN VARIABLES FAIL (BELL–CHSH WALL)
-- =====================================================================

/-- A classical pre-snapped binary spin outcome in `{-1, +1}`. -/
def IsSpinSign (x : Rat) : Prop := x = 1 ∨ x = -1

/-- Map a pre-snapped `Bool` instruction (as in `Kernel.Halting`'s discrete-lens wall)
    into a classical `±1` spin outcome. -/
def boolToSpin (b : Bool) : Rat := if b then 1 else -1

theorem boolToSpin_isSpinSign (b : Bool) : IsSpinSign (boolToSpin b) := by
  cases b <;> simp [IsSpinSign, boolToSpin]

/-- The Clauser–Horne–Shimony–Holt (CHSH) correlation combination `E₁₁ + E₁₂ + E₂₁ - E₂₂`. -/
def chshVal (e11 e12 e21 e22 : Rat) : Rat := e11 + e12 + e21 - e22

/-- **Theorem 1a (Deterministic Local Hidden-Variable Wall — `S ∈ {-2, +2}`):**
    For ANY local pre-snapped outcomes `a₁, a₂, b₁, b₂ ∈ {-1, +1}`, the CHSH value
    `a₁ b₁ + a₁ b₂ + a₂ b₁ - a₂ b₂` is locked identically to `±2` (`|S| ≤ 2`, `S² = 4`). -/
theorem local_chsh_deterministic_bound {a₁ a₂ b₁ b₂ : Rat}
    (ha₁ : IsSpinSign a₁) (ha₂ : IsSpinSign a₂)
    (hb₁ : IsSpinSign b₁) (hb₂ : IsSpinSign b₂) :
    let s := chshVal (a₁ * b₁) (a₁ * b₂) (a₂ * b₁) (a₂ * b₂)
    (s = 2 ∨ s = -2) ∧ ratAbs s ≤ 2 ∧ s * s = 4 := by
  intro s
  have hs : s = 2 ∨ s = -2 := by
    rcases ha₁ with rfl | rfl <;> rcases ha₂ with rfl | rfl <;>
    rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl <;>
    simp only [s, chshVal] <;> grind
  refine ⟨hs, ?_, ?_⟩
  · rcases hs with h | h <;> rw [h] <;> unfold ratAbs <;> split <;> grind
  · rcases hs with h | h <;> rw [h] <;> grind

/-- Hidden-variable mixture correlation `E(A, B) = ∑_{i < N} w(i) · A(i) · B(i)`
    over a finite hidden-variable distribution `w`. -/
def localCorr (N : Nat) (w A B : Nat → Rat) : Rat :=
  sumFirst (fun i => w i * (A i * B i)) N

/-- **Theorem 1b (Full Bell–CHSH Mixture Wall — `|S| ≤ 2` & `S² ≤ 4`):**
    For EVERY finite hidden-variable probability distribution `w` (`w i ≥ 0`, `∑ w i = 1`)
    and EVERY local `±1` response strategy `(A₁, A₂, B₁, B₂)`, the CHSH combination is
    strictly trapped inside `|S| ≤ 2` (and `S² ≤ 4`). -/
theorem local_chsh_mixture_bound {N : Nat} {w A₁ A₂ B₁ B₂ : Nat → Rat}
    (hw_nn : ∀ i, i < N → 0 ≤ w i) (hw_sum : sumFirst w N = 1)
    (hA₁ : ∀ i, i < N → IsSpinSign (A₁ i)) (hA₂ : ∀ i, i < N → IsSpinSign (A₂ i))
    (hB₁ : ∀ i, i < N → IsSpinSign (B₁ i)) (hB₂ : ∀ i, i < N → IsSpinSign (B₂ i)) :
    let S := chshVal (localCorr N w A₁ B₁) (localCorr N w A₁ B₂)
                     (localCorr N w A₂ B₁) (localCorr N w A₂ B₂)
    ratAbs S ≤ 2 ∧ S * S ≤ 4 := by
  intro S
  have hS_eq :
      S = sumFirst (fun i =>
        w i * chshVal (A₁ i * B₁ i) (A₁ i * B₂ i) (A₂ i * B₁ i) (A₂ i * B₂ i)) N := by
    simp only [S, chshVal, localCorr]
    rw [← sumFirst_add_fn, ← sumFirst_add_fn, ← sumFirst_sub_fn]
    apply sumFirst_congr
    intro i _
    grind
  have habs : ratAbs S ≤ 2 := by
    rw [hS_eq]
    have hle := sumFirst_abs_le_sumFirst
      (f := fun i => w i * chshVal (A₁ i * B₁ i) (A₁ i * B₂ i) (A₂ i * B₁ i) (A₂ i * B₂ i))
      (bound := fun i => 2 * w i) (n := N) (by
        intro i hi
        have hdet := (local_chsh_deterministic_bound
          (hA₁ i hi) (hA₂ i hi) (hB₁ i hi) (hB₂ i hi)).2.1
        have hw : 0 ≤ w i := hw_nn i hi
        have hw_abs : ratAbs (w i) = w i := by unfold ratAbs; split <;> grind
        rw [ratAbs_mul, hw_abs]
        have hmul := Rat.mul_le_mul_of_nonneg_left hdet hw
        grind)
    rw [sumFirst_mul_left, hw_sum] at hle
    grind
  refine ⟨habs, ?_⟩
  have hnn : 0 ≤ ratAbs S := ratAbs_nonneg S
  have hsq_abs : ratAbs S * ratAbs S ≤ 2 * 2 := rat_mul_le_mul hnn hnn habs habs
  have hsq_eq : S * S = ratAbs S * ratAbs S := by unfold ratAbs; split <;> grind
  grind

/-- **Theorem 1c (`Kernel.Halting` Bridge — Pre-Snapped `Bool` Local Strategies Obey `|S| ≤ 2`):**
    Pre-snapping all measurement angles into static local `Bool` lookup tables traps any
    hidden-variable mixture inside the Bell–CHSH wall `|S| ≤ 2`. -/
theorem local_bool_hv_bound {N : Nat} {w : Nat → Rat} {A₁ A₂ B₁ B₂ : Nat → Bool}
    (hw_nn : ∀ i, i < N → 0 ≤ w i) (hw_sum : sumFirst w N = 1) :
    let S := chshVal
      (localCorr N w (fun i => boolToSpin (A₁ i)) (fun i => boolToSpin (B₁ i)))
      (localCorr N w (fun i => boolToSpin (A₁ i)) (fun i => boolToSpin (B₂ i)))
      (localCorr N w (fun i => boolToSpin (A₂ i)) (fun i => boolToSpin (B₁ i)))
      (localCorr N w (fun i => boolToSpin (A₂ i)) (fun i => boolToSpin (B₂ i)))
    ratAbs S ≤ 2 ∧ S * S ≤ 4 :=
  local_chsh_mixture_bound hw_nn hw_sum
    (fun i _ => boolToSpin_isSpinSign (A₁ i))
    (fun i _ => boolToSpin_isSpinSign (A₂ i))
    (fun i _ => boolToSpin_isSpinSign (B₁ i))
    (fun i _ => boolToSpin_isSpinSign (B₂ i))

-- =====================================================================
-- 2. DISSOLVING "SPOOKY": CONSERVATION-COUPLED OPPOSITE SPINS
-- =====================================================================

/-- A unit 3D measurement or spin axis in flat 3D space `Im ℍ`: `a.w = 0` and `‖a‖² = 1`. -/
def UnitDir (a : QuatQ) : Prop := PureIm a ∧ qNorm2 a = 1

theorem unitDir_qI : UnitDir qI := by
  refine ⟨rfl, ?_⟩
  simp only [qNorm2, qDot, qI]
  grind

theorem unitDir_qJ : UnitDir qJ := by
  refine ⟨rfl, ?_⟩
  simp only [qNorm2, qDot, qJ]
  grind

theorem unitDir_qK : UnitDir qK := by
  refine ⟨rfl, ?_⟩
  simp only [qNorm2, qDot, qK]
  grind

theorem unitDir_neg {a : QuatQ} (ha : UnitDir a) : UnitDir (qNeg a) := by
  refine ⟨?_, ?_⟩
  · simp only [PureIm, qNeg, ha.1]; grind
  · have h := ha.2; simp only [qNorm2, qDot, qNeg] at h ⊢; grind

theorem unitDir_spinConj {u a : QuatQ} (hu : qNorm2 u = 1) (ha : UnitDir a) :
    UnitDir (qSpinConj u a) :=
  ⟨qSpinConj_preserves_im u a ha.1, by rw [qSpinConj_preserves_norm hu, ha.2]⟩

/-- An exact zero-total-spin singlet pair in flat 3D space: two unit 3D spins obeying
    exact total-spin conservation `sA + sB = 0` (from `Kernel.Spin`). -/
def SingletPair (sA sB : QuatQ) : Prop :=
  UnitDir sA ∧ UnitDir sB ∧ qAdd sA sB = qZero

/-- **Theorem 2a (Exact Conservation Forces Opposite Spins `sB = -sA`):** -/
theorem singletPair_opposite {sA sB : QuatQ} (h : SingletPair sA sB) :
    sB = qNeg sA := by
  have hsum := h.2.2
  have hw := congrArg QuatQ.w hsum
  have hx := congrArg QuatQ.x hsum
  have hy := congrArg QuatQ.y hsum
  have hz := congrArg QuatQ.z hsum
  simp only [qAdd, qZero] at hw hx hy hz
  ext <;> simp only [qNeg] <;> grind

theorem singletPair_of_unitDir {s : QuatQ} (hs : UnitDir s) :
    SingletPair s (qNeg s) := by
  refine ⟨hs, unitDir_neg hs, ?_⟩
  ext <;> simp only [qAdd, qNeg, qZero] <;> grind

theorem singletPair_rot_invariant {u sA sB : QuatQ}
    (hu : qNorm2 u = 1) (h : SingletPair sA sB) :
    SingletPair (qSpinConj u sA) (qSpinConj u sB) := by
  refine ⟨unitDir_spinConj hu h.1, unitDir_spinConj hu h.2.1, ?_⟩
  have hadd : qAdd (qSpinConj u sA) (qSpinConj u sB) = qSpinConj u (qAdd sA sB) := by
    simp only [qSpinConj, qMul_add_right, qMul_add_left]
  rw [hadd, h.2.2]
  simp only [qSpinConj, qMul_zero_right, qMul_zero_left]

/-- **Theorem 2b (`Kernel.Spin` Conservation Bridge for a Coupled 2-Spin Pair):**
    Under ANY symmetric coupling `J` (`J i j = J j i`), `Kernel.Conservation.totalSpin_conserved` forces
    the two spins' instantaneous spin-velocity changes to cancel identically
    (`spinVel 0 + spinVel 1 = 0`), keeping `sA + sB = 0` strictly invariant. -/
theorem singlet_two_body_torque_balanced {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    (s : Nat → QuatQ) :
    qAdd (spinVel 2 J s 0) (spinVel 2 J s 1) = qZero := by
  have h := totalSpin_conserved 2 hJ s
  simp only [qSumFirst, qAdd_zero_left] at h
  exact h

/-- Continuous relational spin agreement inherited directly from `Kernel.Algebra.qAgree`:
    `spinAgree u v = qAgree u v = (1 + ⟨u, v⟩) / 2` (geometrically `cos²(θ/2)`). -/
def spinAgree (u v : QuatQ) : Rat := qAgree u v

theorem spinAgree_eq (u v : QuatQ) : spinAgree u v = (1 + qDot u v) / 2 := by
  simp only [spinAgree, qAgree, qRel_w_eq_dot]

theorem spinAgree_neg_right (u v : QuatQ) : spinAgree u (qNeg v) = 1 - spinAgree u v :=
  qAgree_neg_right u v

/-- Joint probability `P(Alice = +1, Bob = +1)` for a conservation-coupled singlet pair
    measured along 3D unit axes `a` and `b`: Alice gets `+1` with probability `1/2`,
    conservation locks Bob's spin to `-a`, and Bob agrees with `b` with probability `spinAgree b (-a)`. -/
def pPP (a b : QuatQ) : Rat := (1 / 2) * spinAgree b (qNeg a)

/-- Joint probability `P(Alice = +1, Bob = -1)` for a singlet pair along axes `a, b`. -/
def pPM (a b : QuatQ) : Rat := (1 / 2) * (1 - spinAgree b (qNeg a))

/-- Joint probability `P(Alice = -1, Bob = +1)` for a singlet pair along axes `a, b`. -/
def pMP (a b : QuatQ) : Rat := (1 / 2) * spinAgree b a

/-- Joint probability `P(Alice = -1, Bob = -1)` for a singlet pair along axes `a, b`. -/
def pMM (a b : QuatQ) : Rat := (1 / 2) * (1 - spinAgree b a)

/-- Exact singlet spin correlation `E(a, b) = P(+,+) + P(-,-) - P(+,-) - P(-,+)`. -/
def singletCorr (a b : QuatQ) : Rat := pPP a b + pMM a b - pPM a b - pMP a b

theorem pPP_eq (a b : QuatQ) : pPP a b = (1 - qDot a b) / 4 := by
  simp only [pPP, spinAgree_eq, qDot_neg_right, qDot_comm b a]
  grind

theorem pPM_eq (a b : QuatQ) : pPM a b = (1 + qDot a b) / 4 := by
  simp only [pPM, spinAgree_eq, qDot_neg_right, qDot_comm b a]
  grind

theorem pMP_eq (a b : QuatQ) : pMP a b = (1 + qDot a b) / 4 := by
  simp only [pMP, spinAgree_eq, qDot_comm b a]
  grind

theorem pMM_eq (a b : QuatQ) : pMM a b = (1 - qDot a b) / 4 := by
  simp only [pMM, spinAgree_eq, qDot_comm b a]
  grind

/-- **Theorem 2c (Unit-Axis Dot-Product Bounds `[-1, 1]`):**
    For all `UnitDir a, b`, `-1 ≤ a · b ≤ 1` (4-line proof from `‖a ± b‖² ≥ 0`). -/
theorem unitDir_dot_bound {a b : QuatQ} (ha : UnitDir a) (hb : UnitDir b) :
    -1 ≤ qDot a b ∧ qDot a b ≤ 1 := by
  have hsub : 0 ≤ qNorm2 (qSub a b) := qNorm2_nonneg (qSub a b)
  have hadd : 0 ≤ qNorm2 (qAdd a b) := qNorm2_nonneg (qAdd a b)
  have ha1 := ha.2
  have hb1 := hb.2
  simp only [qNorm2, qDot, qSub, qAdd] at hsub hadd ha1 hb1 ⊢
  grind

/-- **Theorem 2d (Valid Singlet Probability Distribution):**
    For all unit 3D detector axes `a, b`, all four joint probabilities lie in `[0, 1]`
    and sum identically to `1`. -/
theorem singlet_probs_valid {a b : QuatQ} (ha : UnitDir a) (hb : UnitDir b) :
    (0 ≤ pPP a b ∧ pPP a b ≤ 1) ∧
    (0 ≤ pPM a b ∧ pPM a b ≤ 1) ∧
    (0 ≤ pMP a b ∧ pMP a b ≤ 1) ∧
    (0 ≤ pMM a b ∧ pMM a b ≤ 1) ∧
    pPP a b + pPM a b + pMP a b + pMM a b = 1 := by
  have ⟨hlo, hhi⟩ := unitDir_dot_bound ha hb
  rw [pPP_eq, pPM_eq, pMP_eq, pMM_eq]
  grind

/-- **Theorem 2e (Exact Singlet Correlation Law `E(a, b) = -a · b`):**
    For ALL `a, b : QuatQ`, the conservation-coupled relational correlation equals `-(a · b)`
    identically (`-cos θ` on the unit sphere). -/
theorem singlet_corr_eq_neg_dot (a b : QuatQ) :
    singletCorr a b = -(qDot a b) := by
  unfold singletCorr
  rw [pPP_eq, pPM_eq, pMP_eq, pMM_eq]
  grind

/-- **Theorem 2f (100% Exact Same-Axis Anti-Correlation):**
    Measuring along the same unit axis (`b = a`) gives `P(+,+) = P(-,-) = 0`,
    `P(+,-) = P(-,+) = 1/2`, and `E(a, a) = -1`. -/
theorem singlet_same_axis_anticorrelated {a : QuatQ} (ha : UnitDir a) :
    pPP a a = 0 ∧ pMM a a = 0 ∧ pPM a a = 1 / 2 ∧ pMP a a = 1 / 2 ∧ singletCorr a a = -1 := by
  have hd : qDot a a = 1 := ha.2
  rw [pPP_eq, pMM_eq, pPM_eq, pMP_eq, singlet_corr_eq_neg_dot, hd]
  grind

/-- **Theorem 2g (100% Exact Opposite-Axis Correlation):**
    Measuring along opposite unit axes (`b = -a`) gives `P(+,+) = P(-,-) = 1/2`,
    `P(+,-) = P(-,+) = 0`, and `E(a, -a) = +1`. -/
theorem singlet_opposite_axis_correlated {a : QuatQ} (ha : UnitDir a) :
    pPP a (qNeg a) = 1 / 2 ∧ pMM a (qNeg a) = 1 / 2 ∧
    pPM a (qNeg a) = 0 ∧ pMP a (qNeg a) = 0 ∧ singletCorr a (qNeg a) = 1 := by
  have hd : qDot a (qNeg a) = -1 := by rw [qDot_neg_right]; exact congrArg Neg.neg ha.2
  rw [pPP_eq, pMM_eq, pPM_eq, pMP_eq, singlet_corr_eq_neg_dot, hd]
  grind

/-- Any unit spin rotation `u ∈ S³` preserves the inner product `qDot` identically
    (proved cleanly via polarization + `qSpinConj_preserves_norm`). -/
theorem qDot_spinConj {u : QuatQ} (hu : qNorm2 u = 1) (a b : QuatQ) :
    qDot (qSpinConj u a) (qSpinConj u b) = qDot a b := by
  have hpol : ∀ x y : QuatQ, 2 * qDot x y = qNorm2 (qAdd x y) - qNorm2 x - qNorm2 y := by
    intro x y; simp only [qNorm2, qDot, qAdd]; grind
  have hadd : qAdd (qSpinConj u a) (qSpinConj u b) = qSpinConj u (qAdd a b) := by
    simp only [qSpinConj, qMul_add_right, qMul_add_left]
  have h1 := hpol (qSpinConj u a) (qSpinConj u b)
  rw [hadd, qSpinConj_preserves_norm hu, qSpinConj_preserves_norm hu,
      qSpinConj_preserves_norm hu] at h1
  have h2 := hpol a b
  grind

/-- **Theorem 2h (Exact 3D Rotational Invariance of Singlet Correlation):**
    Rotating both detectors by any `u ∈ S³` (`qSpinConj u`) leaves `singletCorr` unchanged. -/
theorem singlet_corr_rot_invariant {u : QuatQ} (hu : qNorm2 u = 1) (a b : QuatQ) :
    singletCorr (qSpinConj u a) (qSpinConj u b) = singletCorr a b := by
  rw [singlet_corr_eq_neg_dot, singlet_corr_eq_neg_dot, qDot_spinConj hu]

-- =====================================================================
-- 3. BREAKING BELL CONSTRUCTIVELY & EXACT 4-LINE TSIRELSON CEILING (S² ≤ 8)
-- =====================================================================

/-- CHSH combination evaluated on conservation-coupled singlet correlations `E(a, b) = -a · b`. -/
def singletCHSH (a₁ a₂ b₁ b₂ : QuatQ) : Rat :=
  chshVal (singletCorr a₁ b₁) (singletCorr a₁ b₂) (singletCorr a₂ b₁) (singletCorr a₂ b₂)

/-- Exact rational 3-4-5 unit 3D direction `(3/5)i + (4/5)j`. -/
def dir345Pos : QuatQ := ⟨0, 3 / 5, 4 / 5, 0⟩

/-- Exact rational 3-4-5 unit 3D direction `(3/5)i - (4/5)j`. -/
def dir345Neg : QuatQ := ⟨0, 3 / 5, -(4 / 5), 0⟩

/-- Exact rational 20-21-29 unit 3D direction `(20/29)i + (21/29)j`. -/
def dir202129Pos : QuatQ := ⟨0, 20 / 29, 21 / 29, 0⟩

/-- Exact rational 20-21-29 unit 3D direction `(20/29)i - (21/29)j`. -/
def dir202129Neg : QuatQ := ⟨0, 20 / 29, -(21 / 29), 0⟩

/-- **Theorem 3a (Constructive Bell Violation — Exact 3-4-5 Witness `|S| = 14/5 = 2.8 > 2`):**
    With exact rational unit 3D axes `a₁ = i`, `a₂ = j`, `b₁ = (3/5)i + (4/5)j`,
    `b₂ = (3/5)i - (4/5)j` (ZERO square roots!), conservation-coupled spins yield
    `S = -14/5` and `|S| = 14/5 = 2.8 > 2`, beating EVERY local hidden-variable model! -/
theorem spooky_beats_bell_345 :
    UnitDir qI ∧ UnitDir qJ ∧ UnitDir dir345Pos ∧ UnitDir dir345Neg ∧
    singletCHSH qI qJ dir345Pos dir345Neg = -(14 / 5) ∧
    ratAbs (singletCHSH qI qJ dir345Pos dir345Neg) = 14 / 5 ∧
    2 < ratAbs (singletCHSH qI qJ dir345Pos dir345Neg) := by
  have hb1 : UnitDir dir345Pos := by
    refine ⟨rfl, ?_⟩; simp only [qNorm2, qDot, dir345Pos]; grind
  have hb2 : UnitDir dir345Neg := by
    refine ⟨rfl, ?_⟩; simp only [qNorm2, qDot, dir345Neg]; grind
  have hS : singletCHSH qI qJ dir345Pos dir345Neg = -(14 / 5) := by
    simp only [singletCHSH, chshVal, singlet_corr_eq_neg_dot, qDot, qI, qJ, dir345Pos, dir345Neg]
    grind
  have habs : ratAbs (singletCHSH qI qJ dir345Pos dir345Neg) = 14 / 5 := by
    rw [hS]; unfold ratAbs; split <;> grind
  exact ⟨unitDir_qI, unitDir_qJ, hb1, hb2, hS, habs, by rw [habs]; grind⟩

/-- **Formal Bell's Theorem Corollary (No Local Hidden-Variable Model Can Match Singlet Spins):**
    NO finite hidden-variable probability distribution `(N, w)` and local `±1` response functions
    `(A₁, A₂, B₁, B₂)` can reproduce `singletCorr` on the four 3-4-5 unit axes. -/
theorem spooky_rules_out_all_local_hv :
    ¬ ∃ (N : Nat) (w A₁ A₂ B₁ B₂ : Nat → Rat),
        (∀ i, i < N → 0 ≤ w i) ∧ sumFirst w N = 1 ∧
        (∀ i, i < N → IsSpinSign (A₁ i)) ∧ (∀ i, i < N → IsSpinSign (A₂ i)) ∧
        (∀ i, i < N → IsSpinSign (B₁ i)) ∧ (∀ i, i < N → IsSpinSign (B₂ i)) ∧
        localCorr N w A₁ B₁ = singletCorr qI dir345Pos ∧
        localCorr N w A₁ B₂ = singletCorr qI dir345Neg ∧
        localCorr N w A₂ B₁ = singletCorr qJ dir345Pos ∧
        localCorr N w A₂ B₂ = singletCorr qJ dir345Neg := by
  rintro ⟨N, w, A₁, A₂, B₁, B₂, hw_nn, hw_sum, hA₁, hA₂, hB₁, hB₂, h11, h12, h21, h22⟩
  have hbound := (local_chsh_mixture_bound hw_nn hw_sum hA₁ hA₂ hB₁ hB₂).1
  have hgt := spooky_beats_bell_345.2.2.2.2.2.2
  simp only [singletCHSH] at hgt
  rw [h11, h12, h21, h22] at hbound
  grind

/-- **Theorem 3b (Near-Tsirelson Rational Witness — 20-21-29 Triple `|S| = 82/29 ≈ 2.8276`):**
    With exact rational unit axes `a₁ = i`, `a₂ = j`, `b₁ = (20/29)i + (21/29)j`,
    `b₂ = (20/29)i - (21/29)j`, conservation-coupled spins achieve `|S| = 82/29` and
    `S² = 6724/841` (only `4/841 ≈ 0.00476` below Tsirelson's exact ceiling `8`). -/
theorem spooky_beats_bell_20_21_29 :
    UnitDir qI ∧ UnitDir qJ ∧ UnitDir dir202129Pos ∧ UnitDir dir202129Neg ∧
    singletCHSH qI qJ dir202129Pos dir202129Neg = -(82 / 29) ∧
    ratAbs (singletCHSH qI qJ dir202129Pos dir202129Neg) = 82 / 29 ∧
    2 < ratAbs (singletCHSH qI qJ dir202129Pos dir202129Neg) ∧
    singletCHSH qI qJ dir202129Pos dir202129Neg * singletCHSH qI qJ dir202129Pos dir202129Neg =
      6724 / 841 := by
  have hb1 : UnitDir dir202129Pos := by
    refine ⟨rfl, ?_⟩; simp only [qNorm2, qDot, dir202129Pos]; grind
  have hb2 : UnitDir dir202129Neg := by
    refine ⟨rfl, ?_⟩; simp only [qNorm2, qDot, dir202129Neg]; grind
  have hS : singletCHSH qI qJ dir202129Pos dir202129Neg = -(82 / 29) := by
    simp only [singletCHSH, chshVal, singlet_corr_eq_neg_dot, qDot, qI, qJ,
      dir202129Pos, dir202129Neg]
    grind
  have habs : ratAbs (singletCHSH qI qJ dir202129Pos dir202129Neg) = 82 / 29 := by
    rw [hS]; unfold ratAbs; split <;> grind
  exact ⟨unitDir_qI, unitDir_qJ, hb1, hb2, hS, habs, by rw [habs]; grind, by rw [hS]; grind⟩

/-- Exact 3D Cauchy–Schwarz directly from `Kernel.Algebra.qNorm2_qCross` (`‖a × v‖² ≥ 0`). -/
theorem qDot_cauchy_schwarz_3d {a v : QuatQ} (ha : PureIm a) (hv : PureIm v) :
    qDot a v * qDot a v ≤ qNorm2 a * qNorm2 v := by
  have hnn : 0 ≤ qNorm2 (qCross a v) := qNorm2_nonneg (qCross a v)
  rw [qNorm2_qCross ha hv] at hnn
  grind

/-- Exact parallelogram identity in `ℍ`: `‖u + v‖² + ‖u - v‖² = 2 ‖u‖² + 2 ‖v‖²`. -/
theorem qNorm2_parallelogram (u v : QuatQ) :
    qNorm2 (qAdd u v) + qNorm2 (qSub u v) = 2 * qNorm2 u + 2 * qNorm2 v := by
  simp only [qNorm2, qDot, qAdd, qSub]
  grind

/-- **Theorem 3c (Exact 4-Line Tsirelson Quantum Ceiling — `S² ≤ 8`):**
    For ALL unit 3D axes `a₁, a₂, b₁, b₂`, `S = singletCHSH a₁ a₂ b₁ b₂` satisfies `S² ≤ 8`!
    Proof: rewrite `S = -(a₁·(b₁+b₂) + a₂·(b₁-b₂))`, apply `(x+y)² ≤ 2(x²+y²)`,
    3D Cauchy–Schwarz via `Kernel.Algebra.qNorm2_qCross`, and the parallelogram identity `‖b₁+b₂‖² + ‖b₁-b₂‖² = 4`. -/
theorem spooky_tsirelson_ceiling {a₁ a₂ b₁ b₂ : QuatQ}
    (ha₁ : UnitDir a₁) (ha₂ : UnitDir a₂) (hb₁ : UnitDir b₁) (hb₂ : UnitDir b₂) :
    let S := singletCHSH a₁ a₂ b₁ b₂
    S * S ≤ 8 := by
  intro S
  have hS : S = -(qDot a₁ (qAdd b₁ b₂) + qDot a₂ (qSub b₁ b₂)) := by
    simp only [S, singletCHSH, chshVal, singlet_corr_eq_neg_dot, qDot, qAdd, qSub]
    grind
  have hadd_im : PureIm (qAdd b₁ b₂) := by simp only [PureIm, qAdd, hb₁.1, hb₂.1]; grind
  have hsub_im : PureIm (qSub b₁ b₂) := by simp only [PureIm, qSub, hb₁.1, hb₂.1]; grind
  have hcs1 : qDot a₁ (qAdd b₁ b₂) * qDot a₁ (qAdd b₁ b₂) ≤ qNorm2 (qAdd b₁ b₂) := by
    have h := qDot_cauchy_schwarz_3d ha₁.1 hadd_im
    rw [ha₁.2] at h; grind
  have hcs2 : qDot a₂ (qSub b₁ b₂) * qDot a₂ (qSub b₁ b₂) ≤ qNorm2 (qSub b₁ b₂) := by
    have h := qDot_cauchy_schwarz_3d ha₂.1 hsub_im
    rw [ha₂.2] at h; grind
  have hpar : qNorm2 (qAdd b₁ b₂) + qNorm2 (qSub b₁ b₂) = 4 := by
    rw [qNorm2_parallelogram b₁ b₂, hb₁.2, hb₂.2]; grind
  have hsq_sum :
      (qDot a₁ (qAdd b₁ b₂) + qDot a₂ (qSub b₁ b₂)) *
        (qDot a₁ (qAdd b₁ b₂) + qDot a₂ (qSub b₁ b₂)) ≤
      2 * (qDot a₁ (qAdd b₁ b₂) * qDot a₁ (qAdd b₁ b₂) +
           qDot a₂ (qSub b₁ b₂) * qDot a₂ (qSub b₁ b₂)) := by
    have hnn := rat_sq_nonneg (qDot a₁ (qAdd b₁ b₂) - qDot a₂ (qSub b₁ b₂))
    grind
  rw [hS]
  grind

/-- Diagonal xy-plane unit direction `(0, c, s, 0)` for any Pythagorean pair `c² + s² = 1`. -/
def diagDirPos (c s : Rat) : QuatQ := ⟨0, c, s, 0⟩

/-- Mirror xy-plane unit direction `(0, c, -s, 0)` for any Pythagorean pair `c² + s² = 1`. -/
def diagDirNeg (c s : Rat) : QuatQ := ⟨0, c, -s, 0⟩

/-- **Theorem 3d (Exact Rational Diagonal CHSH Defect Identity — Non-Vacuous!):**
    For ANY rational Pythagorean pair `c, s : Rat` with `c² + s² = 1` (e.g. `3/5, 4/5` or
    `21/29, 20/29`), `diagDirPos c s` and `diagDirNeg c s` are exact unit 3D directions,
    `singletCHSH qI qJ (diagDirPos c s) (diagDirNeg c s) = -(2 * (c + s))`, and
      `S² = 4 (c + s)² = 8 - 4 (c - s)²`
    identically — showing the exact quadratic distance `4 (c - s)²` below Tsirelson's ceiling `8`! -/
theorem spooky_diagonal_chsh_defect {c s : Rat} (hunit : c * c + s * s = 1) :
    UnitDir (diagDirPos c s) ∧
    UnitDir (diagDirNeg c s) ∧
    singletCHSH qI qJ (diagDirPos c s) (diagDirNeg c s) = -(2 * (c + s)) ∧
    singletCHSH qI qJ (diagDirPos c s) (diagDirNeg c s) *
      singletCHSH qI qJ (diagDirPos c s) (diagDirNeg c s) = 4 * (c + s) * (c + s) ∧
    singletCHSH qI qJ (diagDirPos c s) (diagDirNeg c s) *
      singletCHSH qI qJ (diagDirPos c s) (diagDirNeg c s) = 8 - 4 * (c - s) * (c - s) := by
  have hb1 : UnitDir (diagDirPos c s) := by
    refine ⟨rfl, ?_⟩
    simp only [qNorm2, qDot, diagDirPos]
    grind
  have hb2 : UnitDir (diagDirNeg c s) := by
    refine ⟨rfl, ?_⟩
    simp only [qNorm2, qDot, diagDirNeg]
    grind
  have hS : singletCHSH qI qJ (diagDirPos c s) (diagDirNeg c s) = -(2 * (c + s)) := by
    simp only [singletCHSH, chshVal, singlet_corr_eq_neg_dot, qDot, qI, qJ,
      diagDirPos, diagDirNeg]
    grind
  refine ⟨hb1, hb2, hS, ?_, ?_⟩
  · rw [hS]; grind
  · rw [hS]; grind

/-- Pell–Silver recurrence `(p₀, q₀) = (1, 1)`, `(p, q) ↦ (p + 2q, p + q)`, generating
    infinitely many near-isosceles Pythagorean triples `(p² + 2pq, 2pq + 2q², p² + 2pq + 2q²)`
    with leg difference `±1` (`(3, 4, 5)`, `(21, 20, 29)`, `(119, 120, 169)`, ...). -/
def pellPair : Nat → Nat × Nat
  | 0     => (1, 1)
  | n + 1 =>
      let pq := pellPair n
      (pq.1 + 2 * pq.2, pq.1 + pq.2)

private theorem pellPair_props (n : Nat) :
    let p : Rat := ((pellPair n).1 : Rat)
    let q : Rat := ((pellPair n).2 : Rat)
    (p * p - 2 * q * q) * (p * p - 2 * q * q) = 1 ∧
    1 ≤ (pellPair n).1 ∧
    n + 1 ≤ (pellPair n).2 := by
  induction n with
  | zero =>
      dsimp only [pellPair]
      refine ⟨by grind, by omega, by omega⟩
  | succ k ih =>
      rcases ih with ⟨hpell, hp1, hqk⟩
      dsimp only [pellPair]
      have hcast1 : (((pellPair k).1 + 2 * (pellPair k).2 : Nat) : Rat) =
          ((pellPair k).1 : Rat) + 2 * ((pellPair k).2 : Rat) := by
        rw [Rat.natCast_add, Rat.natCast_mul]
        have h2 : ((2 : Nat) : Rat) = 2 := by decide
        rw [h2]
      have hcast2 : (((pellPair k).1 + (pellPair k).2 : Nat) : Rat) =
          ((pellPair k).1 : Rat) + ((pellPair k).2 : Rat) := by
        rw [Rat.natCast_add]
      refine ⟨?_, by omega, by omega⟩
      rw [hcast1, hcast2]
      grind

/-- **Theorem 3e (Constructive Rational Convergence to Tsirelson's Ceiling `S² = 8`):**
    Because `√2 ∉ ℚ`, no rational unit axes attain `S² = 8` exactly; instead, for EVERY
    tolerance `ε > 0`, the Pell–Silver Pythagorean sequence explicitly constructs rational
    unit axes `b₁, b₂` with `8 - ε < (singletCHSH qI qJ b₁ b₂)² < 8`! -/
theorem spooky_tsirelson_rat_approach {ε : Rat} (hε : 0 < ε) :
    ∃ b₁ b₂ : QuatQ,
      UnitDir b₁ ∧ UnitDir b₂ ∧
      8 - ε < singletCHSH qI qJ b₁ b₂ * singletCHSH qI qJ b₁ b₂ ∧
      singletCHSH qI qJ b₁ b₂ * singletCHSH qI qJ b₁ b₂ < 8 := by
  rcases archimedean_nat (4 / ε) with ⟨n, hn⟩
  rcases pellPair_props n with ⟨hpell, hp1, hqn⟩
  let p : Rat := ((pellPair n).1 : Rat)
  let q : Rat := ((pellPair n).2 : Rat)
  let a : Rat := p * p + 2 * p * q
  let b : Rat := 2 * p * q + 2 * q * q
  let h : Rat := p * p + 2 * p * q + 2 * q * q
  have hp_ge1 : (1 : Rat) ≤ p := by
    have := Rat.natCast_le_natCast.mpr hp1
    have h1 : ((1 : Nat) : Rat) = 1 := by decide
    simpa [p, h1] using this
  have hq_ge : ((n + 1 : Nat) : Rat) ≤ q := Rat.natCast_le_natCast.mpr hqn
  have hn_lt_q : (n : Rat) < q := by
    have hlt : (n : Rat) < ((n + 1 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr (Nat.lt_succ_self n)
    grind
  have hq_ge1 : (1 : Rat) ≤ q := by
    have : ((1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have h1 : ((1 : Nat) : Rat) = 1 := by decide
    grind
  have h_ge_q : q ≤ h := by
    have hp2 : 0 ≤ p * p := rat_sq_nonneg p
    have hq2 : 0 ≤ q * q := rat_sq_nonneg q
    have hpq : q ≤ p * q := by
      have hm := Rat.mul_le_mul_of_nonneg_right hp_ge1 (by grind : (0 : Rat) ≤ q)
      grind
    simp only [h]
    grind
  have h_pos : (0 : Rat) < h := by grind
  have h_ge1 : (1 : Rat) ≤ h := by grind
  have h_ne0 : h ≠ 0 := by grind
  have hh_ge_h : h ≤ h * h := by
    have hm := Rat.mul_le_mul_of_nonneg_right h_ge1 (by grind : (0 : Rat) ≤ h)
    grind
  have h4_lt_eps_hh : 4 < ε * (h * h) := by
    have h4_lt_eps_n : 4 < ε * (n : Rat) := by
      have hm := Rat.mul_lt_mul_of_pos_left hn hε
      have hc : ε * (4 / ε) = 4 := by grind
      rwa [hc] at hm
    have h_gt_n : (n : Rat) < h * h := by grind
    have hm := Rat.mul_lt_mul_of_pos_left h_gt_n hε
    grind
  have hdef_lt_eps : 4 / (h * h) < ε := by
    have hhh_pos : (0 : Rat) < h * h := Rat.mul_pos h_pos h_pos
    exact (rat_div_lt_iff hhh_pos).mpr (by grind)
  have hdef_pos : (0 : Rat) < 4 / (h * h) :=
    rat_div_pos (by grind) (Rat.mul_pos h_pos h_pos)
  have hunit : (a / h) * (a / h) + (b / h) * (b / h) = 1 := by
    have hpyth : a * a + b * b = h * h := by simp only [a, b, h]; grind
    grind
  rcases spooky_diagonal_chsh_defect hunit with ⟨hb1, hb2, _, _, hS2⟩
  have hdiff_sq : (a / h - b / h) * (a / h - b / h) = 1 / (h * h) := by
    have hab : a - b = p * p - 2 * q * q := by simp only [a, b]; grind
    have hsq1 : (a - b) * (a - b) = 1 := by rw [hab]; exact hpell
    grind
  have hS2_exact :
      singletCHSH qI qJ (diagDirPos (a / h) (b / h)) (diagDirNeg (a / h) (b / h)) *
        singletCHSH qI qJ (diagDirPos (a / h) (b / h)) (diagDirNeg (a / h) (b / h)) =
      8 - 4 / (h * h) := by
    have h4 : 4 * (a / h - b / h) * (a / h - b / h) =
        4 * ((a / h - b / h) * (a / h - b / h)) := by grind
    rw [hS2, h4, hdiff_sq]
    grind
  exact ⟨diagDirPos (a / h) (b / h), diagDirNeg (a / h) (b / h),
    hb1, hb2, by rw [hS2_exact]; grind, by rw [hS2_exact]; grind⟩

-- =====================================================================
-- 4. EXACT NO-SIGNALING & FLAT-SPACE GLOBAL-"NOW" CAUSAL CONSISTENCY
-- =====================================================================

/-- **Theorem 4a (Exact No-Signaling at Bob's Detector):**
    For ALL detector settings `a, b`, Bob's marginal probabilities for `+1` and `-1` are
    strictly `1/2`, 100% independent of Alice's remote axis `a`. -/
theorem spooky_no_signaling_bob (a b : QuatQ) :
    pPP a b + pMP a b = 1 / 2 ∧ pPM a b + pMM a b = 1 / 2 := by
  rw [pPP_eq, pPM_eq, pMP_eq, pMM_eq]
  grind

/-- **Theorem 4b (Exact No-Signaling at Alice's Detector):**
    For ALL detector settings `a, b`, Alice's marginal probabilities for `+1` and `-1` are
    strictly `1/2`, 100% independent of Bob's remote axis `b`. -/
theorem spooky_no_signaling_alice (a b : QuatQ) :
    pPP a b + pPM a b = 1 / 2 ∧ pMP a b + pMM a b = 1 / 2 := by
  rw [pPP_eq, pPM_eq, pMP_eq, pMM_eq]
  grind

theorem spooky_no_signaling_bob_indep (a₁ a₂ b : QuatQ) :
    pPP a₁ b + pMP a₁ b = pPP a₂ b + pMP a₂ b ∧
    pPM a₁ b + pMM a₁ b = pPM a₂ b + pMM a₂ b := by
  rw [(spooky_no_signaling_bob a₁ b).1, (spooky_no_signaling_bob a₂ b).1,
      (spooky_no_signaling_bob a₁ b).2, (spooky_no_signaling_bob a₂ b).2]
  exact ⟨rfl, rfl⟩

theorem spooky_no_signaling_alice_indep (a b₁ b₂ : QuatQ) :
    pPP a b₁ + pPM a b₁ = pPP a b₂ + pPM a b₂ ∧
    pMP a b₁ + pMM a b₁ = pMP a b₂ + pMM a b₂ := by
  rw [(spooky_no_signaling_alice a b₁).1, (spooky_no_signaling_alice a b₂).1,
      (spooky_no_signaling_alice a b₁).2, (spooky_no_signaling_alice a b₂).2]
  exact ⟨rfl, rfl⟩

/-- An event in flat 3D space (`ToN.Physics.Space`): global flat-space time `t` + 3D point `pos`. -/
structure FlatEvent where
  t   : Rat
  pos : QuatQ

/-- Allowed causal step in flat `ToN.Physics.Space`:
    either strictly forward in global time (`e₁.t < e₂.t`),
    OR instantaneous across distinct flat-space points at the same global "now"
    (`e₁.t = e₂.t ∧ e₁.pos ≠ e₂.pos`). -/
def CausalStep (e₁ e₂ : FlatEvent) : Prop :=
  e₁.t < e₂.t ∨ (e₁.t = e₂.t ∧ e₁.pos ≠ e₂.pos)

/-- Multi-step causal chain built from zero or more allowed `CausalStep` links. -/
inductive CausalChain : FlatEvent → FlatEvent → Prop where
  | refl (e : FlatEvent) : CausalChain e e
  | step {e₁ e₂ e₃ : FlatEvent} :
      CausalStep e₁ e₂ → CausalChain e₂ e₃ → CausalChain e₁ e₃

/-- **Theorem 4c (`ToN.Physics.Space` `SE(3)` Invariance of Causal Links):**
    Every rigid spatial motion `ToN.Physics.Space.rigidAct u tr` (`u ∈ S³`) preserves `CausalStep`
    identically via `ToN.Physics.Space.distSq_rigidAct` and `ToN.Physics.Space.distSq_eq_zero_iff`. -/
theorem causalStep_rigidAct_invariant {u : QuatQ} (hu : qNorm2 u = 1) (tr : QuatQ)
    {e₁ e₂ : FlatEvent} :
    CausalStep ⟨e₁.t, rigidAct u tr e₁.pos⟩ ⟨e₂.t, rigidAct u tr e₂.pos⟩ ↔
      CausalStep e₁ e₂ := by
  unfold CausalStep
  have hinj : rigidAct u tr e₁.pos = rigidAct u tr e₂.pos ↔ e₁.pos = e₂.pos := by
    rw [← distSq_eq_zero_iff, distSq_rigidAct hu, distSq_eq_zero_iff]
  constructor
  · rintro (hlt | ⟨heq, hne⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fun h => hne (hinj.mpr h)⟩
  · rintro (hlt | ⟨heq, hne⟩)
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, fun h => hne (hinj.mp h)⟩

/-- **Theorem 4d (Global-"Now" Causal Monotonicity):**
    NO chain combining forward-in-time signals and instantaneous flat-space conservation links
    can EVER travel backward in global time (`e₁.t ≤ e₂.t`). -/
theorem flat_space_causal_monotone {e₁ e₂ : FlatEvent} (h : CausalChain e₁ e₂) :
    e₁.t ≤ e₂.t := by
  induction h with
  | refl e => grind
  | step hstep _ ih =>
      rcases hstep with hlt | ⟨heq, _⟩ <;> grind

/-- **Theorem 4e (Zero Time-Travel Paradoxes in Flat `ToN.Physics.Space`):**
    Any causal chain containing at least one strictly forward-in-time step (`e₁.t < e₂.t`
    followed by any `CausalChain e₂ e₃`) strictly advances global time (`e₁.t < e₃.t`) and
    can NEVER loop back to `e₁` (`e₃ ≠ e₁`) — zero grandfather-paradox closed causal loops! -/
theorem flat_space_no_time_travel_loop {e₁ e₂ e₃ : FlatEvent}
    (hstep : e₁.t < e₂.t) (hchain : CausalChain e₂ e₃) :
    e₁.t < e₃.t ∧ e₃ ≠ e₁ := by
  have hle : e₂.t ≤ e₃.t := flat_space_causal_monotone hchain
  have hlt : e₁.t < e₃.t := by grind
  refine ⟨hlt, ?_⟩
  intro heq
  subst heq
  grind

/-- **Theorem 4f (Why Moving Clocks Misread a Global "Now" as a Time Jump — `ToN.Physics.Space` Bridge):**
    For two simultaneous flat-space events `(t, x₁)` and `(t, x₂)`, a moving ship's
    light-synced clock coordinate `ToN.Physics.Space.lorentzT` assigns the apparent coordinate offset
    `lorentzT(t, x₂) - lorentzT(t, x₁) = -v (x₂ - x₁) / (r c²)` — purely an artifact of
    light-flash desynchronization (`ToN.Physics.Space.light_sync_desync_exact`), NOT backward travel
    in flat space's global time `t`! -/
theorem lorentzT_apparent_offset_of_global_now {c v r : Rat} (h : ClockFactor c v r)
    (t x₁ x₂ : Rat) :
    lorentzT c v r t x₂ - lorentzT c v r t x₁ = -(v * (x₂ - x₁)) / (r * c * c) := by
  have hc0 : c ≠ 0 := clockFactor_c_ne_zero h
  have hr0 : r ≠ 0 := clockFactor_r_ne_zero h
  unfold lorentzT
  grind

-- =====================================================================
-- 5. UNIFIED WITH `Kernel.Rules` (`spookyRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying the local Bell–CHSH wall, constructive Bell violation,
    Tsirelson's quantum ceiling `S² ≤ 8`, exact no-signaling, and flat-space
    global-"now" causal acyclicity inside `Kernel.Rules.RuleSystem`. -/
inductive SpookyJudgment where
  | localWall   : Nat → (Nat → Rat) → (Nat → Rat) → (Nat → Rat) → (Nat → Rat) → (Nat → Rat) →
                    SpookyJudgment
  | beatsBell   : QuatQ → QuatQ → QuatQ → QuatQ → SpookyJudgment
  | tsirelson   : QuatQ → QuatQ → QuatQ → QuatQ → SpookyJudgment
  | noSignal    : QuatQ → QuatQ → SpookyJudgment
  | causalOrder : FlatEvent → FlatEvent → FlatEvent → SpookyJudgment

inductive SpookyRuleId where
  | localBellWall    : SpookyRuleId
  | singletBeatsBell : SpookyRuleId
  | tsirelsonCeiling : SpookyRuleId
  | noSignaling      : SpookyRuleId
  | flatSpaceAcyclic : SpookyRuleId
  deriving DecidableEq, Repr

abbrev spookyRuleSystem : Kernel.Rules.RuleSystem.{0, 0} SpookyJudgment where
  Id := SpookyRuleId
  step
    | .localBellWall =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (N : Nat) (w A₁ A₂ B₁ B₂ : Nat → Rat),
            (∀ i, i < N → 0 ≤ w i) ∧ sumFirst w N = 1 ∧
            (∀ i, i < N → IsSpinSign (A₁ i)) ∧ (∀ i, i < N → IsSpinSign (A₂ i)) ∧
            (∀ i, i < N → IsSpinSign (B₁ i)) ∧ (∀ i, i < N → IsSpinSign (B₂ i)) ∧
            j = .localWall N w A₁ A₂ B₁ B₂
    | .singletBeatsBell =>
        Kernel.Rules.axiomSchemaRule fun j =>
          j = .beatsBell qI qJ dir345Pos dir345Neg
    | .tsirelsonCeiling =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (a₁ a₂ b₁ b₂ : QuatQ),
            UnitDir a₁ ∧ UnitDir a₂ ∧ UnitDir b₁ ∧ UnitDir b₂ ∧
            j = .tsirelson a₁ a₂ b₁ b₂
    | .noSignaling =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (a b : QuatQ), j = .noSignal a b
    | .flatSpaceAcyclic =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (e₁ e₂ e₃ : FlatEvent),
            e₁.t < e₂.t ∧ CausalChain e₂ e₃ ∧ j = .causalOrder e₁ e₂ e₃

/-- **Theorem 5a (Soundness of `spookyRuleSystem`):**
    Every derivable judgment in `spookyRuleSystem` holds as a machine-verified theorem! -/
theorem spookyRuleSystem_sound {j : SpookyJudgment}
    (hd : Kernel.Rules.Derives spookyRuleSystem j) :
    match j with
    | .localWall N w A₁ A₂ B₁ B₂ =>
        let S := chshVal (localCorr N w A₁ B₁) (localCorr N w A₁ B₂)
                         (localCorr N w A₂ B₁) (localCorr N w A₂ B₂)
        ratAbs S ≤ 2 ∧ S * S ≤ 4
    | .beatsBell a₁ a₂ b₁ b₂ =>
        UnitDir a₁ ∧ UnitDir a₂ ∧ UnitDir b₁ ∧ UnitDir b₂ ∧
        2 < ratAbs (singletCHSH a₁ a₂ b₁ b₂)
    | .tsirelson a₁ a₂ b₁ b₂ =>
        singletCHSH a₁ a₂ b₁ b₂ * singletCHSH a₁ a₂ b₁ b₂ ≤ 8
    | .noSignal a b =>
        (pPP a b + pMP a b = 1 / 2 ∧ pPM a b + pMM a b = 1 / 2) ∧
        (pPP a b + pPM a b = 1 / 2 ∧ pMP a b + pMM a b = 1 / 2)
    | .causalOrder e₁ _ e₃ =>
        e₁.t < e₃.t ∧ e₃ ≠ e₁ := by
  induction hd with
  | step i h _ _ =>
      cases i with
      | localBellWall =>
          rcases h with ⟨_, N, w, A₁, A₂, B₁, B₂, hw_nn, hw_sum, hA₁, hA₂, hB₁, hB₂, rfl⟩
          exact local_chsh_mixture_bound hw_nn hw_sum hA₁ hA₂ hB₁ hB₂
      | singletBeatsBell =>
          rcases h with ⟨_, rfl⟩
          have hb := spooky_beats_bell_345
          exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.2.2⟩
      | tsirelsonCeiling =>
          rcases h with ⟨_, a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, rfl⟩
          exact spooky_tsirelson_ceiling ha₁ ha₂ hb₁ hb₂
      | noSignaling =>
          rcases h with ⟨_, a, b, rfl⟩
          exact ⟨spooky_no_signaling_bob a b, spooky_no_signaling_alice a b⟩
      | flatSpaceAcyclic =>
          rcases h with ⟨_, e₁, e₂, e₃, hlt, hchain, rfl⟩
          exact flat_space_no_time_travel_loop hlt hchain

theorem spookyRuleSystem_localBellWall_derives {N : Nat} {w A₁ A₂ B₁ B₂ : Nat → Rat}
    (hw_nn : ∀ i, i < N → 0 ≤ w i) (hw_sum : sumFirst w N = 1)
    (hA₁ : ∀ i, i < N → IsSpinSign (A₁ i)) (hA₂ : ∀ i, i < N → IsSpinSign (A₂ i))
    (hB₁ : ∀ i, i < N → IsSpinSign (B₁ i)) (hB₂ : ∀ i, i < N → IsSpinSign (B₂ i)) :
    Kernel.Rules.Derives spookyRuleSystem (.localWall N w A₁ A₂ B₁ B₂) :=
  Kernel.Rules.Derives.step (S := spookyRuleSystem) .localBellWall
    ⟨rfl, N, w, A₁, A₂, B₁, B₂, hw_nn, hw_sum, hA₁, hA₂, hB₁, hB₂, rfl⟩
    (fun _ hp => False.elim hp)

theorem spookyRuleSystem_singletBeatsBell_derives :
    Kernel.Rules.Derives spookyRuleSystem (.beatsBell qI qJ dir345Pos dir345Neg) :=
  Kernel.Rules.Derives.step (S := spookyRuleSystem) .singletBeatsBell
    ⟨rfl, rfl⟩ (fun _ hp => False.elim hp)

theorem spookyRuleSystem_tsirelsonCeiling_derives {a₁ a₂ b₁ b₂ : QuatQ}
    (ha₁ : UnitDir a₁) (ha₂ : UnitDir a₂) (hb₁ : UnitDir b₁) (hb₂ : UnitDir b₂) :
    Kernel.Rules.Derives spookyRuleSystem (.tsirelson a₁ a₂ b₁ b₂) :=
  Kernel.Rules.Derives.step (S := spookyRuleSystem) .tsirelsonCeiling
    ⟨rfl, a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, rfl⟩ (fun _ hp => False.elim hp)

theorem spookyRuleSystem_noSignaling_derives (a b : QuatQ) :
    Kernel.Rules.Derives spookyRuleSystem (.noSignal a b) :=
  Kernel.Rules.Derives.step (S := spookyRuleSystem) .noSignaling
    ⟨rfl, a, b, rfl⟩ (fun _ hp => False.elim hp)

theorem spookyRuleSystem_flatSpaceAcyclic_derives {e₁ e₂ e₃ : FlatEvent}
    (hlt : e₁.t < e₂.t) (hchain : CausalChain e₂ e₃) :
    Kernel.Rules.Derives spookyRuleSystem (.causalOrder e₁ e₂ e₃) :=
  Kernel.Rules.Derives.step (S := spookyRuleSystem) .flatSpaceAcyclic
    ⟨rfl, e₁, e₂, e₃, hlt, hchain, rfl⟩ (fun _ hp => False.elim hp)

/-- **Theorem 5b (Strict Independence of `localBellWall`):** -/
theorem spookyRuleSystem_localBellWall_independent :
    Kernel.Rules.Independent spookyRuleSystem .localBellWall := by
  let w1 : Nat → Rat := fun _ => 1
  have hw_nn : ∀ i, i < 1 → 0 ≤ w1 i := fun _ _ => by simp only [w1]; grind
  have hw_sum : sumFirst w1 1 = 1 := by simp only [sumFirst, w1]; grind
  have h1 : ∀ i, i < 1 → IsSpinSign (w1 i) := fun _ _ => Or.inl rfl
  refine ⟨.localWall 1 w1 w1 w1 w1 w1,
          spookyRuleSystem_localBellWall_derives hw_nn hw_sum h1 h1 h1 h1, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | localBellWall =>
          exact r.property hr
      | singletBeatsBell =>
          rw [hr] at hstep; rcases hstep with ⟨_, heq⟩; cases heq
      | tsirelsonCeiling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | noSignaling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | flatSpaceAcyclic =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5c (Strict Independence of `singletBeatsBell`):** -/
theorem spookyRuleSystem_singletBeatsBell_independent :
    Kernel.Rules.Independent spookyRuleSystem .singletBeatsBell := by
  refine ⟨.beatsBell qI qJ dir345Pos dir345Neg,
          spookyRuleSystem_singletBeatsBell_derives, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | localBellWall =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | singletBeatsBell =>
          exact r.property hr
      | tsirelsonCeiling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | noSignaling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | flatSpaceAcyclic =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5d (Strict Independence of `tsirelsonCeiling`):** -/
theorem spookyRuleSystem_tsirelsonCeiling_independent :
    Kernel.Rules.Independent spookyRuleSystem .tsirelsonCeiling := by
  refine ⟨.tsirelson qI qJ qI qJ,
          spookyRuleSystem_tsirelsonCeiling_derives unitDir_qI unitDir_qJ unitDir_qI unitDir_qJ, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | localBellWall =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | singletBeatsBell =>
          rw [hr] at hstep; rcases hstep with ⟨_, heq⟩; cases heq
      | tsirelsonCeiling =>
          exact r.property hr
      | noSignaling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | flatSpaceAcyclic =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5e (Strict Independence of `noSignaling`):** -/
theorem spookyRuleSystem_noSignaling_independent :
    Kernel.Rules.Independent spookyRuleSystem .noSignaling := by
  refine ⟨.noSignal qI qJ, spookyRuleSystem_noSignaling_derives qI qJ, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | localBellWall =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | singletBeatsBell =>
          rw [hr] at hstep; rcases hstep with ⟨_, heq⟩; cases heq
      | tsirelsonCeiling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | noSignaling =>
          exact r.property hr
      | flatSpaceAcyclic =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5f (Strict Independence of `flatSpaceAcyclic`):** -/
theorem spookyRuleSystem_flatSpaceAcyclic_independent :
    Kernel.Rules.Independent spookyRuleSystem .flatSpaceAcyclic := by
  let e1 : FlatEvent := ⟨0, qZero⟩
  let e2 : FlatEvent := ⟨1, qI⟩
  let e3 : FlatEvent := ⟨1, qJ⟩
  have hstep : CausalStep e2 e3 :=
    Or.inr ⟨rfl, by
      intro h
      have hx := congrArg QuatQ.x h
      simp only [e2, e3, qI, qJ] at hx
      grind⟩
  have hchain : CausalChain e2 e3 := CausalChain.step hstep (CausalChain.refl e3)
  refine ⟨.causalOrder e1 e2 e3,
          spookyRuleSystem_flatSpaceAcyclic_derives (by simp only [e1, e2]; grind) hchain, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | localBellWall =>
          rw [hr] at hstep
          rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | singletBeatsBell =>
          rw [hr] at hstep; rcases hstep with ⟨_, heq⟩; cases heq
      | tsirelsonCeiling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | noSignaling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | flatSpaceAcyclic =>
          exact r.property hr

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: Local Pre-Snapped `Bool` / `±1` Hidden-Variable Bell–CHSH Wall
#print axioms boolToSpin_isSpinSign
#print axioms local_chsh_deterministic_bound
#print axioms local_chsh_mixture_bound
#print axioms local_bool_hv_bound

-- Section 2: Conservation-Coupled Opposite Spins (`Kernel.Halting` + `Kernel.Spin`)
#print axioms unitDir_qI
#print axioms unitDir_qJ
#print axioms unitDir_qK
#print axioms unitDir_neg
#print axioms unitDir_spinConj
#print axioms singletPair_opposite
#print axioms singletPair_of_unitDir
#print axioms singletPair_rot_invariant
#print axioms singlet_two_body_torque_balanced
#print axioms spinAgree_eq
#print axioms spinAgree_neg_right
#print axioms pPP_eq
#print axioms pPM_eq
#print axioms pMP_eq
#print axioms pMM_eq
#print axioms unitDir_dot_bound
#print axioms singlet_probs_valid
#print axioms singlet_corr_eq_neg_dot
#print axioms singlet_same_axis_anticorrelated
#print axioms singlet_opposite_axis_correlated
#print axioms qDot_spinConj
#print axioms singlet_corr_rot_invariant

-- Section 3: Constructive Bell Violation & Exact Tsirelson Ceiling (`S² ≤ 8`)
#print axioms spooky_beats_bell_345
#print axioms spooky_rules_out_all_local_hv
#print axioms spooky_beats_bell_20_21_29
#print axioms qDot_cauchy_schwarz_3d
#print axioms qNorm2_parallelogram
#print axioms spooky_tsirelson_ceiling
#print axioms spooky_diagonal_chsh_defect
#print axioms spooky_tsirelson_rat_approach

-- Section 4: Exact No-Signaling & Flat-Space Global-"Now" Causal Consistency
#print axioms spooky_no_signaling_bob
#print axioms spooky_no_signaling_alice
#print axioms spooky_no_signaling_bob_indep
#print axioms spooky_no_signaling_alice_indep
#print axioms causalStep_rigidAct_invariant
#print axioms flat_space_causal_monotone
#print axioms flat_space_no_time_travel_loop
#print axioms lorentzT_apparent_offset_of_global_now

-- Section 5: `Kernel.Rules.RuleSystem` Soundness & Strict Independence
#print axioms spookyRuleSystem_sound
#print axioms spookyRuleSystem_localBellWall_derives
#print axioms spookyRuleSystem_singletBeatsBell_derives
#print axioms spookyRuleSystem_tsirelsonCeiling_derives
#print axioms spookyRuleSystem_noSignaling_derives
#print axioms spookyRuleSystem_flatSpaceAcyclic_derives
#print axioms spookyRuleSystem_localBellWall_independent
#print axioms spookyRuleSystem_singletBeatsBell_independent
#print axioms spookyRuleSystem_tsirelsonCeiling_independent
#print axioms spookyRuleSystem_noSignaling_independent
#print axioms spookyRuleSystem_flatSpaceAcyclic_independent

end ToN.Physics.Spooky
