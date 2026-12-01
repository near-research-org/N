/-
  ToN/physics/Spin.lean — Pillar 9 of the Foundation:
                    Conservation Forces 3D Spin Torque (`3 - 2 = 1`),
                    Coupled N-Spin Conservation Laws & LLG Dissipation,
                    Exact Resolution of 4D Alignment vs. Conservation,
                    and the First Door into PDEs (Spin-Chain Microscope Limit &
                    Hamilton's 3D Nabla `∇² = -Δ`)

  Builds directly on `Kernel.Rules`, `Kernel.Halting`, `Kernel.E`, `Kernel.Numbers`,
  `Kernel.Infinity`, `Kernel.Limits`, and `Kernel.Calculus`.
  Zero proof placeholders, zero custom axioms, zero external dependencies (Lean 4.34.1 core).

  Core Thesis:
    1. Conservation Forces Spin Motion (`3 - 2 = 1` vs. 2D Freezing `2 - 2 = 0`):
       - In the 2D complex plane (`y = z = 0`), two independent conservation laws
         (`v ⊥ s` and `v ⊥ H` with `det(s, H) ≠ 0`) completely FREEZE motion
         (`v = 0`, `freezing_in_2d`).
       - In 3D pure imaginary quaternions (`PureIm q := q.w = 0`), conserving BOTH
         self-energy (`v · s = 0`) AND field alignment (`v · H = 0`) for non-collinear
         `s, H` (`H × s ≠ 0`, equivalently `[H, s] ≠ 0`) leaves EXACTLY ONE degree
         of freedom (`3 - 2 = 1`): every valid velocity MUST be a scalar multiple of
         pure spin torque `H × s = (1/2)[H, s]` (`conservation_forces_cross_torque`,
         `conservation_forces_spin_torque`, with explicit formula
         `λ = ⟨v, [H, s]⟩ / ‖[H, s]‖²`).
       - Verified limit-free inside `Kernel.Analysis.DualQ` (`ε² = 0`): stepping `s` by
         `s + ε·(H × s)` preserves both `‖s‖²` and `s · H` to first order identically
         (`dual_spinStep_conserves_selfEnergy`, `dual_spinStep_conserves_fieldAlignment`).

    2. Coupled N-Spin Universe, All Three Exact Conservation Laws, & LLG Split:
       - For ANY `N : Nat`, ANY symmetric coupling `J i j = J j i`, and ANY spins `s`:
         • Law 1 (Individual Self-Energy): `s_i · spinVel_i = 0` (`spinVel_conserves_selfEnergy`)
         • Law 2 (Total Universe Spin / Newton's 3rd Law): `∑_i spinVel_i = 0`
           (`totalSpin_conserved`) — with Honest Boundary proving asymmetric coupling
           (`J 0 1 ≠ J 1 0`) breaks total-spin conservation (`asymmetric_coupling_breaks_totalSpin`).
         • Law 3 (Total Interaction Energy / Time-Translation Symmetry): exact Taylor
           expansion (`totalEnergy_taylor_exact`), exact gradient identity
           (`dTotalEnergy_eq_neg_sum_field_dot`), and `dTotalEnergy N J s (spinVel N J s) = 0`
           (`dTotalEnergy_spinVel_zero`).
       - Full Landau–Lifshitz–Gilbert (LLG) conservative/dissipative split:
         Gilbert damping `s_i × (H_i × s_i)` STILL keeps every spin on its sphere
         (`llgVel_conserves_selfEnergy`) while dissipating total interaction energy at
         exact rate `dE/dt = -α ∑ ‖H_i × s_i‖² ≤ 0` (`dTotalEnergy_llg`), strictly negative
         for `α > 0` unless every spin aligns with its local field
         (`dTotalEnergy_llg_eq_zero_iff`).
       - Trajectory-level bridge to `Kernel.Analysis.const_of_uniform_deriv_zero`:
         any uniformly differentiable spin trajectory with `γ(t) · γ'(t) = 0` on `[a, b]`
         conserves `‖γ(b)‖² = ‖γ(a)‖²` identically (`spin_traj_conserves_norm2`).

    3. Exact Resolution of `N/FTN.lean`'s 4D Alignment vs. Conservation Mystery:
       - For 4D unit spins `q_i ∈ S³` with total field `Q = ∑ q_j`, reaction `r`,
         angular velocity `ω_i = Im(r · Q · conj(q_i))`, and velocity `q̇_i = ω_i · q_i`:
         • Tangent to `S³` ALWAYS (`stateVel4_tangent`).
         • `r = 1` strictly GROWS `‖Q‖²` at exact rate `2 ∑ ‖ω_i‖² ≥ 0`
           (`r_one_dTotalNorm2_eq`, `r_one_dTotalNorm2_strict_pos`): dissipative 4D
           phase-locking, NOT energy conservation!
         • Any pure imaginary reaction `r` (`r.w = 0`, including `r = i`) conserves
           `‖q₀ + q₁‖²` identically at `N = 2` for ALL unit spins
           (`pureIm_reaction_conserves_two_body`, `r_i_conserves_two_body`), yet
           EXPLICITLY BREAKS at `N = 3` (`q₀ = 1, q₁ = 1, q₂ = i`, `r = i` gives
           `d/dt ‖Q‖² = 4 ≠ 0`, `r_i_breaks_three_body`)!

    4. First Door into PDEs — 1D Spin-Chain Microscope Limit & Hamilton's 3D Nabla (`∇² = -Δ`):
       - 1D nearest-neighbor chain (`chainJ_sym`, `localField_chainJ_interior`): for EVERY
         polynomial `P`, the centered second difference `(P(x+h) - 2P(x) + P(x-h))/h²`
         converges under `Kernel.Analysis.LimAt` to `P''(x)` (`secondDiff_limAt_eq_secondDeriv`).
       - For EVERY polynomial 3D spin field `S(x)`, the discrete spin-chain torque converges
         to the exact nonlinear **Landau–Lifshitz PDE** RHS `S''(x) × S(x)`
         (`spinChain_limAt_landauLifshitz`), conserving `S(x) · (S''(x) × S(x)) = 0`
         (`landauLifshitz_conserves_norm2`).
       - On 3D multivariable polynomial quaternion fields `QField3` (with genuine Microscope
         partial derivatives `evalPoly3_hasDerivAt_x/y/z` and Clairaut symmetry):
         Hamilton's single 3D operator `∇ = i ∂_x + j ∂_y + k ∂_z` unifies `grad`, `div`,
         and `curl` (`nabla_scalar_eq_grad`, `nabla_pureVec_eq_neg_div_add_curl`), obeys
         **`∇² = -Δ`** (`nabla_sq_eq_neg_laplacian`), and yields **`div(curl F) = 0`**,
         **`curl(grad φ) = 0`**, and **`div(grad φ) = Δ φ`** as immediate 3-line corollaries!

    5. Integration with `Kernel.Rules` (`spinRuleSystem`) & Full `#print axioms` Audit:
       - `spinRuleSystem_sound` and strict `Kernel.Rules.Independent` proofs for all five
         core spin/PDE rules.
-/

import Kernel

set_option autoImplicit false

namespace ToN.Physics.Spin

open Kernel.Algebra
open Kernel.Analysis
open Kernel.Conservation


-- =====================================================================
-- 1. CONSERVATION FORCES SPIN MOTION (`3 - 2 = 1` IN 3D vs. 2D FREEZING)
-- =====================================================================

/-- **Theorem 1a (2D Freezing Contrast — `2 - 2 = 0`):**
    Inside the 2D complex plane (`y = z = 0`), if `s` and `H` are linearly independent
    (`s.w * H.x - s.x * H.w ≠ 0`), then ANY velocity `v` conserving BOTH self-energy
    (`v · s = 0`) AND field alignment (`v · H = 0`) MUST freeze identically (`v = 0`)! -/
theorem freezing_in_2d {s H v : QuatQ}
    (hs : InComplexPlane s) (hH : InComplexPlane H) (hv : InComplexPlane v)
    (hIndep : s.w * H.x - s.x * H.w ≠ 0)
    (hDotS : qDot v s = 0) (hDotH : qDot v H = 0) :
    v = qZero := by
  rcases hs with ⟨hsy, hsz⟩
  rcases hH with ⟨hHy, hHz⟩
  rcases hv with ⟨hvy, hvz⟩
  simp only [qDot, hsy, hsz, hHy, hHz, hvy, hvz] at hDotS hDotH
  have hw_eq : (s.w * H.x - s.x * H.w) * v.w = 0 := by grind
  have hx_eq : (s.w * H.x - s.x * H.w) * v.x = 0 := by grind
  ext <;> simp only [qZero, hvy, hvz] <;> grind

/-- **Theorem 1b (3D Conservation Sufficiency):**
    Every scalar multiple of spin torque `[H, s]` (or `H × s`) on pure 3D vectors
    automatically stays in 3D `Im(ℍ)` AND conserves both `‖s‖²` (`v · s = 0`) and
    field alignment `s · H` (`v · H = 0`). -/
theorem spin_torque_satisfies_conservation {s H : QuatQ} (hs : PureIm s) (hH : PureIm H)
    (lam : Rat) :
    let v := qScale lam (qComm H s)
    PureIm v ∧ qDot v s = 0 ∧ qDot v H = 0 := by
  dsimp only
  rw [qComm_eq_two_qCross hH hs, ← qScale_mul]
  refine ⟨?_, ?_, ?_⟩
  · simp only [qScale, qCross]; grind
  · rw [qDot_scale_left, qDot_qCross_right]; grind
  · rw [qDot_scale_left, qDot_qCross_left]; grind

/-- **Theorem 1c (3D Conservation Forcing — Cross-Product Explicit Formula):**
    In 3D `Im(ℍ)`, if `s` and `H` are non-collinear (`H × s ≠ 0`) and `v` conserves
    both self-energy (`v · s = 0`) and field alignment (`v · H = 0`), then `v` is
    uniquely forced onto the 1D spin-torque line `H × s` with exact coefficient
    `λ = (v · (H × s)) / ‖H × s‖²`! -/
theorem conservation_forces_cross_torque {s H v : QuatQ}
    (hs : PureIm s) (hH : PureIm H) (hv : PureIm v)
    (hNonCol : qCross H s ≠ qZero)
    (hDotS : qDot v s = 0) (hDotH : qDot v H = 0) :
    v = qScale (qDot v (qCross H s) / qNorm2 (qCross H s)) (qCross H s) := by
  let c := qCross H s
  have hcIm : PureIm c := qCross_pureIm H s
  have hvc : qCross v c = qZero := by
    change qCross v (qCross H s) = qZero
    rw [qCross_triple hv hH hs, hDotS, hDotH, qScale_zero, qScale_zero, qSub_self]
  have htriple : qCross c (qCross v c) =
      qSub (qScale (qNorm2 c) v) (qScale (qDot v c) c) := by
    rw [qCross_triple hcIm hv hcIm, qDot_comm c v]
    rfl
  rw [hvc, qCross_zero_right] at htriple
  have hscaled : qScale (qNorm2 c) v = qScale (qDot v c) c := by
    have hw := congrArg QuatQ.w htriple
    have hx := congrArg QuatQ.x htriple
    have hy := congrArg QuatQ.y htriple
    have hz := congrArg QuatQ.z htriple
    simp only [qZero, qSub] at hw hx hy hz
    ext <;> grind
  have hnorm_ne : qNorm2 c ≠ 0 := fun h0 => hNonCol ((qNorm2_eq_zero_iff c).mp h0)
  have hinv : qScale (1 / qNorm2 c) (qScale (qNorm2 c) v) =
      qScale (1 / qNorm2 c) (qScale (qDot v c) c) := congrArg (qScale (1 / qNorm2 c)) hscaled
  rw [← qScale_mul, ← qScale_mul] at hinv
  have hl : (1 / qNorm2 c) * qNorm2 c = 1 := by grind
  have hr : (1 / qNorm2 c) * qDot v c = qDot v c / qNorm2 c := by grind
  rw [hl, qScale_one, hr] at hinv
  exact hinv

/-- **Theorem 1d (3D Conservation Forcing — Commutator Form `3 - 2 = 1`):**
    Conserving self-energy (`v · s = 0`) and field energy (`v · H = 0`) in 3D `Im(ℍ)`
    for non-collinear `s, H` (`[H, s] ≠ 0`) forces `v = λ · [H, s]` with explicit
    unique scalar `λ = (v · [H, s]) / ‖[H, s]‖²`! -/
theorem conservation_forces_spin_torque {s H v : QuatQ}
    (hs : PureIm s) (hH : PureIm H) (hv : PureIm v)
    (hNonCol : qComm H s ≠ qZero)
    (hDotS : qDot v s = 0) (hDotH : qDot v H = 0) :
    v = qScale (qDot v (qComm H s) / qNorm2 (qComm H s)) (qComm H s) := by
  have hcrNe : qCross H s ≠ qZero := (qComm_ne_zero_iff_qCross_ne_zero hH hs).mp hNonCol
  have hcr := conservation_forces_cross_torque hs hH hv hcrNe hDotS hDotH
  have hnorm_ne : qNorm2 (qCross H s) ≠ 0 := fun h0 => hcrNe ((qNorm2_eq_zero_iff _).mp h0)
  rw [qComm_eq_two_qCross hH hs, qDot_scale_right, qNorm2_scale, ← qScale_mul]
  have hcoeff :
      (2 * qDot v (qCross H s)) / ((2 * 2) * qNorm2 (qCross H s)) * 2 =
      qDot v (qCross H s) / qNorm2 (qCross H s) := by grind
  rw [hcoeff]
  exact hcr

/-- Existential + uniqueness packaging of the `3 - 2 = 1` Spin-Torque Forcing Theorem. -/
theorem conservation_forces_spin_torque_unique {s H v : QuatQ}
    (hs : PureIm s) (hH : PureIm H) (hv : PureIm v)
    (hNonCol : qComm H s ≠ qZero)
    (hDotS : qDot v s = 0) (hDotH : qDot v H = 0) :
    ∃ lam : Rat, v = qScale lam (qComm H s) ∧
      ∀ lam' : Rat, v = qScale lam' (qComm H s) → lam' = lam := by
  refine ⟨qDot v (qComm H s) / qNorm2 (qComm H s),
          conservation_forces_spin_torque hs hH hv hNonCol hDotS hDotH, ?_⟩
  intro lam' h'
  have hEq : qScale lam' (qComm H s) =
      qScale (qDot v (qComm H s) / qNorm2 (qComm H s)) (qComm H s) :=
    h'.symm.trans (conservation_forces_spin_torque hs hH hv hNonCol hDotS hDotH)
  have hSubZero :
      qScale (lam' - qDot v (qComm H s) / qNorm2 (qComm H s)) (qComm H s) = qZero := by
    have hw := congrArg QuatQ.w hEq
    have hx := congrArg QuatQ.x hEq
    have hy := congrArg QuatQ.y hEq
    have hz := congrArg QuatQ.z hEq
    simp only [qScale] at hw hx hy hz
    ext <;> simp only [qScale, qZero] <;> grind
  rcases (qScale_eq_zero_iff _ _).mp hSubZero with hdiff | hcomm0
  · grind
  · exact False.elim (hNonCol hcomm0)

-- Infinitesimal `DualQ` Verification (`ε² = 0`, zero limits!):

/-- Dual-number inner product of two `DualQ` tangent states:
    `⟨a + ε·u, b + ε·v⟩ = ⟨a, b⟩ + ε·(⟨a, v⟩ + ⟨u, b⟩)`. -/
def dDot (a b : DualQ) : DualRat :=
  ⟨qDot a.real b.real, qDot a.real b.eps + qDot a.eps b.real⟩

/-- Exact link between `dDot` and `dMul a (dConj b)`: `dDot` IS the scalar `.w` channel! -/
theorem dDot_eq_dMul_dConj_w (a b : DualQ) :
    dDot a b = ⟨(dMul a (dConj b)).real.w, (dMul a (dConj b)).eps.w⟩ := by
  ext <;> simp only [dDot, dMul, dConj, qDot, qMul, qConj, qAdd] <;> grind

/-- **Theorem 1e (Infinitesimal `DualQ` Conservation of Self-Energy & Field Alignment):**
    Stepping `s` to `s + ε·(H × s)` inside `DualQ` (`ε² = 0`) preserves BOTH `‖s‖²`
    (zero `ε`-part in `dNorm2` and `dDot`) AND field alignment `s · H` identically! -/
theorem dual_spinStep_conserves_selfEnergy (H s : QuatQ) :
    dNorm2 ⟨s, qCross H s⟩ = ⟨qScale (qNorm2 s) qOne, qZero⟩ ∧
    dDot ⟨s, qCross H s⟩ ⟨s, qCross H s⟩ = ⟨qNorm2 s, 0⟩ := by
  have hd : qDot s (qCross H s) = 0 := qDot_left_qCross_right s H
  refine ⟨?_, ?_⟩
  · ext1
    · exact qMul_qConj_eq_norm2 s
    · change qAdd (qMul s (qConj (qCross H s))) (qMul (qCross H s) (qConj s)) = qZero
      have hep : qAdd (qMul s (qConj (qCross H s))) (qMul (qCross H s) (qConj s)) =
          qScale (2 * qDot s (qCross H s)) qOne := by
        ext <;> simp only [qAdd, qMul, qConj, qScale, qDot, qOne] <;> grind
      rw [hep, hd]
      have h0 : (2 : Rat) * 0 = 0 := by grind
      rw [h0, qScale_zero]
  · ext
    · rfl
    · simp only [dDot, qDot_comm (qCross H s) s, hd]; grind

theorem dual_spinStep_unit_norm {s : QuatQ} (hs : qNorm2 s = 1) (H : QuatQ) :
    dNorm2 ⟨s, qCross H s⟩ = dOne := by
  rw [(dual_spinStep_conserves_selfEnergy H s).1, hs, qScale_one]
  rfl

theorem dual_spinStep_conserves_fieldAlignment (H s : QuatQ) :
    dDot ⟨s, qCross H s⟩ ⟨H, qZero⟩ = ⟨qDot s H, 0⟩ := by
  ext
  · rfl
  · simp only [dDot, qDot_zero_right, qDot_qCross_left]; grind

-- =====================================================================
-- 2. COUPLED N-SPIN UNIVERSE, ALL THREE EXACT CONSERVATION LAWS,
--    LLG DISSIPATION SPLIT, & TRAJECTORY CONSERVATION BRIDGE
-- =====================================================================

-- Finite-sum helpers extending `Kernel.Analysis.qSumFirst` & `Kernel.Analysis.sumFirst`:

/-- **Honest Boundary (Breaking Symmetry `J 0 1 ≠ J 1 0` Breaks Total-Spin Conservation!):**
    Explicit 2-spin counterexample with one-way coupling `J 0 1 = 1, J 1 0 = 0`,
    `s 0 = i`, `s 1 = j`: total spin derivative equals `-k ≠ 0`! -/
theorem asymmetric_coupling_breaks_totalSpin :
    let J : Nat → Nat → Rat := fun i j => if i = 0 ∧ j = 1 then 1 else 0
    let s : Nat → QuatQ := fun i => if i = 0 then qI else qJ
    AllPureIm 2 s ∧
    qSumFirst (fun i => spinVel 2 J s i) 2 = qNeg qK ∧
    qSumFirst (fun i => spinVel 2 J s i) 2 ≠ qZero := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    dsimp only
    split <;> rfl
  · ext <;> simp only [qSumFirst, spinVel, localField, qCross, qScale, qAdd, qNeg,
      qZero, qI, qJ, qK] <;> grind
  · intro h
    have hz := congrArg QuatQ.z h
    simp only [qSumFirst, spinVel, localField, qCross, qScale, qAdd, qZero, qI, qJ] at hz
    grind

-- Total Interaction Energy & Exact Directional Derivative:

-- Full Landau–Lifshitz–Gilbert (LLG) Conservative vs. Dissipative Split:

/-- Gilbert damping velocity at spin `i`: `s_i × (H_i × s_i)`. -/
def dampingVel (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ) (i : Nat) : QuatQ :=
  qCross (s i) (qCross (localField N J s i) (s i))

/-- Combined Landau–Lifshitz–Gilbert (LLG) velocity:
    `ṡ_i = H_i × s_i + α · (s_i × (H_i × s_i))`. -/
def llgVel (N : Nat) (J : Nat → Nat → Rat) (α : Rat) (s : Nat → QuatQ) (i : Nat) : QuatQ :=
  qAdd (spinVel N J s i) (qScale α (dampingVel N J s i))

theorem dampingVel_pureIm (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ) (i : Nat) :
    PureIm (dampingVel N J s i) := qCross_pureIm _ _

theorem llgVel_pureIm (N : Nat) (J : Nat → Nat → Rat) (α : Rat) (s : Nat → QuatQ) (i : Nat) :
    PureIm (llgVel N J α s i) := by
  simp only [llgVel, qAdd, qScale, spinVel, dampingVel, qCross]; grind

theorem llgVel_zero_damping (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ) (i : Nat) :
    llgVel N J 0 s i = spinVel N J s i := by
  simp only [llgVel, qScale_zero, qAdd_zero_right]

/-- Gilbert damping STILL preserves individual spin self-energy (`s_i · dampingVel_i = 0`)! -/
theorem dampingVel_conserves_selfEnergy (N : Nat) (J : Nat → Nat → Rat)
    (s : Nat → QuatQ) (i : Nat) :
    qDot (s i) (dampingVel N J s i) = 0 :=
  qDot_left_qCross_left (s i) (qCross (localField N J s i) (s i))

/-- **Theorem 2a (Full LLG Preserves Every Individual Spin Sphere for ALL `α`):** -/
theorem llgVel_conserves_selfEnergy (N : Nat) (J : Nat → Nat → Rat) (α : Rat)
    (s : Nat → QuatQ) (i : Nat) :
    qDot (s i) (llgVel N J α s i) = 0 := by
  unfold llgVel
  rw [qDot_add_right, qDot_scale_right,
      spinVel_conserves_selfEnergy, dampingVel_conserves_selfEnergy]
  grind

/-- Exact single-spin dissipation identity: `H · (s × (H × s)) = ‖H × s‖² ≥ 0`. -/
theorem qDot_field_damping_eq_norm2_cross (H s : QuatQ) :
    qDot H (qCross s (qCross H s)) = qNorm2 (qCross H s) := by
  simp only [qDot, qCross, qNorm2]; grind

/-- **Theorem 2b (EXACT LLG ENERGY DISSIPATION LAW):**
    For EVERY `N`, symmetric `J`, and damping `α`:
    `dE/dt = -α · ∑_{i < N} ‖H_i × s_i‖²`.
    Hence `α = 0` is the exact conservative boundary, and `α > 0` dissipates energy
    strictly until every spin aligns with its local field (`H_i × s_i = 0`)! -/
theorem dTotalEnergy_llg (N : Nat) {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    (α : Rat) (s : Nat → QuatQ) :
    dTotalEnergy N J s (llgVel N J α s) =
      -α * sumFirst (fun i => qNorm2 (qCross (localField N J s i) (s i))) N := by
  rw [dTotalEnergy_eq_neg_sum_field_dot N hJ]
  have hsum :
      sumFirst (fun i => qDot (localField N J s i) (llgVel N J α s i)) N =
      α * sumFirst (fun i => qNorm2 (qCross (localField N J s i) (s i))) N := by
    rw [← sumFirst_mul_left]
    apply sumFirst_congr
    intro i _
    unfold llgVel spinVel dampingVel
    rw [qDot_add_right, qDot_scale_right,
        qDot_left_qCross_left (localField N J s i) (s i),
        qDot_field_damping_eq_norm2_cross]
    grind
  rw [hsum]
  grind

theorem dTotalEnergy_llg_nonpos (N : Nat) {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    {α : Rat} (hα : 0 ≤ α) (s : Nat → QuatQ) :
    dTotalEnergy N J s (llgVel N J α s) ≤ 0 := by
  rw [dTotalEnergy_llg N hJ]
  have hnn : 0 ≤ sumFirst (fun i => qNorm2 (qCross (localField N J s i) (s i))) N :=
    sumFirst_nonneg (fun i _ => qNorm2_nonneg _)
  have hprod := Rat.mul_nonneg hα hnn
  grind

theorem dTotalEnergy_llg_eq_zero_iff (N : Nat) {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    {α : Rat} (hα : 0 < α) (s : Nat → QuatQ) :
    dTotalEnergy N J s (llgVel N J α s) = 0 ↔
      ∀ i, i < N → qCross (localField N J s i) (s i) = qZero := by
  rw [dTotalEnergy_llg N hJ]
  have hnn : ∀ i, i < N → 0 ≤ qNorm2 (qCross (localField N J s i) (s i)) :=
    fun i _ => qNorm2_nonneg _
  constructor
  · intro h0 i hi
    have hsum0 : sumFirst (fun k => qNorm2 (qCross (localField N J s k) (s k))) N = 0 := by
      have hαne : α ≠ 0 := by grind
      grind
    have hni0 := (sumFirst_nonneg_eq_zero_iff hnn).mp hsum0 i hi
    exact (qNorm2_eq_zero_iff _).mp hni0
  · intro hall
    have hsum0 : sumFirst (fun k => qNorm2 (qCross (localField N J s k) (s k))) N = 0 :=
      (sumFirst_nonneg_eq_zero_iff hnn).mpr (fun k hk => by rw [hall k hk]; exact (qNorm2_eq_zero_iff qZero).mpr rfl)
    rw [hsum0]; grind

theorem dTotalEnergy_llg_strict_neg (N : Nat) {J : Nat → Nat → Rat} (hJ : SymCoupling J)
    {α : Rat} (hα : 0 < α) (s : Nat → QuatQ)
    (hmis : ∃ i, i < N ∧ qCross (localField N J s i) (s i) ≠ qZero) :
    dTotalEnergy N J s (llgVel N J α s) < 0 := by
  have hle := dTotalEnergy_llg_nonpos N hJ (by grind : (0 : Rat) ≤ α) s
  have hne : dTotalEnergy N J s (llgVel N J α s) ≠ 0 := by
    intro h0
    rcases hmis with ⟨i, hi, hne_i⟩
    exact hne_i ((dTotalEnergy_llg_eq_zero_iff N hJ hα s).mp h0 i hi)
  grind

-- Trajectory-Level Conservation Bridge to `Kernel.Analysis.const_of_uniform_deriv_zero`:

-- =====================================================================
-- 3. EXACT RESOLUTION OF `N/FTN.lean`'s 4D ALIGNMENT vs. CONSERVATION MYSTERY
-- =====================================================================

/-- Total 4D universe spin vector `Q = ∑_{i < N} q_i`. -/
def totalQ4 (N : Nat) (q : Nat → QuatQ) : QuatQ :=
  qSumFirst q N

/-- 4D Spin-Force angular velocity from `N/FTN.lean`: `ω_i = Im(r · Q · conj(q_i))`. -/
def angVel4 (r Q qi : QuatQ) : QuatQ :=
  qIm (qMul (qMul r Q) (qConj qi))

/-- 4D Spin-Force state velocity from `N/FTN.lean`: `q̇_i = ω_i · q_i`. -/
def stateVel4 (r Q qi : QuatQ) : QuatQ :=
  qMul (angVel4 r Q qi) qi

/-- Exact first-order time derivative of `‖Q‖²` along velocities `v`: `2 ⟨Q, ∑ v_i⟩`. -/
def dTotalNorm2_4 (N : Nat) (q v : Nat → QuatQ) : Rat :=
  2 * qDot (totalQ4 N q) (qSumFirst v N)

private theorem qNorm2_add_scale (Q V : QuatQ) (ε : Rat) :
    qNorm2 (qAdd Q (qScale ε V)) =
      qNorm2 Q + ε * (2 * qDot Q V) + (ε * ε) * qNorm2 V := by
  simp only [qNorm2, qDot, qAdd, qScale]
  grind

/-- Exact finite-step Taylor expansion certifying `dTotalNorm2_4` IS the derivative of `‖Q‖²`. -/
theorem totalNorm2_4_taylor_exact (N : Nat) (q v : Nat → QuatQ) (ε : Rat) :
    qNorm2 (totalQ4 N (fun i => qAdd (q i) (qScale ε (v i)))) =
      qNorm2 (totalQ4 N q) + ε * dTotalNorm2_4 N q v + (ε * ε) * qNorm2 (qSumFirst v N) := by
  unfold totalQ4 dTotalNorm2_4
  rw [qSumFirst_add_fn, qSumFirst_scale]
  exact qNorm2_add_scale (qSumFirst q N) (qSumFirst v N) ε

theorem angVel4_pureIm (r Q qi : QuatQ) : PureIm (angVel4 r Q qi) := rfl

/-- Any pure imaginary left multiplier `ω` generates tangent motion on the 4D sphere `S³`:
    `⟨q, ω · q⟩ = 0`! -/
theorem qDot_self_mul_pureIm_left (q : QuatQ) {ω : QuatQ} (hω : PureIm ω) :
    qDot q (qMul ω q) = 0 := by
  simp only [qDot, qMul, hω]; grind

/-- **Theorem 3a (Exact 4D Sphere Tangency):**
    For EVERY reaction `r`, field `Q`, and spin `q_i`, `stateVel4 r Q q_i` is strictly
    orthogonal to `q_i` (`d/dt ‖q_i‖² = 0`). -/
theorem stateVel4_tangent (r Q qi : QuatQ) :
    qDot qi (stateVel4 r Q qi) = 0 :=
  qDot_self_mul_pureIm_left qi (angVel4_pureIm r Q qi)

/-- **Key 4D Adjoint Identity:** for any `Q, q` and pure imaginary `ω`,
    `⟨Q, ω · q⟩ = ⟨Im(Q · conj(q)), ω⟩`. -/
theorem qDot_mul_pureIm_left (Q q : QuatQ) {ω : QuatQ} (hω : PureIm ω) :
    qDot Q (qMul ω q) = qDot (qIm (qMul Q (qConj q))) ω := by
  simp only [qDot, qMul, qIm, qConj, hω]; grind

/-- **Theorem 3b (`r = 1` Alignment Strictly GROWS `‖Q‖²` — Dissipative Phase-Locking!):**
    When `r = qOne`, every spin contributes `⟨Q, q̇_i⟩ = ‖ω_i‖² ≥ 0`, so
    `d/dt ‖Q‖² = 2 ∑_{i < N} ‖ω_i‖² ≥ 0`! -/
theorem r_one_dTotalNorm2_eq (N : Nat) (q : Nat → QuatQ) :
    dTotalNorm2_4 N q (fun i => stateVel4 qOne (totalQ4 N q) (q i)) =
      2 * sumFirst (fun i => qNorm2 (angVel4 qOne (totalQ4 N q) (q i))) N := by
  unfold dTotalNorm2_4
  rw [qDot_qSumFirst_right]
  congr 1
  apply sumFirst_congr
  intro i _
  unfold stateVel4
  rw [qDot_mul_pureIm_left (totalQ4 N q) (q i) (angVel4_pureIm qOne (totalQ4 N q) (q i))]
  unfold angVel4 qNorm2
  rw [qMul_one_left]

theorem r_one_dTotalNorm2_nonneg (N : Nat) (q : Nat → QuatQ) :
    0 ≤ dTotalNorm2_4 N q (fun i => stateVel4 qOne (totalQ4 N q) (q i)) := by
  rw [r_one_dTotalNorm2_eq]
  have hnn := sumFirst_nonneg (f := fun i => qNorm2 (angVel4 qOne (totalQ4 N q) (q i)))
    (n := N) (fun _ _ => qNorm2_nonneg _)
  grind

theorem r_one_dTotalNorm2_eq_zero_iff (N : Nat) (q : Nat → QuatQ) :
    dTotalNorm2_4 N q (fun i => stateVel4 qOne (totalQ4 N q) (q i)) = 0 ↔
      ∀ i, i < N → angVel4 qOne (totalQ4 N q) (q i) = qZero := by
  rw [r_one_dTotalNorm2_eq]
  have hnn : ∀ i, i < N → 0 ≤ qNorm2 (angVel4 qOne (totalQ4 N q) (q i)) :=
    fun _ _ => qNorm2_nonneg _
  constructor
  · intro h0 i hi
    have hs0 : sumFirst (fun k => qNorm2 (angVel4 qOne (totalQ4 N q) (q k))) N = 0 := by grind
    exact (qNorm2_eq_zero_iff _).mp ((sumFirst_nonneg_eq_zero_iff hnn).mp hs0 i hi)
  · intro hall
    have hs0 : sumFirst (fun k => qNorm2 (angVel4 qOne (totalQ4 N q) (q k))) N = 0 :=
      (sumFirst_nonneg_eq_zero_iff hnn).mpr (fun k hk => by rw [hall k hk]; exact (qNorm2_eq_zero_iff qZero).mpr rfl)
    rw [hs0]; grind

theorem r_one_dTotalNorm2_strict_pos (N : Nat) (q : Nat → QuatQ)
    (hmis : ∃ i, i < N ∧ angVel4 qOne (totalQ4 N q) (q i) ≠ qZero) :
    0 < dTotalNorm2_4 N q (fun i => stateVel4 qOne (totalQ4 N q) (q i)) := by
  have hge := r_one_dTotalNorm2_nonneg N q
  have hne : dTotalNorm2_4 N q (fun i => stateVel4 qOne (totalQ4 N q) (q i)) ≠ 0 := by
    intro h0
    rcases hmis with ⟨i, hi, hne_i⟩
    exact hne_i ((r_one_dTotalNorm2_eq_zero_iff N q).mp h0 i hi)
  grind

/-- Explicit 2-spin witness of `r = 1` dissipative growth (`q₀ = 1, q₁ = i ⇒ d/dt ‖Q‖² = 4 > 0`). -/
theorem r_one_two_body_grows :
    let q : Nat → QuatQ := fun i => if i = 0 then qOne else qI
    qNorm2 (q 0) = 1 ∧ qNorm2 (q 1) = 1 ∧
    dTotalNorm2_4 2 q (fun i => stateVel4 qOne (totalQ4 2 q) (q i)) = 4 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [qNorm2, qDot, qOne]; grind
  · simp only [qNorm2, qDot, qI]; grind
  · simp only [dTotalNorm2_4, totalQ4, stateVel4, angVel4, qSumFirst,
      qDot, qMul, qConj, qIm, qAdd, qOne, qI, qZero]
    grind

/-- Algebraic core for 2-body imaginary reaction conservation:
    for ANY pure imaginary `r` and ANY `u`, `⟨Im u, Im(r(1+u))⟩ + ⟨Im ū, Im(r(1+ū))⟩ = 0`. -/
private theorem pureIm_two_body_core {r : QuatQ} (hr : PureIm r) (u : QuatQ) :
    qDot (qIm (qAdd qOne u)) (qIm (qMul r (qAdd qOne u))) +
    qDot (qIm (qAdd (qConj u) qOne)) (qIm (qMul r (qAdd (qConj u) qOne))) = 0 := by
  simp only [qDot, qIm, qAdd, qMul, qConj, qOne, hr]; grind

/-- **Theorem 3c (ANY Pure Imaginary Reaction `r` Conserves `‖q₀ + q₁‖²` at `N = 2`!):**
    For EVERY pure imaginary `r` (`r.w = 0`) and EVERY two unit spins `q₀, q₁ ∈ S³`,
    `d/dt ‖q₀ + q₁‖² = 0` identically! -/
theorem pureIm_reaction_conserves_two_body {r q₀ q₁ : QuatQ}
    (hr : PureIm r) (h0 : qNorm2 q₀ = 1) (h1 : qNorm2 q₁ = 1) :
    let q : Nat → QuatQ := fun i => if i = 0 then q₀ else q₁
    dTotalNorm2_4 2 q (fun i => stateVel4 r (totalQ4 2 q) (q i)) = 0 := by
  dsimp only
  let q : Nat → QuatQ := fun i => if i = 0 then q₀ else q₁
  let Q : QuatQ := totalQ4 2 q
  have h10 : (1 : Nat) ≠ 0 := by omega
  have hQ : Q = qAdd q₀ q₁ := by
    simp only [Q, totalQ4, qSumFirst, q, ite_true, h10, ite_false, qAdd_zero_left]
  let u : QuatQ := qMul q₁ (qConj q₀)
  have hu_conj : qMul q₀ (qConj q₁) = qConj u := by
    have hcc : qConj (qConj q₀) = q₀ := by ext <;> simp only [qConj] <;> grind
    simp only [u, qConj_mul, hcc]
  have hQ0 : qMul Q (qConj q₀) = qAdd qOne u := by
    rw [hQ, qMul_add_left, qMul_qConj_eq_norm2, h0, qScale_one]
  have hQ1 : qMul Q (qConj q₁) = qAdd (qConj u) qOne := by
    rw [hQ, qMul_add_left, hu_conj, qMul_qConj_eq_norm2, h1, qScale_one]
  change 2 * qDot Q (qSumFirst (fun i => stateVel4 r Q (q i)) 2) = 0
  rw [qDot_qSumFirst_right]
  have hsum2 :
      sumFirst (fun i => qDot Q (stateVel4 r Q (q i))) 2 =
      qDot Q (stateVel4 r Q q₀) + qDot Q (stateVel4 r Q q₁) := by
    simp only [sumFirst, q]; grind
  rw [hsum2]
  unfold stateVel4
  rw [qDot_mul_pureIm_left Q q₀ (angVel4_pureIm r Q q₀),
      qDot_mul_pureIm_left Q q₁ (angVel4_pureIm r Q q₁)]
  unfold angVel4
  rw [qMul_assoc r Q (qConj q₀), qMul_assoc r Q (qConj q₁), hQ0, hQ1,
      pureIm_two_body_core hr u]
  grind

/-- Specialization of Theorem 3c to `r = qI`. -/
theorem r_i_conserves_two_body {q₀ q₁ : QuatQ} (h0 : qNorm2 q₀ = 1) (h1 : qNorm2 q₁ = 1) :
    let q : Nat → QuatQ := fun i => if i = 0 then q₀ else q₁
    dTotalNorm2_4 2 q (fun i => stateVel4 qI (totalQ4 2 q) (q i)) = 0 :=
  pureIm_reaction_conserves_two_body rfl h0 h1

/-- **Theorem 3d (EXPLICIT 3-BODY BREAKDOWN OF `r = i` CONSERVATION!):**
    At `N = 3` with unit spins `q₀ = 1, q₁ = 1, q₂ = i` and unit imaginary reaction `r = i`,
    `d/dt ‖Q‖² = 4 ≠ 0`! Two-body conservation for imaginary `r` is an `N = 2` accident,
    whereas 3D symmetric coupled spin dynamics (Section 2) conserves ALL THREE invariants
    for EVERY `N`! -/
theorem r_i_breaks_three_body :
    let q : Nat → QuatQ := fun i => if i = 2 then qI else qOne
    (∀ i, i < 3 → qNorm2 (q i) = 1) ∧
    dTotalNorm2_4 3 q (fun i => stateVel4 qI (totalQ4 3 q) (q i)) = 4 ∧
    dTotalNorm2_4 3 q (fun i => stateVel4 qI (totalQ4 3 q) (q i)) ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i _
    split
    · simp only [qNorm2, qDot, qI]; grind
    · simp only [qNorm2, qDot, qOne]; grind
  · simp only [dTotalNorm2_4, totalQ4, stateVel4, angVel4, qSumFirst,
      qDot, qMul, qConj, qIm, qAdd, qOne, qI, qZero]
    grind
  · simp only [dTotalNorm2_4, totalQ4, stateVel4, angVel4, qSumFirst,
      qDot, qMul, qConj, qIm, qAdd, qOne, qI, qZero]
    grind

-- =====================================================================
-- 4. FIRST DOOR INTO PDEs:
--    4A. DISCRETE 1D SPIN CHAIN → SPATIAL MICROSCOPE LIMIT (LANDAU–LIFSHITZ PDE)
--    4B. HAMILTON'S 3D NABLA OPERATOR (`∇² = -Δ`, `div∘curl = 0`, `curl∘grad = 0`)
-- =====================================================================

-- 4A. Discrete 1D Spin Chain → Spatial Second Derivative & Landau–Lifshitz PDE:

/-- Centered discrete second difference `(f(x + h) - 2 f(x) + f(x - h)) / h²`. -/
def secondDiff (f : Rat → Rat) (x h : Rat) : Rat :=
  (f (x + h) - 2 * f x + f (x - h)) / (h * h)

theorem limAt_neg_arg {f : Rat → Rat} {L : Rat} (hf : LimAt f 0 L) :
    LimAt (fun h => f (-h)) 0 L := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, hmod⟩
  refine ⟨δ, hδ, fun h hpos hlt => ?_⟩
  have h1 : ratAbs (-h - 0) = ratAbs (h - 0) := by
    have hsp : -h - 0 = -(h - 0) := by grind
    rw [hsp, ratAbs_neg]
  exact hmod (-h) (by rw [h1]; exact hpos) (by rw [h1]; exact hlt)

theorem limAt_sub {f g : Rat → Rat} {a L₁ L₂ : Rat}
    (hf : LimAt f a L₁) (hg : LimAt g a L₂) :
    LimAt (fun x => f x - g x) a (L₁ - L₂) := by
  have hneg : LimAt (fun x => -1 * g x) a (-1 * L₂) :=
    limAt_mul (limAt_const (-1) a) hg
  have hadd := limAt_add hf hneg
  refine limAt_congr ⟨1, by grind, fun x _ _ => ?_⟩ (by
    have hL : L₁ + -1 * L₂ = L₁ - L₂ := by grind
    rwa [hL] at hadd)
  grind

/-- **Theorem 4a (Discrete-to-Continuous Spatial Microscope Limit on EVERY Polynomial):**
    For EVERY polynomial `P` and EVERY point `x`, the centered second difference
    `(P(x + h) - 2 P(x) + P(x - h)) / h²` converges under `Kernel.Analysis.LimAt` to
    the exact second derivative `P''(x)`! -/
theorem secondDiff_limAt_eq_secondDeriv (P : List Rat) (x : Rat) :
    LimAt (fun h => secondDiff (evalPoly P) x h) 0 (evalPoly (derivPoly (derivPoly P)) x) := by
  induction P with
  | nil =>
      refine limAt_congr ⟨1, by grind, fun h _ _ => ?_⟩ (limAt_const 0 0)
      simp only [secondDiff, evalPoly]; grind
  | cons c cs ih =>
      have hD : LimAt (fun h => (evalPoly cs (x + h) - evalPoly cs x) / h) 0
          (evalPoly (derivPoly cs) x) :=
        limit_poly_eq_derivPoly cs x
      have hDneg : LimAt (fun h => (evalPoly cs (x + -h) - evalPoly cs x) / (-h)) 0
          (evalPoly (derivPoly cs) x) :=
        limAt_neg_arg (f := fun h => (evalPoly cs (x + h) - evalPoly cs x) / h) hD
      have hcomb :
          LimAt (fun h =>
            x * secondDiff (evalPoly cs) x h +
            ((evalPoly cs (x + h) - evalPoly cs x) / h +
             (evalPoly cs (x + -h) - evalPoly cs x) / (-h))) 0
            (x * evalPoly (derivPoly (derivPoly cs)) x +
             (evalPoly (derivPoly cs) x + evalPoly (derivPoly cs) x)) :=
        limAt_add (limAt_mul (limAt_const x 0) ih) (limAt_add hD hDneg)
      have hlim_eq :
          x * evalPoly (derivPoly (derivPoly cs)) x +
          (evalPoly (derivPoly cs) x + evalPoly (derivPoly cs) x) =
          evalPoly (derivPoly (derivPoly (c :: cs))) x := by
        have h2 := evalPoly_iterDerivPoly_cons 1 c cs x
        simp only [iterDerivPoly] at h2
        have htwo : ((2 : Nat) : Rat) = 2 := rfl
        rw [h2, htwo]; grind
      rw [hlim_eq] at hcomb
      refine limAt_congr ⟨1, by grind, fun h hpos _ => ?_⟩ hcomb
      clear ih hD hDneg hcomb hlim_eq
      have hne : h ≠ 0 := by unfold ratAbs at hpos; split at hpos <;> grind
      simp only [secondDiff, evalPoly]
      have hsub : x + -h = x - h := by grind
      rw [hsub]
      grind

/-- 4D quaternion-valued 1D polynomial field `S(x) = (Pw(x), Px(x), Py(x), Pz(x))`. -/
@[ext]
structure QPoly where
  pw : List Rat
  px : List Rat
  py : List Rat
  pz : List Rat

def evalQPoly (S : QPoly) (x : Rat) : QuatQ :=
  ⟨evalPoly S.pw x, evalPoly S.px x, evalPoly S.py x, evalPoly S.pz x⟩

def derivQPoly (S : QPoly) : QPoly :=
  ⟨derivPoly S.pw, derivPoly S.px, derivPoly S.py, derivPoly S.pz⟩

def secondDerivQPoly (S : QPoly) : QPoly :=
  derivQPoly (derivQPoly S)

/-- Componentwise Microscope limit `f(h) → L` on `Rat → QuatQ`. -/
def QLimAt (f : Rat → QuatQ) (a : Rat) (L : QuatQ) : Prop :=
  LimAt (fun h => (f h).w) a L.w ∧
  LimAt (fun h => (f h).x) a L.x ∧
  LimAt (fun h => (f h).y) a L.y ∧
  LimAt (fun h => (f h).z) a L.z

theorem qLimAt_const (c : QuatQ) (a : Rat) : QLimAt (fun _ => c) a c :=
  ⟨limAt_const c.w a, limAt_const c.x a, limAt_const c.y a, limAt_const c.z a⟩

theorem qLimAt_cross {f g : Rat → QuatQ} {a : Rat} {Lf Lg : QuatQ}
    (hf : QLimAt f a Lf) (hg : QLimAt g a Lg) :
    QLimAt (fun h => qCross (f h) (g h)) a (qCross Lf Lg) :=
  ⟨limAt_const 0 a,
   limAt_sub (limAt_mul hf.2.2.1 hg.2.2.2) (limAt_mul hf.2.2.2 hg.2.2.1),
   limAt_sub (limAt_mul hf.2.2.2 hg.2.1) (limAt_mul hf.2.1 hg.2.2.2),
   limAt_sub (limAt_mul hf.2.1 hg.2.2.1) (limAt_mul hf.2.2.1 hg.2.1)⟩

/-- Discrete 1D spatial Laplacian on a quaternion field: `(f(x+h) - 2 f(x) + f(x-h)) / h²`. -/
def qSecondDiff (f : Rat → QuatQ) (x h : Rat) : QuatQ :=
  qScale (1 / (h * h)) (qAdd (f (x + h)) (qAdd (qScale (-2) (f x)) (f (x - h))))

theorem qSecondDiff_coords (f : Rat → QuatQ) (x h : Rat) :
    qSecondDiff f x h =
      ⟨secondDiff (fun t => (f t).w) x h,
       secondDiff (fun t => (f t).x) x h,
       secondDiff (fun t => (f t).y) x h,
       secondDiff (fun t => (f t).z) x h⟩ := by
  ext <;> simp only [qSecondDiff, secondDiff, qScale, qAdd] <;> grind

/-- Nearest-neighbor 1D discrete spin-chain coupling (`J_{i,i±1} = 1, J_{ii} = -2`). -/
def chainJ (i j : Nat) : Rat :=
  if j = i + 1 ∨ i = j + 1 then 1 else if i = j then -2 else 0

theorem chainJ_sym : SymCoupling chainJ := by
  intro i j
  unfold chainJ
  by_cases h1 : j = i + 1 ∨ i = j + 1
  · have h2 : i = j + 1 ∨ j = i + 1 := Or.symm h1
    simp only [h1, h2, ite_true]
  · have h2 : ¬ (i = j + 1 ∨ j = i + 1) := fun h => h1 (Or.symm h)
    by_cases hij : i = j
    · subst hij
      simp only [h1, ite_false, ite_true]
    · have hji : j ≠ i := fun h => hij h.symm
      simp only [h1, h2, hij, hji, ite_false]

/-- At every interior node `0 < i` and `i + 1 < N`, the discrete spin chain's `localField`
    IS literally the exact discrete spatial Laplacian `s_{i+1} - 2 s_i + s_{i-1}`! -/
theorem localField_chainJ_interior {N i : Nat} (hi0 : 0 < i) (hiN : i + 1 < N)
    (s : Nat → QuatQ) :
    localField N chainJ s i =
      qAdd (s (i + 1)) (qAdd (qScale (-2) (s i)) (s (i - 1))) := by
  unfold localField
  have hsplit1 : N = (i + 2) + (N - (i + 2)) := by omega
  have hsplit2 : i + 2 = (i - 1) + 3 := by omega
  rw [hsplit1, qSumFirst_add]
  have htail : qSumFirst (fun t => qScale (chainJ i (i + 2 + t)) (s (i + 2 + t)))
      (N - (i + 2)) = qZero := by
    rw [← qSumFirst_zero (N - (i + 2))]
    apply qSumFirst_congr
    intro t _
    have h0 : chainJ i (i + 2 + t) = 0 := by
      unfold chainJ
      have h1 : ¬ (i + 2 + t = i + 1 ∨ i = i + 2 + t + 1) := by omega
      have h2 : i ≠ i + 2 + t := by omega
      simp only [h1, h2, ite_false]
    rw [h0, qScale_zero]
  rw [htail, qAdd_zero_right, hsplit2, qSumFirst_add]
  have hhead : qSumFirst (fun j => qScale (chainJ i j) (s j)) (i - 1) = qZero := by
    rw [← qSumFirst_zero (i - 1)]
    apply qSumFirst_congr
    intro j hj
    have h0 : chainJ i j = 0 := by
      unfold chainJ
      have h1 : ¬ (j = i + 1 ∨ i = j + 1) := by omega
      have h2 : i ≠ j := by omega
      simp only [h1, h2, ite_false]
    rw [h0, qScale_zero]
  rw [hhead, qAdd_zero_left]
  change qAdd (qAdd (qAdd qZero (qScale (chainJ i (i - 1 + 0)) (s (i - 1 + 0))))
      (qScale (chainJ i (i - 1 + 1)) (s (i - 1 + 1))))
      (qScale (chainJ i (i - 1 + 2)) (s (i - 1 + 2))) =
    qAdd (s (i + 1)) (qAdd (qScale (-2) (s i)) (s (i - 1)))
  have hi_m1 : i - 1 + 0 = i - 1 := by omega
  have hi_eq : i - 1 + 1 = i := by omega
  have hi_p1 : i - 1 + 2 = i + 1 := by omega
  rw [hi_m1, hi_eq, hi_p1]
  have hc1 : chainJ i (i - 1) = 1 := by
    unfold chainJ
    have h : i - 1 = i + 1 ∨ i = i - 1 + 1 := Or.inr (by omega)
    simp only [h, ite_true]
  have hc2 : chainJ i i = -2 := by
    unfold chainJ
    have h : ¬ (i = i + 1 ∨ i = i + 1) := by omega
    simp only [h, ite_false, ite_true]
  have hc3 : chainJ i (i + 1) = 1 := by
    unfold chainJ
    simp only [true_or, ite_true]
  rw [hc1, hc2, hc3, qScale_one, qScale_one, qAdd_zero_left]
  ext <;> simp only [qAdd] <;> grind

/-- On a sampled polynomial spin chain `s_k = S(x₀ + k·h)`, the rescaled interior local field
    equals `qSecondDiff (evalQPoly S) (x₀ + i·h) h` identically! -/
theorem chain_localField_eq_qSecondDiff {N i : Nat} (hi0 : 0 < i) (hiN : i + 1 < N)
    (S : QPoly) (x0 h : Rat) :
    qScale (1 / (h * h)) (localField N chainJ (fun k => evalQPoly S (x0 + (k : Rat) * h)) i) =
      qSecondDiff (evalQPoly S) (x0 + (i : Rat) * h) h := by
  rw [localField_chainJ_interior hi0 hiN]
  unfold qSecondDiff
  have hp : x0 + ((i + 1 : Nat) : Rat) * h = x0 + (i : Rat) * h + h := by
    have hcast : ((i + 1 : Nat) : Rat) = (i : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hcast]; grind
  have hm : x0 + ((i - 1 : Nat) : Rat) * h = x0 + (i : Rat) * h - h := by
    have hi_eq : (i - 1) + 1 = i := by omega
    have hcast : (((i - 1) + 1 : Nat) : Rat) = ((i - 1 : Nat) : Rat) + 1 := by
      rw [Rat.natCast_add]; rfl
    rw [hi_eq] at hcast
    grind
  rw [hp, hm]

/-- **Theorem 4b (Quaternion Spatial Second-Difference Microscope Limit):** -/
theorem qSecondDiff_limAt_eq_secondDeriv (S : QPoly) (x : Rat) :
    QLimAt (fun h => qSecondDiff (evalQPoly S) x h) 0 (evalQPoly (secondDerivQPoly S) x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := secondDiff_limAt_eq_secondDeriv S.pw x
    refine limAt_congr ⟨1, by grind, fun δ _ _ => ?_⟩ h
    dsimp only; rw [qSecondDiff_coords]; rfl
  · have h := secondDiff_limAt_eq_secondDeriv S.px x
    refine limAt_congr ⟨1, by grind, fun δ _ _ => ?_⟩ h
    dsimp only; rw [qSecondDiff_coords]; rfl
  · have h := secondDiff_limAt_eq_secondDeriv S.py x
    refine limAt_congr ⟨1, by grind, fun δ _ _ => ?_⟩ h
    dsimp only; rw [qSecondDiff_coords]; rfl
  · have h := secondDiff_limAt_eq_secondDeriv S.pz x
    refine limAt_congr ⟨1, by grind, fun δ _ _ => ?_⟩ h
    dsimp only; rw [qSecondDiff_coords]; rfl

/-- **Theorem 4c (FIRST DOOR INTO PDEs — Discrete Spin Chain → Nonlinear Landau–Lifshitz PDE!):**
    As lattice spacing `h → 0`, the discrete 1D Heisenberg spin-chain torque
    `(H_h(x) / h²) × S(x)` converges to the exact continuous **Landau–Lifshitz PDE** RHS
    `S''(x) × S(x)` for EVERY polynomial spin field `S`! -/
theorem spinChain_limAt_landauLifshitz (S : QPoly) (x : Rat) :
    QLimAt (fun h => qCross (qSecondDiff (evalQPoly S) x h) (evalQPoly S x)) 0
      (qCross (evalQPoly (secondDerivQPoly S) x) (evalQPoly S x)) :=
  qLimAt_cross (qSecondDiff_limAt_eq_secondDeriv S x) (qLimAt_const (evalQPoly S x) 0)

/-- The continuous Landau–Lifshitz PDE RHS preserves pointwise spin self-energy `‖S(x)‖²`! -/
theorem landauLifshitz_conserves_norm2 (S : QPoly) (x : Rat) :
    qDot (evalQPoly S x) (qCross (evalQPoly (secondDerivQPoly S) x) (evalQPoly S x)) = 0 :=
  qDot_left_qCross_right (evalQPoly S x) (evalQPoly (secondDerivQPoly S) x)

-- 4B. Hamilton's 3D Nabla Operator (`∇`) on 3D Multivariable Polynomial Quaternion Fields:

-- =====================================================================
-- 5. INTEGRATION WITH `Kernel.Rules` (`spinRuleSystem`) & AXIOM AUDIT
-- =====================================================================

/-- Judgments unifying 3D conservation-forced spin torque, N-spin conservation,
    LLG energy dissipation, spin-chain Landau–Lifshitz PDE limit, and Hamilton's
    `∇² = -Δ` inside `Kernel.Rules.RuleSystem`. -/
inductive SpinJudgment where
  | symSystem          : Nat → (Nat → Nat → Rat) → (Nat → QuatQ) → SpinJudgment
  | conservationTorque : QuatQ → QuatQ → QuatQ → SpinJudgment
  | nSpinConserved     : Nat → (Nat → Nat → Rat) → (Nat → QuatQ) → SpinJudgment
  | llgDissipates      : Nat → (Nat → Nat → Rat) → Rat → (Nat → QuatQ) → SpinJudgment
  | spinChainPDE       : QPoly → Rat → SpinJudgment
  | hamiltonNablaSq    : QField3 → Rat → Rat → Rat → SpinJudgment

inductive SpinRuleId where
  | observeSymCoupling       : SpinRuleId
  | conservationForcesTorque : SpinRuleId
  | nSpinConservation        : SpinRuleId
  | llgDissipation           : SpinRuleId
  | spinChainMicroscope      : SpinRuleId
  | hamiltonNablaSq          : SpinRuleId
  deriving DecidableEq, Repr

abbrev spinRuleSystem : Kernel.Rules.RuleSystem.{0, 0} SpinJudgment where
  Id := SpinRuleId
  step
    | .observeSymCoupling =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ),
            SymCoupling J ∧ j = .symSystem N J s
    | .conservationForcesTorque =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (s H v : QuatQ),
            PureIm s ∧ PureIm H ∧ PureIm v ∧
            qComm H s ≠ qZero ∧ qDot v s = 0 ∧ qDot v H = 0 ∧
            j = .conservationTorque s H v
    | .nSpinConservation => fun P c =>
        ∃ (N : Nat) (J : Nat → Nat → Rat) (s : Nat → QuatQ),
          P = (fun p => p = .symSystem N J s) ∧
          c = .nSpinConserved N J s
    | .llgDissipation => fun P c =>
        ∃ (N : Nat) (J : Nat → Nat → Rat) (α : Rat) (s : Nat → QuatQ),
          0 ≤ α ∧
          P = (fun p => p = .symSystem N J s) ∧
          c = .llgDissipates N J α s
    | .spinChainMicroscope =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (S : QPoly) (x : Rat), j = .spinChainPDE S x
    | .hamiltonNablaSq =>
        Kernel.Rules.axiomSchemaRule fun j =>
          ∃ (F : QField3) (x y z : Rat), j = .hamiltonNablaSq F x y z

/-- **Theorem 5a (Soundness of `spinRuleSystem`):**
    Every derivable judgment in `spinRuleSystem` holds as a genuine theorem of
    3D spin mechanics or 3D quaternion differential operators! -/
theorem spinRuleSystem_sound {j : SpinJudgment}
    (hd : Kernel.Rules.Derives spinRuleSystem j) :
    match j with
    | .symSystem _ J _ => SymCoupling J
    | .conservationTorque s H v =>
        ∃ lam : Rat, v = qScale lam (qComm H s)
    | .nSpinConserved N J s =>
        (∀ i : Nat, qDot (s i) (spinVel N J s i) = 0) ∧
        qSumFirst (fun i => spinVel N J s i) N = qZero ∧
        dTotalEnergy N J s (spinVel N J s) = 0
    | .llgDissipates N J α s =>
        (∀ i : Nat, qDot (s i) (llgVel N J α s i) = 0) ∧
        dTotalEnergy N J s (llgVel N J α s) =
          -α * sumFirst (fun i => qNorm2 (qCross (localField N J s i) (s i))) N ∧
        dTotalEnergy N J s (llgVel N J α s) ≤ 0
    | .spinChainPDE S x =>
        QLimAt (fun h => qCross (qSecondDiff (evalQPoly S) x h) (evalQPoly S x)) 0
          (qCross (evalQPoly (secondDerivQPoly S) x) (evalQPoly S x)) ∧
        qDot (evalQPoly S x) (qCross (evalQPoly (secondDerivQPoly S) x) (evalQPoly S x)) = 0
    | .hamiltonNablaSq F x y z =>
        evalQField3 (nabla (nabla F)) x y z = qNeg (evalQField3 (laplacian F) x y z) := by
  induction hd with
  | step i h _ ih =>
      cases i with
      | observeSymCoupling =>
          rcases h with ⟨_, N, J, s, hJ, rfl⟩
          exact hJ
      | conservationForcesTorque =>
          rcases h with ⟨_, s, H, v, hs, hH, hv, hnc, hds, hdh, rfl⟩
          exact ⟨qDot v (qComm H s) / qNorm2 (qComm H s),
                 conservation_forces_spin_torque hs hH hv hnc hds hdh⟩
      | nSpinConservation =>
          rcases h with ⟨N, J, s, rfl, rfl⟩
          have hJ : SymCoupling J := ih (.symSystem N J s) rfl
          exact ⟨spinVel_conserves_selfEnergy N J s,
                 totalSpin_conserved N hJ s,
                 dTotalEnergy_spinVel_zero N hJ s⟩
      | llgDissipation =>
          rcases h with ⟨N, J, α, s, hα, rfl, rfl⟩
          have hJ : SymCoupling J := ih (.symSystem N J s) rfl
          exact ⟨llgVel_conserves_selfEnergy N J α s,
                 dTotalEnergy_llg N hJ α s,
                 dTotalEnergy_llg_nonpos N hJ hα s⟩
      | spinChainMicroscope =>
          rcases h with ⟨_, S, x, rfl⟩
          exact ⟨spinChain_limAt_landauLifshitz S x, landauLifshitz_conserves_norm2 S x⟩
      | hamiltonNablaSq =>
          rcases h with ⟨_, F, x, y, z, rfl⟩
          exact nabla_sq_eq_neg_laplacian F x y z

theorem spinRuleSystem_conservationTorque_derives {s H v : QuatQ}
    (hs : PureIm s) (hH : PureIm H) (hv : PureIm v)
    (hnc : qComm H s ≠ qZero) (hds : qDot v s = 0) (hdh : qDot v H = 0) :
    Kernel.Rules.Derives spinRuleSystem (.conservationTorque s H v) :=
  Kernel.Rules.Derives.step (S := spinRuleSystem) .conservationForcesTorque
    ⟨rfl, s, H, v, hs, hH, hv, hnc, hds, hdh, rfl⟩ (fun _ hp => False.elim hp)

theorem spinRuleSystem_nSpinConservation_derives (N : Nat) {J : Nat → Nat → Rat}
    (hJ : SymCoupling J) (s : Nat → QuatQ) :
    Kernel.Rules.Derives spinRuleSystem (.nSpinConserved N J s) := by
  refine Kernel.Rules.Derives.step (S := spinRuleSystem) .nSpinConservation ⟨N, J, s, rfl, rfl⟩ ?_
  rintro p rfl
  exact Kernel.Rules.Derives.step (S := spinRuleSystem) .observeSymCoupling
    ⟨rfl, N, J, s, hJ, rfl⟩ (fun _ hp => False.elim hp)

theorem spinRuleSystem_llgDissipation_derives (N : Nat) {J : Nat → Nat → Rat}
    (hJ : SymCoupling J) {α : Rat} (hα : 0 ≤ α) (s : Nat → QuatQ) :
    Kernel.Rules.Derives spinRuleSystem (.llgDissipates N J α s) := by
  refine Kernel.Rules.Derives.step (S := spinRuleSystem) .llgDissipation ⟨N, J, α, s, hα, rfl, rfl⟩ ?_
  rintro p rfl
  exact Kernel.Rules.Derives.step (S := spinRuleSystem) .observeSymCoupling
    ⟨rfl, N, J, s, hJ, rfl⟩ (fun _ hp => False.elim hp)

theorem spinRuleSystem_spinChainMicroscope_derives (S : QPoly) (x : Rat) :
    Kernel.Rules.Derives spinRuleSystem (.spinChainPDE S x) :=
  Kernel.Rules.Derives.step (S := spinRuleSystem) .spinChainMicroscope
    ⟨rfl, S, x, rfl⟩ (fun _ hp => False.elim hp)

theorem spinRuleSystem_hamiltonNablaSq_derives (F : QField3) (x y z : Rat) :
    Kernel.Rules.Derives spinRuleSystem (.hamiltonNablaSq F x y z) :=
  Kernel.Rules.Derives.step (S := spinRuleSystem) .hamiltonNablaSq
    ⟨rfl, F, x, y, z, rfl⟩ (fun _ hp => False.elim hp)

/-- **Theorem 5b (Strict Independence of Conservation-Forced Spin Torque):** -/
theorem spinRuleSystem_conservationTorque_independent :
    Kernel.Rules.Independent spinRuleSystem .conservationForcesTorque := by
  have hnc : qComm qJ qI ≠ qZero := by
    intro h
    have hz := congrArg QuatQ.z h
    simp only [qComm, qSub, qMul, qI, qJ, qZero] at hz; grind
  refine ⟨.conservationTorque qI qJ qK,
          spinRuleSystem_conservationTorque_derives rfl rfl rfl hnc
            (by simp only [qDot, qK, qI]; grind)
            (by simp only [qDot, qK, qJ]; grind), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeSymCoupling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | conservationForcesTorque =>
          exact r.property hr
      | nSpinConservation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | llgDissipation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | spinChainMicroscope =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | hamiltonNablaSq =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5c (Strict Independence of N-Spin Conservation):** -/
theorem spinRuleSystem_nSpinConservation_independent :
    Kernel.Rules.Independent spinRuleSystem .nSpinConservation := by
  refine ⟨.nSpinConserved 2 chainJ (fun _ => qI),
          spinRuleSystem_nSpinConservation_derives 2 chainJ_sym (fun _ => qI), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeSymCoupling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | conservationForcesTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | nSpinConservation =>
          exact r.property hr
      | llgDissipation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | spinChainMicroscope =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | hamiltonNablaSq =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5d (Strict Independence of LLG Dissipation):** -/
theorem spinRuleSystem_llgDissipation_independent :
    Kernel.Rules.Independent spinRuleSystem .llgDissipation := by
  refine ⟨.llgDissipates 2 chainJ 1 (fun _ => qI),
          spinRuleSystem_llgDissipation_derives 2 chainJ_sym (by grind) (fun _ => qI), ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeSymCoupling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | conservationForcesTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | nSpinConservation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | llgDissipation =>
          exact r.property hr
      | spinChainMicroscope =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | hamiltonNablaSq =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5e (Strict Independence of the Spin-Chain Microscope PDE Rule):** -/
theorem spinRuleSystem_spinChainMicroscope_independent :
    Kernel.Rules.Independent spinRuleSystem .spinChainMicroscope := by
  refine ⟨.spinChainPDE ⟨[], [0, 1], [], []⟩ 0,
          spinRuleSystem_spinChainMicroscope_derives ⟨[], [0, 1], [], []⟩ 0, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeSymCoupling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | conservationForcesTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | nSpinConservation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | llgDissipation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | spinChainMicroscope =>
          exact r.property hr
      | hamiltonNablaSq =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq

/-- **Theorem 5f (Strict Independence of Hamilton's `∇² = -Δ` Rule):** -/
theorem spinRuleSystem_hamiltonNablaSq_independent :
    Kernel.Rules.Independent spinRuleSystem .hamiltonNablaSq := by
  refine ⟨.hamiltonNablaSq (scalarField3 []) 0 0 0,
          spinRuleSystem_hamiltonNablaSq_derives (scalarField3 []) 0 0 0, ?_⟩
  intro hd
  cases hd with
  | step r hstep _ =>
      simp only [Kernel.Rules.RuleSystem.without] at hstep
      cases hr : r.val with
      | observeSymCoupling =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, heq⟩; cases heq
      | conservationForcesTorque =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, _, _, _, _, heq⟩; cases heq
      | nSpinConservation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, heq⟩; cases heq
      | llgDissipation =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, _, _, _, heq⟩; cases heq
      | spinChainMicroscope =>
          rw [hr] at hstep; rcases hstep with ⟨_, _, _, heq⟩; cases heq
      | hamiltonNablaSq =>
          exact r.property hr

-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

#print axioms freezing_in_2d
#print axioms spin_torque_satisfies_conservation
#print axioms conservation_forces_cross_torque
#print axioms conservation_forces_spin_torque
#print axioms conservation_forces_spin_torque_unique
#print axioms dDot_eq_dMul_dConj_w
#print axioms dual_spinStep_conserves_selfEnergy
#print axioms dual_spinStep_unit_norm
#print axioms dual_spinStep_conserves_fieldAlignment
#print axioms asymmetric_coupling_breaks_totalSpin
#print axioms dampingVel_conserves_selfEnergy
#print axioms llgVel_conserves_selfEnergy
#print axioms qDot_field_damping_eq_norm2_cross
#print axioms dTotalEnergy_llg
#print axioms dTotalEnergy_llg_nonpos
#print axioms dTotalEnergy_llg_eq_zero_iff
#print axioms dTotalEnergy_llg_strict_neg
#print axioms totalNorm2_4_taylor_exact
#print axioms qDot_self_mul_pureIm_left
#print axioms stateVel4_tangent
#print axioms qDot_mul_pureIm_left
#print axioms r_one_dTotalNorm2_eq
#print axioms r_one_dTotalNorm2_nonneg
#print axioms r_one_dTotalNorm2_eq_zero_iff
#print axioms r_one_dTotalNorm2_strict_pos
#print axioms r_one_two_body_grows
#print axioms pureIm_reaction_conserves_two_body
#print axioms r_i_conserves_two_body
#print axioms r_i_breaks_three_body
#print axioms secondDiff_limAt_eq_secondDeriv
#print axioms chainJ_sym
#print axioms localField_chainJ_interior
#print axioms chain_localField_eq_qSecondDiff
#print axioms qSecondDiff_limAt_eq_secondDeriv
#print axioms spinChain_limAt_landauLifshitz
#print axioms landauLifshitz_conserves_norm2
#print axioms spinRuleSystem_sound
#print axioms spinRuleSystem_conservationTorque_derives
#print axioms spinRuleSystem_nSpinConservation_derives
#print axioms spinRuleSystem_llgDissipation_derives
#print axioms spinRuleSystem_spinChainMicroscope_derives
#print axioms spinRuleSystem_hamiltonNablaSq_derives
#print axioms spinRuleSystem_conservationTorque_independent
#print axioms spinRuleSystem_nSpinConservation_independent
#print axioms spinRuleSystem_llgDissipation_independent
#print axioms spinRuleSystem_spinChainMicroscope_independent
#print axioms spinRuleSystem_hamiltonNablaSq_independent

end ToN.Physics.Spin
