# Calculus (`ToN/math/Calculus.lean`)

> **Core claim:** Just as static axioms dissolve faithfully into inference rules with a strict Lewis Carroll asymmetry (`Kernel.Rules`), **static arithmetic operations dissolve faithfully into continuous pointwise operators on trajectories — with a strict converse asymmetry proving Calculus (`S_h`, `D`, `∫`) and 3D Spin Torque (`[ω, ·]`) genuinely live one level up!**

---

## Why Static Operations Dissolve — And Why Calculus Cannot Collapse Back Down

Classical curricula split mathematics into static arithmetic (`+`, `×`), ad-hoc differentiation formulas, integration tricks, and 3D cross products / angular momentum.

Lift everything onto trajectories `t ↦ f(t)` instead — and all four unify under one strict hierarchy:
* **Static Operations Dissolve Faithfully into Pointwise Operators (Exact Continuity Boundary):** every static unary or binary operation (`+`, `-`, `*`, `qAdd`, `qMul`, `qConj`) lifts pointwise (`liftOp1`, `liftOp2`) to a trajectory operator, recovering static arithmetic identically on constant trajectories (`liftOp_const`) and frozen snapshots (`liftOp_snapshot`), injectively (`liftOp1_injective`, `liftOp2_injective`). Lifting a unary static op preserves pointwise continuity (`liftOp1_preserves_continuous_iff`) and uniform continuity (`liftOp1_preserves_unifContinuous_iff`) **if and only if** the static op itself is continuous.
* **Strict Asymmetry — Calculus Lives One Level Up:** two trajectories sharing the exact same frozen snapshot (`f₁(t₀) = f₂(t₀)`) can still differ in future state, velocity, and past history. Therefore **Time-Shift (`shiftOp h`, `h ≠ 0`)**, **Differentiation (`derivPoly` / `HasDerivAt`)**, and **Integration (`integPoly` / `RiemannInt`)** provably CANNOT collapse back to any static pointwise lift — nor even to any non-autonomous snapshot-local map `(t, f(t)) ↦ op(t, f(t))` (`not_snapshotLocal_of_sep` & `not_pointwise_of_sep`, zero axioms!).
* **Why `D` and `∫` Are Non-Arbitrary:**
  * **Logarithmic Generator of Shifting Time (`S_h = exp(hD)`):** time-shifts form an exact group (`shiftOp_zero`, `shiftOp_comp`, `shiftOp_inv_right`), commute with `D` (`deriv_comm_shift`), and for *every* polynomial `P` and shift `h`, the finite operator exponential `∑_{k=0}^{P.length} (h^k / k!) · (D^k P)(t)` equals **exactly `P(t + h)`** (`shift_eq_exp_deriv_poly`).
  * **Heisenberg / Weyl Commutator (`[D, X] = Id`):** directly from Leibniz's product rule, differentiating after multiplying by `t` minus multiplying by `t` after differentiating recovers `Id` identically (`heisenberg_commutator_poly`, `heisenberg_commutator_deriv`).
  * **Telescoping → Constructive FTC → Zero-Velocity Conservation Engine:** discrete telescoping (`sumFirst_telescope : ∑_{k=0}^{N-1} (F(k+1) - F(k)) = F(N) - F(0)`) drives a direct, constructive proof of the continuous **Fundamental Theorem of Calculus** for every uniformly differentiable function (`ftc_of_uniform_deriv`), which immediately yields the 4-line **Conservation Engine** (`const_of_uniform_deriv_zero`: zero velocity everywhere on `[a, b]` forces `f b = f a`) and proves that continuous Riemann integration equals exact algebraic `integPoly` on every polynomial (`riemannInt_poly_eq_integPoly`).
* **3D Spin & Torque as the Spatial Twin of `D` (`QuatQ` / `DualQ`):** single-sided Spin-1/2 action `qSpinLeft` flips every nonzero spinor under `360°` (`-1`), while sandwich 3D rotation `qSpinConj u v = u · v · conj(u)` preserves pure 3D vectors and norms with exact 2:1 double-cover kernel `{+1, -1}` (`spin_double_cover_kernel`, via `ToN.Math.Numbers.qCenter_iff`). Inside `ToN.Math.Limits.DualQ` (`ε² = 0`), conjugating `v` by the infinitesimal rotation `1 + ε·ω` (`ω.w = 0`) yields `v + ε · [ω, v]` identically (`dual_conj_generator_eq_commutator`) — proving without limits that the generator of 3D rotation IS spin torque `2(ω × v)`, obeying the **exact same Leibniz derivation rule** as `D` (`qComm_leibniz`) and the Jacobi identity (`qComm_jacobi`).
* **Dual Quaternion Unification (`+`, `×`, Distributivity, Rigid Frames `SE(3)`, & the 2-Quaternion Coupling Dichotomy):**
  * Plain quaternion multiplication `qMul` alone **cannot** recover `+`: `qCubeScale q := ‖q‖² · q` is an injective `qMul`-homomorphism preserving `1`, `0`, and `qConj` yet breaking `qAdd` (`8 ≠ 2`, `qMul_cannot_define_add`).
  * ONE associative product `dMul` on `DualQ` (`ε² = 0`) fuses `×` (`dMul_real_slot`), `+` (`dMul_dual_slot_is_add`), `-` (`dMul_dual_slot_inv`), left/right/scalar distributivity via `dMul_assoc` (`dMul_left_distrib_from_assoc`, `dMul_right_distrib_from_assoc`, `dMul_scale_distrib_from_assoc`), 3D rotation distributivity via inner conjugation (`dMul_spin_conj_eq_distributivity`), and 3D rigid-body frames `SE(3)` (`rigidFrame_unit_norm`, `rigidFrame_comp`, `rigidFrame_conj_eq_inv`). Because central `ε` makes all inner conjugations in `DualQ` strictly isometric (`dMul_inner_conj_preserves_norm`, `dMul_scalar_conj_central`), non-isometric scaling-as-conjugation (`r(a + b) = ra + rb`) lives cleanly in the companion one-sided affine semidirect product `AffQ` (`[[u, a], [0, 1]]`: `affMul_scale_conj`, `affMul_scale_conj_eq_distributivity`).
  * Coupling two copies of `ℍ` as `a + η·b` exhausts four exact structural regimes:

| Coupling `a + η·b` | Generator Law | Associative? | Zero Divisors? | Geometric / Physical Meaning |
| :--- | :--- | :--- | :--- | :--- |
| **`DualQ`** (`η = ε`, central) | `ε² = 0` | Yes (`dMul_assoc`) | Yes (`ε² = 0`) | 3D rigid frames `SE(3)` + tangent velocity + `+`/`×` fusion |
| **`SplitBiQuatQ`** (`η`, central) | `η² = +1` | Yes (`sbqMul_assoc`) | Yes (`(1+η)(1-η)=0`) | Exact isomorphism to **`QuatQ × QuatQ`** (two decoupled spins!) |
| **`BiQuatQ`** (`η = I`, central) | `I² = -1` | Yes (`bqMul_assoc`) | Yes (`(1+Ii)(1-Ii)=0`) | `ℂ ⊗ ℍ`: 3+1D Minkowski interval `t² - ‖v‖²` & light-cone null vectors |
| **`ToN.Math.Numbers.OctQ`** (`η = l`, twisted) | `l² = -1`, `l·q = q̄·l` | **No** (`oct_not_assoc`) | **No** (`octNorm2_mul`) | 8D octonions `𝕆`: keeps division, sacrifices associativity |

---

## What `ToN/math/Calculus.lean` Proves

Built directly on `import Kernel.Rules`, `import ToN.Math.Halting`, `import ToN.Math.E`, `import ToN.Math.Numbers`, `import ToN.Math.Infinity`, and `import ToN.Math.Limits` (`namespace ToN.Math.Calculus`, zero proof placeholders, zero external libraries):

1. **Static Operations Dissolve into Trajectory Operators & Exact Continuity Boundary:**
   * `liftOp1`, `liftOp2`, `constTraj`: `liftOp_const`, `liftOp2_const`, `liftOp_snapshot`, `liftOp2_snapshot`, `liftOp1_injective`, `liftOp2_injective`, `liftOp1_comp`, `liftOp2_assoc`, `liftOp2_comm`.
   * `ContinuousAt`, `Continuous`, `UnifContinuous`, `ContinuousAt2`, `Continuous2`, `QContinuous`, and `continuousAt_iff_limAt` (`ContinuousAt f a ↔ LimAt f a (f a)`).
   * Exact continuity preservation IFFs: **`liftOp1_preserves_continuous_iff`**, **`liftOp1_preserves_unifContinuous_iff`**, `liftOp2_preserves_continuous`, plus concrete lifts for `+`, `-`, `*`, `qConj`, `qAdd`, `qMul`.
   * **Honest Boundary #1:** `thresholdOp_not_continuousAt_half`, **`discontinuous_lift_breaks_continuity`**, `discontinuous_lift_breaks_unifContinuous`, `halting_threshold_lift_breaks_unifContinuous` (direct bridge to `ToN.Math.Halting.threshold_not_uniformlyContinuous`), **`inv_not_continuous_at_zero`**, **`inv_no_continuous_extension`** (direct bridge to `ToN.Math.Limits.inv_no_limAtRight_zero`), contrasted with `inv_continuousAt_nonzero`.
2. **Strict Asymmetry — Calculus Operators Cannot Collapse to Static Pointwise Ops:**
   * Pure 0-axiom separation engine: **`not_snapshotLocal_of_sep`** and **`not_pointwise_of_sep`**.
   * Concrete operator separations: **`shift_not_snapshotLocal`** / **`shift_not_pointwise`**, **`derivPoly_not_snapshotLocal`** / **`deriv_not_snapshotLocal`** / **`deriv_not_pointwise`**, **`integPoly_not_snapshotLocal`** / **`integ_not_snapshotLocal`** / **`integ_not_pointwise`**, and **`riemannInt_op_not_pointwise`**.
3. **Time-Shift Generator, Heisenberg `[D, X] = Id`, & Constructive FTC / Conservation:**
   * Time-shift group & invariance: `shiftOp_zero`, `shiftOp_comp`, `shiftOp_inv_right`, `shiftOp_inv_left`, **`deriv_comm_shift`**, `deriv_comm_shift_poly`.
   * Exact operator exponential: `iterDerivPoly`, `expDerivPoly`, `evalPoly_iterDerivPoly_cons`, **`shift_eq_exp_deriv_poly`** (`expDerivPoly P h t = P(t + h)`), and `expDerivPoly_ge_length`.
   * Heisenberg / Weyl canonical commutator: `mulXOp`, `mulXPoly`, **`heisenberg_commutator_poly`**, `hasDerivAt_mulX`, **`heisenberg_commutator_deriv`**.
   * Telescoping & exact polynomial inverse pair: **`sumFirst_telescope`**, `sumFirst_telescope_succ`, `integPoly`, **`deriv_integPoly`** (`derivPoly (integPoly P) = P`), `integPoly_derivPoly_cons`, `evalPoly_integPoly_derivPoly`, **`poly_ftc_algebraic`**.
   * Continuous Riemann integral & FTC: `riemannSum`, `RiemannInt` (`unique`, `const`, `zero`, `self`, `add`, `scale`, `sub`), `HasUniformDeriv`, **`ftc_of_uniform_deriv`**, **`const_of_uniform_deriv_zero`** (4-line Conservation Engine!), `poly_bounded`, **`poly_hasUniformDeriv`**, **`riemannInt_poly_ftc`**, and **`riemannInt_poly_eq_integPoly`**.
4. **3D Spin & Torque as the Spatial Twin of `D` (`QuatQ` / `DualQ`):**
   * `qSpinLeft` (`qSpinLeft_comp`, `qSpinLeft_neg_one`, `qSpinLeft_neg_one_flips`) vs. `qSpinConj` (`qSpinConj_one`, `qSpinConj_neg_one`, `qSpinConj_comp`, `qSpinConj_preserves_im`, `qSpinConj_preserves_norm`).
   * **`spin_double_cover_kernel`**: for unit `u ∈ S³`, `(∀ v, v.w = 0 → qSpinConj u v = v) ↔ u = +1 ∨ u = -1`.
   * **`dual_conj_generator_eq_commutator`** & `dual_exp_conj_generator_eq_commutator` (zero-limit rotation generator = `[ω, v]`), `qComm_pureIm_eq_two_cross` (`2(ω × v)`), `qComm_antisymm`, **`qComm_leibniz`**, and **`qComm_jacobi`**.
5. **Honest Boundary #2 (Nonlinear Coupling) & Unified with `Kernel.Rules` (`calculusRuleSystem`):**
   * Clean axis separation: `hasDerivAt_scale`, `shiftOp_linear` & `shiftOp_preserves_continuous` (linear + continuous, non-pointwise), vs. `sqOp_isPointwiseOp` & `sqOp_preserves_continuous` (pointwise + continuous, nonlinear) with exact cross-term `sqOp_cross_term` and **`sqOp_not_linear`**.
   * `calculusRuleSystem : Kernel.Rules.RuleSystem CalculusJudgment`: soundness (**`calculusRuleSystem_sound`**) and strict independence of `.polyDeriv`, `.ftcRule`, `.spinTorque`, `.shiftExp`, and `.staticLift`.
6. **Dual Quaternion Unification (`+`, `×`, Distributivity, Rigid Frames `SE(3)`, & the 2-Quaternion Coupling Dichotomy):**
   * Plain `qMul` cannot recover `+`: `qCubeScale`, `qCubeScale_mul`, `qCubeScale_one`, `qCubeScale_zero`, `qCubeScale_conj`, **`qCubeScale_injective`**, **`qCubeScale_breaks_add`** (`8 ≠ 2`), and **`qMul_cannot_define_add`**.
   * One associative product `dMul` on `DualQ` (`ε² = 0`): `dReal`, `dTrans`, **`dMul_real_slot`**, **`dMul_dual_slot_is_add`**, **`dMul_dual_slot_inv`**, distributivity from `dMul_assoc` (**`dMul_left_distrib_from_assoc`**, `dMul_right_distrib_from_assoc`, **`dMul_scale_distrib_from_assoc`**), and 3D rotation conjugation distributivity (**`dMul_spin_conj`**, **`dMul_spin_conj_eq_distributivity`**).
   * **Honest Boundary #3 (Central `ε` Isometry vs. One-Sided Affine Conjugation `AffQ`):** **`dMul_inner_conj_preserves_norm`** & **`dMul_scalar_conj_central`** (inner conjugation in `DualQ` preserves `qNorm2`, so real scalar conjugation cancels `r·(1/r) = 1`); companion one-sided affine product `AffQ` (`affMul_assoc`, `affMul_scale_slot`, `affMul_trans_slot_is_add`, `affMul_trans_slot_inv`, **`affMul_scale_conj`**, **`affMul_scale_conj_eq_distributivity`**, `affMul_leftMul_conj`, `affMul_leftMul_conj_eq_distributivity`).
   * **3D Rigid-Body Frames (`SE(3)`):** `rigidFrame`, **`rigidFrame_unit_norm`** (every rigid frame is an exact unit dual quaternion), **`rigidFrame_comp`** (`dMul (rigidFrame u₁ t₁) (rigidFrame u₂ t₂) = rigidFrame (qMul u₁ u₂) (qAdd t₁ (qSpinConj u₁ t₂))`), **`rigidFrame_conj_eq_inv`**, and `rigidFrame_mul_inv`.
   * **2-Quaternion Coupling Dichotomy:**
     * `SplitBiQuatQ` (`η² = +1`, central): `sbqEta_sq_one`, `sbqEta_central`, `sbqMul_assoc`, `splitToPair`, `pairToSplit`, **`splitToPair_mul`**, `splitToPair_add`, `splitToPair_one`, **`splitToPair_pairToSplit`**, **`pairToSplit_splitToPair`**, and `splitBiQuat_zero_divisor`.
     * `BiQuatQ` (`I² = -1`, central, `ℂ ⊗ ℍ`): `bqI_sq_neg_one`, `bqI_central`, `bqMul_assoc`, **`biQuat_minkowski_interval`** (`t² - ‖v‖²`), and **`biQuat_lightcone_zero_divisor`** (`(1 + I·i)(1 - I·i) = 0`).
     * Twisted `l² = -1`: `ToN.Math.Numbers.OctQ` (`octNorm2_mul`, `oct_not_assoc`).

---

## Honest Boundaries

* **Discontinuous Static Snapping & Zero Horizons (`discontinuous_lift_breaks_continuity`, `inv_no_continuous_extension`):** lifting a static operation onto trajectories preserves continuity *only* when the static operation is continuous. Discrete `Bool`/threshold snapping at `1/2` breaks continuity immediately, and reciprocal division `1/x` has an irreparable pole at `x = 0` that no assignment `c` at `0` can patch continuously.
* **Linear Calculus vs. Nonlinear Coupling (`sqOp_not_linear`):** static pointwise operations and linear operators are orthogonal axes. Squaring `sqOp` is pointwise and smooth yet breaks superposition by the exact `2fg` coupling term; time-shifting `shiftOp h` (`h ≠ 0`) is linear and smooth yet cannot collapse to any static pointwise operation.
* **Central `DualQ` Isometry vs. One-Sided `AffQ` Scaling (`dMul_inner_conj_preserves_norm`, `dMul_scalar_conj_central`, `affMul_scale_conj_eq_distributivity`):** because `ε` is central in `DualQ` (`[[u, a], [0, u]]`), every inner conjugation `g · dTrans(a) · g⁻¹` preserves `‖a‖²` — giving exact 3D Euclidean rigid frames `SE(3)` (`qSpinConj u`) while making real scalar conjugation trivial (`r · a · (1/r) = a`). In `DualQ`, scalar/left/right distributivity arises directly from `dMul_assoc`; realizing non-isometric scaling `r · a` itself as inner conjugation requires breaking `ε`-centrality to the one-sided affine semidirect product `AffQ` (`[[u, a], [0, 1]]`).
* **Zero-Axiom Separation Core vs. Lean Core `Rat` Arithmetic:** the abstract operator-separation theorems `not_snapshotLocal_of_sep` and `not_pointwise_of_sep` (plus `liftOp_const`, `liftOp_snapshot`) depend on literally zero axioms, while concrete `Rat` theorems depend solely on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` inherited from Lean core's `Rat` library (zero custom axioms, zero proof placeholders).
