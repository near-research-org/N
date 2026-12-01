# Spin (`ToN/physics/Spin.lean`)

> **Core claim:** Spin motion is not an ad-hoc physics rule pasted onto geometry — **conservation laws themselves force 3D spin torque (`3 - 2 = 1`)!** In 2D, conserving self-energy and field alignment freezes all motion (`2 - 2 = 0`); in 3D pure imaginary quaternions ($\operatorname{Im}\mathbb{H}$), those exact two conservation laws leave a unique 1D line of allowed velocities — pure spin torque $H \times s = \tfrac{1}{2}[H, s]$. Scaling to $N$ symmetrically coupled spins yields all three exact Noether conservation laws, cleanly splits conservative precession from Gilbert damping (LLG), resolves the 4D alignment-vs.-conservation mystery in `N/FTN.lean`, and opens the first door into PDEs — from the discrete 1D spin chain to the nonlinear **Landau–Lifshitz PDE** ($\partial_t \vec{s} = \vec{s}_{xx} \times \vec{s}$) and Hamilton's 3D quaternion operator **$\nabla^2 = -\Delta$**.

---

## Why Conservation Forces Spin — And How Discrete Spins Open the Door to PDEs

Classical physics introduces 3D cross-product torque ($\vec{H} \times \vec{s}$), Landau–Lifshitz–Gilbert (LLG) precession/damping, discrete lattice spin chains, and multivariable vector calculus (`grad`, `div`, `curl`, $\operatorname{div}\circ\operatorname{curl} = 0$, $\operatorname{curl}\circ\operatorname{grad} = 0$) as four disconnected toolboxes.

Work inside `QuatQ` / `DualQ` from Pillars 2–7 (`Halting` → `Calculus`) instead — and all four emerge from one chain of exact theorems:
* **Conservation Forces Spin Motion (`3 - 2 = 1` vs. 2D Freezing `2 - 2 = 0`):**
  * In the 2D complex plane (`y = z = 0`), two independent vectors `s, H` (`s.w * H.x - s.x * H.w ≠ 0`) force every velocity `v` satisfying both `v · s = 0` and `v · H = 0` to vanish identically (`freezing_in_2d`).
  * In 3D pure imaginary space (`PureIm q := q.w = 0`), non-collinear `s, H` (`H × s ≠ 0`, equivalently `[H, s] ≠ 0`) leave **exact dimension `3 - 2 = 1`**: every scalar multiple of `[H, s] = 2(H × s)` satisfies both conservation laws (`spin_torque_satisfies_conservation`), and conversely ANY velocity conserving self-energy (`v · s = 0`) and field alignment (`v · H = 0`) MUST equal `λ · [H, s]` with explicit unique formula `λ = ⟨v, [H, s]⟩ / ‖[H, s]‖²` (`conservation_forces_cross_torque`, `conservation_forces_spin_torque`, `conservation_forces_spin_torque_unique`).
  * Inside `ToN.Math.Limits.DualQ` (`ε² = 0`, zero limits!), stepping `s` to `s + ε·(H × s)` preserves both `‖s‖²` (`dNorm2`, `dDot`) and `s · H` to first order identically (`dual_spinStep_conserves_selfEnergy`, `dual_spinStep_conserves_fieldAlignment`).
* **Coupled $N$-Spin Universe — All Three Exact Conservation Laws & the LLG Split:**
  * For ANY particle count `N : Nat` and ANY symmetric coupling `J i j = J j i`, defining `H_i = ∑_j J_{ij} s_j` and `spinVel_i = H_i × s_i = (1/2)[H_i, s_i]` yields all three exact invariants:
    1. **Individual Self-Energy:** `s_i · spinVel_i = 0` for every spin `i` (`spinVel_conserves_selfEnergy`), upgraded to continuous trajectory conservation `‖γ(b)‖² = ‖γ(a)‖²` via `Kernel.Analysis.const_of_uniform_deriv_zero` (`spin_traj_conserves_norm2`).
    2. **Total Universe Spin (Newton's 3rd Law / Rotation Symmetry):** pairwise torque antisymmetry (`pairwise_torque_antisymm`) forces `∑_{i < N} spinVel_i = 0` (`totalSpin_conserved`).
    3. **Total Interaction Energy (Time-Translation Symmetry):** certified by the exact finite-step Taylor identity `E(s + ε·v) = E(s) + ε·dE(s)[v] + ε²·E(v)` (`totalEnergy_taylor_exact`, `totalEnergy_hasDerivAt`) and exact gradient identity `dE(s)[v] = -∑_i H_i · v_i` (`dTotalEnergy_eq_neg_sum_field_dot`), giving `dTotalEnergy N J s (spinVel N J s) = 0` (`dTotalEnergy_spinVel_zero`).
  * Adding Gilbert damping `α · (s_i × (H_i × s_i))` STILL keeps every spin on its sphere (`llgVel_conserves_selfEnergy`) while dissipating total interaction energy at exact rate **`dE/dt = -α · ∑_{i < N} ‖H_i × s_i‖²`** (`dTotalEnergy_llg`) — strictly decreasing for `α > 0` until every spin aligns with its local field (`dTotalEnergy_llg_eq_zero_iff`, `dTotalEnergy_llg_strict_neg`), with `α = 0` as the exact conservative boundary (`llgVel_zero_damping`).
* **Exact Resolution of `N/FTN.lean`'s 4D Alignment vs. Conservation Mystery:**

| 4D Dynamics (`q_i ∈ S³`, `Q = ∑ q_j`, `ω_i = Im(r Q q̄_i)`, `q̇_i = ω_i q_i`) | Individual `‖q_i‖²` | Total `‖Q‖²` (`N = 2`) | Total `‖Q‖²` (`N ≥ 3`) | Geometric Role |
| :--- | :--- | :--- | :--- | :--- |
| **`r = 1`** (`qOne`) | Conserved (`stateVel4_tangent`) | Strictly grows (`r_one_two_body_grows`: `+4`) | Strictly grows (`d/dt ‖Q‖² = 2 ∑ ‖ω_i‖² ≥ 0`) | **4D dissipative phase-locking** (NOT conservation!) |
| **`r = i`** (any `PureIm r`) | Conserved (`stateVel4_tangent`) | **Conserved (`0`)** (`pureIm_reaction_conserves_two_body`) | **Breaks!** (`r_i_breaks_three_body`: `q = (1, 1, i)` gives `+4 ≠ 0`) | `N = 2` cancellation accident — fails at `N = 3` |
| **3D Coupled Spins** (`ṡ_i = H_i × s_i`, symmetric `J`) | Conserved (`spinVel_conserves_selfEnergy`) | **Conserved** (`∑ ṡ_i = 0`, `dE/dt = 0`) | **Conserved for ALL `N`** (`totalSpin_conserved`, `dTotalEnergy_spinVel_zero`) | True multi-body conservative spin mechanics |

* **First Door into PDEs — Discrete Spin Chain → Spatial Microscope Limit & Hamilton's 3D Nabla (`∇² = -Δ`):**
  * On a 1D nearest-neighbor chain (`J_{i, i±1} = 1, J_{ii} = -2`, symmetric via `chainJ_sym`), every interior local field IS the exact centered second difference `s_{i+1} - 2 s_i + s_{i-1}` (`localField_chainJ_interior`, `chain_localField_eq_qSecondDiff`). Under `ToN.Math.Limits.LimAt` (`h → 0`), `(P(x+h) - 2 P(x) + P(x-h)) / h² → P''(x)` on EVERY polynomial (`secondDiff_limAt_eq_secondDeriv`), carrying discrete spin-chain torque straight to the nonlinear **Landau–Lifshitz PDE** RHS `S''(x) × S(x)` (`spinChain_limAt_landauLifshitz`) with exact pointwise sphere conservation (`landauLifshitz_conserves_norm2`).
  * On 3D multivariable polynomial quaternion fields `QField3` (whose algebraic partials `pDx, pDy, pDz` are certified genuine Microscope derivatives via `evalPoly3_hasDerivAt_x/y/z` and satisfy Clairaut symmetry `evalPoly3_clairaut_xy/xz/yz`), Hamilton's single quaternion operator **`∇ = i ∂_x + j ∂_y + k ∂_z`** (`evalQField3_nabla`) unifies `grad`, `div`, and `curl` (`nabla_scalar_eq_grad`, `nabla_pureVec_eq_neg_div_add_curl`), satisfies **`∇² = -Δ`** (`nabla_sq_eq_neg_laplacian`), and immediately projects out **`div(curl F) = 0`** (`div_curl_zero`), **`curl(grad φ) = 0`** (`curl_grad_zero`), and **`div(grad φ) = Δ φ`** (`laplacian_scalar_eq_div_grad`) as 3-line corollaries!

---

## What `ToN/physics/Spin.lean` Proves

Built directly on `import Kernel.Rules`, `import ToN.Math.Halting`, `import ToN.Math.E`, `import ToN.Math.Numbers`, `import ToN.Math.Infinity`, `import ToN.Math.Limits`, and `import ToN.Math.Calculus` (`namespace ToN.Physics.Spin`, zero proof placeholders, zero external libraries):

1. **Conservation Forces Spin Motion (`3 - 2 = 1` vs. 2D Freezing):**
   * `PureIm`, `InComplexPlane`, `qCross`, `qComm_eq_two_qCross`, `qCross_eq_half_qComm`, `qComm_ne_zero_iff_qCross_ne_zero`, `qCross_antisymm`, `qDot_qCross_cyclic`, **`qCross_triple`** (BAC-CAB), **`qNorm2_qCross`** (Lagrange identity).
   * **`freezing_in_2d`** (`2 - 2 = 0` contrast in 2D `InComplexPlane`), **`spin_torque_satisfies_conservation`**, **`conservation_forces_cross_torque`**, **`conservation_forces_spin_torque`**, **`conservation_forces_spin_torque_unique`** (`3 - 2 = 1` with explicit `λ = ⟨v, [H, s]⟩ / ‖[H, s]‖²`).
   * Limit-free `DualQ` verification: `dDot`, `dDot_eq_dMul_dConj_w`, **`dual_spinStep_conserves_selfEnergy`**, `dual_spinStep_unit_norm`, **`dual_spinStep_conserves_fieldAlignment`**.
2. **Coupled $N$-Spin Universe, Three Exact Conservation Laws, LLG Split, & Trajectory Bridge:**
   * Finite-sum quaternion helpers extending `ToN.Math.E.qSumFirst`: `qSumFirst_zero`, `qSumFirst_neg`, `qSumFirst_scale`, `qSumFirst_swap`, `qSumFirst_pureIm`, `qDot_qSumFirst_left/right`, `qCross_qSumFirst_left/right`, **`qSumFirst_antisymm_zero`**, `sumFirst_nonneg_eq_zero_iff`.
   * `SymCoupling`, `AllPureIm`, `localField`, `spinVel`, `localField_pureIm`, `spinVel_eq_half_comm`.
   * Three exact conservation laws: **`spinVel_conserves_selfEnergy`**, `pairwise_torque_antisymm`, **`totalSpin_conserved`**, `totalEnergy`, `dTotalEnergy`, **`totalEnergy_taylor_exact`**, `totalEnergy_hasDerivAt`, **`dTotalEnergy_eq_neg_sum_field_dot`**, **`dTotalEnergy_spinVel_zero`**.
   * **Honest Boundary #1:** **`asymmetric_coupling_breaks_totalSpin`** (explicit `N = 2` counterexample with `J 0 1 = 1, J 1 0 = 0`, `s 0 = i, s 1 = j`, giving total velocity `-k ≠ 0`).
   * Full LLG dynamics: `dampingVel`, `llgVel`, `llgVel_zero_damping`, `dampingVel_conserves_selfEnergy`, **`llgVel_conserves_selfEnergy`**, `qDot_field_damping_eq_norm2_cross`, **`dTotalEnergy_llg`**, **`dTotalEnergy_llg_nonpos`**, **`dTotalEnergy_llg_eq_zero_iff`**, **`dTotalEnergy_llg_strict_neg`**.
   * Continuous trajectory conservation via `Kernel.Analysis.const_of_uniform_deriv_zero`: `hasUniformDeriv_add`, **`hasUniformDeriv_sq`**, `QHasUniformDeriv`, `QTrajBoundedOn`, `qNorm2_hasUniformDeriv`, **`spin_traj_conserves_norm2`**.
3. **Exact Resolution of `N/FTN.lean`'s 4D Alignment vs. Conservation Mystery:**
   * `totalQ4`, `angVel4`, `stateVel4`, `dTotalNorm2_4`, `totalNorm2_4_taylor_exact`, `qDot_self_mul_pureIm_left`, **`stateVel4_tangent`**, **`qDot_mul_pureIm_left`**.
   * `r = 1` phase-locking: **`r_one_dTotalNorm2_eq`**, `r_one_dTotalNorm2_nonneg`, **`r_one_dTotalNorm2_eq_zero_iff`**, **`r_one_dTotalNorm2_strict_pos`**, `r_one_two_body_grows`.
   * Imaginary reaction dichotomy: **`pureIm_reaction_conserves_two_body`** (holds for EVERY pure imaginary `r` and EVERY unit pair `q₀, q₁ ∈ S³`), `r_i_conserves_two_body`, and **Honest Boundary #2:** **`r_i_breaks_three_body`** (`q₀ = 1, q₁ = 1, q₂ = i`, `r = i` gives `d/dt ‖Q‖² = 4 ≠ 0`).
4. **First Door into PDEs — Discrete Spin Chain Limit & Hamilton's 3D Nabla (`∇² = -Δ`):**
   * 1D discrete-to-continuous microscope limit: `secondDiff`, **`secondDiff_limAt_eq_secondDeriv`**, `QPoly`, `evalQPoly`, `derivQPoly`, `secondDerivQPoly`, `QLimAt`, `qSecondDiff`, `chainJ`, `chainJ_sym`, **`localField_chainJ_interior`**, **`chain_localField_eq_qSecondDiff`**, `qSecondDiff_limAt_eq_secondDeriv`, **`spinChain_limAt_landauLifshitz`**, **`landauLifshitz_conserves_norm2`**.
   * Hamilton's 3D Nabla on `Poly3` / `QField3`: `Mono3`, `Poly3`, `pDx`, `pDy`, `pDz`, genuine Microscope derivative certification (**`evalPoly3_hasDerivAt_x/y/z`**), Clairaut symmetry (**`evalPoly3_clairaut_xy/xz/yz`**), `div3`, `curl3`, `grad3`, `laplacianScalar`, `laplacian`, `nabla`, **`evalQField3_nabla`**, **`nabla_scalar_eq_grad`**, **`nabla_pureVec_eq_neg_div_add_curl`**, **`nabla_sq_eq_neg_laplacian`**, **`div_curl_zero`**, **`curl_grad_zero`**, and **`laplacian_scalar_eq_div_grad`**.
5. **Unified with `Kernel.Rules` (`spinRuleSystem`):**
   * `SpinJudgment`, `SpinRuleId`, `spinRuleSystem : Kernel.Rules.RuleSystem SpinJudgment`: soundness (**`spinRuleSystem_sound`**), universal derivability, and strict `Kernel.Rules.Independent` proofs for all five core rules (`spinRuleSystem_conservationTorque_independent`, `spinRuleSystem_nSpinConservation_independent`, `spinRuleSystem_llgDissipation_independent`, `spinRuleSystem_spinChainMicroscope_independent`, `spinRuleSystem_hamiltonNablaSq_independent`).

---

## Honest Boundaries

* **Coupling Symmetry Is Essential (`asymmetric_coupling_breaks_totalSpin`):** individual spin self-energy (`s_i · spinVel_i = 0`) holds for *every* coupling matrix `J`, but conservation of total universe spin (`∑ ṡ_i = 0`) and total interaction energy (`dE/dt = 0`) strictly require Newton's 3rd Law (`J i j = J j i`). Breaking symmetry at `N = 2` (`J 0 1 = 1, J 1 0 = 0`) creates a nonzero net torque `-k ≠ 0` immediately.
* **4D `r = 1` Alignment vs. `r = i` Two-Body Accident (`r_one_dTotalNorm2_strict_pos`, `r_i_breaks_three_body`):** in `N/FTN.lean`'s 4D spin-force dynamics (`q̇_i = Im(r Q q̄_i) · q_i`), `r = 1` is strictly dissipative phase-locking (`d/dt ‖Q‖² = 2 ∑ ‖ω_i‖² ≥ 0`), while pure imaginary `r` (`r.w = 0`, including `r = i`) conserves `‖Q‖²` identically at `N = 2` yet breaks explicitly at `N = 3` (`q = (1, 1, i)` yields `d/dt ‖Q‖² = 4 ≠ 0`). True multi-body conservation for arbitrary `N` lives in Section 2's symmetric 3D coupled spin torque (`H_i × s_i`).
* **Constructive Polynomial Field Scope (`secondDiff_limAt_eq_secondDeriv`, `nabla_sq_eq_neg_laplacian`):** the discrete-to-continuous Landau–Lifshitz PDE limit and Hamilton's 3D Nabla algebra (`∇² = -Δ`, `div(curl F) = 0`, `curl(grad φ) = 0`, `div(grad φ) = Δ φ`) are proved constructively over ALL 1D and 3D multivariable rational polynomial fields (`QPoly`, `QField3`) with genuine Microscope partial derivatives (`HasDerivAt`) and zero external libraries — without requiring weak/Sobolev distributions or PDE existence/uniqueness theory yet.
* **Standard Lean Core Axioms Only:** all 83 audited theorems depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` (with `chainJ_sym` needing only `[propext, Quot.sound]`), zero custom axioms, zero proof placeholders.
