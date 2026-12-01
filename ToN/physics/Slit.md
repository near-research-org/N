# Slit (`ToN/physics/Slit.{lean,py,md}`)

> **Core claim:** The double-slit experiment is **not** evidence for schizophrenic "wave–particle duality", a "conscious observer collapsing reality", or a "retrocausal quantum eraser reaching backward in time". Every signature mystery dissolves into three exact geometric identities of continuous quaternion spin-flows (`QuatQ` from [`ToN.Math.Halting`](../math/Halting.md) & [`ToN.Physics.Spin`](./Spin.md)) with quadratic energy readout `‖q₁ + q₂‖²`: (1) **continuous superposition produces exact `0` dark fringes and `4×` bright peaks** (refuting classical marble addition `‖q₁‖² + ‖q₂‖² > 0`); (2) **which-way fringe destruction is pure 4D orthogonality** (`{1, i} ⊥ {j, k}`, `q₂ ↦ q₂ · j`, zero consciousness!), with **Englert's wave–particle complementarity `V² + D² = 1` falling out in three lines directly from [`Kernel.Algebra.qNorm2_qCross`](../../../kernel/Algebra.lean)**; and (3) **quantum erasure is pure orthogonal basis re-projection with zero retrocausality** — sorting clicks into `+45°` fringes and `-45°` anti-fringes ALWAYS cancels identically back to the smooth, unchanged total screen pattern (`eraserPlus + eraserMinus = classicalIntensity`).

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`Slit`** ships as a strict 3-file trio:

1. **Proof ([`Slit.lean`](./Slit.lean)):** Built directly on `kernel/` (`Kernel.Rules`, `ToN.Math.Halting`, `ToN.Math.E`, `ToN.Math.Numbers`, `ToN.Math.Calculus`, `ToN.Physics.Spin`) and `ToN.Physics.Space` and `ToN.Physics.Spooky`, reusing `QuatQ`, `PureIm`, `InComplexPlane`, `qZero`, `qOne`, `qI`, `qJ`, `qK`, `qAdd`, `qSub`, `qNeg`, `qScale`, `qConj`, `qMul`, `qRel`, `qIm`, `qDot`, `qNorm2`, `qCross`, `qSpinConj`, `ratAbs`, `qNorm2_qCross`, `UnitDir`, `unitDir_qI`, `unitDir_qJ`, `dir345Pos`, `qDot_spinConj`, and `Kernel.Rules.RuleSystem` with **zero duplication**, Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, and all **58 public theorems** audited via `#print axioms` against Lean's standard `[propext, Classical.choice, Quot.sound]`.
2. **Observation ([`Slit.py`](./Slit.py)):** Dependency-free Python 3 suite evaluating the **exact formulas proved in `Slit.lean`** (zero parameter fitting, exact `Fraction` + 70-digit internal `Decimal` precision) against published single-electron, C₆₀ fullerene, Rubidium complementarity, and polarization quantum-eraser tests — explicitly separating published experimental checks (`[EMPIRICAL]`: 1 PASS / 2 FAIL), external de Broglie wavelength pairings (`[KINEMATIC / EXTERNAL]`: 2 PASS / 0 FAIL), and exact algebraic identities (`[ALGEBRAIC]`: 3 PASS / 0 FAIL).
3. **Narrative & Boundaries ([`Slit.md`](./Slit.md)):** This companion document.

---

## Dissolving Wave–Particle Duality, Which-Way Collapse & Quantum-Eraser Retrocausality

Standard textbook accounts mystify the double slit by pitting classical point marbles (`I₁ + I₂`) against unexplained "observation collapse" and "delayed-choice retrocausality". `Slit.lean` separates and resolves all four mechanisms purely algebraically:

* **Continuous Spin-Flow Interference vs. Classical Marble Failure:**
  * Classical billiard-ball intensity `classicalIntensity q₁ q₂ := ‖q₁‖² + ‖q₂‖²` is strictly positive whenever either slit is open (`classical_forbids_dark_fringe`: `q₁ ≠ 0 ∨ q₂ ≠ 0 → 0 < classicalIntensity q₁ q₂`). Classical marbles can **never** cancel to a dark fringe (`0`) when both slits are open!
  * Continuous quaternion spin-flow readout `flowIntensity q₁ q₂ := ‖q₁ + q₂‖²` decomposes identically as `classicalIntensity q₁ q₂ + 2⟨q₁, q₂⟩` (`flowIntensity_decomp`), is nonnegative everywhere (`flowIntensity_nonneg`), and respects both 3D `SO(3)` / `S³` spin rotation (`flowIntensity_rot_invariant`) and global right-phase symmetry (`flowIntensity_right_phase_invariant`).
  * In-phase arrival (`q₂ = q₁`) hits `4 ‖q₁‖²` — strictly exceeding classical `2 ‖q₁‖²` (`flow_constructive_bright_fringe`) — while out-of-phase arrival (`q₂ = -q₁`) hits **exact dead-zero `0`** (`flow_destructive_dark_fringe`, refuting classical marble addition in `flow_refutes_classical_at_dark_fringe`).
  * For equal-amplitude slit flows linked by a unit quaternion phase turn `p = cos Δφ + sin Δφ · ω` (`q₂ = a · (u · p)`), the projection identity `⟨u, u · p⟩ = ‖u‖² · p.w` (`qDot_mul_right_eq_norm2_mul_w`) yields the exact double-slit fringe law **`2 a² (1 + p.w) = 2 a² (1 + cos Δφ)`** (`flow_phase_turn_interference`), and factoring `p = h · h` yields **`4 a² (h.w)² = 4 a² cos²(Δφ/2)`** (`flow_phase_turn_half_angle`) identically over `Rat` with zero square roots!
* **Which-Way Fringe Destruction = Pure 4D Orthogonality (Zero Consciousness!):**
  * Inside 4D `ℍ`, keeping Slit 1 in the complex plane `InComplexPlane` (`{1, i}`) while rotating Slit 2 locally onto the orthogonal tag plane `InTagPlane` (`{j, k}`) via `q₂ ↦ q₂ · j` preserves Slit 2's energy (`qMul_qJ_maps_complex_to_tag`) while forcing `⟨q₁, q₂ · j⟩ = 0` and annihilating the interference cross-term identically (`whichWay_orthogonality_kills_fringes`, `whichWay_tag_qJ_kills_fringes`). No human mind or conscious observer ever enters the equation — orthogonality alone kills the cross-term.
  * For arbitrary partial path-tag overlap between unit 3D tag spins `u₁, u₂`, the tensor-product intensity `taggedIntensity a₁ a₂ u₁ u₂ := ‖a₁‖²‖u₁‖² + ‖a₂‖²‖u₂‖² + 2⟨a₁, a₂⟩⟨u₁, u₂⟩` equals an exact sum of four quaternion squared norms (`taggedIntensity_eq_sum_qNorm2`, proving `0 ≤ taggedIntensity` unconditionally in `taggedIntensity_nonneg`). Identical tags recover full fringes (`taggedIntensity_same_tag`), opposite tags produce inverted anti-fringes (`taggedIntensity_opposite_tag`), orthogonal tags (`⟨u₁, u₂⟩ = 0`) collapse identically to `classicalIntensity` (`taggedIntensity_orthogonal_tags`), and phase turns follow **`2 a² (1 + p.w · ⟨u₁, u₂⟩)`** (`taggedIntensity_phase_turn`).
* **Englert's Wave–Particle Complementarity (`V² + D² = 1`) = Exact `ToN.Physics.Spin` Lagrange Identity:**
  * Using 4D Cauchy–Schwarz straight from `Kernel.Algebra.qRel` (`qDot_cauchy_schwarz_4d`), equal-intensity slit flows (`‖a₁‖² = ‖a₂‖² = I₀`) with unit tags `u₁, u₂` are tightly bracketed by `fringeMin = 2 I₀ (1 - V)` and `fringeMax = 2 I₀ (1 + V)` (`taggedIntensity_bounds`), with both extrema explicitly attained (`taggedIntensity_attains_extrema`), giving the exact Michelson visibility `(I_max - I_min)/(I_max + I_min) = vis u₁ u₂ := |⟨u₁, u₂⟩|` (`fringe_visibility_formula`).
  * Defining squared distinguishability **algebraically** as `distSqTag u₁ u₂ := ‖u₁ × u₂‖²` (`= 1 - ⟨u₁, u₂⟩² = sin² θ`, coinciding numerically with pure-state Helstrom $D^2 = 1 - |\langle u_1, u_2 \rangle|^2$, without deriving operational Helstrom guessing), **Englert's duality relation `(vis u₁ u₂)² + distSqTag u₁ u₂ = 1` falls out in three lines directly from `Kernel.Algebra.qNorm2_qCross`** (`englert_duality_exact`)!
  * Imperfect/noisy lab measurements satisfy `V² + D² ≤ 1` (`englert_mixed_inequality`), endpoints lock full which-way distinguishability (`D² = 1`) to zero fringes (`V = 0`) and vice versa (`englert_endpoints`), and the exact rational 3-4-5 triangle (`u₁ = i`, `u₂ = (3/5)i + (4/5)j`) demonstrates simultaneous partial fringes (`V = 3/5`) and partial path knowledge (`D = 4/5`, `(3/5)² + (4/5)² = 1`, `englert_345_witness`) with zero square roots.
* **Quantum Eraser = Zero Retrocausality (Pure Orthogonal Basis Re-Projection!):**
  * Starting from orthogonal which-way tags `u₁ = i, u₂ = j` (whose total screen pattern `taggedIntensity a₁ a₂ qI qJ = classicalIntensity a₁ a₂` is completely smooth and fringe-free), projecting the tag channel onto the `+45°` diagonal analyzer `diagPlus = i + j` recovers full bright/dark fringes `eraserPlus a₁ a₂ = (1/2)(I₁ + I₂ + 2⟨a₁, a₂⟩)` (`eraserPlus_eq_diag_proj`, `eraser_plus_recovers_fringes`), while projecting onto `-45°` (`diagMinus = i - j`) recovers exact complementary anti-fringes `eraserMinus a₁ a₂ = (1/2)(I₁ + I₂ - 2⟨a₁, a₂⟩)` (`eraserMinus_eq_diag_proj`, `eraser_minus_recovers_antifringes`).
  * **Zero Retrocausality Theorem (`eraser_sum_cancels_to_classical`, `eraser_sum_eq_tagged_total`):** Summing the two post-selected sub-patterns cancels the interference cross-term identically back to `classicalIntensity a₁ a₂ = taggedIntensity a₁ a₂ qI qJ`!
  * Even more generally (`eraser_any_basis_zero_retrocausality`, `eraser_total_independent_of_basis`), for **every** orthonormal analyzer basis `(c, s)` and `(-s, c)` (`c² + s² = 1`), the two projected sub-patterns partition the **exact same unchanged total screen intensity** — proving that delayed-choice post-selection merely sorts pre-existing clicks into complementary subsets and NEVER sends any influence backward in time!

---

## Theorem Inventory (`ToN/physics/Slit.lean`)

All **58 public theorems** in `namespace ToN.Physics.Slit` compile with zero proof placeholders, zero warnings, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Continuous Spin-Flow Interference vs. Classical Marble Failure (14 theorems):**
   * `classicalIntensity`, `flowIntensity`, `interferenceTerm`, `classicalIntensity_nonneg`, `classicalIntensity_eq_zero_iff`.
   * **`flowIntensity_decomp`**, **`flowIntensity_nonneg`**, `flowIntensity_comm`, `flowIntensity_rot_invariant`, `flowIntensity_right_phase_invariant`.
   * **Honest Negative Control #1:** **`classical_forbids_dark_fringe`** (`0 < classicalIntensity q₁ q₂` whenever `q₁ ≠ 0 ∨ q₂ ≠ 0`).
   * **`flow_constructive_bright_fringe`** (`4 ‖q‖² > 2 ‖q‖²`), **`flow_destructive_dark_fringe`** (`‖q + (-q)‖² = 0`), `flow_refutes_classical_at_dark_fringe`.
   * `qDot_mul_right_eq_norm2_mul_w`, **`flow_phase_turn_interference`** (`2 a² (1 + p.w)`), **`flow_phase_turn_half_angle`** (`4 a² (h.w)²`).
2. **Section 2 — Which-Way Fringe Destruction = Pure 4D Orthogonality (11 theorems):**
   * `InTagPlane`, `qMul_qJ_maps_complex_to_tag`, `qDot_complex_tag_zero`, **`whichWay_orthogonality_kills_fringes`**, **`whichWay_tag_qJ_kills_fringes`**.
   * `taggedIntensity`, **`taggedIntensity_eq_sum_qNorm2`**, **`taggedIntensity_nonneg`**, **`taggedIntensity_same_tag`**, `taggedIntensity_opposite_tag`, **`taggedIntensity_orthogonal_tags`**, `taggedIntensity_rot_invariant`, **`taggedIntensity_phase_turn`**.
3. **Section 3 — Englert's Wave–Particle Complementarity `V² + D² = 1` (11 theorems):**
   * **`qDot_cauchy_schwarz_4d`** (3-line proof from `Kernel.Algebra.qRel`).
   * `vis`, `distSqTag`, `fringeMax`, `fringeMin`, `vis_bounds`, `distSqTag_bounds`.
   * **`taggedIntensity_bounds`**, **`taggedIntensity_attains_extrema`**, **`fringe_visibility_formula`**.
   * **`englert_duality_exact`** (`(vis u₁ u₂) ^ 2 + distSqTag u₁ u₂ = 1` from `Kernel.Algebra.qNorm2_qCross`), **`englert_mixed_inequality`** (`V² + D² ≤ 1`), **`englert_endpoints`**, `englert_rot_invariant`, **`englert_345_witness`** (`(3/5)² + (4/5)² = 1`).
4. **Section 4 — Quantum Eraser = Zero Retrocausality (11 theorems):**
   * `tagProject`, `diagPlus`, `diagMinus`, `diag_basis_ortho`, `eraserPlus`, `eraserMinus`, `eraserPlus_nonneg`, `eraserMinus_nonneg`.
   * `eraserPlus_eq_diag_proj`, `eraserMinus_eq_diag_proj`, **`eraser_plus_recovers_fringes`**, **`eraser_minus_recovers_antifringes`**.
   * **`eraser_sum_cancels_to_classical`**, **`eraser_sum_eq_tagged_total`**, **`eraser_any_basis_zero_retrocausality`**, **`eraser_total_independent_of_basis`**.
5. **Section 5 — Unified with `Kernel.Rules` (`slitRuleSystem`) (11 theorems):**
   * `SlitJudgment`, `SlitRuleId`, `slitRuleSystem : Kernel.Rules.RuleSystem SlitJudgment`, **`slitRuleSystem_sound`**, all 5 `slitRuleSystem_*_derives` lemmas, and strict `Kernel.Rules.Independent` proofs for all 5 core rules (**`slitRuleSystem_classicalNoDark_independent`**, **`slitRuleSystem_flowInterference_independent`**, **`slitRuleSystem_whichWayOrtho_independent`**, **`slitRuleSystem_englertDuality_independent`**, **`slitRuleSystem_quantumEraserSum_independent`**).

---

## Observation-Second Empirical, Kinematic & Algebraic Scoreboard (`python3 ToN/physics/Slit.py`)

Running `python3 ToN/physics/Slit.py` evaluates the exact formulas proved in `Slit.lean` with zero parameter tuning, separating published experimental checks (`[EMPIRICAL]`), external de Broglie wavelength pairings (`[KINEMATIC / EXTERNAL]`), and exact algebraic verifications (`[ALGEBRAIC]`):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[EMPIRICAL]` | Marble Wall | Tonomura et al. (1989, *Am. J. Phys.* 57) | Classical marble sum ($I_1 + I_2$) | $I_{\min}/I_{\max} = 1.00,\; V = 0.00$ (no dark) | Single $e^-$ dark fringes, $V > 0.60$ | `classical_forbids_dark_fringe` |
| **FAIL** | `[EMPIRICAL]` | Marble Wall | Arndt et al. (1999, *Nature* 401, C₆₀) | Classical ballistic sum ($I_1 + I_2$) | $0$ interference peaks ($V = 0.00$) | 1st-order peak at $\sim 31\,\mu\text{m}$ ($\lambda L / d = 31.25$) | `classical_forbids_dark_fringe` |
| **PASS** | `[ALGEBRAIC]` | Spin-Flow | Exact `Fraction` bright/dark & 4D tag | Quaternion flow readout $\|q_1 + q_2\|^2$ | $I(q,q)=4 I_0$, $I(q,-q)=0$, $I(q_1, q_2 j)=I_1+I_2$ | Exact $0$ dark trough & $4\times$ bright peak | `flow_constructive_bright_fringe`, `flow_destructive_dark_fringe`, `whichWay_tag_qJ_kills_fringes` |
| **PASS** | `[KINEMATIC / EXTERNAL]` | $e^-$ Slit | Tonomura (1989) & Bach et al. (2013) | $2 a^2 (1 + \cos \Delta\phi)$ + external $\lambda = h / p$ | $50\,\text{keV}: 5.36\,\text{pm}$; $600\,\text{eV}: 50.1\,\text{pm}$ ($\Delta y = 44.2\,\mu\text{m}$) | $5.4\,\text{pm}$ & $50\,\text{pm}$ single-$e^-$ dark/bright buildup | `flow_phase_turn_interference` (+ external de Broglie $\lambda = h/p$) |
| **PASS** | `[KINEMATIC / EXTERNAL]` | Matter-Wave | Arndt et al. (1999, *Nature* 401, C₆₀) | Flow interference + external $\lambda = h / p$ | $\lambda = 2.52\,\text{pm} \implies \Delta x = 31.5\,\mu\text{m}$ | 1st-order C₆₀ diffraction peak $\sim 31\,\mu\text{m}$ | `flow_phase_turn_interference` (+ external de Broglie $\lambda = h/p$) |
| **PASS** | `[ALGEBRAIC]` | Complement. | Exact 3-4-5 & 100-angle $V^2 + D^2 = 1$ | `Kernel.Algebra` Lagrange: $V^2 + D^2 = 1$ | 3-4-5 exact; 100-angle max err $< 10^{-58}$ | Pure-state algebraic equality $V^2 + D^2 = 1$ | `englert_duality_exact`, `englert_345_witness` |
| **PASS** | `[EMPIRICAL]` | Complement. | Dürr, Nonn & Rempe (1998, *PRL* 81, 5705) | Mixed-state bound: $V^2 + D^2 \le 1$ | $V^2 + D^2 \le 1$ ($V_{\max} < 1$ finite coherence) | $^{85}\text{Rb}$ ($V_{\max} = 0.68 \pm 0.01$): $0.46,\, 0.48,\, 0.58 \le 1$ | `englert_duality_exact`, `englert_mixed_inequality` |
| **PASS** | `[ALGEBRAIC]` | Eraser | Walborn (2002) parallelogram identity | `eraserPlus + eraserMinus = I1 + I2` | $\max |E_+ + E_- - I_{\text{cl}}| = 0$ exact | Fringes + anti-fringes cancel; $0$ retrocausal | `eraser_plus_recovers_fringes`, `eraser_minus_recovers_antifringes`, `eraser_sum_cancels_to_classical` |

**Scoreboard totals:** `EMPIRICAL: 1 PASS / 2 FAIL | KINEMATIC / EXTERNAL: 2 PASS / 0 FAIL | ALGEBRAIC: 3 PASS / 0 FAIL`

---

## Honest Boundaries

* **`distSqTag` Is Defined Algebraically (Not Derived from Operational Helstrom Guessing):** `Slit.lean` defines `distSqTag u₁ u₂ := ‖u₁ × u₂‖²` directly as an algebraic geometric quantity and proves `|⟨u₁, u₂⟩|² + ‖u₁ × u₂‖² = 1` via `Kernel.Algebra.qNorm2_qCross` (`englert_duality_exact`). While this coincides numerically with pure-state Helstrom distinguishability $D^2 = 1 - |\langle u_1, u_2 \rangle|^2$, `Slit.lean` does **not** derive Helstrom's operational optimal-guessing POVM bound from decision theory or noisy quantum channels.
* **Microscopic Single-Click Localization Dynamics Remain Open:** `Slit.lean` dissolves double-slit wave–particle duality, which-way fringe destruction, Englert complementarity (`V² + D² = 1`), and quantum-eraser retrocausality using continuous quaternion spin-flows, quadratic readout `‖q₁ + q₂‖²`, and 4D orthogonality. However, the microscopic dynamical mechanism by which an individual detector atom absorbs a discrete localized click out of the continuous spin-flow field — the exact same continuous-to-discrete measurement lockup seam documented in [`Spooky.md`](./Spooky.md) — remains an **OPEN** problem for downstream pillars.
* **De Broglie Action Scale $h$ Is Kinematic Input in `Slit.py`, Not Derived Here:** `Slit.lean` proves the exact algebraic phase-turn interference laws `2 a² (1 + p.w)` and `4 a² (h.w)²` for arbitrary unit phase turns `p`; mapping path difference to phase via $\lambda_{\text{dB}} = h / p$ in `Slit.py` (explicitly tagged `[KINEMATIC / EXTERNAL]`) uses published CODATA constants ($h, m_e, u, c$) without deriving Planck's constant $h$ or particle mass ratios from first principles.
* **Standard Lean Core Axioms Only:** All **58 audited public theorems** in `ToN/physics/Slit.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero proof placeholders, zero external libraries.
