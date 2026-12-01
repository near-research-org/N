# Spooky (`ToN/physics/Spooky.{lean,py,md}`)

> **Core claim:** "Spooky action at a distance" (Bell's theorem & the CHSH inequality) is **not** a breakdown of reality, nor does it create time-travel paradoxes. What Bell's theorem actually kills is the assumption that entangled spins carry **pre-snapped local `Bool` lookup tables** (`±1` instructions for every future angle) — the exact same discrete-lens trap dissolved in [`ToN.Math.Halting`](../math/Halting.md). When a zero-total-spin singlet pair obeys exact conservation (`sA + sB = 0`, from [`ToN.Physics.Spin`](./Spin.md)) together with continuous relational spin agreement (`spinAgree := Kernel.Algebra.qAgree = (1 + ⟨u, v⟩)/2`) inside flat [`ToN.Physics.Space`](./Space.md), the correlation `E(a, b) = -a · b` drops out immediately — **beating Bell's local wall `|S| ≤ 2` constructively with exact rational 3-4-5 axes (`|S| = 14/5 = 2.8 > 2`), hitting Tsirelson's exact quantum ceiling `S² ≤ 8` in four lines from 3D cross-product torque, preserving exact no-signaling (`P(Bob = +1 | a) = 1/2`), and preserving zero time-travel loops on flat space's global "now" foliation!**

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`Spooky`** ships as a strict 3-file trio:

1. **Proof ([`Spooky.lean`](./Spooky.lean)):** Built directly on `kernel/` (`Kernel.Rules`, `ToN.Math.Halting`, `ToN.Math.E`, `ToN.Physics.Spin`) and `ToN.Physics.Space`, reusing `QuatQ`, `PureIm`, `qDot`, `qNorm2`, `qCross`, `qNorm2_qCross`, `qAgree`, `qRel_w_eq_dot`, `qSpinConj`, `sumFirst`, `ratAbs`, `totalSpin_conserved`, `rigidAct`, `distSq_rigidAct`, `ClockFactor`, and `lorentzT` with **zero duplication**, Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, and all **53 public theorems** audited via `#print axioms` against Lean's standard `[propext, Classical.choice, Quot.sound]`.
2. **Observation ([`Spooky.py`](./Spooky.py)):** Dependency-free Python 3 suite evaluating the **exact formulas proved in `Spooky.lean`** (zero parameter fitting, exact `Fraction` + 60-digit `Decimal` precision) against published Bell–CHSH experiments — printing a disaggregated Empirical & Algebraic scoreboard (`EMPIRICAL: 1 PASS / 3 FAIL | ALGEBRAIC: 4 PASS / 0 FAIL`) showing local hidden-variable negative controls **FAIL** decisively against Aspect, Grangier & Roger (1982), Hensen et al. (2015), and Storz et al. (2023), while all three measurements sit cleanly inside $(2, 2\sqrt{2}]$ and all rational Bell, Pell–Silver Tsirelson convergence, no-signaling, and flat-space causality checks **PASS**.
3. **Narrative & Boundaries ([`Spooky.md`](./Spooky.md)):** This companion document.

---

## Dissolving "Spooky Action at a Distance" in Flat `ToN.Physics.Space`

Standard textbooks present Bell's theorem as an unresolvable mystery because they combine two unspoken assumptions: (1) local outcomes must be pre-snapped into static `Bool` / `±1` instructions at creation, and (2) relativistic spacetime has no global "now", so any instantaneous link looks like backward-in-time causation. `Spooky.lean` separates and resolves every piece cleanly:

* **Why Local Pre-Snapped `Bool` Models Fail (`|S| ≤ 2`):**
  * For any static local assignments $a_1, a_2, b_1, b_2 \in \{-1, +1\}$, the CHSH combination $a_1 b_1 + a_1 b_2 + a_2 b_1 - a_2 b_2$ can only equal $+2$ or $-2$ (`local_chsh_deterministic_bound`).
  * Averaging over **any** finite hidden-variable probability distribution $w_i \ge 0, \sum w_i = 1$ stays strictly trapped inside $|S| \le 2$ (`local_chsh_mixture_bound`, and `local_bool_hv_bound` for `Bool` lookup tables).
  * Just as in `ToN.Math.Halting`, forcing continuous 3D spin geometry through a static pre-snapped `Bool` lens creates an artificial ceiling (`|S| ≤ 2`) that nature violates.
* **Conservation-Coupled Opposite Spins (`E(a, b) = -a · b`):**
  * A singlet pair in flat 3D space satisfies exact total-spin conservation `sA + sB = 0` (`SingletPair`, forcing `sB = -sA` via `singletPair_opposite`, backed dynamically by `Kernel.Conservation.totalSpin_conserved` in `singlet_two_body_torque_balanced`).
  * Postulating the singlet/Born readout law via `ToN.Math.Halting`'s continuous relational agreement `spinAgree u v := qAgree u v = (1 + u · v) / 2` together with exact anti-correlation `sB = -sA` produces joint outcome probabilities `pPP = pMM = (1 - a · b) / 4` and `pPM = pMP = (1 + a · b) / 4`, which are valid probabilities summing to `1` (`singlet_probs_valid`), give 100% same-axis anti-correlation (`singlet_same_axis_anticorrelated`), 100% opposite-axis correlation (`singlet_opposite_axis_correlated`), exact `E(a, b) = -a · b` (`singlet_corr_eq_neg_dot`), and exact 3D `SO(3)` / `S³` rotational invariance (`singlet_corr_rot_invariant`).
* **Constructive Bell Violation & Exact 4-Line Tsirelson Ceiling (`S² ≤ 8`):**
  * Zero square roots are needed to falsify every local hidden-variable model: exact rational 3-4-5 unit axes `a₁ = i`, `a₂ = j`, `b₁ = (3/5)i + (4/5)j`, `b₂ = (3/5)i - (4/5)j` yield `S = -14/5`, `|S| = 2.8 > 2` (`spooky_beats_bell_345`, proving formal Bell's Theorem in `spooky_rules_out_all_local_hv`).
  * Exact rational 20-21-29 unit axes reach `|S| = 82/29 ≈ 2.8276` (`S² = 6724/841 = 8 - 4/841`, within `0.030%` of Tsirelson's ceiling `2√2`, `spooky_beats_bell_20_21_29`).
  * **Tsirelson's quantum bound `S² ≤ 8` falls out in four lines** (`spooky_tsirelson_ceiling`): write `S = -(a₁·(b₁ + b₂) + a₂·(b₁ - b₂))`, apply `(x + y)² ≤ 2(x² + y²)`, invoke 3D Cauchy–Schwarz straight from `Kernel.Algebra.qNorm2_qCross` (`‖a × v‖² ≥ 0`), and close with the parallelogram identity `‖b₁ + b₂‖² + ‖b₁ - b₂‖² = 4`.
  * **Non-Vacuous Constructive Rational Approach to `S² = 8` (`spooky_diagonal_chsh_defect`, `spooky_tsirelson_rat_approach`):** Because `√2 ∉ ℚ`, `Spooky.lean` avoids any vacuous `2 c² = 1` assumption over `Rat`. Instead, for EVERY rational Pythagorean pair `c² + s² = 1`, `spooky_diagonal_chsh_defect` proves exact `S² = 4(c + s)² = 8 - 4(c - s)²`, and `spooky_tsirelson_rat_approach` constructs explicit Pell–Silver Pythagorean unit axes (`(3,4,5)`, `(21,20,29)`, `(119,120,169)`, ...) hitting `8 - ε < S² < 8` for EVERY `ε > 0`!
* **Exact No-Signaling & Zero Time-Travel Paradoxes in Flat `ToN.Physics.Space`:**
  * Summing over Alice's outcomes gives `P(Bob = +1 | a) = pPP + pMP = 1/2` identically for **every** `a, b` (`spooky_no_signaling_bob`, `spooky_no_signaling_alice`) — zero faster-than-light telegraphing!
  * Even better, because `ToN.Physics.Space` preserves a single flat 3D space with a global "now" coordinate `t`, combining strictly forward-in-time links (`e₁.t < e₂.t`) with instantaneous same-"now" conservation links (`e₁.t = e₂.t ∧ e₁.pos ≠ e₂.pos`) is strictly `SE(3)`-invariant (`causalStep_rigidAct_invariant`), strictly monotone (`flat_space_causal_monotone`: `e₁.t ≤ e₂.t`), and **provably free of grandfather-paradox closed causal loops** (`flat_space_no_time_travel_loop`: `e₁.t < e₃.t ∧ e₃ ≠ e₁`).
  * Why do moving clocks seem to show an instantaneous link going "backward in time"? `lorentzT_apparent_offset_of_global_now` proves that a moving observer's light-synced clock `ToN.Physics.Space.lorentzT` assigns `lorentzT(t, x₂) - lorentzT(t, x₁) = -v(x₂ - x₁)/(r c²)` to a simultaneous flat-space link — purely a coordinate artifact of light-flash clock desynchronization (`ToN.Physics.Space.light_sync_desync_exact`), never backward travel in global time `t`!

---

## Theorem Inventory (`ToN/physics/Spooky.lean`)

All **53 public theorems** in `namespace ToN.Physics.Spooky` compile with zero proof placeholders, zero warnings, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Local Pre-Snapped `Bool` / `±1` Hidden-Variable Bell–CHSH Wall:**
   * `IsSpinSign`, `boolToSpin`, `boolToSpin_isSpinSign`, `chshVal`, `localCorr`.
   * **`local_chsh_deterministic_bound`** (`s = 2 ∨ s = -2`, `ratAbs s ≤ 2`, `s * s = 4`).
   * **`local_chsh_mixture_bound`** (`ratAbs S ≤ 2 ∧ S * S ≤ 4` for arbitrary finite hidden-variable distributions).
   * **`local_bool_hv_bound`** (direct `ToN.Math.Halting` `Bool`-snapping wall corollary).
2. **Section 2 — Conservation-Coupled Opposite Spins (`ToN.Math.Halting` + `ToN.Physics.Spin`):**
   * `UnitDir`, `unitDir_qI`, `unitDir_qJ`, `unitDir_qK`, `unitDir_neg`, `unitDir_spinConj`.
   * `SingletPair`, **`singletPair_opposite`**, `singletPair_of_unitDir`, `singletPair_rot_invariant`, **`singlet_two_body_torque_balanced`** (direct `Kernel.Conservation.totalSpin_conserved` bridge).
   * `spinAgree` (`:= Kernel.Algebra.qAgree`), `spinAgree_eq`, `spinAgree_neg_right`, `pPP`, `pPM`, `pMP`, `pMM`, `singletCorr`, `pPP_eq`, `pPM_eq`, `pMP_eq`, `pMM_eq`.
   * **`unitDir_dot_bound`**, **`singlet_probs_valid`**, **`singlet_corr_eq_neg_dot`**, **`singlet_same_axis_anticorrelated`**, **`singlet_opposite_axis_correlated`**, `qDot_spinConj`, **`singlet_corr_rot_invariant`**.
3. **Section 3 — Constructive Bell Violation & Exact Tsirelson Ceiling (`S² ≤ 8`):**
   * `singletCHSH`, `dir345Pos`, `dir345Neg`, `dir202129Pos`, `dir202129Neg`, `diagDirPos`, `diagDirNeg`, `pellPair`.
   * **`spooky_beats_bell_345`** (`|S| = 14/5 = 2.8 > 2`), **`spooky_rules_out_all_local_hv`** (formal Bell's Theorem), **`spooky_beats_bell_20_21_29`** (`|S| = 82/29`, `S² = 6724/841`).
   * `qDot_cauchy_schwarz_3d` (from `Kernel.Algebra.qNorm2_qCross`), `qNorm2_parallelogram`, **`spooky_tsirelson_ceiling`** (`S * S ≤ 8`), **`spooky_diagonal_chsh_defect`** (`S² = 4(c + s)² = 8 - 4(c - s)²`), **`spooky_tsirelson_rat_approach`** (`∀ ε > 0, ∃ b₁ b₂, 8 - ε < S² < 8`).
4. **Section 4 — Exact No-Signaling & Flat-Space Global-"Now" Causal Consistency (`ToN.Physics.Space`):**
   * **`spooky_no_signaling_bob`**, **`spooky_no_signaling_alice`**, `spooky_no_signaling_bob_indep`, `spooky_no_signaling_alice_indep`.
   * `FlatEvent`, `CausalStep`, `CausalChain`, **`causalStep_rigidAct_invariant`** (via `ToN.Physics.Space.distSq_rigidAct`), **`flat_space_causal_monotone`**, **`flat_space_no_time_travel_loop`**, **`lorentzT_apparent_offset_of_global_now`** (via `ToN.Physics.Space.lorentzT`).
5. **Section 5 — Unified with `Kernel.Rules` (`spookyRuleSystem`):**
   * `SpookyJudgment`, `SpookyRuleId`, `spookyRuleSystem : Kernel.Rules.RuleSystem SpookyJudgment`, **`spookyRuleSystem_sound`**, all 5 `spookyRuleSystem_*_derives` lemmas, and strict `Kernel.Rules.Independent` proofs for all 5 rules (**`spookyRuleSystem_localBellWall_independent`**, **`spookyRuleSystem_singletBeatsBell_independent`**, **`spookyRuleSystem_tsirelsonCeiling_independent`**, **`spookyRuleSystem_noSignaling_independent`**, **`spookyRuleSystem_flatSpaceAcyclic_independent`**).

---

## Observation-Second Empirical & Algebraic Scoreboard (`python3 ToN/physics/Spooky.py`)

Running `python3 ToN/physics/Spooky.py` evaluates the exact formulas proved in `Spooky.lean` with zero parameter tuning (**`EMPIRICAL: 1 PASS / 3 FAIL | ALGEBRAIC: 4 PASS / 0 FAIL`**):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[EMPIRICAL]` | Bell Wall | Aspect, Grangier & Roger (1982, PRL 49, 91) | Local hidden variables ($\|S\| \le 2$) | $\|S\| \le 2.000$ ($46.5\sigma$ off) | $2.697 \pm 0.015$ | `local_chsh_mixture_bound` |
| **FAIL** | `[EMPIRICAL]` | Bell Wall | Hensen et al. (2015, Nature 526, 1.3 km) | Local hidden variables ($\|S\| \le 2$) | $\|S\| \le 2.000$ ($2.1\sigma$ off) | $2.42 \pm 0.20$ ($p = 0.039$) | `local_chsh_mixture_bound` |
| **FAIL** | `[EMPIRICAL]` | Bell Wall | Storz et al. (2023, Nature 617, ETH) | Local hidden variables ($\|S\| \le 2$) | $\|S\| \le 2.000$ ($22.6\sigma$ off) | $2.0747 \pm 0.0033$ | `local_chsh_mixture_bound` |
| **PASS** | `[ALGEBRAIC]` | Rational Bell | Exact 3-4-5 unit axes (zero $\sqrt{\cdot}$) | Conservation-coupled spins ($E = -a \cdot b$) | $\|S\| = 14/5 = 2.8000$ ($> 2$) | Exact $\mathbb{Q}$: $S^2 = 196/25 = 8 - 4/25 > 4$ | `spooky_beats_bell_345`, `spooky_diagonal_chsh_defect` |
| **PASS** | `[ALGEBRAIC]` | Rational Bell | Exact 20-21-29 & Pell–Silver approach | $S^2 = 8 - 4(c - s)^2$ (non-vacuous $\mathbb{Q}$) | $\|S\| = 82/29 = 2.8276$ ($S^2 = 8 - 4/841$) | Approaches $2\sqrt{2} = 2.828427$ arbitrarily | `spooky_beats_bell_20_21_29`, `spooky_diagonal_chsh_defect`, `spooky_tsirelson_rat_approach` |
| **PASS** | `[EMPIRICAL]` | Tsirelson | All 3 Bell tests bracketed in $(2, 2\sqrt{2}]$ | Singlet ceiling: $2 < \|S\| \le 2\sqrt{2}$ | $2.000 < \|S\| \le 2.8284$ ($S^2 \le 8$) | $2.697, 2.42, 2.0747 \in (2, 2.8284]$ | `spooky_tsirelson_ceiling`, `spooky_tsirelson_rat_approach` |
| **PASS** | `[ALGEBRAIC]` | No-Signaling | $360^\circ$ Alice/Bob marginal sweep | $P(\text{Bob}=+1 \mid a) = p_{++} + p_{-+} = 1/2$ | $\max \|P(\text{Bob}=+1 \mid a) - 0.5\| = 0$ exact | Exact $1/2$ (zero remote dependence) | `spooky_no_signaling_bob`, `spooky_no_signaling_alice` |
| **PASS** | `[ALGEBRAIC]` | Causality | 1,000 mixed forward+instant chains | Flat `ToN.Physics.Space` global-"now" foliation | $0$ backward-time loops / $1000$ | $0$ grandfather paradoxes ($t_{\text{start}} < t_{\text{end}}$) | `flat_space_causal_monotone`, `flat_space_no_time_travel_loop` |

---

## Honest Boundaries

* **`pPP..pMM` Postulates the Singlet / Born Probability Law (Debt 2):** `Spooky.lean` defines the four joint outcome probabilities `pPP, pPM, pMP, pMM` explicitly from `Kernel.Algebra.qAgree` (`(1 + ⟨u, v⟩)/2`) plus exact singlet anti-correlation — it **postulates** the quantum singlet/Born probability law rather than deriving single-click probabilistic lockup microscopically from deterministic spin dynamics. Deriving the microscopic dynamical process by which a continuous spin-1/2 state locks onto a discrete detector axis `±a` with Born weights remains **Debt 2** (an **OPEN** problem for downstream pillars).
* **Radiative Signals Propagate at Finite Speed $c$, Not Instantaneously:** Instantaneous conservation coupling carries zero controllable information (`spooky_no_signaling_bob/alice`). Physical energy transport and radiative waves — electromagnetic radiation (light) and gravitational radiation (e.g., GW170817 / GRB 170817A, bounding $|c_{\text{GW}} - c|/c < 10^{-15}$) — propagate through flat `ToN.Physics.Space` at finite speed $c$.
* **Standard Lean Core Axioms Only:** All **53 audited public theorems** in `ToN/physics/Spooky.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero proof placeholders, zero external libraries, and zero vacuous rational hypotheses.
