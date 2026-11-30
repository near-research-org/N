# Space (`physics/ToE/Space.{lean,py,md}`)

> **Core claim:** Flat 3D Euclidean space ($\operatorname{Im}\mathbb{H}$ under `DualQ` rigid frames $SE(3)$, zero spatial curvature, zero preferred origin) does **not** collapse at Michelson–Morley or Kennedy–Thorndike — **only naive rigid uncontracted rods and undilated clocks collapse!** Once moving matter obeys the exact kinematic clock/contraction factor $r$ ($r^2 + (v/c)^2 = 1$), flat 3D space with physical rod contraction ($L_\parallel = r L$), slowed clocks ($d\tau = r\,dt$), and midpoint light-flash synchronization ($r\,\Delta t = v L / c^2$) is **algebraically isomorphic to 3+1D Minkowski `BiQuatQ` spacetime** — preserving the exact quadratic interval, invariant light speed $\pm c$, complete observational reciprocity, exact Einstein velocity composition, and Ives–Stilwell Doppler invariance, with **zero spatial curvature**.

---

## Proof-First, Observation-Second

Like every pillar in `physics/ToE/`, **Pillar 1 (`Space`)** ships as a strict 3-file trio:

1. **Proof ([`Space.lean`](./Space.lean)):** Built directly on `mathematics/FTN/` (`FTN.Axioms`, `FTN.Halting`, `FTN.E`, `FTN.Calculus`, `FTN.Spin`), reusing `QuatQ`, `DualQ`, `BiQuatQ`, `PureIm`, `qNorm2`, `qDot`, `qSpinConj`, `rigidFrame`, `rigidFrame_comp`, `rigidFrame_conj_eq_inv`, and `biQuat_minkowski_interval` with **zero duplication**, Lean 4.34.1 core only, zero Mathlib, `set_option autoImplicit false`, zero `sorry`, zero warnings, and all **54 public theorems** audited via `#print axioms` against Lean's standard `[propext, Classical.choice, Quot.sound]`.
2. **Observation ([`Space.py`](./Space.py)):** Dependency-free Python 3 suite evaluating the **exact formulas proved in `Space.lean`** (zero parameter fitting, 60-digit `Decimal` precision + exact `Fraction` checks) against published experiments — proving both that naive rigid-rod/undilated countermodels **FAIL** decisively and that the proved flat-space Lorentz–Bell model **PASSES** every flat-space test while flagging out-of-scope physics honestly as **OPEN**.
3. **Narrative & Boundaries ([`Space.md`](./Space.md)):** This companion document.

---

## Why Flat Space Survives Michelson–Morley — And Recovers Minkowski `BiQuatQ` Exactly

A common pitfall when keeping space flat ($\operatorname{Im}\mathbb{H}$, zero curvature) is assuming rods remain rigid ($L_\parallel = L$) while only clocks slow down ($d\tau = r\,dt$). `Space.lean` machine-verifies **both** the exact failure of that naive model **and** the exact Lorentz–Bell equivalence that resolves it:

* **Flat 3D Euclidean Space ($\operatorname{Im}\mathbb{H}$ + `DualQ` $SE(3)$):**
  * Points live in pure imaginary quaternions (`PureIm q := q.w = 0`), with squared distance `distSq p q := qNorm2 (qSub p q)` and rigid action `rigidAct u t p := qAdd t (qSpinConj u p)`.
  * Translation invariance (`distSq_translate`, zero preferred origin), exact 3D rotational isotropy (`distSq_rotate`), full $SE(3)$ distance invariance (`distSq_rigidAct`), direct `DualQ` frame action & inverse bridges (`rigidFrame_act_point`, `rigidAct_comp`, `rigidAct_inv`, `rigidFrame_inv_act_point` via `FTN.Calculus.rigidFrame_comp` and `rigidFrame_conj_eq_inv`), and exact zero-curvature Euclidean geometry (`law_of_cosines_3d`, `pythagoras_3d`).
* **Gotcha #1 — Michelson–Morley & Kennedy–Thorndike Inside Flat 3D Space:**
  * Under the explicit kinematic postulate `ClockFactor c v r := 0 < c ∧ 0 < r ∧ r * r + (v / c) * (v / c) = 1`, light moves at constant speed $c$ in flat space, drift is strictly subluminal (`-c < v < c`), and motion holds iff clocks strictly slow (`v ≠ 0 ↔ r < 1`).
  * Along the perpendicular arm, diagonal light travel obeys the exact Pythagorean identity `(v · (tPerp/2))² + L² = (c · (tPerp/2))²` (`tPerp_pythagorean_exact`), giving `tPerp L c r = 2 L / (c r)`.
  * Along the parallel arm, out-and-back travel gives `tPar Lpar c v = 2 Lpar / (c r²)` (`tPar_closed_form`), so an uncontracted rigid rod (`Lpar = L`) suffers exact anisotropy `tPar L c v = (1 / r) · tPerp L c r` (`rigid_rod_ratio`) — **provably failing Michelson–Morley** (`rigid_rod_fails_michelson_morley`: `tPerp < tPar` for every $L > 0, v \neq 0$).
  * Contracting the parallel arm physically by the exact same factor (`Lpar = r · L`) restores exact round-trip isotropy `tPar (r * L) c v = tPerp L c r` (`contracted_rod_passes_michelson_morley`).
  * For unequal arms $L_1, L_2$ (Kennedy–Thorndike), combining rod contraction with the ship's slowed clock ($d\tau = r\,dt$) yields velocity-independent proper round-trip times `2 L₁ / c` and `2 L₂ / c` (`kennedy_thorndike_proper_time`), while dropping clock dilation provably fails (`kennedy_thorndike_needs_clock_dilation`).
* **Exact Lorentz–Bell Equivalence Theorem (Flat Space $\iff$ 3+1D Minkowski `BiQuatQ`):**
  * Firing a light flash from the midpoint of a contracted ship of rest length $L$ drifting at $v$ hits rear and front walls at `tRear = (r L) / (2(c + v))` and `tFront = (r L) / (2(c - v))`, producing the exact flat-space desync `tFront - tRear = v L / (r c²)` and ship-clock synchronization offset `r (tFront - tRear) = v L / c²` (`light_sync_desync_exact`).
  * Putting flat-space contracted rulers, slowed clocks, and light-flash synchronization together produces the exact moving-observer coordinates `lorentzT c v r t x := (t - v x / c²) / r` and `lorentzX v r t x := (x - v t) / r`.
  * These flat-space operational coordinates preserve the 3+1D Minkowski interval (`flat_space_preserves_minkowski_interval`), preserve `FTN.Calculus.BiQuatQ`'s biquaternion norm `X · X̄` via `biQuat_minkowski_interval` (`flat_space_preserves_biQuat_interval`), satisfy complete two-sided reciprocity (`flat_space_lorentz_inv`, making any underlying rest frame operationally undetectable by inertial experiments), preserve light speed $\pm c$ (`flat_space_preserves_light_speed_pos/neg`), close under exact Einstein velocity composition (`clockFactor_comp`, `flat_space_lorentz_comp`), and prove both exact Ives–Stilwell Doppler invariance (`ives_stilwell_exact`) and exact muon/clock lifetime dilation (`dilated_lifetime_exact`).

---

## Theorem Inventory (`physics/ToE/Space.lean`)

All **54 public theorems** in `namespace ToE.Space` (60 total including 6 private algebraic helpers) compile with zero `sorry`, zero warnings, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Flat 3D Euclidean Space (`Im ℍ` + `DualQ` `SE(3)`):**
   * `distSq`, `rigidAct`, **`rigidAct_preserves_pureIm`**, `distSq_symm`, `distSq_nonneg`, **`distSq_eq_zero_iff`**.
   * **`distSq_translate`** (zero preferred origin), **`distSq_rotate`** (exact 3D isotropy), **`distSq_rigidAct`** (full `SE(3)` invariance).
   * **`rigidFrame_act_point`**, **`rigidAct_comp`**, **`rigidAct_inv`**, **`rigidFrame_inv_act_point`** (direct `DualQ` bridges to `FTN.Calculus.rigidFrame_comp` and `rigidFrame_conj_eq_inv`).
   * **`law_of_cosines_3d`**, **`pythagoras_3d`** (exact zero spatial curvature).
2. **Section 2 — Michelson–Morley & Kennedy–Thorndike Inside Flat 3D Space:**
   * `ClockFactor`, `clockFactor_c_ne_zero`, `clockFactor_r_ne_zero`, `clockFactor_speed_sq`, `clockFactor_r_le_one`, **`clockFactor_v_lt_c`**, `clockFactor_c_sub_v_pos/ne_zero`, `clockFactor_c_add_v_pos/ne_zero`, **`clockFactor_v_ne_zero_iff_r_lt_one`**.
   * `tPerp`, `tPar`, **`tPerp_pythagorean_exact`**, **`tPar_closed_form`**, **`rigid_rod_ratio`**.
   * **Honest Disproof #1:** **`rigid_rod_fails_michelson_morley`** (`0 < L → v ≠ 0 → tPerp L c r < tPar L c v ∧ tPar L c v ≠ tPerp L c r`).
   * **`contracted_rod_passes_michelson_morley`** (`tPar (r * L) c v = tPerp L c r`).
   * **`kennedy_thorndike_proper_time`** (`r * tPar (r * L₁) c v = 2 * L₁ / c ∧ r * tPerp L₂ c r = 2 * L₂ / c`).
   * **Honest Disproof #2:** **`kennedy_thorndike_needs_clock_dilation`** (`0 < L → v ≠ 0 → 2 * L / c < tPar (r * L) c v ∧ tPar (r * L) c v ≠ 2 * L / c`).
3. **Section 3 — Exact Lorentz–Bell Equivalence Theorem:**
   * `tRear`, `tFront`, **`light_sync_desync_exact`**.
   * `lorentzT`, `lorentzX`, `eventInterval`, `eventBiQuat`, `eventBiQuat_interval`.
   * **`flat_space_preserves_minkowski_interval`**, **`flat_space_preserves_biQuat_interval`** (bridging directly to `FTN.Calculus.biQuat_minkowski_interval`).
   * `clockFactor_neg`, **`flat_space_lorentz_inv`** (exact two-sided reciprocity), **`flat_space_preserves_light_speed_pos`**, **`flat_space_preserves_light_speed_neg`**.
   * `velComp`, `clockFactorComp`, **`clockFactor_comp`**, **`flat_space_lorentz_comp`** (exact group composition + Einstein velocity addition).
   * `dopplerParallel`, `dopplerAntiParallel`, **`ives_stilwell_exact`**, `dilatedLifetime`, **`dilated_lifetime_exact`**.
4. **Section 4 — Unified with `FTN.Axioms` (`spaceRuleSystem`):**
   * `SpaceJudgment`, `SpaceRuleId`, `spaceRuleSystem : FTN.Axioms.RuleSystem SpaceJudgment`, **`spaceRuleSystem_sound`**, `clockFactor_345`, all 5 `spaceRuleSystem_*_derives` lemmas, and strict `FTN.Axioms.Independent` proofs for all 5 rules (**`spaceRuleSystem_se3Flatness_independent`**, **`spaceRuleSystem_rigidRodFailsMM_independent`**, **`spaceRuleSystem_contractedRodPassesMM_independent`**, **`spaceRuleSystem_lorentzBellEquiv_independent`**, **`spaceRuleSystem_observeClockFactor_independent`**).

---

## Observation-Second Empirical Scoreboard (`python3 physics/ToE/Space.py`)

Running `python3 physics/ToE/Space.py` evaluates the exact formulas proved in `Space.lean` with zero parameter tuning:

| Verdict | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | Isotropy | Michelson–Morley (1887) / Nagel (2015) | Naive rigid rod ($L_\parallel = L$) | $\|\Delta t\|/t = 4.934 \times 10^{-9}$ | $< 1.0 \times 10^{-17}$ (Nagel), $< 5 \times 10^{-10}$ (MM87) | `rigid_rod_fails_michelson_morley` |
| **PASS** | Isotropy | Michelson–Morley (1887) / Nagel (2015) | Flat-space contraction ($L_\parallel = r L$) | $\|\Delta t\|/t = 0.0$ (exact 0) | $< 1.0 \times 10^{-17}$ (Nagel 2015) | `contracted_rod_passes_michelson_morley` |
| **FAIL** | Speed-Indep. | Kennedy–Thorndike (1932) / Tobar (2010) | Contraction ONLY (no clock slowing) | $\|\Delta \nu/\nu\| = 4.934 \times 10^{-9}$ | $< 1.0 \times 10^{-15}$ (Tobar 2010) | `kennedy_thorndike_needs_clock_dilation` |
| **PASS** | Speed-Indep. | Kennedy–Thorndike (1932) / Tobar (2010) | Contraction + slowed clock ($d\tau = r\,dt$) | $\|\Delta \nu/\nu\| = 0.0$ (exact 0) | $< 1.0 \times 10^{-15}$ (Tobar 2010) | `kennedy_thorndike_proper_time` |
| **FAIL** | Doppler | Ives–Stilwell / Botermann (2014, $\beta = 0.338$) | Classical undilated clock ($r = 1$) | $\|\nu_a \nu_p/\nu_0^2 - 1\| = 1.290 \times 10^{-1}$ | $< 2.0 \times 10^{-8}$ (Botermann 2014) | `ives_stilwell_exact` ($r=1$ violation) |
| **PASS** | Doppler | Ives–Stilwell / Botermann (2014, $\beta = 0.338$) | Flat-space slowed clock ($r = \sqrt{1-\beta^2}$) | $\|\nu_a \nu_p/\nu_0^2 - 1\| = 0.0$ (exact 0) | $< 2.0 \times 10^{-8}$ (Botermann 2014) | `ives_stilwell_exact` |
| **FAIL** | Clock Rate | CERN Muon Ring (Bailey 1977, $\beta = 0.999418$) | Undilated Newtonian time ($\tau = \tau_0$) | $2.197\ \mu\text{s}$ ($1073\sigma$) | $64.419 \pm 0.058\ \mu\text{s}$ | `dilated_lifetime_exact` ($r=1$ violation) |
| **PASS** | Clock Rate | CERN Muon Ring (Bailey 1977, $\beta = 0.999418$) | Flat-space slowed clock ($\tau = \tau_0 / r$) | $64.405\ \mu\text{s}$ ($0.23\sigma$) | $64.419 \pm 0.058\ \mu\text{s}$ | `dilated_lifetime_exact` |
| **PASS** | Algebraic | Lorentz–Bell Interval & `BiQuatQ` Norm | Exact $\mathbb{Q}$ (3-4-5) & IEEE-754 ($\beta = 0.62$) | $\mathbb{Q}$ err $= 0$; float rel $= 6.68 \times 10^{-16}$ | Exact invariance ($< 10^{-14}$) | `flat_space_preserves_biQuat_interval` |
| **PASS** | Algebraic | Boost Group Comp & Light-Sync Offset | $\beta_1 = 0.62, \beta_2 = 0.71 \to \beta_{12} = 0.9235$ | comp $= 1.44 \times 10^{-16}$; sync $= 0.0$ | Exact group closure ($< 10^{-14}$) | `flat_space_lorentz_comp`, `light_sync_desync_exact` |
| **OPEN** | Microscopic | Spin-Force bond contraction $\to r(\beta)$ | Future Pillar (Matter / Dynamics) | Not yet derived microscopically | Bell dynamical contraction | `ClockFactor` is explicit postulate |
| **OPEN** | Gravity | Gravitational redshift (Pound–Rebka / GPS) | Future Pillar (Gravity / Potential) | Not modeled in flat space | GPS $+38.6\ \mu\text{s/day}$ net offset | Flat $SE(3)$ has zero potential |
| **OPEN** | Gravity | $2\times$ light bending (Eddington / VLBI) | Future Pillar (Gravity / Optics) | Not modeled in flat space | $1.75''$ at solar limb | Requires spatial+clock metric/index |
| **OPEN** | Gravity | Mercury anomalous perihelion precession | Future Pillar (Gravity / Orbits) | Not modeled in flat space | $42.98''/\text{century}$ | Requires nonlinear 1PN/GR dynamics |
| **OPEN** | Gravity | Gravity Probe B frame-dragging (2011) | Future Pillar (Gravity / Spin) | Not modeled in flat space | $-37.2 \pm 7.2\ \text{mas/yr}$ | Requires gravitomagnetic spin coupling |
| **OPEN** | Radiation | Hulse–Taylor inspiral & LIGO waves | Future Pillar (Field Waves) | Not modeled in flat space | $\dot{P} = -2.40 \times 10^{-12}\ \text{s/s}$; $h \sim 10^{-21}$ | Requires retarded spin-2 wave PDE |

---

## Honest Boundaries

* **Explicit Postulate vs. Pure Deduction (`ClockFactor c v r`):** `Space.lean` does **not** claim to derive `r² + (v/c)² = 1` or rod contraction `Lpar = r · L` microscopically from pure logic or from `FTN.Spin` bond equilibrium. `ClockFactor c v r` is declared explicitly as a theorem hypothesis (and verified strictly independent in `spaceRuleSystem_observeClockFactor_independent`). Deriving `r = √(1 - β²)` dynamically from coupled Spin-Force / Maxwell field equilibrium (John Bell's constructive microscopic program) remains an **OPEN** future pillar.
* **What Pillar 1 Disproves Honestly (`rigid_rod_fails_michelson_morley`, `kennedy_thorndike_needs_clock_dilation`):** Flat 3D space with rigid uncontracted rods (`Lpar = L`) is **provably falsified** by Michelson–Morley (1887) and Nagel et al. (2015) by $\sim 5 \times 10^8\times$; flat 3D space with rod contraction alone (no clock slowing) is **provably falsified** by Kennedy–Thorndike (1932) and Tobar et al. (2010) by $\sim 5 \times 10^6\times$. Both physical rod contraction $r$ AND clock slowing $r$ are strictly necessary inside flat space.
* **Exact Inertial Scope (Zero Gravity / Zero Curvature / Zero Radiation):** Pillar 1 establishes the exact flat-space + inertial Lorentz–Bell foundation (equivalent to special-relativistic 3+1D Minkowski `BiQuatQ` kinematics). Gravitational clock slowing (Pound–Rebka / GPS), $2\times$ gravitational light bending, Mercury perihelion precession, Gravity Probe B frame-dragging, and Hulse–Taylor / LIGO quadrupole waves lie outside flat inertial space and are explicitly marked **OPEN** in `Space.py` for downstream pillars.
* **Standard Lean Core Axioms Only:** All **54 audited public theorems** in `physics/ToE/Space.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero `sorry`, zero Mathlib.
