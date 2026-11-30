# Redshift (`tests/faq/physics/Redshift.{lean,py,md}`)

> **Core claim:** Cosmological redshift does **not** require "empty space stretching like rubber" — and it does **not** rescue naive static "tired light"! Inside flat 3D Euclidean `FAQ.Physics.Space`, matter receding kinematically under `ClockFactor c v r` ($r^2 + (v/c)^2 = 1$) stretches **both** photon wavelengths and supernova light-curve arrival intervals by the **exact same factor** $1 + z = (1 + v/c)/r$, chains strictly subluminal local Doppler shifts to **arbitrarily large redshifts** (surpassing JWST JADES-GS-z14-0 in 4 steps of $0.6c$ and the CMB in 11 steps of $0.6c$, with $-c < v_n < c$ at every step), preserves the **Planck blackbody spectrum** identically ($h\nu/(k_B T)$ invariant, $T(z) = T_0(1+z)$), and reduces the **Friedmann equation** identically to exact flat-space **Milne–McCrea ballistic shell mechanical energy conservation** — while naive static tired light is **provably falsified** by supernova time dilation and Tolman surface-brightness scaling.

---

## Proof-First, Observation-Second

Like every physics FAQ in `tests/faq/physics/`, **`Redshift`** ships as a strict 3-file trio:

1. **Proof ([`Redshift.lean`](./Redshift.lean)):** Built directly on `kernel/` (`Kernel.Rules`, `FAQ.Math.Halting`, `FAQ.Math.E`) and `FAQ.Physics.Space`, reusing `ClockFactor`, `velComp`, `clockFactorComp`, `clockFactor_comp`, `clockFactor_neg`, `clockFactor_345`, `clockFactor_v_lt_c`, `dopplerParallel`, `dopplerAntiParallel`, `ratPow`, and `Kernel.Rules.RuleSystem` with **zero duplication**, Lean 4.34.1 core only, zero Mathlib, `set_option autoImplicit false`, zero `sorry`, zero warnings, and all **47 public theorems** audited via `#print axioms` against Lean's standard `[propext, Classical.choice, Quot.sound]`.
2. **Observation ([`Redshift.py`](./Redshift.py)):** Dependency-free Python 3 suite evaluating the **exact formulas proved in `Redshift.lean`** (zero parameter fitting, 60-digit `Decimal` precision + exact `Fraction` checks) against published cosmological observations — printing a focused scoreboard proving both that naive static tired-light negative controls **FAIL** decisively and that the proved flat-space kinematic Doppler + Milne–McCrea model **PASSES** every Redshift check (while out-of-scope future questions are documented concisely below under **Honest Boundaries**).
3. **Narrative & Boundaries ([`Redshift.md`](./Redshift.md)):** This companion document.

---

## Why Empty Space Does Not Stretch Like Rubber — And Why Naive Tired Light Fails

Two opposite misconceptions often distort cosmological redshift: (i) claiming flat space requires static "tired light" where photons mysteriously bleed energy while galaxies sit motionless, or (ii) claiming that high redshifts ($z > 1$, JWST $z = 14.32$, CMB $z \approx 1089$) require superluminal motion or empty space stretching like a rubber sheet. `Redshift.lean` machine-verifies **both** the exact refutation of static tired light **and** the complete flat-space kinematic resolution:

* **Negative Control — Naive Static "Tired Light" Refuted (`FAIL`):**
  * If galaxies sit statically at fixed separation with undilated clocks while photons lose energy by $1/(1+z)$, consecutive pulses from a supernova arrive with zero time stretch (`tiredLightDurationStretch z := 1`), contradicting observed cosmological stretch `observedDurationStretch z := 1 + z` by exact gap $z > 0$ (`tired_light_fails_sn_time_dilation`, `tired_light_pulse_interval_fails`).
  * Likewise, naive energy-only dimming `1 / (1 + z)` strictly exceeds relativistic Tolman dimming `1 / (1 + z)^4` by exact factor $(1 + z)^3 > 1$ (`tired_light_surface_brightness_gap`), while lowering photon frequency without kinematic energy transfer (`tired_light_unexplained_energy_loss`).
* **Flat-Space Kinematic Doppler Redshift & Exact Supernova Time Dilation (`FAQ.Physics.Space`):**
  * Defining `dopplerFactor c v r := (1 + v / c) / r` under `ClockFactor c v r`, `Redshift.lean` proves positivity (`dopplerFactor_pos`), exact relativistic square `(1 + z)² = (1 + β)/(1 - β)` (`dopplerFactor_sq`), Bondi $k$-factor reciprocity `D(v) · D(-v) = 1` (`dopplerFactor_reciprocal`), strict redshift for receding galaxies (`dopplerFactor_gt_one_of_receding`), strict blueshift for approaching galaxies (`dopplerFactor_lt_one_of_approaching`), exact subluminal velocity inversion `β = (D² - 1)/(D² + 1)` (`velocity_from_doppler`), and direct equality with `FAQ.Physics.Space.dopplerAntiParallel` and `dopplerParallel`.
  * In flat 3D `FAQ.Physics.Space`, an emitter receding at speed $v$ with proper pulse spacing $d\tau$ emits consecutive light crests separated in flat-space time by $\Delta t_{\text{flat}} = d\tau / r$ while moving farther away by $v\,\Delta t_{\text{flat}}$; the second crest travels extra distance $v\,\Delta t_{\text{flat}}$ at constant speed $c$, giving `flatObsInterval c v r dTau := (dTau / r) + (v * (dTau / r)) / c = dopplerFactor c v r * dTau` (`flat_space_time_dilation_eq_doppler`). Thus **both** photon wavelengths and supernova light-curve durations stretch by the **exact same** $(1 + z)$ factor (`flat_space_sn_matches_observed_stretch`, `flat_space_wavelength_eq_sn_dilation`) — zero rubber-space stretching!
* **Multiplicative Chaining & Unbounded Subluminal Redshift (`JWST`, `CMB`):**
  * Composing local subluminal boosts via `FAQ.Physics.Space.velComp` and `clockFactorComp` multiplies their Doppler factors identically: `D(v₁ ⊕ v₂) = D(v₁) · D(v₂)` (`dopplerFactor_comp`, formalizing the Bunn & Hogg 2009 parallel-transport / chained-Doppler picture).
  * For the exact rational 3–4–5 step (`c = 5, v = 3, r = 4/5`, i.e., $0.6c < c$), a single step doubles wavelengths (`dopplerFactor_345_eq_two`). Iterating `chainVel` $n$ times preserves `ClockFactor` (`chainVel_clockFactor`) — hence stays **strictly subluminal** (`-c < v_n < c` for EVERY $n : \mathbb{N}$, `chainVel_subluminal`) — while growing exponentially as $1 + z_n = D^n$ (`chainVel_dopplerFactor`), exceeding **every** rational threshold $M$ (`chained_subluminal_redshift_unbounded`).
  * Concrete astronomical milestones strictly below $c$: $n = 4$ steps of $0.6c$ yield $\beta_4 = 255/257 \approx 0.992218 < 1$ and $1 + z = 16$ ($z = 15 > 14.32$, surpassing JWST JADES-GS-z14-0, `chained_345_jwst`); $n = 10$ gives $1 + z = 1024$ (`chained_345_cmb_10`); $n = 11$ gives $\beta_{11} = 4194303/4194305 \approx 0.9999995 < 1$ and $1 + z = 2048$ ($z = 2047 > 1089$, surpassing the CMB, `chained_345_cmb_11`).
* **Planck Blackbody Invariance & Milne–McCrea Energy Conservation $\iff$ Friedmann Equation:**
  * Under uniform Doppler scaling $\nu_{\text{obs}} = \nu_{\text{emit}}/D$ and $T_{\text{obs}} = T_{\text{emit}}/D$, the dimensionless Planck ratio $h\nu/(k_B T)$ is **identically invariant** (`blackbody_ratio_invariant`, `doppler_blackbody_invariant`), preserving COBE FIRAS's blackbody spectrum and predicting exact $T(z) = T_0(1+z)$ (consistent with Luzzi et al. 2015 / Planck SZ and Riechers et al. 2022 water-line absorption at $z = 6.34$), while phase-space scaling recovers exact bolometric Tolman $(1+z)^{-4}$ dimming (`tolman_bolometric_dimming_exact`).
  * For a flat-space ballistic shell of radius $a$ and speed $v$ with mechanical energy balance `shellEnergy K ρm ρr L a v := v² - K(ρm/a + ρr/a²) - L a²` (with $K = 8\pi G/3$ and $L = \Lambda c^2/3$ kept explicitly external), `milne_mccrea_friedmann_identity` and `flat_friedmann_iff_zero_shell_energy` prove that the flat Friedmann equation $(v/a)^2 = K(\rho_m/a^3 + \rho_r/a^4) + L$ holds **if and only if** `shellEnergy = 0` (and nonzero constant energy `E` reproduces the Friedmann curvature term `E / a²`, `curved_friedmann_iff_const_shell_energy`). Along any moving trajectory with $\dot{a} = v$ and $\dot{v} = \text{shellAccel}$, the exact tangent time derivative `dShellEnergy` vanishes identically (`shell_energy_conserved_under_accel`, certified algebraically as the exact first-order derivative by `shell_energy_first_order_variation`).

---

## Theorem Inventory (`tests/faq/physics/Redshift.lean`)

All **47 public theorems** in `namespace FAQ.Physics.Redshift` (57 total including 10 private algebraic helpers) compile with zero `sorry`, zero warnings, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Negative Control (`FAIL`): Naive Static "Tired Light" Refuted:**
   * `tiredLightFreq`, `tiredLightDurationStretch`, `observedDurationStretch`, `tiredLightDimming`, `tolmanDimming`.
   * **Honest Disproof #1:** **`tired_light_fails_sn_time_dilation`**, **`tired_light_pulse_interval_fails`** (exact duration gap $= z > 0$).
   * **Honest Disproof #2:** **`tired_light_surface_brightness_gap`** (`1/(1+z) ≠ 1/(1+z)^4`, exact ratio $(1+z)^3 > 1$).
   * **`tired_light_unexplained_energy_loss`** (fractional frequency loss $z/(1+z) > 0$ at zero velocity).
2. **Section 2 — Flat-Space Kinematic Doppler Redshift & Exact Time Dilation (`FAQ.Physics.Space`):**
   * `dopplerFactor`, `redshiftZ`, **`dopplerFactor_pos`**, `dopplerFactor_ne_zero`, **`dopplerFactor_sq`** (`(1+z)² = (1+β)/(1-β)`), **`dopplerFactor_reciprocal`** (Bondi $k$-factor), **`dopplerFactor_eq_one_of_zero`**, **`dopplerFactor_gt_one_of_receding`**, **`dopplerFactor_lt_one_of_approaching`**, **`velocity_from_doppler`**.
   * Direct `FAQ.Physics.Space` bridges: **`dopplerAntiParallel_eq_div_dopplerFactor`**, **`dopplerParallel_eq_mul_dopplerFactor`**.
   * `flatObsInterval`, **`flat_space_time_dilation_eq_doppler`**, **`flat_space_sn_matches_observed_stretch`**, **`flat_space_wavelength_eq_sn_dilation`** (simultaneous wavelength + supernova light-curve stretch by identical $1 + z$).
3. **Section 3 — Multiplicative Chaining & Unbounded Subluminal Redshift (`JWST`, `CMB`):**
   * **`dopplerFactor_comp`** (Bunn & Hogg multiplicative Doppler chaining), **`dopplerFactor_345_eq_two`** ($0.6c \implies 1 + z = 2$).
   * `chainVel`, **`chainVel_clockFactor`**, **`chainVel_subluminal`** (`-c < v_n < c` for ALL $n$), **`chainVel_dopplerFactor`** (`D_n = D^n`).
   * **`chained_subluminal_redshift_unbounded`** (exceeds every rational threshold $M$ strictly below $c$).
   * Concrete astronomical milestones: **`chained_345_jwst`** ($n = 4, z = 15 > 14.32$), **`chained_345_cmb_10`** ($n = 10, 1 + z = 1024$), **`chained_345_cmb_11`** ($n = 11, z = 2047 > 1089$).
4. **Section 4 — Planck Blackbody Invariance & Milne–McCrea Energy $\iff$ Friedmann Equation:**
   * `planckRatio`, **`blackbody_ratio_invariant`**, **`doppler_blackbody_invariant`**, **`tolman_bolometric_dimming_exact`**.
   * `shellEnergy`, `shellAccel`, `dShellEnergy`, `shellEnergyQuadRem`, **`milne_mccrea_friedmann_identity`**, **`flat_friedmann_iff_zero_shell_energy`**, **`curved_friedmann_iff_const_shell_energy`**, **`shell_energy_conserved_under_accel`**, **`shell_energy_first_order_variation`**.
5. **Section 5 — Unified with `Kernel.Rules` (`redshiftRuleSystem`):**
   * `RedshiftJudgment`, `RedshiftRuleId`, `redshiftRuleSystem : Kernel.Rules.RuleSystem RedshiftJudgment`, **`redshiftRuleSystem_sound`**, all 6 `redshiftRuleSystem_*_derives` lemmas, and strict `Kernel.Rules.Independent` proofs for all 6 rules (**`redshiftRuleSystem_observeClockFactor_independent`**, **`redshiftRuleSystem_tiredLightFails_independent`**, **`redshiftRuleSystem_dopplerTimeDilation_independent`**, **`redshiftRuleSystem_subluminalChaining_independent`**, **`redshiftRuleSystem_blackbodyInvariant_independent`**, **`redshiftRuleSystem_milneMcCreaFriedmann_independent`**).

---

## Observation-Second Empirical Scoreboard (`python3 tests/faq/physics/Redshift.py`)

Running `python3 tests/faq/physics/Redshift.py` evaluates the exact formulas proved in `Redshift.lean` with zero parameter tuning:

| Verdict | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | SN Ia Dilation | DES 5-Year SN Ia (White et al. 2024) | Naive static tired light (stretch $= 1$) | $b = 0.000$ ($200.6\sigma$) | $b = 1.003 \pm 0.005$ (1,504 SNe) | `tired_light_fails_sn_time_dilation` |
| **PASS** | SN Ia Dilation | DES 5-Year SN Ia (White et al. 2024) | Flat-space Doppler (`flatObsInterval`) | $b = 1.000$ ($0.60\sigma$) | $b = 1.003 \pm 0.005$ (1,504 SNe) | `flat_space_time_dilation_eq_doppler` |
| **FAIL** | SN Ia Aging | Spectroscopic SN Ia (Blondin 2008) | Naive static tired light (stretch $= 1$) | $b = 0.000$ ($9.7\sigma$) | $b = 0.97 \pm 0.10$ (*ApJ* 682) | `tired_light_fails_sn_time_dilation` |
| **PASS** | SN Ia Aging | Spectroscopic SN Ia (Blondin 2008) | Flat-space Doppler (`flatObsInterval`) | $b = 1.000$ ($0.30\sigma$) | $b = 0.97 \pm 0.10$ (*ApJ* 682) | `flat_space_time_dilation_eq_doppler` |
| **FAIL** | Tolman Law | Surface Brightness Gap at $z = 1$ | Naive tired light $1/(1+z)$ vs $1/(1+z)^4$ | excess $= 8.000\times$ ($2.26\ \text{mag}$) | Relativistic Tolman $1/(1+z)^4$ ($1\times$) | `tired_light_surface_brightness_gap` |
| **PASS** | Blackbody | COBE FIRAS CMB Spectrum (Fixsen 2009) | Doppler Planck invariance ($h\nu/k_B T$) | rel err $= 0.0$ ($\mathbb{Q}$ err $= 0$) | $\|\mu\| < 9 \times 10^{-5}$; $T_0 = 2.72548 \pm 0.00057\ \text{K}$ | `blackbody_ratio_invariant`, `tolman_bolometric_dimming_exact` |
| **PASS** | CMB $T(z)$ | $\text{H}_2\text{O}$ Absorption $z = 6.34$ (Riechers 2022) | Flat-space scaling $T(z) = T_0(1+z)$ | $20.005\ \text{K}$ ($0.48\sigma$) | $23.3 \pm 6.9\ \text{K}$ [$16.4\text{--}30.2\ \text{K}$] | `doppler_blackbody_invariant` |
| **PASS** | Subluminal | JWST JADES-GS-z14-0 ($z = 14.32$) | $n = 4$ chained $0.6c$ steps (exact $\mathbb{Q}$) | $\beta_4 = 0.992218 < 1$; $1+z = 16$ ($z = 15$) | $v < c$ and $z > 14.32$ (no FTL) | `chained_345_jwst`, `chainVel_subluminal` |
| **PASS** | Subluminal | Planck CMB Last Scattering ($z \approx 1089$) | $n = 11$ chained $0.6c$ steps (exact $\mathbb{Q}$) | $\beta_{11} = 0.9999995 < 1$; $1+z = 2048$ | $v < c$ and $z > 1089$ (no rubber space) | `chained_345_cmb_11`, `chained_subluminal_redshift_unbounded` |
| **PASS** | Energy Law | Milne–McCrea Shell $\iff$ Friedmann Eq. | Exact $\mathbb{Q}$ `shellEnergy` & `dShellEnergy` | $\text{id} = 0$; $dE/dt = 0$; $\delta_1 = 0$ | Exact flat-space conservation ($= 0$) | `flat_friedmann_iff_zero_shell_energy`, `shell_energy_conserved_under_accel` |

---

## Honest Boundaries

* **What `Redshift` Dissolves (and What It Refutes):** `Redshift` dissolves the "rubber-sheet expanding empty space" interpretation of cosmological redshift — proving that matter moving apart inside flat 3D `FAQ.Physics.Space` reproduces supernova time dilation ($b = 1.000$), CMB blackbody invariance & $T(z) = T_0(1+z)$ scaling, arbitrarily large strictly subluminal redshifts (`JWST`, `CMB`), and the exact Friedmann expansion & energy-conservation equations, while **provably falsifying** naive static tired light (`tired_light_fails_sn_time_dilation`, `tired_light_surface_brightness_gap`).
* **Dark Energy / Cosmic Acceleration (`L = Λc²/3`) Is NOT Explained Here:** `Redshift.lean` keeps `L = Λc²/3` strictly as an explicit external parameter inside `shellEnergy`, `shellAccel`, and `dShellEnergy`. `Redshift` does **not** claim to explain what physical mechanism drives cosmic acceleration or dark energy, nor does it derive the microscopic **Spin Force** — both belong to later pillars and downstream unification refactoring.
* **Inherited Explicit Postulate (`FAQ.Physics.Space.ClockFactor`):** Like `Space`, `Redshift` takes `ClockFactor c v r` ($r^2 + (v/c)^2 = 1$) explicitly as a kinematic hypothesis (verified strictly independent in `redshiftRuleSystem_observeClockFactor_independent`) rather than deriving clock dilation microscopically.
* **Homogeneous Kinematic Scope:** `Redshift` addresses homogeneous cosmological kinematics, Doppler chaining, blackbody invariance, and shell energy balance. Gravitational lensing/light deflection, inhomogeneous perturbation growth (BAO / CMB acoustic peaks), and full relativistic gravity/radiation dynamics remain **OPEN** for downstream pillars.
* **Standard Lean Core Axioms Only:** All **47 audited public theorems** in `tests/faq/physics/Redshift.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero `sorry`, zero Mathlib.
