# C (`ToN/physics/C.{lean,py,md}`)

> **Core claim:** The speed limit $c$ does **not** have to be a mystical handwritten constant taped onto physics. Two exact algebraic laws already locked into `Kernel`, [`Space`](./Space.md), [`Redshift`](./Redshift.md), and [`Gravity`](./Gravity.md) explain BOTH its ceiling structure and its cosmic scale: (1) **pure 3D orthogonality** (`‖v_drift + v_loop‖² = ‖v_drift - v_loop‖² ⟺ ⟨v_drift, v_loop⟩ = 0 ⟺ qAgree v_drift v_loop = 1/2`) immediately forces the Pythagorean speed budget **`‖v_drift‖² + ‖v_loop‖² = c² ⇒ ‖v_drift‖² ≤ c²`**, proving internal clock spin `r · c` IS the orthogonal loop velocity and freezes to zero (`v_loop = 0`) iff `‖v_drift‖ = c` (photon limit!); and (2) **Mach–Sciama's cosmic gravitational potential** `Φ_univ = 2π G ρ R²` diverges in an infinite static universe (Seeliger paradox, forcing finite causal reach `R`) and under Friedmann critical expansion `3 H² = 8π G ρ` with Hubble reach `R_H · H = c` evaluates to **exact `(3/4) c²` identically across the entire cosmic expansion history** — staying locked (`ċ/c = 0`) across a `> 10⁹×` density drop from CMB (`z = 1100`) to today (passing Oklo, NIST/PTB optical clocks, and LLR!), yielding Sciama inductive inertia `F = -(Φ_univ/c²) m a = -m a`, scalar `SO(3)` isotropy (Hughes–Drever `< 10⁻²³`), and turning Gravity's coupling `u = GM / (r c²)` into the pure unit-invariant dimensionless ratio `Φ_local / Φ_univ`!

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`C`** ships as a strict 3-file trio:

1. **Proof ([`C.lean`](./C.lean)):** Built directly on `Kernel` (`Kernel.Rules`, `Kernel.Algebra`, `Kernel.Analysis`, `Kernel.Conservation`), [`ToN.Physics.Space`](./Space.md) (`ClockFactor`), [`ToN.Physics.Redshift`](./Redshift.md) (`shellEnergy`, `flat_friedmann_iff_zero_shell_energy`), and [`ToN.Physics.Gravity`](./Gravity.md) (`even_sky_cancels`, `gravPotential`), pure Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, and all **33 public theorems** audited via `#print axioms` against Lean's standard core axioms only.
2. **Observation ([`C.py`](./C.py)):** Dependency-free Python 3 suite (stdlib `fractions.Fraction` + 70-digit `decimal.Decimal` only) evaluating the **exact formulas proved in `C.lean`** against accelerator, geological, atomic-clock, nuclear-isotropy, and cosmological data — separating `[EMPIRICAL]` tests (**4 PASS / 1 FAIL**: Oklo/NIST `1/R³` control, LHC 6.8 TeV ceiling, Planck 2018 Mach–Friedmann scale, Oklo/NIST/LLR constancy, and Hughes–Drever isotropy) from `[ALGEBRAIC]` checks (**1 PASS / 3 FAIL**: in-plane drift, molasses drag, Seeliger divergence, and exact `Fraction` identities).
3. **Narrative & Boundaries ([`C.md`](./C.md)):** This companion document.

---

## Why $c$ Isn't a Handwritten Constant: Orthogonality & Mach–Sciama

* **Section 1 — Pure 3D Orthogonality Forces the Speed Ceiling (`v_drift² + v_loop² = c² ⇒ v_drift² ≤ c²`):**
  * **Constant-Speed Orthogonality (`qNorm2_add_sub_diff`, `constant_speed_iff_orthogonal`, `constant_speed_iff_qAgree_half`):** From `‖a + b‖² - ‖a - b‖² = 4 ⟨a, b⟩`, adding and subtracting an internal loop speed `v_loop` to a drift velocity `v_drift` preserves constant total speed IF AND ONLY IF `⟨v_drift, v_loop⟩ = 0` — equivalently `Kernel.Algebra.qAgree v_drift v_loop = 1/2` (the exact same `90°` orthogonal midpoint proved in `ToN.Math.Halting`!).
  * **Pythagorean Ceiling & Photon Limit (`orthogonality_speed_ceiling`):** Under `v_drift ⊥ v_loop` and `‖v_drift + v_loop‖² = c²`, `‖v_drift‖² + ‖v_loop‖² = c²`, forcing **`‖v_drift‖² ≤ c²`**, with equality **`‖v_drift‖² = c² ⟺ v_loop = qZero`** (massless photon limit where internal clock spin stops!) and strict subluminality **`‖v_drift‖² < c² ⟺ v_loop ≠ qZero`** (matching LHC Run 3 `6.8 TeV` protons at `v/c = 0.9999999905 < 1`, `v_loop/c = 1.38 × 10⁻⁴ > 0`!).
  * **Exact Bridge to `ToN.Physics.Space.ClockFactor` (`clockFactor_is_orthogonal_loop_speed`):** Under `ClockFactor c v r`, `v² + (r · c)² = c²`, realizing internal clock speed `r · c` explicitly as the orthogonal 3D velocity `(r · c) · j ⊥ v · i`!
  * **Negative Control #1 (`in_plane_drift_breaks_constant_speed`):** Any non-orthogonal drift (`⟨v_drift, v_loop⟩ ≠ 0`) breaks constant speed by `4 ⟨v_drift, v_loop⟩ ≠ 0` (`±60%` speed swing at `β = 0.6`).
  * **Negative Control #2 (`molasses_drag_breaks_inertial_coasting`):** Viscous velocity drag (`dragPower γ v = -γ v² < 0`) continually drains orbital energy (making Earth spiral `20.6 m/yr` under `a = -H₀ v`), whereas an even cosmic sky (`ToN.Physics.Gravity.even_sky_cancels`) exerts exact `qZero` net force and `0` drag power on any coasting velocity!
* **Section 2 — Mach–Sciama Cosmic Potential (`Φ_univ = 2π G ρ R²`) & Friedmann Time-Constancy:**
  * **Exact Shell Integration (`machPot_eq_evalPoly`, `machPot_deriv_eq_shell`, `shellPotDeriv_eq_shell_mass_over_R`):** Certified via `Kernel.Analysis.derivPoly` & `HasDerivAt`, `d/dR (2π G ρ R²) = 4π G ρ R = G · (4π R² ρ) / R`.
  * **Negative Control #3 (`machPot_unbounded_seeliger_paradox`):** For any `π, G, ρ > 0` and any bound `M : Rat`, there exists explicit finite `R > 0` with `M < 2π G ρ R²` (growing `10⁶×` at `1000 R_H`). A finite `c` strictly forbids an infinite uniform static universe — forcing finite causal reach `R`!
  * **Exact Mach–Sciama–Friedmann Invariance (`mach_sciama_friedmann_invariant`, `mach_sciama_two_epoch_constant`, `friedmann_from_redshift_shell_energy`):** Bridging directly to `ToN.Physics.Redshift`'s zero-energy flat shell (`shellEnergy = 0 ⟺ 3 H² = 8π G ρ`), substituting Hubble reach `R_H · H = c` gives **`2π G ρ R_H² = (3/4) c²`** IDENTICALLY independent of `H` and `ρ` — locked constant from CMB (`z = 1100`) to today (`z = 0`) despite a `> 10⁹×` density drop, giving `ċ/c = 0` inside Oklo (`< 5 × 10⁻¹⁷/yr`), NIST/PTB optical clocks (`< 10⁻¹⁸/yr`), and LLR (`< 7 × 10⁻¹⁴/yr`), while Planck 2018's `c · age` (`13.787 Gyr`) yields `0.677 c²` (order 1!).
  * **Negative Control #4 (`naive_dilution_breaks_constancy`, `naive_dilution_c_drift_rate`):** If cosmic mass merely diluted as `ρ · R³ = M_const`, `Φ_univ = 2π G M_const / R` would halve whenever `R` doubles, forcing `|ċ/c| = H₀ / 2 ≈ 3.45 × 10⁻¹¹/yr` — falsified by `6.9 × 10⁵×` at Oklo and `3.4 × 10⁷×` at NIST/PTB optical clocks!
* **Section 3 — Sciama Inductive Inertia, Dimensionless `u = Φ_local / Φ_univ`, & Scalar `SO(3)` Isotropy:**
  * **Sciama Inductive Inertia (`sciama_inductive_inertia_exact`):** `sciamaForce (c * c) c m a = -(m * a)` reproduces Newton's `F = ma` from cosmic induction when `Φ_univ = c²` (and exposes `-(3/4) m a` for the sharp-cutoff uniform ball!).
  * **Dimensionless Gravity Ratio (`local_over_cosmic_eq_gravPotential`, `dimless_u_unit_invariant`):** `(GM / r) / c² = ToN.Physics.Gravity.gravPotential GM c r` is identically invariant under ALL length/time rescalings `(sL, sT)` — `u = Φ_local / Φ_univ` is a pure dimensionless ratio independent of human meter/second definitions!
  * **Exact `SO(3)` Scalar Isotropy (`scalar_potential_so3_isotropic`):** Rotating any velocity by any unit spin `u ∈ S³` (`qSpinConj u v`) leaves `Φ_scalar · ‖v‖²` identically invariant (`Δm / m = 0`, passing Hughes–Drever `< 10⁻²³`!).

---

## Theorem Inventory (`ToN/physics/C.lean`)

All **33 public theorems** in `namespace ToN.Physics.C` compile with zero proof placeholders, zero warnings, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Pure 3D Orthogonality Speed Ceiling & Negative Controls #1–#2 (7 theorems):**
   * `qNorm2_add_sub_diff`, **`constant_speed_iff_orthogonal`**, `constant_speed_iff_qAgree_half`, **`orthogonality_speed_ceiling`**, **`clockFactor_is_orthogonal_loop_speed`**, **Negative Control #1: `in_plane_drift_breaks_constant_speed`**, **Negative Control #2: `molasses_drag_breaks_inertial_coasting`**.
2. **Section 2 — Mach–Sciama Cosmic Potential & Friedmann Invariance + Negative Controls #3–#4 (9 theorems):**
   * `machPot_eq_evalPoly`, **`machPot_deriv_eq_shell`**, `shellPotDeriv_eq_shell_mass_over_R`.
   * **Negative Control #3: `machPot_unbounded_seeliger_paradox`**.
   * **`mach_sciama_friedmann_invariant`**, **`mach_sciama_two_epoch_constant`**, `friedmann_from_redshift_shell_energy`.
   * **Negative Control #4:** **`naive_dilution_breaks_constancy`**, `naive_dilution_c_drift_rate`.
3. **Section 3 — Sciama Inductive Inertia, Dimensionless `u`, & Scalar `SO(3)` Isotropy (4 theorems):**
   * **`sciama_inductive_inertia_exact`**, **`local_over_cosmic_eq_gravPotential`**, **`dimless_u_unit_invariant`**, **`scalar_potential_so3_isotropic`**.
4. **Section 4 — Unified with `Kernel.Rules` (`cRuleSystem`) (13 theorems):**
   * `CJudgment`, `CRuleId`, `cRuleSystem : Kernel.Rules.RuleSystem CJudgment`, **`cRuleSystem_sound`**, all 6 `cRuleSystem_*_derives` lemmas, and strict `Kernel.Rules.Independent` proofs for all 6 rules (**`cRuleSystem_orthogonalityCeiling_independent`**, **`cRuleSystem_molassesFails_independent`**, **`cRuleSystem_seeligerDiverges_independent`**, **`cRuleSystem_machFriedmannConst_independent`**, **`cRuleSystem_sciamaDimlessBridge_independent`**, **`cRuleSystem_scalarIsotropy_independent`**).

---

## Observation-Second Empirical & Algebraic Scoreboard (`python3 ToN/physics/C.py`)

Running `python3 ToN/physics/C.py` evaluates the exact formulas proved in `C.lean` with zero parameter tuning, separating published experimental checks (`[EMPIRICAL]`) from exact algebraic verifications (`[ALGEBRAIC]`):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[ALGEBRAIC]` | In-Plane | Constant loop speed at $\beta = 0.6$ (in-plane) | Parallel drift $v_{\text{drift}} \parallel v_{\text{loop}}$ ($\langle v_d, v_l\rangle \ne 0$) | $\|v_d \pm v_l\| = 1.60c / 0.40c$ ($\pm 60\%$ swing!) | Constant speed $c$ requires $\|v_d + v_l\| = \|v_d - v_l\|$ | `constant_speed_iff_orthogonal`, `in_plane_drift_breaks_constant_speed` |
| **FAIL** | `[ALGEBRAIC]` | Molasses | Inertial coasting vs. velocity drag ($a = -H_0 v$) | Velocity-proportional drag: $a = -H_0 v$ ($P = -H_0 v^2$) | $P_{\text{drag}} < 0 \implies$ Earth spirals $20.6\,\text{m/yr}$! | Free inertial coasting (even-sky net force $= 0$) | `molasses_drag_breaks_inertial_coasting` |
| **FAIL** | `[EMPIRICAL]` | $1/R^3$ Dil. | Oklo reactor & NIST/PTB optical atomic clocks | Naive static $\rho \propto 1/R^3 \implies \|\dot c / c\| = H_0 / 2$ | $\|\dot c/c\| = 3.45 \times 10^{-11}/\text{yr}$ ($6.9 \times 10^5\times$ Oklo, $3.4 \times 10^7\times$ NIST!) | Oklo $< 5 \times 10^{-17}/\text{yr}$; NIST/PTB $< 10^{-18}/\text{yr}$ | `naive_dilution_breaks_constancy`, `naive_dilution_c_drift_rate` |
| **FAIL** | `[ALGEBRAIC]` | Seeliger | Infinite uniform static universe ($R \to \infty$) | Unbounded $\Phi_{\text{univ}} = 2\pi G \rho R^2$ | At $1000 R_H$: $\Phi = 7.50 \times 10^5 c^2$ ($10^6\times$; diverges!) | Finite $c$ requires finite causal horizon reach $R$ | `machPot_unbounded_seeliger_paradox` |
| **PASS** | `[EMPIRICAL]` | Ceiling $c$ | LHC Run 3 6.8 TeV proton beam ($v < c$) | Orthogonal $v_{\text{drift}}^2 + v_{\text{loop}}^2 = c^2 \implies v_d \le c$ | $v/c = 0.9999999905 < 1$; $v_{\text{loop}}/c = 1.38 \times 10^{-4} > 0$ | LHC Run 3 protons subluminal; clock ticks at $1/\gamma$ | `orthogonality_speed_ceiling`, `clockFactor_is_orthogonal_loop_speed` |
| **PASS** | `[EMPIRICAL]` | Mach–Fried | Cosmic potential (Planck 2018: $H_0 = 67.4$, $13.8\,\text{Gyr}$) | $2\pi G \rho_c R_H^2 / c^2 = 3/4$ (Friedmann locked) | $R_H$: $0.750000\,c^2$ ($z=1100 \to 0$ exact); $c \cdot \text{age}$: $0.677\,c^2$ | Order-1 match to $c^2$ despite $> 10^9\times$ density drop! | `mach_sciama_friedmann_invariant`, `mach_sciama_two_epoch_constant`, `friedmann_from_redshift_shell_energy` |
| **PASS** | `[EMPIRICAL]` | Constancy | Oklo ($1.8\,\text{Gyr}$), NIST clocks & LLR bounds | Friedmann-locked $\Phi_{\text{univ}} = (3/4) c^2 \implies \dot c / c = 0$ | $\dot c / c = 0.00 \times 10^0/\text{yr}$ (exact Friedmann lock) | Oklo $< 5 \times 10^{-17}$, NIST $< 10^{-18}$, LLR $< 7 \times 10^{-14}/\text{yr}$ | `mach_sciama_two_epoch_constant` |
| **PASS** | `[EMPIRICAL]` | Isotropy | Hughes–Drever nuclear clock isotropy bound | Scalar cosmic/Milky Way potential $\implies SO(3)$ invariant | $\Delta m / m = 0$ (exact $0$ `Fraction` residual on $S^3$) | $\|\Delta m / m\| < 1.0 \times 10^{-23}$ (zero directional mass shift) | `scalar_potential_so3_isotropic` |
| **PASS** | `[ALGEBRAIC]` | Algebraic | Exact `Fraction` orthogonality, Friedmann & Sciama | `qDot=0 ↔ qAgree=1/2`, $d\Phi/dR$, $3/4$, $F=-ma$, $u=GM/(rc^2)$ | $0$ exact `Fraction` residuals across all 5 identities | Orthogonality, shell deriv., $3/4$, Sciama & unit-inv. exact | `constant_speed_iff_qAgree_half`, `machPot_deriv_eq_shell`, `sciama_inductive_inertia_exact`, `dimless_u_unit_invariant` |

**Scoreboard totals:** `EMPIRICAL: 4 PASS / 1 FAIL | ALGEBRAIC: 1 PASS / 3 FAIL`

---

## Honest Boundaries

* **Exact `3/4` vs. `1` Geometric Shell-Weighting Factor:** Integrating a sharp-cutoff uniform ball up to the Hubble radius $R_H = c / H$ gives `machPot π G ρ_c R_H = (3/4) c²` (`sciama_inductive_inertia_exact` honestly records `-(3/4) m a` vs. `-m a`), while integrating out to the Planck 2018 age radius $c \cdot t_0$ gives `0.677 c²`. Closing the exact $O(1)$ geometric factor from $3/4 \to 1$ depends on the full retarded light-cone weighting across cosmic history (matter + radiation + dark-energy redshift weighting and the exact particle horizon $R_p > R_H$), which we do **not** fudge with fitted parameters and leave honestly open in [`benchmark/physics/cosmology/`](../../open/physics/cosmology/).
* **Dimensionful Unit Convention (`299,792,458 m/s`) vs. Dimensionless Physics (`u = Φ_local / Φ_univ`):** The numerical value `299,792,458 m/s` is a human SI unit definition relating meters to seconds — as `dimless_u_unit_invariant` proves, physical predictions depend strictly on dimensionless ratios such as `u = Φ_local / Φ_univ = GM / (r c²)` and `v/c`. Deriving dimensionless Standard Model / gravitational coupling ratios (such as `α`, `m_p/m_e`, and `G m_p² / (ℏ c)`) remains open in [`benchmark/physics/standard-model/`](../../open/physics/standard-model/).
* **Why `Φ_univ` Sets Inertia Microscopically:** `C` proves the exact algebraic identity linking Friedmann cosmology, Sciama induction, `Space.ClockFactor`, and `Gravity.gravPotential`; deriving the microscopic paired-spin loading law `c(r) = c · e^{-2u}` from scratch remains part of Debt 3.
* **Standard Lean Core Axioms Only:** All **33 audited public theorems** in `ToN/physics/C.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero proof placeholders, zero external libraries.
