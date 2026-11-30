# ToE — Proof-First Physics Bedrock

`physics/ToE/` is the proof-first physics foundation built directly on top of the 9 locked pure-mathematics pillars in [`mathematics/FTN/`](../../mathematics/FTN/FTN.md).

---

## The `ToE` First Principle: Proof-First, Observation-Second

Every pillar in `physics/ToE/` obeys one non-negotiable discipline and ships as a standardized **3-file trio `<Pillar>.{lean,py,md}`**:

1. **Prove the mathematics first (`<Pillar>.lean`):** Every physical law in `physics/ToE/` is formalized and machine-verified directly on top of `mathematics/FTN/` **before** comparing against experimental data — Lean 4.34.1 core, zero Mathlib, `set_option autoImplicit false`, zero `sorry`, zero custom axioms, and every public theorem audited via `#print axioms` against Lean's standard core axioms only.
2. **Test against observation second (`<Pillar>.py`):** A clean, dependency-free Python 3 script evaluates the **exact formulas proved in `<Pillar>.lean`** against published precision experiments with zero parameter fitting and zero fudging — printing a focused **PASS / FAIL** scoreboard that tests strictly that pillar's own proved predictions (**PASS**) and falsified negative-control countermodels (**FAIL**), without out-of-scope `OPEN` row clutter.
3. **Document honestly (`<Pillar>.md`):** Companion narrative, complete theorem inventory, scoreboard summary, and explicit **Honest Boundaries** separating explicit physical postulates from pure mathematical deductions and open empirical targets for future pillars.

---

## Architecture

```
mathematics/FTN/ (9 locked pure-math pillars)
 ├── FTN.Axioms
 │    ├── FTN.Godel
 │    └── FTN.Halting
 │         └── FTN.E
 │              └── FTN.Numbers
 │                   └── FTN.Infinity
 │                        └── FTN.Limits
 │                             └── FTN.Calculus
 │                                  └── FTN.Spin
 │                                       └── physics/ToE/Space.{lean,py,md}       (Pillar 1)
 │                                            ├── physics/ToE/Spooky.{lean,py,md}   (Pillar 2)
 │                                            │    └── physics/ToE/Slit.{lean,py,md} (Pillar 4)
 │                                            └── physics/ToE/Redshift.{lean,py,md} (Pillar 3)
 └── N/ (Bend 2 ↔ Lean 4 language compiler & verifier over FTN)
```

* **Pure Math Bedrock (`mathematics/FTN/`):** Locked 9-pillar pure mathematical foundation (`Axioms` → `Spin`). Zero physical assumptions, zero duplicated helpers.
* **Proof-First Physics (`physics/ToE/`):** Imports `FTN.*` (and prior `ToE.*` pillars) directly to derive exact structural laws of physics from explicitly stated postulates, one audited `<Pillar>.{lean,py,md}` trio at a time.
* **Language & Verification (`N/`):** Pure total Bend 2 ↔ Lean 4 compiler (`NCore.lean`) riding directly on top of `mathematics/FTN/`.

---

## The Physics Pillars

| Pillar | Trio (`lean` / `py` / `md`) | Imports | Explicit Postulate | Core Proved Results & Empirical Verdict |
|---|---|---|---|---|
| **1. Space** | [`Space.lean`](./Space.lean) · [`Space.py`](./Space.py) · [`Space.md`](./Space.md) | `FTN.Axioms`, `FTN.Halting`, `FTN.E`, `FTN.Calculus`, `FTN.Spin` | Constant flat-space light speed $c > 0$ and kinematic clock/contraction factor $r > 0$ satisfying $r^2 + (v/c)^2 = 1$ (`ClockFactor c v r`) | Flat 3D Euclidean space ($\operatorname{Im}\mathbb{H}$, `DualQ` $SE(3)$ rigid frames `rigidAct`/`rigidFrame_act_point`/`rigidFrame_inv_act_point`, zero curvature `law_of_cosines_3d` & `pythagoras_3d`); **Honest Disproofs** proving rigid uncontracted rods fail Michelson–Morley (`rigid_rod_fails_michelson_morley`) and contraction without clock dilation fails Kennedy–Thorndike (`kennedy_thorndike_needs_clock_dilation`); exact flat-space resolution (`contracted_rod_passes_michelson_morley`, `kennedy_thorndike_proper_time`); **Exact Lorentz–Bell Equivalence** (`light_sync_desync_exact`, `flat_space_preserves_minkowski_interval`, `flat_space_preserves_biQuat_interval` via `FTN.Calculus.biQuat_minkowski_interval`, two-sided reciprocity `flat_space_lorentz_inv`, invariant $\pm c$, Einstein velocity composition `flat_space_lorentz_comp`, `ives_stilwell_exact`, `dilated_lifetime_exact`); and `spaceRuleSystem` soundness + strict `FTN.Axioms.Independent` proofs (**54 audited theorems**; `Space.py`: **6 PASS / 4 FAIL negative controls**). |
| **2. Spooky** | [`Spooky.lean`](./Spooky.lean) · [`Spooky.py`](./Spooky.py) · [`Spooky.md`](./Spooky.md) | `FTN.Axioms`, `FTN.Halting`, `FTN.E`, `FTN.Spin`, `ToE.Space` | Exact instantaneous total-spin conservation (`sA + sB = 0`, `SingletPair`) paired with `FTN.Halting.qAgree` continuous relational agreement on flat `ToE.Space`'s global "now" | **Local Pre-Snapped `Bool` / `±1` Bell–CHSH Wall** (`local_chsh_deterministic_bound`, `local_chsh_mixture_bound`, `local_bool_hv_bound`: `\|S\| ≤ 2` for every finite local hidden-variable mixture); **Conservation-Coupled Opposite Spins** (`singletPair_opposite`, `singlet_two_body_torque_balanced` via `FTN.Spin.totalSpin_conserved`, `unitDir_dot_bound`, `singlet_probs_valid`, `singlet_same_axis_anticorrelated`, `singlet_opposite_axis_correlated`, `singlet_corr_eq_neg_dot` `E(a,b) = -a·b`, `singlet_corr_rot_invariant`); **Constructive Rational Bell Violation & 4-Line Tsirelson Ceiling** (`spooky_beats_bell_345` `\|S\| = 14/5 = 2.8 > 2`, `spooky_rules_out_all_local_hv`, `spooky_beats_bell_20_21_29` `\|S\| = 82/29`, `spooky_tsirelson_ceiling` `S² ≤ 8` via `FTN.Spin.qNorm2_qCross`, `spooky_tsirelson_peak_attained` `S² = 8`); **Exact No-Signaling & Zero Time-Travel Loops** (`spooky_no_signaling_bob/alice`, `causalStep_rigidAct_invariant`, `flat_space_causal_monotone`, `flat_space_no_time_travel_loop`, `lorentzT_apparent_offset_of_global_now`); and `spookyRuleSystem` soundness + strict `FTN.Axioms.Independent` proofs (**52 audited theorems**; `Spooky.py`: **5 PASS / 3 FAIL negative controls** against Aspect 1982, Hensen 2015, and Storz 2023). |
| **3. Redshift** | [`Redshift.lean`](./Redshift.lean) · [`Redshift.py`](./Redshift.py) · [`Redshift.md`](./Redshift.md) | `FTN.Axioms`, `FTN.Halting`, `FTN.E`, `ToE.Space` | Matter moves apart through flat 3D `ToE.Space` under `ClockFactor c v r` (with external cosmic constant $L = \Lambda c^2/3$ declared openly, not derived) | **Negative Control (Naive Static Tired Light Refuted)** (`tired_light_fails_sn_time_dilation`, `tired_light_surface_brightness_gap`); **Flat-Space Kinematic Doppler & Supernova Time Dilation** (`dopplerFactor_sq`, `dopplerFactor_reciprocal`, `flat_space_time_dilation_eq_doppler` proving wavelength redshift and light-curve time dilation equal the exact same factor `1 + z`); **Multiplicative Subluminal Chaining** (`dopplerFactor_comp`, `chainVel_subluminal` `\|v_n\| < c`, `chained_subluminal_redshift_unbounded`, `chained_345_jwst` `z = 15 > 14.32`, `chained_345_cmb_11` `z = 2047 > 1089` strictly `< c` with zero space stretching); **Planck Blackbody & Milne–McCrea $\iff$ Friedmann** (`blackbody_ratio_invariant`, `tolman_bolometric_dimming_exact`, `milne_mccrea_friedmann_identity`, `flat_friedmann_iff_zero_shell_energy`, `shell_energy_conserved_under_accel`); and `redshiftRuleSystem` soundness + strict `FTN.Axioms.Independent` proofs (**47 audited theorems**; `Redshift.py`: **7 PASS / 3 FAIL negative controls** against DES 2024, Blondin 2008, COBE FIRAS, Riechers 2022, JWST, and Planck CMB). |
| **4. Slit** | [`Slit.lean`](./Slit.lean) · [`Slit.py`](./Slit.py) · [`Slit.md`](./Slit.md) | `FTN.Axioms`, `FTN.Halting`, `FTN.E`, `FTN.Numbers`, `FTN.Calculus`, `FTN.Spin`, `ToE.Space`, `ToE.Spooky` | Continuous quaternion spin-flow superposition (`q₁ + q₂`) with quadratic energy readout (`‖q₁ + q₂‖²`) | **Negative Control (Classical Marbles Cannot Cancel)** (`classical_forbids_dark_fringe`); **Spin-Flow Interference** (`flowIntensity_decomp` `‖q₁+q₂‖² = I₁ + I₂ + 2⟨q₁,q₂⟩`, `flow_constructive_bright_fringe` `4 I₀`, `flow_destructive_dark_fringe` `0`, `flow_phase_turn_interference` `2 a² (1 + cos Δφ)`); **Which-Way Destruction = 4D Orthogonality** (`whichWay_orthogonality_kills_fringes`, `taggedIntensity_orthogonal_tags`, zero conscious observer); **Englert Complementarity = `FTN.Spin` Lagrange Identity** (`fringe_visibility_formula`, `englert_duality_exact` `V² + D² = 1` in 3 lines from `qNorm2_qCross`, `englert_mixed_inequality` `V² + D² ≤ 1`, `englert_345_witness`); **Quantum Eraser = Zero Retrocausality** (`eraser_plus_recovers_fringes`, `eraser_minus_recovers_antifringes`, `eraser_sum_cancels_to_classical`, generalized arbitrary orthonormal-basis Parseval theorem `eraser_any_basis_zero_retrocausality`); and `slitRuleSystem` soundness + strict `FTN.Axioms.Independent` proofs (**58 audited theorems**; `Slit.py`: **5 PASS / 2 FAIL negative controls** against Tonomura 1989, Bach 2013, Arndt 1999 C₆₀, Dürr–Nonn–Rempe 1998 Rb, and Walborn 2002). |

---

## Honest Boundaries

* **Explicit Postulate vs. Pure Deduction (Pillar 1 — `Space`):** `Space.lean` does **not** claim to derive `ClockFactor c v r` ($r^2 + (v/c)^2 = 1$) or physical rod contraction microscopically from pure logic. Instead, `ClockFactor c v r` is declared explicitly as a theorem hypothesis (proved strictly independent in `spaceRuleSystem_observeClockFactor_independent`); once stated, the Michelson–Morley/Kennedy–Thorndike disproofs of naive rigid/undilated models, the exact contracted-rod/slowed-clock resolutions, and the exact isomorphism to 3+1D Minkowski `BiQuatQ` spacetime follow as pure machine-checked theorems.
* **Open Downstream Targets Beyond Pillar 1 (`Space`):** Pillar 1 resolves every flat inertial relativistic test (Michelson–Morley / Nagel 2015, Kennedy–Thorndike / Tobar 2010, Ives–Stilwell / Botermann 2014, CERN Muon Storage Ring 1977). Microscopic dynamical derivation of $r(\beta)$ from Spin-Force equilibrium, gravitational redshift/GPS, $2\times$ light bending, Mercury perihelion precession, Gravity Probe B frame-dragging, and Hulse–Taylor / LIGO quadrupole radiation remain open for downstream gravity and matter pillars (documented in [`Space.md`](./Space.md)).
* **Open Downstream Targets Beyond Pillar 2 (`Spooky`):** Pillar 2 dissolves Bell–CHSH nonlocality into conservation-coupled opposite spins on flat `ToE.Space`'s global "now" with zero signaling and zero time-travel paradoxes. Microscopic continuous-to-discrete detector lockup dynamics remain open for future dynamical pillars, and physical energy/radiative signals (light and gravitational waves such as GW170817) propagate at finite speed $c$, not instantaneously (documented in [`Spooky.md`](./Spooky.md)).
* **Open Downstream Targets Beyond Pillar 3 (`Redshift`):** Pillar 3 dissolves the "empty space stretching like rubber" interpretation of cosmological redshift by showing matter moving apart in flat 3D `ToE.Space` reproduces supernova time dilation, CMB blackbody scaling, arbitrarily large subluminal redshifts (`JWST`/`CMB`), and Friedmann energy balance while refuting naive tired light. What drives cosmic acceleration / dark energy (`L = Λc²/3`) and the microscopic Spin Force law remain open for later pillars (documented in [`Redshift.md`](./Redshift.md)).
* **Open Downstream Targets Beyond Pillar 4 (`Slit`):** Pillar 4 dissolves wave–particle duality, which-way fringe destruction, complementarity (`V² + D² = 1`), and quantum-eraser retrocausality using continuous spin-flow superposition + quadratic energy readout + 4D orthogonality. The microscopic single-click localization dynamics (how one detector atom absorbs a discrete click out of the continuous field) remains honestly open — the same measurement-lockup seam noted in `Spooky.md` (documented in [`Slit.md`](./Slit.md)).
* **Focused Scoreboard Standard:** Each pillar's `<Pillar>.py` verifies strictly that pillar's own proved model (`PASS`) and falsified negative-control countermodels (`FAIL`), while out-of-scope open problems are tracked cleanly in `<Pillar>.md` under **Honest Boundaries**.
* **Legacy `physics/` Modules:** Existing exploratory modules in `physics/general-relativity/`, `physics/standard-model/`, and `physics/cosmology/` remain untouched while the proof-first `physics/ToE/` stack is built cleanly from `mathematics/FTN/`.
