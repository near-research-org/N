# ToE — Proof-First Physics Bedrock

`physics/ToE/` is the proof-first physics foundation built directly on top of the 9 locked pure-mathematics pillars in [`mathematics/FTN/`](../../mathematics/FTN/FTN.md).

---

## The `ToE` First Principle: Proof-First, Observation-Second

Every pillar in `physics/ToE/` obeys one non-negotiable discipline and ships as a standardized **3-file trio `<Pillar>.{lean,py,md}`**:

1. **Prove the mathematics first (`<Pillar>.lean`):** Every physical law in `physics/ToE/` is formalized and machine-verified directly on top of `mathematics/FTN/` **before** comparing against experimental data — Lean 4.34.1 core, zero Mathlib, `set_option autoImplicit false`, zero `sorry`, zero custom axioms, and every public theorem audited via `#print axioms` against Lean's standard core axioms only.
2. **Test against observation second (`<Pillar>.py`):** A clean, dependency-free Python 3 script evaluates the **exact formulas proved in `<Pillar>.lean`** against published precision experiments with zero parameter fitting and zero fudging — printing an honest **PASS / FAIL / OPEN** scoreboard that verifies both what the proved model passes, what naive countermodels fail, and what remains outside the pillar's scope.
3. **Document honestly (`<Pillar>.md`):** Companion narrative, complete theorem inventory, scoreboard summary, and explicit **Honest Boundaries** separating explicit physical postulates from pure mathematical deductions and open empirical targets.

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
 │                                       └── physics/ToE/Space.{lean,py,md}   (Pillar 1)
 └── N/ (Bend 2 ↔ Lean 4 language compiler & verifier over FTN)
```

* **Pure Math Bedrock (`mathematics/FTN/`):** Locked 9-pillar pure mathematical foundation (`Axioms` → `Spin`). Zero physical assumptions, zero duplicated helpers.
* **Proof-First Physics (`physics/ToE/`):** Imports `FTN.*` directly to derive exact structural laws of physics from explicitly stated postulates, one audited `<Pillar>.{lean,py,md}` trio at a time.
* **Language & Verification (`N/`):** Pure total Bend 2 ↔ Lean 4 compiler (`NCore.lean`) riding directly on top of `mathematics/FTN/`.

---

## The Physics Pillars

| Pillar | Trio (`lean` / `py` / `md`) | FTN Imports | Explicit Postulate | Core Proved Results & Empirical Verdict |
|---|---|---|---|---|
| **1. Space** | [`Space.lean`](./Space.lean) · [`Space.py`](./Space.py) · [`Space.md`](./Space.md) | `FTN.Axioms`, `FTN.Halting`, `FTN.E`, `FTN.Calculus`, `FTN.Spin` | Constant flat-space light speed $c > 0$ and kinematic clock/contraction factor $r > 0$ satisfying $r^2 + (v/c)^2 = 1$ (`ClockFactor c v r`) | Flat 3D Euclidean space ($\operatorname{Im}\mathbb{H}$, `DualQ` $SE(3)$ rigid frames `rigidAct`/`rigidFrame_act_point`/`rigidFrame_inv_act_point`, zero curvature `law_of_cosines_3d` & `pythagoras_3d`); **Honest Disproofs** proving rigid uncontracted rods fail Michelson–Morley (`rigid_rod_fails_michelson_morley`) and contraction without clock dilation fails Kennedy–Thorndike (`kennedy_thorndike_needs_clock_dilation`); exact flat-space resolution (`contracted_rod_passes_michelson_morley`, `kennedy_thorndike_proper_time`); **Exact Lorentz–Bell Equivalence** (`light_sync_desync_exact`, `flat_space_preserves_minkowski_interval`, `flat_space_preserves_biQuat_interval` via `FTN.Calculus.biQuat_minkowski_interval`, two-sided reciprocity `flat_space_lorentz_inv`, invariant $\pm c$, Einstein velocity composition `flat_space_lorentz_comp`, `ives_stilwell_exact`, `dilated_lifetime_exact`); and `spaceRuleSystem` soundness + strict `FTN.Axioms.Independent` proofs (**54 audited theorems**; `Space.py`: **6 PASS / 4 FAIL countermodels / 6 OPEN**). |

---

## Honest Boundaries

* **Explicit Postulate vs. Pure Deduction (Pillar 1 — `Space`):** `Space.lean` does **not** claim to derive `ClockFactor c v r` ($r^2 + (v/c)^2 = 1$) or physical rod contraction microscopically from pure logic. Instead, `ClockFactor c v r` is declared explicitly as a theorem hypothesis (proved strictly independent in `spaceRuleSystem_observeClockFactor_independent`); once stated, the Michelson–Morley/Kennedy–Thorndike disproofs of naive rigid/undilated models, the exact contracted-rod/slowed-clock resolutions, and the exact isomorphism to 3+1D Minkowski `BiQuatQ` spacetime follow as pure machine-checked theorems.
* **What Pillar 1 Resolves vs. What Remains `OPEN` for Future Pillars:** Pillar 1 proves that flat 3D Euclidean space with physical rod contraction, slowed clocks, and light-flash synchronization matches every flat inertial relativistic test (Michelson–Morley / Nagel 2015, Kennedy–Thorndike / Tobar 2010, Ives–Stilwell / Botermann 2014, CERN Muon Storage Ring 1977). Microscopic dynamical derivation of $r(\beta)$ from Spin-Force equilibrium, gravitational redshift/GPS, $2\times$ light bending, Mercury perihelion precession, Gravity Probe B frame-dragging, and Hulse–Taylor / LIGO quadrupole radiation are explicitly tracked as **`OPEN`** in [`Space.py`](./Space.py) for subsequent pillars.
* **Legacy `physics/` Modules:** Existing exploratory modules in `physics/general-relativity/`, `physics/standard-model/`, and `physics/cosmology/` remain untouched while the proof-first `physics/ToE/` stack is built cleanly from `mathematics/FTN/`.
