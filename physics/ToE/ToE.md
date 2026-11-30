# ToE — Proof-First Physics Bedrock

`physics/ToE/` is the proof-first physics foundation built directly on top of the 9 locked pure-mathematics pillars in [`mathematics/FTN/`](../../mathematics/FTN/FTN.md).

---

## The `ToE` First Principle: Proof-First, Observation-Second

Every module in `physics/ToE/` obeys one non-negotiable discipline:

1. **Prove the mathematics first:** Every physical law in `physics/ToE/` is formalized and machine-verified directly on top of `mathematics/FTN/` **before** comparing against experimental data — Lean 4.34.1 core, zero Mathlib, `set_option autoImplicit false`, zero `sorry`, zero custom axioms, and every theorem audited via `#print axioms` against Lean's standard core axioms only.
2. **Zero unproved guesses, zero reward-hacking, zero hidden postulates:** Empirical numbers are never back-fitted into ad-hoc formulas or smuggled in as silent axioms.
3. **Explicit postulate separation (`Honest Boundaries`):** Whenever a physical hypothesis is introduced (for example, a universal constant speed budget $c > 0$ in flat Euclidean space), it is declared explicitly as a theorem hypothesis — strictly separated from (a) the pure mathematical consequences proved from `mathematics/FTN/` and (b) empirical tests or open physical comparisons against observation.

---

## Architecture

```
mathematics/FTN/ (9 locked pure-math pillars)
 ├── FTN.Axioms
 │    ├── FTN.Godel
 │    └── FTN.Halting
 │         └── FTN.E
 │              ├── FTN.Numbers
 │              │    └── FTN.Infinity
 │              │         └── FTN.Limits
 │              │              └── FTN.Calculus
 │              │                   └── FTN.Spin
 │              └── physics/ToE/FlatSpaceClocks.lean   (Pillar 1)
 └── N/ (Bend 2 ↔ Lean 4 language compiler & verifier over FTN)
```

* **Pure Math Bedrock (`mathematics/FTN/`):** Locked 9-pillar pure mathematical foundation (`Axioms` → `Spin`). Zero physical assumptions, zero duplicated helpers.
* **Proof-First Physics (`physics/ToE/`):** Imports `FTN.*` directly to derive exact structural laws of physics from explicitly stated postulates, one audited pillar at a time.
* **Language & Verification (`N/`):** Pure total Bend 2 ↔ Lean 4 compiler (`NCore.lean`) riding directly on top of `mathematics/FTN/`.

---

## The Physics Pillars

| Pillar | Lean Module | FTN Imports | Explicit Postulate | Core Proved Results |
|---|---|---|---|---|
| **1. Flat-Space Clocks** | [`physics/ToE/FlatSpaceClocks.lean`](./FlatSpaceClocks.lean) | `FTN.Halting`, `FTN.E` | Constant total speed budget $c > 0$ for an internal circular clock (speed $u$) plus flat-space drift $(a, b, v)$ | Orthogonal drift (`a = b = 0`) and exact speed partition $u^2 + v^2 = c^2$ (`flat_space_drift_orthogonal_and_partition`); Pythagorean proper-time law $r^2 + \beta^2 = 1$, causal speed limit $\lvert\beta\rvert \le 1$, strict clock dilation ($v \neq 0 \implies r^2 < 1$), and Lorentz factor $\gamma^2(1 - \beta^2) = 1$ (`relativistic_time_no_space_deformity`); direct `S³` spin embedding (`kinematicSpin`); subluminal closure of velocity composition `β₁ ⊕ β₂` (`relVelAdd_subluminal`) and Bondi homomorphism `bondiK_hom`; unit-circle internal clock `‖qExp(θ·ω)‖² = 1` (`flat_space_internal_clock_unit_circle`); and pure additive rapidity $\varphi_1 + \varphi_2$ in `FTN.E`'s logarithmic coordinates (`bondiK_rapidity_additive`). |

---

## Honest Boundaries

* **Explicit Postulate vs. Pure Deduction (Pillar 1):** `FlatSpaceClocks.lean` does **not** claim to derive the existence of a universal speed budget $c$ from pure logic. Instead, $c > 0$ and the constant-speed quadrature condition `helixSpeedSq = c²` are explicit hypotheses; once assumed, orthogonal drift, $u^2 + v^2 = c^2$, $r^2 + \beta^2 = 1$, $|v| \le c$, strict time dilation, $\gamma^2(1 - \beta^2) = 1$, subluminal closure, and additive rapidity follow as pure machine-checked theorems.
* **What Pillar 1 Matches vs. What Remains Open to Observation & Future Pillars:** Along any single worldline, $r^2 + \beta^2 = 1$ is algebraically identical to Minkowski proper time $d\tau^2 = dt^2 - (dx/c)^2$, while keeping Euclidean space rigid (no Lorentz length contraction and a preferred global "now"). Distinguishing flat-space clock mechanics from full Lorentz-covariant spacetime geometry, curved gravity, and coupled field dynamics requires explicit downstream pillars and direct comparison against empirical tests (e.g. Michelson–Morley, Ives–Stilwell, gravitational redshift, light bending, and spin-field couplings).
* **Legacy `physics/` Modules:** Existing exploratory modules in `physics/general-relativity/`, `physics/standard-model/`, and `physics/cosmology/` remain untouched while the proof-first `physics/ToE/` stack is built cleanly from `mathematics/FTN/`.
