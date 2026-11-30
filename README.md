> *"There is no knowledge more valuable than when you're onto something."*

# N — Unified Proof-First Foundation for Mathematics & Physics

**N** is a minimum-description-length (MDL), proof-first formal foundation written in **pure Lean 4.34.1 core** (zero Mathlib, zero `sorry`, zero custom axioms) paired with observation-second Python empirical scoreboards and a pure, total **Bend 2 ↔ Lean 4** compiler.

---

## Architecture

Every file in this repository lives in one of five cleanly separated roles:

| Directory / Entry | Role & Boundary |
|---|---|
| **[`kernel/`](./kernel/README.md)** | **The ONE unified foundation for both mathematics and physics.** 8 strictly-chained pure Lean 4.34.1 core pillars (`Kernel.Axioms` → `Kernel.Spin`), zero Mathlib, zero `sorry`, zero custom axioms, zero unused leaves, strict bottom-to-top DAG — **never** imports `tests/` or `src/`. |
| **[`tests/faq/`](./tests/README.md)** | **"Frequently Asked Questions" — passed & machine-verified stress-tests.** Mathematical (`.lean + .md`) and physical (`.lean + .py + .md`) stress-tests proved strictly from `kernel/` and evaluated against published experiments with zero parameter fitting. Any local postulate not yet derived from `kernel/` is tracked openly as **Technical Debt** — we never bloat `kernel/` with single-test hacks; a law only enters `kernel/` when one clean addition pays down multiple debts at once. |
| **[`tests/open/`](./tests/README.md#testsopen--open-benchmarks-not-passed-yet)** | **Open Benchmarks (not passed yet).** Millennium Prize & analytic number theory problems (`tests/open/math/`) alongside full Cosmology, General Relativity strong-field/GWs, and Standard Model particle spectrum targets (`tests/open/physics/`). |
| **[`src/`](./src/README.md)** | **The `N` compiler & verifier (Bend 2 ↔ Lean 4).** Pure, total Bend 2 compiler (`ALL PROOFS CHECK`, zero `@unsafe`) + `src/NCore.lean` runtime compiling directly against `kernel/` so language syntax and foundation can never drift. |
| **[`scripts/verify.sh`](./scripts/verify.sh)** | **One-command end-to-end verification.** Enforces the DAG & zero-`sorry`/zero-custom-axiom gates, compiles all 15 Lean modules (`kernel/` + `tests/faq/` + `src/NCore.lean`), audits every `#print axioms` output line, runs all 5 Python empirical scoreboards, checks all 6 Bend 2 modules + `.n` examples (including negative-control rejection of `fail.n`), and verifies zero `.olean` leakage inside the git tree. |

*(Legacy Nix compatibility files [`N/FTN.lean`](./N/FTN.lean), [`flake.nix`](./flake.nix), and [`flake.lock`](./flake.lock) remain untouched.)*

---

## Quick Start

```bash
./scripts/verify.sh
```

To reuse a persistent `.olean` cache directory outside the repository:

```bash
N_OLEAN_DIR=/tmp/n_olean ./scripts/verify.sh
```

---

## 1-Page Kernel Map (`kernel/` — 8 Chained Pillars · 454 Audited Theorems)

```
Kernel.Axioms (17)
 └── Kernel.Halting (42)
      └── Kernel.E (21)
           └── Kernel.Numbers (49)
                └── Kernel.Infinity (53)
                     └── Kernel.Limits (56)
                          └── Kernel.Calculus (133)
                               └── Kernel.Spin (83)
                                    └── [Reserved Slot 9: Kernel.Force]
```

| # | Pillar | Doc | Theorems | Core Synthesis |
|---|---|---|---:|---|
| **1** | [`kernel/Axioms.lean`](./kernel/Axioms.lean) | [`Axioms.md`](./kernel/Axioms.md) | 17 | Axioms dissolve into 0-premise inference rules inside `RuleSystem`, with a strict Lewis Carroll asymmetry proving proper rules cannot collapse back into axioms. |
| **2** | [`kernel/Halting.lean`](./kernel/Halting.lean) | [`Halting.md`](./kernel/Halting.md) | 42 | Discrete `Bool` snapping triggers Lawvere's contradiction; continuous relational truth from $a \cdot \bar{b}$ turns undecidable self-reference into exact $90^\circ$ orthogonality ($1/2$, unit imaginary torque). |
| **3** | [`kernel/E.lean`](./kernel/E.lean) | [`E.md`](./kernel/E.md) | 21 | $e$ is `1` in logarithmic coordinates — the unique unit-rate continuous motion map `qExp Ω = ∑ Ω^k / k!` on $\mathbb{H}$ (real scaling along $\mathbb{R}$, norm-`1` rotation along any $\hat{\omega} \in S^2$). |
| **4** | [`kernel/Numbers.lean`](./kernel/Numbers.lean) | [`Numbers.md`](./kernel/Numbers.md) | 49 | Numbers dissolve into composable actions & flow snapshots: self-closing $\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$ (Frobenius ceiling), non-collapsing Clifford chains ($\mathbb{O} \to \operatorname{Cl}(0,6)$), and zero-divisor collapse at $\mathbb{S}$. |
| **5** | [`kernel/Infinity.lean`](./kernel/Infinity.lean) | [`Infinity.md`](./kernel/Infinity.md) | 53 | Outward stepping ($\aleph_0$) vs. inward zoom ($2^{\aleph_0}$); continuity collapses $|C(\mathbb{R},\mathbb{R})|$ and $|C(\mathbb{H},\mathbb{H})|$ back down to $2^{\aleph_0}$; stereographic projection maps $\mathbb{Q}$ to $S^1$ with `-1` as the horizon at $\infty$. |
| **6** | [`kernel/Limits.lean`](./kernel/Limits.lean) | [`Limits.md`](./kernel/Limits.md) | 56 | Microscope ($h \to 0$) $\leftrightarrow$ Telescope ($x \to \infty$) mirror duality via $x \mapsto 1/x$; limit-free Dual Quaternion algebra ($\varepsilon^2 = 0$); Lawvere's 4-line SDG wall; exact algebraic-zoom = limit derivative on all polynomials. |
| **7** | [`kernel/Calculus.lean`](./kernel/Calculus.lean) | [`Calculus.md`](./kernel/Calculus.md) | 133 | Static ops lift iff continuous; strict asymmetry proves `S_h`, `D`, `∫` live one level up; `S_h = exp(hD)`, `[D, X] = Id`, constructive FTC & conservation law; 3D spin torque `[ω, v] = 2(ω × v)` via 2:1 `S³ → SO(3)` double cover & `BiQuatQ` Minkowski interval. |
| **8** | [`kernel/Spin.lean`](./kernel/Spin.lean) | [`Spin.md`](./kernel/Spin.md) | 83 | Conservation laws freeze 2D (`2 - 2 = 0`) and force unique 3D spin torque (`3 - 2 = 1`, `[H, s] = 2(H × s)`); $N$-spin Noether laws & LLG dissipation split; resolves `N/FTN.lean`'s 4D mystery; discrete chain $\to$ Landau–Lifshitz PDE; Hamilton's 3D Nabla **`∇² = -Δ`**. |
| *9* | *`kernel/Force.lean`* *(Reserved)* | — | — | **Reserved next pillar:** enters `kernel/` only when one clean dynamical law pays down multiple entries in the Technical Debt Ledger simultaneously. |

---

## FAQ Scoreboard (`tests/faq/` — 6 FAQs · 283 Audited Theorems · 31 PASS / 16 FAIL Controls)

| FAQ | Domain | Lean Module | Audited Theorems | Python Scoreboard | Primary Question Dissolved |
|---|---|---|---:|---|---|
| **[`Godel`](./tests/faq/Godel.md)** | Math | [`tests/faq/Godel.lean`](./tests/faq/Godel.lean) | 9 | *(pure math)* | First-order arithmetic in `Kernel.Axioms.RuleSystem` is sound, consistent, and exact-complete with the $\omega$-rule — and strictly incomplete without it. |
| **[`Space`](./tests/faq/Space.md)** | Physics | [`tests/faq/Space.lean`](./tests/faq/Space.lean) · [`Space.py`](./tests/faq/Space.py) | 54 | **6 PASS / 4 FAIL** | Flat 3D $SE(3)$ space + contracted rods & slowed clocks (`ClockFactor`) dissolves Michelson–Morley / Kennedy–Thorndike and is algebraically isomorphic to 3+1D Minkowski `BiQuatQ` spacetime. |
| **[`Spooky`](./tests/faq/Spooky.md)** | Physics | [`tests/faq/Spooky.lean`](./tests/faq/Spooky.lean) · [`Spooky.py`](./tests/faq/Spooky.py) | 52 | **5 PASS / 3 FAIL** | Conservation-coupled opposite spins on flat `Space`'s global "now" beat Bell–CHSH (`14/5`, `82/29`), hit Tsirelson's ceiling (`S² ≤ 8`) in 4 lines, and guarantee zero signaling & zero time-travel loops. |
| **[`Redshift`](./tests/faq/Redshift.md)** | Physics | [`tests/faq/Redshift.lean`](./tests/faq/Redshift.lean) · [`Redshift.py`](./tests/faq/Redshift.py) | 47 | **7 PASS / 3 FAIL** | Matter moving apart in flat 3D `Space` refutes naive tired light while matching SN time dilation `1 + z`, unbounded subluminal chaining (`JWST`/`CMB` $< c$), Planck blackbody, Tolman $(1+z)^{-4}$, and Milne–McCrea $\iff$ Friedmann. |
| **[`Slit`](./tests/faq/Slit.md)** | Physics | [`tests/faq/Slit.lean`](./tests/faq/Slit.lean) · [`Slit.py`](./tests/faq/Slit.py) | 58 | **5 PASS / 2 FAIL** | Continuous quaternion spin-flow superposition + quadratic energy readout + 4D orthogonality dissolves wave–particle duality, derives Englert's `V² + D² = 1` in 3 lines from `Kernel.Spin`, and proves zero-retrocausal quantum erasure. |
| **[`Gravity`](./tests/faq/Gravity.md)** | Physics | [`tests/faq/Gravity.lean`](./tests/faq/Gravity.lean) · [`Gravity.py`](./tests/faq/Gravity.py) | 63 | **8 PASS / 4 FAIL** | Flat-space von Laue `1×`/`2×` coupling + `e^{-u}` clock / `n(r)=e^{+2u}` optical index + Darwin spin-motion matches all weak-field/PPN (`β=γ=1`)/GPS/frame-dragging data, predicts a falsifiable horizonless `2e` shadow (`+4.63%` for ngEHT), and proves time-reversible forces cannot decay Hulse–Taylor orbits. |

**Total audited `#print axioms` theorems verified by `./scripts/verify.sh`:** **737** (`454` in `kernel/` + `283` in `tests/faq/`), all depending strictly on Lean 4.34.1 standard core axioms (`propext`, `Classical.choice`, `Quot.sound`, or no axioms).

---

## Technical Debt Ledger

We track every local postulate not yet derived from `kernel/` openly so nothing is swept under the rug:

1. **Debt 1 — Finite-speed-$c$ wave/radiation `(∂_t + I∇)` + Heaviside rod contraction `L_par = r·L` + static `Δ(1/r) = 0`:**
   - Currently postulated in `Space` (`ClockFactor c v r`, contracted rod) and exposed by `Gravity`'s Hulse–Taylor wall (`time_reversible_no_orbit_decay`, plus `GW170817` propagation at speed $c$).
2. **Debt 2 — Microscopic continuous-to-discrete click lockup:**
   - Shared measurement-localization seam in `Spooky` and `Slit` (how one detector atom locks into a discrete click out of a continuous spin-flow field).
3. **Debt 3 — Spin-2 attraction / Darwin coupling / Dark Energy `Λ`:**
   - Currently postulated in `Gravity` (`e^{-u}` clock, `n(r) = e^{+2u}`, Darwin `3/4 + 1/4 = 1` spin-motion coupling) and `Redshift` (external cosmic constant $L = \Lambda c^2/3$).
4. **Debt 4 — Matter spectrum & nonlinear PDEs:**
   - Standard Model fermion/boson spectrum, nuclear binding, strong-field GR mergers, and global nonlinear PDE / analytic number theory problems in `tests/open/`.

---

## Open Benchmarks (`tests/open/`)

Benchmarks we have **not** passed yet:

* **Mathematics ([`tests/open/math/`](./tests/open/math)):** [`bsd`](./tests/open/math/bsd), [`collatz`](./tests/open/math/collatz), [`goldbach`](./tests/open/math/goldbach), [`hodge`](./tests/open/math/hodge), [`navier-stokes`](./tests/open/math/navier-stokes), [`p-vs-np`](./tests/open/math/p-vs-np), [`poincare`](./tests/open/math/poincare), [`riemann`](./tests/open/math/riemann), [`twin-primes`](./tests/open/math/twin-primes).
* **Physics ([`tests/open/physics/`](./tests/open/physics)):** [`cosmology`](./tests/open/physics/cosmology), [`general-relativity`](./tests/open/physics/general-relativity), [`standard-model`](./tests/open/physics/standard-model).
