> *"There is no knowledge more valuable than when you're onto something."*

# N — Unified Proof-First Foundation for Mathematics & Physics

**N** is a minimum-description-length (MDL), proof-first formal foundation written in **pure Lean 4.34.1 core** (zero Mathlib, zero `sorry`, zero custom axioms) paired with observation-second Python empirical scoreboards and a pure, total **Bend 2 ↔ Lean 4** compiler.

---

## Architecture

Every file in this repository lives in one of five cleanly separated roles:

| Directory / Entry | Role & Boundary |
|---|---|
| **[`kernel/`](./kernel/README.md)** | **The ONE small, unified, interlocking core for both mathematics and physics.** 4 minimal pure Lean 4.34.1 core modules (`Rules`, `Algebra`, `Analysis`, `Conservation`) + 1 umbrella (`Kernel.lean`) — **4,426 lines** (compressed **69.3% / 3.25×** from the 14,397-line essay archive), **132 audited theorems**, zero paradox essays, zero physics hacks, zero Mathlib, zero `sorry`, zero custom axioms, strict bottom-to-top DAG — **never** imports `tests/` or `src/`. |
| **[`tests/faq/`](./tests/README.md)** | **"Frequently Asked Questions" — all 21 passed & machine-verified stress-tests + compile-time congruence check.** Split cleanly into **[`tests/faq/math/`](./tests/faq/math)** (7 math FAQs, `285` audited theorems), **[`tests/faq/physics/`](./tests/faq/physics)** (14 physics FAQs — including **`Spin`** moved here from math! — `599` audited theorems; disaggregated scoreboards: `43 PASS / 36 FAIL` empirical, `2 PASS / 0 FAIL` kinematic/external, `30 PASS / 4 FAIL` algebraic), and **[`tests/faq/Congruence.lean`](./tests/faq/Congruence.lean)** (`13` joint cross-domain theorems importing all 21 FAQs simultaneously). Any local postulate not yet derived from `kernel/` is tracked openly as **Technical Debt** — a law only enters `kernel/` when one clean addition pays down multiple debts at once. |
| **[`tests/open/`](./tests/README.md#testsopen--open-benchmarks-not-passed-yet)** | **Open Benchmarks (not passed yet).** Millennium Prize & analytic number theory problems (`tests/open/math/`) alongside full Cosmology, General Relativity strong-field/GWs, and Standard Model targets (`tests/open/physics/`). |
| **[`src/`](./src/README.md)** | **The `N` compiler & verifier (Bend 2 ↔ Lean 4).** Pure, total Bend 2 compiler (`ALL PROOFS CHECK`, zero `@unsafe`) + `src/NCore.lean` runtime importing `Kernel` directly so language syntax and foundation can never drift. |
| **[`scripts/verify.sh`](./scripts/verify.sh)** | **One-command end-to-end verification.** Enforces the strict DAG & zero-`sorry`/zero-custom-axiom gates, compiles all **28 Lean modules** (`5 kernel/` + `7 math FAQs` + `14 physics FAQs` + `Congruence.lean` + `src/NCore.lean`), audits every `#print axioms` output line (**1,029 audited theorems**), runs all 13 Python scoreboards, checks all 6 Bend 2 modules + 4 `.n` examples (including negative-control rejection of `fail.n`), and verifies zero `.olean` leakage inside the git tree. |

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

## Distilled Kernel Map (`kernel/` — 4 Core Modules + Umbrella · 4,426 Lines · 132 Audited Theorems)

```
Kernel.Rules (568 L · 17 thms)          Kernel.Algebra (1,472 L · 49 thms)
       │                                       │
       │                                       └──▶ Kernel.Analysis (1,995 L · 53 thms)
       │                                                   │
       │                                       ┌───────────┘
       │                                       ▼
       │                                Kernel.Conservation (374 L · 13 thms)
       │                                       │
       └───────────────────┬───────────────────┘
                           ▼
                    Kernel (17 L umbrella)
                      └── [Reserved Slot 5: Kernel.Force]
```

| # | Module | Lines | Theorems | Core Synthesis |
|---|---|---:|---:|---|
| **1** | [`kernel/Rules.lean`](./kernel/Rules.lean) ([`Rules.md`](./kernel/Rules.md)) | 568 | 17 | Axioms dissolve into 0-premise inference rules inside `RuleSystem` (`Proof`, `Derives`, `omegaRule`, `Redundant`, `Independent`), with Lewis Carroll's strict asymmetry proving proper rules cannot collapse back into axioms. |
| **2** | [`kernel/Algebra.lean`](./kernel/Algebra.lean) | 1,472 | 49 | Exact `Rat` order/abs/Archimedean/power algebra; composable `Action`/`iterAction`; Quaternions `QuatQ` ($\mathbb{H}$, `qCross`, **`qNorm2_qCross`** Lagrange identity, `qAgree`, `qSpinConj`, `qPow`); Dual Quaternions `DualQ`, `AffQ`, and $SE(3)$ `rigidFrame`; `SplitQuatQ`; and `BiQuatQ` (3+1D Minkowski interval `biQuat_minkowski_interval`). |
| **3** | [`kernel/Analysis.lean`](./kernel/Analysis.lean) | 1,995 | 53 | Finite sums (`sumFirst`, `qSumFirst`), `fact`, `expSeries`/`qExp`/`dExp`; Cauchy continuum (`IsCauchy`, `CauchyEq`, `QCauchy`); continuity, `SeqTendsTo`, `LimAt`, `HasDerivAt`, `HasUniformDeriv`, constructive Riemann integral & FTC (`const_of_uniform_deriv_zero`); 1D polynomials (`evalPoly`, `derivPoly`, `limit_poly_eq_derivPoly`); and 3D multivariable polynomial quaternion fields & Hamilton's Nabla (**`∇² = -Δ`**, `div_curl_zero`, `curl_grad_zero`, `laplacian_scalar_eq_div_grad`). |
| **4** | [`kernel/Conservation.lean`](./kernel/Conservation.lean) | 374 | 13 | Symmetrically coupled $N$-spin dynamics (`SymCoupling`, `localField`, `spinVel`, `totalEnergy`), all three exact Noether conservation laws (self-energy, total spin, total energy), and continuous trajectory conservation (`QHasUniformDeriv`, `spin_traj_conserves_norm2`). |
| — | [`kernel/Kernel.lean`](./kernel/Kernel.lean) | 17 | 0 | Single-import umbrella re-exporting all 4 distilled core modules. |
| *5* | *`kernel/Force.lean`* *(Reserved)* | — | — | **Reserved next core module:** enters `kernel/` only when one clean dynamical law pays down multiple entries in the Technical Debt Ledger simultaneously. |

---

## FAQ Scoreboard (`tests/faq/` — 21 FAQs + `Congruence.lean` · 897 Audited Theorems)

> **Honest Scoreboard Disaggregation (across all 13 physics Python suites — 115 total checks):**
> `EMPIRICAL: 43 PASS / 36 FAIL` (real published experimental bounds & negative controls) · `KINEMATIC / EXTERNAL: 2 PASS / 0 FAIL` (de Broglie $\lambda = h/p$ pairings in `Slit.py`) · `ALGEBRAIC: 30 PASS / 4 FAIL` (exact `Fraction`/`Decimal` theorem verifications). Zero vacuous public theorems remain.

### Mathematics FAQs (`tests/faq/math/` — 7 FAQs · 285 Audited Theorems)

| FAQ | Lean Module | Cross-FAQ Imports | Audited Theorems | Primary Question Dissolved |
|---|---|---|---:|---|
| **[`Godel`](./tests/faq/math/Godel.md)** | [`tests/faq/math/Godel.lean`](./tests/faq/math/Godel.lean) | *(none)* | 9 | First-order arithmetic in `Kernel.Rules.RuleSystem` is sound, consistent, and exact-complete with the $\omega$-rule — and strictly incomplete without it. |
| **[`Halting`](./tests/faq/math/Halting.md)** | [`tests/faq/math/Halting.lean`](./tests/faq/math/Halting.lean) | *(none)* | 38 | Code-indexed `ProgramModel` (certified inhabited via `programModel_nonempty`) proves `no_computable_halting_decider`; discrete `Bool` snapping triggers Lawvere's contradiction and breaks continuity, while continuous truth + Brouwer bisection turns self-reference into $90^\circ$ orthogonality (`1/2`). |
| **[`E`](./tests/faq/math/E.md)** | [`tests/faq/math/E.lean`](./tests/faq/math/E.lean) | *(none)* | 20 | Proves convergence & commuting motion law of `qExp`/`expSeries`, unit-norm circle on $S^2$, `expSeries_pos_tail`, constructive `expSeries_one_in_open_2_3` ($2 < \text{expSeries } 1\, N < 3$ for all $N \ge 2$), log-unit uniqueness of $e$, and $e \notin \mathbb{Q}$ (`no_rat_valued_natural_exp`). |
| **[`Numbers`](./tests/faq/math/Numbers.md)** | [`tests/faq/math/Numbers.lean`](./tests/faq/math/Numbers.lean) | `FAQ.Math.E` | 46 | Flow snapshots, Frobenius ceiling ($\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$, redundant composition rule), non-collapsing octonion chains (`OctQ`), and sedenion zero-divisor collapse (`SedQ`). |
| **[`Infinity`](./tests/faq/math/Infinity.md)** | [`tests/faq/math/Infinity.lean`](./tests/faq/math/Infinity.lean) | `FAQ.Math.Halting` | 48 | Countable skeleton ($\aleph_0$) vs. dyadic zoom ($2^{\aleph_0}$), continuous collapse $\|C(\mathbb{R},\mathbb{R})\| = \|C(\mathbb{H},\mathbb{H})\| = 2^{\aleph_0}$, and stereographic circle horizon at `-1`. |
| **[`Limits`](./tests/faq/math/Limits.md)** | [`tests/faq/math/Limits.lean`](./tests/faq/math/Limits.lean) | `FAQ.Math.E`, `FAQ.Math.Infinity` | 28 | Microscope ($h \to 0$) $\leftrightarrow$ Telescope ($x \to \infty$) mirror duality, Lawvere's 4-line SDG `Bool`-snapping wall, and dual tangent flow `dExp_flow_velocity`. |
| **[`Calculus`](./tests/faq/math/Calculus.md)** | [`tests/faq/math/Calculus.lean`](./tests/faq/math/Calculus.lean) | `FAQ.Math.Halting`, `FAQ.Math.Numbers`, `FAQ.Math.Limits` | 96 | Static ops lift iff continuous; strict asymmetry proves `S_h`, `D`, `∫` live one level up; `S_h = exp(hD)`, `[D, X] = Id`, 2:1 `S³ → SO(3)` double cover, `SplitQuatQ ≅ ℍ × ℍ`, and `BiQuatQ` light-cone zero divisors. |

### Physics FAQs (`tests/faq/physics/` — 14 FAQs · 599 Audited Theorems)

| FAQ | Lean + Python Modules | Cross-FAQ Imports | Audited Theorems | Disaggregated Python Scoreboard | Primary Question Dissolved |
|---|---|---|---:|---|---|
| **[`Spin`](./tests/faq/physics/Spin.md)** | [`tests/faq/physics/Spin.lean`](./tests/faq/physics/Spin.lean) | *(none)* | 47 | *(pure formal PDE)* | Conservation laws freeze 2D (`2 - 2 = 0`) and force unique 3D spin torque (`3 - 2 = 1`); LLG dissipation split; resolves `N/FTN.lean`'s 4D mystery; discrete 1D spin chain $\to$ nonlinear **Landau–Lifshitz PDE** (`S'' × S`). |
| **[`Space`](./tests/faq/physics/Space.md)** | [`Space.lean`](./tests/faq/physics/Space.lean) · [`Space.py`](./tests/faq/physics/Space.py) | *(none)* | 54 | **Emp: 4P/4F · Alg: 2P/0F** | Flat 3D $SE(3)$ space + contracted rods & slowed clocks (`ClockFactor`) dissolves Michelson–Morley / Kennedy–Thorndike and is algebraically isomorphic to 3+1D Minkowski `BiQuatQ` spacetime. |
| **[`Spooky`](./tests/faq/physics/Spooky.md)** | [`Spooky.lean`](./tests/faq/physics/Spooky.lean) · [`Spooky.py`](./tests/faq/physics/Spooky.py) | `FAQ.Physics.Space` | 53 | **Emp: 1P/3F · Alg: 4P/0F** | Conservation-coupled opposite spins on flat `Space`'s global "now" beat Bell–CHSH (`14/5`, `82/29`), constructively approach Tsirelson's ceiling (`8 - ε < S² < 8` via Pell–Silver Pythagorean axes) with 4-line bound `S² ≤ 8`, and guarantee zero signaling & zero time-travel loops. |
| **[`Redshift`](./tests/faq/physics/Redshift.md)** | [`Redshift.lean`](./tests/faq/physics/Redshift.lean) · [`Redshift.py`](./tests/faq/physics/Redshift.py) | `FAQ.Physics.Space` | 47 | **Emp: 4P/3F · Alg: 3P/0F** | Matter moving apart in flat 3D `Space` refutes naive tired light (DES 2024, Blondin 2008, Lubin & Sandage 2001 Tolman `10.2σ`) while matching SN time dilation `1 + z`, unbounded subluminal chaining (`JWST`/`CMB` $< c$), Planck blackbody, Tolman $(1+z)^{-4}$, and Milne–McCrea $\iff$ Friedmann. |
| **[`Slit`](./tests/faq/physics/Slit.md)** | [`Slit.lean`](./tests/faq/physics/Slit.lean) · [`Slit.py`](./tests/faq/physics/Slit.py) | `FAQ.Physics.Space`, `FAQ.Physics.Spooky` | 58 | **Emp: 1P/2F · Kin: 2P/0F · Alg: 3P/0F** | Continuous quaternion spin-flow superposition + quadratic energy readout + 4D orthogonality dissolves wave–particle duality, derives Englert's `V² + D² = 1` in 3 lines from `Kernel.Algebra.qNorm2_qCross` (Dürr et al. *PRL* 81, 5705), and proves zero-retrocausal quantum erasure. |
| **[`Gravity`](./tests/faq/physics/Gravity.md)** | [`Gravity.lean`](./tests/faq/physics/Gravity.lean) · [`Gravity.py`](./tests/faq/physics/Gravity.py) | `FAQ.Math.E`, `FAQ.Physics.Space` | 63 | **Emp: 7P/4F · Alg: 1P/0F** | Flat-space Papapetrou–Yilmaz exponential `e^{-u}` clock / `n(r)=e^{+2u}` optical index + von Laue `1×`/`2×` + Darwin spin-motion matches weak-field/PPN (`β=γ=1`)/GPS/LAGEOS–LARES (`12.0σ` against `0.75×`)/EHT M87* & Sgr A*, predicts a falsifiable horizonless `2e` shadow (`+4.63%` for ngEHT), and proves time-reversible forces cannot decay Hulse–Taylor (`631.2σ` intrinsic). |
| **[`Angle`](./tests/faq/physics/Angle.md)** | [`Angle.lean`](./tests/faq/physics/Angle.lean) · [`Angle.py`](./tests/faq/physics/Angle.py) | `FAQ.Physics.Gravity` | 65 | **Emp: 2P/3F · Alg: 4P/0F** | Exact sphere solid angle `(1 - c)/2` derives far-field `s²/4` with exact **positive** remainder `+s⁴/(4(1+c)²)` (`+R⁴/(16 r⁴)` leading) & exact finite `1/2` at contact `r = R`; falsifies 2D planar `1/r` (Kepler 3rd Law) & opaque shadowing (MICROSCOPE 2022 EP, LLR/eclipse); verifies Eöt-Wash (`56 μm`, Kapner 2007); ONE reflection sandwich `n s n` unifies Spin-Dipole (trace `0`, NMR `54.7356°`) AND `Gravity.darwinKernel` (trace `4`). |
| **[`Waves`](./tests/faq/physics/Waves.md)** | [`Waves.lean`](./tests/faq/physics/Waves.lean) · [`Waves.py`](./tests/faq/physics/Waves.py) | `FAQ.Physics.Space`, `FAQ.Physics.Gravity` | 67 | **Emp: 3P/2F · Alg: 2P/1F** | Falsifies single-species `ω = J k²` (GRB 090510), instantaneous gravity (GW170817) & uncontracted moving spheres; ONE equation `(∂_t + I c ∇)(A + I B) = 0` derives all 4 Maxwell equations, `(∂_t² - c² Δ) = 0`, 2 transverse modes, Poynting continuity + von Laue `4×` Peters–Mathews `1/45` decay (Hulse–Taylor `1.07σ`), **Heaviside `L_par = r · L` contraction**, unique 3D `Δ(1/r) = 0`, and Spin-2 zero dipole radiation. |
| **[`C`](./tests/faq/physics/C.md)** | [`C.lean`](./tests/faq/physics/C.lean) · [`C.py`](./tests/faq/physics/C.py) | `FAQ.Physics.Space`, `FAQ.Physics.Redshift`, `FAQ.Physics.Gravity` | 33 | **Emp: 4P/1F · Alg: 1P/3F** | Pure 3D orthogonality forces `v_drift² + v_loop² = c² ⇒ v_drift² ≤ c²` & photon limit `v_loop = 0` (LHC 6.8 TeV); falsifies in-plane drift, molasses drag, `1/R³` dilution (Oklo/NIST) & Seeliger divergence; Mach–Sciama–Friedmann locks `2π G ρ R_H² = (3/4) c²` across all epochs (`ċ/c = 0`), recovers Sciama `F = -ma`, unit-invariant `u = Φ_local/Φ_univ`, and `SO(3)` isotropy (Hughes–Drever `< 10⁻²³`). |
| **[`Mass`](./tests/faq/physics/Mass.md)** | [`Mass.lean`](./tests/faq/physics/Mass.lean) · [`Mass.py`](./tests/faq/physics/Mass.py) | `FAQ.Physics.Space`, `FAQ.Physics.Redshift`, `FAQ.Physics.Gravity`, `FAQ.Physics.C` | 27 | **Emp: 4P/4F · Alg: 2P/0F** | Trapping two `m=0` opposite photons creates positive rest mass `(2 c k)² > 0` (`2 E₁ E₂ (1 - cos θ)`, PDG `π⁰ → 2γ` `0.00σ`, refuting additive mass on proton `99.04%` & `⁴He` `28.296 MeV`); Doppler boost derives `E = γ M c²`, `P = γ M v` (`m_i = E/c²`), exact kinetic `M v²/(r(1+r))` (Bertozzi 1964, LHC `6.8 TeV`), and von Laue `m_g = m_i` (`η = 0`, MICROSCOPE 2022 `0.55σ`). |
| **[`Antimatter`](./tests/faq/physics/Antimatter.md)** | [`Antimatter.lean`](./tests/faq/physics/Antimatter.lean) · [`Antimatter.py`](./tests/faq/physics/Antimatter.py) | `FAQ.Physics.Mass` | 21 | **Emp: 3P/2F · Alg: 2P/0F** | Quaternion involution `qConj` (`C² = id`) forces Self-Conjugate / Majorana / Dirac dichotomy & zero-charge self-conjugacy (`C x = x → Q x = 0`, PDG `γ, Z⁰, H⁰, π⁰` 4/4; Anderson 1933); proves CPT `m(p̄) = m(p)` (CERN BASE 2022 `16 ppt` / `1.00σ`), forbids vacuum `1γ`, and uniquely locks `e⁻ + e⁺ → 2γ` to back-to-back `510.99895069 keV` (INTEGRAL SPI `0.82σ`). |
| **[`SpinHalf`](./tests/faq/physics/SpinHalf.md)** | [`SpinHalf.lean`](./tests/faq/physics/SpinHalf.lean) · [`SpinHalf.py`](./tests/faq/physics/SpinHalf.py) | *(none)* | 22 | **Emp: 3P/2F · Alg: 2P/0F** | Exact `SU(2) → SO(3)` 2:1 double cover in `QuatQ` (`±u` same rotation, exact `SO(3)` cross preservation, kernel `{±1}`); rational `360° → -1` / `720° → +1` witnesses (`n²=-1, t³=-1`; Rauch 1975 `1.11σ`, Werner 1975 `0.20σ`, refuting Spin-1 `93.6σ`); Pauli exclusion `ψ(a, a) = 0`, Slater determinants, and `2 n²` noble-gas shells (`He..Rn` 6/6). |
| **[`ColorCharge`](./tests/faq/physics/ColorCharge.md)** | [`ColorCharge.lean`](./tests/faq/physics/ColorCharge.lean) · [`ColorCharge.py`](./tests/faq/physics/ColorCharge.py) | `FAQ.Physics.SpinHalf`, `FAQ.Physics.Antimatter` | 25 | **Emp: 4P/3F · Alg: 2P/0F** | `twist120` cycles 3 color axes `i→j→k→i` fixing unique colorless baryon line `i+j+k`, has exact order 6 (`t^n = 1 ↔ 6 ∣ n`), & splits `ℤ/6ℤ ≅ ℤ/2ℤ × ℤ/3ℤ`; 3 binary slots (`Fin 8`) give `1+3+3+1 = 8`, `Q = n/3`, integer hadrons, and exact Jordan–Wigner `CAR`; generation anomaly `∑ Q_f = 0 ↔ N_c = 3` matches PDG `R` (`1.00σ`), `W` (`0.23σ`), & PrimEx-II `π⁰→γγ` (`0.59σ`) while falsifying `N_c = 1` (`52.1σ`, `98.3σ`, `57.8σ`). |
| **[`DarkMatter`](./tests/faq/physics/DarkMatter.md)** | [`DarkMatter.lean`](./tests/faq/physics/DarkMatter.lean) · [`DarkMatter.py`](./tests/faq/physics/DarkMatter.py) | `FAQ.Physics.ColorCharge`, `FAQ.Physics.SpinHalf`, `FAQ.Physics.Antimatter` | 17 | **Emp: 3P/3F · Alg: 2P/0F** | Symmetric quadratic reinforcement `q = 2` (`r^{2^n} ≥ 1 + 2^n(r-1)`) breaks chiral symmetry from ANY bias (`101/100 → >99.99%` in 10 steps, exact CPT `L↔R` mirror, vs `q=1` frozen); proves **`ν_R = (0, R)` is the UNIQUE pure-gravity singlet (`1 of 16`)**, giving exact `N_ν = 3` (PDG24 `0.50σ`, refuting `N_ν=4` `123.9σ`–`135.6σ`), Bullet-Cluster offset `0.843 d` (refuting baryons-only `8σ`), & Tremaine–Gunn `m^4 ≥ C_TG > 0` while honestly falsifying Dodelson–Widrow mixed `ν_R` (NuSTAR 2024 + Zelko 2022 `m_DW > 92 keV`). |
| **[`Congruence`](./tests/faq/Congruence.lean)** | [`tests/faq/Congruence.lean`](./tests/faq/Congruence.lean) | **ALL 21 FAQs** | 13 | *(compile-time audit)* | Jointly imports `Kernel` + all 21 FAQs simultaneously with zero type clashes, zero namespace collisions, and 13 audited cross-domain narrowing theorems witnessing every claimed conjunct. |

**Total audited `#print axioms` theorems verified by `./scripts/verify.sh`:** **1,029** (`132 kernel` + `285 math FAQs` + `599 physics FAQs` + `13 congruence`), all depending strictly on Lean 4.34.1 standard core axioms (`propext`, `Classical.choice`, `Quot.sound`, or no axioms).

---

## Honest Congruence, Narrowing & Gap Report

1. **Kernel Compression (Before vs. After):**
   - **Before distillation:** `kernel/` held **14,397 lines** (454 audited theorems) across 8 long essay files.
   - **After distillation:** `kernel/` holds **4,426 lines** (132 audited theorems) across 4 minimal interlocking modules (`Rules`, `Algebra`, `Analysis`, `Conservation`) + 17-line `Kernel.lean` — a **69.3% reduction (3.25× smaller)**, with **zero paradox essays** and **zero physics postulates**.
   - All 21 essays live cleanly in `tests/faq/math/` (9,775 lines · 285 theorems) and `tests/faq/physics/` (13,680 lines · 599 theorems, spanning kinematics, spin geometry, 3+1D wave dynamics, cosmic speed/inertia, trapped-energy rest mass, CPT antiparticle involution, `SU(2) → SO(3)` spinors, 3-color triality & `Q = n/3` slots, and spontaneous chiral domination + sterile `ν_R` dark matter).
2. **Did Everything Compile Congruently? Yes — with 1 real historical friction point exposed:**
   - [`tests/faq/Congruence.lean`](./tests/faq/Congruence.lean) imports `Kernel` and all 21 FAQs simultaneously and compiles with **0 errors, 0 warnings, 0 `sorry`, and 0 custom axioms**.
   - **The 1 friction point found:** `FAQ.Math.E.expLaw_pos` (for `IsExpLaw (f : Rat → Rat)`) vs. `FAQ.Physics.Gravity.expLaw_pos` (for `ExpLaw (F : OrderedField R) (expFn : R → R)`). That name collision happened because `E.no_rat_valued_natural_exp` proved no `Rat → Rat` natural exponential exists, forcing `Gravity` to generalize `ExpLaw` over an abstract `OrderedField` (and constructively over `Kernel.Analysis.expSeries`). Both coexist cleanly in their respective namespaces.
3. **Where FAQs Actively Narrowed Each Other Down:**
   - **`Kernel.Algebra.qNorm2_qCross` (Lagrange identity)** simultaneously forces `Spin` (`3 - 2 = 1`), `Spooky` (Tsirelson `S² ≤ 8`), `Slit` (Englert `V² + D² = 1`), and `Gravity` (Runge–Lenz `0` precession).
   - **`FAQ.Physics.Space.ClockFactor`** couples `Space` (Michelson–Morley + `BiQuatQ` Minkowski interval), `Spooky` (global-"now" acyclicity), `Redshift` (unbounded subluminal `JWST`/`CMB` chaining), `Gravity` (GPS & weak-field clocks), `Waves` (Heaviside contraction `r² ∂_x² + ∂_y² + ∂_z² = 0`), `C` (realizing `r · c` as orthogonal 3D loop speed), and `Mass` (boosting trapped photons into `E = γ M c²`, `P = γ M v`).
   - **Discrete `Bool`-snapping wall** (`Halting.threshold_not_uniformlyContinuous`, `Limits.sdg_forbids_bool_snap`, `Calculus.halting_threshold_lift_breaks_unifContinuous`) collides directly with `Spooky`'s local `Bool` Bell bound (`|S| ≤ 2`) and `Slit`'s continuous-to-discrete detector click readout (Debt 2).
   - **`FAQ.Math.E`'s `expSeries > 0` & `no_rat_valued_natural_exp`** forces `Gravity` onto constructive `expSeries` and forces a falsifiable horizonless `+4.63%` wider `2e` photon-capture shadow (`(2·expSeries 1 N)² > 27` for `N ≥ 3`).
   - **`FAQ.Physics.Angle`'s pure quaternion reflection sandwich `qReflect n a = n a n`** directly unifies Spin-Dipole (`(1/2,-3/2)`, octahedral trace `0`) and **`FAQ.Physics.Gravity.darwinKernel`** (`(3/2,-1/2)`, octahedral trace `4`), paying down Debt 3's ad-hoc Darwin tensor!
   - **`FAQ.Physics.Waves`'s biquaternion operator `(∂_t + I c ∇)(A + I B) = 0`** simultaneously pays down **`Space`'s Heaviside rod contraction** AND breaks **`Gravity`'s Hulse–Taylor wall** via Poynting radiation + von Laue `2² = 4×` Peters–Mathews `1/45` quadrupole decay!
   - **`FAQ.Physics.C`'s 3D orthogonality & Mach–Sciama–Friedmann lock (`2π G ρ R_H² = (3/4) c²`)** unites `Space.ClockFactor`, `Redshift`'s zero-energy Friedmann shell, and `Gravity`'s unit-invariant dimensionless `u = Φ_local / Φ_univ`!
   - **`FAQ.Physics.Mass`'s trapped-photon box (`mass_box_unifies_space_redshift_gravity_c`)** unites `Space.ClockFactor`, `Redshift.dopplerFactor` (`E = γ M c²`, `P = γ M v`, `m_i = E/c²`), `C`'s orthogonal loop speed (`c / v_loop`), and `Gravity.von_laue_bound_clock` (`m_g = m_i`, `η = 0`)!
   - **`FAQ.Physics.Antimatter`'s quaternion involution (`antimatter_cpt_unifies_kernel_and_mass`)** unites `Kernel.Algebra.qConj` (`BiQuatQ` CPT mass equality & zero-charge self-conjugacy) with `Mass`'s `invMassSq` (`1γ` impossibility & exact back-to-back `e⁻ + e⁺ → 2γ` balance)!
   - **`FAQ.Physics.SpinHalf`'s `SU(2) → SO(3)` double cover (`spinhalf_double_cover_unifies_calculus_c_and_antimatter`)** certifies the exact `{±1}` kernel shared with `FAQ.Math.Calculus`, right-handed `SO(3)` isotropy shared with `FAQ.Physics.C`, norm-preserving conjugation on `twist120` shared with `FAQ.Physics.Antimatter`, and algebraic Pauli exclusion!
   - **`FAQ.Physics.ColorCharge`'s 3-axis color triality (`colorcharge_triality_unifies_spinhalf_and_antimatter`)** lifts `SpinHalf.twist120` into exact order-6 `ℤ/6ℤ ≅ ℤ/2ℤ × ℤ/3ℤ` color triality fixing `diagAxis = i+j+k`, lifts `Antimatter.qConj` / `IsChargeInvolution` into meson neutrality & 16-slot particle/antiparticle pairing, proves 8D Jordan–Wigner `CAR`, and uniquely locks `∑ Q_f = 0 ↔ N_c = 3`!
   - **`FAQ.Physics.DarkMatter`'s spontaneous chiral domination (`darkmatter_unifies_colorcharge_spinhalf_and_antimatter`)** pairs `q = 2` doubly-exponential chiral symmetry breaking with `ColorCharge`'s `Fin 8` slots to prove `ν_R` is the unique `1-of-16` pure-gravity singlet (`N_ν = 3`), links `Q(ν_R) = 0` to `Antimatter`'s zero-charge self-conjugacy, and ties `SpinHalf` Pauli exclusion to Tremaine–Gunn's positive phase-space floor `m^4 ≥ C_TG > 0`!
4. **Remaining Cross-FAQ Couplings (Honest Accounting):**
   - *Pure `Kernel`-only (6):* `Godel`, `Halting`, `E`, `Spin`, `Space`, `SpinHalf`.
   - *Cross-FAQ imports remaining (15):* `Numbers ← E`; `Infinity ← Halting`; `Limits ← E, Infinity`; `Calculus ← Halting, Numbers, Limits`; `Spooky ← Space`; `Redshift ← Space`; `Slit ← Space, Spooky`; `Gravity ← E, Space`; `Angle ← Gravity`; `Waves ← Space, Gravity`; `C ← Space, Redshift, Gravity`; `Mass ← Space, Redshift, Gravity, C`; `Antimatter ← Mass`; `ColorCharge ← SpinHalf, Antimatter`; `DarkMatter ← ColorCharge, SpinHalf, Antimatter`.
   - With all 21 queued FAQs proved on top of the distilled `Kernel`, the core finite-speed-$c$ wave + reflection-sandwich + orthogonal-ceiling + trapped-energy mass + CPT involution + `SU(2)` spinor + 3-color triality + chiral `ν_R` singlet engine is now verified and ready to graduate into `kernel/Force.lean`!

---

## Technical Debt Ledger

We track every local postulate not yet derived from `kernel/` openly so nothing is swept under the rug:

1. **Debt 1 — Ready to graduate into `kernel/Force.lean` (`(∂_t + I c ∇)` + Heaviside contraction + 3D `Δ(1/r) = 0` + orthogonal ceiling):**
   - `Waves` derives Maxwell, `(∂_t² - c² Δ) = 0`, Poynting radiation, von Laue `4×` Peters–Mathews `1/45` decay, Heaviside `L_par = r · L` contraction, and unique 3D `Δ(1/r) = 0`, while `C` proves the orthogonal ceiling `v_drift² + v_loop² = c²` directly on `Kernel`; next step is promoting this engine into `kernel/Force.lean` to eliminate the `← FAQ.Physics.Space` couplings.
2. **Debt 2 — Microscopic continuous-to-discrete click lockup:**
   - Shared measurement-localization seam in `Spooky` and `Slit` (how one detector atom locks into a discrete click out of a continuous spin-flow field).
3. **Debt 3 — Microscopic `e^{-u}` clock loading / `3/4 → 1` horizon weighting / Dark Energy `Λ`:**
   - `Angle` unifies Spin-Dipole & `Gravity`'s Darwin kernel via `n a n`, `Waves` establishes Spin-2 universal attraction & zero dipole radiation, and `C` locks `Φ_univ = (3/4) c²` via Friedmann; remaining pieces are microscopic `e^{-u}` loading of `c(r)`, full light-cone horizon weighting (`3/4 → 1`), and `L = Λ c²/3`.
4. **Debt 4 — Matter spectrum & nonlinear PDEs:**
   - Standard Model fermion/boson spectrum, nuclear binding, strong-field GR mergers, and global nonlinear PDE / analytic number theory problems in `tests/open/`.

---

## Open Benchmarks (`tests/open/`)

Benchmarks we have **not** passed yet:

* **Mathematics ([`tests/open/math/`](./tests/open/math)):** [`bsd`](./tests/open/math/bsd), [`collatz`](./tests/open/math/collatz), [`goldbach`](./tests/open/math/goldbach), [`hodge`](./tests/open/math/hodge), [`navier-stokes`](./tests/open/math/navier-stokes), [`p-vs-np`](./tests/open/math/p-vs-np), [`poincare`](./tests/open/math/poincare), [`riemann`](./tests/open/math/riemann), [`twin-primes`](./tests/open/math/twin-primes).
* **Physics ([`tests/open/physics/`](./tests/open/physics)):** [`cosmology`](./tests/open/physics/cosmology), [`general-relativity`](./tests/open/physics/general-relativity), [`standard-model`](./tests/open/physics/standard-model).
