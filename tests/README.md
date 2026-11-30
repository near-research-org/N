# `tests/` — FAQ Stress-Tests, Congruence Audit & Open Benchmarks

`tests/` holds every downstream mathematical and physical stress-test built on top of the distilled core foundation in [`kernel/`](../kernel/README.md), organized cleanly into three parts:

1. **[`tests/faq/math/`](./faq/math/)** — **7 Pure-Mathematics FAQs** (`.lean + .md`, `FAQ.Math.*`, **9,775 lines · 285 audited theorems**).
2. **[`tests/faq/physics/`](./faq/physics/)** — **9 Physics FAQs** (including **`Spin`** moved here from math! `.lean + .md`, plus `.py` scoreboards for `Space`, `Spooky`, `Redshift`, `Slit`, `Gravity`, `Angle`, `Waves`, `C`; `FAQ.Physics.*`, **10,432 lines · 487 audited theorems**; disaggregated Python totals: **`EMPIRICAL: 26 PASS / 22 FAIL`** · **`KINEMATIC / EXTERNAL: 2 PASS / 0 FAIL`** · **`ALGEBRAIC: 20 PASS / 4 FAIL`**).
3. **[`tests/faq/Congruence.lean`](./faq/Congruence.lean)** — **Compile-Time Congruence Audit** (`FAQ.Congruence`, **393 lines · 8 audited cross-domain theorems**): imports `Kernel` and **ALL 16 FAQs simultaneously** to certify zero type clashes, zero namespace collisions, zero contradictory axioms, and every claimed cross-domain conjunct.
4. **[`tests/open/`](./open/)** — **Open Benchmarks (Not Passed Yet):** Millennium Prize / analytic number theory problems (`tests/open/math/`) and full Cosmology, General Relativity strong-field/GWs, and Standard Model targets (`tests/open/physics/`).

---

## Proof-First MDL Discipline

* **Zero paradox essays inside `kernel/`:** Every "weird question" essay lives here in `tests/faq/` and imports `Kernel` cleanly without duplicating shared definitions.
* **Zero single-test hacks in `kernel/`:** Any physical postulate not yet derived from `Kernel` stays explicitly stated inside `tests/faq/physics/<Test>.lean` (proved strictly independent via `Kernel.Rules.Independent`) and is tracked honestly in the **Technical Debt Ledger** below.
* **Zero hidden cross-FAQ coupling:** Where one FAQ genuinely depends on a theorem from another FAQ (e.g., `Gravity` importing `FAQ.Math.E`'s `expSeries > 0` and `FAQ.Physics.Space`'s `ClockFactor`, `Angle` unifying `FAQ.Physics.Gravity.darwinKernel`, `Waves` deriving Heaviside contraction and Poynting radiation for `Space` & `Gravity`, or `C` unifying `Space`, `Redshift`, and `Gravity` via orthogonality & Mach–Sciama), we do NOT duplicate proofs — we keep the import explicit and audit every cross-FAQ edge below so you can see exactly where FAQs narrow each other down.
* **Zero vacuous public theorems & honest scoreboard separation:** Every public theorem across `tests/faq/` is non-vacuous (`Halting`'s code-indexed `ProgramModel` is certified inhabited via `programModel_nonempty`; `Spooky` proves constructive Pell–Silver rational approach to Tsirelson's `S² = 8`; `E` proves constructive `2 < expSeries 1 N < 3` directly on `Kernel.Analysis.expSeries`), and every physics `.py` scoreboard explicitly tags every row `[EMPIRICAL]`, `[KINEMATIC / EXTERNAL]`, or `[ALGEBRAIC]` so algebraic checks never pad experimental counts.

---

## Complete 16-FAQ Scoreboard (772 FAQ Audited Theorems + 8 Congruence = 780)

> **Grand Python Scoreboard Totals (8 suites · 74 checks):** `EMPIRICAL: 26 PASS / 22 FAIL | KINEMATIC / EXTERNAL: 2 PASS / 0 FAIL | ALGEBRAIC: 20 PASS / 4 FAIL`

### Mathematics FAQs (`tests/faq/math/` — 7 FAQs · 285 Audited Theorems)

| FAQ | Files | Cross-FAQ Imports | Lines | Audited Theorems | Core Question Dissolved |
|---|---|---|---:|---:|---|
| **Godel** | [`Godel.lean`](./faq/math/Godel.lean) · [`Godel.md`](./faq/math/Godel.md) | *(none — `Kernel` only)* | 718 | 9 | First-order arithmetic (`paOmega`) in `Kernel.Rules.RuleSystem` is sound, consistent, and exact-complete with the $\omega$-rule — and strictly incomplete without it (`Independent`). |
| **Halting** | [`Halting.lean`](./faq/math/Halting.lean) · [`Halting.md`](./faq/math/Halting.md) | *(none — `Kernel` only)* | 1,287 | 38 | Code-indexed `ProgramModel` (certified non-vacuous via concrete 2-state witness `programModel_nonempty`) proves `no_computable_halting_decider`; Lawvere's fixed-point wall (`Bool` snapping causes Cantor/Tarski and breaks `UniformlyContinuous`); continuous truth + constructive Brouwer bisection turns self-reference into exact $90^\circ$ orthogonality (`1/2`). |
| **E** | [`E.lean`](./faq/math/E.lean) · [`E.md`](./faq/math/E.md) | *(none — `Kernel` only)* | 2,080 | 20 | Proves Cauchy convergence of `expSeries`/`qExp`, commuting motion law `qExp(A+B) = qExp(A)·qExp(B)`, unit-norm circle on $S^2$, `expSeries_pos_tail`, constructive `expSeries_one_in_open_2_3` ($2 < \text{expSeries } 1\, N < 3$ for all $N \ge 2$), log-unit uniqueness of $e$, and `no_rat_valued_natural_exp` ($e \notin \mathbb{Q}$). |
| **Numbers** | [`Numbers.lean`](./faq/math/Numbers.lean) · [`Numbers.md`](./faq/math/Numbers.md) | `FAQ.Math.E` | 1,460 | 46 | Flow snapshots (`qFlowSnap`), Frobenius ceiling ($\mathbb{R} \subset \mathbb{C} \subset \mathbb{H}$, redundant composition rule), non-collapsing octonion chains (`OctQ`, `oct_not_assoc`), and sedenion zero-divisor collapse (`SedQ`). |
| **Infinity** | [`Infinity.lean`](./faq/math/Infinity.lean) · [`Infinity.md`](./faq/math/Infinity.md) | `FAQ.Math.Halting` | 1,679 | 48 | Countable skeleton $\aleph_0$ ($\mathbb{Z}, \mathbb{Q}, \text{QuatQ}, \text{List }\mathbb{Z}$), endless dyadic zoom $2^{\aleph_0}$ (`zoomPath_uncountable`), continuous collapse $\|C(\mathbb{R},\mathbb{R})\| = \|C(\mathbb{H},\mathbb{H})\| = 2^{\aleph_0}$, and stereographic circle horizon at `-1`. |
| **Limits** | [`Limits.lean`](./faq/math/Limits.lean) · [`Limits.md`](./faq/math/Limits.md) | `FAQ.Math.E`, `FAQ.Math.Infinity` | 618 | 28 | Exact Microscope ($h \to 0$) $\leftrightarrow$ Telescope ($x \to \infty$) mirror duality (`microscope_telescope_duality`), Lawvere's 4-line SDG `Bool`-snapping wall (`sdg_forbids_bool_snap`), and dual tangent flow `dExp_flow_velocity`. |
| **Calculus** | [`Calculus.lean`](./faq/math/Calculus.lean) · [`Calculus.md`](./faq/math/Calculus.md) | `FAQ.Math.Halting`, `FAQ.Math.Numbers`, `FAQ.Math.Limits` | 1,933 | 96 | Static-op lifting iff continuous (`halting_threshold_lift_breaks_unifContinuous`); strict asymmetry proving `S_h`, `D`, `∫` live one level up; `S_h = exp(hD)`, `[D, X] = Id`, `S³ → SO(3)` double-cover kernel, `SplitQuatQ ≅ ℍ × ℍ`, and `BiQuatQ` light-cone zero divisors. |

### Physics FAQs (`tests/faq/physics/` — 9 FAQs · 487 Audited Theorems)

| FAQ | Files | Cross-FAQ Imports | Lines | Audited Theorems | Disaggregated Python Scoreboard | Explicit Local Postulate (Debt) | Core Proved Results & Verdict |
|---|---|---|---:|---:|---|---|---|
| **Spin** | [`Spin.lean`](./faq/physics/Spin.lean) · [`Spin.md`](./faq/physics/Spin.md) | *(none — `Kernel` only)* | 1,136 | 47 | *(pure formal PDE/spin dynamics)* | Symmetric $N$-spin Heisenberg/LLG coupling | 2D freezing (`2 - 2 = 0`) vs. unique 3D conservation-forced spin torque (`3 - 2 = 1`, `conservation_forces_spin_torque_unique`); LLG dissipation split (`dE/dt = -α ∑ ‖H_i × s_i‖²`); resolves `N/FTN.lean`'s 4D mystery (`r = 1` vs `r = i` at `N=2` vs `N=3`); discrete 1D spin chain $\to$ nonlinear **Landau–Lifshitz PDE** (`S'' × S`). |
| **Space** | [`Space.lean`](./faq/physics/Space.lean) · [`Space.py`](./faq/physics/Space.py) · [`Space.md`](./faq/physics/Space.md) | *(none — `Kernel` only)* | 931 | 54 | **Emp: 4P/4F · Alg: 2P/0F** | `ClockFactor c v r` ($r^2 + (v/c)^2 = 1$) + Heaviside contraction $L_{\parallel} = r L$ (**Debt 1**) | Flat 3D $SE(3)$ Euclidean space (`rigidAct`, `law_of_cosines_3d`); honest disproofs of rigid rods & undilated clocks; exact flat-space resolution & Lorentz–Bell isomorphism to 3+1D Minkowski `BiQuatQ` spacetime (`flat_space_preserves_biQuat_interval`, `flat_space_lorentz_comp`, `ives_stilwell_exact`, `dilated_lifetime_exact`). |
| **Spooky** | [`Spooky.lean`](./faq/physics/Spooky.lean) · [`Spooky.py`](./faq/physics/Spooky.py) · [`Spooky.md`](./faq/physics/Spooky.md) | `FAQ.Physics.Space` | 1,041 | 53 | **Emp: 1P/3F · Alg: 4P/0F** | Postulated singlet/Born probabilities `pPP..pMM` + discrete detector click lockup (**Debt 2**) | Local pre-snapped `Bool`/`±1` Bell–CHSH wall (`\|S\| ≤ 2`, `local_bool_hv_bound`); conservation-coupled opposite spins (`E(a,b) = -a·b`); rational Bell violations (`14/5`, `82/29`), constructive Pell–Silver rational approach to `S² = 8` (`spooky_tsirelson_rat_approach`), & 4-line Tsirelson ceiling (`S² ≤ 8`); exact no-signaling & zero time-travel loops on flat `Space` global "now" (Aspect, Grangier & Roger 1982 *PRL* 49, 91; Hensen 2015; Storz 2023). |
| **Redshift** | [`Redshift.lean`](./faq/physics/Redshift.lean) · [`Redshift.py`](./faq/physics/Redshift.py) · [`Redshift.md`](./faq/physics/Redshift.md) | `FAQ.Physics.Space` | 1,121 | 47 | **Emp: 4P/3F · Alg: 3P/0F** | `ClockFactor c v r` (**Debt 1**) + external cosmic constant $L = \Lambda c^2/3$ (**Debt 3**) | Refutes naive static tired light (DES 2024 `200.6σ`, Blondin 2008 `9.7σ`, Lubin & Sandage 2001 Tolman `10.2σ`); exact flat-space Doppler = SN time dilation `1 + z`; unbounded subluminal chaining (`JWST` $z=15$, `CMB` $z=2047$ strictly $< c$); Planck blackbody & Tolman $(1+z)^{-4}$; Milne–McCrea $\iff$ Friedmann energy conservation (honestly noting pure $q_0 = 0$ Milne fails Pantheon+ $d_L(z)$ & Planck CMB $\ell_1 \approx 220$). |
| **Slit** | [`Slit.lean`](./faq/physics/Slit.lean) · [`Slit.py`](./faq/physics/Slit.py) · [`Slit.md`](./faq/physics/Slit.md) | `FAQ.Physics.Space`, `FAQ.Physics.Spooky` | 995 | 58 | **Emp: 1P/2F · Kin: 2P/0F · Alg: 3P/0F** | Continuous spin-flow superposition + quadratic readout + algebraic `distSqTag` + discrete click lockup (**Debt 2**) | Refutes classical marble sum; exact spin-flow interference; which-way destruction = 4D orthogonality (zero conscious observer); Englert duality `V² + D² = 1` in 3 lines from `Kernel.Algebra.qNorm2_qCross` (Dürr, Nonn & Rempe 1998 *PRL* 81, 5705 `V_max = 0.68 ± 0.01`); arbitrary-basis zero-retrocausal quantum eraser (Tonomura 1989, Bach 2013, Arndt 1999 $C_{60}$, Walborn 2002). |
| **Gravity** | [`Gravity.lean`](./faq/physics/Gravity.lean) · [`Gravity.py`](./faq/physics/Gravity.py) · [`Gravity.md`](./faq/physics/Gravity.md) | `FAQ.Math.E`, `FAQ.Physics.Space` | 1,486 | 63 | **Emp: 7P/4F · Alg: 1P/0F** | Flat-space Papapetrou–Yilmaz `e^{-u}` clock / `n(r) = e^{+2u}` optical index + postulated Darwin spin-motion coupling (**Debt 1** + **Debt 3**) | Even-sky cancellation & Noether conservation + Newton wall; von Laue `1×`/`2×` coupling; exact Schwarzschild PPN match (`β = γ = 1`) through $O(u^2)$ with `+(1/6)u³` divergence & horizonless `2e` shadow (`+4.63%` for ngEHT; EHT M87* `0.46σ` & Sgr A* `1.40σ`); Darwin frame-dragging (`3/4 + 1/4 = 1`, rejected `12.0σ` at `0.75×` by Ciufolini 2019 LAGEOS/LARES); proves time-reversible forces cannot decay Hulse–Taylor orbits (Weisberg & Huang 2016 intrinsic `-2.3985 ± 0.0038 × 10⁻¹² s/s`, `631.2σ`). |
| **Angle** | [`Angle.lean`](./faq/physics/Angle.lean) · [`Angle.py`](./faq/physics/Angle.py) · [`Angle.md`](./faq/physics/Angle.md) | `FAQ.Physics.Gravity` | 1,105 | 65 | **Emp: 2P/3F · Alg: 4P/0F** | Transparent elementary-spin superposition (pays down **Debt 3** Darwin sandwich structure!) | Exact 3D sphere solid angle `(1 - c)/2` derives far-field `s²/4 = R²/(4 r²)` with exact **positive** remainder `+s⁴/(4(1+c)²)` (`+R⁴/(16 r⁴)` leading) & exact finite `1/2` at contact `r = R`; falsifies 2D planar `1/r` (Kepler 3rd Law) and opaque area / Le Sage shadowing (MICROSCOPE 2022 EP, Eckhardt 1990 / Murphy 2007 LLR); checks Eöt-Wash (`56 μm`, Kapner 2007 *PRL* 98, 021101); ONE pure quaternion reflection sandwich `n s n` unifies Spin-Dipole (`(1/2,-3/2)`, trace `0`, NMR magic angle `54.7356°`) AND Gravity's `darwinKernel` (`(3/2,-1/2)`, trace `4`); short-range harmonic turn-on (`ε⁶ < ε⁵ < ε³ < ε² → 1`). |
| **Waves** | [`Waves.lean`](./faq/physics/Waves.lean) · [`Waves.py`](./faq/physics/Waves.py) · [`Waves.md`](./faq/physics/Waves.md) | `FAQ.Physics.Space`, `FAQ.Physics.Gravity` | 1,929 | 67 | **Emp: 3P/2F · Alg: 2P/1F** | Paired-spin `BiQuatQ` operator `(∂_t + I c ∇)(A + I B) = 0` (**pays down Debt 1** — ready for `kernel/Force.lean`!) | Falsifies single-species `ω = J k²` dispersion (GRB 090510), instantaneous gravity (GW170817), & uncontracted moving fields (`36%` PDE residual); proves `(∂_t + I c ∇)(A + I B) = 0 ⟺` all 4 Maxwell equations `⇒ (∂_t² - c² Δ) = 0`, 2 transverse modes, exact Poynting continuity + von Laue `2² = 4×` Peters–Mathews `1/45` decay (Hulse–Taylor `1.07σ`), **Heaviside `L_par = r · L` contraction**, unique 3D `Δ(1/r) = 0`, and Spin-2 zero dipole radiation! |
| **C** | [`C.lean`](./faq/physics/C.lean) · [`C.py`](./faq/physics/C.py) · [`C.md`](./faq/physics/C.md) | `FAQ.Physics.Space`, `FAQ.Physics.Redshift`, `FAQ.Physics.Gravity` | 688 | 33 | **Emp: 4P/1F · Alg: 1P/3F** | Exact `3/4` vs `1` cosmological shell weighting (honestly tracked in `C.md`) | Pure 3D orthogonality (`qDot=0 ⟺ qAgree=1/2`) forces Pythagorean ceiling `v_drift² + v_loop² = c² ⇒ v_drift² ≤ c²` & photon limit `v_loop = 0` (LHC 6.8 TeV protons); falsifies in-plane drift, molasses drag, `1/R³` dilution (Oklo/NIST), & Seeliger infinite universe; Mach–Sciama–Friedmann locks `2π G ρ R_H² = (3/4) c²` across all epochs (`ċ/c = 0`, Planck 2018 `c·age → 0.677 c²`), recovers Sciama `F = -ma`, unit-invariant `u = Φ_local/Φ_univ`, and `SO(3)` isotropy (Hughes–Drever `< 10⁻²³`)! |

---

## Honest Congruence, Cross-FAQ Coupling & Narrowing Audit

Compiling [`tests/faq/Congruence.lean`](./faq/Congruence.lean) against `Kernel` + all 16 FAQs simultaneously yielded four sharp findings:

1. **Compile-Time Congruence Verdict — PASS (with 1 real historical friction point exposed):**
   - All 16 FAQs + all 4 `Kernel` pillars compile together inside ONE Lean 4 environment with **zero type clashes, zero contradictory axioms, zero `sorry`, and zero warnings**.
   - **Single real naming/signature friction found:** `FAQ.Math.E.expLaw_pos` (for `IsExpLaw (f : Rat → Rat)`) vs. `FAQ.Physics.Gravity.expLaw_pos` (for `ExpLaw (F : OrderedField R) (expFn : R → R)`). That friction exists for a deep mathematical reason: `FAQ.Math.E.no_rat_valued_natural_exp` proved no `Rat → Rat` natural exponential exists, which *forced* `Gravity` to generalize `ExpLaw` to an arbitrary `OrderedField R` (and to prove its horizonless `2e` minimum constructively on `Kernel.Analysis.expSeries`).
2. **Every Remaining Cross-FAQ Import (Explicitly Audited — Zero Hidden Dependencies):**
   - *Pure `Kernel`-only FAQs (5):* `Godel`, `Halting`, `E`, `Spin`, `Space`.
   - *Math → Math couplings (4 FAQs):* `Numbers ← E` (`qExp` convergence); `Infinity ← Halting` (`cantor_no_surjection`); `Limits ← E, Infinity` (`qExp_unit_velocity`, `stereo_recip_reflect`); `Calculus ← Halting, Numbers, Limits` (discontinuity wall, `OctQ` 4-way contrast, `inv_no_limAtRight_zero`).
   - *Physics → Physics couplings (7 FAQs):* `Spooky ← Space`, `Redshift ← Space`, `Slit ← Space, Spooky`, `Gravity ← Space`, `Angle ← Gravity` (`darwinKernel` unified with Spin-Dipole via `qReflect`), `Waves ← Space, Gravity` (Heaviside contraction + Poynting/von Laue `4×` quadrupole power), and `C ← Space, Redshift, Gravity` (orthogonality `ClockFactor`, Friedmann `3/4` lock, Sciama `F = -ma` & `u = Φ_local/Φ_univ`).
   - *Math → Physics narrowing edge (1):* `Gravity ← FAQ.Math.E` (`expSeries_cauchy`, `expSeries_mul_add`, `expSeries_zero`, `expSeries_pos_tail`).
3. **Where FAQs Actively Narrowed Each Other Down (Proved in `Congruence.lean`):**
   - **`Kernel.Algebra.qNorm2_qCross` (Lagrange identity)** simultaneously constrains `Spin` (`3 - 2 = 1`), `Spooky` (Tsirelson `S² ≤ 8`), `Slit` (Englert `V² + D² = 1`), and `Gravity` (Runge–Lenz `0` precession).
   - **`FAQ.Physics.Space.ClockFactor`** couples `Space` (Michelson–Morley + `BiQuatQ` Minkowski interval), `Spooky` (global-"now" acyclicity), `Redshift` (subluminal `JWST`/`CMB` chaining), `Gravity` (GPS & weak-field clock shift), `Waves` (Heaviside moving-wave contraction `r² ∂_x² + ∂_y² + ∂_z² = 0`), and `C` (realizing `r · c` as orthogonal 3D loop speed).
   - **Discrete `Bool`-snapping discontinuity** (`Halting`'s `threshold_not_uniformlyContinuous`, `Limits`'s `sdg_forbids_bool_snap`, `Calculus`'s `halting_threshold_lift_breaks_unifContinuous`) collides head-on with `Spooky`'s local `Bool` Bell wall (`|S| ≤ 2`) and `Slit`'s discrete single-click readout (exposing Debt 2).
   - **`FAQ.Math.E`'s `expSeries > 0` & `no_rat_valued_natural_exp`** forces `Gravity` onto constructive `expSeries` and forces a horizonless `+4.63%` wider `2e` capture shadow (`(2·expSeries 1 N)² > 27` for `N ≥ 3`).
   - **`FAQ.Physics.Angle`'s unit-quaternion reflection sandwich `qReflect n a = n a n`** unifies Spin-Dipole (`(1/2,-3/2)`, octahedral trace `0`) directly with **`FAQ.Physics.Gravity.darwinKernel`** (`(3/2,-1/2)`, octahedral trace `4`), paying down the ad-hoc tensor structure of Debt 3!
   - **`FAQ.Physics.Waves`'s biquaternion operator `(∂_t + I c ∇)(A + I B) = 0`** simultaneously derives `Space`'s Heaviside contraction (`scaleX3 (1/r)`) AND breaks `Gravity`'s Hulse–Taylor wall via time-odd Poynting flux + von Laue `2² = 4×` Peters–Mathews `1/45` quadrupole power — proving Debt 1 is ready to graduate into `kernel/Force.lean`!
   - **`FAQ.Physics.C`'s 3D orthogonality & Mach–Sciama–Friedmann lock (`2π G ρ R_H² = (3/4) c²`)** unites `Space.ClockFactor`, `Redshift`'s zero-energy Friedmann shell, and `Gravity`'s dimensionless `u = Φ_local / Φ_univ` into one unit-invariant, `SO(3)`-isotropic picture!

---

## Technical Debt Ledger

| Debt | What Is Still Postulated / Missing | FAQs Affected | What Pays It Down |
|---|---|---|---|
| **Debt 1** | **Ready to graduate into `kernel/Force.lean`:** `Waves` proves `(∂_t + I c ∇)(A + I B) = 0 ⟺` Maxwell `⇒ (∂_t² - c² Δ) = 0`, Poynting continuity, Heaviside `L_par = r · L` contraction, and 3D `Δ(1/r) = 0`, while `C` derives the orthogonal ceiling `v_drift² + v_loop² = c²` directly on `Kernel`! Remaining step: promote into `kernel/Force.lean` to eliminate the `← FAQ.Physics.Space` couplings. | `Space`, `Redshift`, `Gravity`, `Spooky`, `Waves`, `C` | Graduate `Waves` + `Angle` + `C` orthogonality core into `kernel/Force.lean`. |
| **Debt 2** | **Microscopic continuous-to-discrete click lockup** — how a continuous spin-flow / entangled singlet locks into one discrete detector atom click with Born-rule weight without breaking `Halting`'s continuity wall prematurely. | `Spooky`, `Slit` | Nonlinear dissipative phase-locking / bistable detector dynamics built on `Kernel.Conservation` + `Spin`'s LLG damping split. |
| **Debt 3** | **Microscopic `e^{-u}` clock loading / `3/4 → 1` horizon weighting / Dark Energy `Λ`** — `Angle` unifies Darwin's kernel via `n a n`, `Waves` contrasts Spin-2 attraction & zero dipole radiation, and `C` locks `Φ_univ = (3/4) c²` via Friedmann; remaining pieces are microscopic `e^{-u}` loading of `c(r)`, full light-cone horizon weighting (`3/4 → 1`), and `L = Λc²/3`. | `Gravity`, `Redshift`, `Angle`, `Waves`, `C` | Unified microscopic Spin-Force coupling in `kernel/Force.lean` + `tests/open/physics/cosmology/`. |
| **Debt 4** | **Matter spectrum & nonlinear PDEs** — deriving Standard Model masses/generations/gauge groups and solving global regularity / analytic number theory targets. | `tests/open/` | Long-horizon open benchmarks in `tests/open/physics/standard-model/` and `tests/open/math/`. |

---

## `tests/open/` — Open Benchmarks (Not Passed Yet)

### Mathematics (`tests/open/math/`)

* [`bsd/`](./open/math/bsd) — Birch and Swinnerton-Dyer conjecture
* [`collatz/`](./open/math/collatz) — Collatz conjecture
* [`goldbach/`](./open/math/goldbach) — Goldbach conjecture
* [`hodge/`](./open/math/hodge) — Hodge conjecture
* [`navier-stokes/`](./open/math/navier-stokes) — Navier–Stokes existence & smoothness ($\mathbb{R}^3$ & $\mathbb{T}^3$)
* [`p-vs-np/`](./open/math/p-vs-np) — P vs. NP (Cook–Levin, SAT, search)
* [`poincare/`](./open/math/poincare) — 4D smooth Poincaré conjecture
* [`riemann/`](./open/math/riemann) — Riemann Hypothesis & GRH
* [`twin-primes/`](./open/math/twin-primes) — Twin Prime conjecture

### Physics (`tests/open/physics/`)

* [`cosmology/`](./open/physics/cosmology) — Full background cosmology, clock reading, and observational fits
* [`general-relativity/`](./open/physics/general-relativity) — Strong-field GR, gravitational radiation constraints, kinematics, shared frames
* [`standard-model/`](./open/physics/standard-model) — Particle algebra (`Cl(3)` / color / weak), clock readout, nuclear & hadron spectrum fits
