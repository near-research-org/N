# `tests/` — FAQ Stress-Tests & Open Benchmarks

`tests/` holds every downstream mathematical and physical test built against the unified core foundation in [`kernel/`](../kernel/README.md), split cleanly into two tiers:

1. **[`tests/faq/`](./faq/)** — **"Frequently Asked Questions" (Passed & Machine-Verified):** Individual mathematical (`.lean + .md`) and physical (`.lean + .py + .md`) stress-tests proved strictly on top of `Kernel.*` (Lean 4.34.1 core, zero Mathlib, zero `sorry`, zero custom axioms, every public theorem audited via `#print axioms`), with physics FAQs evaluated against published precision experiments via dependency-free Python scoreboards (**PASS** vs. falsified negative-control **FAIL**).
2. **[`tests/open/`](./open/)** — **Open Benchmarks (Not Passed Yet):** Exploratory work and open targets across major unsolved mathematics problems (`tests/open/math/`) and full physical theories (`tests/open/physics/`).

---

## Proof-First MDL Discipline & Technical Debt

* **Never bloat `kernel/` with single-test hacks:** If a FAQ stress-test requires a physical postulate not yet derived from `kernel/` (e.g., `ClockFactor c v r`, continuous-to-discrete detector lockup, or flat-space `e^{-u}`/Darwin coupling), that postulate is stated explicitly as a hypothesis inside `tests/faq/<Test>.lean` (proved strictly independent via `Kernel.Axioms.Independent`) and tracked openly in the **Technical Debt Ledger** below.
* **Promotion criterion:** A new pillar (`kernel/Force.lean`) enters `kernel/` **only** when one clean addition pays down **multiple** technical debts across multiple FAQs at once.
* **One-command verification:** Run [`./scripts/verify.sh`](../scripts/verify.sh) from the repo root to build and audit every module in `kernel/`, `tests/faq/`, and `src/`.

---

## Dependency Graph

```
kernel/ (8 strictly-chained core pillars: Kernel.Axioms → Kernel.Spin)
 ├── tests/faq/Godel.{lean,md}                 (Math FAQ — FAQ.Godel)
 └── tests/faq/Space.{lean,py,md}              (Physics FAQ — FAQ.Space)
      ├── tests/faq/Spooky.{lean,py,md}        (Physics FAQ — FAQ.Spooky)
      │    └── tests/faq/Slit.{lean,py,md}     (Physics FAQ — FAQ.Slit)
      ├── tests/faq/Redshift.{lean,py,md}      (Physics FAQ — FAQ.Redshift)
      └── tests/faq/Gravity.{lean,py,md}       (Physics FAQ — FAQ.Gravity)
```

---

## `tests/faq/` — Verified FAQ Scoreboard (283 Audited Theorems · 31 PASS / 16 FAIL Controls)

| FAQ | Domain | Files | Imports | Audited Theorems | Python Scoreboard | Explicit Postulate / Debt | Core Proved Results & Empirical Verdict |
|---|---|---|---|---:|---|---|---|
| **Godel** | Math | [`Godel.lean`](./faq/Godel.lean) · [`Godel.md`](./faq/Godel.md) | `Kernel.Axioms` | 9 | *(pure math)* | Infinitary $\omega$-rule (explicitly non-finitary; proved `Independent`) | First-order arithmetic (`0, S, +, ×, =, ¬, ∧, ∀`) inside `Kernel.Axioms.RuleSystem` (`paOmega`): sound (`paOmega_sound`), consistent (`paOmega_consistent`), exact-complete (`paOmega_complete`, `paOmega_iff_trueInNat`, `paOmega_negation_complete`), and strictly incomplete without `.omega` (`paOmega_omega_not_finitary`, `paOmega_omega_independent`). |
| **Space** | Physics | [`Space.lean`](./faq/Space.lean) · [`Space.py`](./faq/Space.py) · [`Space.md`](./faq/Space.md) | `Kernel.{Axioms,Halting,E,Calculus,Spin}` | 54 | **6 PASS / 4 FAIL** | `ClockFactor c v r` ($r^2 + (v/c)^2 = 1$) + Heaviside contraction $L_{\parallel} = r L$ (**Debt 1**) | Flat 3D $SE(3)$ Euclidean space (`DualQ` `rigidAct`, `law_of_cosines_3d`); honest disproofs of rigid rods (`rigid_rod_fails_michelson_morley`) & undilated clocks (`kennedy_thorndike_needs_clock_dilation`); exact flat-space resolution & Lorentz–Bell isomorphism to 3+1D Minkowski `BiQuatQ` spacetime (`flat_space_preserves_biQuat_interval`, `flat_space_lorentz_comp`, `ives_stilwell_exact`, `dilated_lifetime_exact`); `spaceRuleSystem` soundness + strict independence. |
| **Spooky** | Physics | [`Spooky.lean`](./faq/Spooky.lean) · [`Spooky.py`](./faq/Spooky.py) · [`Spooky.md`](./faq/Spooky.md) | `Kernel.{Axioms,Halting,E,Spin}`, `FAQ.Space` | 52 | **5 PASS / 3 FAIL** | Instantaneous total-spin conservation `sA + sB = 0` + discrete detector click lockup (**Debt 2**) | Local pre-snapped `Bool`/`±1` Bell–CHSH wall (`\|S\| ≤ 2`, `local_bool_hv_bound`); conservation-coupled opposite spins (`singlet_two_body_torque_balanced`, `singlet_corr_eq_neg_dot` $E(a,b)=-a\cdot b$); constructive rational Bell violations (`14/5 = 2.8`, `82/29`) & 4-line Tsirelson ceiling (`S² ≤ 8`); exact no-signaling & zero time-travel loops on flat `FAQ.Space` global "now"; tested against Aspect 1982, Hensen 2015, Storz 2023. |
| **Redshift** | Physics | [`Redshift.lean`](./faq/Redshift.lean) · [`Redshift.py`](./faq/Redshift.py) · [`Redshift.md`](./faq/Redshift.md) | `Kernel.{Axioms,Halting,E}`, `FAQ.Space` | 47 | **7 PASS / 3 FAIL** | `ClockFactor c v r` (**Debt 1**) + external cosmic constant $L = \Lambda c^2/3$ (**Debt 3**) | Refutes naive static tired light (`tired_light_fails_sn_time_dilation`, `tired_light_surface_brightness_gap`); exact flat-space Doppler = SN time dilation `1 + z`; unbounded subluminal chaining (`JWST` $z=15$, `CMB` $z=2047$ strictly $< c$); Planck blackbody & Tolman $(1+z)^{-4}$; Milne–McCrea $\iff$ Friedmann energy conservation; tested against DES 2024, Blondin 2008, COBE FIRAS, Riechers 2022, JWST, Planck CMB. |
| **Slit** | Physics | [`Slit.lean`](./faq/Slit.lean) · [`Slit.py`](./faq/Slit.py) · [`Slit.md`](./faq/Slit.md) | `Kernel.{Axioms,Halting,E,Spin}`, `FAQ.{Space,Spooky}` | 58 | **5 PASS / 2 FAIL** | Continuous spin-flow superposition + quadratic energy readout + discrete single-click lockup (**Debt 2**) | Refutes classical marble sum (`classical_forbids_dark_fringe`); exact spin-flow interference (`‖q₁+q₂‖² = I₁+I₂+2⟨q₁,q₂⟩`); which-way destruction = 4D orthogonality (zero conscious observer); Englert duality `V² + D² = 1` in 3 lines from `Kernel.Spin.qNorm2_qCross`; arbitrary-basis zero-retrocausal quantum eraser; tested against Tonomura 1989, Bach 2013, Arndt 1999 $C_{60}$, Dürr–Nonn–Rempe 1998, Walborn 2002. |
| **Gravity** | Physics | [`Gravity.lean`](./faq/Gravity.lean) · [`Gravity.py`](./faq/Gravity.py) · [`Gravity.md`](./faq/Gravity.md) | `Kernel.{Axioms,Halting,E,Calculus,Spin}`, `FAQ.Space` | 63 | **8 PASS / 4 FAIL** | Flat-space `e^{-u}` clock / `n(r) = e^{+2u}` optical index + Darwin spin-motion coupling (**Debt 1** + **Debt 3**) | Even-sky cancellation & Noether conservation + Newton wall (`newtonian_conserves_runge_lenz`); von Laue `1×` bound clock vs. `2×` free light; exact Schwarzschild PPN match (`β = γ = 1`) through $O(u^2)$ with `+(1/6)u³` divergence & horizonless `2e` shadow (`+4.63%`, testable by ngEHT); Darwin frame-dragging (`3/4 + 1/4 = 1`); proves time-reversible forces cannot decay Hulse–Taylor orbits (`time_reversible_no_orbit_decay`); tested against Pound–Rebka–Snider, GPS, VLBI, Cassini, Mercury, GP-B, Double Pulsar, Hulse–Taylor, EHT. |

---

## Technical Debt Ledger

Every local postulate currently carried inside `tests/faq/` is explicitly accounted for here — zero hidden assumptions:

| Debt | What Is Still Postulated / Missing | FAQs Affected | What Pays It Down |
|---|---|---|---|
| **Debt 1** | **Finite-speed-$c$ wave/radiation `(∂_t + I∇)` + Heaviside rod contraction `L_par = r·L` + static `Δ(1/r) = 0`** — `Space` postulates `ClockFactor c v r` & rod contraction; `Gravity` proves time-reversible forces cannot produce Hulse–Taylor / `GW170817` radiative decay. | `Space`, `Redshift`, `Gravity`, `Spooky` | One clean finite-speed-$c$ biquaternion wave/field operator `(∂_t + I∇)` in `kernel/Force.lean` deriving retarded fields, Heaviside moving-equilibrium contraction `L_par = r·L`, static `1/r` potential, and time-odd quadrupole radiation. |
| **Debt 2** | **Microscopic continuous-to-discrete click lockup** — how a continuous spin-flow / entangled singlet locks into a single discrete detector atom click with Born-rule weight. | `Spooky`, `Slit` | Nonlinear dissipative phase-locking / bistable detector-atom dynamics built on `Kernel.Spin`'s LLG damping split. |
| **Debt 3** | **Spin-2 attraction / Darwin coupling / Dark Energy `Λ`** — why gravitational coupling is attractive, produces `e^{-u}` clock + `n(r) = e^{+2u}` optical index + `3/4 + 1/4 = 1` Darwin frame-dragging, and yields cosmic acceleration `L = Λc²/3`. | `Gravity`, `Redshift` | Unified microscopic Spin-Force coupling law in `kernel/Force.lean` + cosmology benchmarks in `tests/open/physics/cosmology/`. |
| **Debt 4** | **Matter spectrum & nonlinear PDEs** — deriving Standard Model masses/generations/gauge groups from algebra and solving global regularity / analytic number theory targets. | `tests/open/` | Long-horizon open benchmarks in `tests/open/physics/standard-model/` and `tests/open/math/`. |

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
