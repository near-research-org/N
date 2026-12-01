# Waves (`ToN/physics/Waves.{lean,py,md}`)

> **Core claim:** Speed-$c$ waves, transverse polarization, Poynting radiation, Hulse–Taylor quadrupole decay, and Heaviside rod contraction do **not** require postulating a relativistic spacetime manifold or separate Maxwell/wave/contraction laws. Inside flat 3D space, a single-species spin chain fails (its `ω = J k²` dispersion is violently falsified by GRB 090510), whereas **ONE first-order local instantaneous coupling** on a paired-spin `BiQuatQ` medium — **`(∂_t + I c ∇)(A + I B) = 0`** — is **algebraically equivalent** to all four vacuum Maxwell equations (`div A = 0`, `div B = 0`, `∂_t A = c curl B`, `∂_t B = -c curl A`), factors the 3+1D wave operator identically (`(∂_t - I c ∇)(∂_t + I c ∇) = ∂_t² - c² Δ`), forces non-dispersive speed `c` and strictly 2 transverse polarizations (`0` longitudinal mode), yields exact 3+1D Poynting continuity `∂_t((‖A‖²+‖B‖²)/2) + c div(A × B) = 0` that breaks `Gravity`'s time-reversal wall (with von Laue's `2×` coupling squaring to exact `4×` Peters–Mathews `1/45` quadrupole decay!), **and derives Heaviside's longitudinal contraction `L_par = r · L`** directly from the moving wave PDE `r² ∂_x² + ∂_y² + ∂_z² = 0` — paying down BOTH [`ToN.Physics.Space`](./Space.md)'s contraction postulate and [`ToN.Physics.Gravity`](./Gravity.md)'s Hulse–Taylor radiative wall in ONE move!

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`Waves`** ships as a strict 3-file trio:

1. **Proof ([`Waves.lean`](./Waves.lean)):** Built directly on `Kernel` (`Kernel.Rules`, `Kernel.Algebra`, `Kernel.Analysis`, `Kernel.Conservation`), [`ToN.Physics.Space`](./Space.md) (`ClockFactor`), and [`ToN.Physics.Gravity`](./Gravity.md) (`von_laue_ratio_is_two`, `time_odd_power_breaks_symmetry`), extending `Kernel.Analysis`'s 3D `Poly3`/`QField3`/`nabla` cleanly to 3+1D `Poly4`/`QField4`/`BiQuatField4` with pure Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, and all **67 public theorems** audited via `#print axioms` against Lean's standard core axioms only.
2. **Observation ([`Waves.py`](./Waves.py)):** Dependency-free Python 3 suite (stdlib `fractions.Fraction` + 70-digit `decimal.Decimal` only) evaluating the **exact formulas proved in `Waves.lean`** against published astrophysical & relativistic wave tests — separating `[EMPIRICAL]` observations (**3 PASS / 2 FAIL**: GRB 090510 dispersion & GW170817 speed controls + Hulse–Taylor PSR B1913+16 `1/45` decay) from `[ALGEBRAIC]` PDE/mode certifications (**2 PASS / 1 FAIL**: uncontracted Heaviside control, exact `Fraction` PDEs, and 2 transverse modes / zero mass dipole).
3. **Narrative & Boundaries ([`Waves.md`](./Waves.md)):** This companion document.

---

## Multi-Quaternion Medium: Local Instant Couplings → Speed-$c$ Waves & Heaviside Contraction

* **Section 1 — Negative Control #1: Single-Species Ferromagnetic Spin Chain (`ω ∝ k²`) Is Dispersive!**
  * Connecting directly to [`ToN.Physics.Spin`](./Spin.md)'s 1D Landau–Lifshitz spin chain (`S_t = S'' × S`), a single-species spin wave obeys `ω(k) = J k²` with Microscope group velocity `v_g(k) = dω/dk = 2 J k` (`ferroGroupVel_is_deriv`).
  * For any `J ≠ 0` and distinct wavenumbers `k₁ ≠ k₂`, both group and phase speeds strictly disagree (`ferro_dispersion_nonconstant`, `ferro_groupVel_ratio`: `v_g(k₂)/v_g(k₁) = k₂/k₁`). Across Fermi LAT's **GRB 090510** (`31 GeV` vs. `100 keV` photons arriving within `0.86 s` over `7.3 Gly`, `|Δc/c| < 10⁻¹⁷`), `ω ∝ k²` predicts a catastrophic `3.1 × 10⁵×` speed split — proving a single-species spin medium CANNOT carry speed-`c` light or gravity!
* **Section 2 — ONE First-Order `BiQuatQ` Equation `(∂_t + I c ∇)(A + I B) = 0` → All 4 Maxwell Equations + Speed-`c` Waves:**
  * Extending `Poly3`/`QField3`/`nabla` to 3+1D `Poly4`/`QField4`/`BiQuatField4` with certified `HasDerivAt` partials (`evalPoly4_hasDerivAt_{t,x,y,z}`), Leibniz product rules (`evalPoly4_{dt4,dx4,dy4,dz4}_mul`), all 6 Clairaut symmetries, and exact differentiation of pointwise PDE equalities (`poly4_eq_implies_{dt4,dx4,dy4,dz4}_eq`), we prove:
    * **Exact Biquaternion Wave Factorization (`waveOp4_factors_biquat`):** `(∂_t - I c ∇)((∂_t + I c ∇) W) = (∂_t² - c² Δ) W` identically for EVERY `BiQuatField4`!
    * **Exact 4-Equation Equivalence (`pairedSpinOp_iff_maxwell`):** For pure-imaginary `A, B` (`c ≠ 0`), `(∂_t + I c ∇)(A + I B) = 0` holds IF AND ONLY IF `div A = 0`, `div B = 0`, `∂_t A = c curl B`, AND `∂_t B = -c curl A`!
    * **Exact 3+1D Wave Equation (`pairedSpinOp_implies_waveEq`):** Every solution automatically satisfies `(∂_t² - c² Δ) A = 0` AND `(∂_t² - c² Δ) B = 0`!
    * **Exact Non-Dispersive Speed `c` & 2 Transverse Polarizations (`planeWave_transverse_and_speed_c`, `pairedSpin_nondispersive_speed`, `transverse_two_polarizations`):** Plane-wave modes satisfy `k · A = 0`, `k · B = 0`, `A · B = 0`, `ω² = c² ‖k‖²` (`v_p = v_g = c` independent of `k`), and `‖A‖² = ‖B‖²`, leaving strictly **2 transverse polarizations** and zero longitudinal wave!
* **Section 3 — Exact Poynting Energy Continuity & Breaking Gravity's Instantaneous-Force Wall:**
  * **Exact 3+1D Poynting Continuity (`poynting_continuity_exact`):** Directly on `QField4` solutions of `(∂_t + I c ∇)(A + I B) = 0`,
    $$\partial_t\left(\frac{\|A\|^2 + \|B\|^2}{2}\right) + c\,\operatorname{div}(A \times B) = 0.$$
  * **Breaking Gravity's Time-Reversal Wall (`planeWave_poynting_outward`, `sourceRadPower_time_odd`, `outgoing_flux_breaks_gravity_time_reversal_wall`):** Outgoing plane waves carry strictly positive flux `c (A × B) · k = ω ‖A‖² > 0`; under time reversal `(A, B) ↦ (A, -B)`, source power `-c (A × B) · n` flips sign (`TimeReversalOdd`), directly invoking `ToN.Physics.Gravity.time_odd_power_breaks_symmetry` and breaking `time_reversible_no_orbit_decay`!
  * **Von Laue `2×` Squares to `4×` Quadrupole Power (`von_laue_squares_to_four_peters_mathews`):** Directly invoking `ToN.Physics.Gravity.von_laue_ratio_is_two`, free spin waves couple at `2×` amplitude ⇒ `2² = 4×` radiated power, lifting naive scalar quadrupole emission (`1/180`, `8/5`) to Einstein's exact Peters–Mathews **`1/45`** (`32/5`), matching Hulse–Taylor PSR B1913+16 (`-2.4026 × 10⁻¹² s/s`, ratio `0.9983 ± 0.0016`, `1.07σ`)!
* **Section 4 — Heaviside's Moving-Wave Contraction Theorem (Paying Down `Space`'s Postulate!):**
  * Lifting ANY 3D polynomial `Φ : Poly3` via `x ↦ x - v t` (`liftMoving v Φ`) under `ToN.Physics.Space.ClockFactor c v r`:
    * **`heaviside_moving_wave_pde`, `heaviside_moving_wave_iff`:** `(∂_t² - c² Δ) φ = -c² (r² ∂_x² Φ + ∂_y² Φ + ∂_z² Φ)`, so `φ` solves the moving wave equation iff `Φ` obeys Heaviside's contracted elliptic PDE `r² ∂_x² Φ + ∂_y² Φ + ∂_z² Φ = 0`!
    * **`heaviside_contraction_restores_laplace`:** Longitudinal contraction `L_par = r · L` (`X = (x - v t)/r`, `scaleX3 (1 / r) Ψ`) transforms the moving wave operator IDENTICALLY into `-c² Δ_X Ψ`! Any static 3D equilibrium (`Δ Ψ = 0`) remains an exact moving wave equilibrium iff contracted by `r`!
    * **Negative Control #2 (`uncontracted_moving_harmonic_fails_waveEq`, `quadHarmonic3_is_harmonic_and_curved`):** Leaving a moving harmonic profile uncontracted (`L_par = L`, witnessed by `Ψ = 2 x² - y² - z²`) breaks the moving wave equation by exact residual `v² ∂_x² Ψ ≠ 0` (`36%` fractional PDE violation at `β = 0.6`!).
* **Section 5 — Static Harmonic Core (`Δ(1/r) = 0`) & Spin-1 vs. Spin-2 Contrast:**
  * **Exact 3D Harmonicity of `1/r` (`invR_laplacian_3d_exact`, `invR_harmonic_fails_2d_and_4d`):** The denominator-cleared numerator `(3 x² - r²) + (3 y² - r²) + (3 z² - r²) = 3(x² + y² + z²) - 3 r²` vanishes identically in **3D**, yet equals `+r² ≠ 0` in 2D and `-r² ≠ 0` in 4D — `1/r` harmonicity uniquely selects `d = 3`!
  * **Spin-1 vs. Spin-2 (`spin1_vs_spin2_polarity_and_radiation`, `momentum_conservation_kills_grav_dipole`):** Spin-1 bipolar exchange (`q₁ q₂`) flips sign under charge reversal and radiates nonzero dipole (`Ḋ_e = 2 q v₁ ≠ 0`) even at zero total momentum; Spin-2 mass-energy exchange (`-E₁ E₂ < 0`) is strictly attractive for all positive energies AND Newton's 3rd law (`m₁ a₁ + m₂ a₂ = 0`) forces `D̈_mass = 0`, killing gravitational dipole radiation and forcing **quadrupole** leading emission!

---

## Theorem Inventory (`ToN/physics/Waves.lean`)

All **67 public theorems** in `namespace ToN.Physics.Waves` compile with zero proof placeholders, zero warnings, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Single-Species Ferromagnetic Spin Chain Dispersion (4 theorems):**
   * `ferroOmega_eq_evalPoly`, `ferroGroupVel_is_deriv`, **Negative Control #1: `ferro_dispersion_nonconstant`**, `ferro_groupVel_ratio`.
2. **Section 2 — 3+1D `Poly4`/`QField4`/`BiQuatField4` Algebra & `(∂_t + I c ∇)(A + I B) = 0` (33 theorems):**
   * Polynomial algebra & Microscope partials (`evalPoly4_{zero,const,add,neg,sub,scale,mul,pow}`, `evalPoly4_hasDerivAt_{t,x,y,z}`, `poly4_eq_implies_{dt4,dx4,dy4,dz4}_eq`, `evalPoly4_{dt4,dx4,dy4,dz4}_mul`, `evalPoly4_clairaut_{tx,ty,tz,xy,xz,yz}`).
   * Vector/Biquaternion PDE core: `curl4_curl4_eq_grad4_div4_sub_lap4`, **`waveOp4_factors_biquat`**, **`pairedSpinOp_iff_maxwell`**, **`pairedSpinOp_implies_waveEq`**, **`planeWave_transverse_and_speed_c`**, **`pairedSpin_nondispersive_speed`**, **`transverse_two_polarizations`**.
3. **Section 3 — Exact Poynting Energy Continuity & Quadrupole Reciprocity (5 theorems):**
   * **`poynting_continuity_exact`**, `planeWave_poynting_outward`, `sourceRadPower_time_odd`, **`outgoing_flux_breaks_gravity_time_reversal_wall`**, **`von_laue_squares_to_four_peters_mathews`**.
4. **Section 4 — Heaviside Moving-Wave Contraction Theorem (8 theorems):**
   * `hasDerivAt_comp_affine`, `evalPoly4_liftMoving`, `evalPoly3_scaleX3`, **`heaviside_moving_wave_pde`**, `heaviside_moving_wave_iff`, **`heaviside_contraction_restores_laplace`**, **Negative Control #2: `uncontracted_moving_harmonic_fails_waveEq`**, `quadHarmonic3_is_harmonic_and_curved`.
5. **Section 5 — Static Harmonic `Δ(1/r) = 0` & Spin-1 vs. Spin-2 Contrast (4 theorems):**
   * **`invR_laplacian_3d_exact`**, `invR_harmonic_fails_2d_and_4d`, **`spin1_vs_spin2_polarity_and_radiation`**, `momentum_conservation_kills_grav_dipole`.
6. **Section 6 — Unified with `Kernel.Rules` (`wavesRuleSystem`) (13 theorems):**
   * `WavesJudgment`, `WavesRuleId`, `wavesRuleSystem : Kernel.Rules.RuleSystem WavesJudgment`, **`wavesRuleSystem_sound`**, all 6 `wavesRuleSystem_*_derives` lemmas, and strict `Kernel.Rules.Independent` proofs for all 6 rules (**`wavesRuleSystem_ferroDispersive_independent`**, **`wavesRuleSystem_pairedSpinWave_independent`**, **`wavesRuleSystem_poyntingContinuity_independent`**, **`wavesRuleSystem_heavisideContraction_independent`**, **`wavesRuleSystem_harmonic3DUnique_independent`**, **`wavesRuleSystem_spin1VsSpin2_independent`**).

---

## Observation-Second Empirical & Algebraic Scoreboard (`python3 ToN/physics/Waves.py`)

Running `python3 ToN/physics/Waves.py` evaluates the exact formulas proved in `Waves.lean` with zero parameter tuning, separating published astrophysical observations (`[EMPIRICAL]`) from exact algebraic PDE/mode checks (`[ALGEBRAIC]`):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[EMPIRICAL]` | 1-Species | GRB 090510 dispersion (Fermi LAT, $7.3\,\text{Gly}$) | Single-species spin chain: $\omega = J k^2$ ($v_g = 2 J k$) | $v_g(31\,\text{GeV})/v_g(100\,\text{keV}) = 3.1 \times 10^5\times$ ($> 10^{17}\times$ split!) | $\Delta t \le 0.86\,\text{s} \implies \|\Delta c/c\| < 1.0 \times 10^{-17}$ | `ferroGroupVel_is_deriv`, `ferro_dispersion_nonconstant`, `ferro_groupVel_ratio` |
| **FAIL** | `[EMPIRICAL]` | Instant G | GW170817 / GRB 170817A (LIGO–Virgo, $130\,\text{Mly}$) | Instantaneous gravity ($v_{\text{GW}} = \infty$) | GW arrives $130\,\text{Myr}$ early ($2.4 \times 10^{15}\times$ off!) | $\Delta t = +1.74\,\text{s} \implies -3 \times 10^{-15} \le (v_{\text{GW}}-c)/c \le +7 \times 10^{-16}$ | `pairedSpinOp_implies_waveEq`, `planeWave_transverse_and_speed_c` |
| **FAIL** | `[ALGEBRAIC]` | Uncontract | Heaviside moving-wave PDE ($\beta = 0.6$, $r = 4/5$) | Uncontracted moving harmonic sphere ($L_\parallel = L$) | Residual $= (v/c)^2 \partial_{xx} = 36.0\%$ ($36 \ne 0$!) | Exact $0$ required for steady moving wave equilibrium | `uncontracted_moving_harmonic_fails_waveEq`, `quadHarmonic3_is_harmonic_and_curved` |
| **PASS** | `[EMPIRICAL]` | Speed $c$ | Vacuum wave speed & GRB 090510 zero dispersion | Paired-spin $(\partial_t + I c \nabla)(A + I B) = 0 \implies \omega = c k$ | $c = 299{,}792{,}458\,\text{m/s}$; $\Delta c/c = 0$ (exact non-dispersive) | $c = 299{,}792{,}458\,\text{m/s}$; GRB 090510 $\|\Delta c/c\| < 1.0 \times 10^{-17}$ | `pairedSpinOp_iff_maxwell`, `planeWave_transverse_and_speed_c`, `pairedSpin_nondispersive_speed` |
| **PASS** | `[EMPIRICAL]` | GW Speed | GW170817 / GRB 170817A (Abbott et al. 2017) | Shared paired-spin medium $\implies v_{\text{GW}} = v_\gamma = c$ | $(v_{\text{GW}} - c)/c = 0.00 \times 10^0$ (exact shared wave cone) | $-3 \times 10^{-15} \le (v_{\text{GW}} - c)/c \le +7 \times 10^{-16}$ ($\Delta t = +1.74\,\text{s}$) | `waveOp4_factors_biquat`, `pairedSpinOp_implies_waveEq` |
| **PASS** | `[EMPIRICAL]` | Quadrupole | Hulse–Taylor PSR B1913+16 (Weisberg 2016) | Poynting flux + von Laue $2^2 = 4\times \implies$ Peters–Mathews $1/45$ | $\dot{P}_b = -2.4026 \times 10^{-12}\,\text{s/s}$ (ratio $0.9983$; $1.07\sigma$) | $\dot{P}_{b,\text{int}} = -2.3985 \pm 0.0038 \times 10^{-12}$ (ratio $0.9983 \pm 0.0016$) | `poynting_continuity_exact`, `outgoing_flux_breaks_gravity_time_reversal_wall`, `von_laue_squares_to_four_peters_mathews` |
| **PASS** | `[ALGEBRAIC]` | Algebraic | Exact `Fraction` wave, Poynting, Heaviside & $1/r$ | $(\partial_t + I c \nabla) = 0 \implies \square = 0$, $\partial_t u + \nabla \cdot S = 0$, $r^2 \partial_{xx} + \partial_{yy} + \partial_{zz} = 0$ | $0$ exact `Fraction` residuals across all 4 PDE identities | Wave, Poynting, Heaviside contraction & 3D $\Delta(1/r) = 0$ exact | `pairedSpinOp_implies_waveEq`, `poynting_continuity_exact`, `heaviside_contraction_restores_laplace`, `invR_laplacian_3d_exact` |
| **PASS** | `[ALGEBRAIC]` | Polariz. | 2 transverse ($+$, $\times$) modes & zero mass dipole | $\operatorname{div} A = \operatorname{div} B = 0 \implies 2$ transverse modes; $m_1 a_1 + m_2 a_2 = 0$ | $2$ transverse modes ($0$ longitudinal/breathing); $\ddot{D}_m = 0$ | Exact algebraic polarization count & dipole null | `transverse_two_polarizations`, `spin1_vs_spin2_polarity_and_radiation`, `momentum_conservation_kills_grav_dipole` |

**Scoreboard totals:** `EMPIRICAL: 3 PASS / 2 FAIL | ALGEBRAIC: 2 PASS / 1 FAIL`

---

## Honest Boundaries

* **What Is NOW Ready to Graduate Into `kernel/Force.lean`:** Together, [`Angle`](./Angle.md) and **`Waves`** pay down the core algebraic engine of **Debt 1** and half of **Debt 3**: ONE first-order `BiQuatQ` operator `(∂_t + I c ∇)(A + I B) = 0` derives all 4 vacuum Maxwell equations, the 3+1D speed-$c$ wave equation `(∂_t² - c² Δ) = 0`, exact Poynting radiation breaking `Gravity`'s Hulse–Taylor wall, Heaviside's `L_par = r · L` moving-wave contraction (paying down `Space`'s contraction postulate!), unique 3D harmonicity of `1/r`, and Spin-2 zero dipole radiation — while `Angle`'s reflection sandwich `n s n` unifies Spin-Dipole and `Gravity.darwinKernel`!
* **What Still Remains Open (Honest Accounting):**
  1. **Microscopic `e^{-u}` loading of `c(r)` from scratch:** Proving why local mass-energy density loads the paired-spin medium to slow local wave speed by `e^{-2u}` (`n(r) = e^{+2u}`, clock rate `e^{-u}`) from microscopic spin-lattice equations remains open.
  2. **Why `c` has its scale & dimensionless origin:** `Waves` proves local paired-spin coupling produces a single constant wave speed `c`, while why `c` is a speed ceiling and how it connects to the Mach–Sciama cosmic potential belongs to `C` (and the numerical value `299,792,458 m/s` is a human SI unit definition, while `G` and particle mass ratios remain open).
  3. **Continuous-to-discrete click lockup (Debt 2):** How a continuous spin-wave packet locks into one discrete detector click in `Spooky` & `Slit` remains open.
  4. **Dark energy `Λ` & nonlinear strong-field GR mergers (Debt 3/4):** Cosmological acceleration `L = Λ c²/3` and full nonlinear black-hole merger waveforms remain open in [`benchmark/physics/`](../../open/physics/).
* **Standard Lean Core Axioms Only:** All **67 audited public theorems** in `ToN/physics/Waves.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero proof placeholders, zero external libraries.
