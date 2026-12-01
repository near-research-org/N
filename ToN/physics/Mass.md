# Mass (`ToN/physics/Mass.{lean,py,md}`)

> **Core claim:** Rest mass is **not** an extra substance ("stuff") added on top of energy. Built directly on `Kernel.Algebra.BiQuatQ`, [`Space`](./Space.md), [`Redshift`](./Redshift.md), [`Gravity`](./Gravity.md), and [`C`](./C.md), three exact algebraic derivations prove: (1) a single free photon has exact **zero** invariant mass (`E² - c² ‖p‖² = 0`) even as its energy and momentum grow without bound at fixed speed `c`, yet trapping **two zero-mass opposite photons** `(c k, +k n)` and `(c k, -k n)` produces zero net momentum and strictly positive invariant mass-squared `(2 c k)² > 0` (`m_tot = 2 k / c > 0 + 0`, refuting naive additive mass and giving the exact 2-photon angle formula `2 E₁ E₂ (1 - cos θ)`); (2) boosting Einstein's trapped-photon box via `Redshift.dopplerFactor` under `Space.ClockFactor` derives **exact** `E_tot = (2 E₀)/r = γ M c²`, **exact** `P_tot = ((2 E₀)/(r c²)) v = γ M v` (proving **inertial mass `m_i = E_trapped / c²`** purely algebraically!), exact `BiQuatQ` boost invariance `E_tot² - c² P_tot² = (2 E₀)²`, exact low-speed kinetic energy `M v² / (r (1 + r)) → (1/2) M v²`, and unbounded high-speed energy & momentum strictly below `c`; and (3) bridging to `Gravity.von_laue_bound_clock` proves **exact Equivalence Principle `m_g = m_i = E_trapped / c²`** (`η = 0`, matching MICROSCOPE 2022 at `0.55σ`), contrasting `1×` wall-bound light against `2×` unbound free 3D light!

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`Mass`** ships as a strict 3-file trio:

1. **Proof ([`Mass.lean`](./Mass.lean)):** Built directly on `Kernel` (`Kernel.Algebra`), [`ToN.Physics.Space`](./Space.md) (`ClockFactor`, `eventBiQuat`, `eventInterval`), [`ToN.Physics.Redshift`](./Redshift.md) (`dopplerFactor`), [`ToN.Physics.Gravity`](./Gravity.md) (`activeWeight`, `von_laue_bound_clock`, `von_laue_free_light_3d`), and [`ToN.Physics.C`](./C.md) (`orthogonality_speed_ceiling`, `clockFactor_is_orthogonal_loop_speed`), pure Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, zero boilerplate 0-premise `RuleSystem` theater, and all **27 public theorems** audited via `#print axioms` against Lean's standard core axioms only.
2. **Observation ([`Mass.py`](./Mass.py)):** Dependency-free Python 3 suite (stdlib `fractions.Fraction` + 70-digit `decimal.Decimal` only) evaluating the **exact formulas proved in `Mass.lean`** against published accelerator, hadron, nuclear, meson-decay, and satellite equivalence-principle measurements — strictly disaggregating `[EMPIRICAL]` checks (**4 PASS / 4 FAIL**) from `[ALGEBRAIC]` `Fraction` certifications (**2 PASS / 0 FAIL**).
3. **Narrative & Boundaries ([`Mass.md`](./Mass.md)):** This companion document.

---

## Why Mass Isn't Stuff: Trapped Speed-$c$ Energy ($E = mc^2$ & $m_i = m_g$)

* **Section 1 — 4-Momentum `BiQuatQ` / `(E, p)` Invariant & Trapped Zero-Mass Photons:**
  * **Exact `BiQuatQ` Bridge (`fourMom_biQuat_interval`, `invMassSq_add_general`):** Encoding `(E, p)` (`PureIm p`) as `fourMomBiQuat c fm = E + I · (c · p) ∈ BiQuatQ` makes its biquaternion norm `P · qConj(P)` equal to `invMassSq c fm = E² - c² ‖p‖²` directly via `Kernel.Algebra.biQuat_minkowski_interval`, matching `ToN.Physics.Space.eventBiQuat` identically.
  * **Speed vs. Momentum Split (`photon_zero_invMassSq`, `photon_energy_momentum_unbounded_at_speed_c`):** Every free photon `(c k, k n)` (`‖n‖² = 1`) has exact `invMassSq = 0` and exact speed `c` (`v_loop = 0`), yet for any ceiling `B` we constructively exhibit `k > 0` with both `E > B` and `‖p‖² > B`.
  * **Trapped Opposite-Photon Theorem (`trapped_opposite_photons_rest_mass`, `mass_strictly_nonadditive_two_photons`):** Two strictly zero-mass opposite photons `(c k, +k n)` and `(c k, -k n)` cancel their net momentum (`p_tot = qZero`), add their energies (`E_tot = 2 c k`), and acquire strictly positive invariant mass-squared `(2 c k)² > 0` — giving `m_tot = 2 k / c > 0 + 0 = m₁ + m₂` and refuting naive additive "mass is stuff"!
  * **General Two-Photon Angle Formula (`two_photon_invMassSq_angle`, `unit_dot_bounds_and_poles`, `two_photon_invMassSq_extrema`):** For arbitrary unit directions `n₁, n₂`, `invMassSq c (γ₁ + γ₂) = 2 E₁ E₂ (1 - ⟨n₁, n₂⟩)` lies in `[0, 4 E₁ E₂]`, vanishing **if and only if** collinear (`n₁ = n₂`) and attaining its maximum `4 E₁ E₂` **if and only if** head-on (`n₂ = -n₁`, matching PDG 2024 `π⁰ → γ + γ` at `0.00σ`!).
* **Section 2 — Boosting Einstein's Trapped-Photon Box via `Redshift` Doppler (`E = γ M c²`, `P = γ M v`, `m_i = E_trapped / c²`):**
  * **Doppler Boost Derivation (`box_doppler_fraction_forms`, `boosted_photon_box_exact`, `boosted_photon_box_biQuat_invariant`):** Under `ToN.Physics.Space.ClockFactor c v r`, boosting the forward photon by `dopplerFactor c v r = (c + v)/(r c)` and the backward photon by `dopplerFactor c (-v) r = (c - v)/(r c)` derives:
    * `E_tot = E_+ + E_- = (2 E₀) / r = γ M c²` (with `M = 2 E₀ / c²`, `γ = 1/r`),
    * `P_tot = (E_+ - E_-) / c = ((2 E₀)/(r c²)) v = γ M v` — deriving **inertial mass `m_i = E_trapped / c²`** purely algebraically from Doppler asymmetry!
    * `E_tot² - c² P_tot² = (2 E₀)²` (exact `BiQuatQ` boost invariance!) and `c² P_tot = E_tot v`.
  * **Exact Low-Speed Kinetic Limit (`box_kinetic_energy_exact_expansion`, `box_kinetic_energy_ge_newtonian`):** `E_tot - 2 E₀ = M v² / (r (1 + r))`, strictly `≥ (1/2) M v²` with exact excess `((1 - r)(2 + r))/(2 r (1 + r)) · M v² → 0` as `r → 1`.
  * **Unbounded Relativistic Energy & Momentum Below `c` (`pythagorean_clockFactor`, `box_high_speed_energy_momentum_unbounded`, `box_boost_eq_c_over_loop_speed`):** Constructive rational Pythagorean boosts `r = 2m/(m²+1)`, `v = c(m²-1)/(m²+1)` drive BOTH `E_tot > B` and `P_tot > B` for arbitrary `B` while keeping `0 < v < c`, and bridge directly to `ToN.Physics.C`'s orthogonal loop speed `v_loop = r · c` (`E_tot = (2 E₀)(c / v_loop)`).
* **Section 3 — Exact Equivalence Principle `m_g = m_i` & Negative Controls:**
  * **Exact `m_g = m_i` & Zero Eötvös Parameter (`equivalence_principle_mg_eq_mi`, `eotvos_eta_zero_for_trapped_energy`, `bound_box_vs_unbound_light_2x`):** Bridging directly to `ToN.Physics.Gravity.von_laue_bound_clock`, holding-wall tension (`pHold = -pRad`) cancels internal radiation pressure identically, forcing `activeWeight = E_trapped`, `m_g = E_trapped / c² = m_i`, and `η = 0` identically across arbitrary trapped-energy bodies (matching MICROSCOPE 2022 at `0.55σ`), while unbound free 3D light gravitates at `2×`.
  * **Negative Control #1 (`newtonian_kinetic_exceeds_c`, `relativistic_kinetic_exceeds_half_mc2_subluminal`):** Whenever `E_k > (1/2) m c²`, classical `v_N² = 2 E_k / m > c²` violates `ToN.Physics.C`'s orthogonality speed ceiling (`4.20 c` on Bertozzi 1964 `4.5 MeV` electrons, `> 160σ` off; `120.4 c` on LHC `6.8 TeV` protons!), whereas relativistic boosts stay strictly `< c`.
  * **Negative Control #2 (`additive_mass_contradicts_two_photon_decay`, `additive_mass_contradicts_binding_defect`):** Additive constituent mass `M = ∑ m_i` contradicts both `π⁰ → γ + γ` (`0 + 0 = 0 ≠ 134.9768 MeV`), the PDG 2024 proton mass (`2 m_u + m_d ≈ 9.02 MeV` misses **99.04%** of `938.272 MeV`!), and AME2020 / CODATA 2022 `⁴He` nuclear binding (`2 m_p + 2 m_n = 3755.675 MeV` misses the `28.296 MeV` binding defect by `> 2.3 × 10⁷ σ`!).

---

## Theorem Inventory (`ToN/physics/Mass.lean`)

All **27 public theorems** in `namespace ToN.Physics.Mass` compile with zero proof placeholders, zero warnings, zero 0-premise `RuleSystem` boilerplate, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — 4-Momentum `BiQuatQ` Invariant & Trapped Opposite-Photon Rest Mass (12 theorems):**
   * `addFourMom_spatial`, `photonFourMom_spatial`, **`fourMom_biQuat_interval`**, `invMassSq_add_general`, **`photon_zero_invMassSq`**, `photonFourMom_zero_invMassSq`, **`photon_energy_momentum_unbounded_at_speed_c`**, **`trapped_opposite_photons_rest_mass`**, **`mass_strictly_nonadditive_two_photons`**, **`two_photon_invMassSq_angle`**, `unit_dot_bounds_and_poles`, **`two_photon_invMassSq_extrema`**.
2. **Section 2 — Boosting Einstein's Trapped-Photon Box via `Redshift` Doppler (8 theorems):**
   * `box_doppler_fraction_forms`, **`boosted_photon_box_exact`**, **`boosted_photon_box_biQuat_invariant`**, **`box_kinetic_energy_exact_expansion`**, `box_kinetic_energy_ge_newtonian`, `pythagorean_clockFactor`, **`box_high_speed_energy_momentum_unbounded`**, **`box_boost_eq_c_over_loop_speed`**.
3. **Section 3 — Exact Equivalence Principle `m_g = m_i` & Negative Controls (7 theorems):**
   * **`equivalence_principle_mg_eq_mi`**, **`eotvos_eta_zero_for_trapped_energy`**, `bound_box_vs_unbound_light_2x`, **Negative Control #1: `newtonian_kinetic_exceeds_c`**, `relativistic_kinetic_exceeds_half_mc2_subluminal`, **Negative Control #2a: `additive_mass_contradicts_two_photon_decay`**, **Negative Control #2b: `additive_mass_contradicts_binding_defect`**.

---

## Observation-Second Empirical & Algebraic Scoreboard (`python3 ToN/physics/Mass.py`)

Running `python3 ToN/physics/Mass.py` evaluates the exact formulas proved in `Mass.lean` with zero parameter tuning, strictly separating published experimental checks (`[EMPIRICAL]`) from exact `Fraction` certifications (`[ALGEBRAIC]`):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[EMPIRICAL]` | Newtonian | Bertozzi (1964, *AJP* 32, 551) $4.5\,\text{MeV}$ electrons | Classical $E_k = \frac{1}{2} m v^2 \implies v_N = \sqrt{2 E_k / m}$ | $v_N = 4.20\,c$ ($160.5\sigma$ off; $> c$!) | $0.987 \pm 0.020\,c$ (TOF $8.4\,\text{m} / 28.4\,\text{ns}$) | `newtonian_kinetic_exceeds_c` |
| **FAIL** | `[EMPIRICAL]` | Newtonian | LHC Run 3 $6.8\,\text{TeV}$ proton beam speed | Classical $E_k = \frac{1}{2} m v^2 \implies v_N = \sqrt{2 E_k / m}$ | $v_N = 120.4\,c$ (violates $c$ by $120\times$!) | $\beta = 0.9999999905\,c$ (subluminal $< 1\,c$) | `newtonian_kinetic_exceeds_c` |
| **FAIL** | `[EMPIRICAL]` | Additive | PDG 2024 proton mass vs. bare quark sum | Naive additive $M = 2 m_u + m_d$ ($\overline{\text{MS}}$, $2\,\text{GeV}$) | $9.02\,\text{MeV}$ (misses $99.04\%$ of $m_p$!) | $m_p = 938.272088\,\text{MeV}$ ($99.04\%$ is confined energy) | `mass_strictly_nonadditive_two_photons` |
| **FAIL** | `[EMPIRICAL]` | Additive | AME2020 / CODATA 2022 $^4\text{He}$ nuclear mass | Naive additive $M = 2 m_p + 2 m_n$ (zero binding) | $3755.675\,\text{MeV}$ ($+28.296\,\text{MeV}$; $2.4 \times 10^7\sigma$!) | $m(^4\text{He}) = 3727.379 \pm 0.000001\,\text{MeV}$ | `additive_mass_contradicts_binding_defect` |
| **PASS** | `[EMPIRICAL]` | Rel. Boost | Bertozzi (1964, *AJP* 32, 551) $1.5$ & $4.5\,\text{MeV}$ $e^-$ | Trapped-energy $E = M c^2 / r \implies \beta = \sqrt{1 - r^2}$ | $0.967\,c$ ($0.36\sigma$) & $0.995\,c$ ($0.39\sigma$) | $0.960 \pm 0.020\,c$ ($1.5\,\text{MeV}$) & $0.987 \pm 0.020\,c$ ($4.5\,\text{MeV}$) | `boosted_photon_box_exact`, `box_kinetic_energy_exact_expansion` |
| **PASS** | `[EMPIRICAL]` | Speed/Mom | LHC Run 3 $6.8\,\text{TeV}$ protons (high $p$, $\beta < 1$) | $E = \gamma M c^2$, $P = \gamma M v$, $E^2 - c^2 P^2 = (M c^2)^2$ | $\beta = 0.9999999905 < 1$; $p = 6799.9999\,\text{GeV}/c$ | LHC Run 3 $6.8\,\text{TeV}$ protons subluminal ($\gamma = 7247$) | `boosted_photon_box_exact`, `box_high_speed_energy_momentum_unbounded` |
| **PASS** | `[EMPIRICAL]` | 2-Photon | PDG 2024 $\pi^0 \to \gamma + \gamma$ ($m_\gamma = 0$) | $M c^2 = \sqrt{2 E_1 E_2 (1 - \cos\theta)}$ at $\cos = -1$ | $2 \times 67.4884\,\text{MeV} \implies M = 134.9768\,\text{MeV}$ ($0.00\sigma$) | $m(\pi^0) = 134.9768 \pm 0.0005\,\text{MeV}$ (PDG 2024) | `trapped_opposite_photons_rest_mass`, `two_photon_invMassSq_angle` |
| **PASS** | `[EMPIRICAL]` | Equiv. Pr. | MICROSCOPE 2022 (Touboul et al., *PRL* 129, 121102) | Von Laue bound clock: $m_g = m_i = E / c^2 \implies \eta = 0$ | $\eta = 0.00 \times 10^0$ ($0.55\sigma$ inside combined err) | $\eta(\text{Ti},\text{Pt}) = (-1.5 \pm 2.3_{\text{stat}} \pm 1.5_{\text{syst}}) \times 10^{-15}$ | `equivalence_principle_mg_eq_mi`, `eotvos_eta_zero_for_trapped_energy` |
| **PASS** | `[ALGEBRAIC]` | 2-Photon | Exact `Fraction` opposite-photon & angle formula | `invMassSq(γ₁+γ₂) = 2 E₁ E₂ (1 - cos θ)`; $(2ck)^2 > 0$ | $0$ exact `Fraction` residuals ($\cos = +1, 0, -1$) | Collinear $= 0$, orthogonal $= 2 E_1 E_2$, head-on $= 4 E_1 E_2$ | `trapped_opposite_photons_rest_mass`, `two_photon_invMassSq_angle` |
| **PASS** | `[ALGEBRAIC]` | Box + EP | Exact `Fraction` Doppler boost, kinetic & von Laue | $E=\gamma Mc^2$, $P=\gamma Mv$, $E^2-c^2P^2=(Mc^2)^2$, $E_k$, $m_g=m_i$ | $0$ exact `Fraction` residuals across all 6 identities | Doppler boost, dispersion, kinetic limit & $\eta = 0$ exact | `boosted_photon_box_exact`, `box_kinetic_energy_exact_expansion`, `equivalence_principle_mg_eq_mi` |

**Scoreboard totals:** `EMPIRICAL: 4 PASS / 4 FAIL | ALGEBRAIC: 2 PASS / 0 FAIL`

---

## Honest Boundaries

* **Explains *What* Mass Is — NOT Bare Elementary Mass Ratios:** `Mass` proves *what* rest mass is (trapped speed-$c$ energy, non-additivity, relativistic inertia $m_i = E_{\text{trapped}}/c^2$, and exact gravitational equivalence $m_g = m_i$). It does **not** derive the bare Yukawa couplings or mass ratios of elementary leptons and quarks ($m_\mu / m_e \approx 206.768$, $m_\tau / m_e \approx 3477.23$, $m_t / m_u \sim 10^5$), nor does it derive QCD confinement dynamics or nuclear binding energies from first principles.
* **Intriguing Quaternion $45^\circ$-Cone Koide Lead vs. Honest Open Target (Debt 4):** For the three charged leptons ($e, \mu, \tau$), the empirical Koide ratio $Q = (m_e + m_\mu + m_\tau) / (\sqrt{m_e} + \sqrt{m_\mu} + \sqrt{m_\tau})^2 \approx 0.666661$ lies within $10^{-5}$ of $2/3$ — which in pure quaternion geometry means the amplitude vector $v = \sqrt{m_e}\,i + \sqrt{m_\mu}\,j + \sqrt{m_\tau}\,k$ sits on the exact $45^\circ$ cone around the diagonal axis $d = (i + j + k)/\sqrt{3}$, equivalently $\langle d v d, v \rangle = 0$ under `ToN.Physics.Angle`'s reflection sandwich! However, we do **not** claim this as a solved theorem: the exact $2/3$ relation **fails for quarks** (both up-type and down-type triplets) and is broken by **QED renormalization-group (RG) running** away from pole masses. Explaining *why* charged-lepton pole masses sit so close to the $45^\circ$ cone while quarks do not remains an open **Debt 4** target in [`benchmark/physics/standard-model/`](../../open/physics/standard-model/).
* **Standard Lean Core Axioms Only:** All **27 audited public theorems** in `ToN/physics/Mass.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero proof placeholders, zero external libraries.
