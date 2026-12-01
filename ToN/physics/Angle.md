# Angle (`ToN/physics/Angle.{lean,py,md}`)

> **Core claim:** There is **no** fundamental $1/r^2$ law or singular point force to postulate in 3D space — nor are spin-dipole and gravitomagnetic Darwin interactions separate ad-hoc tensors. Two pure 3D geometric laws already inside `Kernel.Algebra` do all the work: (1) **3D sphere solid angle** $\Omega/(4\pi) = (1 - c)/2 = s^2/(2(1+c))$ (for $s = R/r$, $c = \sqrt{1 - s^2}$, $t = \tan(\theta/2) = s/(1+c)$) derives the exact far-field $1/r^2$ scaling $s^2/4 = R^2/(4r^2)$ with exact **positive** remainder $+s^4/(4(1+c)^2) \in [s^4/16, s^4/4]$ ($+R^4/(16 r^4)$ leading as $c \to 1$), stays strictly finite ($0 \le f \le 1/2$, hitting exact $1/2$ half-sky at contact $r = R$ — **zero $1/0$ singularity!**), and forces transparent additive superposition over elementary spins once 2D planar $1/r$ (Kepler's 3rd Law) and opaque macroscopic shadowing (MICROSCOPE 2022 EP & LLR shielding bounds) are falsified; and (2) **one pure unit-quaternion reflection sandwich** $n s_1 n = s_1 - 2\langle n, s_1\rangle n$ unifies **BOTH** the spin/magnetic dipole tensor `(1/2)⟨s₁, s₂⟩ - (3/2)⟨n s₁ n, s₂⟩` (whose octahedral trace vanishes identically, leaving only the $1/r^2$ monopole macroscopically) **AND** Gravity's Darwin gravitomagnetic kernel `ToN.Physics.Gravity.darwinKernel` `(3/2)⟨v₁, v₂⟩ - (1/2)⟨n v₁ n, v₂⟩` (whose octahedral trace is $4\langle v_1, v_2\rangle \ne 0$, surviving spherical averaging)!

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`Angle`** ships as a strict 3-file trio:

1. **Proof ([`Angle.lean`](./Angle.lean)):** Built directly on `Kernel` (`Kernel.Rules`, `Kernel.Algebra`, `Kernel.Analysis`, `Kernel.Conservation`) and [`ToN.Physics.Gravity`](./Gravity.md) (`darwinKernel`), reusing `QuatQ`, `PureIm`, `qAdd`, `qSub`, `qNeg`, `qScale`, `qMul`, `qDot`, `qNorm2`, `qCross`, `qAgree`, `qSpinConj`, `ratPow`, and `Kernel.Rules.RuleSystem` with **zero duplication**, pure Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, and all **65 public theorems** audited via `#print axioms` against Lean's standard core axioms only.
2. **Observation ([`Angle.py`](./Angle.py)):** Dependency-free Python 3 suite (stdlib `fractions.Fraction` + 70-digit `decimal.Decimal` only) evaluating the **exact formulas proved in `Angle.lean`** against published precision experiments and exact algebraic identities — printing a disaggregated Empirical & Algebraic scoreboard (`EMPIRICAL: 2 PASS / 3 FAIL | ALGEBRAIC: 4 PASS / 0 FAIL`) showing all **3 empirical negative controls FAIL decisively** (2D planar $1/r$ on Solar System Kepler's 3rd Law, opaque macroscopic solid-angle area pull on MICROSCOPE 2022 EP, and opaque Le Sage shadowing on Eckhardt 1990 / Murphy 2007 LLR bounds), while **2 empirical tests and 4 exact algebraic suites PASS**.
3. **Narrative & Boundaries ([`Angle.md`](./Angle.md)):** This companion document.

---

## No Fundamental $1/r^2$ Law: Solid Angle & Pure Quaternion Sandwiches

Standard treatments postulate Newton's $1/r^2$ central law (complete with a $1/0$ contact singularity!) and separately introduce the magnetic dipole tensor $3(\hat n \cdot \mathbf{s}_1)(\hat n \cdot \mathbf{s}_2) - \mathbf{s}_1 \cdot \mathbf{s}_2$ and Gravity's Darwin velocity kernel $\mathbf{v}_1 \cdot \mathbf{v}_2 + (\hat n \cdot \mathbf{v}_1)(\hat n \cdot \mathbf{v}_2)$ as unrelated formulas. `Angle.lean` derives all three from pure 3D solid angle and unit-quaternion multiplication:

* **Section 1 — 3D Solid Angle Derives $1/r^2$ With Zero Contact Singularity (Plus Two Sharp Negative Controls):**
  * Using the exact rational half-angle parametrization $t = \tan(\theta/2)$, $\sin\theta = 2t/(1+t^2)$, $\cos\theta = (1-t^2)/(1+t^2)$ (`half_angle_pythagoras`: $\sin^2\theta + \cos^2\theta = 1$), the exact 3D solid-angle sky fraction is `solidAngleFrac t := t² / (1 + t²) = (1 - cos θ)/2` (`solidAngleFrac_eq_half_one_sub_cos`).
  * For a physical sphere of radius $R$ at distance $r \ge R$ with $s = \sin\theta = R/r$ and $c = \cos\theta$ ($c^2 + s^2 = 1$, $0 \le c \le 1$), the exact half-angle tangent is $t = s / (1 + c)$, giving `sphereSolidAngleFrac c := (1 - c)/2 = solidAngleFrac (s / (1 + c)) = s² / (2 (1 + c))` (`sphere_solid_angle_exact`, `sphereSolidAngleFrac_eq_solidAngleFrac`).
  * **Exact POSITIVE far-field $1/r^2$ remainder (`sphereSolidAngleFrac_farField_remainder`, `sphereSolidAngleFrac_farField_pos_and_bounds`):**
    $$\text{sphereSolidAngleFrac}(c) - \frac{s^2}{4} = \frac{s^4}{4(1 + c)^2} > 0, \qquad \frac{s^4}{16} \le \text{sphereSolidAngleFrac}(c) - \frac{s^2}{4} \le \frac{s^4}{4}.$$
    As $c \to 1$ ($r/R \to \infty$), the exact leading correction is strictly positive $+R^4/(16 r^4)$ (at $r/R = 1000$, relative remainder is $+2.500 \times 10^{-7}$), while at exact contact $r = R$ ($s = 1, c = 0$), the remainder hits $+1/4$ and the sky fraction hits exact `1/2`!
  * **Zero contact singularity (`solidAngleFrac_bounds`, `solidAngleFrac_contact`, `sphereSolidAngleFrac_bounds`, `sphereSolidAngleFrac_contact`):** For every $0 \le c \le 1$, $0 \le \text{sphereSolidAngleFrac}(c) \le 1/2$ (and $0 \le \text{solidAngleFrac}(t) < 1$ for all $t \in \mathbb{Q}$) — never blowing up to $\infty$ and saturating smoothly at exact `1/2` (half the sky) at $r = R$.
  * **Dimensional spreading (`fluxDensity_dimensions`, `flux_conserved_d`):** Conserving flux $\Phi$ over a $d$-dimensional sphere forces $d=3 \to \Phi/r^2$, $d=2 \to \Phi/r$, and $d=1$ (collimated tube) $\to \Phi$ (constant).
  * **Negative Control #1 (`planar_2d_const_speed`, `planar_2d_breaks_kepler_third_law`):** A 2D planar-angle $1/r$ force cancels orbital radius identically ($v^2 = k$), giving $T^2 \propto a^2$ instead of Kepler's $T^2 \propto a^3$ — missing Jupiter's orbital period relative to Earth by **56.1%** ($5.203$ vs. $11.862$)!
  * **Negative Control #2 (`opaque_solid_angle_violates_equivalence_principle`, `opaque_hollow_vs_solid_violates_ep`, `opaque_lesage_shadowing_reduces_pull`):** If solid angle acted on *opaque macroscopic surface area* ($R^2$) instead of additive mass ($\rho R^3$), acceleration would scale as $1/(\rho R)$ — giving $\eta = 2(\rho_2 R_2 - \rho_1 R_1)/(\rho_2 R_2 + \rho_1 R_1) \approx +0.879$ on MICROSCOPE 2022's Ti vs. Pt-Rh10 cylinders (falsified by **$> 3 \times 10^{14}\sigma$**!), making hollow spheres fall faster than solid spheres of the same radius, and producing gravitational shadowing $> 2 \times 10^{11}\times$ above Eckhardt (1990, *PRD* 42, 2144) / Murphy et al. (2007) Lunar Laser Ranging bound $|h| \le 1.0 \times 10^{-22}\,\text{m}^2/\text{kg}$.
  * **Positive Resolution (`transparent_superposition_satisfies_ep`):** Transparent additive superposition over $N$ elementary spins ($F = N a_0 / r^2$, $M = N m_0$) cancels $N$ identically ($a = a_0 / (m_0 r^2)$, $\eta = 0$), matching Kapner et al. (2007, *PRL* 98, 021101) Eöt-Wash ($|\alpha| < 1$ at $\lambda = 56\,\mu\text{m}$, 95% CL), MICROSCOPE 2022 ($0.55\sigma$), and 3D Kepler's 3rd Law ($0.06\%$).
* **Section 2 — Pure Unit-Quaternion Products & Reflection Sandwiches (`n s n`):**
  * For any two pure 3D imaginary quaternions `s₁, s₂` (`PureIm`), the direct Hamilton product `qMul s₁ s₂` packs **both** radial alignment (`-qDot s₁ s₂ = -(2 qAgree s₁ s₂ - 1) = -cos θ`) in the scalar slot and perpendicular torque (`qCross s₁ s₂ = sin θ · û`) in the imaginary slot (`pureIm_qMul_decomp`), preserving `‖s₁ · s₂‖² = ‖s₁‖² ‖s₂‖²` (`pureIm_qMul_norm2`).
  * Defining the reflection sandwich `qReflect n s := (n · s) · n` (the exact negative of `180°` conjugation `-qSpinConj n s`, `qReflect_eq_neg_qSpinConj`), for any unit separation `n` (`PureIm n`, `‖n‖² = 1`):
    * Preserves 3D space (`qReflect_pureIm`),
    * Exact closed form `qReflect n s = s - 2 ⟨n, s⟩ n` (`qReflect_closed_form`),
    * Exact involution `qReflect n (qReflect n s) = s` (`qReflect_involutive`),
    * Exact 3D isometry `‖qReflect n s‖² = ‖s‖²` (`qReflect_preserves_norm`),
    * Exact inner product `⟨n s₁ n, s₂⟩ = ⟨s₁, s₂⟩ - 2 ⟨n, s₁⟩ ⟨n, s₂⟩` (`qDot_qReflect`), flipping `n ↦ -n` while fixing every transverse vector `s ⊥ n` (`qReflect_axial_and_perp`).
* **Section 3 — Unifying Spin-Dipole AND Gravity's Darwin Kernel From ONE Quaternion Sandwich:**
  * Define the unified two-weight sandwich family `sandwichKernel α β a b n := α ⟨a, b⟩ + β ⟨n a n, b⟩`.
  * **Spin / Magnetic Dipole (`dipoleTensor_eq_quaternion_sandwich`, `dipoleTensor_eq_sandwichKernel`):** Choosing `(α, β) = (1/2, -3/2)` reproduces the exact 3D dipole tensor `3 ⟨n, s₁⟩ ⟨n, s₂⟩ - ⟨s₁, s₂⟩`! It flips pure-angle sign from **`+2`** (head-to-tail attraction, `dipoleTensor_head_to_tail`) to **`-1`** (side-by-side repulsion, `dipoleTensor_side_by_side`), vanishes identically at the **Magic Angle** `3 ⟨n, s⟩² = ‖s‖²` (`arccos(1/√3) = 54.7356°`, `dipoleTensor_magic_angle`), and sums identically to **`0`** over the 3 orthogonal axes `qI, qJ, qK`, all 6 signed axes `±qI, ±qJ, ±qK`, and unpolarized 6-axis spin distributions (`dipoleTensor_octahedral_axes_sum`, `dipoleTensor_six_axes_sum`, `dipoleTensor_unpolarized_six_spins_zero`).
  * **Gravity's Darwin Bridge — Paying Down `Gravity` Debt (`darwinKernel_eq_quaternion_sandwich`, `darwinKernel_eq_sandwichKernel`):** Swapping the exact same two weights to `(α, β) = (3/2, -1/2)` reproduces **`ToN.Physics.Gravity.darwinKernel v₁ v₂ n`** (`⟨v₁, v₂⟩ + ⟨n, v₁⟩⟨n, v₂⟩`) IDENTICALLY!
  * **Why Dipole Cancels Macroscopically While Darwin Survives (`sandwichKernel_octahedral_trace`, `dipole_vs_darwin_octahedral_trace`):** Summing `sandwichKernel α β` over the 3 orthogonal axes equals `(3α + β) ⟨a, b⟩`: for Dipole, `3(1/2) - 3/2 = 0` (exact isotropic cancellation); for Darwin, `3(3/2) - 1/2 = 4` (strictly nonzero isotropic trace)!
* **Section 4 — Short-Range Angular Harmonics Turn-On:**
  * For angular ratio `ε = R/r`, higher angular powers (`ε³` dipole, `ε⁵` quadrupole, `ε⁶` Van der Waals) obey the strict far-field hierarchy `ε⁶ < ε⁵ < ε³ < ε²` (`harmonic_dipole_quad_vdw_hierarchy`, with exact relative suppression `ε^{k-2}`, `harmonic_ratio_exact`, `vdw_far_field_suppression`: `≤ 10⁻¹²` at `r ≥ 1000 R`), yet all surge to exact `O(1) = 1` at contact `r = R` (`harmonic_contact_turn_on`).

---

## Theorem Inventory (`ToN/physics/Angle.lean`)

All **65 public theorems** in `namespace ToN.Physics.Angle` compile with zero proof placeholders, zero warnings, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — 3D Solid Angle, Zero Singularity, Dimensional Spreading & Negative Controls (20 theorems):**
   * `one_add_sq_pos`, `half_angle_pythagoras`, `solidAngleFrac_eq_half_one_sub_cos`, `sphere_solid_angle_exact`, **`sphereSolidAngleFrac_eq_solidAngleFrac`**, **`sphereSolidAngleFrac_farField_remainder`**, **`sphereSolidAngleFrac_farField_pos_and_bounds`**, `solidAngleFrac_bounds`, **`sphereSolidAngleFrac_bounds`**, `solidAngleFrac_contact`, **`sphereSolidAngleFrac_contact`**.
   * **`fluxDensity_dimensions`**, `flux_conserved_d`.
   * **Negative Control #1:** `planar_2d_const_speed`, **`planar_2d_breaks_kepler_third_law`**.
   * **Negative Control #2:** `opaqueAccel_simplified`, **`opaque_solid_angle_violates_equivalence_principle`**, `opaque_hollow_vs_solid_violates_ep`, **`opaque_lesage_shadowing_reduces_pull`**, **`transparent_superposition_satisfies_ep`**.
2. **Section 2 — Pure Unit-Quaternion Products & Reflection Sandwiches (11 theorems):**
   * `qDot_eq_two_qAgree_sub_one`, **`pureIm_qMul_decomp`**, `pureIm_qMul_norm2`.
   * `qReflect_eq_neg_qSpinConj`, `qReflect_pureIm`, `qReflect_closed_form_general`, **`qReflect_closed_form`**, **`qReflect_involutive`**, **`qReflect_preserves_norm`**, **`qDot_qReflect`**, `qReflect_axial_and_perp`.
3. **Section 3 — Unifying Spin-Dipole & Gravity's Darwin Coupling (16 theorems):**
   * `dipoleTensor_symm`, `dipoleTensor_antipodal_n`, `dipoleTensor_rot_invariant`, **`dipoleTensor_eq_quaternion_sandwich`**, `dipoleTensor_eq_sandwichKernel`.
   * `dipoleTensor_head_to_tail`, `dipoleTensor_side_by_side`, **`dipoleTensor_magic_angle`**, `dipoleTensor_angle_sign_flip`.
   * **`dipoleTensor_octahedral_axes_sum`**, `dipoleTensor_six_axes_sum`, `dipoleTensor_unpolarized_six_spins_zero`.
   * **`darwinKernel_eq_quaternion_sandwich`**, `darwinKernel_eq_sandwichKernel`, **`sandwichKernel_octahedral_trace`**, **`dipole_vs_darwin_octahedral_trace`**.
4. **Section 4 — Short-Range Angular Harmonics Turn-On (5 theorems):**
   * `harmonic_ratio_exact`, `harmonic_strict_step`, **`harmonic_dipole_quad_vdw_hierarchy`**, **`harmonic_contact_turn_on`**, `vdw_far_field_suppression`.
5. **Section 5 — Unified with `Kernel.Rules` (`angleRuleSystem`) (13 theorems):**
   * `AngleJudgment`, `AngleRuleId`, `angleRuleSystem : Kernel.Rules.RuleSystem AngleJudgment`, **`angleRuleSystem_sound`**, all 6 `angleRuleSystem_*_derives` lemmas, and strict `Kernel.Rules.Independent` proofs for all 6 rules (**`angleRuleSystem_solidAngleFarField_independent`**, **`angleRuleSystem_planar2DBreaksKepler_independent`**, **`angleRuleSystem_opaqueViolatesEP_independent`**, **`angleRuleSystem_quaternionReflection_independent`**, **`angleRuleSystem_sandwichUnifiesDipoleDarwin_independent`**, **`angleRuleSystem_harmonicHierarchy_independent`**).

---

## Observation-Second Empirical & Algebraic Scoreboard (`python3 ToN/physics/Angle.py`)

Running `python3 ToN/physics/Angle.py` evaluates the exact formulas proved in `Angle.lean` with zero parameter fitting (**`EMPIRICAL: 2 PASS / 3 FAIL | ALGEBRAIC: 4 PASS / 0 FAIL`**):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[EMPIRICAL]` | 2D Planar | Solar System Kepler 3rd Law (Earth/Jupiter) | 2D planar angle $1/r \implies v^2 = k$, $T^2 \propto a^2$ | $T_J/T_E = 5.203$ ($56.1\%$ miss!) | $T_J/T_E = 11.862$ (3D solid angle: $11.869$) | `planar_2d_const_speed`, `planar_2d_breaks_kepler_third_law` |
| **FAIL** | `[EMPIRICAL]` | Opaque EP | MICROSCOPE 2022 EP (Touboul et al., Ti/Pt) | Opaque area $R^2$ / mass $\rho R^3 \implies a \propto 1/(\rho R)$ | $\eta = +0.879$ ($3.2 \times 10^{14}\sigma$ off!) | $\eta = (-1.5 \pm 2.75) \times 10^{-15}$ | `opaque_solid_angle_violates_equivalence_principle`, `opaque_hollow_vs_solid_violates_ep` |
| **FAIL** | `[EMPIRICAL]` | Shadowing | LLR shielding (Eckhardt 1990; Murphy 2007) | Opaque Le Sage occluder: $(1 - f)\Phi < \Phi$ | $h \sim 2.1 \times 10^{-11}\,\text{m}^2/\text{kg}$ ($2.1 \times 10^{11}\times$ over LLR!) | $\|h\| \le 1.0 \times 10^{-22}\,\text{m}^2/\text{kg}$ (LLR; eclipse $< 10^{-16}$) | `opaque_lesage_shadowing_reduces_pull` |
| **PASS** | `[EMPIRICAL]` | Short $1/r^2$ | Eöt-Wash 2007 (Kapner et al., PRL 98) | 3D solid-angle flux: exact $1/r^2$ ($\alpha = 0$) | $\|\alpha\| = 0.0$ at $\lambda = 56\,\mu\text{m}$ | $\|\alpha\| < 1.0$ at $\lambda = 56\,\mu\text{m}$ (95% CL) | `sphereSolidAngleFrac_farField_remainder`, `fluxDensity_dimensions` |
| **PASS** | `[EMPIRICAL]` | EP & Kepler | MICROSCOPE 2022 EP & 3D Kepler 3rd Law | Transparent 3D superposition ($N a_0/r^2 \implies \eta = 0$) | $\eta = 0$ ($0.55\sigma$); $T_J/T_E = 11.869$ | $\eta = (-1.5 \pm 2.75) \times 10^{-15}$; $T_J/T_E = 11.862$ ($0.06\%$) | `transparent_superposition_satisfies_ep`, `fluxDensity_dimensions` |
| **PASS** | `[ALGEBRAIC]` | SolidAngle | Exact sphere contact ($1/2$) & $+R^4/(16 r^4)$ | `sphereSolidAngleFrac(c) = (1 - c)/2`, $c = \sqrt{1-(R/r)^2}$ | Contact $= 0.5$ exact; $r/R = 1000$ rel.rem $= +2.500 \times 10^{-7}$ | Exact positive $+s^4/(4(1+c)^2) \in [s^4/16, s^4/4]$ | `sphereSolidAngleFrac_farField_remainder`, `sphereSolidAngleFrac_farField_pos_and_bounds`, `sphereSolidAngleFrac_contact` |
| **PASS** | `[ALGEBRAIC]` | MagicAngle | Magic angle $\arccos(1/\sqrt{3})$ & 6-axis trace | `dipoleTensor = 3(n.s1)(n.s2) - (s1.s2)` | $\theta = 54.7356^\circ \implies \|D\| < 10^{-65}$; $+2/-1$; sum $= 0$ | Exact null at $54.7356^\circ$; head $+2$, side $-1$, iso $0$ | `dipoleTensor_angle_sign_flip`, `dipoleTensor_magic_angle`, `dipoleTensor_six_axes_sum` |
| **PASS** | `[ALGEBRAIC]` | Sandwich | Exact `Fraction` reflection, Dipole & Darwin | $n s n \implies$ Dipole $(1/2,-3/2)$ & Darwin $(3/2,-1/2)$ | $0$ exact `Fraction` residuals across 4 $S^2$ axes; tr $= 0$ vs $4$ | Dipole & `Gravity.darwinKernel` unified by one sandwich | `qReflect_closed_form`, `dipoleTensor_eq_quaternion_sandwich`, `darwinKernel_eq_quaternion_sandwich` |
| **PASS** | `[ALGEBRAIC]` | Harmonics | Short-range angular harmonic turn-on | $\varepsilon = R/r$: monopole $\varepsilon^2$, dip $\varepsilon^3$, quad $\varepsilon^5$, vdW $\varepsilon^6$ | At $r=1000R$: $\text{vdW/mono} = 10^{-12}$; at $r=R$: all surge to $1.0$ | Exact power hierarchy suppressed far, $O(1)$ at contact | `harmonic_dipole_quad_vdw_hierarchy`, `harmonic_contact_turn_on`, `vdw_far_field_suppression` |

---

## Honest Boundaries

* **Does NOT Claim to Derive the Strong Nuclear Force, Yukawa Screening, or QCD Color Dynamics:** Section 4 proves purely algebraic power-law turn-on of multipole angular harmonics $(R/r)^k$ ($k = 2, 3, 5, 6$ — dipole, quadrupole, Van der Waals / London dispersion) at $r \to R$. It deliberately does **not** claim to derive exponential Yukawa meson screening $e^{-r/R_0}/r$, $SU(3)$ color confinement, asymptotic freedom, or nuclear binding energies — those remain open targets in [`benchmark/physics/standard-model/`](../../open/physics/standard-model/).
* **Static Geometry Only — Finite-Speed-$c$ Waves & Retardation Belong to the Wave Pillar:** Solid angle and the reflection sandwich `n s n` explain *why* 3D static fluxes scale as $1/r^2$ without contact singularities and *why* Spin-Dipole and Gravity's Darwin coupling share the same pure quaternion algebra, but they do **not** yet derive finite wave speed $c$, Poynting radiation, Heaviside rod contraction, or why Spin-2 gravity is strictly attractive while Spin-1 electromagnetism has opposite-sign charges. Those belong to the companion wave/field FAQ (`Waves`) and downstream `kernel/Force.lean`.
* **Microscopic Coupling Constants Remain External:** Transparent additive superposition explains why gravitational acceleration is universal ($\eta = 0$), not the numerical value of Newton's constant $G$, the fine-structure constant $\alpha$, or elementary particle masses.
* **Standard Lean Core Axioms Only:** All **65 audited public theorems** in `ToN/physics/Angle.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero proof placeholders, zero external libraries.
