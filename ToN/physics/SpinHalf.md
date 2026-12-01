# SpinHalf (`ToN/physics/SpinHalf.{lean,py,md}`)

> **Core claim:** Spin-1/2's famous "$720^\circ$ return" is **not** a mystical extra dimension — it is the exact `2:1` algebraic double cover **`SU(2) → SO(3)`** already sitting inside `Kernel.Algebra.QuatQ`! Built purely on `Kernel` (zero cross-FAQ imports!), two exact theorems dissolve both spinor rotation and Pauli exclusion: (1) every unit quaternion `u` (`‖u‖² = 1`) acts as a right-handed `SO(3)` rotation via the quadratic sandwich `qSpinConj u v = u v ū` (preserving `PureIm`, `qNorm2`, `qDot`, `qAgree`, and `qCross`), which is identically **sign-blind** (`qSpinConj (-u) v = qSpinConj u v`, kernel `{+1, -1}`, globally exact `2:1`), whereas Spin-1/2 spinors transform linearly (`ψ ↦ u · ψ`) — so composing two `180°` turns (`n² = -1`) or three `120°` diagonal twists (`t³ = -1`, `t = (1+i+j+k)/2`) returns every Spin-1 vector at `360°` while **flipping every Spin-1/2 spinor to `-ψ`** and returning to `+ψ` only at `720°` (`n⁴ = t⁶ = +1`, matching Rauch et al. 1975 at `1.11σ` & Werner et al. 1975 at `0.20σ`, while falsifying Spin-1 at `93.6σ`!); and (2) **exchange antisymmetry** (`ψ(b, a) = -ψ(a, b)`) forces **`ψ(a, a) = 0`** identically (**Pauli Exclusion Principle**), realized constructively by 2-state Slater determinants and generating the spin-doubled atomic shell capacities `∑_{l=0}^{n-1} 2(2l+1) = 2 n²` (`2, 8, 18, 32`) & exact Periodic Table noble-gas closures (`He=2, Ne=10, Ar=18, Kr=36, Xe=54, Rn=86`)!

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`SpinHalf`** ships as a strict 3-file trio:

1. **Proof ([`SpinHalf.lean`](./SpinHalf.lean)):** Pure **`Kernel`-only** module (zero cross-FAQ imports!) built directly on `Kernel.Algebra` (`QuatQ`, `qSpinConj`, `qPow`, `qCross`, `qDot`, `qAgree`, `IsPureUnitIm`), pure Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, zero boilerplate 0-premise `RuleSystem` theater, and all **22 public theorems** audited via `#print axioms` against Lean's standard core axioms only.
2. **Observation ([`SpinHalf.py`](./SpinHalf.py)):** Dependency-free Python 3 suite (stdlib `fractions.Fraction` + 70-digit `decimal.Decimal` only) evaluating the **exact formulas proved in `SpinHalf.lean`** against published neutron-interferometry `4π` experiments (Rauch 1975, Werner 1975) and Periodic Table closed-shell structure — strictly disaggregating `[EMPIRICAL]` checks (**3 PASS / 2 FAIL**) from `[ALGEBRAIC]` `Fraction` certifications (**2 PASS / 0 FAIL**).
3. **Narrative & Boundaries ([`SpinHalf.md`](./SpinHalf.md)):** This companion document.

---

## Why Spin-1/2 Needs $720^\circ$ (`SU(2) → SO(3)`) & Pauli Exclusion

* **Section 1 — Exact `SU(2) → SO(3)` Double Cover in `QuatQ` (`360° → -1`, `720° → +1`):**
  * **Exact Sign Blindness & Exact `SO(3)` Automorphism (`spin1_sign_blind`, `qSpinConj_mul_hom`, `qSpinConj_add`, `qSpinConj_scale`, `qSpinConj_is_exact_so3`):** For EVERY `u, v`, `qSpinConj (-u) v = qSpinConj u v`; whenever `qNorm2 u = 1`, `qSpinConj u` preserves `PureIm`, `qNorm2`, `qDot`, `qAgree`, AND right-handed `qCross` (`det = +1` in `SO(3)`!).
  * **Exact Double-Cover Kernel & Global 2:1 Fiber (`double_cover_kernel_iff`, `double_cover_exact_two_to_one`):** For unit quaternions `u, u₁, u₂`, `qSpinConj u = id` on `Im(ℍ)` **if and only if** `u = ±1`, and `qSpinConj u₁ = qSpinConj u₂` on `Im(ℍ)` **if and only if** `u₁ = ±u₂`.
  * **Exact Rational `360° → -1` & `720° → +1` Witnesses (`spin_half_360_flips_720_returns`, `twist120_360_flips_720_returns`, `spin1_double_angle_z`, `rot345_double_angle_witness`):**
    * Arbitrary unit axis `n` (`IsPureUnitIm n`, `180°` spatial rotation): `n² = -1` (`360°`) fixes every Spin-1 vector while negating every nonzero Spin-1/2 spinor (`n² · ψ = -ψ ≠ ψ`), and `n⁴ = +1` (`720°`) restores `ψ`.
    * Exact `120°` diagonal twist `twist120 = (1 + i + j + k)/2`: cycles `i → j → k → i` with `t³ = -1` (`360°`) and `t⁶ = +1` (`720°`)!
    * Exact rational double-angle law `u = c + s k` (`c² + s² = 1`, witnessed by `rot345K = 3/5 + (4/5) k`): Spin-1 rotates by exact `(c² - s², 2 c s) = (-7/25, 24/25)` — literally twice the half-angle of Spin-1/2!
  * **Negative Control #1 (`spin1_cannot_flip_at_360`):** Because `qSpinConj (-1) v = v`, NO Spin-1 vector model can ever produce a `360°` phase reversal (`v ↦ -v`), falsifying Spin-1 against Rauch et al. (1975, *Phys. Lett. A* 54, 425: `715.8° ± 3.8°`) by **`93.6σ`**!
* **Section 2 — Algebraic Antisymmetry, Slater Determinants & Pauli Exclusion Principle:**
  * **Pauli Exclusion & Exact Symmetry Split (`swapPair_involution`, `pauli_exclusion_exact`, `pauli_exclusion_rat`, `two_body_sym_antisym_decomp`):** Any antisymmetric two-fermion state (`ψ(b, a) = -ψ(a, b)`) forces **`ψ(a, a) = qZero`** identically; every two-body state splits uniquely into `ψ_S + ψ_A` with `ψ_A(a, a) = qZero`.
  * **2-State Slater Determinant (`slaterDet2_properties`, `slaterDet2_nonvanishing_witness`):** `slaterDet2 ψ₁ ψ₂ (a, b) = ψ₁ a · ψ₂ b - ψ₁ b · ψ₂ a` is exchange-antisymmetric, vanishes identically if `a = b` OR `ψ₁ = ψ₂`, and is constructively nonzero (`= 1`) on distinct orthogonal orbitals.
  * **Negative Control #2 (`bosonic_symmetric_allows_collapse`):** Symmetric products `symProd2 φ (a, b) = φ a · φ b` have `symProd2 φ (a, a) = 1 ≠ 0` when `φ a = 1`, permitting unlimited bosonic ground-state collapse into `n = 1`!
  * **Atomic Shell Spin-Doubling (`sumOdd_eq_sq`, `sumShellCap_eq_shellCapacity`, `atomic_shells_and_noble_gases`):** Inductively proves `∑_{l=0}^{n-1} (2 l + 1) = n²` and `∑_{l=0}^{n-1} 2(2 l + 1) = 2 n²` (`2, 8, 18, 32`), reproducing all 6 noble-gas shell closures (`He=2, Ne=10, Ar=18, Kr=36, Xe=54, Rn=86`), while spinless `n²` filling (`[1, 5, 9, 18]`) misses every single noble gas (`0/4`)!

---

## Theorem Inventory (`ToN/physics/SpinHalf.lean`)

All **22 public theorems** in `namespace ToN.Physics.SpinHalf` compile with zero proof placeholders, zero warnings, zero 0-premise `RuleSystem` boilerplate, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Exact `SU(2) → SO(3)` Double Cover & Negative Control #1 (12 theorems):**
   * **`spin1_sign_blind`**, `qSpinConj_mul_hom`, `qSpinConj_add`, `qSpinConj_scale`, **`qSpinConj_is_exact_so3`**, **`double_cover_kernel_iff`**, **`double_cover_exact_two_to_one`**, **`spin_half_360_flips_720_returns`**, **`twist120_360_flips_720_returns`**, **`spin1_double_angle_z`**, `rot345_double_angle_witness`, **Negative Control #1: `spin1_cannot_flip_at_360`**.
2. **Section 2 — Algebraic Antisymmetry, Slater Determinants, Pauli Exclusion & Atomic Shells (10 theorems):**
   * `swapPair_involution`, **`pauli_exclusion_exact`**, `pauli_exclusion_rat`, `two_body_sym_antisym_decomp`, **`slaterDet2_properties`**, `slaterDet2_nonvanishing_witness`, **Negative Control #2: `bosonic_symmetric_allows_collapse`**, **`sumOdd_eq_sq`**, **`sumShellCap_eq_shellCapacity`**, **`atomic_shells_and_noble_gases`**.

---

## Observation-Second Empirical & Algebraic Scoreboard (`python3 ToN/physics/SpinHalf.py`)

Running `python3 ToN/physics/SpinHalf.py` evaluates the exact formulas proved in `SpinHalf.lean` with zero parameter tuning, strictly separating published experimental checks (`[EMPIRICAL]`) from exact `Fraction` certifications (`[ALGEBRAIC]`):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[EMPIRICAL]` | Spin-1 | Rauch et al. (1975, *PLA* 54, 425) neutron $4\pi$ | Spin-1 vector `qSpinConj(-1)=+1` $\implies 360^\circ$ period | $360.0^\circ$ ($93.6\sigma$ off; cannot flip at $360^\circ$!) | $715.8 \pm 3.8^\circ$ (Rauch 1975); Werner 1975 $4\pi = 62 \pm 2\,\text{G}$ | `spin1_sign_blind`, `spin1_cannot_flip_at_360` |
| **FAIL** | `[EMPIRICAL]` | Spinless | Periodic Table noble-gas closed shells (He..Kr) | Spinless $n^2$ filling (or bosonic $n = 1$ collapse) | Closures $[1, 5, 9, 18]$ ($0/4$ match; misses all!) | Observed noble gases: $\text{He}=2, \text{Ne}=10, \text{Ar}=18, \text{Kr}=36$ | `bosonic_symmetric_allows_collapse`, `atomic_shells_and_noble_gases` |
| **PASS** | `[EMPIRICAL]` | $SU(2)$ $720^\circ$ | Rauch et al. (1975, *PLA* 54, 425) interferometry | Spin-1/2 $SU(2)$ cover: $u_{360}=-1, u_{720}=+1$ ($720^\circ$) | $720.0^\circ$ ($1.11\sigma$; sign flip at $360^\circ$) | $715.8 \pm 3.8^\circ$ observed precession period | `double_cover_kernel_iff`, `spin_half_360_flips_720_returns` |
| **PASS** | `[EMPIRICAL]` | $SU(2)$ $4\pi$ | Werner et al. (1975, *PRL* 35, 1053) neutron $4\pi$ | Spin-1/2 $4\pi$ ($720^\circ$) magnetic precession period | $\Delta B(4\pi) = 62.4\,\text{G}$ ($0.20\sigma$; $0.64\%$ diff) | $\Delta B = 62 \pm 2\,\text{G}$ ($\sim 1\%$ match to $720^\circ / 4\pi$) | `spin_half_360_flips_720_returns`, `twist120_360_flips_720_returns` |
| **PASS** | `[EMPIRICAL]` | Pauli | Periodic Table closed shells (He, Ne, Ar, Kr..Rn) | Antisymmetry $\psi(a,a)=0$ + Spin-1/2 doublet $2 n^2$ | $2 n^2 = [2,8,18,32]$; $Z = [2,10,18,36,54,86]$ ($6/6$) | Exact Periodic Table noble gases He..Rn ($6/6$ match) | `pauli_exclusion_exact`, `sumShellCap_eq_shellCapacity`, `atomic_shells_and_noble_gases` |
| **PASS** | `[ALGEBRAIC]` | $SU(2)\!\to\!SO(3)$ | Exact `Fraction` double cover, $t^3=-1, t^6=+1$, 3-4-5 | `qSpinConj(-u)=qSpinConj(u)`, $n^2=-1, n^4=+1, t^3=-1, t^6=+1$ | $0$ exact `Fraction` residuals across $SO(3)$ & $360/720$ | Sign-blind $SO(3)$, $360\to-1$ flip & $720\to+1$ return exact | `qSpinConj_is_exact_so3`, `spin_half_360_flips_720_returns`, `twist120_360_flips_720_returns`, `rot345_double_angle_witness` |
| **PASS** | `[ALGEBRAIC]` | Pauli+Det | Exact `Fraction` Pauli $\psi(a,a)=0$, Slater & sum $2n^2$ | `det2(b,a)=-det2(a,b)`, `det2(a,a)=0`, $\sum 2(2l+1)=2n^2$ | $0$ exact `Fraction` residuals (`det2 = 1` on distinct states) | Antisymmetry, Pauli vanishing & shell sum $2n^2$ exact | `pauli_exclusion_exact`, `slaterDet2_properties`, `sumShellCap_eq_shellCapacity` |

**Scoreboard totals:** `EMPIRICAL: 3 PASS / 2 FAIL | ALGEBRAIC: 2 PASS / 0 FAIL`

---

## Honest Boundaries

* **Explains Geometric `SU(2) → SO(3)` Double Cover & Algebraic Pauli Exclusion — NOT the Relativistic Spin-Statistics Theorem:** `SpinHalf` rigorously proves BOTH (a) why Spin-1/2 spinors in `QuatQ` flip sign at `360°` and return at `720°` (`SU(2) → SO(3)` exact 2:1 double cover), AND (b) why exchange antisymmetry (`ψ(b, a) = -ψ(a, b)`) forces Pauli exclusion (`ψ(a, a) = 0`) and spin-doubled atomic shells (`2 n²`). However, it does **not** yet prove the full relativistic **Spin-Statistics Theorem** (Pauli 1940, Lüders–Zumino / Streater–Wightman) that forces half-integer spin fields to obey *anticommutation* (exchange antisymmetry) and integer spin fields to obey *commutation* (exchange symmetry) from Lorentz invariance, positive-energy spectrum, and spacelike QFT microcausality. Closing the dynamical link between `360° → -1` rotation and two-particle exchange remains honestly open in **Debt 4** ([`benchmark/physics/standard-model/`](../../open/physics/standard-model/)).
* **Madelung `(n + l)` Subshell Ordering Is External Atomic Dynamics:** While `SpinHalf` derives the exact principal shell capacity `∑_{l=0}^{n-1} 2(2 l + 1) = 2 n²` (`2, 8, 18, 32`) from spin doubling and `2l + 1` angular sublevels, the specific multi-electron Coulomb-screening energy ordering (Madelung's `n + l` rule placing `4s` below `3d` for `Ar = 18` and `Kr = 36`) comes from multi-electron Hartree–Fock / Schrödinger screening rather than pure `SU(2)` group theory alone.
* **Standard Lean Core Axioms Only:** All **22 audited public theorems** in `ToN/physics/SpinHalf.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` (or no axioms at all!) — zero custom axioms, zero proof placeholders, zero external libraries.
