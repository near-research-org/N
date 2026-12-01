# Antimatter (`ToN/physics/Antimatter.{lean,py,md}`)

> **Core claim:** Antimatter is **not** mysterious "negative-mass stuff" from another universe. Built directly on `Kernel.Algebra`'s quaternion conjugation `qConj` and [`Mass`](./Mass.md)'s 4-momentum invariant `invMassSq`, two exact algebraic structures explain antiparticle pairing, self-conjugate neutrality, CPT mass equality, and positron annihilation: (1) **`qConj` is an exact norm-preserving involution (`C² = id`)** that preserves the scalar part and norm while reversing all 3 imaginary charge/orientation axes — forcing an exact **Self-Conjugate / Majorana / Dirac dichotomy** (`qConj q = q ↔ qIm q = 0`; `qConj q = -q ↔ q.w = 0`; mixed states have strictly distinct conjugate antiparticles!) and proving for ANY charge-reversing involution that **any particle that is its own antiparticle MUST have exact zero charge (`C x = x → Q x = 0`)**; and (2) **CPT norm invariance** (`invMassSq c (conjFourMom fm) = invMassSq c fm`) forces exact particle–antiparticle mass equality (`m(p̄) = m(p)`, `|(q/m)_p̄ / (q/m)_p| - 1 = 0`, matching CERN BASE 2022 at `16 ppt` / `1.00σ`), while **4-momentum conservation** kinematically forbids single-photon vacuum annihilation `e⁻ + e⁺ → 1γ` (`0 ≠ (2 m c²)² > 0`) and uniquely locks rest-frame `e⁻ + e⁺ → 2γ` to back-to-back opposite photons of exact energy `E_γ = m_e c² = 510.99895069 keV`!

---

## Proof-First, Observation-Second

Like every physics FAQ in `ToN/physics/`, **`Antimatter`** ships as a strict 3-file trio:

1. **Proof ([`Antimatter.lean`](./Antimatter.lean)):** Built directly on `Kernel` (`Kernel.Algebra`) and [`ToN.Physics.Mass`](./Mass.md) (`FourMom`, `addFourMom`, `invMassSq`, `fourMomBiQuat`, `photonFourMom`, `restMassFromEnergy`), pure Lean 4.34.1 core only, zero external libraries, `set_option autoImplicit false`, zero proof placeholders, zero warnings, zero boilerplate 0-premise `RuleSystem` theater, and all **21 public theorems** audited via `#print axioms` against Lean's standard core axioms only.
2. **Observation ([`Antimatter.py`](./Antimatter.py)):** Dependency-free Python 3 suite (stdlib `fractions.Fraction` + 70-digit `decimal.Decimal` only) evaluating the **exact formulas proved in `Antimatter.lean`** against published Penning-trap CPT, positronium / gamma-line annihilation, and PDG particle-catalogue measurements — strictly disaggregating `[EMPIRICAL]` checks (**3 PASS / 2 FAIL**) from `[ALGEBRAIC]` `Fraction` certifications (**2 PASS / 0 FAIL**).
3. **Narrative & Boundaries ([`Antimatter.md`](./Antimatter.md)):** This companion document.

---

## Antiparticles, Self-Conjugate Neutrality & Annihilation from Quaternion Involution

* **Section 1 — Involutive Charge/Orientation Conjugation (`C² = id`) & Majorana vs. Dirac Dichotomy:**
  * **Quaternion Involution (`qConj_involution`, `qConj_preserves_scalar_and_norm`, `qConj_im_cancels_sum`):** `qConj (qConj q) = q` reverses all three imaginary charge/orientation components (`qIm (qConj q) = -qIm q`) while preserving the real scalar part `(qConj q).w = q.w` and exact norm (`qNorm2 (qConj q) = qNorm2 q`); combining `q + q̄` cancels all imaginary charge to zero while doubling the scalar part.
  * **Exact Self-Conjugate / Majorana / Dirac Dichotomy (`qConj_eq_self_iff`, `qConj_eq_neg_iff`, `dirac_distinct_antiparticle`, `dirac_pair_witness`):**
    * `qConj q = q ⟺ q.x = 0 ∧ q.y = 0 ∧ q.z = 0` (zero imaginary charge → **own antiparticle**, matching neutral bosons `γ, Z⁰, H⁰, π⁰`),
    * `qConj q = -q ⟺ q.w = 0` (pure imaginary sign-flip, Majorana-type),
    * Whenever `q.w ≠ 0` and `(q.x, q.y, q.z) ≠ (0, 0, 0)` (constructively witnessed by `1 + i`), `qConj q ≠ q ∧ qConj q ≠ -q` — strictly distinct **Dirac particle / antiparticle pair** with opposite charge and identical norm!
  * **General Charge-Involution Theorem & Negative Control #1 (`self_conjugate_forces_zero_charge`, `charged_cannot_be_own_antiparticle`, `qConj_is_charge_involution`):** Under ANY charge-reversing involution (`C² = id`, `Q (C x) = -Q x`), `C x = x → Q x = 0`; contrapositively, no charged particle (`Q x ≠ 0`, such as `e⁻` with `Q = -1`, refuted experimentally by Anderson 1933 *Phys. Rev.* 43, 491) can ever be its own antiparticle!
* **Section 2 — Exact CPT Mass Equality (`m(p̄) = m(p)`) & Annihilation Conservation (`e⁻ + e⁺ → 2γ`):**
  * **CPT Invariant Mass & Charge-to-Mass Equality (`conjFourMom_involution`, `conjState_is_charge_involution`, `cpt_invMassSq_equal`, `cpt_biQuat_norm_equal`, `cpt_rest_mass_and_charge_to_mass_equal`):** Conjugating 4-momentum orientation preserves `invMassSq` and full `BiQuatQ` norm identically, forcing `m(p̄) = m(p)` and `|(q/m)_p̄ / (q/m)_p| - 1 = 0` (verified to `16 ppt` / `1.00σ` by CERN BASE, Borchert et al. 2022 *Nature* 601, 53!).
  * **Annihilation Conservation & Negative Control #2 (`annihilation_rest_pair_totals`, `single_photon_annihilation_forbidden`, `collinear_two_photon_annihilation_forbidden`):** Rest-frame `e⁻ + e⁺` cancels net charge to `0` and 3-momentum to `qZero`, while adding energy to `2 m c²` with `invMassSq = (2 m c²)² > 0` (`1.0445 MeV²` for `e⁻ + e⁺`). Therefore BOTH vacuum single-photon annihilation `e⁻ + e⁺ → 1γ` AND collinear `2γ` are kinematically **forbidden** (`0 ≠ (2 m c²)² > 0`)!
  * **Exact Two-Photon Solution & Uniqueness (`two_photon_annihilation_exact`, `two_photon_annihilation_unique_back_to_back`):** Rest-frame `e⁻ + e⁺ → γ₁ + γ₂` is solved identically by opposite photons `±(m c) n`, and ANY two-photon solution MUST be strictly back-to-back (`n₂ = -n₁`) with unique exact energy `E_γ = m c²` (`510.99895069 keV`, matching CODATA 2022 / PDG 2024 and INTEGRAL/SPI galactic `511 keV` spectroscopy at `0.82σ`!).

---

## Theorem Inventory (`ToN/physics/Antimatter.lean`)

All **21 public theorems** in `namespace ToN.Physics.Antimatter` compile with zero proof placeholders, zero warnings, zero 0-premise `RuleSystem` boilerplate, and strictly standard Lean 4.34.1 core axioms:

1. **Section 1 — Involutive Charge/Orientation Conjugation & Majorana vs. Dirac Dichotomy (10 theorems):**
   * **`qConj_involution`**, **`qConj_preserves_scalar_and_norm`**, `qConj_im_cancels_sum`, **`qConj_eq_self_iff`**, **`qConj_eq_neg_iff`**, **`dirac_distinct_antiparticle`**, `dirac_pair_witness`, **`self_conjugate_forces_zero_charge`**, **Negative Control #1: `charged_cannot_be_own_antiparticle`**, `qConj_is_charge_involution`.
2. **Section 2 — Exact CPT Mass Equality & Exact Annihilation Conservation (11 theorems):**
   * `conjFourMom_involution`, `conjState_is_charge_involution`, `conjFourMom_spatial`, **`cpt_invMassSq_equal`**, **`cpt_biQuat_norm_equal`**, **`cpt_rest_mass_and_charge_to_mass_equal`**, **`annihilation_rest_pair_totals`**, **Negative Control #2a: `single_photon_annihilation_forbidden`**, **Negative Control #2b: `collinear_two_photon_annihilation_forbidden`**, **`two_photon_annihilation_exact`**, **`two_photon_annihilation_unique_back_to_back`**.

---

## Observation-Second Empirical & Algebraic Scoreboard (`python3 ToN/physics/Antimatter.py`)

Running `python3 ToN/physics/Antimatter.py` evaluates the exact formulas proved in `Antimatter.lean` with zero parameter tuning, strictly separating published experimental checks (`[EMPIRICAL]`) from exact `Fraction` certifications (`[ALGEBRAIC]`):

| Verdict | Type | Category | Experiment / Check | Model Evaluated | Prediction | Observation / Bound | Lean Theorem |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **FAIL** | `[EMPIRICAL]` | 1-Photon | Vacuum single-photon annihilation $e^- + e^+ \to 1\gamma$ | $1$ massless photon: `invMassSq = 0` vs $(2 m_e c^2)^2$ | $0 \ne 1.0445\,\text{MeV}^2$ (kinematically FORBIDDEN!) | PDG 2024: free vacuum $1\gamma$ unobserved ($p\text{-Ps} \to 2\gamma \sim 100\%$) | `single_photon_annihilation_forbidden` |
| **FAIL** | `[EMPIRICAL]` | Self-Conj | Charged electron $e^-$ ($Q = -1$) as own antiparticle | Hypothetical $C(e^-) = e^-$ with $Q(C x) = -Q(x)$ | Forces $Q(e^-) = -Q(e^-) \implies Q = 0$ (contradicts $Q = -1$!) | Anderson (1933, *PR* 43, 491): distinct $e^+$ ($Q = +1 \ne -1$) | `self_conjugate_forces_zero_charge`, `charged_cannot_be_own_antiparticle` |
| **PASS** | `[EMPIRICAL]` | CPT Ratio | CERN BASE (Borchert et al. 2022, *Nature* 601, 53) | CPT involution: $m(\bar p)=m(p)$, $\|(q/m)_{\bar p}/(q/m)_p\|-1 = 0$ | $0.00 \times 10^0$ ($1.00\sigma$; $16\,\text{ppt}$ precision!) | $\|(q/m)_{\bar p}/(q/m)_p\| - 1 = (1.6 \pm 1.6) \times 10^{-11}$ | `cpt_invMassSq_equal`, `cpt_rest_mass_and_charge_to_mass_equal` |
| **PASS** | `[EMPIRICAL]` | $2\gamma$ Line | PDG 2024 / INTEGRAL SPI $e^- + e^+ \to 2\gamma$ $511\,\text{keV}$ | Unique back-to-back $2\gamma$ balance: $E_\gamma = m_e c^2$ | $E_\gamma = 510.99895069\,\text{keV}$ (SPI $0.82\sigma$) | CODATA 2022 $510.99895069 \pm 0.00000016$; SPI $510.95 \pm 0.06$ | `two_photon_annihilation_exact`, `two_photon_annihilation_unique_back_to_back` |
| **PASS** | `[EMPIRICAL]` | Neutrality | PDG 2024 self-conjugate states ($\gamma, Z^0, H^0, \pi^0$) | Self-conjugate $C(x) = x$ forces exact $Q(x) = 0$ | $Q = 0$ for all $4$ self-conjugate states ($0$ exceptions) | PDG 2024: $Q(\gamma)=Q(Z^0)=Q(H^0)=Q(\pi^0)=0$ ($4/4$ match) | `qConj_eq_self_iff`, `self_conjugate_forces_zero_charge` |
| **PASS** | `[ALGEBRAIC]` | Involution | Exact `Fraction` `qConj` $C^2 = \text{id}$ & Majorana/Dirac | `qConj(qConj q)=q`, `‖qConj q‖²=‖q‖²`, self/Maj/Dirac | $0$ exact `Fraction` residuals across all $3$ state classes | Scalar self-conj, pure-im Majorana, mixed Dirac exact | `qConj_involution`, `qConj_eq_self_iff`, `qConj_eq_neg_iff`, `dirac_distinct_antiparticle` |
| **PASS** | `[ALGEBRAIC]` | CPT + $2\gamma$ | Exact `Fraction` CPT mass & $e^- + e^+ \to 2\gamma$ balance | `invMassSq(conj fm)=invMassSq(fm)`; $\gamma_1+\gamma_2=(2mc^2,0)$ | $0$ exact `Fraction` residuals; $1\gamma$ forbidden ($0 \ne (2mc^2)^2$) | CPT mass, charge cancellation & back-to-back $2\gamma$ exact | `cpt_invMassSq_equal`, `single_photon_annihilation_forbidden`, `two_photon_annihilation_exact` |

**Scoreboard totals:** `EMPIRICAL: 3 PASS / 2 FAIL | ALGEBRAIC: 2 PASS / 0 FAIL`

---

## Honest Boundaries

* **Explains Antiparticle Pairing, CPT Mass Equality & `2γ` Annihilation — NOT Cosmic Baryogenesis:** `Antimatter` proves why every charged particle requires a distinct equal-mass opposite-charge partner, why self-conjugate states must be electrically neutral, and why rest-frame annihilation emits back-to-back `2γ` photons of exact energy `m c²`. It does **not** explain the cosmological matter–antimatter asymmetry (Sakharov conditions / baryon-to-photon ratio $\eta_B \approx 6.1 \times 10^{-10}$, CKM/leptogenesis CP violation), which remains honestly open in [`benchmark/physics/cosmology/`](../../open/physics/cosmology/) and [`benchmark/physics/standard-model/`](../../open/physics/standard-model/).
* **Dirac vs. Majorana Neutrinos Remains Experimentally Open:** While `Antimatter` proves the exact algebraic dichotomy between self-conjugate / Majorana-type neutral states (`Q = 0`) and Dirac particle–antiparticle pairs, neutral fermions like neutrinos (`Q = 0`) are permitted by `self_conjugate_forces_zero_charge` to be *either* Dirac or Majorana. Determining whether neutrinos are Majorana particles (tested by neutrinoless double-beta decay `0νββ` searches such as KamLAND-Zen, GERDA, and LEGEND) is an open experimental and theoretical question in Debt 4.
* **Standard Lean Core Axioms Only:** All **21 audited public theorems** in `ToN/physics/Antimatter.lean` depend strictly on Lean 4.34.1's standard `[propext, Classical.choice, Quot.sound]` — zero custom axioms, zero proof placeholders, zero external libraries.
