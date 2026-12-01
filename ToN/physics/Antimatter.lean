/-
  ToN/physics/Antimatter.lean — Proof-First Physics FAQ:
                                      Antiparticles & Self-Conjugate Neutrality from Quaternion Involution

  Built directly on `Kernel` (`Kernel.Algebra`) and `ToN.Physics.Mass` (`FourMom`,
  `addFourMom`, `invMassSq`, `fourMomBiQuat`, `photonFourMom`, `restMassFromEnergy`),
  pure Lean 4.34.1 core only, ZERO external libraries, ZERO proof placeholders, ZERO custom axioms.

  Proof-First, Observation-Second architecture:
    1. Section 1 — Involutive Charge/Orientation Conjugation (`C² = id`) & Majorana vs. Dirac Dichotomy:
       - `qConj_involution`, `qConj_preserves_scalar_and_norm`, `qConj_im_cancels_sum`:
         `Kernel.Algebra.qConj` is an exact algebraic involution (`qConj (qConj q) = q`) that
         preserves real scalar part & norm while reversing all 3 imaginary charge/orientation components.
       - **Exact Self-Conjugate vs. Majorana vs. Dirac Dichotomy:**
         * `qConj_eq_self_iff`: `qConj q = q ↔ q.x = 0 ∧ q.y = 0 ∧ q.z = 0` (pure scalar / zero
           imaginary charge → own antiparticle, e.g., `γ, Z⁰, H⁰, π⁰`),
         * `qConj_eq_neg_iff`: `qConj q = qNeg q ↔ q.w = 0` (pure imaginary sign-flip, Majorana-type),
         * `dirac_distinct_antiparticle`: `q.w ≠ 0` and nonzero imaginary part strictly force
           `qConj q ≠ q ∧ qConj q ≠ qNeg q` (distinct particle / antiparticle pair with opposite
           imaginary charge and identical norm!), witnessed constructively by `dirac_pair_witness`.
       - **General Charge-Involution Theorem (`self_conjugate_forces_zero_charge`) &
         Negative Control #1 (`charged_cannot_be_own_antiparticle`):**
         For ANY involution `C` with `Q (C x) = -Q x`, `C x = x → Q x = 0`; contrapositively,
         NO charged particle (`Q x ≠ 0`) can ever be its own antiparticle (`C x ≠ x`)!
    2. Section 2 — Exact CPT Mass Equality (`m(p̄) = m(p)`) & Exact Annihilation (`e⁻ + e⁺ → 2γ`):
       - `conjFourMom` & `ChargedState` / `conjState` realize exact charge-orientation involution
         while preserving `invMassSq` (`cpt_invMassSq_equal`), `BiQuatQ` norm (`cpt_biQuat_norm_equal`),
         and rest mass (`cpt_rest_mass_and_charge_to_mass_equal`: `m(p̄) = m(p)`, `|(q/m)_p̄ / (q/m)_p| = 1`!).
       - `annihilation_rest_pair_totals`: rest-frame `e⁻ + e⁺` cancels net charge to `0`, cancels
         net 3-momentum to `qZero`, adds energy to `2 m c²`, and carries positive invariant mass-squared
         `(2 m c²)² > 0`.
       - **Negative Control #2 (`single_photon_annihilation_forbidden`,
         `collinear_two_photon_annihilation_forbidden`):** vacuum single-photon annihilation
         `e⁻ + e⁺ → 1γ` (and collinear `2γ`) is kinematically FORBIDDEN (`0 ≠ (2 m c²)² > 0`)!
       - **Exact Two-Photon Solution & Uniqueness (`two_photon_annihilation_exact`,
         `two_photon_annihilation_unique_back_to_back`):** rest-frame `e⁻ + e⁺ → γ₁ + γ₂` is solved
         identically by back-to-back opposite photons `±(m c) n` with unique exact energy
         `E_γ = m c²` (`510.99895 keV` each)!
-/

import Kernel
import ToN.Physics.Mass

set_option autoImplicit false

namespace ToN.Physics.Antimatter

open Kernel.Algebra
open ToN.Physics.Mass

-- =====================================================================
-- 1. INVOLUTIVE CHARGE/ORIENTATION CONJUGATION (`C² = id`) &
--    SELF-CONJUGATE / MAJORANA / DIRAC DICHOTOMY
-- =====================================================================

/-- **Theorem 1a (Exact Quaternion Conjugation Involution `C² = id`):** -/
theorem qConj_involution (q : QuatQ) : qConj (qConj q) = q := by
  ext <;> simp only [qConj] <;> grind

/-- **Theorem 1b (Conjugation Preserves Real Scalar & Norm While Reversing Imaginary Charge):** -/
theorem qConj_preserves_scalar_and_norm (q : QuatQ) :
    (qConj q).w = q.w ∧
    qIm (qConj q) = qNeg (qIm q) ∧
    qNorm2 (qConj q) = qNorm2 q := by
  refine ⟨rfl, ?_, qNorm2_conj_eq q⟩
  ext <;> simp only [qIm, qConj, qNeg] <;> grind

/-- Combining a quaternion with its conjugate cancels ALL imaginary charge while doubling
    the real scalar component. -/
theorem qConj_im_cancels_sum (q : QuatQ) :
    qAdd q (qConj q) = qScale (2 * q.w) qOne ∧
    qIm (qAdd q (qConj q)) = qZero := by
  constructor
  · ext <;> simp only [qAdd, qConj, qScale, qOne] <;> grind
  · ext <;> simp only [qIm, qAdd, qConj, qZero] <;> grind

/-- **Theorem 1c (Exact Self-Conjugate Characterization — Own Antiparticle ↔ Zero Imaginary Charge):**
    `qConj q = q` IF AND ONLY IF all three imaginary charge/orientation components vanish
    (`q.x = 0 ∧ q.y = 0 ∧ q.z = 0`, equivalently `qIm q = qZero`). -/
theorem qConj_eq_self_iff (q : QuatQ) :
    qConj q = q ↔ q.x = 0 ∧ q.y = 0 ∧ q.z = 0 := by
  constructor
  · intro h
    have hx := congrArg QuatQ.x h
    have hy := congrArg QuatQ.y h
    have hz := congrArg QuatQ.z h
    simp only [qConj] at hx hy hz
    exact ⟨by grind, by grind, by grind⟩
  · rintro ⟨hx, hy, hz⟩
    ext <;> simp only [qConj, hx, hy, hz] <;> grind

/-- **Theorem 1d (Exact Majorana Sign-Flip Characterization — `qConj q = -q ↔ q.w = 0`):** -/
theorem qConj_eq_neg_iff (q : QuatQ) :
    qConj q = qNeg q ↔ q.w = 0 := by
  constructor
  · intro h
    have hw := congrArg QuatQ.w h
    simp only [qConj, qNeg] at hw
    grind
  · intro hw
    ext <;> simp only [qConj, qNeg, hw] <;> grind

/-- **Theorem 1e (EXACT DIRAC PARTICLE / ANTIPARTICLE PAIR DICHOTOMY):**
    Whenever a quaternion state has BOTH nonzero scalar component (`q.w ≠ 0`) AND nonzero
    imaginary charge (`q.x ≠ 0 ∨ q.y ≠ 0 ∨ q.z ≠ 0`), its conjugate `qConj q` is STRICTLY
    distinct from BOTH `q` AND `-q`, carries exact opposite imaginary charge, and has
    identical norm (`qNorm2 (qConj q) = qNorm2 q`)! -/
theorem dirac_distinct_antiparticle {q : QuatQ}
    (hw : q.w ≠ 0) (him : q.x ≠ 0 ∨ q.y ≠ 0 ∨ q.z ≠ 0) :
    qConj q ≠ q ∧
    qConj q ≠ qNeg q ∧
    qIm (qConj q) = qNeg (qIm q) ∧
    qNorm2 (qConj q) = qNorm2 q := by
  have hne_self : qConj q ≠ q := by
    intro h
    have ⟨hx, hy, hz⟩ := (qConj_eq_self_iff q).mp h
    rcases him with h1 | h2 | h3 <;> contradiction
  have hne_neg : qConj q ≠ qNeg q := by
    intro h
    exact hw ((qConj_eq_neg_iff q).mp h)
  have hpres := qConj_preserves_scalar_and_norm q
  exact ⟨hne_self, hne_neg, hpres.2.1, hpres.2.2⟩

/-- Constructive non-vacuity witness for `dirac_distinct_antiparticle` (`q = 1 + i`). -/
theorem dirac_pair_witness :
    let e : QuatQ := ⟨1, 1, 0, 0⟩
    qConj e ≠ e ∧ qConj e ≠ qNeg e ∧ qIm (qConj e) = qNeg (qIm e) ∧ qNorm2 (qConj e) = qNorm2 e :=
  dirac_distinct_antiparticle (q := ⟨1, 1, 0, 0⟩) (by decide) (Or.inl (by decide))

/-- Abstract charge-conjugation involution: `C² = id` and `Q (C x) = -Q x`. -/
def IsChargeInvolution {α : Type} (C : α → α) (Q : α → Rat) : Prop :=
  (∀ x, C (C x) = x) ∧ (∀ x, Q (C x) = -Q x)

/-- **Theorem 1f (Zero-Charge Necessity for Self-Conjugate Particles — `C x = x → Q x = 0`):**
    Under ANY charge-reversing involution `(C, Q)`, any particle that is its own antiparticle
    (`C x = x`) MUST carry exact zero net charge (`Q x = 0`)! -/
theorem self_conjugate_forces_zero_charge {α : Type} {C : α → α} {Q : α → Rat}
    (hinv : IsChargeInvolution C Q) {x : α} (hself : C x = x) :
    Q x = 0 := by
  have hq : Q (C x) = -Q x := hinv.2 x
  rw [hself] at hq
  grind

/-- **Theorem 1g (NEGATIVE CONTROL #1 — No Charged Particle Can Ever Be Its Own Antiparticle!):**
    Whenever `Q x ≠ 0` (e.g., `e⁻` with `Q = -1`, `u` with `Q = +2/3`, `W⁻` with `Q = -1`),
    `C x ≠ x` strictly! -/
theorem charged_cannot_be_own_antiparticle {α : Type} {C : α → α} {Q : α → Rat}
    (hinv : IsChargeInvolution C Q) {x : α} (hq : Q x ≠ 0) :
    C x ≠ x := by
  intro hself
  exact hq (self_conjugate_forces_zero_charge hinv hself)

/-- Any linear functional on the 3 imaginary quaternion charge axes `(a x + b y + c z)` forms
    an exact `IsChargeInvolution` with `qConj`. -/
def qLinearCharge (a b c : Rat) (q : QuatQ) : Rat :=
  a * q.x + b * q.y + c * q.z

theorem qConj_is_charge_involution (a b c : Rat) :
    IsChargeInvolution qConj (qLinearCharge a b c) := by
  refine ⟨qConj_involution, fun q => ?_⟩
  unfold qLinearCharge qConj
  grind


-- =====================================================================
-- 2. EXACT CPT MASS EQUALITY (`m(p̄) = m(p)`) & ANNIHILATION (`e⁻ + e⁺ → 2γ`)
-- =====================================================================

/-- Orientation-conjugate 4-momentum: preserves energy `E` and conjugates spatial 3-momentum
    via `qConj` (reversing `p ∈ Im(ℍ)` while keeping `‖p‖²` invariant). -/
def conjFourMom (fm : FourMom) : FourMom :=
  ⟨fm.E, qConj fm.p⟩

/-- Particle carrying both 4-momentum `fm` and electric/additive charge `charge`. -/
@[ext]
structure ChargedState where
  fm     : FourMom
  charge : Rat

/-- Antiparticle conjugation on `ChargedState`: reverses charge (`-charge`) and conjugates
    spatial momentum orientation (`conjFourMom fm`). -/
def conjState (s : ChargedState) : ChargedState :=
  ⟨conjFourMom s.fm, -s.charge⟩

/-- Rest-frame charged particle of rest mass `m` and charge `q` (`E = m c²`, `p = 0`). -/
def restChargedState (c m q : Rat) : ChargedState :=
  ⟨⟨m * (c * c), qZero⟩, q⟩

theorem conjFourMom_involution (fm : FourMom) :
    conjFourMom (conjFourMom fm) = fm := by
  ext1
  · rfl
  · exact qConj_involution fm.p

theorem conjState_is_charge_involution :
    IsChargeInvolution conjState ChargedState.charge := by
  refine ⟨fun s => ?_, fun s => rfl⟩
  ext1
  · exact conjFourMom_involution s.fm
  · simp only [conjState]; grind

theorem conjFourMom_spatial {fm : FourMom} (hp : IsSpatialMom fm) :
    IsSpatialMom (conjFourMom fm) := by
  simp only [IsSpatialMom, PureIm, conjFourMom, qConj, hp]

/-- **Theorem 2a (EXACT CPT INVARIANT MASS EQUALITY — `m(p̄) = m(p)`):**
    Conjugating any 4-momentum `fm` preserves `invMassSq c` identically, and for spatial
    4-momenta preserves the full `Kernel.Algebra.BiQuatQ` norm `P · qConj(P)` identically! -/
theorem cpt_invMassSq_equal (c : Rat) (fm : FourMom) :
    invMassSq c (conjFourMom fm) = invMassSq c fm := by
  unfold invMassSq conjFourMom
  rw [qNorm2_conj_eq]

theorem cpt_biQuat_norm_equal (c : Rat) {fm : FourMom} (hp : IsSpatialMom fm) :
    bqMul (fourMomBiQuat c (conjFourMom fm)) (bqQConj (fourMomBiQuat c (conjFourMom fm))) =
      bqMul (fourMomBiQuat c fm) (bqQConj (fourMomBiQuat c fm)) := by
  rw [(fourMom_biQuat_interval c (conjFourMom_spatial hp)).1,
      (fourMom_biQuat_interval c hp).1,
      cpt_invMassSq_equal]

/-- **Theorem 2b (Exact CPT Rest Mass & Charge-to-Mass Ratio Equality — CERN BASE 2022):**
    For any rest-frame particle `p = restChargedState c m q` (`c ≠ 0, m ≠ 0, q ≠ 0`) and its
    antiparticle `p̄ = conjState p`:
      1. `p̄ ≠ p` (distinct charged antiparticle),
      2. Identical rest mass: `m(p̄) = m(p) = m`,
      3. Opposite equal charge-to-mass ratio: `(q/m)_p̄ = -(q/m)_p`, so
         `ratAbs ((q/m)_p̄ / (q/m)_p) - 1 = 0` identically! -/
theorem cpt_rest_mass_and_charge_to_mass_equal {c m q : Rat}
    (hc : c ≠ 0) (hm : m ≠ 0) (hq : q ≠ 0) :
    let p := restChargedState c m q
    let pbar := conjState p
    let mp := restMassFromEnergy c p.fm.E
    let mpbar := restMassFromEnergy c pbar.fm.E
    pbar ≠ p ∧
    mp = m ∧
    mpbar = mp ∧
    pbar.charge / mpbar = -(p.charge / mp) ∧
    ratAbs ((pbar.charge / mpbar) / (p.charge / mp)) - 1 = 0 := by
  have hne : conjState (restChargedState c m q) ≠ restChargedState c m q :=
    charged_cannot_be_own_antiparticle conjState_is_charge_involution hq
  have hc2 : c * c ≠ 0 := by grind
  have hmp : restMassFromEnergy c (restChargedState c m q).fm.E = m := by
    unfold restMassFromEnergy restChargedState
    grind
  have hmpbar : restMassFromEnergy c (conjState (restChargedState c m q)).fm.E =
      restMassFromEnergy c (restChargedState c m q).fm.E := rfl
  have hqm_ne : q / m ≠ 0 := by grind
  have hqm_opp : (-q) / m = -(q / m) := by grind
  have hratio : (-(q / m)) / (q / m) = -1 := by grind
  have habs : ratAbs (-1 : Rat) - 1 = 0 := by unfold ratAbs; grind
  dsimp only
  refine ⟨hne, hmp, hmpbar, ?_, ?_⟩
  · rw [hmpbar, hmp]
    simp only [conjState, restChargedState]
    exact hqm_opp
  · rw [hmpbar, hmp]
    simp only [conjState, restChargedState]
    rw [hqm_opp, hratio]
    exact habs

/-- **Theorem 2c (Exact Annihilation Conservation Totals for Rest-Frame `e⁻ + e⁺`):**
    Combining a rest-frame particle `e⁻` and antiparticle `e⁺ = conjState e⁻`:
      1. Net charge cancels identically to `0`,
      2. Net 3-momentum is `qZero`,
      3. Total energy doubles to `2 m c²`,
      4. Invariant mass-squared is `(2 m c²)² > 0` whenever `m > 0, c > 0`! -/
theorem annihilation_rest_pair_totals {c m : Rat} (hc : 0 < c) (hm : 0 < m) (q : Rat) :
    let eMinus := restChargedState c m q
    let ePlus  := conjState eMinus
    let pairFM := addFourMom eMinus.fm ePlus.fm
    eMinus.charge + ePlus.charge = 0 ∧
    pairFM.p = qZero ∧
    pairFM.E = 2 * (m * (c * c)) ∧
    invMassSq c pairFM = (2 * (m * (c * c))) * (2 * (m * (c * c))) ∧
    0 < invMassSq c pairFM := by
  have hq0 : q + (-q) = 0 := by grind
  have hp0 : qAdd qZero (qConj qZero) = qZero := by
    rw [qConj_qZero, qAdd_zero_left]
  have hE : m * (c * c) + m * (c * c) = 2 * (m * (c * c)) := by grind
  have hmc2_pos : 0 < m * (c * c) := Rat.mul_pos hm (Rat.mul_pos hc hc)
  have h2mc2_pos : 0 < 2 * (m * (c * c)) := by grind
  have hsq_pos : 0 < (2 * (m * (c * c))) * (2 * (m * (c * c))) :=
    Rat.mul_pos h2mc2_pos h2mc2_pos
  have hinv : invMassSq c (addFourMom (restChargedState c m q).fm (conjState (restChargedState c m q)).fm) =
      (2 * (m * (c * c))) * (2 * (m * (c * c))) := by
    unfold invMassSq addFourMom conjState conjFourMom restChargedState
    dsimp only
    rw [hp0]
    simp only [qNorm2, qDot, qZero]
    grind
  refine ⟨hq0, hp0, hE, hinv, by rw [hinv]; exact hsq_pos⟩

/-- **Theorem 2d (NEGATIVE CONTROL #2a — Single-Photon Annihilation `e⁻ + e⁺ → 1γ` Is FORBIDDEN!):**
    For ANY `m > 0, c > 0` and ANY single massless photon `γ` (`invMassSq c γ = 0`),
    4-momentum conservation `γ = addFourMom e⁻.fm e⁺.fm` is ALGEBRAICALLY IMPOSSIBLE! -/
theorem single_photon_annihilation_forbidden {c m : Rat} (hc : 0 < c) (hm : 0 < m) (q : Rat)
    {γ : FourMom} (hmassless : invMassSq c γ = 0) :
    γ ≠ addFourMom (restChargedState c m q).fm (conjState (restChargedState c m q)).fm := by
  intro heq
  have hpos := (annihilation_rest_pair_totals hc hm q).2.2.2.2
  rw [← heq, hmassless] at hpos
  grind

/-- **Theorem 2e (NEGATIVE CONTROL #2b — Collinear Two-Photon Annihilation Is Also FORBIDDEN!):**
    Even TWO photons moving in the exact same direction (`n₁ = n₂`, `qNorm2 n₁ = 1`) have
    `invMassSq = 0` and can NEVER conserve 4-momentum in `e⁻ + e⁺` annihilation! -/
theorem collinear_two_photon_annihilation_forbidden {c m k₁ k₂ : Rat}
    (hc : 0 < c) (hm : 0 < m) (q : Rat) {n : QuatQ} (hn : qNorm2 n = 1) :
    addFourMom (photonFourMom c k₁ n) (photonFourMom c k₂ n) ≠
      addFourMom (restChargedState c m q).fm (conjState (restChargedState c m q)).fm := by
  intro heq
  have hcol : invMassSq c (addFourMom (photonFourMom c k₁ n) (photonFourMom c k₂ n)) = 0 := by
    rw [two_photon_invMassSq_angle c k₁ k₂ hn hn]
    have hdot : qDot n n = 1 := hn
    rw [hdot]
    grind
  have hpos := (annihilation_rest_pair_totals hc hm q).2.2.2.2
  rw [← heq, hcol] at hpos
  grind

/-- **Theorem 2f (EXACT TWO-PHOTON ANNIHILATION SOLUTION — `e⁻ + e⁺ → γ₁ + γ₂`):**
    For ANY `c > 0, m > 0` and ANY unit spatial axis `n` (`qNorm2 n = 1`), two opposite
    massless photons with wavenumber `k = m c`:
      `γ₁ = (m c², +(m c) n)` and `γ₂ = (m c², -(m c) n)`
    satisfy exact 4-momentum conservation `addFourMom γ₁ γ₂ = addFourMom e⁻.fm e⁺.fm`
    and exact charge neutrality (`0 = q + (-q)`)! -/
theorem two_photon_annihilation_exact (c m q : Rat) {n : QuatQ} (hn : qNorm2 n = 1) :
    let k  := m * c
    let γ₁ := photonFourMom c k n
    let γ₂ := photonFourMom c k (qNeg n)
    let eMinus := restChargedState c m q
    let ePlus  := conjState eMinus
    invMassSq c γ₁ = 0 ∧
    invMassSq c γ₂ = 0 ∧
    γ₁.E = m * (c * c) ∧
    γ₂.E = m * (c * c) ∧
    eMinus.charge + ePlus.charge = 0 ∧
    addFourMom γ₁ γ₂ = addFourMom eMinus.fm ePlus.fm := by
  have hneg_n : qNorm2 (qNeg n) = 1 := by
    simp only [qNorm2, qDot, qNeg] at hn ⊢; grind
  refine ⟨photonFourMom_zero_invMassSq c (m * c) hn,
          photonFourMom_zero_invMassSq c (m * c) hneg_n,
          by simp only [photonFourMom]; grind,
          by simp only [photonFourMom]; grind,
          by simp only [restChargedState, conjState]; grind,
          ?_⟩
  ext1
  · simp only [addFourMom, photonFourMom, restChargedState, conjState, conjFourMom]
    grind
  · ext <;>
      simp only [addFourMom, photonFourMom, restChargedState, conjState, conjFourMom,
                 qAdd, qScale, qNeg, qConj, qZero] <;>
      grind

/-- **Theorem 2g (UNIQUENESS OF THE `511 keV` BACK-TO-BACK ANNIHILATION LINE!):**
    If ANY two positive-energy massless photons `γ₁ = photonFourMom c k₁ n₁` and
    `γ₂ = photonFourMom c k₂ n₂` (`c > 0, k₁ > 0, k₂ > 0`, unit `n₁, n₂`) balance
    rest-frame `e⁻ + e⁺` 4-momentum, then they MUST be:
      1. Equal wavenumber (`k₁ = k₂`),
      2. Strictly back-to-back (`n₂ = qNeg n₁`),
      3. Exact energy `γ₁.E = m c²` and `γ₂.E = m c²` (`510.99895 keV` each for `e⁻ + e⁺`)! -/
theorem two_photon_annihilation_unique_back_to_back {c m q k₁ k₂ : Rat}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {n₁ n₂ : QuatQ} (hn₁ : qNorm2 n₁ = 1) (hn₂ : qNorm2 n₂ = 1)
    (hcons : addFourMom (photonFourMom c k₁ n₁) (photonFourMom c k₂ n₂) =
      addFourMom (restChargedState c m q).fm (conjState (restChargedState c m q)).fm) :
    k₁ = k₂ ∧
    n₂ = qNeg n₁ ∧
    (photonFourMom c k₁ n₁).E = m * (c * c) ∧
    (photonFourMom c k₂ n₂).E = m * (c * c) := by
  have hE_eq : c * k₁ + c * k₂ = m * (c * c) + m * (c * c) := by
    have h := congrArg FourMom.E hcons
    simpa only [addFourMom, photonFourMom, restChargedState, conjState, conjFourMom] using h
  have hp_eq : qAdd (qScale k₁ n₁) (qScale k₂ n₂) = qZero := by
    have h := congrArg FourMom.p hcons
    simp only [addFourMom, photonFourMom, restChargedState, conjState, conjFourMom,
               qConj_qZero, qAdd_zero_left] at h
    exact h
  have hneg_eq : qScale k₁ n₁ = qScale (-k₂) n₂ := by
    ext <;>
      (have hw := congrArg QuatQ.w hp_eq;
       have hx := congrArg QuatQ.x hp_eq;
       have hy := congrArg QuatQ.y hp_eq;
       have hz := congrArg QuatQ.z hp_eq;
       simp only [qAdd, qScale, qZero] at hw hx hy hz ⊢; grind)
  have hnorm_eq : k₁ * k₁ = k₂ * k₂ := by
    have h := congrArg qNorm2 hneg_eq
    rw [qNorm2_scale, qNorm2_scale, hn₁, hn₂] at h
    grind
  have hk_eq : k₁ = k₂ := by
    have hfac : (k₁ - k₂) * (k₁ + k₂) = 0 := by grind
    have hsum_pos : 0 < k₁ + k₂ := by grind
    grind
  have hn_opp : n₂ = qNeg n₁ := by
    rw [hk_eq] at hp_eq
    have hsc : qScale k₂ (qAdd n₁ n₂) = qZero := by
      rw [qScale_qAdd]; exact hp_eq
    rcases (qScale_eq_zero_iff k₂ (qAdd n₁ n₂)).mp hsc with hk0 | hsum0
    · exfalso; grind
    · ext <;>
        (have hw := congrArg QuatQ.w hsum0;
         have hx := congrArg QuatQ.x hsum0;
         have hy := congrArg QuatQ.y hsum0;
         have hz := congrArg QuatQ.z hsum0;
         simp only [qAdd, qNeg, qZero] at hw hx hy hz ⊢; grind)
  have hE1 : (photonFourMom c k₁ n₁).E = m * (c * c) := by
    simp only [photonFourMom]
    rw [hk_eq] at hE_eq ⊢
    grind
  have hE2 : (photonFourMom c k₂ n₂).E = m * (c * c) := by
    simp only [photonFourMom]
    rw [hk_eq] at hE_eq
    grind
  exact ⟨hk_eq, hn_opp, hE1, hE2⟩


-- =====================================================================
-- AXIOM AUDIT
-- =====================================================================

-- Section 1: Involutive Charge/Orientation Conjugation & Majorana vs. Dirac Dichotomy
#print axioms qConj_involution
#print axioms qConj_preserves_scalar_and_norm
#print axioms qConj_im_cancels_sum
#print axioms qConj_eq_self_iff
#print axioms qConj_eq_neg_iff
#print axioms dirac_distinct_antiparticle
#print axioms dirac_pair_witness
#print axioms self_conjugate_forces_zero_charge
#print axioms charged_cannot_be_own_antiparticle
#print axioms qConj_is_charge_involution

-- Section 2: Exact CPT Mass Equality & Exact Annihilation Conservation
#print axioms conjFourMom_involution
#print axioms conjState_is_charge_involution
#print axioms conjFourMom_spatial
#print axioms cpt_invMassSq_equal
#print axioms cpt_biQuat_norm_equal
#print axioms cpt_rest_mass_and_charge_to_mass_equal
#print axioms annihilation_rest_pair_totals
#print axioms single_photon_annihilation_forbidden
#print axioms collinear_two_photon_annihilation_forbidden
#print axioms two_photon_annihilation_exact
#print axioms two_photon_annihilation_unique_back_to_back

end ToN.Physics.Antimatter
