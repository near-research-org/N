module

public import ToE.StandardModel.Particles.Generation
public import ToE.StandardModel.Particles.Spin
public import ToE.StandardModel.Particles.Charge
public import ToE.StandardModel.Particles.Free
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Isolated neutrinos

The minimal chiral model selects one massless helicity for each label.
For a massive mode at nonzero momentum we retain both spin projections.
In that extension the mass spectrum and mixing coefficients are inputs.
Reversal of electric charge alone cannot decide Dirac versus Majorana identity.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Neutrino

open Constants Photon

/-- Electron flavor. -/
def electron : Generation := .first

/-- Muon flavor. -/
def muon : Generation := .second

/-- Tau flavor. -/
def tau : Generation := .third

/-- The minimal chiral assignment on a fixed ray. -/
def direction (anti : Bool) : Direction := if anti then .backward else .forward

/-- The two traversals give opposite helicities and the same electric charge. -/
theorem projections :
    Spin.half (direction false) = -(1 / 2) ∧ Spin.half (direction true) = 1 / 2 ∧
      Charge.opposite Charge.neutrino = Charge.neutrino :=
  ⟨Spin.half_forward, Spin.half_backward, (Charge.opposite_fixed _).mpr Charge.values.1⟩

/-- Retaining the full spinor for a massive mode allows exactly two weights. -/
theorem massive_projections (w : ℝ) :
    (∃ d, Spin.half d = w) ↔ w = -(1 / 2) ∨ w = 1 / 2 := by
  constructor
  · rintro ⟨d, rfl⟩
    exact Spin.half_values d
  · rintro (rfl | rfl)
    · exact ⟨.forward, Spin.half_forward⟩
    · exact ⟨.backward, Spin.half_backward⟩

/-- Label free mass eigenstates independently of the three flavors. -/
abbrev MassIndex := Fin 3

/-- A flavor is a normalized superposition in the mass basis.
The rows for different flavors are orthogonal. -/
structure Mixing where
  /-- Amplitude of each mass eigenstate in a given flavor. -/
  weight : Generation → MassIndex → ℂ
  /-- Resolve the initial flavors exactly. -/
  orthogonal : ∀ a b, ∑ i, star (weight b i) * weight a i = if a = b then 1 else 0

noncomputable section

/-- The fixed-momentum energy of each mass mode is supplied in Planck energies.
Project its phase after n ticks onto the requested flavor. -/
def amplitude (mix : Mixing) (energy : MassIndex → ℝ) (n : ℕ) (a b : Generation) : ℂ :=
  ∑ i, star (mix.weight b i) * mix.weight a i *
    Complex.exp (-(energy i : ℂ) * n * Complex.I)

/-- An arbitrary common shift of the energy origin contributes only a global phase. -/
theorem shift (mix : Mixing) (energy : MassIndex → ℝ) (n : ℕ) (a b : Generation) (δ : ℝ) :
    amplitude mix (fun i => energy i + δ) n a b =
      amplitude mix energy n a b * Complex.exp (-(δ : ℂ) * n * Complex.I) := by
  unfold amplitude
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_add, neg_add, add_mul, add_mul, Complex.exp_add]
  simp only [mul_assoc]

/-- A common energy cannot mix distinct flavors, for any choice of basis.
At fixed momentum this includes the case where all three masses vanish. -/
theorem degenerate (mix : Mixing) (E : ℝ) (n : ℕ) (a b : Generation) :
    amplitude mix (fun _ => E) n a b =
      if a = b then Complex.exp (-(E : ℂ) * n * Complex.I) else 0 := by
  unfold amplitude
  rw [← Finset.sum_mul, mix.orthogonal]
  split <;> simp

/-- The common energy shift is invisible in the transition probability. -/
theorem shift_probability (mix : Mixing) (energy : MassIndex → ℝ) (n : ℕ)
    (a b : Generation) (δ : ℝ) :
    ‖amplitude mix (fun i => energy i + δ) n a b‖ ^ 2 = ‖amplitude mix energy n a b‖ ^ 2 := by
  rw [shift, norm_mul, Complex.norm_exp]
  simp

/-- A nonzero amplitude between distinct flavors needs both a difference
in phase and a mass eigenstate shared by the two flavors. -/
theorem shared_component (mix : Mixing) (energy : MassIndex → ℝ) (n : ℕ)
    (a b : Generation) (distinct : a ≠ b) (change : amplitude mix energy n a b ≠ 0)
    (reference : MassIndex) :
    ∃ i, mix.weight a i ≠ 0 ∧ mix.weight b i ≠ 0 ∧
      Complex.exp (-(energy i : ℂ) * n * Complex.I) ≠
        Complex.exp (-(energy reference : ℂ) * n * Complex.I) := by
  by_contra! h
  apply change
  have baseline := degenerate mix (energy reference) n a b
  rw [ite_eq_right distinct] at baseline
  refine Eq.trans ?_ baseline
  unfold amplitude
  apply Finset.sum_congr rfl
  intro i _
  by_cases ha : mix.weight a i = 0
  · simp [ha]
  by_cases hb : mix.weight b i = 0
  · simp [hb]
  rw [h i ha hb]

/-- At fixed momentum the rate is determined by the nonnegative rest scale.
A change of flavor requires unequal masses, even allowing arbitrary mixing. -/
theorem mass_split (mix : Mixing) (mode : MassIndex → Flow) (n : ℕ)
    (fixed : ∀ i, (mode i).net = (mode 0).net)
    (a b : Generation) (distinct : a ≠ b)
    (change : amplitude mix (fun i => (mode i).rate) n a b ≠ 0) :
    ∃ i, 0 ≤ (mode i).rest ∧ 0 ≤ (mode 0).rest ∧ (mode i).rest ≠ (mode 0).rest := by
  obtain ⟨i, _, _, different⟩ := shared_component mix _ n a b distinct change 0
  refine ⟨i, by unfold Flow.rest; positivity, by unfold Flow.rest; positivity, ?_⟩
  intro same
  apply different
  rw [(mode i).rate_eq, (mode 0).rate_eq, fixed i, same]

open scoped Matrix
-- Expose matrix entries to the strict instance checker within this proof section.
attribute [local implicit_reducible] Matrix

private theorem unit_rows (mix : Mixing) (phase : MassIndex → ℂ)
    (unit : ∀ i, ‖phase i‖ = 1) :
    let V := Matrix.of (fun a i => mix.weight a i * phase i)
    V * Vᴴ = 1 := by
  intro V
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply, ← mix.orthogonal]
  apply Finset.sum_congr rfl
  intro i _
  change mix.weight a i * phase i * star (mix.weight b i * phase i) = _
  rw [star_mul]
  rw [mul_assoc, ← mul_assoc (phase i), Complex.star_def, Complex.mul_conj',
    unit, Complex.ofReal_one, one_pow, one_mul, mul_comm]

/-- Resolving all three flavors after free evolution preserves total probability. -/
theorem probability (mix : Mixing) (energy : MassIndex → ℝ) (n : ℕ) (a : Generation) :
    ∑ b, ‖amplitude mix energy n a b‖ ^ 2 = 1 := by
  let phase := fun i => Complex.exp (-(energy i : ℂ) * n * Complex.I)
  let V := Matrix.of (fun a i => mix.weight a i * phase i)
  let U := Matrix.of mix.weight
  have u : U * Uᴴ = 1 := by simpa [U] using unit_rows mix (fun _ => 1) (by simp)
  have rev : Uᴴ * U = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq Generation MassIndex ℂ
      (by decide : Fintype.card Generation = Fintype.card MassIndex)).mp u
  have v : V * Vᴴ = 1 := unit_rows mix phase (by intro i; simp [phase, Complex.norm_exp])
  have t : Matrix.of (amplitude mix energy n) = V * Uᴴ := by
    ext b c
    change amplitude mix energy n b c = ∑ i, mix.weight b i * phase i * star (mix.weight c i)
    unfold amplitude phase
    apply Finset.sum_congr rfl
    intro i _
    ring
  have total : (V * Uᴴ) * (V * Uᴴ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, rev, Matrix.one_mul, v]
  rw [← t] at total
  have diag := congrArg (fun M => M a a) total
  apply Complex.ofReal_injective
  rw [Matrix.one_apply_eq] at diag
  change (∑ b, amplitude mix energy n a b * star (amplitude mix energy n a b)) = (1 : ℂ) at diag
  simpa [Complex.star_def, Complex.mul_conj'] using diag

/-! ## Two readings of the same massive spectrum

Fix a spatial momentum and retain both spin projections. A Dirac label
includes a separate particle bit. A Majorana label identifies the two
values of that bit at fixed spin. We compare only the set of free
dispersion and spin readings, and the ordinary flavor amplitudes above.
The number of states is a separate observable.
-/

/-- Mass index and spin bit, with no independent antiparticle label. -/
abbrev MajoranaLabel := MassIndex × Bool

/-- Retain a separate antiparticle bit at each mass and spin. -/
abbrev DiracLabel := MajoranaLabel × Bool

/-- The same three massive levels give different counts at each momentum. -/
theorem state_counts :
    Fintype.card DiracLabel = 12 ∧ Fintype.card MajoranaLabel = 6 := by
  simp [DiracLabel, MajoranaLabel, MassIndex]

/-- Read both energy and spin at the given momentum. -/
def spectrum (mass : MassIndex → ℝ) (p : ℝ) (x : MajoranaLabel) : ℝ × ℝ :=
  (Flow.energy (mass x.1) p, Spin.half (direction x.2))

/-- For nonnegative masses the spin and energy readings descend to the
identified labels exactly when the two mass assignments coincide. -/
theorem descend_iff (mass : Bool → MassIndex → ℝ) (positive : ∀ t i, 0 ≤ mass t i) (p : ℝ) :
    (∃ read : MajoranaLabel → ℝ × ℝ,
      ∀ d : DiracLabel, read d.1 = spectrum (mass d.2) p d.1) ↔ mass false = mass true := by
  constructor
  · rintro ⟨read, agree⟩
    funext i
    have h := congrArg Prod.fst ((agree ((i, false), false)).symm.trans (agree ((i, false), true)))
    change Flow.energy (mass false i) p = Flow.energy (mass true i) p at h
    unfold Flow.energy at h
    apply (sq_eq_sq₀ (positive false i) (positive true i)).mp
    exact add_left_cancel ((Real.sqrt_inj (by positivity) (by positivity)).mp h)
  · intro same
    refine ⟨spectrum (mass false) p, ?_⟩
    rintro ⟨x, t⟩
    cases t <;> simp [same]

/-- Give each mass component an independent unit phase. -/
def Mixing.rephase (mix : Mixing) (phase : MassIndex → ℂ) (unit : ∀ i, ‖phase i‖ = 1) :
    Mixing where
  weight a i := mix.weight a i * phase i
  orthogonal a b := by
    have rows := unit_rows mix phase unit
    have entry := congrArg (fun M => M a b) rows
    rw [Matrix.one_apply] at entry
    refine Eq.trans ?_ entry
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _

/-- Even arbitrary extra mass phases cancel in a flavor amplitude.
Consequently this test cannot determine the Majorana phases. -/
theorem same_amplitude (mix : Mixing) (phase : MassIndex → ℂ) (unit : ∀ i, ‖phase i‖ = 1)
    (energy : MassIndex → ℝ) (n : ℕ) (a b : Generation) :
    amplitude (mix.rephase phase unit) energy n a b = amplitude mix energy n a b := by
  unfold amplitude
  apply Finset.sum_congr rfl
  intro i _
  simp only [Mixing.rephase, star_mul]
  have cancel : phase i * star (phase i) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', unit, Complex.ofReal_one, one_pow]
  rw [← one_mul (star (mix.weight b i) * mix.weight a i), ← cancel]
  ring

end

end ToE.StandardModel.Particle.Neutrino
