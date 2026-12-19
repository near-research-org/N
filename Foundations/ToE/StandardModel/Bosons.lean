module

public import ToE.StandardModel.Particles.Color
public import ToE.StandardModel.Particles.Matter
public import ToE.StandardModel.Particles.Neutral
public import ToE.StandardModel.Particles.Vector

/-!
# Isolated gauge and scalar modes

The free vector equations decide which components can be observed.
The mass parameters use the tree-level electroweak quadratic form. Gluons
are free field modes with eight internal color amplitudes. The scalar is the
real radial mode. Its curvature measures its squared mass in a canonical field.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Boson

open Constants Photon

/-- Coefficients in the quadratic electroweak forms, in addition to the vacuum scale. -/
structure Parameters where
  /-- Weak isospin coefficient. -/
  g : Positive
  /-- Hypercharge coefficient. -/
  g' : Positive
  /-- Radial stiffness. -/
  lam : Positive

/-- Mass and electric-charge labels before resolving polarization and color. -/
inductive Species where
  /-- The electromagnetic field. -/
  | photon
  /-- The strong field, with color labels in Color.GluonAxis. -/
  | gluon
  /-- The two charged weak vectors. -/
  | w (negative : Bool)
  /-- The neutral massive weak vector. -/
  | z
  /-- The neutral radial scalar. -/
  | higgs
  deriving DecidableEq

namespace Species

/-- Species reversal. The photon has distinct inverse clock modes in one species.
The gluon color labels have their own reversal within the octet. -/
def partner : Species → Species
  | .w negative => .w (!negative)
  | b => b

/-- Signed electric weight in elementary charges. -/
def charge : Species → ℚ
  | .w negative => signed negative Charge.wPlus
  | _ => Charge.neutralBoson

/-- Only the W labels exchange species, exactly when the electric charge is nonzero. -/
theorem partner_iff (b : Species) : b.partner = b ↔ b.charge = 0 := by
  cases b with
  | w negative =>
    cases negative <;> norm_num [partner, charge, signed, memory, Photon.coordinate,
      Charge.vector_weights.2.2.1]
  | _ => simp [partner, charge, Charge.neutralBoson]

noncomputable section

/-- Rest scale for each field in units of the Planck mass. -/
def mass (v : Positive) (a : Parameters) : Species → ℝ
  | .photon | .gluon => 0
  | .w _ => Neutral.wMass v a.g
  | .z => Neutral.zMass v a.g a.g'
  | .higgs => Neutral.higgsMass v a.lam

variable (v : Positive) (a : Parameters) (b : Species)

/-- The massless fields are exactly the photon and gluon in this spectrum. -/
theorem massless_iff : mass v a b = 0 ↔ b = .photon ∨ b = .gluon := by
  have hw := Neutral.wMass_pos v.property a.g.property
  have hz := Neutral.zMass_pos v.property a.g.property a.g'.val
  have hh := Neutral.higgsMass_pos v.property a.lam.property
  cases b <;> simp [mass, hw.ne', hz.ne', hh.ne']

/-- The spectrum uses the positive branch. -/
theorem mass_nonneg : 0 ≤ mass v a b := by
  cases b with
  | photon | gluon => exact le_rfl
  | w => exact (Neutral.wMass_pos v.property a.g.property).le
  | z => exact (Neutral.zMass_pos v.property a.g.property _).le
  | higgs => exact (Neutral.higgsMass_pos v.property a.lam.property).le

/-- Charge changes sign and mass is preserved under the involution. -/
theorem reverse_values : b.partner.partner = b ∧ b.partner.charge = -b.charge ∧
    mass v a b.partner = mass v a b := by
  cases b <;> simp [partner, charge, signed_reverse, mass, Charge.neutralBoson]

/-- The neutral vector is strictly heavier than both charged vectors. -/
theorem z_above_w (negative : Bool) : mass v a (.w negative) < mass v a .z := by
  have gap := (Neutral.mass_gap v a.g a.g').2
  have pos : 0 < v.val ^ 2 * a.g'.val ^ 2 / 4 := by
    have hv := v.property
    have hg := a.g'.property
    positivity
  exact lt_of_pow_lt_pow_left₀ 2 (mass_nonneg v a .z) (sub_pos.mp (gap.symm ▸ pos))

/-- The Higgs has a single radial amplitude. Vector fields use the free readout. -/
def polarizationCount (field : Species) (f : Flow) : ℕ :=
  if field = .higgs then Module.finrank ℂ ℂ
  else Module.finrank ℂ (LinearMap.range (Vector.readout f.rate f.net))

/-- Resolve the allowed vector modes. Mass removes the gauge degeneracy. -/
theorem polarizations (f : Flow) (onShell : f.rest = mass v a b) :
    b.polarizationCount f =
      if b = .higgs then 1 else if b = .photon ∨ b = .gluon then 2 else 3 := by
  unfold polarizationCount
  by_cases scalar : b = .higgs
  · simp [scalar]
  rw [ite_eq_right scalar, ite_eq_right scalar]
  have eq : f.rate ^ 2 = f.net ^ 2 ↔ b = .photon ∨ b = .gluon := by
    rw [f.shell, onShell, ← massless_iff v a]
    simp
  split
  · exact Vector.massless _ _ (eq.mpr ‹_›)
  · exact Vector.massive _ _ (mt eq.mp ‹_›)

end

end Species

/-- At fixed nonzero momentum, two transverse modes for each independent color. -/
theorem gluon_count (f : Flow) (light : f.rest = 0) :
    Module.finrank ℂ Color.traceless *
      Module.finrank ℂ (LinearMap.range (Vector.readout f.rate f.net)) = 16 := by
  have eq := f.shell
  rw [light, zero_pow (by decide : 2 ≠ 0), add_zero] at eq
  rw [Color.dimension, Vector.massless _ _ eq]

/-- The trace condition leaves the adjoint color space invariant under reversal.
The same bosonic occupation test works at all eight color coordinates. -/
theorem gluon_reversal (i : Color.GluonAxis) (d : Direction) (n : ℕ) :
    Color.reverseAxis (Color.reverseAxis i) = i ∧
      (MvPolynomial.X (i, d) : MvPolynomial (Color.GluonAxis × Direction) ℂ) ^ n ≠ 0 :=
  ⟨Color.reverseAxis_twice i, Statistics.bosonic _ n⟩

end ToE.StandardModel.Particle.Boson
