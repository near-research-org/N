module

public import ToE.StandardModel.Particles.Matter

/-!
# Electron, muon and tau

Each has a charged spinor and a distinct antiparticle. We index the species by
the three generation axes and use both lifted clock directions on each axis.
The mass coefficient of an axis is an input. The lepton number unit is a convention.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.ChargedLepton

open Constants Photon

/-- First axis, electron or positron. -/
def electron : Generation := .first

/-- Second axis, muon or antimuon. -/
def muon : Generation := .second

/-- Third axis, tau or antitau. -/
def tau : Generation := .third

/-- Spin and memory on one of the three axes. -/
abbrev Label := Generation × Orientation

/-- The inverse clock at the opposite charge on this axis. -/
def partner (l : Label) : Label := (l.1, l.2.partner)

/-- Electric charge in units of elementary charge. -/
def charge (l : Label) : ℚ := signed l.2.anti Charge.chargedLepton

/-- Signed lepton number. -/
def number (l : Label) : ℚ := signed l.2.anti 1

/-- Rest mass in units of Planck mass. -/
noncomputable def mass (s : Spectrum) (l : Label) : ℝ := s.mass .lepton l.1

/-- Particle charge is negative on all three axes, for either projection. -/
theorem charges (g : Generation) (d : Direction) :
    charge (g, ⟨false, d⟩) = -1 ∧ charge (g, ⟨true, d⟩) = 1 := by
  norm_num [charge, signed, memory, Photon.coordinate, Charge.chargedLepton, Charge.neutrino]

/-- The ordered partner construction is involutive. -/
theorem reversal : ∀ l : Label, partner (partner l) = l :=
  fun l => congrArg (Prod.mk l.1) (Orientation.reversal l.2)

/-- The partner changes both signed numbers and recovers the same dispersion. -/
theorem reverse_values (s : Spectrum) (l : Label) (p : ℝ) :
    charge (partner l) = -charge l ∧ number (partner l) = -number l ∧
      Flow.energy (mass s (partner l)) p = Flow.energy (mass s l) p ∧
      Spin.half (partner l).2.turn = -Spin.half l.2.turn :=
  ⟨signed_reverse _ _, signed_reverse _ _, rfl, l.2.spin_reversal⟩

/-- The free massive spinor requires both chiral amplitudes at either projection. -/
theorem chiralities (s : Spectrum) (l : Label) (f : Flow) (onShell : f.rest = mass s l) :
    ∃ L R : ℂ, L ≠ 0 ∧ R ≠ 0 ∧ Spinor.Dirac l.2.turn f.rate f.net (mass s l) L R :=
  (spin_pair f (s.mass_pos .lepton l.1) onShell).1 l.2.turn

/-- Equal charge and equal mass do not distinguish the two projections.
They can still occupy distinct spin modes at the same momentum. -/
theorem opposite_spins (g : Generation) (anti : Bool) :
    ∃ pair : Label → Label → ℂ, Statistics.Exchange pair (-1) ∧
      pair (g, ⟨anti, .forward⟩) (g, ⟨anti, .backward⟩) ≠ 0 :=
  (Statistics.allowed_iff _ _).mpr fun h => by cases h

/-- At the same momentum, comparing free frequencies is equivalent to
comparing the two mass coefficients. -/
theorem equal_rates (s : Spectrum) (a b : Label) (p : ℝ) :
    Flow.energy (mass s a) p = Flow.energy (mass s b) p ↔
      s.coefficient .lepton a.1 = s.coefficient .lepton b.1 := by
  rw [Flow.energy, Flow.energy, Real.sqrt_inj (by positivity) (by positivity),
    add_right_inj, mass, mass, sq_eq_sq₀ (s.mass_pos .lepton a.1).le (s.mass_pos .lepton b.1).le,
    Spectrum.mass, Spectrum.mass,
    div_left_inj₀ (by positivity), mul_left_inj' s.vacuum.property.ne', Subtype.val_inj]

end ToE.StandardModel.Particle.ChargedLepton
