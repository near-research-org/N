module

public import ToE.StandardModel.Bosons
public import ToE.StandardModel.ChargedLeptons
public import ToE.StandardModel.Neutrinos
public import ToE.StandardModel.Quarks
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.DeriveFintype

/-!
# Isolated states at a fixed positive momentum

Read each label in the direction of motion. For the minimal Standard Model
a neutrino has one chiral state per flavor and its antiparticle has the other.
The massive extension is considered separately in Neutrinos.

Partner means the N pairing that reverses both signed memory and the local
axial weight. Self-conjugate species still have their own polarization states.
The species and representations come from the Standard Model. Closure of the
clock alone does not imply this list, its mass parameters or spin-statistics.

## Reading the deductions

* Photon. The signed clock supplies two circular states. The fixed-ray
  wave uses a free positive rate. Photon.Mode.samples_energy_iff says exactly
  when sampling it produces the signed memory readings. Photon.Mode.Antiparticle pairs
  inverse directions at the same energy within this one species.
  Neutrality follows if the charge action preserves the signed memory readings.
  An arbitrary complex ray alone does not enforce this condition.
* Charged leptons. Spin.lifted_period gives the extra sign on an odd prime
  cycle once a spinor lift is chosen. Generation.invariant_iff_constant
  rules out explaining a mass splitting by a cycle-invariant reading.
  Generation.resolve_axis gives the three possible unsigned axes on the
  chosen Hurwitz shell. Interpreting them as generations is a model choice.
* Neutrinos. The census uses one massless helicity per particle or antiparticle.
  Neutrino.mass_split and Neutrino.probability constrain a massive extension.
  Neutrino.descend_iff and Neutrino.same_amplitude show why these tests leave
  the Dirac or Majorana identity open. The mixing matrix and masses are inputs.
* Quarks. Charge.from_traces gives the fractional charges conditional on
  the chiral field content, doublet spacing and two trace laws. The absolute
  electric unit and the choice of three colors are inputs. Spectrum.free_masses
  shows why none of the nine charged-fermion masses are fixed.
* Gluons. Color.dimension and Vector.massless give eight color coordinates
  and two polarizations for the assumed traceless massless representation.
* W, Z and Higgs. Neutral.spectrum and Neutral.higgs_curvature derive the modes
  from the electroweak forms. Neutral.fit_masses exhibits their remaining
  freedom. The vacuum scale and coefficients need independent information.
* All families. Label.motion recovers unique rates from rest and momentum.
  Label.turn_sign distinguishes the rotation phases. Statistics.clock_weights
  admits both exchange signs, so identifying exchange with full rotation
  remains a physical input. Label.exchange_iff shows its exact consequence
  for two slots. The common free evolution is in ToE.Isolated.

The number of families, assignments of the representations and dynamical laws
do not follow just from choosing Planck units. No interaction rules are used.
-/

@[expose] public section

namespace ToE.StandardModel.Particle

open N Constants Photon

deriving instance DecidableEq for Time.Direction

instance : Fintype Direction where
  elems := {.forward, .backward}
  complete x := by cases x <;> simp

instance : Fintype Modifier where
  elems := {.θ, .π, .τ}
  complete x := by cases x <;> simp

deriving instance Fintype for Orientation

instance : Fintype Quark.Row where
  elems := {.upper, .lower}
  complete x := by cases x <;> simp

/-- Internal basis at a fixed momentum, including antiparticles. -/
inductive Fermion where
  /-- A charged lepton with both spin states available. -/
  | charged (label : ChargedLepton.Label)
  /-- A minimal chiral neutrino or antineutrino. -/
  | neutrino (flavor : Generation) (anti : Bool)
  /-- A quark or antiquark with color and spin. -/
  | quark (label : Quark.Label)
  deriving Fintype

/-- Reversing traversal acts on the signed spin independently of memory. -/
def inverseTurn : Direction → Direction
  | .forward => .backward
  | .backward => .forward

/-- A half-spin reading changes sign under reversal. -/
theorem half_inverse (d : Direction) : Spin.half (inverseTurn d) = -Spin.half d := by
  cases d <;> simp [inverseTurn, Spin.half_forward, Spin.half_backward]

namespace Fermion

/-- Charged lepton, minimal chiral neutrino, or quark. -/
def turn : Fermion → Direction
  | .charged l => l.2.turn
  | .neutrino _ anti => Neutrino.direction anti
  | .quark q => q.2.2

/-- Reverse the direction and the signed internal data. -/
def partner : Fermion → Fermion
  | .charged l => .charged (ChargedLepton.partner l)
  | .neutrino g anti => .neutrino g (!anti)
  | .quark q => .quark (Quark.partner q)

/-- The additive labels in the order electric charge, lepton number,
baryon number. -/
def numbers : Fermion → ℚ × ℚ × ℚ
  | .charged l => (ChargedLepton.charge l, ChargedLepton.number l, 0)
  | .neutrino _ anti => (Charge.neutrino, signed anti 1, 0)
  | .quark q => (Quark.charge q, 0, Quark.baryon q)

/-- Mass in Planck units for the minimal chiral spectrum. -/
noncomputable def mass (s : Spectrum) : Fermion → ℝ
  | .charged l => ChargedLepton.mass s l
  | .neutrino _ _ => 0
  | .quark q => Quark.mass s q

theorem mass_nonneg (s : Spectrum) (x : Fermion) : 0 ≤ mass s x := by
  rcases x with l | ⟨_, _⟩ | q
  · exact (s.mass_pos .lepton l.1).le
  · exact le_rfl
  · exact (s.mass_pos (Quark.sector q.1.1) q.1.2).le

/-- The two observations of a paired state agree in mass and reverse the
spin and each additive number. -/
theorem partner_laws (s : Spectrum) (x : Fermion) :
    partner (partner x) = x ∧ mass s (partner x) = mass s x ∧
      numbers (partner x) = -numbers x ∧ Spin.half (turn (partner x)) = -Spin.half (turn x) := by
  rcases x with l | ⟨g, anti⟩ | q
  · obtain ⟨electric, lepton, _, spin⟩ := ChargedLepton.reverse_values s l 0
    exact ⟨congrArg charged (ChargedLepton.reversal l), rfl, by simp [numbers, partner,
      electric, lepton], spin⟩
  · cases anti <;> norm_num [numbers, partner, mass, turn, Neutrino.direction,
      Spin.half_forward, Spin.half_backward, Charge.neutrino, signed, memory, Photon.coordinate]
  · obtain ⟨electric, baryon, same, spin⟩ := Quark.reverse_values s q
    exact ⟨congrArg quark (Quark.reversal q), same,
      by simp [numbers, partner, electric, baryon], spin⟩

/-- The two-rate rest scale tests compatibility with each fermion label. -/
theorem free_iff (s : Spectrum) (x : Fermion) (f : Flow) :
    (∃ L R : ℂ, (L ≠ 0 ∨ R ≠ 0) ∧ Spinor.Dirac (turn x) f.rate f.net (mass s x) L R) ↔
      f.rest = mass s x :=
  spinor_iff f (turn x) (mass_nonneg s x)

/-- The exclusion test applies to every complete fermion mode. -/
theorem exclusion (pair : Fermion → Fermion → ℂ) (odd : Statistics.Exchange pair (-1))
    (x : Fermion) : pair x x = 0 := Statistics.exclusion odd x

end Fermion

namespace Boson

/-- The two lightlike sectors, charged and neutral massive vectors, and radial scalar.
The three modifiers index spin projections in a massive vector. -/
inductive Label where
  /-- One transverse photon. -/
  | photon (turn : Direction)
  /-- One transverse color mode. -/
  | gluon (axis : Color.GluonAxis) (turn : Direction)
  /-- One polarization of W⁺ or W⁻. -/
  | w (negative : Bool) (polarization : Modifier)
  /-- One polarization of the Z. -/
  | z (polarization : Modifier)
  /-- One scalar mode. -/
  | higgs
  deriving Fintype

/-- Forget polarization and color. -/
def species : Label → Species
  | .photon _ => .photon
  | .gluon _ _ => .gluon
  | .w negative _ => .w negative
  | .z _ => .z
  | .higgs => .higgs

/-- Axial weights in units of ℏ. Only the massive vectors retain a longitudinal zero. -/
noncomputable def projection : Label → ℝ
  | .photon d | .gluon _ d => Spin.vector d d
  | .w _ m | .z m => Photon.coordinate m
  | .higgs => 0

/-- Reverse each polarization and the appropriate internal weight. -/
def partner : Label → Label
  | .photon d => .photon (inverseTurn d)
  | .gluon i d => .gluon (Color.reverseAxis i) (inverseTurn d)
  | .w negative m => .w (!negative) (opposite m)
  | .z m => .z (opposite m)
  | .higgs => .higgs

/-- Compare species reversal with the full involution on the mode labels. -/
theorem partner_laws (x : Label) :
    partner (partner x) = x ∧ species (partner x) = (species x).partner ∧
      projection (partner x) = -projection x := by
  have twice (d : Direction) : inverseTurn (inverseTurn d) = d := by cases d <;> rfl
  have color (i : Color.GluonAxis) : Color.reverseAxis (Color.reverseAxis i) = i :=
    Color.reverseAxis_twice i
  have sign (m : Modifier) : Photon.coordinate (opposite m) = -Photon.coordinate m := by
    cases m <;> rfl
  cases x <;>
    simp [partner, twice, color, projection, species, Species.partner, Spin.vector, half_inverse,
      opposite_twice, sign]

/-- The two photon labels give exactly the signed projection read from successive ticks. -/
theorem photon_projection (m : Photon.Mode) (n : ℕ) :
    projection (.photon m.direction) = m.spin n := by
  rw [projection, Spin.vector, ← two_mul, Spin.half_at m.direction n, Photon.Mode.spin]

/-- All boson labels admit arbitrary occupation in the symmetric representation. -/
theorem occupation (label : Label) (n : ℕ) :
    (MvPolynomial.X label : MvPolynomial Label ℂ) ^ n ≠ 0 := Statistics.bosonic label n

end Boson

/-- Independent labels at a fixed positive momentum in the minimal chiral model.
This counts internal degrees of freedom, including antiparticles, once each. -/
theorem census : Fintype.card Fermion = 90 ∧ Fintype.card Boson.Label = 28 := by
  decide +kernel

/-- Internal labels in the two statistics sectors. -/
abbrev Label := Fermion ⊕ Boson.Label

namespace Label

noncomputable section

/-- Suppose a discrete memory, a clock direction and one of four positions
recover the whole basis label at fixed momentum. The memory then needs at
least fifteen possible values. Any prime index or rate used to tell labels
apart must also be counted as memory in this bound. -/
theorem memory_bound {Memory : Type*} [Fintype Memory]
    (store : Label → Memory × Direction × Fin 4)
    (read : Memory × Direction × Fin 4 → Label)
    (recover : ∀ l : Label, read (store l) = l) : 15 ≤ Fintype.card Memory := by
  have inj : Function.Injective store :=
    fun x y same => (recover x).symm.trans ((congrArg read same).trans (recover y))
  have count := Fintype.card_le_of_injective store inj
  have directions : Fintype.card Direction = 2 := by decide
  rw [Fintype.card_sum, census.1, census.2, Fintype.card_prod, Fintype.card_prod, directions,
    Fintype.card_fin] at count
  omega

/-- The model parameters determine the rest rate, independent of momentum. -/
def mass (s : Spectrum) (a : Boson.Parameters) : Label → ℝ
  | .inl f => Fermion.mass s f
  | .inr b => Boson.Species.mass s.vacuum a (Boson.species b)

/-- Compare the N partner at the same spatial momentum. -/
def partner : Label → Label := Sum.map Fermion.partner Boson.partner

/-- Electric charge, lepton number and baryon number in the chosen normalization. -/
def numbers : Label → ℚ × ℚ × ℚ
  | .inl f => Fermion.numbers f
  | .inr b => ((Boson.species b).charge, 0, 0)

/-- A single signed projection in units of reduced Planck action. -/
def projection : Label → ℝ
  | .inl f => Spin.half (Fermion.turn f)
  | .inr b => Boson.projection b

/-- A full rotation about the momentum axis. -/
def fullTurn (x : Label) : ℂ :=
  Complex.exp (-(projection x : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I)

/-- The full-turn phase computed from the clock distinguishes the two sectors. -/
theorem turn_sign (x : Label) :
    fullTurn x = Sum.elim (fun _ => -1) (fun _ => 1) x := by
  cases x with
  | inl f => exact Spin.one_turn (Fermion.turn f)
  | inr b =>
    have transverse (d : Direction) :
        Complex.exp (-(Spin.vector d d : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Spin.product, Spin.one_turn]
      norm_num
    have axial (m : Modifier) :
        Complex.exp (-((Photon.coordinate m : ℝ) : ℂ) *
          ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      cases m <;> norm_num [Photon.coordinate, Complex.exp_neg, Complex.exp_two_pi_mul_I]
    change fullTurn (.inr b) = 1
    cases b <;> simp only [fullTurn, projection, Boson.projection]
    · apply transverse
    · apply transverse
    · apply axial
    · apply axial
    · simp

/-- In this basis every projection is in the low-spin interval. -/
theorem projection_bound (x : Label) : |projection x| ≤ 1 := by
  have vector (d : Direction) : |Spin.vector d d| ≤ 1 := by
    rcases (Spin.vector_range _).mp ⟨d, d, rfl⟩ with h | h | h <;> norm_num [h]
  have axis (m : Modifier) : |(Photon.coordinate m : ℝ)| ≤ 1 := by
    cases m <;> norm_num [Photon.coordinate]
  cases x with
  | inl f =>
    rcases Spin.half_values f.turn with h | h <;> norm_num [projection, h]
  | inr b =>
    cases b <;> simp only [projection, Boson.projection]
    · exact vector _
    · exact vector _
    · exact axis _
    · exact axis _
    · simp

/-- Resolving the four rotation samples fixes the axial projection within
the chosen basis. Degeneracies of charge, color and generation remain. -/
theorem same_projection (x y : Label) :
    (∀ n : ℕ, n < 4 → Spin.axial (projection x) n = Spin.axial (projection y) n) ↔
      projection x = projection y :=
  ⟨Spin.axial_unique (projection_bound x) (projection_bound y), fun h _ _ => by rw [h]⟩

/-- Assume exchange acts by the phase of a full rotation. Under that
spin-statistics input a two-slot signal exists exactly for distinct modes
or for a bosonic species. Here the slots carry complete mode labels. -/
theorem exchange_iff {M : Type*} (x : Label) (a b : M) :
    (∃ pair, Statistics.Exchange pair (fullTurn x) ∧ pair a b ≠ 0) ↔
      a ≠ b ∨ (∃ v, x = .inr v) := by
  rw [turn_sign]
  cases x with
  | inl f => simp [Statistics.allowed_iff]
  | inr v =>
    refine iff_of_true ?_ (.inr ⟨v, rfl⟩)
    exact ⟨fun _ _ => 1, fun _ _ => (one_mul _).symm, one_ne_zero⟩

/-- The N partner retains the same rest scale for all modes. -/
theorem partner_mass (s : Spectrum) (a : Boson.Parameters) (x : Label) :
    mass s a (partner x) = mass s a x := by
  cases x with
  | inl f => exact (Fermion.partner_laws s f).2.1
  | inr b =>
    change Boson.Species.mass _ _ (Boson.species (Boson.partner b)) = _
    rw [(Boson.partner_laws b).2.1]
    exact (Boson.Species.reverse_values _ _ _).2.2

/-- A comparison at fixed momentum reverses the signed readings but keeps the
positive energy. Applying the same rule again recovers even color and polarization. -/
theorem roundTrip (s : Spectrum) (a : Boson.Parameters) (x : Label) (p : ℝ) :
    partner (partner x) = x ∧ numbers (partner x) = -numbers x ∧
      projection (partner x) = -projection x ∧
      Flow.energy (mass s a (partner x)) p = Flow.energy (mass s a x) p := by
  rw [partner_mass]
  cases x with
  | inl f =>
    obtain ⟨again, _, reversed, spin⟩ := Fermion.partner_laws s f
    exact ⟨congrArg Sum.inl again, reversed, spin, rfl⟩
  | inr b =>
    obtain ⟨again, species, spin⟩ := Boson.partner_laws b
    obtain ⟨_, charge, _⟩ := Boson.Species.reverse_values s.vacuum a (Boson.species b)
    exact ⟨congrArg Sum.inr again, by simp [partner, numbers, species, charge], spin, rfl⟩

theorem mass_nonneg (s : Spectrum) (a : Boson.Parameters) (x : Label) : 0 ≤ mass s a x := by
  cases x with
  | inl f => exact Fermion.mass_nonneg s f
  | inr b => exact Boson.Species.mass_nonneg _ _ _

/-- Existence and uniqueness of the two rates along a fixed positive momentum.
All labels use the same clock calibration. -/
theorem motion (s : Spectrum) (a : Boson.Parameters) (x : Label) (p : ℝ) (hp : 0 < p) :
    ∃! f : Flow, f.rest = mass s a x ∧ f.net = p := by
  have hm := mass_nonneg s a x
  have live : 0 < Flow.energy (mass s a x) p := by unfold Flow.energy; positivity
  obtain ⟨rate, net, rest⟩ := Flow.recover hm live
  refine ⟨_, ⟨rest, net⟩, ?_⟩
  rintro f ⟨m, k⟩
  have total := f.rate_eq
  rw [m, k] at total
  change f.rate = Flow.energy (mass s a x) p at total
  rw [← rate] at total
  rw [← net] at k
  unfold Flow.rate at total
  unfold Flow.net at k
  ext <;> linarith

end

end Label

end ToE.StandardModel.Particle
