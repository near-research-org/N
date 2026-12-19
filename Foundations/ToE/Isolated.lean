module

public import ToE.Particles.Angular
public import ToE.Particles.Chiral
public import ToE.Particles.Wave

/-!
# One isolated particle through a Planck tick

`ToE.Particles` indexes the family results and their dependencies. Here one
label and one admissible flow give a common evolution for all those families.
Read the response to a quarter-turn and the free propagation phase separately.
Both advance on the same absolute tick, whether the local prime cycles or lifts.
Only the first reading necessarily returns with the representation clock.
The complex samples are mathematical amplitudes. No measurement procedure
is assumed.

## Which readings would close the gaps?

* `Mode.color_needed` exhibits different internal labels with identical
  rotation, propagation and additive numbers. A color label is independent.
* `Mode.heavier_matter` gives a second spectrum with the same single-momentum
  samples for any charged fermion. `Mode.identify_mass` proves that predicting
  one relative phase at two nearby momenta would fix the mass. N currently supplies
  no independent value for that phase.
* `Angular.half_squared` and `Angular.triplet_scalar` compute total spin on
  the chosen representations. `Spin.axial_samples_iff` shows that the clock
  alone can miss a change of four in the axial weight.
* `Chiral.doublet_weight` relates the weak and additive weights once the
  doublet assignments are supplied. `Chiral.reverse_weights` checks reversal.

The positive rate is measured in Planck energies. Multiplying by Units.energy
converts it to either action convention. Flow.physical_shell proves the conversion.
-/

@[expose] public section

namespace N.Particle

open Planck

/-- A single mode on a nonnegative ray at fixed spectral parameters.
Confinement limits the physical interpretation of the colored basis labels. -/
@[ext] structure Mode (s : Spectrum) (a : Boson.Parameters) where
  /-- Internal state, including the spin projection. -/
  label : Label
  /-- Two spatial rates for the mode. -/
  flow : Flow
  /-- Along the momentum if moving, or a chosen spin axis at rest. -/
  onRay : 0 ≤ flow.net
  /-- The mass measured by the flow is the rest scale for this label. -/
  shell : flow.rest = Label.mass s a label

namespace Mode

noncomputable section

variable {s : Spectrum} {a : Boson.Parameters}

/-- Every internal label supports every positive momentum. -/
theorem exists_at (s : Spectrum) (a : Boson.Parameters) (label : Label)
    (p : ℝ) (hp : 0 < p) :
    ∃ m : Mode s a, m.label = label ∧ m.flow.net = p := by
  obtain ⟨f, ⟨mass, net⟩, _⟩ := Label.motion s a label p hp
  exact ⟨⟨label, f, net.symm ▸ hp.le, mass⟩, rfl, net⟩

/-- Exactly the massive labels admit a rest mode. A spin axis can still be chosen. -/
theorem rest_iff (s : Spectrum) (a : Boson.Parameters) (label : Label) :
    (∃ m : Mode s a, m.label = label ∧ m.flow.net = 0) ↔ 0 < Label.mass s a label := by
  constructor
  · rintro ⟨m, rfl, rest⟩
    rw [← m.shell, m.flow.at_rest rest]
    exact m.flow.positive
  · intro heavy
    have live : 0 < Flow.energy (Label.mass s a label) 0 := by unfold Flow.energy; positivity
    obtain ⟨_, net, mass⟩ := Flow.recover heavy.le live
    exact ⟨⟨_, _, net.ge, mass⟩, rfl, net⟩

/-- Embed a photon of either handedness into the common free spectrum. -/
def photon (s : Spectrum) (a : Boson.Parameters) (m : Photon.Mode) : Mode s a where
  label := .inr (.photon m.direction)
  flow := Flow.photon m
  onRay := by simpa [Flow.photon, Flow.net] using m.positive.le
  shell := (Flow.photon_values m .quarters).2.2.2

variable (m : Mode s a)

/-- The same free wave equation applies to all labels on the chosen axis. -/
theorem equation (x t : ℝ) :
    deriv (deriv (m.flow.wave x)) t - deriv (deriv (fun y => m.flow.wave y t)) x +
      (Label.mass s a m.label : ℂ) ^ 2 * m.flow.wave x t = 0 :=
  (m.flow.equation_iff (Label.mass_nonneg s a m.label) x t).mpr m.shell

/-- The massless labels in the minimal model exhaust the light-speed modes. -/
theorem light_iff :
    |m.flow.velocity| = 1 ↔
      (∃ d, m.label = .inr (.photon d)) ∨ (∃ i d, m.label = .inr (.gluon i d)) ∨
      (∃ g anti, m.label = .inl (.neutrino g anti)) := by
  rw [m.flow.light_iff, m.shell]
  rcases m.label with (l | ⟨g, anti⟩ | q) | b
  · simp [Label.mass, Fermion.mass, ChargedLepton.mass, (s.mass_pos .lepton l.1).ne']
  · simp [Label.mass, Fermion.mass]
  · simp [Label.mass, Fermion.mass, Quark.mass, (s.mass_pos (Quark.sector q.1.1) q.1.2).ne']
  · cases b <;> simp [Label.mass, Boson.Species.massless_iff, Boson.species]

/-- A comparison with opposite internal weights leaves the entire flow intact. -/
def partner : Mode s a where
  label := Label.partner m.label
  flow := m.flow
  onRay := m.onRay
  shell := by rw [Label.partner_mass, m.shell]

/-- The existing photon reversal agrees with the family pairing. -/
theorem photon_partner (s : Spectrum) (a : Boson.Parameters) (p : Photon.Mode) :
    (photon s a p).partner = photon s a p.reverse := by
  rcases p with ⟨d, r, h⟩
  cases d <;> rfl

/-- Recover the complete mode, including the original polarization. -/
theorem twice : m.partner.partner = m := by
  exact Mode.ext (Label.roundTrip s a m.label m.flow.net).1 rfl

/-- A local rotation factor and a space-time phase at a fixed position. -/
def sample (x : ℝ) (n : ℕ) : ℂ × ℂ :=
  (Spin.axial (Label.projection m.label) n, m.flow.wave x n)

/-- Changing to the inverse local clock inverts only the rotation factor. -/
theorem partner_sample (x : ℝ) (n : ℕ) :
    (m.partner.sample x n).1 * (m.sample x n).1 = 1 ∧
      (m.partner.sample x n).2 = (m.sample x n).2 := by
  refine ⟨?_, rfl⟩
  simp only [sample, partner, (Label.roundTrip s a m.label m.flow.net).2.2.1,
    Spin.axial, Complex.ofReal_neg, neg_neg, neg_mul, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]

/-- Both photon readings recover the isolated photon theorems at each tick. -/
theorem photon_sample (s : Spectrum) (a : Boson.Parameters) (p : Photon.Mode)
    (x : ℝ) (n : ℕ) :
    ((photon s a p).sample x n).1 = Spin.axial (p.spin n) n ∧
      ((photon s a p).sample x n).2 • p.amplitude 0 = p.wave x n := by
  exact ⟨congrArg (fun w => Spin.axial w n) (Boson.photon_projection p n),
    Flow.photon_wave p x n⟩

universe 𝒩 𝒦𝒾𝓇𝒶

variable {before : Sort 𝒩} {after : Sort (𝒩 + 1)} {localState : Sort 𝒦𝒾𝓇𝒶}

attribute [local implicit_reducible] N.implies

/-- During free motion the mode is fixed. A cycle and a lift use the same
step in the two readings and retain the absolute update supplied by N. -/
def advance (tick : Tick before after localState) (state : PProd before (ℂ × ℂ)) :
    PProd after (ℂ × ℂ) :=
  ⟨tick.advance state.1, state.2 * m.sample 0 1⟩

/-- The closed form for every observed tick follows the one-step update. -/
theorem advance_sample (tick : Tick before after localState) (memory : before)
    (x : ℝ) (n : ℕ) :
    m.advance tick ⟨memory, m.sample x n⟩ =
      ⟨tick.advance memory, m.sample x (n + 1)⟩ := by
  have step : m.flow.wave x (n + 1) = m.flow.wave x n * m.flow.wave 0 1 := by
    simpa only [add_zero] using m.flow.translate x n 0 1
  simp only [advance, sample, Prod.mk_mul_mk, Nat.cast_succ, Nat.cast_zero, zero_add, step]
  congr 3
  unfold Spin.axial
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- The rotation memory at one odd-prime return is the sign of a full turn.
A fermion needs one more such return for its amplitude to come back. -/
theorem prime_return {p : ℕ} (odd : Odd p) (x : ℝ) :
    (m.sample x (4 * p)).1 = Label.fullTurn m.label ∧
      (m.sample x (8 * p)).1 = 1 := by
  have times (k : ℕ) : (m.sample x (4 * k)).1 = Label.fullTurn m.label ^ k := by
    simp only [sample, Spin.axial, Label.fullTurn, ← Complex.exp_natCast_mul]
    push_cast
    congr 1
    ring
  rw [times, show 8 * p = 4 * (2 * p) by ring, times, pow_mul, Label.turn_sign]
  cases m.label <;> simp [odd.neg_one_pow]

/-- Exact limit of both readings at fixed momentum. The low-spin bound
eliminates rotation aliases. The positive energy still admits whole turns. -/
theorem samples_iff {s' : Spectrum} {a' : Boson.Parameters} (other : Mode s' a')
    (same : m.flow.net = other.flow.net) :
    (∀ x n, m.sample x n = other.sample x n) ↔
      Label.projection m.label = Label.projection other.label ∧
      ∃ k : ℤ, m.flow.rate = other.flow.rate + k * (2 * Real.pi) := by
  rw [← m.flow.samples_iff other.flow same]
  constructor
  · intro agree
    exact ⟨(Label.same_projection _ _).mp fun n _ => congrArg Prod.fst (agree 0 n),
      fun x n => congrArg Prod.snd (agree x n)⟩
  · rintro ⟨spin, wave⟩ x n
    simp only [sample, spin, wave]

/-- The free photon and each of the eight gluon basis modes can have the
same readings, charges Q, L and B, and even the same evolution on every
Planck tick. Distinguishing them requires information such as color. -/
theorem color_needed (s : Spectrum) (a : Boson.Parameters) (p : Photon.Mode)
    (axis : Color.GluonAxis) :
    ∃ g : Mode s a, g.label = .inr (.gluon axis p.direction) ∧
      g.label ≠ (photon s a p).label ∧
      Label.numbers g.label = Label.numbers (photon s a p).label ∧
      g.flow = (photon s a p).flow ∧ (∀ x n, g.sample x n = (photon s a p).sample x n) ∧
      ∀ tick : Tick before after localState, g.advance tick = (photon s a p).advance tick := by
  let g : Mode s a := { photon s a p with label := .inr (.gluon axis p.direction) }
  exact ⟨g, rfl, by simp [g, photon], rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The same charged fermion label can have a larger mass with exactly the
same rotation and propagation samples at a given momentum. Change only its
mass coefficient in the spectrum, preserving even the vacuum scale. -/
theorem heavier_matter (fermion : ∃ f, m.label = .inl f) (massive : 0 < m.flow.rest) :
    ∃ i : Sector, ∃ j : Generation, ∃ s' : Spectrum, ∃ other : Mode s' a, s'.vacuum = s.vacuum ∧
      (∀ k g, (k, g) ≠ (i, j) → s'.mass k g = s.mass k g) ∧
      other.label = m.label ∧ other.flow.net = m.flow.net ∧ other.flow.rest > m.flow.rest ∧
      ∀ x n, other.sample x n = m.sample x n := by
  have witness : ∃ i j, ∀ s' : Spectrum, Label.mass s' a m.label = s'.mass i j := by
    rw [m.shell] at massive
    rcases fermion with ⟨l | ⟨g, anti⟩ | q, h⟩
    · exact ⟨.lepton, l.1, by rw [h]; intro; rfl⟩
    · rw [h] at massive
      exact (lt_irrefl (0 : ℝ) massive).elim
    · exact ⟨Quark.sector q.1.1, q.1.2, by rw [h]; intro; rfl⟩
  obtain ⟨i, j, matter⟩ := witness
  obtain ⟨f, same, heavier, _, agree⟩ := m.flow.heavier
  have live : 0 < f.rest := massive.trans heavier
  let table (k : Sector) (g : Generation) : Positive :=
    if (k, g) = (i, j) then ⟨f.rest, live⟩ else ⟨s.mass k g, s.mass_pos k g⟩
  obtain ⟨s', fixed, values⟩ := Spectrum.free_masses s.vacuum table
  have mass : f.rest = Label.mass s' a m.label := by rw [matter, values]; simp [table]
  have pos : 0 ≤ f.net := same.symm ▸ m.onRay
  refine ⟨i, j, s', ⟨m.label, f, pos, mass⟩, fixed, ?_, rfl, same, heavier, ?_⟩
  · intro k g distinct
    rw [values]
    simp only [table, ite_eq_right distinct]
  · intro x n
    simp only [sample, agree]

/-- Nearby momenta suffice to rule out the preceding ambiguity for *any*
family. Compare just the relative phase after one tick for the same label. -/
theorem identify_mass {s' : Spectrum} {a' : Boson.Parameters}
    (b : Mode s a) (c d : Mode s' a')
    (fixed : b.label = m.label) (first : c.label = m.label) (second : d.label = m.label)
    (low : m.flow.net = c.flow.net) (high : b.flow.net = d.flow.net)
    (gap : m.flow.net < b.flow.net) (close : b.flow.net - m.flow.net < 2 * Real.pi)
    (relative : m.flow.relative b.flow = c.flow.relative d.flow) :
    Label.mass s a m.label = Label.mass s' a' m.label := by
  have mass := m.flow.two_momenta b.flow c.flow d.flow m.onRay gap close low high
    (by rw [m.shell, b.shell, fixed]) (by rw [c.shell, d.shell, first, second])
    relative
  rwa [m.shell, c.shell, first] at mass

end

end Mode

end N.Particle
