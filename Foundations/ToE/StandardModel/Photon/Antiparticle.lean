module

public import ToE.StandardModel.Photon.Symmetry

/-!
# Antiparticles of isolated photon modes in N

Work on a fixed propagation ray. First find all modes with the same energy,
leaving the spin sign free. Then compare their local evolution and charge.
An inverse of a local turn still advances absolute time.
-/

@[expose] public section

namespace ToE.StandardModel.Photon.Mode

open Constants

variable (m : Mode)

/-- Exchange the two ways of reading the clock at the same energy. -/
def reverse : Mode :=
  { m with direction := match m.direction with
      | .forward => .backward
      | .backward => .forward }

/-- The two traversals are distinct. -/
theorem reverse_ne : m.reverse ≠ m := by
  intro h
  have hd := congrArg Mode.direction h
  cases m with
  | mk d r pos => cases d <;> contradiction

/-- Reversing twice restores the complete mode. -/
theorem reverse_twice : m.reverse.reverse = m := by
  obtain ⟨d, r, pos⟩ := m
  cases d <;> rfl

/-- Energy alone leaves precisely two possibilities on the chosen ray. -/
theorem energy_fiber (other : Mode) (u : Units) :
    other.energy u = m.energy u ↔ other = m ∨ other = m.reverse := by
  constructor
  · intro h
    have nz : u.energy ≠ 0 := by
      intro zero
      have bad := m.energy_positive u
      rw [energy, zero, mul_zero] at bad
      exact (lt_irrefl 0) bad
    have ratio : other.ratio = m.ratio := mul_right_cancel₀ nz h
    obtain ⟨a, r, hr⟩ := m
    obtain ⟨b, s, hs⟩ := other
    change s = r at ratio
    subst s
    cases a <;> cases b <;> first | exact .inl rfl | exact .inr rfl
  · rintro (rfl | rfl) <;> rfl

/-- Signed axial spin in units of ħ, extracted from two consecutive ticks. -/
def spin (n : ℕ) : ℤ :=
  handedness (atTick m.direction n) (atTick m.direction (n + 1))

/-- The reading is the eigenvalue of the helicity operator at every tick. -/
theorem spin_eigen (n : ℕ) :
    helicity (m.amplitude n) = (m.spin n : ℂ) • m.amplitude n :=
  m.helicity_at n

/-- Reversing the local turn flips signed spin while preserving its magnitude. -/
theorem reverse_spin (i j : ℕ) :
    m.reverse.spin j = -m.spin i ∧ |m.reverse.spin j| = |m.spin i| := by
  simp only [spin, handedness_at, reverse]
  cases m.direction <;> norm_num

/-- Changing traversal is exactly what flips the signed spin. Neither clock
has to start at a preferred tick. -/
theorem spin_flip_iff (other : Mode) (i j : ℕ) :
    other.spin j = -m.spin i ↔ other.direction ≠ m.direction := by
  simp only [spin, handedness_at]
  cases m.direction <;> cases other.direction <;> norm_num

/-- A half turn changes the two signs without changing the signed spin. -/
theorem spin_half_cycle (n : ℕ) : m.spin (n + 2) = m.spin n := by
  simp only [spin, handedness_at]

/-- This inverse works on every starting phase and in both orders. -/
theorem undo (p : Phase) :
    m.reverse.direction.turn (m.direction.turn p) = p ∧
    m.direction.turn (m.reverse.direction.turn p) = p := by
  obtain ⟨d, r, hr⟩ := m
  cases d
  · exact ⟨turn_roundTrip p, reverse_roundTrip p⟩
  · exact ⟨reverse_roundTrip p, turn_roundTrip p⟩

/-- The inverse law singles out one partner without specifying its direction or spin. -/
theorem inverse_iff (other : Mode) (u : Units) :
    (other.energy u = m.energy u ∧
      ∀ p, other.direction.turn (m.direction.turn p) = p) ↔ other = m.reverse := by
  constructor
  · rintro ⟨energyEq, undoStep⟩
    rcases (m.energy_fiber other u).mp energyEq with rfl | same
    · have impossible := undoStep start
      rw [half_turn] at impossible
      contradiction
    · exact same
  · rintro rfl
    exact ⟨rfl, fun p => (m.undo p).1⟩

/-- An isolated partner in N has the same energy and momentum on this ray
and opposite internal charges. The direction and signed spin are left free. -/
def Partner (other : Mode) (u : Units) : Prop :=
  other.energy u = m.energy u ∧ other.momentum u = m.momentum u ∧
    ∀ q, m.ChargeOnTicks u q ↔ other.ChargeOnTicks u (-q)

/-- Both modes meet the charge and kinematic conditions. These conditions alone
cannot distinguish the original traversal from its inverse. -/
theorem partner_iff (other : Mode) (u : Units) :
    m.Partner other u ↔ other = m ∨ other = m.reverse := by
  constructor
  · exact fun h => (m.energy_fiber other u).mp h.1
  · rintro (rfl | rfl) <;> exact ⟨rfl, rfl, fun q => by simp [tick_charge_iff]⟩

/-- The distinct partner is exactly the inverse local clock, at every energy. -/
theorem distinct_partner_iff (other : Mode) (u : Units) :
    (m.Partner other u ∧ other ≠ m) ↔ other = m.reverse := by
  rw [partner_iff]
  exact ⟨fun h => h.1.resolve_left h.2, by rintro rfl; exact ⟨.inr rfl, m.reverse_ne⟩⟩

/-- In N the antiparticle relation names the distinct partner of a directed mode.
The two modes belong to the same photon species. -/
def Antiparticle (other : Mode) (u : Units) : Prop :=
  m.Partner other u ∧ other ≠ m

/-- The two spin readings distinguish the partner without testing mode identity.
Energy fixes the scale. Handedness then decides which of the two modes we have. -/
theorem antiparticle_iff_opposite_spin (other : Mode) (u : Units) (i j : ℕ) :
    m.Antiparticle other u ↔
      other.energy u = m.energy u ∧ other.spin j = -m.spin i := by
  constructor
  · intro h
    have eq := (m.distinct_partner_iff other u).mp h
    exact ⟨h.1.1, eq.symm ▸ (m.reverse_spin i j).1⟩
  · rintro ⟨energyEq, flip⟩
    have changed := (m.spin_flip_iff other i j).mp flip
    exact ⟨(m.partner_iff other u).mpr ((m.energy_fiber other u).mp energyEq),
      fun eq => changed (congrArg Mode.direction eq)⟩

/-- At fixed energy, handedness alone identifies the antiparticle in N. -/
theorem antiparticle_iff_handedness (other : Mode) (u : Units)
    (sameEnergy : other.energy u = m.energy u) :
    m.Antiparticle other u ↔ other.direction ≠ m.direction :=
  (m.antiparticle_iff_opposite_spin other u 0 0).trans <|
    (and_iff_right sameEnergy).trans (m.spin_flip_iff other 0 0)

/-- Independently, a round trip on every Planck phase detects exactly the
opposite handedness at fixed energy. The starting ticks can be different. -/
theorem opposite_spin_iff_roundTrip (other : Mode) (u : Units)
    (sameEnergy : other.energy u = m.energy u) (i j : ℕ) :
    other.spin j = -m.spin i ↔ ∀ p : Phase, other.direction.turn (m.direction.turn p) = p :=
  (and_iff_right sameEnergy).symm.trans <|
    (m.antiparticle_iff_opposite_spin other u i j).symm.trans <|
    (m.distinct_partner_iff other u).trans <|
    (m.inverse_iff other u).symm.trans (and_iff_right sameEnergy)

/-- Any isolated partner with changed traversal has opposite signed spin, even
when the initial ticks on the two clocks are chosen independently. -/
theorem partner_spin {other : Mode} {u : Units} (h : m.Partner other u)
    (changed : other.direction ≠ m.direction) (i j : ℕ) :
    other.spin j = -m.spin i ∧ |other.spin j| = |m.spin i| := by
  have distinct : other ≠ m := fun eq => changed (congrArg Mode.direction eq)
  rw [(m.distinct_partner_iff other u).mp ⟨h, distinct⟩]
  exact m.reverse_spin i j

/-- The reversed clock cannot be produced by any overall phase on the original ray. -/
theorem reverse_not_same_ray : ¬ SameRay m.reverse.amplitude m.amplitude := by
  rintro ⟨z, _, h⟩
  have eq : circular m.reverse.direction = z • circular m.direction := h 0
  have one : z = 1 := by
    have fst := congrArg Prod.fst eq
    simp only [reverse] at fst
    cases hd : m.direction <;> simpa [hd, circular_values] using fst.symm
  rw [one, one_smul] at eq
  have snd := congrArg Prod.snd eq
  simp only [reverse] at snd
  have nz := Complex.I_ne_zero
  cases hd : m.direction
  · exact nz (neg_eq_self.mp (by simpa [hd, circular_values] using snd.symm))
  · exact nz (neg_eq_self.mp (by simpa [hd, circular_values] using snd))

/-- Each photon mode has exactly one distinct partner in either unit system. -/
theorem unique_antiparticle (u : Units) :
    ∃! other, m.Antiparticle other u :=
  ⟨m.reverse, (m.distinct_partner_iff _ u).mpr rfl,
    fun other h => (m.distinct_partner_iff other u).mp h⟩

/-- The same uniqueness statement expressed in terms of traversal. -/
theorem unique_reversed_partner (u : Units) :
    ∃! other, m.Partner other u ∧ other.direction ≠ m.direction := by
  have different : m.reverse.direction ≠ m.direction := by
    simp only [reverse]
    cases m.direction <;> simp
  exact ⟨m.reverse, ⟨((m.partner_iff _ u).mpr (.inr rfl)), different⟩,
    fun other h => (m.distinct_partner_iff other u).mp
      ⟨h.1, fun eq => h.2 (congrArg Mode.direction eq)⟩⟩

end ToE.StandardModel.Photon.Mode
