module

public import ToE.StandardModel.Particles.Charge
public import ToE.StandardModel.Particles.Free
public import ToE.StandardModel.Particles.Generation
public import ToE.StandardModel.Particles.Spinor
public import ToE.StandardModel.Particles.Statistics
import Mathlib.Tactic.Linarith

/-!
# Isolated fermion modes

Take the minimal Standard Model representations as the proposed correspondence
with N. The two members of a doublet share the same generation axis. We keep
the signed memory of the species separate from the direction of the spin clock.
All momenta below are along the selected axis. Spin is helicity on its positive ray.
See Particle Data Group, Electroweak Model and Constraints on New Physics, §10.1.
-/

@[expose] public section

namespace ToE.StandardModel.Particle

open Constants Photon

/-- Positive input in standard Planck units, or dimensionless for a coefficient. -/
abbrev Positive := {x : ℝ // 0 < x}

/-- The three independent sets of charged-fermion mass coefficients. -/
inductive Sector where
  /-- The three charged leptons. -/
  | lepton
  /-- Up, charm, top. -/
  | up
  /-- Down, strange, bottom. -/
  | down
  deriving DecidableEq

/-- Mass parameters after diagonalization. No numerical mass data are fixed here. -/
structure Spectrum where
  /-- Vacuum scale in Planck units. -/
  vacuum : Positive
  /-- Positive singular values of the charged-fermion Yukawa matrices. -/
  coefficient : Sector → Generation → Positive

namespace Spectrum

noncomputable section

/-- The common doublet normalization for all charged matter. -/
def mass (s : Spectrum) (sector : Sector) (g : Generation) : ℝ :=
  s.coefficient sector g * s.vacuum.val / Real.sqrt 2

theorem mass_pos (s : Spectrum) (sector : Sector) (g : Generation) :
    0 < s.mass sector g :=
  div_pos (mul_pos (s.coefficient sector g).property s.vacuum.property) (by positivity)

/-- Any positive mass table fits at a fixed vacuum scale. The clock and
normalization alone therefore leave all nine mass values undetermined. -/
theorem free_masses (v : Positive) (table : Sector → Generation → Positive) :
    ∃ s : Spectrum, s.vacuum = v ∧ ∀ sector g, s.mass sector g = (table sector g).val := by
  let y : Sector → Generation → Positive := fun sector g =>
    ⟨(table sector g).val * Real.sqrt 2 / v.val,
      div_pos (mul_pos (table sector g).property (by positivity)) v.property⟩
  refine ⟨⟨v, y⟩, rfl, ?_⟩
  intro sector g
  simp only [mass, y, div_mul_cancel₀ _ v.property.ne']
  field_simp

/-- Distinct masses on the three axes require a broken cyclic symmetry. -/
theorem split (s : Spectrum) {sector : Sector} {a b : Generation}
    (distinct : s.mass sector a ≠ s.mass sector b) :
    ∃ g, s.coefficient sector g.cycle ≠ s.coefficient sector g := by
  by_contra! invariant
  have constant := (Generation.invariant_iff_constant _).mp invariant
  exact distinct (by rw [mass, mass, constant a, constant b])

end

end Spectrum

/-- A signed memory. The antiparticle branch reverses every additive number.
The convention is θ for the particle and τ for its antiparticle. -/
def memory (anti : Bool) : Modifier := if anti then .τ else .θ

/-- Read a conserved charge on that memory in units of its chosen scale. -/
def signed (anti : Bool) (q : ℚ) : ℚ := (Photon.coordinate (memory anti) : ℚ) * q

theorem signed_particle (q : ℚ) : signed false q = q := by
  simp [signed, memory, Photon.coordinate]

theorem signed_reverse (anti : Bool) (q : ℚ) : signed (!anti) q = -signed anti q := by
  cases anti <;> simp [signed, memory, Photon.coordinate]

/-- The memory reversal and charge readings agree with the actual tick rules. -/
theorem signed_at (anti : Bool) (q : ℚ) (unit : ℝ) (d : Direction) (n : ℕ) :
    Charge.reading (q * unit) ⟨memory anti, Photon.atTick d n⟩ = (signed anti q : ℝ) * unit := by
  simp [Charge.reading, signed, mul_assoc]

/-- A complete spin and matter label for a fixed generation, charge sector,
momentum and, for quarks, color index. -/
structure Orientation where
  /-- False denotes particle, true denotes antiparticle. -/
  anti : Bool
  /-- Either spin projection is available to massive fermions. -/
  turn : Direction

namespace Orientation

/-- Pair opposite charges and opposite axial projections in N. -/
def partner (s : Orientation) : Orientation :=
  ⟨!s.anti, match s.turn with | .forward => .backward | .backward => .forward⟩

/-- Reversal is a round trip on the complete label. -/
theorem reversal : ∀ o : Orientation, partner (partner o) = o :=
  fun ⟨a, d⟩ => by cases d <;> simp [partner]

/-- An opposite-spin partner has the same spin magnitude. -/
theorem spin_reversal (s : Orientation) :
    Spin.half s.partner.turn = -Spin.half s.turn := by
  rcases s with ⟨a, d⟩
  cases d <;> simp [partner, Spin.half_forward, Spin.half_backward]

/-- At fixed spin, opposite signed memory remains possible for massive matter. -/
theorem independent (d : Direction) (q : ℚ) (nonzero : q ≠ 0) :
    signed (mk false d).anti q ≠ signed (mk true d).anti q := by
  have h := signed_reverse false q
  simp only [Bool.not_false, signed_particle] at h
  simp only [signed_particle, h]
  exact fun eq => nonzero (neg_eq_self.mp eq.symm)

end Orientation

/-- For either spin clock the existence of a free spinor tests the rest
rate exactly. This also works for a massless Weyl component. -/
theorem spinor_iff (f : Flow) (d : Direction) {m : ℝ} (hm : 0 ≤ m) :
    (∃ L R : ℂ, (L ≠ 0 ∨ R ≠ 0) ∧ Spinor.Dirac d f.rate f.net m L R) ↔
      f.rest = m := by
  rw [Spinor.exists_iff, f.shell, add_right_inj,
    sq_eq_sq₀ (show 0 ≤ f.rest by unfold Flow.rest; positivity) hm]

/-- Distinct spin projections of one massive species fit the same free motion.
A nonzero antisymmetric amplitude can contain the two, with no repetition. -/
theorem spin_pair (f : Flow) {m : ℝ} (hm : 0 < m) (onShell : f.rest = m) :
    (∀ d, ∃ L R : ℂ, L ≠ 0 ∧ R ≠ 0 ∧ Spinor.Dirac d f.rate f.net m L R) ∧
    ∃ pair, Statistics.Exchange pair (-1) ∧ pair Direction.forward Direction.backward ≠ 0 := by
  refine ⟨fun d => ?_, (Statistics.allowed_iff _ _).mpr (by intro h; cases h)⟩
  obtain ⟨L, R, nz, dirac⟩ := (spinor_iff f d hm.le).mpr onShell
  have both := Spinor.coupled dirac hm.ne'
  exact ⟨L, R, nz.elim id (fun h e => h (both.mp e)), nz.elim (fun h e => h (both.mpr e)) id,
    dirac⟩

end ToE.StandardModel.Particle
