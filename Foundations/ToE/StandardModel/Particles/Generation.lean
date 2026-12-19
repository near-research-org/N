module

public import ToE.StandardModel.Photon

/-!
# Three axes on the Hurwitz shell

We test the model that assigns distinct generations to orthogonal imaginary
axes. The rotation produces an ordered triple. Identifying this triple with
the observed generations is an input to the model. The permutation compares
states and makes no claim that a free particle changes generation.
-/

@[expose] public section

namespace ToE.StandardModel.Particle

/-- Family labels in the order of the imaginary axes i, j, k. -/
inductive Generation where
  /-- The electron generation. -/
  | first
  /-- The muon generation. -/
  | second
  /-- The tau generation. -/
  | third
  deriving DecidableEq

namespace Generation

open scoped Quaternion

instance : Fintype Generation where
  elems := {first, second, third}
  complete g := by cases g <;> simp

/-- The middle axis is the local clock axis in the photon model. -/
def axis : Generation → ℍ[ℤ]
  | first => ⟨0, 1, 0, 0⟩
  | second => Photon.j
  | third => ⟨0, 0, 0, 1⟩

/-- A candidate permutation of the three labels. -/
def cycle : Generation → Generation
  | first => second
  | second => third
  | third => first

/-- Twice the Hurwitz unit h = (1 + i + j + k) / 2. -/
def twiceH : ℍ[ℤ] := ⟨1, 1, 1, 1⟩

/-- The unit shares the photon shell and its third power is −1. -/
theorem closure : Quaternion.normSq twiceH = 4 ∧ twiceH ^ 3 = -8 := by
  constructor
  · rfl
  · ext <;> norm_num [twiceH, pow_succ]

/-- Conjugation by h cycles the axes. Both halves were doubled. -/
theorem conjugate (g : Generation) :
    twiceH * g.axis * star twiceH = (4 : ℤ) • g.cycle.axis := by
  cases g <;> rfl

/-- The photon clock preserves the readout of the chosen axis across ticks. -/
theorem clock_axis (n : ℕ) :
    star (Photon.orbit twiceH n) * Photon.j * Photon.orbit twiceH n = (4 : ℤ) • first.axis := by
  rw [Photon.fixed_axis]
  rfl

/-- Signed representative of one generation axis, at the scale of the
doubled Hurwitz shell. The sign here is orientation of the axis. -/
def oriented (g : Generation) (negative : Bool) : ℤ × ℤ × ℤ × ℤ :=
  Photon.coordinates ((if negative then (-4 : ℤ) else 4) • g.axis)

/-- Every signed generation axis occurs as a four-tick orbit. -/
theorem realized (g : Generation) (negative : Bool) :
    ∃ q : ℍ[ℤ], Quaternion.normSq q = 4 ∧ Photon.axis q = g.oriented negative := by
  apply Photon.axis_realized
  cases g <;> cases negative <;> decide +kernel

/-- No other orbit occurs. The orientation and generation together
distinguish exactly the six orbits, independent of the starting tick. -/
theorem resolve_axis {q : ℍ[ℤ]} (unit : Quaternion.normSq q = 4) :
    ∃! code : Generation × Bool, Photon.axis q = code.1.oriented code.2 := by
  have all : ∀ a ∈ Photon.signedAxes, ∃ g : Generation, ∃ b : Bool, a = g.oriented b := by
    decide +kernel
  have distinct : ∀ g k : Generation, ∀ b c : Bool,
      g.oriented b = k.oriented c → g = k ∧ b = c := by decide +kernel
  obtain ⟨g, b, eq⟩ := all _ (Photon.unit_axis unit).2
  refine ⟨(g, b), eq, ?_⟩
  rintro ⟨k, c⟩ same
  obtain ⟨rfl, rfl⟩ := distinct k g c b (same.symm.trans eq)
  rfl

/-- The three axes are orthonormal under the real part of the star product. -/
theorem orthonormal (g k : Generation) :
    (star g.axis * k.axis).re = if g = k then 1 else 0 := by
  cases g <;> cases k <;> rfl

/-- A purely imaginary vector perpendicular to all three axes vanishes. -/
theorem no_fourth (q : ℍ[ℤ]) (pure : q.re = 0)
    (perpendicular : ∀ g : Generation, (star g.axis * q).re = 0) : q = 0 := by
  have x := perpendicular first
  have y := perpendicular second
  have z := perpendicular third
  simp [axis, Photon.j] at x y z
  ext <;> simp [pure, x, y, z]

/-- The return after three conjugations is the first return. -/
theorem first_return (g : Generation) :
    g.cycle ≠ g ∧ g.cycle.cycle ≠ g ∧ g.cycle.cycle.cycle = g := by
  cases g <;> decide

/-- Any quantity preserved by the rotation is universal across the family.
In particular, the rotation alone cannot explain distinct masses. -/
theorem invariant_iff_constant {α : Type*} (f : Generation → α) :
    (∀ g : Generation, f g.cycle = f g) ↔ ∀ g, f g = f first := by
  constructor
  · intro invariant g
    cases g
    · rfl
    · exact invariant first
    · exact (invariant third).symm
  · intro same g
    exact (same g.cycle).trans (same g).symm

end Generation

end ToE.StandardModel.Particle
