module

public import ToE.StandardModel.Particles.Spinor

/-!
# Total spin from the three rotation generators

In units of ħ, the Casimir J² has eigenvalue s(s+1). A pair of indices
describes one representation of rotations, independent of any dynamical model.
-/

@[expose] public section

namespace ToE.StandardModel.Particle.Angular

open Spinor

noncomputable section

/-- The Pauli action on one spin index, in positive then negative order. -/
def single (x y z : ℝ) (v : ℂ × ℂ) := (2⁻¹ : ℝ) • weyl 0 x y z v

/-- Normalization by the two measured signs of the directed clock. -/
theorem projection (d : Photon.Direction) (a : ℂ) :
    single 0 0 1 (axial d a) = Spin.half d • axial d a := by
  cases d <;> simp [single, axial, weyl, Spin.half_forward, Spin.half_backward]

/-- The sum of the squares of the three Cartesian components. -/
def squared {V : Type*} [Add V] (J : ℝ → ℝ → ℝ → V → V) (v : V) : V :=
  J 1 0 0 (J 1 0 0 v) + J 0 1 0 (J 0 1 0 v) + J 0 0 1 (J 0 0 1 v)

/-- A single spin index has total spin one half, for every superposition. -/
theorem half_squared (v : ℂ × ℂ) :
    squared single v = (3 / 4 : ℝ) • v := by
  ext <;> apply Complex.ext <;>
    simp [squared, single, weyl, Complex.mul_re, Complex.mul_im] <;> ring

/-- Act on each index in turn and add. The joint coordinates follow
the FF, FB, BF, BB order of Spin.decompose, so each column and row
is passed to the Pauli action in reverse order. -/
def double (x y z : ℝ) (v : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  let (ff, fb, bf, bb) := v
  let c₁ := single x y z (bf, ff)
  let c₂ := single x y z (bb, fb)
  let r₁ := single x y z (fb, ff)
  let r₂ := single x y z (bb, bf)
  (c₁.2 + r₁.2, c₂.2 + r₁.1, c₁.1 + r₂.2, c₂.1 + r₂.1)

/-- The symmetric triplet has total spin one and the alternating scalar
has spin zero. This separates the two states with zero axial projection. -/
theorem triplet_scalar (v : ℂ × ℂ × ℂ × ℂ) :
    Spin.decompose (squared double v) = ((2 : ℝ) • (Spin.decompose v).1, 0) := by
  ext <;> apply Complex.ext <;>
    simp [Spin.decompose, squared, double, single, weyl, Complex.mul_re, Complex.mul_im] <;> ring

end

end ToE.StandardModel.Particle.Angular
