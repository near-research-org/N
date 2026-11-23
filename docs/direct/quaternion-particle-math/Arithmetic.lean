import Mathlib.Algebra.Quaternion
import Mathlib.Tactic

/-! Exact channels of the particle product in a preparation frame whose k-axis
is the initial unit separation. Normalizing the two inputs scales both
channels equally. The time derivatives that measure them are derived in README. -/
namespace ParticleArithmetic
open Quaternion
noncomputable section


def heading (x y z : ℝ) : ℍ[ℝ] := ⟨0, x, y, z⟩

def channels (u v : ℍ[ℝ]) : ℝ × ℝ := ((u * v).imK, -(u * v).re)

theorem normalized_channels (a b x y z i j k : ℝ) :
    channels (heading (a*x) (a*y) (a*z)) (heading (b*i) (b*j) (b*k)) =
      (a*b*(channels (heading x y z) (heading i j k)).1,
       a*b*(channels (heading x y z) (heading i j k)).2) := by
  apply Prod.ext <;> dsimp [heading, channels] <;> ring

-- Inputs [x:z], [y:w] can be handed on as a numerator and denominator.
theorem add (x z y w : ℝ) :
    channels (heading x z x) (heading (-y) w y) = (x*w+z*y, z*w) := by
  apply Prod.ext <;> dsimp [heading, channels] <;> ring

theorem subtract (x z y w : ℝ) :
    channels (heading x z x) (heading y w (-y)) = (x*w-z*y, z*w) := by
  apply Prod.ext <;> dsimp [heading, channels] <;> ring

theorem multiply (x z y w : ℝ) :
    channels (heading x 0 z) (heading 0 y w) = (x*y, z*w) := by
  apply Prod.ext <;> dsimp [heading, channels] <;> ring

theorem divide (x z y w : ℝ) :
    channels (heading x 0 z) (heading 0 w y) = (x*w, z*y) := by
  apply Prod.ext <;> dsimp [heading, channels] <;> ring

end

end ParticleArithmetic
