module

public import N
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp

/-!
# One tick in Planck units

Every tick advances absolute time by one level. Locally, a cycle returns
to zero and a lift advances to the next prime level.
We assign one Planck time to either transition and derive the distance
light travels from the independent formulas for Planck time and length.

All quantities use SI units. Newton's gravitational constant G remains a
parameter because its measured value has uncertainty.
-/

@[expose] public section

namespace N.Planck

/-- The local outcome of a tick at a given prime level. -/
inductive PhaseStep.{𝒦𝒾𝓇𝒶} (phase : Sort 𝒦𝒾𝓇𝒶) : Sort (𝒦𝒾𝓇𝒶 + 2) where
  /-- A cycle closes at level zero. -/
  | cycle (target : Sort 0) (reset : implies phase target)
  /-- A lift reaches the next prime level. -/
  | lift (target : Sort (𝒦𝒾𝓇𝒶 + 1)) (raise : implies phase target)

/-- Absolute time advances from 𝒩 to 𝒩 + 1 for either local outcome. -/
structure Tick.{𝒩, 𝒦𝒾𝓇𝒶} (before : Sort 𝒩) (after : Sort (𝒩 + 1)) (phase : Sort 𝒦𝒾𝓇𝒶) where
  /-- The absolute step. -/
  advance : implies before after
  /-- The local change in prime level. -/
  outcome : PhaseStep phase

/-- Speed of light in vacuum, in metres per second. -/
noncomputable def c : ℝ := 299792458

/-- Reduced Planck constant in joule seconds, using the exact SI value of h. -/
noncomputable def hbar : ℝ := 6.62607015e-34 / (2 * Real.pi)

/-- Planck time in seconds. -/
noncomputable def time (G : ℝ) : ℝ := Real.sqrt (hbar * G / c ^ 5)

/-- Planck length in metres. -/
noncomputable def length (G : ℝ) : ℝ := Real.sqrt (hbar * G / c ^ 3)

universe 𝒩 𝒦𝒾𝓇𝒶

variable {before : Sort 𝒩} {after : Sort (𝒩 + 1)} {phase : Sort 𝒦𝒾𝓇𝒶}

/-- Model assumption. Every cycle and every lift takes one Planck time. -/
noncomputable def duration (G : ℝ) : Tick before after phase → ℝ :=
  Function.const (Tick before after phase) (time G)

/-- The two Planck scales differ by the speed of light. -/
theorem light_distance (G : ℝ) : c * time G = length G := by
  have hc : 0 < c := by norm_num [c]
  calc
    c * time G = Real.sqrt (c ^ 2 * (hbar * G / c ^ 5)) := by
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, time]
    _ = length G := by
      unfold length
      congr 1
      field_simp

/-- Light in vacuum travels one Planck length during either kind of tick. -/
theorem distance_per_tick (G : ℝ) (step : Tick before after phase) :
    c * duration G step = length G :=
  light_distance G

/-- Measured in Planck lengths per tick, the speed of light is one. -/
theorem normalized_speed {G : ℝ} (positive : 0 < G)
    (step : Tick before after phase) :
    c * duration G step / length G = 1 := by
  have hl : 0 < length G := by
    unfold length hbar c
    positivity
  rw [distance_per_tick, div_self hl.ne']

end N.Planck
