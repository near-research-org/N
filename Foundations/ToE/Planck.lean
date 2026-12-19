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

The constants use SI units. One full turn has four quarters.
We compare the energy units for radians and quarter-turns per tick.
Newton's gravitational constant G remains a parameter because its value is measured.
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

/-- Planck's constant in joule seconds. -/
noncomputable def h : ℝ := 6.62607015e-34

/-- Reduced Planck constant in joule seconds, using the exact SI value of h. -/
noncomputable def hbar : ℝ := h / (2 * Real.pi)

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
    unfold length hbar h c
    positivity
  rw [distance_per_tick, div_self hl.ne']

/-! ## Energy per tick and action per turn -/

/-- Planck energy in joules. -/
noncomputable def energy (G : ℝ) : ℝ := Real.sqrt (hbar * c ^ 5 / G)

/-- The energy unit for one quarter-turn of optical phase per tick. -/
noncomputable def quarterTurnEnergy (G : ℝ) : ℝ := energy G * (Real.pi / 2)

/-- One Planck energy sustained for a tick gives the reduced Planck constant. -/
theorem action_per_tick {G : ℝ} (positive : 0 < G) :
    energy G * time G = hbar := by
  have hc : 0 < c := by norm_num [c]
  have hb : 0 < hbar := by
    unfold hbar h
    positivity
  unfold energy time
  rw [← Real.sqrt_mul (by positivity : 0 ≤ hbar * c ^ 5 / G)]
  convert Real.sqrt_sq hb.le using 2
  field_simp

/-- The reduced Planck constant measures one unit of action in Planck units. -/
theorem normalized_hbar {G : ℝ} (positive : 0 < G) :
    hbar / (energy G * time G) = 1 := by
  rw [action_per_tick positive, div_self]
  unfold hbar h
  positivity

/-- In Planck units the action of a complete turn is 2π. -/
theorem normalized_h {G : ℝ} (positive : 0 < G) :
    h / (energy G * time G) = 2 * Real.pi := by
  rw [action_per_tick positive]
  unfold hbar h
  field_simp

/-- With energy measured in quarter-turns per tick, the same action is four. -/
theorem normalized_h_quarters {G : ℝ} (positive : 0 < G) :
    h / (quarterTurnEnergy G * time G) = 4 := by
  rw [quarterTurnEnergy, mul_right_comm, action_per_tick positive]
  unfold hbar h
  field_simp
  norm_num

/-- Assuming the photon energy law E times period equals h, the energy in
quarter-turn units times the period in ticks is four. The period is free. -/
theorem energy_cycle {G E period : ℝ} (positive : 0 < G) (cycle : E * period = h) :
    E / quarterTurnEnergy G * (period / time G) = 4 := by
  rw [div_mul_div_comm, cycle, normalized_h_quarters positive]

/-! ## The signed clock in N -/

/-- The three readings of a memory sign. -/
abbrev Modifier := Memory.Sign

namespace Modifier

export Memory.Sign (θ π τ)

end Modifier

deriving instance DecidableEq for Memory.Sign

open Modifier

-- A half turn reverses the sign and fixes π.
export Memory.Sign (opposite)

/-- A second half turn restores the original reading. -/
theorem opposite_twice (s : Modifier) : opposite (opposite s) = s := by
  cases s <;> rfl

/-- The two visits to π require different successors. -/
theorem sign_alone_fails :
    ¬ ∃ next : Modifier → Modifier, next θ = π ∧ next π = τ ∧
      next τ = π ∧ next π = θ := by
  rintro ⟨_, _, a, _, b⟩
  exact nomatch a.symm.trans b

/-- Two consecutive readings in the clockwise convention. -/
structure Phase where
  /-- The current sign. -/
  w : Modifier
  /-- The sign one clockwise step ahead. -/
  y : Modifier
  deriving DecidableEq

/-- Model rule. After two ticks the sign is reversed. -/
def clockwise (p : Phase) : Phase := ⟨p.y, opposite p.w⟩

/-- Reverse the orientation while absolute time still advances. -/
def counterclockwise (p : Phase) : Phase := ⟨opposite p.y, p.w⟩

/-- The two orientations undo each other. -/
theorem turn_roundTrip : RoundTrip clockwise counterclockwise Eq :=
  fun ⟨w, y⟩ => by cases w <;> rfl

/-- Going counterclockwise first also returns to the original phase. -/
theorem reverse_roundTrip : RoundTrip counterclockwise clockwise Eq :=
  fun ⟨w, y⟩ => by cases y <;> rfl

/-- Start in agreement with neutral next. -/
def start : Phase := ⟨θ, π⟩

/-- Either handedness of the local clock in N. -/
abbrev Direction := Time.Direction

namespace Direction

export Time.Direction (forward backward)

end Direction

/-- Handedness rotates the memory phase as absolute time advances. -/
def Direction.turn : Direction → Phase → Phase
  | .forward => clockwise
  | .backward => counterclockwise

/-- A memory phase records the current sign and the next clockwise sign.
This distinguishes the two visits to π. -/
def Phase.ofMemory (phase : Memory.Phase) : Phase :=
  ⟨phase.sign, (Time.Direction.forward.step phase).sign⟩

/-- The pair of signs recovers the full memory phase. -/
theorem Phase.ofMemory_injective : Function.Injective Phase.ofMemory := by
  intro a b same
  cases a <;> cases b <;> first | rfl | contradiction

/-- Both handed turns give the same result before and after reading the signs. -/
theorem Phase.ofMemory_step (direction : Direction) (phase : Memory.Phase) :
    Phase.ofMemory (direction.step phase) = direction.turn (Phase.ofMemory phase) := by
  cases direction <;> cases phase <;> rfl

/-- Four quarter-turns recover the phase in either direction. -/
theorem full_turn (direction : Direction) (p : Phase) :
    direction.turn^[4] p = p := by
  obtain ⟨w, y⟩ := p
  cases direction <;> cases w <;> cases y <;> rfl

/-- Attach the clock to any memory and turn it without changing the memory. -/
def turnMemory {memory : Sort 𝒩} (direction : Direction)
    (state : PProd memory Phase) : PProd memory Phase :=
  ⟨state.1, direction.turn state.2⟩

/-- Turning a memory in N and then reading it agrees with acting on the
two sign coordinates in the physics model. The stored value is unchanged. -/
theorem turnMemory_ofMemory {value : Sort 𝒩} (memory : Memory value) (d : Direction) :
    turnMemory d ⟨memory.value, Phase.ofMemory memory.phase⟩ =
      ⟨(memory.turn d).value, Phase.ofMemory (memory.turn d).phase⟩ :=
  congrArg (PProd.mk memory.value) (Phase.ofMemory_step d memory.phase).symm

/-- Traversing a memory in the opposite direction recovers the complete state. -/
theorem memory_roundTrip (memory : Sort 𝒩) :
    RoundTrip (turnMemory (memory := memory) .forward) (turnMemory .backward) Eq :=
  fun ⟨value, p⟩ => congrArg (PProd.mk value) (turn_roundTrip p)

end N.Planck
