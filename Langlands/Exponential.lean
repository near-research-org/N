module

public import N
public import Mathlib.Algebra.Order.Positive.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential correspondence between time and memory

Time adds and memory multiplies. Restricting memory to positive reals makes
the exponential and the natural logarithm inverse in both directions.
-/

namespace N.Exponential

/-- The possible memory values of a real exponential. -/
public abbrev Memory := {x : ℝ // 0 < x}

/-- Encode elapsed time as positive memory. -/
@[expose] public noncomputable def toMemory (time : ℝ) : Memory :=
  ⟨Real.exp time, Real.exp_pos time⟩

/-- Recover elapsed time using the natural logarithm. -/
@[expose] public noncomputable def toTime (memory : Memory) : ℝ :=
  Real.log memory.val

/-- Time → memory → time recovers the original time. -/
public theorem timeRoundTrip : RoundTrip toMemory toTime Eq :=
  fun time ↦ Real.log_exp time

/-- Memory → time → memory recovers the original positive value. -/
public theorem memoryRoundTrip : RoundTrip toTime toMemory Eq :=
  fun memory ↦ Subtype.ext (Real.exp_log memory.property)

/-- Composing durations multiplies their memory values. -/
public theorem toMemory_add (a b : ℝ) :
    toMemory (a + b) = toMemory a * toMemory b :=
  Subtype.ext (Real.exp_add a b)

/-- Multiplying memory values adds their durations. -/
public theorem toTime_mul (a b : Memory) :
    toTime (a * b) = toTime a + toTime b :=
  Real.log_mul a.property.ne' b.property.ne'

/-- Zero elapsed time gives the multiplicative identity. -/
public theorem toMemory_zero : toMemory 0 = 1 :=
  Subtype.ext Real.exp_zero

/-- The multiplicative identity represents zero elapsed time. -/
public theorem toTime_one : toTime 1 = 0 :=
  Real.log_one

/-- Euler's number is the memory value of one tick. -/
@[expose] public noncomputable def e : Memory := toMemory 1

/-- In the time coordinate, Euler's number is one. -/
public theorem toTime_e : toTime e = 1 :=
  timeRoundTrip 1

/-- One more tick multiplies memory by e. -/
public theorem tick (time : ℝ) : toMemory (time + 1) = toMemory time * e :=
  toMemory_add time 1

/-- Repeating the duration of a factor n times produces its nth power. -/
public theorem repeat_factor (p : Memory) (n : ℕ) :
    toMemory (n * toTime p) = p ^ n := by
  calc
    _ = toMemory (toTime p) ^ n := Subtype.ext (Real.exp_natCast_mul n (toTime p))
    _ = p ^ n := congrArg (· ^ n) (memoryRoundTrip p)

/-- Reading that power back gives exactly n copies of the duration. -/
public theorem toTime_pow (p : Memory) (n : ℕ) :
    toTime (p ^ n) = n * toTime p :=
  Real.log_pow p.val n

end N.Exponential
