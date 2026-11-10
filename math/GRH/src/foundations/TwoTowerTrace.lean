import PrimeCompressionControls

/-! Trace control: the positive four-ring subgroup compression recovers the familiar
primitive-tower character kernel. It does not by itself introduce a new Weil trace. -/
namespace NTwoTowerTrace
open FTM.CommutativeMonoids NTwoTowerCompression
noncomputable section
local instance : DecidableEq State := Classical.decEq _

def delta (e x : State) : ℝ := if x = e then 1 else 0
def trace (T : (State → ℝ) → State → ℝ) : ℝ :=
  NTwoTowerCompression.total (fun x => T (delta x) x)
def shift (f : State → ℝ) (x : State) : ℝ := f ((p.together p).spin.forward x)

lemma shift_aa (f : State → ℝ) : shift f (Two.a,Two.a) = f (Two.b,Two.a) := rfl
lemma shift_ba (f : State → ℝ) : shift f (Two.b,Two.a) = f (Two.a,Two.b) := rfl
lemma shift_ab (f : State → ℝ) : shift f (Two.a,Two.b) = f (Two.b,Two.b) := rfl
lemma shift_bb (f : State → ℝ) : shift f (Two.b,Two.b) = f (Two.a,Two.a) := rfl

/-- Exact trace values for zero, one, two, and three steps of the native carry spin. -/
theorem trace_sequence :
    [trace R, trace (fun f => R (shift f)),
      trace (fun f => R (shift (shift f))),
      trace (fun f => R (shift (shift (shift f))))] = [1, 0, -1, 0] := by
  norm_num [trace, NTwoTowerCompression.total, R, A, B,
    shift_aa, shift_ba, shift_ab, shift_bb, delta]

/-- These are one half of the primitive fourth-root character sum (Ramanujan c₄).
The complex encoding is checked directly, without approximate roots of unity. -/
theorem trace_primitive_characters :
    [(trace R : ℂ), (trace (fun f => R (shift f)) : ℂ),
      (trace (fun f => R (shift (shift f))) : ℂ),
      (trace (fun f => R (shift (shift (shift f)))) : ℂ)] =
    [(Complex.I ^ 0 + (-Complex.I) ^ 0) / 2,
      (Complex.I ^ 1 + (-Complex.I) ^ 1) / 2,
      (Complex.I ^ 2 + (-Complex.I) ^ 2) / 2,
      (Complex.I ^ 3 + (-Complex.I) ^ 3) / 2] := by
  have hh := trace_sequence
  simp only [List.cons.injEq] at hh
  rcases hh with ⟨h0,h1,h2,h3,_⟩
  rw [h0,h1,h2,h3]
  norm_num [pow_succ, Complex.I_mul_I]

/-- The trace kernel's positive quadratic form retains the two signed antipodal pairs. -/
theorem primitive_kernel_square (a b c d : ℝ) :
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 - 2*a*c - 2*b*d =
      (a-c)^2 + (b-d)^2 := by ring

#print axioms trace_sequence
#print axioms trace_primitive_characters
#print axioms primitive_kernel_square
end
end NTwoTowerTrace
