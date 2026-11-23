import PrimeCutoffCompression
import TwoTowerCompression

/-!
An exact boundary control for the positive native four-ring block.
Replacing the subgroup {0,2} by the interval {0,1} changes the projection geometry.
This checks why the subgroup construction alone does not settle the interval-cutoff problem.
-/
namespace NPrimeCompressionControls
open FTM.CommutativeMonoids NTwoTowerCompression
noncomputable section

/-- In the native carry order 0=(a,a),1=(b,a),2=(a,b),3=(b,b), this selects [0,1]. -/
def intervalA (f : State → ℝ) (x : State) : ℝ := match x.2 with | .a => f x | .b => 0

def intervalProduct (f : State → ℝ) (x : State) : ℝ :=
  f x - intervalA f x - B f x + intervalA (B f) x

def boundaryWitness : State → ℝ
  | (.a,.a) => 2
  | (.a,.b) => 1
  | _ => 0

theorem interval_band_do_not_commute :
    intervalA (B boundaryWitness) ≠ B (intervalA boundaryWitness) := by
  intro h
  have hh := congrFun h (Two.a,Two.a)
  norm_num [intervalA, B, boundaryWitness] at hh

/-- The negative term is exact; neither rounding nor a zeta sample is involved. -/
theorem naive_interval_negative :
    inner boundaryWitness (intervalProduct boundaryWitness) = -(1 / 2 : ℝ) := by
  norm_num [NTwoTowerCompression.inner, NTwoTowerCompression.total, intervalProduct, intervalA, B, boundaryWitness]

/-- With this interval cutoff and this frequency band, the true joint complement is zero. -/
theorem interval_joint_complement_zero (f : State → ℝ)
    (hA : intervalA f = 0) (hB : B f = 0) : f = 0 := by
  have ha (x : Two) : f (x,Two.a) = 0 := by
    have hh := congrFun hA (x,Two.a)
    simpa [intervalA] using hh
  have hb (x : Two) : f (x,Two.b) = 0 := by
    have hh := congrFun hB (x,Two.a)
    simp only [B, ha x, zero_add, Pi.zero_apply] at hh
    linarith
  funext x
  rcases x with ⟨x,y⟩
  cases y
  · exact ha x
  · exact hb x

#print axioms interval_band_do_not_commute
#print axioms naive_interval_negative
#print axioms interval_joint_complement_zero
#print axioms NPrimeCutoffCompression.R_energy_nonneg
#print axioms NPrimeCutoffCompression.correction_energy
#print axioms NTwoTowerCompression.R_nonnegative
#print axioms NTwoTowerCompression.survivor_positive
end
end NPrimeCompressionControls
