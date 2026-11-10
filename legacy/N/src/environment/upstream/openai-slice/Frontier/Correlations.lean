import ProofConstruction.FloorExamples
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

/-!
The finite arithmetic objects in ordinary Liouville two-point correlations.
Each prime factor contributes one reversed unit. Repetition counts prime
multiplicity. This file proves the representation and its domains, not the
recent analytic cancellation theorem; its upstream application is separate.
-/
namespace Frontier.Correlations
open RHSerialization.Native ProofConstruction AllSyntax Filter
open scoped Topology BigOperators
noncomputable section

def minusUnit : Expr := .click (-1) RHSerialization.Native.unit

theorem minusUnit_value (z : ℂ) : minusUnit.eval z = -1 := by
  simp [minusUnit, Expr.eval, RHSerialization.Native.unit, unitLabel]

theorem minusUnit_defined (z : ℂ) : minusUnit.Defined z := by
  simp [minusUnit, Expr.Defined, Expr.eval, RHSerialization.Native.unit, unitLabel]

def liouvilleExpr (n : ℕ) : Expr :=
  if n = 0 then RHSerialization.Native.zero
  else PowerLaws.repeatSpin minusUnit n.primeFactorsList.length

theorem liouvilleExpr_value (z : ℂ) (n : ℕ) :
    (liouvilleExpr n).eval z = (ArithmeticFunction.liouville n : ℂ) := by
  by_cases hn : n = 0
  · simp [liouvilleExpr, hn]
  · simp only [liouvilleExpr, ite_eq_right hn, PowerLaws.repeatSpin_value, minusUnit_value,
      ArithmeticFunction.liouville_apply hn, ArithmeticFunction.cardFactors_apply,
      Int.cast_pow, Int.cast_neg, Int.cast_one]

theorem liouvilleExpr_defined (z : ℂ) (n : ℕ) : (liouvilleExpr n).Defined z := by
  by_cases hn : n = 0
  · simp [liouvilleExpr, hn, RHSerialization.Native.zero, RHSerialization.Native.unit,
      Expr.Defined, Expr.eval, unitLabel]
  · simpa only [liouvilleExpr, ite_eq_right hn] using
      PowerLaws.repeatSpin_defined minusUnit z (minusUnit_defined z) n.primeFactorsList.length

theorem liouville_derives (z : ℂ) (n : ℕ) :
    Derives z (ofExpr (liouvilleExpr n)) (ArithmeticFunction.liouville n : ℂ) := by
  rw [← liouvilleExpr_value z n]
  exact legacy_derivation (Evaluation.complete z _ (liouvilleExpr_defined z n))

def affineExpr (a₁ a₂ b₁ b₂ N : ℕ) : Expr :=
  windAll ((Finset.Icc 1 N).toList.map fun n =>
    .spin (liouvilleExpr (a₁*n+b₁)) (liouvilleExpr (a₂*n+b₂)))

def affineValue (a₁ a₂ b₁ b₂ N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N,
    (ArithmeticFunction.liouville (a₁*n+b₁) : ℂ) *
      (ArithmeticFunction.liouville (a₂*n+b₂) : ℂ)

theorem affineExpr_value (z : ℂ) (a₁ a₂ b₁ b₂ N : ℕ) :
    (affineExpr a₁ a₂ b₁ b₂ N).eval z = affineValue a₁ a₂ b₁ b₂ N := by
  simp only [affineExpr, affineValue, windAll_value, List.map_map]
  rw [Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Function.comp_apply, Expr.eval, liouvilleExpr_value]

private theorem windAll_defined (z : ℂ) (xs : List Expr)
    (hx : ∀ e ∈ xs, e.Defined z) : (windAll xs).Defined z := by
  induction xs with
  | nil => simp [windAll, RHSerialization.Native.zero, RHSerialization.Native.unit,
      Expr.Defined, Expr.eval, unitLabel]
  | cons a xs ih =>
    exact ⟨hx a (by simp), ih (fun e he => hx e (by simp [he]))⟩

theorem affineExpr_defined (z : ℂ) (a₁ a₂ b₁ b₂ N : ℕ) :
    (affineExpr a₁ a₂ b₁ b₂ N).Defined z := by
  apply windAll_defined z
  intro e he
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp he
  exact ⟨liouvilleExpr_defined z _, liouvilleExpr_defined z _⟩

theorem affine_derives (z : ℂ) (a₁ a₂ b₁ b₂ N : ℕ) :
    Derives z (ofExpr (affineExpr a₁ a₂ b₁ b₂ N)) (affineValue a₁ a₂ b₁ b₂ N) := by
  rw [← affineExpr_value z a₁ a₂ b₁ b₂ N]
  exact legacy_derivation (Evaluation.complete z _ (affineExpr_defined z a₁ a₂ b₁ b₂ N))

/-- Positive stage index prevents a hidden division by zero in averaging. -/
def averageExpr (a₁ a₂ b₁ b₂ k : ℕ) : Expr :=
  .spin (.click 1 (factoredNatural (k+1))) (affineExpr a₁ a₂ b₁ b₂ (k+1))

theorem averageExpr_value (z : ℂ) (a₁ a₂ b₁ b₂ k : ℕ) :
    (averageExpr a₁ a₂ b₁ b₂ k).eval z =
      affineValue a₁ a₂ b₁ b₂ (k+1) / ((k+1 : ℕ) : ℂ) := by
  simp only [averageExpr, Expr.eval, factoredNatural_value, affineExpr_value]
  ring

theorem averageExpr_defined (z : ℂ) (a₁ a₂ b₁ b₂ k : ℕ) :
    (averageExpr a₁ a₂ b₁ b₂ k).Defined z := by
  refine ⟨⟨factoredNatural_defined z _, ?_⟩, affineExpr_defined z a₁ a₂ b₁ b₂ (k+1)⟩
  rw [factoredNatural_value]
  exact_mod_cast Nat.succ_ne_zero k

def averageTerm (a₁ a₂ b₁ b₂ : ℕ) : Term :=
  .completion (fun k => ofExpr (averageExpr a₁ a₂ b₁ b₂ k))

/-- This constructor requires the actual analytic convergence proof.
The upstream result will discharge it; this is not an unconditional assertion. -/
theorem average_completed_derives (z : ℂ) (a₁ a₂ b₁ b₂ : ℕ)
    (convergence : Tendsto (fun k : ℕ => affineValue a₁ a₂ b₁ b₂ (k+1) /
      ((k+1 : ℕ) : ℂ)) atTop (𝓝 0)) :
    Derives z (averageTerm a₁ a₂ b₁ b₂) 0 := by
  refine .completion (values := fun k => affineValue a₁ a₂ b₁ b₂ (k+1) /
    ((k+1 : ℕ) : ℂ)) (fun k => ?_) convergence
  rw [← averageExpr_value z a₁ a₂ b₁ b₂ k]
  exact legacy_derivation (Evaluation.complete z _ (averageExpr_defined z a₁ a₂ b₁ b₂ k))

theorem liouville_multiplication_equation (z : ℂ) (m n : ℕ) :
    Equation z (ofExpr (liouvilleExpr (m*n)))
      (.spin (ofExpr (liouvilleExpr m)) (ofExpr (liouvilleExpr n))) := by
  apply Equation.common (liouville_derives z (m*n))
  simpa only [ArithmeticFunction.liouville_apply_mul, Int.cast_mul] using
    Derives.spin (liouville_derives z m) (liouville_derives z n)

end
end Frontier.Correlations
