import RHSerialization.NativeNaturals
import RHSerialization.NativeConjecture

namespace RHSerialization.Native
noncomputable section
open Filter
open scoped Topology

/-- Compact, signed whole reciprocals of powers on factored positive bases. -/
def signedReciprocalPower (direction : Int) (n : ℕ) : Expr :=
  .click direction (.power (factoredNatural n) .input)

theorem signedReciprocalPower_value (z : ℂ) (direction : Int) (n : ℕ) :
    (signedReciprocalPower direction n).eval z =
      (direction : ℂ) * (n : ℂ) ^ (-z) := by
  simp [signedReciprocalPower, Expr.eval, factoredNatural_value,
    Complex.cpow_neg, div_eq_mul_inv]

theorem signedReciprocalPower_defined (z : ℂ) (direction : Int) (n : ℕ)
    (hn : n ≠ 0) : (signedReciprocalPower direction n).Defined z := by
  have hb : (factoredNatural n).eval z ≠ 0 := by
    simpa only [factoredNatural_value, Nat.cast_ne_zero] using hn
  exact ⟨⟨factoredNatural_defined z n, trivial, hb⟩,
    Complex.cpow_ne_zero_iff.mpr (Or.inl hb)⟩

/-- The first positive term simplifies to the unit, for every complex input. -/
def candidatePair (n : ℕ) : Expr :=
  .wind (if n = 0 then unit else signedReciprocalPower 1 (2*n+1))
    (signedReciprocalPower (-1) (2*n+2))

theorem candidatePair_value (z : ℂ) (n : ℕ) :
    (candidatePair n).eval z = pairTerm z n := by
  by_cases hn : n = 0
  · subst n
    simp [candidatePair, Expr.eval, signedReciprocalPower_value,
      unit, unitLabel, pairTerm, sub_eq_add_neg]
  · simp [candidatePair, hn, Expr.eval, signedReciprocalPower_value,
      pairTerm, Nat.cast_add, Nat.cast_mul, sub_eq_add_neg]

theorem candidatePair_defined (z : ℂ) (n : ℕ) : (candidatePair n).Defined z := by
  constructor
  · by_cases hn : n = 0
    · simp [hn, Expr.Defined, unit]
    · simpa only [candidatePair, ite_eq_right hn] using
        signedReciprocalPower_defined z 1 (2*n+1) (by omega)
  · exact signedReciprocalPower_defined z (-1) (2*n+2) (by omega)

def compactWind : List Expr → Expr
  | [] => zero
  | [a] => a
  | a :: b :: xs => .wind a (compactWind (b :: xs))

theorem compactWind_value (z : ℂ) (xs : List Expr) :
    (compactWind xs).eval z = (xs.map (Expr.eval z)).sum := by
  induction xs with
  | nil => simp [compactWind, zero_value]
  | cons a xs ih =>
    cases xs with
    | nil => simp [compactWind]
    | cons b xs => simpa [compactWind, Expr.eval] using congrArg (a.eval z + ·) ih

def candidatePartial (p : ℕ) : Expr := compactWind ((List.range p).map candidatePair)

theorem candidatePartial_value (z : ℂ) (p : ℕ) :
    (candidatePartial p).eval z = (etaPartial p).eval z := by
  simp only [candidatePartial, compactWind_value, etaPartial, windAll_value, List.map_map]
  congr 1
  apply List.map_congr_left
  intro n _
  simp only [Function.comp_apply, candidatePair_value, etaPair_value]

/-- Same semantic conjecture with the compact display construction. -/
def CandidateRiemannHypothesis : Prop :=
  ∀ z : ℂ, (zero.eval z).re < z.re → z.re < (unit.eval z).re →
    Tendsto (fun k : ℕ => (candidatePartial (primeStage k)).eval z)
      atTop (𝓝 (zero.eval z)) → z.re = (half.eval z).re

theorem candidateRiemannHypothesis_iff :
    CandidateRiemannHypothesis ↔ RiemannHypothesis := by
  simpa only [CandidateRiemannHypothesis, NativeRiemannHypothesis, PrimeNull,
    candidatePartial_value] using nativeRiemannHypothesis_iff

#print axioms candidateRiemannHypothesis_iff
end
end RHSerialization.Native
