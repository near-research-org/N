import FTNExpressions

/-!
Distance is recorded directly by the retained coefficient in base epsilon.
There is no additional integral notation in this interface. The signed change
of a coefficient and the unsigned length of a trajectory are distinct.
The order below compares epsilon-normalized coefficients; it does not order
complex positions or change the meaning of origin composition.
-/

namespace FTNExpressions

instance coefficientOrder : LE Expression :=
  ⟨fun left right => left.distance.coefficient ≤ right.distance.coefficient⟩

theorem epsilon_le_iff (a b : ℝ) :
    ((ε ^ (a * τ)) : Expression) ≤ (ε ^ (b * τ)) ↔ a ≤ b := by
  change (ε ^ (a * τ)).distance.coefficient ≤
    (ε ^ (b * τ)).distance.coefficient ↔ a ≤ b
  rw [epsilon_distance, epsilon_distance]
  rfl

/-- The signed change is kept in the coefficient, including a negative change. -/
theorem epsilon_coefficient_change (a b : ℝ) :
    (ε ^ ((b - a) * τ)).coefficient =
      (ε ^ (b * τ)).coefficient - (ε ^ (a * τ)).coefficient := rfl

/-- Differentiating the retained coefficient uses the actual coefficient
function. A coefficient c*t has rate c; a general function need not. -/
theorem epsilon_coefficient_hasDerivAt {f : ℝ → ℝ} {rate t : ℝ}
    (h : HasDerivAt f rate t) :
    HasDerivAt (fun x : ℝ => ((ε ^ ((f x) * τ)) : Expression).coefficient) rate t := h

theorem epsilon_linear_coefficient_hasDerivAt (c t : ℝ) :
    HasDerivAt (fun x : ℝ => ((ε ^ ((c * x) * τ)) : Expression).coefficient) c t := by
  change HasDerivAt (fun x : ℝ => c * x) c t
  simpa using (hasDerivAt_id t).const_mul c

/-- Changing a prime expression to epsilon also changes its coefficient rate. -/
theorem prime_distance_coefficient_hasDerivAt (p : PrimeBase)
    {f : ℝ → ℝ} {rate t : ℝ} (h : HasDerivAt f rate t) :
    HasDerivAt (fun x : ℝ => ((p ^ ((f x) * τ)) : Expression).distance.coefficient)
      (rate / p.val) t := by
  exact h.div_const (p.val : ℝ)

end FTNExpressions

#print axioms FTNExpressions.epsilon_le_iff
#print axioms FTNExpressions.epsilon_coefficient_change
#print axioms FTNExpressions.epsilon_coefficient_hasDerivAt
#print axioms FTNExpressions.epsilon_linear_coefficient_hasDerivAt
#print axioms FTNExpressions.prime_distance_coefficient_hasDerivAt
