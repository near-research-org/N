import FTNCoefficientCalculus

/-!
Provisional PDE notation proposed under Pedro's explicit permission to fill
the multivariable-calculus gaps. Pedro has NOT verified this notation.
It neither changes N.Isomorphism nor supplies an equation for the RH quantity.

`∂[a] (expression)` differentiates its turn coefficient with respect to `a`,
holding other free variables fixed. The result is a real coefficient rate,
in the displayed base's units. Normalize first to obtain epsilon units.
Real rates can be differentiated again with the same notation.
-/

namespace FTNPDEProvisional
open FTNNative
open scoped FTNSurfaceSyntax

class CoefficientValue (α : Type) where
  value : α → ℝ

instance : CoefficientValue ℝ := ⟨id⟩
instance : CoefficientValue Expression := ⟨Expression.turns⟩

scoped macro:max "∂[" a:ident "]" body:term:max : term =>
  `(deriv (fun ($a : ℝ) => CoefficientValue.value $body) $a)

open scoped FTNPDEProvisional

theorem product_partial_first (a b : ℝ) : ∂[a] (ε^((a b)·τ)) = b := by
  change deriv (fun a : ℝ => a*b) a = b
  simpa using ((hasDerivAt_id a).mul_const b).deriv

theorem product_partial_second (a b : ℝ) : ∂[b] (ε^((a b)·τ)) = a := by
  change deriv (fun b : ℝ => a*b) b = a
  simpa using ((hasDerivAt_id b).const_mul a).deriv

theorem product_mixed_partial (a b : ℝ) : ∂[b] (∂[a] (ε^((a b)·τ))) = 1 := by
  change deriv (fun b : ℝ => ∂[a] (ε^((a b)·τ))) b = 1
  simp only [product_partial_first]
  exact (hasDerivAt_id b).deriv

/-- The same coefficient is obtained by accumulating unit rate in both
coordinates. Integral signs are internal proof notation, not a new wrapper. -/
theorem product_iterated_accumulation (a b : ℝ) :
    ε^((∫ _ in (0 : ℝ)..a, ∫ _ in (0 : ℝ)..b, (1 : ℝ))·τ) =
      ε^((a b)·τ) := by
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]

theorem prime_turn_rate (p : PrimeBase) (a : ℝ) : ∂[a] (p^(a·τ)) = 1 := by
  exact (hasDerivAt_id a).deriv

theorem prime_normalized_rate (p : PrimeBase) (a : ℝ) :
    ∂[a] ((p^(a·τ)).normalize) = (p.val : ℝ) := by
  change deriv (fun a : ℝ => (p.val : ℝ)*a) a = (p.val : ℝ)
  simpa using ((hasDerivAt_id a).const_mul (p.val : ℝ)).deriv

theorem partial_first_of_derivative (F : ℝ × ℝ → ℝ)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) (h : HasFDerivAt F L (a,b)) :
    ∂[a] (ε^((F (a,b))·τ)) = L (1,0) := by
  change deriv (fun a : ℝ => F (a,b)) a = L (1,0)
  exact (h.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))).deriv

theorem partial_second_of_derivative (F : ℝ × ℝ → ℝ)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) (h : HasFDerivAt F L (a,b)) :
    ∂[b] (ε^((F (a,b))·τ)) = L (0,1) := by
  change deriv (fun b : ℝ => F (a,b)) b = L (0,1)
  exact (h.comp_hasDerivAt b ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))).deriv

/-- The two partial rates determine the rate along the shared-time path.
The derivative map and differentiability hypothesis are backend calculus,
not an assumed PDE or a new physical law. -/
theorem shared_turn_chain_rule (p q : PrimeBase) (F : ℝ × ℝ → ℝ)
    (L : (ℝ × ℝ) →L[ℝ] ℝ) (t : ℝ)
    (h : HasFDerivAt F L (t/(p.val : ℝ), t/(q.val : ℝ))) :
    HasDerivAt (fun u => F ((p^((u/p)·τ)).turns, (q^((u/q)·τ)).turns))
      (L (1,0)/(p.val : ℝ) + L (0,1)/(q.val : ℝ)) t := by
  have path := ((hasDerivAt_id t).div_const (p.val : ℝ)).prodMk
    ((hasDerivAt_id t).div_const (q.val : ℝ))
  have rate := h.comp_hasDerivAt t path
  have pair_eq : ((1/(p.val : ℝ), 1/(q.val : ℝ)) : ℝ × ℝ) =
      (1/(p.val : ℝ)) • ((1,0) : ℝ × ℝ) +
      (1/(q.val : ℝ)) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  have value_eq : L (1/(p.val : ℝ), 1/(q.val : ℝ)) =
      L (1,0)/(p.val : ℝ) + L (0,1)/(q.val : ℝ) := by
    rw [pair_eq, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [value_eq] at rate
  exact rate

end FTNPDEProvisional

#print axioms FTNPDEProvisional.product_partial_first
#print axioms FTNPDEProvisional.product_partial_second
#print axioms FTNPDEProvisional.product_mixed_partial
#print axioms FTNPDEProvisional.product_iterated_accumulation
#print axioms FTNPDEProvisional.prime_normalized_rate
#print axioms FTNPDEProvisional.partial_first_of_derivative
#print axioms FTNPDEProvisional.partial_second_of_derivative
#print axioms FTNPDEProvisional.shared_turn_chain_rule
