import FTN

/-!
# The product is built from the spin force

`product t` is every lift up to tick `t`, multiplied. `walk` is the spin force: the total of the
spins. Proved here, exactly: the product is every tick `m ≤ t` raised to the force at the shrunken
reach `t / m`. So the births' side of the law and the force's side are one object.
`FTN.lean` is unchanged; standard axioms only.
-/

namespace N

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

theorem walk_eq_sum_Ioc' (t : ℕ) : (walk t : ℝ) = ∑ m ∈ Ioc 0 t, ((μ m : ℤ) : ℝ) := by
  rw [walk_eq_moebius]
  push_cast
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [mem_Icc, mem_Ioc]
  omega

/-- **The product's height is the force, summed over every tick within reach.** The height of the
product at tick `t` is the sum, over every tick `m ≤ t`, of the height of `m` times the force at
the shrunken reach `t / m`. -/
theorem log_product_eq_force (t : ℕ) :
    Real.log (product t) = ∑ m ∈ Ioc 0 t, Real.log m * (walk (t / m) : ℝ) := by
  rw [log_product]
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  have h := sum_Ioc_mul_eq_sum_sum (R := ℝ) ArithmeticFunction.log (μ : ArithmeticFunction ℝ) t
  rw [log_mul_moebius_eq_vonMangoldt] at h
  rw [h]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [walk_eq_sum_Ioc']
  simp [ArithmeticFunction.log_apply]

/-- **The product is every tick raised to the force at its shrunken reach.** -/
theorem product_eq_prod_force (t : ℕ) :
    (product t : ℝ) = ∏ m ∈ Ioc 0 t, (m : ℝ) ^ (walk (t / m) : ℝ) := by
  have hpos : (0 : ℝ) < product t := by exact_mod_cast product_pos t
  have hfac : ∀ m ∈ Ioc 0 t, (0 : ℝ) < (m : ℝ) ^ (walk (t / m) : ℝ) := fun m hm =>
    Real.rpow_pos_of_pos (by exact_mod_cast (mem_Ioc.mp hm).1) _
  have hprod : (0 : ℝ) < ∏ m ∈ Ioc 0 t, (m : ℝ) ^ (walk (t / m) : ℝ) := Finset.prod_pos hfac
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr hpos) (Set.mem_Ioi.mpr hprod)
  rw [log_product_eq_force, Real.log_prod (fun m hm => (hfac m hm).ne')]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Real.log_rpow (by exact_mod_cast (mem_Ioc.mp hm).1), mul_comm]

end N

#print axioms N.log_product_eq_force
#print axioms N.product_eq_prod_force
