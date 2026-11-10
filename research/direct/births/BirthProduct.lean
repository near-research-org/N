import FTN
import Births
import Epsilon

/-!
# The births' product

The births' law with no logarithm in its statement. The births' product is every ball born so far,
multiplied. Its height is the power of ε that equals it. The law compares that height with the time.
`FTN.lean` is unchanged; standard axioms only.
-/

namespace N

open Finset

/-- **The births' product:** the periods of all balls born by tick `t`, multiplied. -/
noncomputable def birthProduct (t : ℕ) : ℕ := ∏ p ∈ births t, p

theorem birthProduct_pos (t : ℕ) : 0 < birthProduct t :=
  Finset.prod_pos fun p hp => (mem_births.mp hp).2.pos

/-- **The births' height:** the power of ε that equals the births' product. -/
noncomputable def birthHeight (t : ℕ) : ℝ := Real.logb ε (birthProduct t)

theorem log_eps : Real.log ε = 1 := by rw [ε_eq, Real.log_exp]

/-- The births' product is ε raised to the births' height. -/
theorem birthProduct_eq (t : ℕ) : (birthProduct t : ℝ) = ε ^ birthHeight t := by
  have hpos : (0 : ℝ) < birthProduct t := by exact_mod_cast birthProduct_pos t
  unfold birthHeight
  rw [Real.rpow_logb ε_pos (by rw [ε_eq]; exact (Real.exp_one_gt_d9.trans' (by norm_num)).ne') hpos]

/-- The births' height is the sum, over the balls born, of the height of each period. -/
theorem birthHeight_eq_theta (t : ℕ) : birthHeight t = Chebyshev.theta t := by
  unfold birthHeight Real.logb
  rw [log_eps, div_one]
  unfold birthProduct
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
    exact_mod_cast (mem_births.mp hp).2.pos.ne')]
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_births, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨hle, hp⟩
    exact ⟨⟨hp.pos, hle⟩, hp⟩
  · rintro ⟨⟨-, hle⟩, hp⟩
    exact ⟨hle, hp⟩

/-- The births' wobble, with no logarithm: the births' height at time `ε^u` against that time,
in units of the root. -/
theorem birthWobble_eq (u : ℝ) :
    birthWobble u = (birthHeight ⌊ε ^ u⌋₊ - ε ^ u) / ε ^ (u / 2) := by
  unfold birthWobble
  rw [birthHeight_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor, eps_rpow, eps_rpow]

/-- **The births' law, in the births' product and ε only.** -/
theorem birthAt_iff_height (δ : ℝ) : BirthAt δ ↔ MeasureTheory.IntegrableOn
    (fun u : ℝ => ((birthHeight ⌊ε ^ u⌋₊ - ε ^ u) / ε ^ (u / 2)) ^ 2 * ε ^ (-2 * δ * u))
    (Set.Ioi 0) := by
  unfold BirthAt
  simp only [birthWobble_eq, eps_rpow]

end N

/-- Unconditional RH through the births' product. The failed goal is the energy of the births'
height against the time. No hypothesis of RH or another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthLaw
  intro δ hδ
  rw [N.birthAt_iff_height]
  -- Missing: for every δ > 0, the births' height stays close enough to the time that this is finite.
  done

#print axioms N.birthProduct_eq
#print axioms N.birthHeight_eq_theta
#print axioms N.birthAt_iff_height
