import FTN
import Calculus
import BirthTotal

/-!
# The failing theorem: the growth of the births' total

Stated with FTN's names only, and with no "for all" in it: `growth birthTotal ≤ 3/2`.

* `N.birthTotal t`: the births' power minus the time, added up over continuous time from 1 to `t`.
* `N.growth f`: the power of the time that `f` grows like (the least power `p` with `f` no faster
  than `t^p`).
-/

namespace N

open Filter Asymptotics

/-- **The growth of `f`:** the power of the time that `f` grows like. -/
noncomputable def growth (f : ℝ → ℝ) : ℝ := sInf {p : ℝ | f =O[atTop] (fun t : ℝ => t ^ p)}

/-- A power of the time is a power of ε: `t^p = ε^(p · u)`, where `u` is the power of ε that equals
the time `t`. -/
theorem time_rpow_eq_eps {t : ℝ} (ht : 0 < t) (p : ℝ) : t ^ p = ε ^ (p * Real.logb ε t) := by
  have hlog : Real.logb ε t = Real.log t := by unfold Real.logb; rw [log_eps, div_one]
  rw [eps_rpow, hlog, Real.rpow_def_of_pos ht, mul_comm]

/-- **Growth, in ε.** The growth of `f` is the least `p` such that `f` at time `ε^u` stays within
a constant times `ε^(p · u)`. -/
theorem growth_eq_eps (f : ℝ → ℝ) :
    growth f = sInf {p : ℝ | f =O[atTop] (fun t : ℝ => ε ^ (p * Real.logb ε t))} := by
  unfold growth
  congr 1
  ext p
  refine isBigO_congr EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact time_rpow_eq_eps ht p

/-- **The births' total:** the births' power minus the time, added up from time 1 to time `t`. -/
noncomputable def birthTotal (t : ℝ) : ℝ := total (fun x : ℝ => birthPower ⌊x⌋₊ - x) 1 t

theorem birthTotal_eq_Ab : birthTotal = BoomBust.Ab := by
  funext t
  unfold birthTotal BoomBust.Ab total
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [BoomBust.Eb]
  rw [birthPower_eq_theta, ← Chebyshev.theta_eq_theta_coe_floor]

/-- **If the births' total grows no faster than the time to the power 3/2, the Riemann Hypothesis
follows.** -/
theorem RH_of_growth (h : growth birthTotal ≤ 3 / 2) : RiemannHypothesis := by
  apply BoomBust.RH_of_totalGrowth
  apply BoomBust.totalGrowth_of_birthGrowth
  intro δ hδ
  have hne : {p : ℝ | birthTotal =O[atTop] (fun t : ℝ => t ^ p)}.Nonempty :=
    ⟨2, by rw [birthTotal_eq_Ab]; exact BoomBust.Ab_isBigO_sq⟩
  obtain ⟨p, hp, hlt⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt h (by linarith : (3 / 2 : ℝ) < 3 / 2 + δ))
  have hp' : birthTotal =O[atTop] (fun t : ℝ => t ^ p) := hp
  rw [birthTotal_eq_Ab] at hp'
  exact hp'.trans (BoomBust.isBigO_rpow_mono hlt.le)

end N

/-- Unconditional RH. The failed goal is the growth of the births' total. No hypothesis of RH or
another open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_growth
  -- Missing: the births' total grows no faster than the time to the power 3/2.
  done

#print axioms N.RH_of_growth
#print axioms N.growth_eq_eps
