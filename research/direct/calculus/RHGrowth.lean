import FTN
import Calculus
import BirthTotal

/-!
# The failing theorem: the growth of the births' total

Stated with FTN's names only, and with no "for all" in it: `growth birthTotal ≤ 3/2`.

* `N.birthTotal t`: the births' power minus the time, added up over continuous time from 1 to `t`.
* `N.growth f`: the least power `p` such that `f` at time `t` stays within a constant times `t^p`.

Time is `t`: ball 1 at time `t` is `ε^(i·τ·t)` (`N.ball_eq_eps`). No other clock is used.
-/

namespace N

open Filter Asymptotics

/-- **The growth of `f`:** the least power `p` such that `f` at time `t` stays within a constant
times `t^p`. -/
noncomputable def growth (f : ℝ → ℝ) : ℝ := sInf {p : ℝ | f =O[atTop] (fun t : ℝ => t ^ p)}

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
