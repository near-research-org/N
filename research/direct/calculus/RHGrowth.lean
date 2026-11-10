import FTN
import Calculus
import BirthTotal

/-!
# The failing theorem: the growth of the births' total

Stated with FTN's names only, and with no "for all" in it: `growth birthTotal ≤ 3/2`.

* `N.birthTotal t`: the births' power minus the time, added up over continuous time from 1 to `t`.
* `N.timePower t`: the power of ε that equals the time `t`.
* `N.growth f`: the least `p` such that `f` at time `t` stays within a constant times
  ε raised to `p` times the time's power. Only ε is raised to a power.

Time is `t`: ball 1 at time `t` is `ε^(i·τ·t)` (`N.ball_eq_eps`). No other clock is used.
-/

namespace N

open Filter Asymptotics

/-- **The time's power:** the power of ε that equals the time `t`. -/
noncomputable def timePower (t : ℝ) : ℝ := Real.logb ε t

/-- The time is ε raised to the time's power. -/
theorem eps_timePower {t : ℝ} (ht : 0 < t) : ε ^ timePower t = t := by
  unfold timePower
  exact Real.rpow_logb ε_pos (by rw [ε_eq]; exact (Real.exp_one_gt_d9.trans' (by norm_num)).ne') ht

/-- **The growth of `f`**, in powers of ε only: the least `p` such that `f` at time `t` stays
within a constant times ε raised to `p` times the time's power. -/
noncomputable def growth (f : ℝ → ℝ) : ℝ :=
  sInf {p : ℝ | f =O[atTop] (fun t : ℝ => ε ^ (p * timePower t))}

theorem eps_pow_timePower {t : ℝ} (ht : 0 < t) (p : ℝ) : ε ^ (p * timePower t) = t ^ p := by
  rw [mul_comm, Real.rpow_mul ε_pos.le, eps_timePower ht]

theorem growth_eq (f : ℝ → ℝ) :
    growth f = sInf {p : ℝ | f =O[atTop] (fun t : ℝ => t ^ p)} := by
  unfold growth
  congr 1
  ext p
  refine isBigO_congr EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact eps_pow_timePower ht p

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
  rw [growth_eq] at h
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
