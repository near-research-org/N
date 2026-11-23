import FTN
import Calculus
import BirthTotal

/-!
# The failing theorem: the growth of the births' integral

Stated with FTN's names only, and with no "for all" in it: `growth birthIntegral ≤ 3/2`.

* `N.birthIntegral t`: the births' power minus the time, integrated over continuous time from 0 to `t`.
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

/-- **The births' integral:** the births' power minus the time, integrated from time 0 to time `t`.
The integral is FTN's own: the limit of the sums over finer and finer steps. -/
noncomputable def birthIntegral (t : ℝ) : ℝ := N.integral (fun x : ℝ => birthPower ⌊x⌋₊ - x) 0 t

/-- The part of the births' integral before the first tick. -/
noncomputable def birthStart : ℝ := ∫ x in (0 : ℝ)..1, BoomBust.Eb x

/-- From time 0 on, the births' integral is its start plus the integral from 1. -/
theorem birthIntegral_eq_Ab {t : ℝ} (ht : 0 ≤ t) : birthIntegral t = birthStart + BoomBust.Ab t := by
  unfold birthIntegral birthStart BoomBust.Ab
  rw [integral_birth ht]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (BoomBust.intervalIntegrable_Eb 0 1) (BoomBust.intervalIntegrable_Eb 1 t)).symm

/-- **If the births' integral grows no faster than ε ^ (3/2 × the time's power), the Riemann
Hypothesis follows.** -/
theorem RH_of_growth (h : growth birthIntegral ≤ 3 / 2) : RiemannHypothesis := by
  apply BoomBust.RH_of_totalGrowth
  apply BoomBust.totalGrowth_of_birthGrowth
  intro δ hδ
  rw [growth_eq] at h
  have hconst : ∀ q : ℝ, 0 ≤ q → (fun _ : ℝ => birthStart) =O[atTop] (fun t : ℝ => t ^ q) := by
    intro q hq
    refine IsBigO.of_bound |birthStart| ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0 _)]
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow ht hq)
  have hev : birthIntegral =ᶠ[atTop] fun t => birthStart + BoomBust.Ab t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact birthIntegral_eq_Ab ht
  have hne : {p : ℝ | birthIntegral =O[atTop] (fun t : ℝ => t ^ p)}.Nonempty := by
    refine ⟨2, ?_⟩
    show birthIntegral =O[atTop] (fun t : ℝ => t ^ (2 : ℝ))
    exact ((hconst 2 (by norm_num)).add BoomBust.Ab_isBigO_sq).congr' hev.symm EventuallyEq.rfl
  obtain ⟨p, hp, hlt⟩ := exists_lt_of_csInf_lt hne
    (lt_of_le_of_lt h (by linarith : (3 / 2 : ℝ) < 3 / 2 + δ))
  have hp' : birthIntegral =O[atTop] (fun t : ℝ => t ^ (3 / 2 + δ)) :=
    (show birthIntegral =O[atTop] (fun t : ℝ => t ^ p) from hp).trans
      (BoomBust.isBigO_rpow_mono hlt.le)
  have hAb : (fun t : ℝ => birthIntegral t - birthStart) =ᶠ[atTop] fun t => BoomBust.Ab t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [birthIntegral_eq_Ab ht]; ring
  exact (hp'.sub (hconst _ (by linarith))).congr' hAb EventuallyEq.rfl

/-- **The births' integral law.** For any time `t`, the births' integral up to `t` stays within a
constant times ε ^ (3/2 × the time's power). -/
def BirthIntegralLaw : Prop :=
  ∃ C : ℝ, ∀ t : ℝ, 0 < t → |birthIntegral t| ≤ C * ε ^ (3 / 2 * timePower t)

/-- **The births' integral law gives the Riemann Hypothesis.** -/
theorem RH_of_birthIntegralLaw (h : BirthIntegralLaw) : RiemannHypothesis := by
  apply BoomBust.RH_of_birthTotal
  obtain ⟨C, hC⟩ := h
  refine ⟨C + |birthStart|, fun t ht => ?_⟩
  have ht0 : (0 : ℝ) < t := by linarith
  have h1 := hC t ht0
  rw [eps_pow_timePower ht0, birthIntegral_eq_Ab ht0.le] at h1
  have hpow : (1 : ℝ) ≤ t ^ (3 / 2 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have habs : |BoomBust.Ab t| ≤ |birthStart + BoomBust.Ab t| + |birthStart| := by
    have := abs_sub (birthStart + BoomBust.Ab t) birthStart
    simpa using this
  have : |birthStart| ≤ |birthStart| * t ^ (3 / 2 : ℝ) := le_mul_of_one_le_right (abs_nonneg _) hpow
  linarith [add_mul C |birthStart| (t ^ (3 / 2 : ℝ))]

end N

/-- Unconditional RH. The failed goal is the births' integral law. No hypothesis of RH or another
open conjecture is supplied. -/
theorem riemann_hypothesis : RiemannHypothesis := by
  apply N.RH_of_birthIntegralLaw
  unfold N.BirthIntegralLaw
  -- Missing: one constant C that holds the births' integral within C · ε ^ (3/2 × timePower t)
  -- at any time t.
  done

#print axioms N.RH_of_growth
#print axioms N.RH_of_birthIntegralLaw
