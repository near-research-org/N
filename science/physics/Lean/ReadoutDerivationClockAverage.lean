import ReadoutDerivation

/-!
Exact uniform-time energy fairness of the actual FTN clock, for every finite
period p≥2. No independent random axes, Gaussian sampling or probability law
is introduced. Uniform full-period weighting is explicit; the theorem does
not address arbitrary detector times or identify energy with outcome frequency.
-/
namespace Physics.ReadoutDerivationClockAverage
open Finset Physics.ReadoutDerivation

theorem ball_nat_pow (p n : ℕ) : N.ball p (n : ℝ) = (N.ball p 1)^n := by
  induction n with
  | zero => simp [N.ball]
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, N.ball_add, ih, pow_succ]

theorem clock_sum_zero (p : ℕ) (hp : 2 ≤ p) :
    ∑ k ∈ range p, N.ball p (k : ℝ) = 0 := by
  have hp0 : 0 < p := by omega
  have hne : N.ball p 1 ≠ 1 := by
    intro h
    have hd : p ∣ 1 := (N.home_iff hp0 1).mp (by simpa [N.Home] using h)
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  have hpow : (N.ball p 1)^p = 1 := by
    rw [← ball_nat_pow]
    exact (N.ball_eq_one_iff hp0 (p : ℝ)).mpr ⟨1, by simp⟩
  have hg := geom_sum_mul (N.ball p 1) p
  rw [hpow, sub_self] at hg
  have hs : ∑ k ∈ range p, (N.ball p 1)^k = 0 :=
    (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hne)
  simpa only [ball_nat_pow] using hs

/-- The same cancellation holds after any common phase shift. -/
theorem shifted_clock_sum_zero (p : ℕ) (hp : 2 ≤ p) (u : ℝ) :
    ∑ k ∈ range p, N.ball p ((k : ℝ)+u) = 0 := by
  simp_rw [N.ball_add]
  rw [← sum_mul, clock_sum_zero p hp, zero_mul]

/-- Uniform complete-clock averaging gives exactly one half of the total
channel energy, independently of the clock's starting phase. -/
theorem full_clock_energy_half (p : ℕ) (hp : 2 ≤ p) (u : ℝ) :
    (∑ k ∈ range p, energyFraction (N.ball p ((k : ℝ)+u))) / (p : ℝ) = 1/2 := by
  have hr := congrArg Complex.re (shifted_clock_sum_zero p hp u)
  simp at hr
  have hpoint (k : ℕ) : energyFraction (N.ball p ((k : ℝ)+u)) =
      (1+(N.ball p ((k : ℝ)+u)).re)/2 := energy_fraction_unit _ (N.norm_ball _ _)
  simp_rw [hpoint]
  rw [← sum_div, sum_add_distrib, hr]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one, add_zero]
  have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  field_simp
  <;> ring

/-- The same clock sampled only at home has plus-energy fraction one.
Thus full-period fairness cannot be extended to arbitrary detector times. -/
theorem home_sampling_energy_one (p : ℕ) (hp : 0 < p) (k : ℕ) :
    energyFraction (N.ball p ((p : ℝ)*(k : ℝ))) = 1 := by
  have hb : N.ball p ((p : ℝ)*(k : ℝ)) = 1 :=
    (N.ball_eq_one_iff hp _).mpr ⟨(k : ℤ), by simp⟩
  rw [hb, energy_fraction_unit 1 (by norm_num)]
  norm_num

end Physics.ReadoutDerivationClockAverage
#print axioms Physics.ReadoutDerivationClockAverage.ball_nat_pow
#print axioms Physics.ReadoutDerivationClockAverage.clock_sum_zero
#print axioms Physics.ReadoutDerivationClockAverage.shifted_clock_sum_zero
#print axioms Physics.ReadoutDerivationClockAverage.full_clock_energy_half

#print axioms Physics.ReadoutDerivationClockAverage.home_sampling_energy_one
