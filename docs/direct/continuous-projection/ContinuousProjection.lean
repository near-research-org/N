module
public import FTN
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FunProp
@[expose] public section

/-! Continuous readings of the unchanged arithmetic rule. No RH estimate is asserted. -/
namespace ContinuousProjection
open Finset N

noncomputable def amplitude (q : ℕ) (t : ℝ) : ℂ :=
  (∑ k ∈ range q, ball q t ^ k) / q
noncomputable def intensity (q : ℕ) (t : ℝ) : ℝ :=
  Complex.normSq (amplitude q t)
noncomputable def reading (p : ℕ) (t : ℝ) : ℝ :=
  1 - 2 * intensity p t + intensity (p ^ 2) t
noncomputable def classReading (S : Finset ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ S, reading p t

theorem ball_nat_mul (q k : ℕ) (t : ℝ) : ball q ((k : ℝ) * t) = ball q t ^ k := by
  induction k with
  | zero => simp [ball]
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ball_add, ih, pow_succ]

theorem clock_root (q : ℕ) (hq : 0 < q) (n : ℕ) : ball q n ^ q = 1 := by
  rw [← ball_nat_mul]
  apply (ball_eq_one_iff hq _).mpr
  exact ⟨n, by simp⟩

theorem amplitude_at_tick (q : ℕ) (hq : 0 < q) (n : ℕ) :
    amplitude q n = if q ∣ n then 1 else 0 := by
  unfold amplitude
  by_cases h : q ∣ n
  · have hb : ball q n = 1 := (home_iff hq n).mpr h
    simp [h, hb, Nat.ne_of_gt hq]
  · have hb : ball q n ≠ 1 := fun hh => h ((home_iff hq n).mp hh)
    have hs := geom_sum_mul (ball q n) q
    rw [clock_root q hq n, sub_self] at hs
    have hz : ∑ k ∈ range q, ball q n ^ k = 0 :=
      (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hb)
    simp [h, hz]

theorem intensity_at_tick (q : ℕ) (hq : 0 < q) (n : ℕ) :
    intensity q n = if q ∣ n then 1 else 0 := by
  rw [intensity, amplitude_at_tick q hq n]
  split_ifs <;> simp

theorem reading_at_tick (p : ℕ) (hp : 0 < p) (n : ℕ) :
    reading p n = (localArrow p n : ℝ) := by
  rw [reading, intensity_at_tick p hp, intensity_at_tick (p ^ 2) (pow_pos hp 2), localArrow_eq]
  push_cast
  split_ifs <;> norm_num

theorem classReading_at_tick (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (n : ℕ) :
    classReading S n = (classArrow S n : ℝ) := by
  unfold classReading classArrow
  push_cast
  exact Finset.prod_congr rfl (fun p hp => reading_at_tick p (hS p hp) n)

theorem reading_moebius (n : ℕ) (hn : 1 ≤ n) :
    classReading (bornBy n) n = (ArithmeticFunction.moebius n : ℝ) := by
  rw [classReading_at_tick, classArrow_bornBy n hn]
  intro p hp
  exact (mem_bornBy.mp hp).2.pos

/-- A single fixed finite clock system represents every positive tick up to T.
No assertion about a dimension-independent cancellation estimate is made. -/
theorem reading_finite_horizon (T n : ℕ) (hn : 1 ≤ n) (hnT : n ≤ T) :
    classReading (bornBy T) n = (ArithmeticFunction.moebius n : ℝ) := by
  have hpos (T : ℕ) : ∀ p ∈ bornBy T, 0 < p :=
    fun p hp => (mem_bornBy.mp hp).2.pos
  have hprime (T : ℕ) : ∀ p ∈ bornBy T, p.Prime :=
    fun p hp => (mem_bornBy.mp hp).2
  have hsub (T : ℕ) (hle : n ≤ T) : n.primeFactors ⊆ bornBy T := by
    intro p hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_bornBy.mpr ⟨(Nat.le_of_dvd (by omega) hd).trans hle, hpp⟩
  rw [classReading_at_tick _ (hpos T)]
  have heq : classArrow (bornBy T) n = classArrow (bornBy n) n := by
    rw [classArrow_eq_prod_primeFactors (hprime T) (by omega) (hsub T hnT),
      classArrow_eq_prod_primeFactors (hprime n) (by omega) (hsub n (le_refl n))]
  rw [heq, classArrow_bornBy n hn]

/-- The cumulative sampled projection is exactly the existing RH arithmetic
quantity, so changing the interpolation alone does not prove a new bound. -/
theorem tally_finite_horizon (T : ℕ) :
    (∑ n ∈ Icc 1 T, classReading (bornBy T) n) =
      ∑ n ∈ Icc 1 T, (ArithmeticFunction.moebius n : ℝ) := by
  apply Finset.sum_congr rfl
  intro n hn
  exact reading_finite_horizon T n (mem_Icc.mp hn).1 (mem_Icc.mp hn).2

/-- A readout of only the period-p phase cannot distinguish home once from
home at the lap time too. This is an obstruction to collapsing the state. -/
theorem no_single_phase_reading (p : ℕ) (hp : 1 < p) :
    ¬ ∃ f : ℂ → ℤ, ∀ n : ℕ, f (ball p n) = localArrow p n := by
  rintro ⟨f, hf⟩
  have hp0 : 0 < p := by omega
  have h1 : ball p p = 1 := (home_iff hp0 p).mpr (dvd_refl p)
  have h2 : ball p (p ^ 2 : ℕ) = 1 :=
    (home_iff hp0 (p ^ 2)).mpr (dvd_pow_self p two_ne_zero)
  have hn : ¬ p ^ 2 ∣ p := by
    intro h
    have := Nat.le_of_dvd hp0 h
    nlinarith
  have ha := hf p
  have hb := hf (p ^ 2)
  rw [h1] at ha
  rw [h2] at hb
  simp [localArrow, hn] at ha
  simp [localArrow] at hb
  omega

theorem continuous_amplitude (q : ℕ) : Continuous (amplitude q) := by
  unfold amplitude ball
  fun_prop

theorem continuous_reading (p : ℕ) : Continuous (reading p) := by
  unfold reading intensity
  have h1 := continuous_amplitude p
  have h2 := continuous_amplitude (p ^ 2)
  fun_prop

theorem continuous_classReading (S : Finset ℕ) : Continuous (classReading S) := by
  unfold classReading
  apply continuous_finsetProd
  intro p hp
  exact continuous_reading p

/-- An explicit phase interaction between Fourier modes. Its value at every
integer tick is one; away from ticks it need not factor into separate clocks. -/
noncomputable def coupling (k l : ℕ) (t : ℝ) : ℂ := ball 1 t ^ (k * l)

theorem coupling_norm (k l : ℕ) (t : ℝ) : ‖coupling k l t‖ = 1 := by
  simp [coupling, norm_ball]

theorem coupling_add (k l : ℕ) (s t : ℝ) :
    coupling k l (s + t) = coupling k l s * coupling k l t := by
  simp [coupling, ball_add, mul_pow]

theorem coupling_at_tick (k l n : ℕ) : coupling k l n = 1 := by
  have hb : ball 1 n = 1 := (home_iff one_pos n).mpr (one_dvd n)
  simp [coupling, hb]

/-- A factorable matrix has this minor equal to zero. This coupling does not
factor for any real time at which ball 1 is away from home. -/
theorem coupling_minor (t : ℝ) :
    coupling 0 0 t * coupling 1 1 t - coupling 0 1 t * coupling 1 0 t = ball 1 t - 1 := by
  simp [coupling]

theorem coupling_minor_half :
    coupling 0 0 (1 / 2) * coupling 1 1 (1 / 2) -
      coupling 0 1 (1 / 2) * coupling 1 0 (1 / 2) = -2 := by
  rw [coupling_minor, half_turn]
  norm_num

#print axioms ball_nat_mul
#print axioms clock_root
#print axioms amplitude_at_tick
#print axioms intensity_at_tick
#print axioms reading_at_tick
#print axioms classReading_at_tick
#print axioms reading_moebius
#print axioms reading_finite_horizon
#print axioms tally_finite_horizon
#print axioms no_single_phase_reading
#print axioms continuous_amplitude
#print axioms continuous_reading
#print axioms continuous_classReading
#print axioms coupling_norm
#print axioms coupling_add
#print axioms coupling_at_tick
#print axioms coupling_minor
#print axioms coupling_minor_half
end ContinuousProjection
