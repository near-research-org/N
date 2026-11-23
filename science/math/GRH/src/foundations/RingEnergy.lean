import MertensTransform

namespace FTM.RingEnergy

open Finset ArithmeticFunction
open FTM.MertensTransform

noncomputable def c (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ) ^ 2)

noncomputable def J : ArithmeticFunction ℝ :=
  ArithmeticFunction.pmul (ArithmeticFunction.pow 2 : ArithmeticFunction ℝ)
    (ArithmeticFunction.prodPrimeFactors (fun p => 1 - 1 / (p : ℝ) ^ 2))

theorem J_apply (n : ℕ) : J n = (n : ℝ) ^ 2 * c n := by
  by_cases hn : n = 0
  · simp [hn]
  · simp [J, ArithmeticFunction.pmul_apply, hn, c]

theorem J_mult : J.IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_pow.natCast.pmul
    (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _)

@[simp] theorem c_one : c 1 = 1 := by simp [c]

theorem c_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    c (p ^ k) = 1 - 1 / (p : ℝ) ^ 2 := by
  simp [c, Nat.primeFactors_prime_pow hk.ne' hp]

theorem c_bounds (n : ℕ) : 0 ≤ c n ∧ c n ≤ 1 := by
  have hb (p : ℕ) (hp : p ∈ n.primeFactors) :
      0 ≤ 1 - 1 / (p : ℝ) ^ 2 ∧ 1 - 1 / (p : ℝ) ^ 2 ≤ 1 := by
    have h : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    constructor
    · have hs : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have := (div_le_one₀ (show (0 : ℝ) < (p : ℝ) ^ 2 by positivity)).mpr hs
      linarith
    · have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
      linarith
  exact ⟨Finset.prod_nonneg (fun p hp => (hb p hp).1),
    Finset.prod_le_one₀ (fun p hp => (hb p hp).1) (fun p hp => (hb p hp).2)⟩

theorem J_sum_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∑ i ∈ range (k + 1), J (p ^ i) = ((p ^ k : ℕ) : ℝ) ^ 2 := by
  induction k with
  | zero => simp [J_apply]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, J_apply, c_prime_pow hp (by omega)]
    push_cast
    rw [pow_succ]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring

theorem J_mul_zeta : J * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
    (ArithmeticFunction.pow 2 : ArithmeticFunction ℝ) := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (J_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast) _
    ArithmeticFunction.isMultiplicative_pow.natCast).mpr
  intro p k hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, J_sum_prime_pow hp]
  simp

theorem sum_J_divisors (n : ℕ) : ∑ d ∈ n.divisors, J d = (n : ℝ) ^ 2 := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, J_mul_zeta]
  simp

theorem common_divisors {N a b : ℕ} (ha : a ∈ Ioc 0 N) (_hb : b ∈ Ioc 0 N) :
    {d ∈ Ioc 0 N | d ∣ a ∧ d ∣ b} = (a.gcd b).divisors := by
  ext d
  simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hda, hdb⟩
    exact ⟨Nat.dvd_gcd hda hdb, (Nat.gcd_pos_of_pos_left b (Finset.mem_Ioc.mp ha).1).ne'⟩
  · rintro ⟨hdg, hg⟩
    have hda := hdg.trans (Nat.gcd_dvd_left a b)
    have hdb := hdg.trans (Nat.gcd_dvd_right a b)
    have hd : 0 < d := Nat.pos_of_dvd_of_pos hda (Finset.mem_Ioc.mp ha).1
    exact ⟨⟨hd, (Nat.le_of_dvd (Finset.mem_Ioc.mp ha).1 hda).trans
      (Finset.mem_Ioc.mp ha).2⟩, hda, hdb⟩

theorem diagonalize (f : ℕ → ℝ) (N : ℕ) :
    (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, f a * f b * (a.gcd b : ℝ) ^ 2) =
      ∑ d ∈ Ioc 0 N, J d * (∑ a ∈ Ioc 0 N with d ∣ a, f a) ^ 2 := by
  calc
    _ = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N,
        if d ∣ a ∧ d ∣ b then J d * f a * f b else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [← sum_J_divisors, ← common_divisors ha hb, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ = ∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
        if d ∣ a ∧ d ∣ b then J d * f a * f b else 0 := by
      rw [eq_comm, Finset.sum_comm, Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter,
        Finset.ite_sum_zero, ← ite_and, mul_assoc]

theorem sum_multiples (f : ℕ → ℝ) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ a ∈ Ioc 0 N with d ∣ a, f a) = ∑ j ∈ Ioc 0 (N / d), f (j * d) := by
  symm
  apply Finset.sum_bij (fun j _ => j * d)
  · intro j hj
    obtain ⟨hj0, hjN⟩ := Finset.mem_Ioc.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨Nat.mul_pos hj0 hd, (Nat.le_div_iff_mul_le hd).mp hjN⟩, dvd_mul_left d j⟩
  · intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_right hd hij
  · intro a ha
    obtain ⟨ha, hda⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha0, haN⟩ := Finset.mem_Ioc.mp ha
    refine ⟨a / d, Finset.mem_Ioc.mpr ⟨?_, Nat.div_le_div_right haN⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd ha0 hda) hd
    · exact Nat.div_mul_cancel hda
  · intro j _
    rfl

theorem multiples_transform (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ a ∈ Ioc 0 N with d ∣ a, M (N / a) / (a : ℝ)) = T (N / d) / (d : ℝ) := by
  rw [sum_multiples _ N hd, forward, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp [Nat.div_div_eq_div_mul, div_div, mul_comm]

noncomputable def energy (N : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
    M (N / a) * M (N / b) * (a.gcd b : ℝ) ^ 2 / ((a : ℝ) * b)

theorem energy_eq_squares (N : ℕ) :
    energy N = ∑ d ∈ Ioc 0 N, c d * T (N / d) ^ 2 := by
  have h := diagonalize (fun a => M (N / a) / (a : ℝ)) N
  have left : energy N = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
      (M (N / a) / (a : ℝ)) * (M (N / b) / (b : ℝ)) * (a.gcd b : ℝ) ^ 2 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  rw [left, h]
  apply Finset.sum_congr rfl
  intro d hd
  have hd0 := (Finset.mem_Ioc.mp hd).1
  rw [multiples_transform N hd0, J_apply]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
  field_simp

theorem energy_nonneg (N : ℕ) : 0 ≤ energy N := by
  rw [energy_eq_squares]
  exact Finset.sum_nonneg (fun d _ => mul_nonneg (c_bounds d).1 (sq_nonneg _))

theorem T_sq_le_energy {N : ℕ} (hN : 0 < N) : T N ^ 2 ≤ energy N := by
  rw [energy_eq_squares]
  have h := Finset.single_le_sum
    (fun d (_ : d ∈ Ioc 0 N) => mul_nonneg (c_bounds d).1 (sq_nonneg (T (N / d))))
    (show 1 ∈ Ioc 0 N by simp; omega)
  simpa only [c_one, one_mul, Nat.div_one] using h

theorem rpow_sq (x : ℝ) (hx : 0 ≤ x) (α : ℝ) :
    (x ^ α) ^ 2 = x ^ (2 * α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

theorem energy_powerBound {α : ℝ} (hα : 1 / 2 < α) (hT : PowerBound T α) :
    PowerBound energy (2 * α) := by
  obtain ⟨C, hC, hbound⟩ := hT
  let b : ℕ → ℝ := fun d => 1 / (d : ℝ) ^ (2 * α)
  have hb : Summable b := by
    simpa only [b, one_div] using
      (Real.summable_nat_rpow_inv.mpr (show 1 < 2 * α by linarith))
  have hb0 (d : ℕ) : 0 ≤ b d := by dsimp [b]; positivity
  refine ⟨C ^ 2 * ∑' d, b d, mul_nonneg (sq_nonneg _) (tsum_nonneg hb0), ?_⟩
  intro N hN
  rw [abs_of_nonneg (energy_nonneg N), energy_eq_squares]
  calc
    (∑ d ∈ Ioc 0 N, c d * T (N / d) ^ 2) ≤
        ∑ d ∈ Ioc 0 N, C ^ 2 * (N : ℝ) ^ (2 * α) * b d := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.mp hd
      have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
      have hquot : 0 < N / d := Nat.div_pos hdN hd0
      have ht : T (N / d) ^ 2 ≤ (C * ((N / d : ℕ) : ℝ) ^ α) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hbound (N / d) hquot)
      calc
        c d * T (N / d) ^ 2 ≤ T (N / d) ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) (c_bounds d).2
        _ ≤ (C * ((N / d : ℕ) : ℝ) ^ α) ^ 2 := ht
        _ = C ^ 2 * ((N / d : ℕ) : ℝ) ^ (2 * α) := by
          rw [mul_pow, rpow_sq _ (by positivity)]
        _ ≤ C ^ 2 * ((N : ℝ) / d) ^ (2 * α) := by
          gcongr
          exact Nat.cast_div_le
        _ = C ^ 2 * (N : ℝ) ^ (2 * α) * b d := by
          dsimp [b]
          rw [Real.div_rpow (by positivity) hdR.le]
          ring
    _ = C ^ 2 * (N : ℝ) ^ (2 * α) * ∑ d ∈ Ioc 0 N, b d :=
      (Finset.mul_sum ..).symm
    _ ≤ C ^ 2 * (N : ℝ) ^ (2 * α) * ∑' d, b d :=
      mul_le_mul_of_nonneg_left (hb.sum_le_tsum _ (fun d _ => hb0 d)) (by positivity)
    _ = (C ^ 2 * ∑' d, b d) * (N : ℝ) ^ (2 * α) := by ring

theorem T_powerBound {α : ℝ} (hS : PowerBound energy (2 * α)) : PowerBound T α := by
  obtain ⟨C, hC, hbound⟩ := hS
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro N hN
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (by positivity) _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hC, rpow_sq _ (by positivity)]
  exact (T_sq_le_energy hN).trans ((le_abs_self _).trans (hbound N hN))

theorem powerBound_iff {α : ℝ} (hα : 1 / 2 < α) :
    PowerBound M α ↔ PowerBound energy (2 * α) := by
  rw [FTM.MertensTransform.powerBound_iff (show 0 < α by linarith)]
  exact ⟨energy_powerBound hα, T_powerBound⟩

#print axioms energy_eq_squares
#print axioms T_sq_le_energy
#print axioms powerBound_iff

end FTM.RingEnergy
