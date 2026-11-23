import RingEnergy
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-! Exact finite positivity certificates preserving arithmetic cross terms.
The optimization identity is the finite algebraic step after Selberg's divisor
change of variables; no Gaussian-Weil or Riemann-hypothesis claim is made. -/

open Finset
namespace ArithmeticGramSchur

/-- Completing squares under a linear constraint, with the residual retained. -/
theorem constrained_energy_identity {ι : Type*} (s : Finset ι)
    (w b y : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) {H C : ℝ} (hH : H ≠ 0)
    (hdef : ∑ i ∈ s, b i ^ 2 / w i = H) (hc : ∑ i ∈ s, b i * y i = C) :
    ∑ i ∈ s, w i * y i ^ 2 =
      C ^ 2 / H + ∑ i ∈ s, w i * (y i - C * b i / (w i * H)) ^ 2 := by
  have hp : ∀ i ∈ s, w i * (y i - C * b i / (w i * H)) ^ 2 =
      w i * y i ^ 2 - (2 * C / H) * (b i * y i) + (C ^ 2 / H ^ 2) * (b i ^ 2 / w i) := by
    intro i hi
    field_simp [(hw i hi).ne', hH]
    ring
  rw [sum_congr rfl hp, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, hc, hdef]
  field_simp
  ring

/-- The exact optimizer is a lower bound for every coefficient vector. -/
theorem constrained_energy_lower_bound {ι : Type*} (s : Finset ι)
    (w b y : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) {H C : ℝ} (hH : H ≠ 0)
    (hdef : ∑ i ∈ s, b i ^ 2 / w i = H) (hc : ∑ i ∈ s, b i * y i = C) :
    C ^ 2 / H ≤ ∑ i ∈ s, w i * y i ^ 2 := by
  rw [constrained_energy_identity s w b y hw hH hdef hc]
  exact le_add_of_nonneg_right (sum_nonneg fun i hi => mul_nonneg (hw i hi).le (sq_nonneg _))

/-- An actual unconditional arithmetic Gram form supplied by the existing sieve API. -/
theorem selberg_mainSum_nonneg (s : BoundingSieve) (w : ℕ → ℝ) :
    0 ≤ s.mainSum (BoundingSieve.lambdaSquared w) := by
  rw [BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  exact sum_nonneg fun l hl =>
    mul_nonneg (inv_nonneg.mpr (s.selbergTerms_pos (Nat.dvd_of_mem_divisors hl)).le) (sq_nonneg _)

/-- A local prime Gram block, with the mixed term explicitly preserved. -/
theorem prime_block_square_identity (p a b : ℝ) (hp : p ≠ 0) :
    a ^ 2 + 2 * a * b / p + b ^ 2 / p =
      (a + b / p) ^ 2 + ((p - 1) / p ^ 2) * b ^ 2 := by
  field_simp
  ring

/-- The local Schur residual has the required sign for every real p ≥ 1. -/
theorem prime_block_nonneg (p a b : ℝ) (hp : 1 ≤ p) :
    0 ≤ a ^ 2 + 2 * a * b / p + b ^ 2 / p := by
  rw [prime_block_square_identity p a b (by linarith)]
  positivity

open ArithmeticFunction FTM.MertensTransform

/-- The Mertens floor coefficients have a fixed, parity-sensitive constraint. -/
theorem sum_mertens_quotient {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ Ioc 0 N, M (N / d) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) N
  rw [ArithmeticFunction.coe_zeta_mul_coe_moebius] at h
  have heq : (∑ d ∈ Ioc 0 N, M (N / d)) =
      ∑ d ∈ Ioc 0 N, (ArithmeticFunction.zeta : ArithmeticFunction ℝ) d *
        ∑ a ∈ Ioc 0 (N / d), (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a := by
    apply sum_congr rfl
    intro d hd
    simp [M, partialSum, (mem_Ioc.mp hd).1.ne']
  rw [heq, ← h]
  simp [ArithmeticFunction.one_apply, hN.ne']

/-- The transformed fixed coefficients; `M` is never replaced by free weights. -/
noncomputable def mertensY (N d : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 N with d ∣ a, M (N / a) / (a : ℝ)

 theorem mertensY_eq (N : ℕ) {d : ℕ} (hd : 0 < d) :
    mertensY N d = T (N / d) / (d : ℝ) :=
  FTM.RingEnergy.multiples_transform N hd

/-- Exact linear constraint after the divisor transform, retaining Möbius signs. -/
theorem mertensY_constraint {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) * mertensY N d = 1 := by
  unfold mertensY
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  have hh : ∀ a ∈ Ioc 0 N,
      (∑ d ∈ Ioc 0 N, if d ∣ a then (Nat.totient d : ℝ) *
        (M (N / a) / (a : ℝ)) else 0) = M (N / a) := by
    intro a ha
    have hfilter : {d ∈ Ioc 0 N | d ∣ a} = a.divisors := by
      simpa using (FTM.RingEnergy.common_divisors ha ha)
    rw [← sum_filter, ← sum_mul, hfilter]
    have ht : (∑ d ∈ a.divisors, (Nat.totient d : ℝ)) = (a : ℝ) := by
      exact_mod_cast Nat.sum_totient a
    rw [ht]
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp ha).1.ne'
    field_simp [ha0]
  rw [sum_congr rfl hh]
  exact sum_mertens_quotient hN

/-- The divisor-incidence diagonalization with the ordinary totient weights.
This is the one-dimensional counterpart of `FTM.RingEnergy.diagonalize`. -/
theorem gcd_diagonalize (f : ℕ → ℝ) (N : ℕ) :
    (∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, f a * f b * (a.gcd b : ℝ)) =
      ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) * (∑ a ∈ Ioc 0 N with d ∣ a, f a) ^ 2 := by
  calc
    _ = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N,
        if d ∣ a ∧ d ∣ b then (Nat.totient d : ℝ) * f a * f b else 0 := by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      have ht : (∑ d ∈ (a.gcd b).divisors, (Nat.totient d : ℝ)) = (a.gcd b : ℝ) := by
        exact_mod_cast Nat.sum_totient (a.gcd b)
      rw [← ht, ← FTM.RingEnergy.common_divisors ha hb, mul_sum, sum_filter]
      apply sum_congr rfl
      intro d _
      split_ifs <;> ring
    _ = ∑ d ∈ Ioc 0 N, ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
        if d ∣ a ∧ d ∣ b then (Nat.totient d : ℝ) * f a * f b else 0 := by
      rw [eq_comm, sum_comm, sum_congr rfl (fun _ _ => sum_comm)]
    _ = _ := by
      apply sum_congr rfl
      intro d _
      simp_rw [sq, sum_mul, mul_sum, sum_filter, ite_sum_zero, ← ite_and, mul_assoc]

noncomputable def mertensGram (N : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N,
    M (N / a) / (a : ℝ) * (M (N / b) / (b : ℝ)) * (a.gcd b : ℝ)

noncomputable def totientMass (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ)

/-- Exact excess for the fixed Mertens coefficients. This retains every sign and
never substitutes the freely optimized coefficient vector for the actual one. -/
theorem mertensGram_eq_optimizer_add_residual {N : ℕ} (hN : 0 < N) :
    mertensGram N = 1 / totientMass N +
      ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) *
        (T (N / d) / (d : ℝ) - 1 / totientMass N) ^ 2 := by
  have hw : ∀ d ∈ Ioc 0 N, 0 < (Nat.totient d : ℝ) := by
    intro d hd
    exact_mod_cast Nat.totient_pos.mpr (mem_Ioc.mp hd).1
  have hH : 0 < totientMass N := by
    unfold totientMass
    exact sum_pos (fun d hd => hw d hd) ⟨1, by simp; omega⟩
  have hd : (∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) ^ 2 / (Nat.totient d : ℝ)) = totientMass N := by
    apply sum_congr rfl
    intro d hd
    field_simp
  have hh := constrained_energy_identity (Ioc 0 N)
    (fun d => (Nat.totient d : ℝ)) (fun d => (Nat.totient d : ℝ))
    (mertensY N) hw hH.ne' hd (mertensY_constraint hN)
  unfold mertensGram
  rw [gcd_diagonalize]
  change (∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) * mertensY N d ^ 2) = _
  rw [hh]
  simp only [one_pow]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [mertensY_eq N (mem_Ioc.mp hd).1]
  congr 3
  field_simp [(hw d hd).ne']

/-- Strict positivity of the existing Jordan diagonal weights off zero. -/
theorem jordan_weight_pos {d : ℕ} (hd : 0 < d) : 0 < FTM.RingEnergy.J d := by
  rw [FTM.RingEnergy.J_apply]
  apply mul_pos (by positivity)
  unfold FTM.RingEnergy.c
  apply prod_pos
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  exact sub_pos.mpr ((div_lt_one₀ (by positivity)).mpr (by nlinarith))

noncomputable def jordanConstraintMass (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (Nat.totient d : ℝ) ^ 2 / FTM.RingEnergy.J d

/-- The exact constrained excess in the repository's original RH energy.
The as-yet unbounded second term retains the actual Mertens coefficients. -/
theorem original_energy_eq_optimizer_add_residual {N : ℕ} (hN : 0 < N) :
    FTM.RingEnergy.energy N = 1 / jordanConstraintMass N +
      ∑ d ∈ Ioc 0 N, FTM.RingEnergy.J d *
        (T (N / d) / (d : ℝ) -
          (Nat.totient d : ℝ) / (FTM.RingEnergy.J d * jordanConstraintMass N)) ^ 2 := by
  have hw : ∀ d ∈ Ioc 0 N, 0 < FTM.RingEnergy.J d :=
    fun d hd => jordan_weight_pos (mem_Ioc.mp hd).1
  have hH : 0 < jordanConstraintMass N := by
    unfold jordanConstraintMass
    apply sum_pos _ ⟨1, by simp; omega⟩
    intro d hd
    have hp : 0 < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (mem_Ioc.mp hd).1
    exact div_pos (sq_pos_of_pos hp) (hw d hd)
  have hh := constrained_energy_identity (Ioc 0 N)
    FTM.RingEnergy.J (fun d => (Nat.totient d : ℝ))
    (mertensY N) hw hH.ne' rfl (mertensY_constraint hN)
  have he : FTM.RingEnergy.energy N =
      ∑ d ∈ Ioc 0 N, FTM.RingEnergy.J d * mertensY N d ^ 2 := by
    rw [FTM.RingEnergy.energy_eq_squares]
    apply sum_congr rfl
    intro d hd
    rw [FTM.RingEnergy.J_apply, mertensY_eq N (mem_Ioc.mp hd).1]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hd).1.ne'
    field_simp
  rw [he, hh]
  simp only [one_pow, one_mul]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [mertensY_eq N (mem_Ioc.mp hd).1]

end ArithmeticGramSchur

/-- info: 'ArithmeticGramSchur.constrained_energy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.constrained_energy_identity

/-- info: 'ArithmeticGramSchur.constrained_energy_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.constrained_energy_lower_bound

/-- info: 'ArithmeticGramSchur.selberg_mainSum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.selberg_mainSum_nonneg

/-- info: 'ArithmeticGramSchur.prime_block_square_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.prime_block_square_identity

/-- info: 'ArithmeticGramSchur.prime_block_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.prime_block_nonneg

/-- info: 'ArithmeticGramSchur.sum_mertens_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.sum_mertens_quotient

/-- info: 'ArithmeticGramSchur.mertensY_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.mertensY_eq

/-- info: 'ArithmeticGramSchur.mertensY_constraint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.mertensY_constraint

/-- info: 'ArithmeticGramSchur.gcd_diagonalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.gcd_diagonalize

/-- info: 'ArithmeticGramSchur.mertensGram_eq_optimizer_add_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.mertensGram_eq_optimizer_add_residual

/-- info: 'ArithmeticGramSchur.jordan_weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.jordan_weight_pos

/-- info: 'ArithmeticGramSchur.original_energy_eq_optimizer_add_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ArithmeticGramSchur.original_energy_eq_optimizer_add_residual
