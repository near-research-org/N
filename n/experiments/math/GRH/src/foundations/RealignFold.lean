import SpinComposition
import EEquation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Chebyshev

namespace FTM.RealignFold

open scoped BigOperators ComplexConjugate Real
open Finset Complex

def dialFold (e : ℕ) : FTM.Spin (Fin (e + 1)) where
  forward := Fin.rev
  backward := Fin.rev
  backward_forward := Fin.rev_rev
  forward_backward := Fin.rev_rev

theorem dial_palindrome {K : Type*} [Field K] (e : ℕ) {y : K} (hy : y ≠ 0) :
    y ^ e * ∑ i : Fin (e + 1), y⁻¹ ^ i.val = ∑ i : Fin (e + 1), y ^ i.val := by
  rw [Finset.mul_sum]
  let r : Fin (e + 1) ≃ Fin (e + 1) :=
    { toFun := (dialFold e).forward, invFun := (dialFold e).backward,
      left_inv := (dialFold e).backward_forward, right_inv := (dialFold e).forward_backward }
  rw [← Equiv.sum_comp r (fun i : Fin (e + 1) => y ^ e * y⁻¹ ^ i.val)]
  apply Finset.sum_congr rfl
  intro i _
  change y ^ e * y⁻¹ ^ (Fin.rev i).val = y ^ i.val
  have hi : i.val ≤ e := Nat.lt_succ_iff.mp i.isLt
  have hrev : (Fin.rev i).val = e - i.val := by rw [Fin.val_rev]; omega
  rw [hrev, inv_pow]
  have hsplit : y ^ e = y ^ i.val * y ^ (e - i.val) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy), mul_one]

theorem dial_zero {K : Type*} [Field K] (e : ℕ) (ω : K)
    (closed : ω ^ (e + 1) = 1) (nontrivial : ω ≠ 1) :
    ∑ i : Fin (e + 1), ω ^ i.val = 0 :=
  FTM.SpinComposition.cycle_sum_zero (e + 1) ω closed nontrivial

theorem dial_zero_iff {K : Type*} [Field K] [CharZero K] (e : ℕ) (y : K) :
    ∑ i ∈ range (e + 1), y ^ i = 0 ↔ y ^ (e + 1) = 1 ∧ y ≠ 1 := by
  constructor
  · intro h
    have hy : y ≠ 1 := by
      rintro rfl
      have h' : ((e + 1 : ℕ) : K) = 0 := by simpa using h
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero e)) h'
    refine ⟨?_, hy⟩
    have hg := geom_sum_mul y (e + 1)
    rw [h, zero_mul] at hg
    exact (sub_eq_zero.mp hg.symm)
  · rintro ⟨h1, h2⟩
    have hz := dial_zero e y h1 h2
    rwa [Fin.sum_univ_eq_sum_range (fun i => y ^ i)] at hz

def fold (L : ℕ) (hL : L ≠ 0) : FTM.Spin {d // d ∣ L} where
  forward d := ⟨L / d.val, Nat.div_dvd_of_dvd d.property⟩
  backward d := ⟨L / d.val, Nat.div_dvd_of_dvd d.property⟩
  backward_forward d := Subtype.ext (Nat.div_div_self d.property hL)
  forward_backward d := Subtype.ext (Nat.div_div_self d.property hL)

theorem fold_reverses_dials {L : ℕ} (hL : L ≠ 0) (d : {d // d ∣ L}) (p : ℕ) :
    ((fold L hL).forward d).val.factorization p = L.factorization p - d.val.factorization p := by
  change (L / d.val).factorization p = _
  rw [Nat.factorization_div d.property]
  rfl

theorem fold_sum {M : Type*} [AddCommMonoid M] (L : ℕ) (f : ℕ → M) :
    ∑ d ∈ L.divisors, f (L / d) = ∑ d ∈ L.divisors, f d :=
  Nat.sum_div_divisors L f

noncomputable def foldedRing (L : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ L.divisors, ((L / d : ℕ) : ℂ) ^ (s / 2) * (d : ℂ) ^ (-(s / 2))

theorem foldedRing_even (L : ℕ) (s : ℂ) : foldedRing L (-s) = foldedRing L s := by
  by_cases hL : L = 0
  · simp [foldedRing, hL]
  unfold foldedRing
  rw [← fold_sum L (fun d => ((L / d : ℕ) : ℂ) ^ (-s / 2) * (d : ℂ) ^ (-(-s / 2)))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hL, neg_div, neg_neg, mul_comm]

theorem realign_fold_even (n : ℕ) (s : ℂ) :
    foldedRing (FTM.EEquation.realignSize n) (-s) = foldedRing (FTM.EEquation.realignSize n) s :=
  foldedRing_even _ s

noncomputable def ringSum (L : ℕ) (s : ℂ) : ℂ := ∑ d ∈ L.divisors, (d : ℂ) ^ (-s)

theorem cpow_tower (p i : ℕ) (s : ℂ) : (((p ^ i : ℕ) : ℂ)) ^ (-s) = ((p : ℂ) ^ (-s)) ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, Nat.cast_mul, natCast_mul_natCast_cpow, ih, pow_succ]

noncomputable def term (s : ℂ) : ArithmeticFunction ℂ :=
  ⟨fun d => if d = 0 then 0 else (d : ℂ) ^ (-s), by simp⟩

theorem term_apply {s : ℂ} {d : ℕ} (hd : d ≠ 0) : term s d = (d : ℂ) ^ (-s) := by
  change (if d = 0 then 0 else (d : ℂ) ^ (-s)) = _
  simp [hd]

theorem term_isMultiplicative (s : ℂ) : (term s).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨by rw [term_apply one_ne_zero]; simp, ?_⟩
  intro m n hm hn _
  rw [term_apply (mul_ne_zero hm hn), term_apply hm, term_apply hn, Nat.cast_mul,
    natCast_mul_natCast_cpow]

theorem ringSum_eq_conv (L : ℕ) (s : ℂ) :
    ringSum L s = (term s * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)) L := by
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  unfold ringSum
  apply Finset.sum_congr rfl
  intro d hd
  rw [term_apply (Nat.ne_of_gt (Nat.pos_of_mem_divisors hd))]

theorem ringSum_dials {L : ℕ} (hL : L ≠ 0) (s : ℂ) :
    ringSum L s = ∏ p ∈ L.primeFactors,
      ∑ i ∈ range (L.factorization p + 1), ((p : ℂ) ^ (-s)) ^ i := by
  have hmul : (term s * (ArithmeticFunction.zeta : ArithmeticFunction ℂ)).IsMultiplicative :=
    (term_isMultiplicative s).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  rw [ringSum_eq_conv, ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hmul hL,
    Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow pp]
  apply Finset.sum_congr rfl
  intro i _
  rw [term_apply (pow_ne_zero _ pp.ne_zero), cpow_tower]

theorem ringSum_eq_zero_iff {L : ℕ} (hL : L ≠ 0) (s : ℂ) :
    ringSum L s = 0 ↔ ∃ p ∈ L.primeFactors,
      ((p : ℂ) ^ (-s)) ^ (L.factorization p + 1) = 1 ∧ (p : ℂ) ^ (-s) ≠ 1 := by
  rw [ringSum_dials hL, Finset.prod_eq_zero_iff]
  simp_rw [dial_zero_iff]

theorem notch_re {p : ℕ} (pp : p.Prime) {s : ℂ} {k : ℕ} (hk : k ≠ 0)
    (h : ((p : ℂ) ^ (-s)) ^ k = 1) : s.re = 0 := by
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = 1 := by
    have := congrArg norm h
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk).mp this
  rw [norm_natCast_cpow_of_pos pp.pos] at hnorm
  have hlog := congrArg Real.log hnorm
  rw [Real.log_rpow (by exact_mod_cast pp.pos), Real.log_one] at hlog
  have hlp : Real.log p ≠ 0 := ne_of_gt (Real.log_pos (by exact_mod_cast pp.one_lt))
  have hre : (-s).re = 0 := (mul_eq_zero.mp hlog).resolve_right hlp
  simpa using hre

theorem ringSum_zero_re {L : ℕ} (hL : L ≠ 0) {s : ℂ} (h : ringSum L s = 0) : s.re = 0 := by
  obtain ⟨p, hp, h1, -⟩ := (ringSum_eq_zero_iff hL s).mp h
  exact notch_re (Nat.prime_of_mem_primeFactors hp) (Nat.succ_ne_zero _) h1

theorem realign_zero_iff (n : ℕ) (s : ℂ) :
    ringSum (FTM.EEquation.realignSize n) s = 0 ↔ ∃ p ∈ Nat.primesLE n,
      ((p : ℂ) ^ (-s)) ^ (p.log n + 1) = 1 ∧ (p : ℂ) ^ (-s) ≠ 1 := by
  rw [FTM.EEquation.realignSize_eq, ringSum_eq_zero_iff (Nat.lcmUpto_ne_zero n),
    Nat.primeFactors_lcmUpto]
  constructor
  · rintro ⟨p, hp, h1, h2⟩
    rw [Nat.factorization_lcmUpto n (Nat.prime_of_mem_primesLE hp)] at h1
    exact ⟨p, hp, h1, h2⟩
  · rintro ⟨p, hp, h1, h2⟩
    refine ⟨p, hp, ?_, h2⟩
    rw [Nat.factorization_lcmUpto n (Nat.prime_of_mem_primesLE hp)]
    exact h1

theorem realign_zero_re (n : ℕ) {s : ℂ} (h : ringSum (FTM.EEquation.realignSize n) s = 0) :
    s.re = 0 :=
  ringSum_zero_re (by rw [FTM.EEquation.realignSize_eq]; exact Nat.lcmUpto_ne_zero n) h

theorem primorial_fold_zero_re (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {s : ℂ}
    (h : ∏ p ∈ P, (1 - (p : ℂ) ^ (-s)) = 0) : s.re = 0 := by
  obtain ⟨p, hp, h1⟩ := Finset.prod_eq_zero_iff.mp h
  exact notch_re (hP p hp) one_ne_zero (by rw [pow_one]; exact (sub_eq_zero.mp h1).symm)

noncomputable def tauRing (s : ℂ) : ℂ := 2 * (2 * π) ^ (-s) * Gamma s * cos (π * s / 2)

noncomputable def chi (s : ℂ) : ℂ := tauRing (1 - s)

theorem tauRing_functional {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs' : s ≠ 1) :
    riemannZeta (1 - s) = tauRing s * riemannZeta s :=
  riemannZeta_one_sub hs hs'

theorem tauRing_mul {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) : tauRing s * tauRing (1 - s) = 1 := by
  unfold tauRing
  have h2π : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin : sin (π * s) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    apply hs k
    have : (π : ℂ) * s = π * k := by rw [hk]; ring
    exact mul_left_cancel₀ hπ this
  have hpow : (2 * (π : ℂ)) ^ (-s) * (2 * π) ^ (-(1 - s)) = (2 * (π : ℂ))⁻¹ := by
    rw [← cpow_add _ _ h2π, show -s + -(1 - s) = (-1 : ℂ) by ring, cpow_neg_one]
  have hcos : cos (π * (1 - s) / 2) = sin (π * s / 2) := by
    rw [show (π : ℂ) * (1 - s) / 2 = π / 2 - π * s / 2 by ring, cos_pi_div_two_sub]
  have hdouble : cos (π * s / 2) * sin (π * s / 2) = sin (π * s) / 2 := by
    have h2 := sin_two_mul ((π : ℂ) * s / 2)
    rw [show 2 * ((π : ℂ) * s / 2) = π * s by ring] at h2
    linear_combination (-1 / 2 : ℂ) * h2
  have hG := Complex.Gamma_mul_Gamma_one_sub s
  calc 2 * (2 * (π : ℂ)) ^ (-s) * Gamma s * cos (π * s / 2) *
        (2 * (2 * π) ^ (-(1 - s)) * Gamma (1 - s) * cos (π * (1 - s) / 2))
      = 4 * ((2 * (π : ℂ)) ^ (-s) * (2 * π) ^ (-(1 - s))) * (Gamma s * Gamma (1 - s)) *
          (cos (π * s / 2) * cos (π * (1 - s) / 2)) := by ring
    _ = 4 * (2 * (π : ℂ))⁻¹ * ((π : ℂ) / sin (π * s)) * (sin (π * s) / 2) := by
          rw [hpow, hG, hcos, hdouble]
    _ = 1 := by field_simp; ring

noncomputable def tauFold (A : ℂ → ℂ) (s : ℂ) : ℂ := A s + chi s * A (1 - s)

theorem tauFold_symm (A : ℂ → ℂ) {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    tauFold A (1 - s) = chi (1 - s) * tauFold A s := by
  unfold tauFold chi
  rw [sub_sub_cancel, mul_add, ← mul_assoc, tauRing_mul hs, one_mul, add_comm]

theorem tauFold_pairs (A : ℂ → ℂ) {ρ : ℂ} (hρ : ∀ n : ℤ, ρ ≠ n) (h : tauFold A ρ = 0) :
    tauFold A (1 - ρ) = 0 := by
  rw [tauFold_symm A hρ, h, mul_zero]

theorem zeta_tauFold {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    tauFold riemannZeta s = 2 * riemannZeta s := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -n := by
    intro n hn
    apply hs (1 + n)
    push_cast
    linear_combination -hn
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs 0
    push_cast
    linear_combination -h
  have hz := tauRing_functional h1 h2
  rw [sub_sub_cancel] at hz
  unfold tauFold chi
  rw [← hz]
  ring

theorem tauRing_conj (s : ℂ) : tauRing (conj s) = conj (tauRing s) := by
  unfold tauRing
  have harg : (2 * (π : ℂ)).arg ≠ π := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  have hc : (2 * (π : ℂ)) ^ (-conj s) = conj ((2 * (π : ℂ)) ^ (-s)) := by
    rw [← map_neg, cpow_conj _ _ harg]
    congr 2
    rw [map_mul, conj_ofReal, map_ofNat]
  have hcos : cos (π * conj s / 2) = conj (cos (π * s / 2)) := by
    rw [← cos_conj]
    congr 1
    rw [map_div₀, map_mul, conj_ofReal, map_ofNat]
  rw [hc, Gamma_conj, hcos, map_mul, map_mul, map_mul, map_ofNat]

theorem chi_norm_critical (t : ℝ) : ‖chi (1 / 2 + t * I)‖ = 1 := by
  set s : ℂ := 1 / 2 + t * I
  have hs : ∀ n : ℤ, (1 - s) ≠ n := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp [s] at hre
    have h2 : (2 : ℝ) * n = 1 := by linarith
    have h3 : (2 : ℤ) * n = 1 := by exact_mod_cast h2
    omega
  have hconj : conj (chi s) = tauRing s := by
    unfold chi
    rw [← tauRing_conj]
    congr 1
    apply Complex.ext <;> (simp [s]; try norm_num)
  have hprod : chi s * conj (chi s) = 1 := by
    rw [hconj]
    unfold chi
    have := tauRing_mul hs
    rwa [sub_sub_cancel] at this
  rw [Complex.mul_conj] at hprod
  have hn : Complex.normSq (chi s) = 1 := by exact_mod_cast hprod
  rw [Complex.normSq_eq_norm_sq] at hn
  have h0 : 0 ≤ ‖chi s‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖chi s‖ - 1), sq_nonneg (‖chi s‖ + 1)]

theorem tauFold_real_on_line (A : ℂ → ℂ) (hA : ∀ z, A (conj z) = conj (A z)) (t : ℝ) :
    conj (tauFold A (1 / 2 + t * I)) = conj (chi (1 / 2 + t * I)) * tauFold A (1 / 2 + t * I) := by
  set s : ℂ := 1 / 2 + t * I
  have hline : 1 - s = conj s := by apply Complex.ext <;> (simp [s]; try norm_num)
  have hunit : conj (chi s) * chi s = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, chi_norm_critical t]
    simp
  unfold tauFold
  rw [hline, map_add, map_mul, hA, Complex.conj_conj, mul_add, ← mul_assoc, hunit, one_mul,
    add_comm]

#print axioms dial_palindrome
#print axioms dial_zero_iff
#print axioms fold_reverses_dials
#print axioms foldedRing_even
#print axioms realign_fold_even
#print axioms ringSum_dials
#print axioms ringSum_zero_re
#print axioms realign_zero_iff
#print axioms realign_zero_re
#print axioms primorial_fold_zero_re
#print axioms tauRing_mul
#print axioms tauFold_symm
#print axioms tauFold_pairs
#print axioms zeta_tauFold
#print axioms chi_norm_critical
#print axioms tauFold_real_on_line

end FTM.RealignFold
