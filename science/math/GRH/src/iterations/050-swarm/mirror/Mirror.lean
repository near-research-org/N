import Stacking
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The mirror: the sub-word ↔ complement pairing d ↔ N / d, split at its fixed point.

Every pair (d, e) with d·e ≤ N has d ≤ U or e ≤ U, where U = ⌊√N⌋, and both
exactly when it lies in the square [1, U]². That is the whole hyperbola method:

  Σ_{n ≤ N} (f * g)(n) = Σ_{d ≤ U} f(d) G(N/d) + Σ_{e ≤ U} g(e) F(N/e) − F(U) G(U).

Specialised:
* the fold (λ * 1 = see-through words):  U = Σ_{d≤U} λ(d)⌊N/d⌋ + Σ_{e≤U} L(N/e) − U·L(U);
* the class identity (μ * 1 = blank):     1 = Σ_{d≤U} μ(d)⌊N/d⌋ + Σ_{e≤U} M(N/e) − U·M(U);
* the long half alone:  Σ_{U<d≤N} μ(d)⌊N/d⌋ = Σ_{e≤U} (M(N/e) − M(U));
* the divisor count:    Σ_{n≤N} d(n) = 2 Σ_{d≤U} ⌊N/d⌋ − U².

And on the analytic side: the two halves of the pairing, Σ_{n≤U} n^{-s} and
Σ_{m≤U} m^{s−1}, are complex conjugates exactly on Re s = 1/2, and have equal weight
term by term only there. -/

open Finset ArithmeticFunction

namespace Mirror

variable {R : Type*} [CommRing R]

/-- Partial sums (the walk of `f`). -/
def P (f : ℕ → R) (x : ℕ) : R := ∑ d ∈ Ioc 0 x, f d

/-- Beyond the fixed point the complement is below it. -/
lemma div_le_sqrt {N d : ℕ} (hd : Nat.sqrt N < d) : N / d ≤ Nat.sqrt N := by
  have h1 := Nat.lt_succ_sqrt N
  have hd0 : 0 < d := by omega
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd0]
  calc N < Nat.succ (Nat.sqrt N) * Nat.succ (Nat.sqrt N) := h1
    _ ≤ Nat.succ (Nat.sqrt N) * d := Nat.mul_le_mul_left _ hd

/-- Below the fixed point the complement is above it. -/
lemma sqrt_le_div {N e : ℕ} (he0 : 0 < e) (he : e ≤ Nat.sqrt N) : Nat.sqrt N ≤ N / e := by
  rw [Nat.le_div_iff_mul_le he0]
  calc Nat.sqrt N * e ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul_left _ he
    _ ≤ N := Nat.sqrt_le N

/-- **The long half is the reflected walk.** Sub-words past the fixed point are read
through their complements, which all lie below it. -/
theorem long_half (f g : ℕ → R) (N : ℕ) :
    ∑ d ∈ Ioc (Nat.sqrt N) N, f d * P g (N / d) =
      ∑ e ∈ Ioc 0 (Nat.sqrt N), g e * (P f (N / e) - P f (Nat.sqrt N)) := by
  simp only [P, mul_sum]
  rw [sum_comm' (t' := Ioc 0 (Nat.sqrt N)) (s' := fun e => Ioc (Nat.sqrt N) (N / e))]
  · refine sum_congr rfl fun e he => ?_
    have he' := mem_Ioc.mp he
    rw [← sum_Ioc_consecutive f (Nat.zero_le _) (sqrt_le_div he'.1 he'.2), add_sub_cancel_left,
      mul_sum]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  · intro d e
    simp only [mem_Ioc]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, he1, he2⟩
      have hd0 : 0 < d := by omega
      have hed : e * d ≤ N := (Nat.le_div_iff_mul_le hd0).mp he2
      refine ⟨⟨hd1, (Nat.le_div_iff_mul_le he1).mpr (by rw [mul_comm]; exact hed)⟩, he1,
        le_trans he2 (div_le_sqrt hd1)⟩
    · rintro ⟨⟨hd1, hd2⟩, he1, he2⟩
      have hd0 : 0 < d := by omega
      have hde : d * e ≤ N := (Nat.le_div_iff_mul_le he1).mp hd2
      refine ⟨⟨hd1, le_trans hd2 (Nat.div_le_self _ _)⟩, he1,
        (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hde)⟩

/-- **The hyperbola, split at the fixed point of the pairing.** -/
theorem hyperbola (f g : ℕ → R) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, f d * P g (N / d) =
      ∑ d ∈ Ioc 0 (Nat.sqrt N), f d * P g (N / d) +
        ∑ e ∈ Ioc 0 (Nat.sqrt N), g e * P f (N / e) - P f (Nat.sqrt N) * P g (Nat.sqrt N) := by
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sqrt_le_self N), long_half]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, P]
  ring

lemma P_one (x : ℕ) : P (fun _ => (1 : ℤ)) x = x := by simp [P]

lemma sum_mul_zeta (f : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (f * zeta) n = ∑ d ∈ Ioc 0 N, f d * P (fun _ => (1 : ℤ)) (N / d) := by
  rw [sum_Ioc_mul_zeta_eq_sum]
  simp [P_one]

/-- The class walk M(x) = Σ_{n ≤ x} μ(n). -/
def M (x : ℕ) : ℤ := P (fun n => moebius n) x
/-- The direction walk L(x) = Σ_{n ≤ x} λ(n). -/
def L (x : ℕ) : ℤ := P (fun n => liouville n) x

/-- **The class identity, mirrored.** For N ≥ 1:
1 = Σ_{d≤U} μ(d)⌊N/d⌋ + Σ_{e≤U} M(N/e) − U·M(U). -/
theorem moebius_mirror (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℤ) = ∑ d ∈ Ioc 0 (Nat.sqrt N), moebius d * ((N / d : ℕ) : ℤ) +
      ∑ e ∈ Ioc 0 (Nat.sqrt N), M (N / e) - (Nat.sqrt N : ℤ) * M (Nat.sqrt N) := by
  have h1 : ∑ n ∈ Ioc 0 N, ((moebius : ArithmeticFunction ℤ) * zeta) n = 1 := by
    rw [moebius_mul_coe_zeta]
    simp only [one_apply]
    rw [sum_ite_eq']
    simp; omega
  rw [← h1, sum_mul_zeta, hyperbola]
  simp only [P_one, M, one_mul]
  ring

/-- **The long half of the class identity** is the reflected class walk:
Σ_{U<d≤N} μ(d)⌊N/d⌋ = Σ_{e≤U} (M(N/e) − M(U)). -/
theorem moebius_long_half (N : ℕ) :
    ∑ d ∈ Ioc (Nat.sqrt N) N, moebius d * ((N / d : ℕ) : ℤ) =
      ∑ e ∈ Ioc 0 (Nat.sqrt N), (M (N / e) - M (Nat.sqrt N)) := by
  have := long_half (fun n => (moebius n : ℤ)) (fun _ => (1 : ℤ)) N
  simp only [P_one, one_mul] at this
  exact this

/-- The fold, summed: Σ_{n ≤ N} (λ * 1)(n) = ⌊√N⌋. -/
lemma fold_sum (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((liouville : ArithmeticFunction ℤ) * zeta) n = Nat.sqrt N := by
  rw [fold_eq_seeThrough]
  simp only [seeThrough_apply]
  rw [sum_boole, squares_Ioc, card_image_of_injective _ (fun a b hab => Nat.mul_self_inj.mp hab),
    Nat.card_Ioc]
  simp

/-- **The fold, mirrored.** U = Σ_{d≤U} λ(d)⌊N/d⌋ + Σ_{e≤U} L(N/e) − U·L(U). -/
theorem fold_mirror (N : ℕ) :
    (Nat.sqrt N : ℤ) = ∑ d ∈ Ioc 0 (Nat.sqrt N), liouville d * ((N / d : ℕ) : ℤ) +
      ∑ e ∈ Ioc 0 (Nat.sqrt N), L (N / e) - (Nat.sqrt N : ℤ) * L (Nat.sqrt N) := by
  have h := fold_sum N
  rw [sum_mul_zeta, hyperbola] at h
  simp only [P_one, one_mul] at h
  simp only [L]
  linear_combination -h

/-- **Dirichlet's divisor count, mirrored.** Σ_{n≤N} d(n) = 2 Σ_{d≤U} ⌊N/d⌋ − U². -/
theorem divisor_mirror (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (sigma 0 n : ℤ)) =
      2 * ∑ d ∈ Ioc 0 (Nat.sqrt N), ((N / d : ℕ) : ℤ) - (Nat.sqrt N : ℤ) ^ 2 := by
  have h := hyperbola (fun _ => (1 : ℤ)) (fun _ => (1 : ℤ)) N
  simp only [P_one, one_mul] at h
  have h2 : (∑ n ∈ Ioc 0 N, (sigma 0 n : ℤ)) = ∑ d ∈ Ioc 0 N, ((N / d : ℕ) : ℤ) := by
    exact_mod_cast sum_Ioc_sigma0_eq_sum_div N
  rw [h2, h]
  ring

/-! ## The analytic mirror: s ↔ 1 − s pairs the two halves. -/

open Complex

/-- On the critical line, n^(s−1) is the conjugate of n^(−s). -/
lemma cpow_mirror (n : ℕ) {s : ℂ} (hs : s.re = 1 / 2) :
    (n : ℂ) ^ (s - 1) = (starRingEnd ℂ) ((n : ℂ) ^ (-s)) := by
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  have hc : s - 1 = (starRingEnd ℂ) (-s) := by
    apply Complex.ext <;> simp [hs]; norm_num
  rw [hc, cpow_conj _ _ harg, Complex.conj_natCast]

/-- **On Re s = 1/2 the two halves of the pairing are mirror images:**
Σ_{m≤U} m^(s−1) = conj(Σ_{n≤U} n^(−s)). -/
theorem halves_conjugate (U : ℕ) {s : ℂ} (hs : s.re = 1 / 2) :
    ∑ m ∈ Ioc 0 U, (m : ℂ) ^ (s - 1) = (starRingEnd ℂ) (∑ n ∈ Ioc 0 U, (n : ℂ) ^ (-s)) := by
  rw [map_sum]
  exact sum_congr rfl fun n _ => cpow_mirror n hs

/-- **Equal weight only on the line.** For a word n ≥ 2, |n^(−s)| = |n^(s−1)| iff Re s = 1/2. -/
theorem equal_weight_iff (n : ℕ) (hn : 2 ≤ n) (s : ℂ) :
    ‖(n : ℂ) ^ (-s)‖ = ‖(n : ℂ) ^ (s - 1)‖ ↔ s.re = 1 / 2 := by
  have hn0 : 0 < n := by omega
  rw [norm_natCast_cpow_of_pos hn0, norm_natCast_cpow_of_pos hn0]
  have h1 : (1 : ℝ) < n := by exact_mod_cast hn
  simp only [neg_re, sub_re, one_re]
  constructor
  · intro h
    have := (Real.rpow_right_inj (by positivity) h1.ne').mp h
    linarith
  · intro h; rw [h]; norm_num

end Mirror

#print axioms Mirror.hyperbola
#print axioms Mirror.long_half
#print axioms Mirror.moebius_mirror
#print axioms Mirror.moebius_long_half
#print axioms Mirror.fold_mirror
#print axioms Mirror.divisor_mirror
#print axioms Mirror.halves_conjugate
#print axioms Mirror.equal_weight_iff
