import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

open ArithmeticFunction Finset

namespace N.PairFloor

def cut (u : ℕ) (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ u then f n else 0, by simp⟩

@[simp] theorem cut_apply (u n : ℕ) (f : ArithmeticFunction ℤ) :
    cut u f n = if n ≤ u then f n else 0 := rfl

def M (N : ℕ) : ℤ := ∑ n ∈ Ioc 0 N, moebius n

def Q (N : ℕ) : ℤ :=
  ∑ a ∈ Ioc 0 (Nat.sqrt N), ∑ b ∈ Ioc 0 (Nat.sqrt N),
    moebius a * moebius b * (N / (a * b) : ℕ)

theorem one_factor_small {N a b : ℕ} (h : a * b ≤ N) :
    a ≤ Nat.sqrt N ∨ b ≤ Nat.sqrt N := by
  rcases le_total a b with hab | hba
  · exact Or.inl (Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab).trans h))
  · exact Or.inr (Nat.le_sqrt.mpr ((Nat.mul_le_mul_right b hba).trans h))

theorem late_pair_zero (f g : ArithmeticFunction ℤ) (N n : ℕ)
    (hf : ∀ k ≤ Nat.sqrt N, f k = 0) (hg : ∀ k ≤ Nat.sqrt N, g k = 0)
    (hn : n ≤ N) : (f * g) n = 0 := by
  rw [mul_apply]
  apply sum_eq_zero
  intro x hx
  have hprod : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.1 hx).1
  rcases one_factor_small (hprod ▸ hn) with ha | hb
  · rw [hf _ ha, zero_mul]
  · rw [hg _ hb, mul_zero]

theorem convolve_zero_below (f g : ArithmeticFunction ℤ) (N n : ℕ)
    (hf : ∀ k ≤ N, f k = 0) (hn : n ≤ N) : (f * g) n = 0 := by
  rw [mul_apply]
  apply sum_eq_zero
  intro x hx
  obtain ⟨hprod, hn0⟩ := Nat.mem_divisorsAntidiagonal.1 hx
  have hxle : x.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨x.2, hprod.symm⟩
  rw [hf _ (hxle.trans hn), zero_mul]

theorem remainder_zero (N n : ℕ) (hn : n ≤ N) :
    (((moebius - cut (Nat.sqrt N) moebius) *
      (moebius - cut (Nat.sqrt N) moebius)) * (zeta : ArithmeticFunction ℤ)) n = 0 := by
  apply convolve_zero_below _ _ N n _ hn
  intro k hk
  apply late_pair_zero _ _ N k _ _ hk
  · intro m hm
    change moebius m - cut (Nat.sqrt N) moebius m = 0
    simp [hm]
  · intro m hm
    change moebius m - cut (Nat.sqrt N) moebius m = 0
    simp [hm]

theorem inverse_expansion (f : ArithmeticFunction ℤ) :
    ((moebius - f) * (moebius - f)) * (zeta : ArithmeticFunction ℤ) =
      moebius - f - f + (f * f) * zeta := by
  calc
    _ = moebius * (moebius * zeta) - f * (moebius * zeta) -
        f * (moebius * zeta) + (f * f) * zeta := by ring
    _ = _ := by rw [moebius_mul_coe_zeta]; simp

theorem pointwise_identity (N n : ℕ) (hn : n ≤ N) :
    moebius n = 2 * cut (Nat.sqrt N) moebius n -
      ((cut (Nat.sqrt N) moebius * cut (Nat.sqrt N) moebius) *
        (zeta : ArithmeticFunction ℤ)) n := by
  have h := remainder_zero N n hn
  rw [inverse_expansion] at h
  change moebius n - cut (Nat.sqrt N) moebius n - cut (Nat.sqrt N) moebius n +
    ((cut (Nat.sqrt N) moebius * cut (Nat.sqrt N) moebius) *
      (zeta : ArithmeticFunction ℤ)) n = 0 at h
  linarith

theorem sum_cut_mul (u N : ℕ) (hu : u ≤ N) (f : ArithmeticFunction ℤ) (g : ℕ → ℤ) :
    (∑ n ∈ Ioc 0 N, cut u f n * g n) = ∑ n ∈ Ioc 0 u, f n * g n := by
  have hset : (Ioc 0 N).filter (· ≤ u) = Ioc 0 u := by
    ext n
    simp only [mem_filter, mem_Ioc]
    omega
  simp only [cut_apply, ite_mul, zero_mul]
  rw [← sum_filter, hset]

theorem sum_cut (u N : ℕ) (hu : u ≤ N) (f : ArithmeticFunction ℤ) :
    (∑ n ∈ Ioc 0 N, cut u f n) = ∑ n ∈ Ioc 0 u, f n := by
  simpa only [mul_one] using sum_cut_mul u N hu f (fun _ => 1)

theorem square_le_div {N a : ℕ} (ha : a ∈ Ioc 0 (Nat.sqrt N)) :
    Nat.sqrt N ≤ N / a := by
  obtain ⟨ha0, hale⟩ := mem_Ioc.1 ha
  apply (Nat.le_div_iff_mul_le ha0).2
  exact (Nat.mul_le_mul_left (Nat.sqrt N) hale).trans (Nat.sqrt_le N)

theorem overlap_eq_Q (N : ℕ) :
    (∑ n ∈ Ioc 0 N,
      ((cut (Nat.sqrt N) moebius * cut (Nat.sqrt N) moebius) *
        (zeta : ArithmeticFunction ℤ)) n) = Q N := by
  rw [mul_assoc, sum_Ioc_mul_eq_sum_sum, sum_cut_mul _ _ (Nat.sqrt_le_self N)]
  unfold Q
  apply sum_congr rfl
  intro a ha
  rw [sum_Ioc_mul_zeta_eq_sum, sum_cut_mul _ _ (square_le_div ha), mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [Nat.div_div_eq_div_mul]
  ring

theorem pair_floor_identity (N : ℕ) : M N = 2 * M (Nat.sqrt N) - Q N := by
  unfold M
  calc
    _ = ∑ n ∈ Ioc 0 N, (2 * cut (Nat.sqrt N) moebius n -
        ((cut (Nat.sqrt N) moebius * cut (Nat.sqrt N) moebius) *
          (zeta : ArithmeticFunction ℤ)) n) := by
      apply sum_congr rfl
      intro n hn
      exact pointwise_identity N n (mem_Ioc.1 hn).2
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_cut _ _ (Nat.sqrt_le_self N), overlap_eq_Q]

theorem pair_floor_ten : Q 10 = -1 := by
  have hsqrt : Nat.sqrt 10 = 3 := by
    symm
    apply Nat.eq_sqrt'.2
    norm_num
  have hset : Ioc 0 3 = ({1, 2, 3} : Finset ℕ) := by decide
  rw [Q, hsqrt, hset]
  norm_num [moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three,
    moebius_apply_one]

#print axioms late_pair_zero
#print axioms pair_floor_identity
#print axioms pair_floor_ten

end N.PairFloor
