import Mirror
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum

/-! # The walk as a sum over additive frequencies (050/freq)

Exact finite identities behind the frequency experiment.

* `frac_walk`: Σ_{d≤N} μ(d)·(N mod d)/d = N·m(N) − 1, with m(N) = Σ_{d≤N} μ(d)/d.
  (N mod d)/d is the fractional part {N/d}.
* `frac_long`: the long half d > U = ⌊√N⌋ of that sum, read through the mirror:
  Σ_{U<d≤N} μ(d)(N mod d)/d = N(m(N) − m(U)) − Σ_{e≤U} (M(N/e) − M(U)).
* `frac_dft`: the sawtooth at a rational point is a finite sum of additive phases.
  With ζ a primitive d-th root of unity,
    (a mod d)/d = (d−1)/(2d) + (1/d) Σ_{0<j<d} ζ^{ja} / (ζ^{−j} − 1),
  where ζ^{−j} is written ζ^{j(d−1)}.
* `walk_frequencies`: so the walk is exactly a finite double sum over d ≤ N and frequencies
  j/d of Möbius against the additive phases e(jN/d):
    N·m(N) − 1 = Σ_{d≤N} μ(d) [ (d−1)/(2d) + (1/d) Σ_{0<j<d} e(jN/d)/(e(−j/d) − 1) ].
  The weight 1/(e(−j/d) − 1) = −1/2 + (i/2)·cot(πj/d) is about d/(2πi j) for small j. It is
  the discrete version of the coefficient −1/(πh) of sin(2πhy) in ψ(y) = {y} − 1/2.
-/

open Finset ArithmeticFunction

namespace Freq

/-- m(x) = Σ_{d ≤ x} μ(d)/d. -/
noncomputable def m (x : ℕ) : ℚ := ∑ d ∈ Ioc 0 x, (moebius d : ℚ) / d

/-- Σ_{d ≤ N} μ(d)⌊N/d⌋ = 1. -/
lemma moebius_floor_sum (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (moebius d : ℤ) * ((N / d : ℕ) : ℤ) = 1 := by
  have h1 : ∑ n ∈ Ioc 0 N, ((moebius : ArithmeticFunction ℤ) * zeta) n = 1 := by
    rw [moebius_mul_coe_zeta]
    simp only [one_apply]
    rw [sum_ite_eq']
    simp; omega
  rw [← h1, Mirror.sum_mul_zeta]
  simp [Mirror.P_one]

/-- (N mod d)/d = N/d − ⌊N/d⌋. -/
lemma mod_div_eq (N d : ℕ) (hd : 0 < d) :
    ((N % d : ℕ) : ℚ) / d = (N : ℚ) / d - ((N / d : ℕ) : ℚ) := by
  have h := Nat.mod_add_div N d
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h' : ((N % d : ℕ) : ℚ) + d * ((N / d : ℕ) : ℚ) = N := by exact_mod_cast h
  field_simp
  linear_combination h'

/-- **The sawtooth walk.** Σ_{d ≤ N} μ(d){N/d} = N·m(N) − 1. -/
theorem frac_walk (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Ioc 0 N, (moebius d : ℚ) * (((N % d : ℕ) : ℚ) / d) = N * m N - 1 := by
  have h1 := moebius_floor_sum N hN
  have h1q : ∑ d ∈ Ioc 0 N, (moebius d : ℚ) * ((N / d : ℕ) : ℚ) = 1 := by
    have := congrArg (Int.cast : ℤ → ℚ) h1
    push_cast at this
    exact this
  have : ∀ d ∈ Ioc 0 N, (moebius d : ℚ) * (((N % d : ℕ) : ℚ) / d) =
      (N : ℚ) * ((moebius d : ℚ) / d) - (moebius d : ℚ) * ((N / d : ℕ) : ℚ) := by
    intro d hd
    rw [mod_div_eq N d (mem_Ioc.mp hd).1]
    ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, h1q, m]

/-- **The long sawtooth, mirrored.** Only μ below U and the walk at the reflected scales N/e. -/
theorem frac_long (N : ℕ) :
    ∑ d ∈ Ioc (Nat.sqrt N) N, (moebius d : ℚ) * (((N % d : ℕ) : ℚ) / d) =
      N * (m N - m (Nat.sqrt N)) -
        ∑ e ∈ Ioc 0 (Nat.sqrt N), ((Mirror.M (N / e) : ℚ) - Mirror.M (Nat.sqrt N)) := by
  have hl := Mirror.moebius_long_half N
  have hlq : ∑ d ∈ Ioc (Nat.sqrt N) N, (moebius d : ℚ) * ((N / d : ℕ) : ℚ) =
      ∑ e ∈ Ioc 0 (Nat.sqrt N), ((Mirror.M (N / e) : ℚ) - Mirror.M (Nat.sqrt N)) := by
    have := congrArg (Int.cast : ℤ → ℚ) hl
    push_cast at this
    exact this
  have hm : m N - m (Nat.sqrt N) = ∑ d ∈ Ioc (Nat.sqrt N) N, (moebius d : ℚ) / d := by
    rw [m, m, ← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.sqrt_le_self N)]
    ring
  have : ∀ d ∈ Ioc (Nat.sqrt N) N, (moebius d : ℚ) * (((N % d : ℕ) : ℚ) / d) =
      (N : ℚ) * ((moebius d : ℚ) / d) - (moebius d : ℚ) * ((N / d : ℕ) : ℚ) := by
    intro d hd
    have : 0 < d := by have := (mem_Ioc.mp hd).1; omega
    rw [mod_div_eq N d this]
    ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, hlq, hm]

/-! ## The finite Fourier expansion of the sawtooth -/

/-- Telescoping: (z − 1) Σ_{r<n} r z^r = n z^n − Σ_{r<n} z^{r+1}. -/
lemma weighted_geom (z : ℂ) (n : ℕ) :
    (z - 1) * ∑ r ∈ range n, (r : ℂ) * z ^ r = n * z ^ n - ∑ r ∈ range n, z ^ (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- For z^d = 1, z ≠ 1: Σ_{r<d} r z^r = d/(z − 1). -/
lemma weighted_root_sum {z : ℂ} {d : ℕ} (hz : z ^ d = 1) (hz1 : z ≠ 1) :
    ∑ r ∈ range d, (r : ℂ) * z ^ r = d / (z - 1) := by
  have hg : ∑ r ∈ range d, z ^ r = 0 := by
    rw [geom_sum_eq hz1, hz]; simp
  have hgeom : ∑ r ∈ range d, z ^ (r + 1) = 0 := by
    simp only [pow_succ, ← sum_mul, hg, zero_mul]
  have h := weighted_geom z d
  rw [hgeom, hz, sub_zero, mul_one] at h
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [eq_div_iff hz1', mul_comm]
  exact h

/-- Orthogonality of the d-th roots of unity. -/
lemma orth {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (k : ℕ) :
    ∑ j ∈ range d, (ζ ^ k) ^ j = if d ∣ k then (d : ℂ) else 0 := by
  split_ifs with h
  · have : ζ ^ k = 1 := (hζ.pow_eq_one_iff_dvd k).mpr h
    simp [this]
  · have h1 : ζ ^ k ≠ 1 := fun e => h ((hζ.pow_eq_one_iff_dvd k).mp e)
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
      zero_div]

/-- For r < d: d ∣ a + (d−1) r ↔ r = a mod d. -/
lemma dvd_iff_eq_mod {d a r : ℕ} (hd : 0 < d) (hr : r < d) :
    d ∣ a + (d - 1) * r ↔ r = a % d := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hc : (((d - 1 : ℕ)) : ZMod d) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  push_cast
  rw [hc, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hr]
  constructor <;> intro h <;> exact h.symm

/-- ζ^{j(d−1)} ≠ 1 for 0 < j < d. -/
lemma pow_ne_one {ζ : ℂ} {d j : ℕ} (hζ : IsPrimitiveRoot ζ d) (hj0 : 0 < j) (hjd : j < d) :
    ζ ^ (j * (d - 1)) ≠ 1 := by
  intro h
  have h1 : d ∣ j * (d - 1) := (hζ.pow_eq_one_iff_dvd _).mp h
  have h2 : d ∣ j * (d - 1) + j := by
    have : j * (d - 1) + j = j * d := by
      rcases d with _ | d
      · omega
      · simp [Nat.mul_succ]
    rw [this]; exact Dvd.intro_left j rfl
  have h3 : d ∣ j := (Nat.dvd_add_right h1).mp h2
  have := Nat.le_of_dvd hj0 h3
  omega

/-- **The sawtooth at a rational point, as additive frequencies.** For ζ a primitive d-th root
of unity and any a:  d·(a mod d) = d(d−1)/2 + Σ_{0<j<d} ζ^{ja} · d/(ζ^{−j} − 1). -/
theorem mod_dft {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (a : ℕ) :
    (d : ℂ) * ((a % d : ℕ) : ℂ) =
      (d : ℂ) * ((d : ℂ) - 1) / 2 +
        ∑ j ∈ Ioo 0 d, ζ ^ (j * a) * ((d : ℂ) / (ζ ^ (j * (d - 1)) - 1)) := by
  -- the double sum Σ_j ζ^{ja} Σ_r r ζ^{j(d−1) r}
  set S := ∑ j ∈ range d, ζ ^ (j * a) * ∑ r ∈ range d, (r : ℂ) * (ζ ^ (j * (d - 1))) ^ r
  -- swap the sums and use orthogonality
  have hS1 : S = (d : ℂ) * ((a % d : ℕ) : ℂ) := by
    have : S = ∑ r ∈ range d, (r : ℂ) * ∑ j ∈ range d, (ζ ^ (a + (d - 1) * r)) ^ j := by
      simp only [S, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
      rw [← pow_mul, ← pow_mul, show (a + (d - 1) * r) * j = j * a + j * (d - 1) * r by ring,
        pow_add, pow_mul]
      ring
    rw [this]
    have h2 : ∀ r ∈ range d, (r : ℂ) * ∑ j ∈ range d, (ζ ^ (a + (d - 1) * r)) ^ j =
        if r = a % d then (r : ℂ) * d else 0 := by
      intro r hr
      rw [orth hζ]
      by_cases h : r = a % d
      · rw [if_pos ((dvd_iff_eq_mod hd (mem_range.mp hr)).mpr h), if_pos h]
      · rw [if_neg (mt (dvd_iff_eq_mod hd (mem_range.mp hr)).mp h), if_neg h, mul_zero]
    rw [sum_congr rfl h2, sum_ite_eq' (range d) (a % d) (fun r => (r : ℂ) * d)]
    rw [if_pos (mem_range.mpr (Nat.mod_lt a hd))]
    ring
  -- the j = 0 term and the rest
  have hS2 : S = (d : ℂ) * ((d : ℂ) - 1) / 2 +
      ∑ j ∈ Ioo 0 d, ζ ^ (j * a) * ((d : ℂ) / (ζ ^ (j * (d - 1)) - 1)) := by
    have hsplit : range d = insert 0 (Ioo 0 d) := by
      ext j; simp [mem_Ioo]; omega
    have h0 : (0 : ℕ) ∉ Ioo 0 d := by simp
    have key : ∀ f : ℕ → ℂ, Finset.sum (range d) f = f 0 + Finset.sum (Ioo 0 d) f := by
      intro f; rw [hsplit, sum_insert h0]
    simp only [S]
    rw [key (fun j => ζ ^ (j * a) * ∑ r ∈ range d, (r : ℂ) * (ζ ^ (j * (d - 1))) ^ r)]
    congr 1
    · simp only [zero_mul, pow_zero, one_pow, mul_one, one_mul]
      have h := sum_range_id_mul_two d
      have hq : (∑ i ∈ range d, (i : ℂ)) * 2 = (d : ℂ) * ((d : ℂ) - 1) := by
        have : ((∑ i ∈ range d, i : ℕ) : ℂ) * 2 = ((d * (d - 1) : ℕ) : ℂ) := by
          exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one] at this
        push_cast at this
        exact this
      linear_combination hq / 2
    · refine sum_congr rfl fun j hj => ?_
      have hj' := mem_Ioo.mp hj
      congr 1
      apply weighted_root_sum
      · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      · exact pow_ne_one hζ hj'.1 hj'.2
  rw [← hS1, hS2]

/-- The same, divided by d: the fractional part {a/d} as d − 1 additive frequencies. -/
theorem frac_dft {ζ : ℂ} {d : ℕ} (hζ : IsPrimitiveRoot ζ d) (hd : 0 < d) (a : ℕ) :
    ((a % d : ℕ) : ℂ) / d =
      ((d : ℂ) - 1) / (2 * d) +
        (1 / (d : ℂ)) * ∑ j ∈ Ioo 0 d, ζ ^ (j * a) / (ζ ^ (j * (d - 1)) - 1) := by
  have h := mod_dft hζ hd a
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have : ∑ j ∈ Ioo 0 d, ζ ^ (j * a) * ((d : ℂ) / (ζ ^ (j * (d - 1)) - 1)) =
      (d : ℂ) * ∑ j ∈ Ioo 0 d, ζ ^ (j * a) / (ζ ^ (j * (d - 1)) - 1) := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
  rw [this] at h
  have h2 : ((a % d : ℕ) : ℂ) = ((d : ℂ) - 1) / 2 +
      ∑ j ∈ Ioo 0 d, ζ ^ (j * a) / (ζ ^ (j * (d - 1)) - 1) := by
    apply mul_left_cancel₀ hd'
    rw [h]; ring
  rw [h2]
  field_simp

/-- e(1/d) = exp(2πi/d), a primitive d-th root of unity. -/
noncomputable def ed (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

/-- **The walk as additive frequencies (exact, finite).**
N·m(N) − 1 = Σ_{d≤N} μ(d) [ (d−1)/(2d) + (1/d) Σ_{0<j<d} e(jN/d) / (e(−j/d) − 1) ],
with e(jN/d) = (ed d)^{jN} and e(−j/d) = (ed d)^{j(d−1)}. -/
theorem walk_frequencies (N : ℕ) (hN : 1 ≤ N) :
    ((N * m N - 1 : ℚ) : ℂ) =
      ∑ d ∈ Ioc 0 N, (moebius d : ℂ) *
        (((d : ℂ) - 1) / (2 * d) +
          (1 / (d : ℂ)) * ∑ j ∈ Ioo 0 d, ed d ^ (j * N) / (ed d ^ (j * (d - 1)) - 1)) := by
  rw [← frac_walk N hN]
  push_cast
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Ioc.mp hd).1
  rw [frac_dft (Complex.isPrimitiveRoot_exp d hd0.ne') hd0 N]
  rfl

end Freq

#print axioms Freq.frac_walk
#print axioms Freq.frac_long
#print axioms Freq.frac_dft
#print axioms Freq.walk_frequencies
