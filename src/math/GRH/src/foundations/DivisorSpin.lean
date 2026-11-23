import PrimeExchange
import WeightedSpin
import Mathlib.Data.Finset.NatDivisors

namespace FTM.DivisorSpin

open ArithmeticFunction
open scoped BigOperators

private noncomputable instance : Fintype FTM.CommutativeMonoids.Two := by
  classical
  exact ⟨{.a, .b}, by intro x; cases x <;> simp⟩

/-- Weighted cancellation on the native generated two-spin. -/
theorem native_pair_difference (c A B : ℂ) :
    c * A + -(c * B) = c * (A - B) := by
  let amplitude : FTM.CommutativeMonoids.Two → ℂ := fun x => match x with
    | .a => A | .b => B
  let phase : FTM.CommutativeMonoids.Two → ℂ := fun x => match x with
    | .a => c | .b => -c
  have rotates : ∀ x : FTM.CommutativeMonoids.Two, phase (FTM.CommutativeMonoids.p.spin.forward x) = -1 * phase x := by
    intro x
    cases x with
    | a => change -c = -1 * c; ring
    | b => change c = -1 * -c; ring
  have h := FTM.WeightedSpin.difference (α := FTM.CommutativeMonoids.Two) FTM.CommutativeMonoids.p.spin
    amplitude phase (-1) rotates
  have points : (Finset.univ : Finset FTM.CommutativeMonoids.Two) = {.a, .b} := rfl
  have back_a : FTM.CommutativeMonoids.p.spin.backward FTM.CommutativeMonoids.Two.a =
      FTM.CommutativeMonoids.Two.b := rfl
  have back_b : FTM.CommutativeMonoids.p.spin.backward FTM.CommutativeMonoids.Two.b =
      FTM.CommutativeMonoids.Two.a := rfl
  simp [points, amplitude, phase, back_a, back_b] at h
  linear_combination h / 2

/-- The actual Möbius/plain convolution coefficient at product frequency `H`.
Profiles may include scale normalizations and norm twists. -/
noncomputable def mixedCoefficient (H : ℕ) (W V : ℕ → ℂ) : ℂ :=
  ∑ d ∈ H.divisors, (moebius d : ℂ) * W d * V (H / d)

/-- When the exact prime exponent is six, only two Möbius layers are nonzero.
The formula keeps the complete cutoff difference rather than discarding it. -/
theorem sixth_prime_toggle {p b : ℕ} (hp : p.Prime) (hpb : p.Coprime b)
    (f : ℕ → ℂ) :
    (∑ d ∈ (p ^ 6 * b).divisors, (moebius d : ℂ) * f d) =
      ∑ d ∈ b.divisors, (moebius d : ℂ) * (f d - f (p * d)) := by
  classical
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image]
  rotate_left
  · exact (hpb.pow_left 6).mul_injOn_divisors
  rw [Finset.sum_product]

  have hmul (j : ℕ) (d : ℕ) (hd : d ∈ b.divisors) :
      moebius (p ^ j * d) = moebius (p ^ j) * moebius d :=
    isMultiplicative_moebius.map_mul_of_coprime
      ((hpb.pow_left j).coprime_dvd_right (Nat.dvd_of_mem_divisors hd))
  simp_rw [Nat.sum_divisors_prime_pow hp]
  have hsum (j : ℕ) :
      (∑ d ∈ b.divisors, (moebius (p ^ j * d) : ℂ) * f (p ^ j * d)) =
        (moebius (p ^ j) : ℂ) * ∑ d ∈ b.divisors, (moebius d : ℂ) * f (p ^ j * d) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    rw [hmul j d hd, Int.cast_mul]
    ring
  simp_rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [moebius_apply_prime_pow, hp, moebius_apply_prime hp]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => native_pair_difference (moebius d) (f d) (f (p * d))

/-- The resonant sixth-power coefficient is precisely a weighted spin boundary. -/
theorem mixed_sixth_prime_toggle {p b : ℕ} (hp : p.Prime) (hpb : p.Coprime b)
    (W V : ℕ → ℂ) :
    mixedCoefficient (p ^ 6 * b) W V =
      ∑ d ∈ b.divisors, (moebius d : ℂ) *
        (W d * V ((p ^ 6 * b) / d) -
          W (p * d) * V ((p ^ 6 * b) / (p * d))) := by
  simpa [mixedCoefficient, mul_assoc] using
    sixth_prime_toggle hp hpb (fun d => W d * V ((p ^ 6 * b) / d))

/-- Nonzero inverse coefficients on a sixth-power fiber divide its sixth root. -/
theorem nonzero_divisor_of_sixth_root {d a : ℕ}
    (hd : d ∣ a ^ 6) (hμ : moebius d ≠ 0) : d ∣ a :=
  (moebius_ne_zero_iff_squarefree.mp hμ).dvd_pow_iff_dvd (by decide) |>.mp hd

/-- If the inverse window lies above the sixth root, the entire resonant fiber vanishes. -/
theorem mixed_sixth_zero_of_support (a : ℕ) (W V : ℕ → ℂ)
    (hW : ∀ d, d ≤ a → W d = 0) : mixedCoefficient (a ^ 6) W V = 0 := by
  unfold mixedCoefficient
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hμ : moebius d = 0
  · simp [hμ]
  · have ha : 0 < a := by
      have := Nat.pos_of_mem_divisors hd
      have hn := (Nat.mem_divisors.mp hd).2
      exact Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
    have hda := nonzero_divisor_of_sixth_root (Nat.dvd_of_mem_divisors hd) hμ
    rw [hW d (Nat.le_of_dvd ha hda)]
    simp

/-- A nonzero Möbius divisor inside a sixth-power product forces the scale inequality. -/
theorem sixth_fiber_window {a d R S C : ℕ} (hd : d ∣ a ^ 6)
    (hμ : moebius d ≠ 0) (ha : 0 < a) (hR : R ≤ d)
    (hprod : a ^ 6 ≤ C * R * S) : R ^ 5 ≤ C * S := by
  have hda : d ≤ a := Nat.le_of_dvd ha (nonzero_divisor_of_sixth_root hd hμ)
  have hRa : R ≤ a := hR.trans hda
  by_cases hzero : R = 0
  · simp [hzero]
  · have hpos : 0 < R := Nat.pos_of_ne_zero hzero
    have hp : R ^ 6 ≤ a ^ 6 := Nat.pow_le_pow_left hRa 6
    have hm : R * R ^ 5 ≤ R * (C * S) := by
      calc
        R * R ^ 5 = R ^ 6 := (pow_succ' R 5).symm
        _ ≤ C * R * S := hp.trans hprod
        _ = R * (C * S) := by ring
    exact Nat.le_of_mul_le_mul_left hm hpos

/-- Entire pure sixth-power fibers disappear when the inverse window is long enough. -/
theorem mixed_sixth_zero_of_product_window (a R S C : ℕ) (W V : ℕ → ℂ)
    (hW : ∀ d, W d ≠ 0 → R ≤ d) (hprod : a ^ 6 ≤ C * R * S)
    (hsep : C * S < R ^ 5) : mixedCoefficient (a ^ 6) W V = 0 := by
  unfold mixedCoefficient
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hμ : moebius d = 0
  · simp [hμ]
  by_cases hw : W d = 0
  · simp [hw]
  have hn := (Nat.mem_divisors.mp hd).2
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => hn (by simp [h]))
  exact False.elim ((Nat.not_le_of_gt hsep)
    (sixth_fiber_window (Nat.dvd_of_mem_divisors hd) hμ ha (hW d hw) hprod))

/-- Both factors use the same multiplicative character, including any multiplicative zero mask.
Consequently redistributing a prime between them does not alter the product phase. -/
theorem mixed_character_factor (H : ℕ) (ψ : ℕ →* ℂ) (W V : ℕ → ℂ) :
    (∑ d ∈ H.divisors, (moebius d : ℂ) * ψ d * ψ (H / d) * W d * V (H / d)) =
      ψ H * mixedCoefficient H W V := by
  unfold mixedCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hψ : ψ d * ψ (H / d) = ψ H := by
    rw [← map_mul, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  calc
    (moebius d : ℂ) * ψ d * ψ (H / d) * W d * V (H / d) =
        (ψ d * ψ (H / d)) * ((moebius d : ℂ) * W d * V (H / d)) := by ring
    _ = _ := by rw [hψ]

#print axioms sixth_fiber_window
#print axioms mixed_sixth_zero_of_product_window
#print axioms mixed_character_factor
#print axioms native_pair_difference
#print axioms nonzero_divisor_of_sixth_root
#print axioms mixed_sixth_zero_of_support
#print axioms sixth_prime_toggle
#print axioms mixed_sixth_prime_toggle

end FTM.DivisorSpin
