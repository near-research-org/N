import FTN
import RHBridge

namespace Benchmarks

/-- Cancellation of the force actually computed by FTN, at every scale. -/
def SpinBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
    ‖((N.tickForce n : ℤ) : ℂ)‖ ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

/-- This bridge is proved without assuming the benchmark or a new law of N. -/
theorem rh_of_spin_bound (h : SpinBound) : RiemannHypothesis := by
  apply LowerLeg.riemannHypothesis_of_no_zeros_right
  intro s hs hs1
  apply LowerLeg.zeta_ne_zero_of_half_lt ?_ hs hs1
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun n => ?_⟩
  simpa only [N.tickForce_eq_walk, N.walk_eq_moebius, Int.cast_sum] using hC n

/-- The usual Dirichlet GRH, including all nonzero moduli and all characters.
Only zeros in the open critical strip are claimed to lie on the critical line. -/
def GeneralizedRiemannHypothesis : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- Reading the same FTN spin through a character; this is not a new rule. -/
noncomputable def twistedSpin {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 n, ((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)

theorem twistedSpin_eq_moebius {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    twistedSpin χ n =
      ∑ k ∈ Finset.Icc 1 n, ((ArithmeticFunction.moebius k : ℤ) : ℂ) * χ (k : ZMod q) := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [N.tickSpin_eq_spin, N.spin_eq_moebius k (Finset.mem_Icc.mp hk).1]

/-- Formal `GRH → RH` spine: full Dirichlet GRH specializes at `q = 1` to `RiemannHypothesis`. -/
theorem rh_of_generalized_riemann_hypothesis (h : GeneralizedRiemannHypothesis) :
    RiemannHypothesis := by
  apply LowerLeg.riemannHypothesis_of_no_zeros_right
  intro s hs hs1 hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have hc := h 1 (1 : DirichletCharacter ℂ 1) s (by linarith) (lt_of_not_ge h1)
      (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)
    linarith

/-- Equivalence between the `q = 1` slice of Dirichlet GRH and `RiemannHypothesis`. -/
theorem modulus_one_iff_riemann_hypothesis :
    (∀ s : ℂ, 0 < s.re → s.re < 1 →
      (1 : DirichletCharacter ℂ 1).LFunction s = 0 → s.re = 1 / 2) ↔
      RiemannHypothesis := by
  constructor
  · intro h
    apply LowerLeg.riemannHypothesis_of_no_zeros_right
    intro s hs hs1 hz
    by_cases h1 : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h1 hz
    · have hc := h s (by linarith) (lt_of_not_ge h1)
        (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)
      linarith
  · intro h s hs0 hs1 hz
    apply h s (by simpa only [DirichletCharacter.LFunction_modOne_eq] using hz)
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    · intro he
      have hre := congrArg Complex.re he
      simp only [Complex.one_re] at hre
      linarith

/-- General twisted weight factorization over truncated divisors:
setting `w k = v k * χ k` factors `χ n` outside the divisor sum for every character `χ`. -/
theorem twisted_weight_divisor_factorization {q : ℕ} (χ : DirichletCharacter ℂ q)
    (v : ℕ → ℂ) (K n : ℕ) :
    ∑ k ∈ n.divisors.filter (· ≤ K), (v k * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q) =
      χ (n : ZMod q) * ∑ k ∈ n.divisors.filter (· ≤ K), v k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdvd : k ∣ n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1
  have hmul : χ (k : ZMod q) * χ ((n / k : ℕ) : ZMod q) = χ (n : ZMod q) := by
    rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  calc (v k * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q)
      = v k * (χ (k : ZMod q) * χ ((n / k : ℕ) : ZMod q)) := by ring
    _ = v k * χ (n : ZMod q) := by rw [hmul]
    _ = χ (n : ZMod q) * v k := by ring

/-- Real-weight specialization of `twisted_weight_divisor_factorization`. -/
theorem twisted_real_weight_divisor_factorization {q : ℕ} (χ : DirichletCharacter ℂ q)
    (v : ℕ → ℝ) (K n : ℕ) :
    ∑ k ∈ n.divisors.filter (· ≤ K), ((v k : ℂ) * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q) =
      χ (n : ZMod q) * ∑ k ∈ n.divisors.filter (· ≤ K), (v k : ℂ) :=
  twisted_weight_divisor_factorization χ (fun k => (v k : ℂ)) K n

/-- Full-divisor twisted weight factorization for arbitrary `v : ℕ → ℂ`. -/
theorem twisted_divisor_factorization_full {q : ℕ} (χ : DirichletCharacter ℂ q)
    (v : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ n.divisors, (v k * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q) =
      χ (n : ZMod q) * ∑ k ∈ n.divisors, v k := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hdvd : k ∣ n := Nat.dvd_of_mem_divisors hk
  have hmul : χ (k : ZMod q) * χ ((n / k : ℕ) : ZMod q) = χ (n : ZMod q) := by
    rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  calc (v k * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q)
      = v k * (χ (k : ZMod q) * χ ((n / k : ℕ) : ZMod q)) := by ring
    _ = v k * χ (n : ZMod q) := by rw [hmul]
    _ = χ (n : ZMod q) * v k := by ring

/-- Exact FTN twisted divisor balance: for every character `χ` (even imprimitive or principal)
and every `n : ℕ`, twisting `N.tickSpin` by `χ` inverts `χ` under Dirichlet convolution. -/
theorem tickSpin_twisted_divisor_balance {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ∑ k ∈ n.divisors, (((N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q) =
      if n = 1 then 1 else 0 := by
  rw [twisted_divisor_factorization_full]
  have hspin : ∑ k ∈ n.divisors, ((N.tickSpin k : ℤ) : ℂ) =
      ∑ k ∈ n.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
    rw [N.tickSpin_eq_spin, N.spin_eq_moebius k hkpos]
  rw [hspin]
  have hmoeb_int : ∑ k ∈ n.divisors, (ArithmeticFunction.moebius k : ℤ) =
      (if n = 1 then (1 : ℤ) else 0) := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using hmul
  have hmoeb : ∑ k ∈ n.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℂ) =
      if n = 1 then 1 else 0 := by
    rw [← Int.cast_sum, hmoeb_int]
    split_ifs <;> simp
  rw [hmoeb]
  split_ifs with h1
  · subst h1
    simp [map_one]
  · simp

end Benchmarks

#print axioms Benchmarks.rh_of_spin_bound
#print axioms Benchmarks.twistedSpin_eq_moebius
#print axioms Benchmarks.rh_of_generalized_riemann_hypothesis
#print axioms Benchmarks.modulus_one_iff_riemann_hypothesis
#print axioms Benchmarks.twisted_weight_divisor_factorization
#print axioms Benchmarks.twisted_real_weight_divisor_factorization
#print axioms Benchmarks.twisted_divisor_factorization_full
#print axioms Benchmarks.tickSpin_twisted_divisor_balance
