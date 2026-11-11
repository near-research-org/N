import FTNSpinCalculus
import PairProjection

namespace N
open Finset

private noncomputable def cosinePrimitive (c t : ℝ) : ℝ :=
  if c = 0 then t else Real.sin (c * t) / c

private theorem isIntegral_cosine (c : ℝ) :
    IsIntegral (cosinePrimitive c) (fun t => Real.cos (c * t)) := by
  by_cases hc : c = 0
  · subst hc
    have heq : cosinePrimitive 0 = (fun t : ℝ => t) := by
      funext t
      simp [cosinePrimitive]
    rw [heq]
    refine ⟨rfl, continuous_id, ?_⟩
    intro t _
    simpa only [zero_mul, Real.cos_zero] using!
      (hasDerivAt_id t).hasDerivWithinAt (s := Set.Ioi t)
  · have heq : cosinePrimitive c = (fun t : ℝ => Real.sin (c * t) / c) := by
      funext t
      simp [cosinePrimitive, hc]
    rw [heq]
    refine ⟨by simp, by fun_prop, ?_⟩
    intro t _
    have h := (((hasDerivAt_id t).const_mul c).sin.div_const c).hasDerivWithinAt
      (s := Set.Ioi t)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hc] using h

private theorem isIntegral_sum {ι : Type*} (S : Finset ι)
    {F f : ι → ℝ → ℝ} (h : ∀ i ∈ S, IsIntegral (F i) (f i)) :
    IsIntegral (fun t => ∑ i ∈ S, F i t) (fun t => ∑ i ∈ S, f i t) := by
  refine ⟨?_, continuous_finsetSum S (fun i hi => (h i hi).2.1), ?_⟩
  · exact sum_eq_zero fun i hi => (h i hi).1
  · intro t ht
    exact HasDerivWithinAt.fun_sum (fun i hi => (h i hi).2.2 t ht)

private theorem integral_pair_cos (S : Finset ℕ) (sign : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    integral (fun x => ∑ p ∈ S, ∑ q ∈ S,
      Real.cos ((τ / p + sign * τ / q) * x)) t =
      ∑ p ∈ S, ∑ q ∈ S, cosinePrimitive (τ / p + sign * τ / q) t := by
  exact integral_eq (isIntegral_sum S fun p _ =>
    isIntegral_sum S fun q _ => isIntegral_cosine _) ht

/-- Multiplying the actual continuous positions adds their angular frequencies. -/
theorem spin_pair_real (p q : ℕ) (t : ℝ) :
    (spin' p t * spin' q t).re = Real.cos ((τ / p + τ / q) * t) := by
  unfold spin' ball
  rw [← Complex.exp_add]
  have heq : Complex.I * (τ : ℂ) * t / p + Complex.I * (τ : ℂ) * t / q =
      (((τ / p + τ / q) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

private theorem births_three : births 3 = {2, 3} := by
  rw [births_eq_bornBy]
  decide

private theorem cosinePrimitive_at_three (c : ℝ) (k : ℤ) (hc : c ≠ 0)
    (h : c * 3 = k * Real.pi) : cosinePrimitive c 3 = 0 := by
  simp [cosinePrimitive, hc, h, Real.sin_int_mul_pi]

/-- Test the literal unweighted common-time product of every prime spin born by 3.
Taking its real projection still does not recover the existing RH left-hand side. -/
theorem integral_literal_prime_pairs_three :
    integral (fun x => ∑ p ∈ births 3, ∑ q ∈ births 3,
      (spin' p x * spin' q x).re) 3 = 0 := by
  simp_rw [spin_pair_real]
  have hmain := integral_pair_cos (births 3) 1 (t := 3) (by norm_num)
  simp only [one_mul] at hmain
  rw [hmain, births_three]
  have hτ : 0 < τ := by unfold τ; positivity
  have h22 : cosinePrimitive (τ / 2 + τ / 2) 3 = 0 :=
    cosinePrimitive_at_three _ 6 (by positivity) (by unfold τ; push_cast; ring)
  have h23 : cosinePrimitive (τ / 2 + τ / 3) 3 = 0 :=
    cosinePrimitive_at_three _ 5 (by positivity) (by unfold τ; push_cast; ring)
  have h32 : cosinePrimitive (τ / 3 + τ / 2) 3 = 0 := by simpa [add_comm] using h23
  have h33 : cosinePrimitive (τ / 3 + τ / 3) 3 = 0 :=
    cosinePrimitive_at_three _ 4 (by positivity) (by unfold τ; push_cast; ring)
  simpa using show
    cosinePrimitive (τ / 2 + τ / 2) 3 + cosinePrimitive (τ / 2 + τ / 3) 3 +
      (cosinePrimitive (τ / 3 + τ / 2) 3 + cosinePrimitive (τ / 3 + τ / 3) 3) = 0 by
        rw [h22, h23, h32, h33]; norm_num

/-- The actual RH aggregate at the same cutoff is one. -/
theorem pairProjection_three : pairProjection 3 = 1 := by
  have h1 : spin 1 = 1 := by rw [spin_eq_moebius 1 (by omega)]; simp
  have h2 : spin 2 = -1 := by
    rw [spin_eq_moebius 2 (by omega), ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have h3 : spin 3 = -1 := by
    rw [spin_eq_moebius 3 (by omega), ArithmeticFunction.moebius_apply_prime Nat.prime_three]
  have hs : Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  norm_num [pairProjection_eq, walk, hs, h1, h2, h3]

/-- Therefore that specific literal translation is false, not an unproved bridge. -/
theorem literal_prime_pairs_ne_gap :
    integral (fun x => ∑ p ∈ births 3, ∑ q ∈ births 3,
      (spin' p x * spin' q x).re) 3 ≠ pairProjection 3 := by
  rw [integral_literal_prime_pairs_three, pairProjection_three]
  norm_num

/-- Projecting one continuous position onto another subtracts frequencies. -/
theorem spin_pair_projection (p q : ℕ) (t : ℝ) :
    (spin' p t * (starRingEnd ℂ) (spin' q t)).re =
      Real.cos ((τ / p - τ / q) * t) := by
  unfold spin' ball
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have heq : Complex.I * (τ : ℂ) * t / p +
      (starRingEnd ℂ) (Complex.I * (τ : ℂ) * t / q) =
      (((τ / p - τ / q) * t : ℝ) : ℂ) * Complex.I := by
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
    push_cast
    ring
  rw [heq, Complex.exp_ofReal_mul_I_re]

/-- Even the continuous-time projection integral over those actual prime spins
is not the existing RH aggregate: at the same cutoff it equals six. -/
theorem integral_projected_prime_pairs_three :
    integral (fun x => ∑ p ∈ births 3, ∑ q ∈ births 3,
      (spin' p x * (starRingEnd ℂ) (spin' q x)).re) 3 = 6 := by
  simp_rw [spin_pair_projection]
  have hmain := integral_pair_cos (births 3) (-1) (t := 3) (by norm_num)
  simp only [neg_one_mul, neg_div, ← sub_eq_add_neg] at hmain
  rw [hmain, births_three]
  have hτ : 0 < τ := by unfold τ; positivity
  have h23 : cosinePrimitive (τ / 2 - τ / 3) 3 = 0 :=
    cosinePrimitive_at_three _ 1 (by intro h; linarith)
      (by unfold τ; push_cast; ring)
  have h32 : cosinePrimitive (τ / 3 - τ / 2) 3 = 0 :=
    cosinePrimitive_at_three _ (-1) (by intro h; linarith)
      (by unfold τ; push_cast; ring)
  have h0 : cosinePrimitive 0 3 = 3 := by simp [cosinePrimitive]
  simpa using show
    cosinePrimitive (τ / 2 - τ / 2) 3 + cosinePrimitive (τ / 2 - τ / 3) 3 +
      (cosinePrimitive (τ / 3 - τ / 2) 3 + cosinePrimitive (τ / 3 - τ / 3) 3) = 6 by
        rw [h23, h32]; norm_num [h0]

theorem projected_prime_pairs_ne_gap :
    integral (fun x => ∑ p ∈ births 3, ∑ q ∈ births 3,
      (spin' p x * (starRingEnd ℂ) (spin' q x)).re) 3 ≠ pairProjection 3 := by
  rw [integral_projected_prime_pairs_three, pairProjection_three]
  norm_num

end N
#print axioms N.literal_prime_pairs_ne_gap

#print axioms N.projected_prime_pairs_ne_gap
