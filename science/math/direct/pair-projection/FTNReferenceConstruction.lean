import FTNDistanceEquality
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Candidate comparison construction from existing turn operations.
These are reference amounts, not a change to Isomorphism or a law of motion.
No new surface symbol is introduced. The closed-form powers below occur only
in proofs that audit growth; the construction uses addition and normalization.
Connection of the whole construction to the narrowed RH condition is separate.
-/
namespace FTNNative.ReferenceConstruction
open FTNNative
open scoped FTNSurfaceSyntax

/-- Reuse the current coefficient at base 2, then normalize. This doubles
an amount; it is not the distance-preserving conversion of the original spin. -/
noncomputable def doubleAmount (e : Expression) : Expression :=
  (2^((e.epsilonAmount)·τ)).normalize

/-- Add one p-th of the current amount using the confirmed coefficient arithmetic. -/
noncomputable def extraAmount (p : PrimeBase) (e : Expression) : Expression :=
  ε^((e.epsilonAmount + e.epsilonAmount / (p.val : ℝ))·τ)

noncomputable def clock : ℕ → Expression
  | 0 => ε^τ
  | k+1 => doubleAmount (clock k)

noncomputable def allowance (p : PrimeBase) : ℕ → Expression
  | 0 => ε^τ
  | k+1 => extraAmount p (allowance p k)

noncomputable def reference (p : PrimeBase) (initial : Expression) : ℕ → Expression
  | 0 => initial.normalize
  | k+1 => doubleAmount (extraAmount p (reference p initial k))

theorem doubleAmount_value (e : Expression) :
    (doubleAmount e).epsilonAmount = 2 * e.epsilonAmount := by
  unfold doubleAmount Expression.normalize
  rw [epsilon_amount, prime_amount]
  norm_num

theorem extraAmount_value (p : PrimeBase) (e : Expression) :
    (extraAmount p e).epsilonAmount = e.epsilonAmount * (1 + 1 / (p.val : ℝ)) := by
  unfold extraAmount
  rw [epsilon_amount]
  ring

private theorem unit_amount : (ε^τ).epsilonAmount = 1 := by
  simp [Expression.epsilonAmount, ε, Base.period, HPow.hPow]

theorem clock_value (k : ℕ) : (clock k).epsilonAmount = (2 : ℝ)^k := by
  induction k with
  | zero => simpa only [clock, pow_zero] using unit_amount
  | succ k ih => rw [clock, doubleAmount_value, ih, pow_succ]; ring

theorem allowance_value (p : PrimeBase) (k : ℕ) :
    (allowance p k).epsilonAmount = (1 + 1 / (p.val : ℝ))^k := by
  induction k with
  | zero => simpa only [allowance, pow_zero] using unit_amount
  | succ k ih => rw [allowance, extraAmount_value, ih, pow_succ]

theorem reference_value (p : PrimeBase) (initial : Expression) (k : ℕ) :
    (reference p initial k).epsilonAmount =
      initial.epsilonAmount * (2 * (1 + 1 / (p.val : ℝ)))^k := by
  induction k with
  | zero =>
    simp only [reference, Expression.normalize, epsilon_amount, pow_zero, mul_one]
  | succ k ih =>
    rw [reference, doubleAmount_value, extraAmount_value, ih, pow_succ]
    ring

/-- The reference tracks clock times allowance, scaled by its initial amount. -/
theorem reference_tracks_clock_allowance (p : PrimeBase) (initial : Expression) (k : ℕ) :
    (reference p initial k).epsilonAmount = initial.epsilonAmount *
      (clock k).epsilonAmount * (allowance p k).epsilonAmount := by
  rw [reference_value, clock_value, allowance_value, mul_pow]
  ring

/-- Each prime gives a scale growing strictly faster than the doubling clock. -/
theorem factor_gt_two (p : PrimeBase) : 2 < 2 * (1 + 1 / (p.val : ℝ)) := by
  have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have h : (0 : ℝ) < 1 / p.val := one_div_pos.mpr hp
  linarith

/-- The audit exponent exists; it is not a new coefficient operation. -/
theorem factor_has_allowance (p : PrimeBase) :
    ∃ d : ℝ, 0 < d ∧ (2 : ℝ)^(1+d) = 2 * (1 + 1 / (p.val : ℝ)) := by
  have hp := factor_gt_two p
  refine ⟨Real.logb 2 (2 * (1 + 1 / (p.val : ℝ))) - 1, ?_, ?_⟩
  · have h : 1 < Real.logb 2 (2 * (1 + 1 / (p.val : ℝ))) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num : (1 : ℝ) < 2) (by linarith)).mpr
        (by simpa using hp)
    linarith
  · rw [show 1 + (Real.logb 2 (2 * (1 + 1 / (p.val : ℝ))) - 1) =
        Real.logb 2 (2 * (1 + 1 / (p.val : ℝ))) by ring]
    exact Real.rpow_logb (by norm_num) (by norm_num) (by linarith)

/-- Arbitrarily slow excess growth is available by choosing a larger prime.
This quantifies over finite prime bases; it does not form an infinite object. -/
theorem factor_below_allowance {d : ℝ} (hd : 0 < d) :
    ∃ p : PrimeBase, 2 * (1 + 1 / (p.val : ℝ)) ≤ (2 : ℝ)^(1+d) := by
  have htwo : (2 : ℝ) < (2 : ℝ)^(1+d) := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (show (1 : ℝ) < 1+d by linarith)
    simpa using h
  let gap : ℝ := ((2 : ℝ)^(1+d) - 2) / 2
  have hg : 0 < gap := by dsimp [gap]; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / gap)
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes m
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hmpr : (m : ℝ) ≤ p := by exact_mod_cast hmp
  have hlarge : 1 < (p : ℝ) * gap := by
    have hsmall := (div_lt_iff₀ hg).mp hm
    nlinarith
  have hinv : 1 / (p : ℝ) < gap := (div_lt_iff₀ hp0).mpr (by nlinarith)
  refine ⟨⟨p, hp⟩, ?_⟩
  change 2 * (1 + 1 / (p : ℝ)) ≤ (2 : ℝ)^(1+d)
  dsimp [gap] at hinv
  linarith

end FTNNative.ReferenceConstruction
#print axioms FTNNative.ReferenceConstruction.reference_tracks_clock_allowance
#print axioms FTNNative.ReferenceConstruction.factor_has_allowance
#print axioms FTNNative.ReferenceConstruction.factor_below_allowance
