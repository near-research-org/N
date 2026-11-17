import RHCore
import PrimeNumberTheoremAnd.Erdos970.Consequences

/-!
# Rung `q = 2` of the FTN spin-horizon ladder (Prime Number Theorem strength)

For the prime base `q = 2` the decay exponent is `σ_2 = 1/2 + 1/2 = 1`, and
`FTNDynamics.J_two_eq_harmonic_spin_sub_boundary` (kernel-checked in `RHCore`) gives, for
every horizon `U ≥ 0`,

    J 2 U = ∑ n ∈ Icc 1 ⌊e^U⌋, spin(n) / n  -  f U * (ε↓(U·τ)).grown,

which in classical notation is `∑_{n ≤ e^U} μ(n)/n - M(⌊e^U⌋) e^{-U}`.
Both terms tend to `0` by the Prime Number Theorem in its Möbius forms:

* `Erdos970.mu_pnt_alt` : `∑_{n < ⌊x⌋} μ(n)/n = o(1)`, used for the harmonic spin sum
  (`QTwo.tendsto_harmonic_spin_sum`);
* `Erdos970.M_isLittleO` : `∑_{n ≤ ⌊x⌋} μ(n) = o(x)`, used for the boundary term
  (`QTwo.tendsto_boundary`).

Hence `J 2 U → 0` (`J_two_tendsto_zero`), which is the limit forced by `J_two_limit_eq_zero`,
so the goal of `rh_of_ftn_spin_horizon_convergence` holds at `q = 2` (`ftn_target_at_two`).

Index bookkeeping. `Erdos970.mu_pnt_alt` sums over `Finset.range ⌊x⌋₊` (`n < ⌊x⌋`) while the
FTN sum runs over `Finset.Icc 1 ⌊e^U⌋₊`. The PNT statement is evaluated at `x = e^U + 1`, where
`⌊e^U + 1⌋₊ = ⌊e^U⌋₊ + 1`, so that `range ⌊x⌋₊ = {0, …, ⌊e^U⌋}`, and the `n = 0` term is
`μ(0) / 0 = 0`. `Erdos970.M` already sums over `n ≤ ⌊x⌋` and `μ(0) = 0`.

Scope. This closes the single instance `q = 2` and nothing else. Every instance `q ≥ 3`
stays unproved here; `QTwo.ftn_target_of_three_le` only records that those instances are all
that remains. Inputs: `RHCore` (hence `FTN`), Mathlib, and nine modules
`PrimeNumberTheoremAnd.Erdos970.*`. No module of the `OAI` library is in the import closure;
the guard below makes compilation fail otherwise.
-/

open FTN Filter Topology MeasureTheory Set
open scoped FTN.Syntax

/- Import-closure guard: compilation of this file fails if any `OAI` module is in its
transitive import closure, so no declaration below can depend on the `OAI` library. -/
open Lean Elab Command in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  if mods.any (fun n => n.getRoot == `OAI) then
    throwError "import closure contains an OAI module"
  logInfo m!"import closure: {mods.size} modules, none from the OAI library"

namespace QTwo

/-- A sum over `range (N + 1)` of a function vanishing at `0` is its sum over `Icc 1 N`. -/
lemma sum_range_succ_eq_sum_Icc_one (g : ℕ → ℝ) (hg : g 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  induction N with
  | zero => simp [hg]
  | succ k ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

/-- A sum over `Iic N` of a function vanishing at `0` is its sum over `Icc 1 N`. -/
lemma sum_Iic_eq_sum_Icc_one (g : ℕ → ℝ) (hg : g 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Iic N, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  symm
  refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
  · exact Finset.mem_Iic.mpr (Finset.mem_Icc.mp hn).2
  · have hnN : n ≤ N := Finset.mem_Iic.mp hn
    have h0 : n = 0 := by
      by_contra h
      exact hn' (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h, hnN⟩)
    rw [h0, hg]

/-- PNT (`Erdos970.mu_pnt_alt`): the harmonic spin sum `∑_{1 ≤ n ≤ ⌊e^U⌋} spin(n) / n`
settles to `0` along the grown clock. The PNT statement, which sums over `n < ⌊x⌋`, is used
at `x = e^U + 1`, so the term `n = ⌊e^U⌋` is included. -/
theorem tendsto_harmonic_spin_sum :
    Tendsto (fun U : ℝ => ∑ n ∈ Finset.Icc 1 ⌊(ε↑(U·τ)).grown⌋₊, (N.spin n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => ∑ n ∈ Finset.range ⌊x⌋₊,
      ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Erdos970.mu_pnt_alt
  have h2 : Tendsto (fun U : ℝ => Real.exp U + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ Real.tendsto_exp_atTop
  have h3 := h1.comp h2
  refine h3.congr fun U => ?_
  simp only [Function.comp_apply]
  rw [Nat.floor_add_one (Real.exp_nonneg U), FTN.epsilon_grown,
    sum_range_succ_eq_sum_Icc_one _ (by simp)]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [N.spin_eq_moebius n (Finset.mem_Icc.mp hn).1]

/-- PNT (`Erdos970.M_isLittleO`): the horizon boundary term `f U * (ε↓(U·τ)).grown`, i.e.
`M(⌊e^U⌋) e^{-U}`, settles to `0`. -/
theorem tendsto_boundary :
    Tendsto (fun U : ℝ => f U * (ε↓(U·τ)).grown) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Erdos970.M x / id x) atTop (𝓝 0) :=
    Erdos970.M_isLittleO.tendsto_div_nhds_zero
  have h3 := h1.comp Real.tendsto_exp_atTop
  refine h3.congr fun U => ?_
  simp only [Function.comp_apply, id]
  rw [RHBridgeProof.f_eq_walk_exp, FTN.epsilon_down_grown, N.walk_eq_moebius, Int.cast_sum,
    div_eq_mul_inv]
  congr 1
  unfold Erdos970.M
  exact sum_Iic_eq_sum_Icc_one (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℝ)) (by simp) _

end QTwo

/-- **Rung `q = 2` (PNT strength):** the FTN spin-horizon accumulation at the prime base `2`
settles to `0`. -/
theorem J_two_tendsto_zero : Tendsto (J (⟨2, by decide⟩ : FTN.PrimeBase)) atTop (𝓝 0) := by
  have h := QTwo.tendsto_harmonic_spin_sum.sub QTwo.tendsto_boundary
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
  exact (FTNDynamics.J_two_eq_harmonic_spin_sub_boundary hU).symm

/-- **The open goal at the prime base `q = 2`**, in the exact FTN form of the hypothesis of
`rh_of_ftn_spin_horizon_convergence`. -/
theorem ftn_target_at_two : ∃ y₁ y₂ : FTN.ForwardAmount, Tendsto (J (⟨2, by decide⟩ : FTN.PrimeBase)) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount)) := by
  obtain ⟨y₁, y₂, hy⟩ := exists_forward_spin_amount 0
  exact ⟨y₁, y₂, by rw [hy]; exact J_two_tendsto_zero⟩

namespace QTwo

/-- Shape check: `ftn_target_at_two` is literally the instance `q = ⟨2, _⟩` of the
hypothesis of `rh_of_ftn_spin_horizon_convergence`. -/
example : (fun q : FTN.PrimeBase => ∃ y₁ y₂ : FTN.ForwardAmount,
    Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount))) ⟨2, by decide⟩ :=
  ftn_target_at_two

/-- The open goal for any prime base whose value is `2`. -/
theorem ftn_target_of_val_eq_two (q : FTN.PrimeBase) (hq : q.val = 2) :
    ∃ y₁ y₂ : FTN.ForwardAmount,
      Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount)) := by
  have hq' : q = (⟨2, by decide⟩ : FTN.PrimeBase) := Subtype.ext hq
  rw [hq']
  exact ftn_target_at_two

/-- With rung `q = 2` closed, the full open goal follows from its instances at the primes
`q ≥ 3`. The hypothesis `h` is exactly what remains unproved. -/
theorem ftn_target_of_three_le
    (h : ∀ q : FTN.PrimeBase, 3 ≤ q.val → ∃ y₁ y₂ : FTN.ForwardAmount,
      Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount))) :
    ∀ q : FTN.PrimeBase, ∃ y₁ y₂ : FTN.ForwardAmount,
      Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount)) := by
  intro q
  by_cases hq : q.val = 2
  · exact ftn_target_of_val_eq_two q hq
  · have h2 : 2 ≤ q.val := q.property.two_le
    exact h q (by omega)

/-- Classical reading of the rung: `∫_0^U M(⌊e^u⌋) e^{-u} du → 0` as `U → ∞`, where
`M(N) = ∑_{1 ≤ n ≤ N} μ(n)`; after `x = e^u` this is `∫_1^X M(⌊x⌋) x^{-2} dx → 0`. -/
theorem tendsto_integral_mertens_exp :
    Tendsto (fun U : ℝ => ∫ u in (0 : ℝ)..U,
        ((∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, ArithmeticFunction.moebius n : ℤ) : ℝ) *
          Real.exp (-u)) atTop (𝓝 0) := by
  refine J_two_tendsto_zero.congr fun U => ?_
  unfold J
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hσ2 : RHBridgeProof.σ_q (⟨2, by decide⟩ : FTN.PrimeBase) = 1 := by
    unfold RHBridgeProof.σ_q
    norm_num
  have hdecay := RHBridgeProof.decay_grown_eq_exp (⟨2, by decide⟩ : FTN.PrimeBase) u
  rw [hσ2, neg_one_mul] at hdecay
  have hf : f u =
      ((∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊, ArithmeticFunction.moebius n : ℤ) : ℝ) := by
    rw [RHBridgeProof.f_eq_walk_exp, N.walk_eq_moebius]
  exact congrArg₂ (· * ·) hf hdecay

end QTwo

#print axioms QTwo.tendsto_harmonic_spin_sum
#print axioms QTwo.tendsto_boundary
#print axioms QTwo.ftn_target_of_val_eq_two
#print axioms QTwo.ftn_target_of_three_le
#print axioms QTwo.tendsto_integral_mertens_exp
#print axioms J_two_tendsto_zero
#print axioms ftn_target_at_two
