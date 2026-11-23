-- research/rh-search: the bridge `G → RiemannHypothesis` only needs the open target
-- along an unbounded family of primes. Depends on `RHCore` only (FTN + Mathlib).
import RHCore

/-!
# `RiemannHypothesis` from convergence of `J q` along an unbounded family of primes

`rh_of_ftn_spin_horizon_convergence` (in `RHCore`) derives `RiemannHypothesis` from the
open target G: for *every* prime base `q`, the spin-horizon integral `J q U` converges as
`U → ∞`. Its proof uses G at a single prime `q ≥ max 3 (⌊1 / (Re s - 1/2)⌋₊ + 1)` for each
candidate zero `s`, and takes that prime from `Nat.exists_infinite_primes`. Here the prime
is supplied by the hypothesis instead, so convergence of `J q` for arbitrarily large
primes `q` is enough.

## Headline results

* `rh_of_frequently_convergent` : if for every `Q : ℕ` there is a prime base `q` with
  `Q ≤ q` such that `J q` converges at `atTop`, then `RiemannHypothesis`.
* `rh_of_convergent_on_unbounded_set` : if `J q` converges for every `q` in a set `S` of
  prime bases that contains arbitrarily large primes, then `RiemannHypothesis`.

## Further forms of the same statement (namespace `RHFrequently`)

* `RHFrequently.rh_of_convergent_on_infinite_set` : any infinite set of prime bases.
* `RHFrequently.rh_of_frequently_atTop` : `∃ᶠ q in atTop` over prime bases.
* `RHFrequently.rh_of_spin_horizon_convergence_on_unbounded_set` : the target in its
  original shape (limit written as an FTN spin amount), restricted to an unbounded set.

## Scope

These are reductions of the hypothesis of the bridge. Nothing here proves convergence of
`J q` for any prime base `q`, and no rung of the ladder is closed: each single instance
`q ≥ 3` of the hypothesis already gives `riemannZeta s ≠ 0` on `Re s > 1/2 + 1/q`
(`RHBridgeProof.zeta_ne_zero_of_prime_bound`).
-/

open FTN Filter Topology MeasureTheory Set
open scoped FTN.Syntax

namespace RHFrequently

/-- If the prime base `q` exceeds `1 / (Re s - 1/2)`, then `σ_q q = 1/2 + 1/q < Re s`. -/
lemma sigma_q_lt_re_of_inv_lt {s : ℂ} (hs : 1 / 2 < s.re) {q : FTN.PrimeBase}
    (hq : 1 / (s.re - 1 / 2) < (q.val : ℝ)) : RHBridgeProof.σ_q q < s.re := by
  have hδ : 0 < s.re - 1 / 2 := sub_pos.mpr hs
  unfold RHBridgeProof.σ_q
  have hinv : 1 / (q.val : ℝ) < s.re - 1 / 2 :=
    (div_lt_iff₀ (FTN.PrimeBase.cast_pos q)).mpr
      ((div_lt_iff₀ hδ).mp hq |>.trans_eq (mul_comm _ _))
  linarith

/-- One convergent rung `q ≥ 3` with `1 / (Re s - 1/2) < q` excludes a zero at `s ≠ 1`. -/
lemma zeta_ne_zero_of_convergent_rung {q : FTN.PrimeBase} (hq3 : 3 ≤ q.val) {L : ℝ}
    (hJ : Tendsto (J q) atTop (𝓝 L)) {s : ℂ} (hs : 1 / 2 < s.re)
    (hq : 1 / (s.re - 1 / 2) < (q.val : ℝ)) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 :=
  RHBridgeProof.zeta_ne_zero_of_prime_bound hq3 hJ (sigma_q_lt_re_of_inv_lt hs hq) hs1

/-- A set of prime bases contains arbitrarily large primes iff it is infinite. -/
lemma unbounded_iff_infinite (S : Set FTN.PrimeBase) :
    (∀ Q : ℕ, ∃ q ∈ S, Q ≤ q.val) ↔ S.Infinite := by
  constructor
  · intro hS hfin
    obtain ⟨B, hB⟩ := (hfin.image Subtype.val).bddAbove
    obtain ⟨q, hqS, hq⟩ := hS (B + 1)
    have hle : q.val ≤ B := hB ⟨q, hqS, rfl⟩
    omega
  · intro hS Q
    obtain ⟨m, ⟨q, hqS, rfl⟩, hm⟩ := (hS.image Subtype.val_injective.injOn).exists_gt Q
    exact ⟨q, hqS, hm.le⟩

/-- `∃ᶠ q in atTop` over prime bases means "for arbitrarily large primes". -/
lemma frequently_atTop_iff (P : FTN.PrimeBase → Prop) :
    (∃ᶠ q in atTop, P q) ↔ ∀ Q : ℕ, ∃ q : FTN.PrimeBase, Q ≤ q.val ∧ P q := by
  have : Nonempty FTN.PrimeBase := ⟨⟨2, Nat.prime_two⟩⟩
  rw [Filter.frequently_atTop]
  constructor
  · intro h Q
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes Q
    obtain ⟨q, hq_ge, hq⟩ := h ⟨p, hp⟩
    exact ⟨q, le_trans hp_ge (Subtype.coe_le_coe.mpr hq_ge), hq⟩
  · intro h a
    obtain ⟨q, hq_ge, hq⟩ := h a.val
    exact ⟨q, Subtype.coe_le_coe.mp hq_ge, hq⟩

end RHFrequently

/-! ### Headline theorems -/

/-- **RH from convergence at arbitrarily large primes.** If for every `Q : ℕ` there is a
prime base `q` with `Q ≤ q` whose spin-horizon integral `J q U` converges as `U → ∞`,
then `RiemannHypothesis`. Same argument as `rh_of_ftn_spin_horizon_convergence`, with the
prime supplied by `h` at `Q = max 3 (⌊1 / (Re s - 1/2)⌋₊ + 1)`. -/
theorem rh_of_frequently_convergent (h : ∀ Q : ℕ, ∃ q : FTN.PrimeBase, Q ≤ q.val ∧ ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L)) : RiemannHypothesis := by
  apply RHBridgeProof.riemannHypothesis_of_no_zeros_right
  intro s hs hs1
  obtain ⟨q, hq_ge, L, hJ⟩ := h (max 3 (⌊1 / (s.re - 1 / 2)⌋₊ + 1))
  have hq3 : 3 ≤ q.val := le_trans (le_max_left 3 _) hq_ge
  have hq_gt : 1 / (s.re - 1 / 2) < (q.val : ℝ) := by
    have h1 : 1 / (s.re - 1 / 2) < (⌊1 / (s.re - 1 / 2)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have h2 : ⌊1 / (s.re - 1 / 2)⌋₊ + 1 ≤ q.val := le_trans (le_max_right 3 _) hq_ge
    exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
  exact RHFrequently.zeta_ne_zero_of_convergent_rung hq3 hJ hs hq_gt hs1

/-- **The open target only matters along any unbounded set of primes.** If `S` is a set
of prime bases containing arbitrarily large primes and `J q` converges for every
`q ∈ S`, then `RiemannHypothesis`. -/
theorem rh_of_convergent_on_unbounded_set (S : Set FTN.PrimeBase) (hS : ∀ Q : ℕ, ∃ q ∈ S, Q ≤ q.val) (h : ∀ q ∈ S, ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L)) : RiemannHypothesis := by
  apply rh_of_frequently_convergent
  intro Q
  obtain ⟨q, hqS, hQ⟩ := hS Q
  exact ⟨q, hQ, h q hqS⟩

/-! ### Further forms -/

namespace RHFrequently

/-- Convergence of `J q` on any infinite set of prime bases gives `RiemannHypothesis`. -/
theorem rh_of_convergent_on_infinite_set (S : Set FTN.PrimeBase) (hS : S.Infinite)
    (h : ∀ q ∈ S, ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L)) : RiemannHypothesis :=
  rh_of_convergent_on_unbounded_set S ((unbounded_iff_infinite S).mpr hS) h

/-- `Filter.Frequently` form: `J q` converges frequently along `atTop` on prime bases. -/
theorem rh_of_frequently_atTop
    (h : ∃ᶠ q : FTN.PrimeBase in atTop, ∃ L : ℝ, Tendsto (J q) atTop (𝓝 L)) :
    RiemannHypothesis :=
  rh_of_frequently_convergent ((frequently_atTop_iff _).mp h)

/-- The open target in its original shape (limit written as the `.epsilonAmount` of an
FTN spin pair), required only on a set of prime bases containing arbitrarily large
primes. -/
theorem rh_of_spin_horizon_convergence_on_unbounded_set (S : Set FTN.PrimeBase)
    (hS : ∀ Q : ℕ, ∃ q ∈ S, Q ≤ q.val)
    (h : ∀ q ∈ S, ∃ y₁ y₂ : FTN.ForwardAmount,
      Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount))) :
    RiemannHypothesis := by
  refine rh_of_convergent_on_unbounded_set S hS fun q hq => ?_
  obtain ⟨y₁, y₂, hJ⟩ := h q hq
  exact ⟨_, hJ⟩

/-- Consistency check: the original bridge hypothesis (all prime bases) is the special
case `S = Set.univ`, unbounded by Euclid's theorem. -/
example (h : ∀ q : FTN.PrimeBase, ∃ y₁ y₂ : FTN.ForwardAmount,
      Tendsto (J q) atTop (𝓝 (((ε↑(y₁·τ)) (ε↓(y₂·τ))).epsilonAmount))) :
    RiemannHypothesis :=
  rh_of_spin_horizon_convergence_on_unbounded_set Set.univ
    (fun Q => by
      obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes Q
      exact ⟨⟨p, hp⟩, Set.mem_univ _, hp_ge⟩)
    (fun q _ => h q)

end RHFrequently

#print axioms RHFrequently.rh_of_convergent_on_infinite_set
#print axioms RHFrequently.rh_of_frequently_atTop
#print axioms RHFrequently.rh_of_spin_horizon_convergence_on_unbounded_set
#print axioms rh_of_frequently_convergent
#print axioms rh_of_convergent_on_unbounded_set
