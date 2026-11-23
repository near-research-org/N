import FTNJointCycle
import ContinuousOriginKernel
import ProjectionCross

/-!
The repeated-origin part of the unchanged core rule is already expressible
using a prime spin and its epsilon-normalized integral. It does not require
an independent physical time or treating a composite index as a prime spin.
These results describe the exact eliminated cases in the existing RH reduction.
They do not identify the remaining scalar integral with bare composition.
-/

namespace N

/-- A finite selection of the shared prime coordinates, including the epsilon
clock for the empty selection. This does not posit a period for the full family. -/
theorem home_finset_lcm (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) (t : ℝ) :
    Home (S.lcm id) t ↔ Home 1 t ∧ ∀ p ∈ S, Home p t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp0 := hS p (Finset.mem_insert_self p S)
    have hs0 : ∀ q ∈ S, 0 < q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hL0 : 0 < S.lcm id := Nat.pos_of_ne_zero
      (Finset.lcm_ne_zero_iff.mpr (fun q hq => (hs0 q hq).ne'))
    rw [Finset.lcm_insert]
    change Home (Nat.lcm p (S.lcm id)) t ↔ _
    rw [home_lcm_iff hp0 hL0, ih hs0]
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

theorem squarefree_lcm_primeFactors (n : ℕ) (hn : Squarefree n) :
    n.primeFactors.lcm id = n := by
  have hpair : Set.Pairwise (↑n.primeFactors) (fun p q : ℕ => p.Coprime q) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hq).1).mpr hpq
  rw [Finset.lcm_eq_prod (f := id) hpair]
  exact Nat.prod_primeFactors_of_squarefree hn

end N

namespace FTNExpressions

/-- The index is an epsilon-normalized coefficient, not a new prime base. -/
theorem normalized_cycle_position (n : ℕ) (t : ℝ) :
    (ε ^ ((t / n) · τ)).position = N.ball n t := by
  change N.ball 1 (t / n) = N.ball n t
  unfold N.ball
  simp only [Nat.cast_one, div_one]
  congr 1
  push_cast
  ring

/-- For the squarefree indices that survive the existing RH reduction, this
epsilon cycle records exactly the simultaneous origins of the constituent
prime spins. An empty prime family is the unit epsilon clock. -/
theorem squarefree_cycle_origin (n : ℕ) (hn : Squarefree n) (t : ℝ) :
    (ε ^ ((t / n) · τ)).atOrigin ↔
      (ε ^ (t · τ)).atOrigin ∧
        ∀ p : PrimeBase, p.val ∣ n → (p ^ (t · τ)).atOrigin := by
  change (ε ^ ((t / n) · τ)).position = 1 ↔ _
  rw [normalized_cycle_position]
  change N.Home n t ↔ N.Home 1 t ∧ ∀ p : PrimeBase, p.val ∣ n → N.Home p.val t
  have hcore := N.home_finset_lcm n.primeFactors
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.pos) t
  rw [N.squarefree_lcm_primeFactors n hn] at hcore
  rw [hcore]
  constructor
  case mp =>
    rintro ⟨hε, hall⟩
    refine ⟨hε, ?_⟩
    intro p hp
    exact hall p.val (Nat.mem_primeFactors.mpr ⟨p.property, hp, hn.ne_zero⟩)
  case mpr =>
    rintro ⟨hε, hall⟩
    refine ⟨hε, ?_⟩
    intro p hp
    exact hall ⟨p, (Nat.mem_primeFactors.mp hp).1⟩ (Nat.mem_primeFactors.mp hp).2.1

theorem native_integral_prime (p : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    (p ^ (t · τ)).angularIntegral = ε ^ ((t / p.val) · τ) := by
  change (p ^ (t · τ)).angularIntegral = _
  rw [Expression.angularIntegral_eq_distance _ ht, prime_distance]

/-- The second origin check in the core follows from the existing native
integral and selecting the same prime from its normalized epsilon expression. -/
theorem integrated_prime_coordinate (p : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    ((p ^ (t · τ)).angularIntegral).atPrime p = p ^ ((t / p.val) · τ) := by
  rw [native_integral_prime p ht, epsilon_contains_prime]

/-- This is origin-meeting of two coordinates of the same physical trajectory;
the second coefficient is supplied by the normalized native integral. -/
theorem composition_with_integrated_prime (p : PrimeBase) (t : ℕ) :
    (FTNExpressions.Composition.mk (p ^ ((t : ℝ) · τ)) (((p ^ ((t : ℝ) · τ)).angularIntegral).atPrime p)) ↔
      p.val ^ 2 ∣ t := by
  rw [integrated_prime_coordinate p (Nat.cast_nonneg t)]
  change (N.Home p.val (t : ℝ) ∧ N.Home p.val ((t : ℝ) / p.val)) ↔ _
  rw [N.home_iff p.property.pos, N.home_lap_iff p.property.pos]
  exact and_iff_right_of_imp (fun h => (dvd_pow_self p.val two_ne_zero).trans h)

theorem local_zero_iff_native_second_return (p : PrimeBase) (t : ℕ) :
    N.arrow p.val t = 0 ↔
      (FTNExpressions.Composition.mk (p ^ ((t : ℝ) · τ)) (((p ^ ((t : ℝ) · τ)).angularIntegral).atPrime p)) := by
  rw [composition_with_integrated_prime, N.arrow_eq_localArrow p.property.pos]
  unfold N.localArrow
  by_cases hs : p.val ^ 2 ∣ t
  case pos => simp [hs]
  case neg =>
    by_cases hp : p.val ∣ t <;> simp [hs, hp]

theorem squarefree_iff_no_native_second_return (t : ℕ) :
    Squarefree t ↔ ∀ p : PrimeBase,
      ¬ ((FTNExpressions.Composition.mk (p ^ ((t : ℝ) · τ)) (((p ^ ((t : ℝ) · τ)).angularIntegral).atPrime p))) := by
  simp_rw [composition_with_integrated_prime]
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  case mp =>
    intro h p
    simpa only [pow_two] using h p.val p.property
  case mpr =>
    intro h p hp
    simpa only [pow_two] using h ⟨p, hp⟩

/-- Precisely the cases already removed from the RH quantity. -/
theorem spin_zero_iff_native_second_return (t : ℕ) (ht : 1 ≤ t) :
    N.spin t = 0 ↔ ∃ p : PrimeBase,
      (FTNExpressions.Composition.mk (p ^ ((t : ℝ) · τ)) (((p ^ ((t : ℝ) · τ)).angularIntegral).atPrime p)) := by
  classical
  have hm : ArithmeticFunction.moebius t = 0 ↔ ¬ Squarefree t := by
    simpa using not_congr (ArithmeticFunction.moebius_ne_zero_iff_squarefree (n := t))
  rw [N.spin_eq_moebius t ht, hm, squarefree_iff_no_native_second_return]
  simp

/-- The second-lap factor used in the continuous phase construction is
exactly the phase of the integrated prime's coordinate. -/
theorem secondLapKernel_from_native_integral (p : PrimeBase) {t : ℝ} (ht : 0 ≤ t) :
    secondLapKernel p t =
      N.phaseMean (p.val ^ 2) (((p ^ (t · τ)).angularIntegral).atPrime p).position := by
  rw [integrated_prime_coordinate p ht]
  rfl

private theorem cutoff_eq_native_two_integral (T t : ℕ) :
    T / 2 + 1 ≤ t ↔
      (((⟨2, Nat.prime_two⟩ : PrimeBase) ^ ((T : ℝ) · τ)).angularIntegral).coefficient < t := by
  rw [native_integral_prime _ (Nat.cast_nonneg T), epsilon_keeps_coefficient]
  change T / 2 + 1 ≤ t ↔ (T : ℝ) / 2 < t
  rw [Nat.add_one_le_iff, Nat.div_lt_iff_lt_mul (by decide), div_lt_iff₀ (by norm_num)]
  exact_mod_cast Iff.rfl

/-- Exact description of the already-narrowed index set in native origin and
integral terms. T is the endpoint and t is a return encountered before it. -/
theorem projectionWindow_native (T t : ℕ) :
    t ∈ N.projectionWindow T ↔
      (((⟨2, Nat.prime_two⟩ : PrimeBase) ^ ((T : ℝ) · τ)).angularIntegral).coefficient < t ∧
      (t : ℝ) ≤ ((ε ^ ((T : ℝ) · τ)).angularIntegral).coefficient ∧
      ¬ ((⟨2, Nat.prime_two⟩ : PrimeBase) ^ ((t : ℝ) · τ)).atOrigin ∧
      ∀ p : PrimeBase,
        ¬ ((FTNExpressions.Composition.mk (p ^ ((t : ℝ) · τ)) (((p ^ ((t : ℝ) · τ)).angularIntegral).atPrime p))) := by
  unfold N.projectionWindow
  rw [Finset.mem_filter, Finset.mem_Icc, cutoff_eq_native_two_integral,
    native_integral_epsilon (Nat.cast_nonneg T), epsilon_keeps_coefficient,
    prime_origin, ← squarefree_iff_no_native_second_return]
  norm_cast
  tauto

/-- Every index actually remaining in the RH reduction denotes a finite
prime-origin composition, expressed in the common epsilon base. -/
theorem projectionWindow_cycle_origin (T n : ℕ) (hn : n ∈ N.projectionWindow T) (t : ℝ) :
    (ε ^ ((t / n) · τ)).atOrigin ↔
      (ε ^ (t · τ)).atOrigin ∧
        ∀ p : PrimeBase, p.val ∣ n → (p ^ (t · τ)).atOrigin :=
  squarefree_cycle_origin n (Finset.mem_filter.mp hn).2.2 t

end FTNExpressions

#print axioms FTNExpressions.native_integral_prime
#print axioms FTNExpressions.composition_with_integrated_prime
#print axioms FTNExpressions.local_zero_iff_native_second_return
#print axioms FTNExpressions.spin_zero_iff_native_second_return
#print axioms FTNExpressions.secondLapKernel_from_native_integral
#print axioms FTNExpressions.projectionWindow_native
#print axioms N.home_finset_lcm
#print axioms FTNExpressions.squarefree_cycle_origin
#print axioms FTNExpressions.projectionWindow_cycle_origin
