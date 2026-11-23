import Statements
import ArithmeticTwistedLedger
import ArithmeticTwistedReflection

/-! Full analytic bridge from the unchanged FTN character readings to Dirichlet
GRH, together with the unified discrete energy conservation spine, quantitative
zero-exclusion / 2-zero Cauchy–Blaschke bounds, cross-modulus real progression
Parseval identity, `ℂ`-free antipodal residue symmetrization, and finite-window
Hardy–Virial / Zone-I Möbius duality. All reductions are proved unconditionally
without custom axioms. -/
namespace Benchmarks.Twisted

open Complex Filter Topology Asymptotics MeasureTheory Set

/-- It suffices to control the signed cross terms character by character.
Constants can depend on the modulus, character and positive epsilon. -/
theorem grh_of_correlation_bound
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ ε : ℝ, 0 < ε → CorrelationAt χ ε) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  apply grh_of_no_zeros_right
  intro q _ χ s hs hu
  exact no_zero_right_of_correlation_bound χ (h q χ) hs hu

/-- The same full bridge directly in terms of FTN's executable spin reading. -/
theorem grh_of_tickSpin_bound
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ n : ℕ,
        ‖∑ k ∈ Finset.Icc 1 n, ((_root_.N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)‖
          ≤ C * (n : ℝ) ^ ((1 : ℝ) / 2 + ε)) :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  apply grh_of_no_zeros_right
  intro q _ χ s hs hu
  exact no_zero_right_of_tickSpin_bound χ (h q χ) hs hu

/-! ### 1. Pure Discrete Unified Conservation Functional & Polynomial Tail Bound -/

/-- Discrete causal residual at tick `N` for character `χ`, cutoff `K`, and weights `w`. -/
noncomputable def discreteResidual {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (N : ℕ) : ℂ :=
  1 - ∑ k ∈ Finset.Icc 1 K, w k * ∑ m ∈ Finset.Icc 1 (N / k), χ (m : ZMod q)

/-- Exact divisor-sum rearrangement of `discreteResidual` via the hyperbola bijection `(k, m) ↔ (k * m, k)`. -/
theorem discreteResidual_eq_one_sub_divisor_sum {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (N : ℕ) :
    discreteResidual χ K w N =
      1 - ∑ n ∈ Finset.Icc 1 N,
        ∑ k ∈ n.divisors.filter (· ≤ K), w k * χ ((n / k : ℕ) : ZMod q) := by
  unfold discreteResidual
  congr 1
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (Finset.Icc 1 K) (fun k => Finset.Icc 1 (N / k))
      (fun p => w p.1 * χ (p.2 : ZMod q)),
    ← Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisors.filter (· ≤ K))
      (fun p => w p.2 * χ ((p.1 / p.2 : ℕ) : ZMod q))]
  refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hk1, hkK⟩, ⟨hm1, hmN⟩⟩ := hp
    have hkpos : 0 < k := by omega
    have hmpos : 0 < m := by omega
    have hkm_pos : 0 < k * m := Nat.mul_pos hkpos hmpos
    refine ⟨⟨hkm_pos, ?_⟩, ⟨dvd_mul_right k m, hkm_pos.ne'⟩, hkK⟩
    calc k * m ≤ k * (N / k) := Nat.mul_le_mul_left k hmN
      _ ≤ N := Nat.mul_div_le N k
  · rintro ⟨n, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hn1, hnN⟩, ⟨hdvd, _⟩, hkK⟩ := hp
    have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hdvd hn1
    exact ⟨⟨hkpos, hkK⟩, Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hkpos, Nat.div_le_div_right hnN⟩
  · rintro ⟨k, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    have hkpos : 0 < k := by omega
    ext <;> simp [Nat.mul_div_cancel_left m hkpos]
  · rintro ⟨n, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
    ext <;> simp [Nat.mul_div_cancel' hp.2.1.1]
  · rintro ⟨k, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    have hkpos : 0 < k := by omega
    simp [Nat.mul_div_cancel_left m hkpos]

/-- Exact vanishing of `discreteResidual` when `w k = N.tickSpin k * χ k` and `K ≥ N ≥ 1`. -/
theorem discreteResidual_tickSpin_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    {K N : ℕ} (hN : 1 ≤ N) (hKN : N ≤ K) :
    discreteResidual χ K (fun k => ((_root_.N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)) N = 0 := by
  rw [discreteResidual_eq_one_sub_divisor_sum]
  have hsum : ∑ n ∈ Finset.Icc 1 N,
      ∑ k ∈ n.divisors.filter (· ≤ K),
        (((_root_.N.tickSpin k : ℤ) : ℂ) * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q) =
      ∑ n ∈ Finset.Icc 1 N, (if n = 1 then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hfilt : n.divisors.filter (· ≤ K) = n.divisors := by
      refine Finset.filter_eq_self.mpr fun k hk => ?_
      exact (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hk)).trans (hnN.trans hKN)
    rw [hfilt]
    exact Benchmarks.tickSpin_twisted_divisor_balance χ n
  rw [hsum]
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => (1 : ℂ))]
  simp [h1mem]

/-- Zero net harmonic drift condition cancelling the linear `N` pole for principal characters. -/
def ZeroNetDrift (K : ℕ) (w : ℕ → ℂ) : Prop :=
  ∑ k ∈ Finset.Icc 1 K, w k / (k : ℂ) = 0

/-- Periodicity of character sums over any `q` consecutive integers. -/
lemma sum_char_range_add_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (a : ℕ) :
    ∑ j ∈ Finset.range q, χ ((a + j : ℕ) : ZMod q) =
      ∑ j ∈ Finset.range q, χ (j : ZMod q) := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 := Finset.sum_range_succ (fun j => χ ((a + j : ℕ) : ZMod q)) q
    have h2 := Finset.sum_range_succ' (fun j => χ ((a + j : ℕ) : ZMod q)) q
    have hper : χ ((a + q : ℕ) : ZMod q) = χ ((a + 0 : ℕ) : ZMod q) := by
      congr 1
      simp
    have hshift : (∑ j ∈ Finset.range q, χ ((a + 1 + j : ℕ) : ZMod q)) =
        ∑ j ∈ Finset.range q, χ ((a + (j + 1) : ℕ) : ZMod q) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2
      omega
    rw [hshift]
    have heq : (∑ j ∈ Finset.range q, χ ((a + (j + 1) : ℕ) : ZMod q)) + χ ((a + 0 : ℕ) : ZMod q) =
        (∑ j ∈ Finset.range q, χ ((a + j : ℕ) : ZMod q)) + χ ((a + q : ℕ) : ZMod q) :=
      h2.symm.trans h1
    rw [hper] at heq
    exact (add_right_cancel heq).trans ih

/-- Bijection between `Finset.range q` and `ZMod q` when `[NeZero q]`. -/
lemma sum_char_range_eq_univ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ j ∈ Finset.range q, χ (j : ZMod q) = ∑ x : ZMod q, χ x := by
  refine Finset.sum_nbij' (fun j => (j : ZMod q)) ZMod.val ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro _ _; rfl

/-- Nontrivial characters mod `q` have partial sums uniformly bounded by `q`. -/
theorem norm_sum_char_Icc_le_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 M, χ (m : ZMod q)‖ ≤ (q : ℝ) := by
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hMq : M < q
    · calc ‖∑ m ∈ Finset.Icc 1 M, χ (m : ZMod q)‖
          ≤ ∑ m ∈ Finset.Icc 1 M, ‖χ (m : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ Finset.Icc 1 M, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => χ.norm_le_one _
        _ = (M : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hMq.le
    · have hqM : q ≤ M := le_of_not_gt hMq
      have hsplit : ∑ m ∈ Finset.Icc 1 M, χ (m : ZMod q) =
          (∑ m ∈ Finset.Icc 1 (M - q), χ (m : ZMod q)) +
            ∑ j ∈ Finset.range q, χ ((M - q + 1 + j : ℕ) : ZMod q) := by
        have hI1 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have hI2 : Finset.Icc 1 (M - q) = Finset.Ico 1 (M - q + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hI1, hI2, ← Finset.sum_Ico_consecutive (fun m => χ (m : ZMod q))
          (by omega : 1 ≤ M - q + 1) (by omega : M - q + 1 ≤ M + 1)]
        congr 1
        rw [Finset.sum_Ico_eq_sum_range, show M + 1 - (M - q + 1) = q by omega]
      have hzero : ∑ j ∈ Finset.range q, χ ((M - q + 1 + j : ℕ) : ZMod q) = 0 := by
        rw [sum_char_range_add_eq, sum_char_range_eq_univ, MulChar.sum_eq_zero_of_ne_one hχ]
      rw [hsplit, hzero, add_zero]
      exact ih (M - q) (Nat.sub_lt (by omega) hqpos)

/-- Uniform boundedness of `discreteResidual` for every nontrivial character (`χ ≠ 1`),
without needing `ZeroNetDrift`. -/
theorem norm_discreteResidual_le_of_ne_one {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (K : ℕ) (w : ℕ → ℂ) (N : ℕ) :
    ‖discreteResidual χ K w N‖ ≤ 1 + (q : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by
  unfold discreteResidual
  calc ‖(1 : ℂ) - ∑ k ∈ Finset.Icc 1 K, w k * ∑ m ∈ Finset.Icc 1 (N / k), χ (m : ZMod q)‖
      ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc 1 K, w k * ∑ m ∈ Finset.Icc 1 (N / k), χ (m : ZMod q)‖ :=
        norm_sub_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k * ∑ m ∈ Finset.Icc 1 (N / k), χ (m : ZMod q)‖ := by
        rw [norm_one]
        gcongr
        exact norm_sum_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k‖ * (q : ℝ) := by
        gcongr with k _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_char_Icc_le_of_ne_one hχ (N / k)) (norm_nonneg _)
    _ = 1 + (q : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Uniform boundedness of `discreteResidual` at `q = 1` under `ZeroNetDrift K w`:
exact Euclidean division cancels the linear `N` term identically. -/
theorem norm_discreteResidual_modOne_le_of_zeroNetDrift
    (χ : DirichletCharacter ℂ 1) (K : ℕ) (w : ℕ → ℂ) (hdrift : ZeroNetDrift K w) (N : ℕ) :
    ‖discreteResidual χ K w N‖ ≤ 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by
  have hrewrite : discreteResidual χ K w N =
      1 + ∑ k ∈ Finset.Icc 1 K, w k * (((N % k : ℕ) : ℂ) / (k : ℂ)) := by
    unfold discreteResidual
    have hsum : ∑ k ∈ Finset.Icc 1 K, w k * ∑ m ∈ Finset.Icc 1 (N / k), χ (m : ZMod 1) =
        ∑ k ∈ Finset.Icc 1 K,
          ((N : ℂ) * (w k / (k : ℂ)) - w k * (((N % k : ℕ) : ℂ) / (k : ℂ))) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_ne : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hchar : ∑ m ∈ Finset.Icc 1 (N / k), χ (m : ZMod 1) = ((N / k : ℕ) : ℂ) := by
        simp [LowerLeg.dirichletChar_one_apply]
      have hdiv : ((N / k : ℕ) : ℂ) = (N : ℂ) / (k : ℂ) - ((N % k : ℕ) : ℂ) / (k : ℂ) := by
        have hnat : (k : ℂ) * ((N / k : ℕ) : ℂ) + ((N % k : ℕ) : ℂ) = (N : ℂ) := by
          exact_mod_cast Nat.div_add_mod N k
        field_simp [hk_ne]
        linear_combination hnat
      rw [hchar, hdiv]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, hdrift, mul_zero, zero_sub, sub_neg_eq_add]
  rw [hrewrite]
  calc ‖(1 : ℂ) + ∑ k ∈ Finset.Icc 1 K, w k * (((N % k : ℕ) : ℂ) / (k : ℂ))‖
      ≤ ‖(1 : ℂ)‖ + ‖∑ k ∈ Finset.Icc 1 K, w k * (((N % k : ℕ) : ℂ) / (k : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k * (((N % k : ℕ) : ℂ) / (k : ℂ))‖ := by
        rw [norm_one]
        gcongr
        exact norm_sum_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k‖ * 1 := by
        gcongr with k hk
        have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
        rw [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        rw [div_le_one (by exact_mod_cast hkpos)]
        exact_mod_cast (Nat.mod_lt N hkpos).le
    _ = 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by simp

/-- Sharp principal-character Euclidean discrepancy bound: for `0 < k`, replacing
`∑_{m=1}^{N/k} χ_0(m)` by `(φ(q) / q) * (N / k)` incurs error at most `φ(q)`. -/
lemma norm_sum_one_char_div_sub_totient_le {q : ℕ} [NeZero q] (N : ℕ) {k : ℕ} (hk : 0 < k) :
    ‖(∑ m ∈ Finset.Icc 1 (N / k), (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
        ((q.totient : ℂ) / (q : ℂ)) * ((N : ℂ) / (k : ℂ))‖ ≤ (q.totient : ℝ) := by
  classical
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
  let c : ℕ → ℝ := fun m => if IsUnit (m : ZMod q) then 1 else 0
  have hc_cast : ∀ m : ℕ, (1 : DirichletCharacter ℂ q) (m : ZMod q) = (c m : ℂ) := by
    intro m
    by_cases hu : IsUnit (m : ZMod q)
    · rw [MulChar.one_apply hu]; simp [c, hu]
    · rw [MulChar.map_nonunit _ hu]; simp [c, hu]
  have hc_nonneg : ∀ m : ℕ, 0 ≤ c m := fun m => by dsimp [c]; split_ifs <;> norm_num
  have hrange_tot : ∀ a : ℕ, ∑ j ∈ Finset.range q, c (a + j) = (q.totient : ℝ) := by
    intro a
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_natCast]
    simp_rw [← hc_cast]
    rw [sum_char_range_add_eq, sum_char_range_eq_univ, MulChar.sum_one_eq_card_units,
      ZMod.card_units_eq_totient]
  have hind : ∀ (M : ℕ) {θ : ℝ}, 0 ≤ θ → θ ≤ 1 →
      |(∑ m ∈ Finset.Icc 1 M, c m) - ((q.totient : ℝ) / (q : ℝ)) * ((M : ℝ) + θ)| ≤
        (q.totient : ℝ) := by
    intro M
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro θ hθ0 hθ1
      by_cases hMq : M < q
      · have hA0 : 0 ≤ ∑ m ∈ Finset.Icc 1 M, c m := Finset.sum_nonneg fun m _ => hc_nonneg m
        have hA_le : ∑ m ∈ Finset.Icc 1 M, c m ≤ (q.totient : ℝ) := by
          have hsub : Finset.Icc 1 M ⊆ Finset.range q := fun m hm =>
            Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hm).2 hMq)
          calc ∑ m ∈ Finset.Icc 1 M, c m
              ≤ ∑ m ∈ Finset.range q, c m :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => hc_nonneg i
            _ = ∑ j ∈ Finset.range q, c (0 + j) := by simp
            _ = (q.totient : ℝ) := hrange_tot 0
        have hB0 : 0 ≤ ((q.totient : ℝ) / (q : ℝ)) * ((M : ℝ) + θ) := by positivity
        have hMq_real : (M : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hMq
        have hB_le : ((q.totient : ℝ) / (q : ℝ)) * ((M : ℝ) + θ) ≤ (q.totient : ℝ) := by
          calc ((q.totient : ℝ) / (q : ℝ)) * ((M : ℝ) + θ)
              ≤ ((q.totient : ℝ) / (q : ℝ)) * (q : ℝ) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (q.totient : ℝ) := div_mul_cancel₀ _ hq_ne
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hqM : q ≤ M := le_of_not_gt hMq
        have hsplit : ∑ m ∈ Finset.Icc 1 M, c m =
            (∑ m ∈ Finset.Icc 1 (M - q), c m) + (q.totient : ℝ) := by
          have hI1 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          have hI2 : Finset.Icc 1 (M - q) = Finset.Ico 1 (M - q + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hI1, hI2, ← Finset.sum_Ico_consecutive c
            (by omega : 1 ≤ M - q + 1) (by omega : M - q + 1 ≤ M + 1)]
          congr 1
          rw [Finset.sum_Ico_eq_sum_range, show M + 1 - (M - q + 1) = q by omega,
            hrange_tot (M - q + 1)]
        have hMcast : (M : ℝ) = ((M - q : ℕ) : ℝ) + (q : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel hqM).symm
        have hdiff : (∑ m ∈ Finset.Icc 1 M, c m) - ((q.totient : ℝ) / (q : ℝ)) * ((M : ℝ) + θ) =
            (∑ m ∈ Finset.Icc 1 (M - q), c m) -
              ((q.totient : ℝ) / (q : ℝ)) * (((M - q : ℕ) : ℝ) + θ) := by
          rw [hsplit, hMcast]
          field_simp [hq_ne]
          ring
        rw [hdiff]
        exact ih (M - q) (Nat.sub_lt (by omega) hqpos) hθ0 hθ1
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  let θ : ℝ := ((N % k : ℕ) : ℝ) / (k : ℝ)
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    rw [div_le_one (by exact_mod_cast hk)]
    exact_mod_cast (Nat.mod_lt N hk).le
  have hdiv_real : ((N / k : ℕ) : ℝ) + θ = (N : ℝ) / (k : ℝ) := by
    dsimp [θ]
    have hnat : (k : ℝ) * ((N / k : ℕ) : ℝ) + ((N % k : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_add_mod N k
    field_simp [hk_ne]
    linear_combination hnat
  have hreal_bound := hind (N / k) hθ0 hθ1
  rw [hdiv_real] at hreal_bound
  have hcast_eq : (∑ m ∈ Finset.Icc 1 (N / k), (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
      ((q.totient : ℂ) / (q : ℂ)) * ((N : ℂ) / (k : ℂ)) =
      (((∑ m ∈ Finset.Icc 1 (N / k), c m) -
        ((q.totient : ℝ) / (q : ℝ)) * ((N : ℝ) / (k : ℝ)) : ℝ) : ℂ) := by
    simp_rw [hc_cast]
    push_cast
    rfl
  rw [hcast_eq, Complex.norm_real, Real.norm_eq_abs]
  exact hreal_bound

/-- Sharp uniform boundedness of `discreteResidual` for the principal character mod `q`
under `ZeroNetDrift`: error per weight `k` is bounded by `φ(q)` (recovering `1` at `q = 1`). -/
theorem norm_discreteResidual_one_le_totient_of_zeroNetDrift {q : ℕ} [NeZero q]
    (K : ℕ) (w : ℕ → ℂ) (hdrift : ZeroNetDrift K w) (N : ℕ) :
    ‖discreteResidual (1 : DirichletCharacter ℂ q) K w N‖ ≤
      1 + (q.totient : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by
  let err : ℕ → ℂ := fun k =>
    (∑ m ∈ Finset.Icc 1 (N / k), (1 : DirichletCharacter ℂ q) (m : ZMod q)) -
      ((q.totient : ℂ) / (q : ℂ)) * ((N : ℂ) / (k : ℂ))
  have hrewrite : discreteResidual (1 : DirichletCharacter ℂ q) K w N =
      1 - ∑ k ∈ Finset.Icc 1 K, w k * err k := by
    unfold discreteResidual
    congr 1
    have hsum : ∑ k ∈ Finset.Icc 1 K,
        w k * ∑ m ∈ Finset.Icc 1 (N / k), (1 : DirichletCharacter ℂ q) (m : ZMod q) =
        ∑ k ∈ Finset.Icc 1 K,
          (((q.totient : ℂ) / (q : ℂ)) * (N : ℂ) * (w k / (k : ℂ)) + w k * err k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [err]
      ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, hdrift, mul_zero, zero_add]
  rw [hrewrite]
  calc ‖(1 : ℂ) - ∑ k ∈ Finset.Icc 1 K, w k * err k‖
      ≤ 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k * err k‖ := by
        calc _ ≤ ‖(1 : ℂ)‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ 1 + _ := by rw [norm_one]; gcongr; exact norm_sum_le _ _
    _ ≤ 1 + ∑ k ∈ Finset.Icc 1 K, ‖w k‖ * (q.totient : ℝ) := by
        gcongr with k hk
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (norm_sum_one_char_div_sub_totient_le N (Finset.mem_Icc.mp hk).1) (norm_nonneg _)
    _ = 1 + (q.totient : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- Uniform boundedness of `discreteResidual` for the principal character mod `q` under `ZeroNetDrift`. -/
theorem norm_discreteResidual_one_le_of_zeroNetDrift {q : ℕ} [NeZero q]
    (K : ℕ) (w : ℕ → ℂ) (hdrift : ZeroNetDrift K w) (N : ℕ) :
    ‖discreteResidual (1 : DirichletCharacter ℂ q) K w N‖ ≤
      1 + (q : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by
  refine (norm_discreteResidual_one_le_totient_of_zeroNetDrift K w hdrift N).trans ?_
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K, ‖w k‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have htot_le : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  exact add_le_add_right (mul_le_mul_of_nonneg_right htot_le hsum_nonneg) 1

/-- Unified uniform bound for every character `χ` mod `q`: `ZeroNetDrift` is only required when `χ = 1`,
and every character satisfies the same `1 + q * ∑ ‖w k‖` bound. -/
theorem norm_discreteResidual_le_of_drift_on_one {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℕ) (w : ℕ → ℂ)
    (hdrift : χ = 1 → ZeroNetDrift K w) (N : ℕ) :
    ‖discreteResidual χ K w N‖ ≤ 1 + (q : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖w k‖ := by
  by_cases h1 : χ = 1
  · subst h1
    exact norm_discreteResidual_one_le_of_zeroNetDrift K w (hdrift rfl) N
  · exact norm_discreteResidual_le_of_ne_one h1 K w N

/-- Finite-horizon discrete conservation energy up to tick `M`. -/
noncomputable def discreteEnergyFin {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (M : ℕ) : ℝ :=
  ∑ N ∈ Finset.Icc 1 M, ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1))

/-- Full infinite-horizon discrete conservation energy. -/
noncomputable def discreteEnergy {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) : ℝ :=
  ∑' N : ℕ, if N = 0 then 0 else ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1))

/-- Telescoping partial-sum identity `∑_{j=0}^{L-1} 1 / ((M + 1 + j)(M + 2 + j)) ≤ 1 / (M + 1)`. -/
lemma sum_inv_mul_succ_le (M L : ℕ) :
    ∑ j ∈ Finset.range L,
      (1 : ℝ) / (((M + 1 + j : ℕ) : ℝ) * (((M + 1 + j : ℕ) : ℝ) + 1)) ≤
      1 / ((M : ℝ) + 1) := by
  have htel : ∀ k : ℕ,
      ∑ j ∈ Finset.range k,
        (1 : ℝ) / (((M + 1 + j : ℕ) : ℝ) * (((M + 1 + j : ℕ) : ℝ) + 1)) =
        1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 1 + (k : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (0 : ℝ) < (M : ℝ) + 1 + (k : ℝ) := by positivity
      have h2 : (0 : ℝ) < (M : ℝ) + 1 + (k : ℝ) + 1 := by positivity
      have hcast : ((M + 1 + k : ℕ) : ℝ) = (M : ℝ) + 1 + (k : ℝ) := by push_cast; ring
      have hcast2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcast2]
      field_simp [h1.ne', h2.ne']
      ring
  rw [htel L]
  have hpos : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1 + (L : ℝ)) := by positivity
  linarith

/-- Partial sums of the discrete energy summand over `Finset.range n` are bounded by
`discreteEnergyFin χ K w M + B ^ 2 / (M + 1)`. -/
lemma sum_range_discreteEnergy_term_le {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B) (M n : ℕ) :
    (∑ N ∈ Finset.range n,
      if N = 0 then (0 : ℝ) else ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1))) ≤
      discreteEnergyFin χ K w M + B ^ 2 / ((M : ℝ) + 1) := by
  let term : ℕ → ℝ := fun N =>
    if N = 0 then 0 else ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1))
  have hterm_nonneg : ∀ N : ℕ, 0 ≤ term N := by
    intro N
    dsimp [term]
    split_ifs
    · exact le_rfl
    · positivity
  have hrange_M : ∑ N ∈ Finset.range (M + 1), term N = discreteEnergyFin χ K w M := by
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : term 0 = 0 := by simp [term]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN0 : N ≠ 0 := by have := (Finset.mem_Icc.mp hN).1; omega
    simp [term, hN0]
  by_cases hn : n ≤ M + 1
  · calc ∑ N ∈ Finset.range n, term N
        ≤ ∑ N ∈ Finset.range (M + 1), term N :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => hterm_nonneg i)
      _ = discreteEnergyFin χ K w M := hrange_M
      _ ≤ discreteEnergyFin χ K w M + B ^ 2 / ((M : ℝ) + 1) := by
          have : 0 ≤ B ^ 2 / ((M : ℝ) + 1) := by positivity
          linarith
  · have hMn : M + 1 ≤ n := le_of_not_ge hn
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hMn
    rw [Finset.sum_range_add, hrange_M]
    gcongr
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
    calc ∑ j ∈ Finset.range L, term (M + 1 + j)
        ≤ ∑ j ∈ Finset.range L,
            B ^ 2 * ((1 : ℝ) / (((M + 1 + j : ℕ) : ℝ) * (((M + 1 + j : ℕ) : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj1 : 1 ≤ M + 1 + j := by omega
          have hj0 : M + 1 + j ≠ 0 := by omega
          dsimp [term]
          simp only [hj0, ↓reduceIte]
          have hsq : ‖discreteResidual χ K w (M + 1 + j)‖ ^ 2 ≤ B ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hB (M + 1 + j) hj1) 2
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hsq (by positivity)
      _ = B ^ 2 * ∑ j ∈ Finset.range L,
            (1 : ℝ) / (((M + 1 + j : ℕ) : ℝ) * (((M + 1 + j : ℕ) : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ B ^ 2 * (1 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le M L) (sq_nonneg B)
      _ = B ^ 2 / ((M : ℝ) + 1) := by ring

/-- Summability of the discrete energy series from any uniform bound on `discreteResidual`. -/
theorem summable_discreteEnergy {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B) :
    Summable (fun N : ℕ =>
      if N = 0 then (0 : ℝ) else ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1))) := by
  refine summable_of_sum_range_le (c := discreteEnergyFin χ K w 0 + B ^ 2 / (((0 : ℕ) : ℝ) + 1))
    (fun N => by split_ifs; exact le_rfl; positivity) ?_
  intro n
  exact sum_range_discreteEnergy_term_le χ K w hB 0 n

/-- Monotonicity: finite-horizon discrete energy is bounded above by full discrete energy. -/
theorem discreteEnergyFin_le_discreteEnergy {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B) (M : ℕ) :
    discreteEnergyFin χ K w M ≤ discreteEnergy χ K w := by
  unfold discreteEnergy discreteEnergyFin
  have hsum := summable_discreteEnergy χ K w hB
  have heq : ∑ N ∈ Finset.Icc 1 M, ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1)) =
      ∑ N ∈ Finset.Icc 1 M,
        (if N = 0 then (0 : ℝ)
         else ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1))) := by
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN0 : N ≠ 0 := by have := (Finset.mem_Icc.mp hN).1; omega
    simp [hN0]
  rw [heq]
  exact hsum.sum_le_tsum (Finset.Icc 1 M) (fun N _ => by split_ifs; exact le_rfl; positivity)

/-- Unconditional polynomial tail bound for `discreteEnergy` via exact telescoping. -/
theorem discreteEnergy_le_fin_add_tail {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B) (M : ℕ) :
    discreteEnergy χ K w ≤ discreteEnergyFin χ K w M + B ^ 2 / ((M : ℝ) + 1) := by
  unfold discreteEnergy
  refine Real.tsum_le_of_sum_range_le (fun N => by split_ifs; exact le_rfl; positivity) ?_
  intro n
  exact sum_range_discreteEnergy_term_le χ K w hB M n

/-- Nonnegativity of `discreteEnergy`. -/
theorem discreteEnergy_nonneg {q : ℕ} (χ : DirichletCharacter ℂ q) (K : ℕ) (w : ℕ → ℂ) :
    0 ≤ discreteEnergy χ K w := by
  unfold discreteEnergy
  exact tsum_nonneg fun N => by split_ifs; exact le_rfl; positivity

/-! ### 2. Analytic Continuation Identity & Quantitative Zero-Exclusion / Siegel-Zero Bound -/

/-- Dirichlet-series coefficient of `1 - (∑_{k ≤ K} w(k) k^{-s}) L(s, χ)`. -/
noncomputable def residualCoeff {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  (if n = 1 then 1 else 0) -
    ∑ k ∈ n.divisors.filter (· ≤ K), w k * χ ((n / k : ℕ) : ZMod q)

lemma sum_residualCoeff_eq_discreteResidual {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, residualCoeff χ K w n = discreteResidual χ K w N := by
  unfold residualCoeff
  rw [Finset.sum_sub_distrib, discreteResidual_eq_one_sub_divisor_sum]
  congr 1
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => (1 : ℂ))]
  simp [h1mem]

/-- Step-function realization of `discreteResidual` on `(0, ∞)` vanishing on `(0, 1)`. -/
noncomputable def residualStep {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, residualCoeff χ K w n

lemma residualStep_eq_zero_of_lt_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {t : ℝ} (ht : t < 1) :
    residualStep χ K w t = 0 := by
  have hfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht
  simp [residualStep, hfl]

lemma residualStep_eq_discreteResidual {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {t : ℝ} (ht : 1 ≤ t) :
    residualStep χ K w t = discreteResidual χ K w ⌊t⌋₊ :=
  sum_residualCoeff_eq_discreteResidual χ K w (Nat.le_floor (by exact_mod_cast ht))

lemma residualStep_locallyIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) :
    LocallyIntegrableOn (residualStep χ K w) (Ioi 0) := by
  have h1 := locallyIntegrableOn_mul_sum_Icc (c := residualCoeff χ K w) (m := 1)
    (le_refl (0 : ℝ)) (g := fun _ => (1 : ℂ)) (locallyIntegrableOn_const _)
  have h2 := h1.mono_set Ioi_subset_Ici_self
  simp only [one_mul] at h2
  exact h2

noncomputable def residualMellin {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * mellin (residualStep χ K w) (-s)

lemma residualMellin_eq_integral {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (s : ℂ) :
    residualMellin χ K w s =
      s * ∫ t in Ioi (1 : ℝ), discreteResidual χ K w ⌊t⌋₊ * (t : ℂ) ^ (-s - 1) := by
  unfold residualMellin mellin
  congr 1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ici (1 : ℝ)) measurableSet_Ioi
    (fun t (ht : 1 ≤ t) => (show (0 : ℝ) < t by linarith)), integral_Ici_eq_integral_Ioi]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
    rw [residualStep_eq_discreteResidual χ K w ht1, smul_eq_mul, mul_comm]
  · intro t ht
    have ht1 : t < 1 := by
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ici, not_le] at ht
      exact ht.2
    simp [residualStep_eq_zero_of_lt_one χ K w ht1]

lemma differentiableAt_residualMellin {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (residualMellin χ K w) s := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  have htop : residualStep χ K w =O[atTop] (fun t : ℝ => t ^ (-(-(0 : ℝ)))) := by
    refine IsBigO.of_bound B ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [neg_neg, Real.rpow_zero, Real.norm_eq_abs, abs_one, mul_one,
      residualStep_eq_discreteResidual χ K w ht]
    exact hB ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht))
  have hbot : residualStep χ K w =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    have hev : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝[>] 0] residualStep χ K w := by
      have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 :=
        nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ))
      filter_upwards [hlt] with t ht
      exact (residualStep_eq_zero_of_lt_one χ K w ht).symm
    exact (isBigO_zero _ _).congr' hev EventuallyEq.rfl
  have hmel : DifferentiableAt ℂ (mellin (residualStep χ K w)) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (residualStep_locallyIntegrable χ K w) htop
      (by simp; linarith) hbot (by simp)
  have hcomp : DifferentiableAt ℂ (fun z => mellin (residualStep χ K w) (-z)) s :=
    hmel.comp s differentiableAt_id.neg
  exact differentiableAt_id.mul hcomp

/-- Finite-cutoff sequence `n ↦ w n` on `Icc 1 K` and `0` outside. -/
def weightCutoff (K : ℕ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ∈ Finset.Icc 1 K then w n else 0

lemma LSeriesSummable_weightCutoff (K : ℕ) (w : ℕ → ℂ) (s : ℂ) :
    LSeriesSummable (weightCutoff K w) s := by
  refine summable_of_ne_finset_zero (s := Finset.Icc 1 K) fun n hn => ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · simp [LSeries.term_of_ne_zero hn0, weightCutoff, hn]

lemma LSeries_weightCutoff_eq (K : ℕ) (w : ℕ → ℂ) (s : ℂ) :
    LSeries (weightCutoff K w) s = ∑ k ∈ Finset.Icc 1 K, w k * (k : ℂ) ^ (-s) := by
  unfold LSeries
  rw [tsum_eq_sum (s := Finset.Icc 1 K)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [LSeries.term_of_ne_zero hk0, weightCutoff]
    simp only [hk, ↓reduceIte, div_eq_mul_inv, Complex.cpow_neg]
  · intro n hn
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [LSeries.term_of_ne_zero hn0, weightCutoff, hn]

lemma residualCoeff_eq_delta_sub_convolution {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) (n : ℕ) :
    residualCoeff χ K w n =
      LSeries.delta n - LSeries.convolution (weightCutoff K w) (fun m => χ (m : ZMod q)) n := by
  unfold residualCoeff
  congr 1
  rw [LSeries.convolution_def]
  dsimp only
  rw [Nat.sum_divisorsAntidiagonal (fun k m => weightCutoff K w k * χ (m : ZMod q)),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := Nat.pos_of_mem_divisors hk
  have hmem : (k ∈ Finset.Icc 1 K) ↔ k ≤ K := by
    simp [Finset.mem_Icc, hk1]
  unfold weightCutoff
  rw [if_congr hmem rfl rfl]
  split_ifs <;> simp

lemma LSeries_residualCoeff_eq_on_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {s : ℂ} (hs : 1 < s.re) :
    1 - (∑ k ∈ Finset.Icc 1 K, w k * (k : ℂ) ^ (-s)) * χ.LFunction s =
      residualMellin χ K w s := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  have hdelta_sum : LSeriesSummable LSeries.delta s := by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    have hn1 : n ≠ 1 := by simpa using hn
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp [LSeries.term_of_ne_zero hn0, LSeries.delta, hn1]
  have hw_sum := LSeriesSummable_weightCutoff K w s
  have hχ_sum := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hconv_sum := LSeriesSummable.convolution hw_sum hχ_sum
  have hsub_sum : LSeriesSummable
      (fun n => LSeries.delta n -
        LSeries.convolution (weightCutoff K w) (fun m => χ (m : ZMod q)) n) s :=
    hdelta_sum.sub hconv_sum
  have ha_sum : LSeriesSummable (residualCoeff χ K w) s :=
    (LSeriesSummable_congr s (fun {n} _ => residualCoeff_eq_delta_sub_convolution χ K w n)).mpr
      hsub_sum
  have hL_eq : LSeries (residualCoeff χ K w) s =
      1 - (∑ k ∈ Finset.Icc 1 K, w k * (k : ℂ) ^ (-s)) * χ.LFunction s := by
    rw [LSeries_congr (fun {n} _ => residualCoeff_eq_delta_sub_convolution χ K w n) s]
    change LSeries (LSeries.delta -
        LSeries.convolution (weightCutoff K w) (fun m => χ (m : ZMod q))) s = _
    rw [LSeries_sub hdelta_sum hconv_sum, LSeries_delta, Pi.one_apply,
      LSeries_convolution' hw_sum hχ_sum, LSeries_weightCutoff_eq,
      DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, residualCoeff χ K w k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine IsBigO.of_bound B (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_zero, Real.norm_eq_abs, abs_one, mul_one]
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simpa using hB0
    · rw [sum_residualCoeff_eq_discreteResidual χ K w hnpos]
      exact hB n hnpos
  rw [← hL_eq, LSeries_eq_mul_integral _ (le_refl (0 : ℝ)) (by linarith : (0 : ℝ) < s.re)
    ha_sum hO, residualMellin_eq_integral]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast (le_of_lt ht))
  rw [sum_residualCoeff_eq_discreteResidual χ K w ht1]
  congr 2
  ring

/-- **Analytic Continuation Identity**: whenever `‖discreteResidual χ K w N‖ ≤ B` for all `N ≥ 1`,
the Dirichlet polynomial mollifier discrepancy extends analytically to `{0 < s.re} \ {1}`
as the Mellin transform of `discreteResidual`. -/
theorem analytic_continuation_discreteResidual {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    1 - (∑ k ∈ Finset.Icc 1 K, w k * (k : ℂ) ^ (-s)) * χ.LFunction s =
      s * ∫ t in Ioi (1 : ℝ), discreteResidual χ K w ⌊t⌋₊ * (t : ℂ) ^ (-s - 1) := by
  rw [← residualMellin_eq_integral]
  set U : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  let F₁ : ℂ → ℂ := fun z =>
    1 - (∑ k ∈ Finset.Icc 1 K, w k * (k : ℂ) ^ (-z)) * χ.LFunction z
  have hdiff₁ : DifferentiableOn ℂ F₁ U := by
    intro z hz
    have hpoly : DifferentiableAt ℂ (fun ξ => ∑ k ∈ Finset.Icc 1 K, w k * (k : ℂ) ^ (-ξ)) z := by
      refine DifferentiableAt.fun_sum (u := Finset.Icc 1 K) fun k hk => ?_
      have hk_ne : (k : ℂ) ≠ 0 := by
        exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega)
      exact (differentiableAt_id.neg.const_cpow (Or.inl hk_ne)).const_mul (w k)
    exact ((differentiableAt_const (1 : ℂ)).sub
      (hpoly.mul (χ.differentiableAt_LFunction z (.inl hz.2)))).differentiableWithinAt
  have hdiff₂ : DifferentiableOn ℂ (residualMellin χ K w) U := fun z hz =>
    (differentiableAt_residualMellin χ K w hB hz.1).differentiableWithinAt
  have hana₁ : AnalyticOnNhd ℂ F₁ U := hdiff₁.analyticOnNhd hUo
  have hana₂ : AnalyticOnNhd ℂ (residualMellin χ K w) U := hdiff₂.analyticOnNhd hUo
  have h2U : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hev : F₁ =ᶠ[𝓝 (2 : ℂ)] residualMellin χ K w := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact LSeries_residualCoeff_eq_on_right χ K w hB hz
  exact hana₁.eqOn_of_preconnected_of_eventuallyEq hana₂
    (LowerLeg.isPreconnected_halfPlane_diff_one zero_lt_one) h2U hev (show s ∈ U from ⟨hs, hs1⟩)

/-- Decomposition of `∫_{t > 1} ‖A(⌊t⌋₊)‖ t^{-σ - 1}` into `M` unit intervals plus the `(M + 1, ∞)` tail. -/
lemma setIntegral_norm_discreteResidual_split {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {σ : ℝ} (hσ : 0 < σ) (M : ℕ) :
    (∫ t in Ioi (1 : ℝ), ‖discreteResidual χ K w ⌊t⌋₊‖ * t ^ (-σ - 1)) =
      (∑ N ∈ Finset.Icc 1 M,
        ‖discreteResidual χ K w N‖ * ∫ t in (N : ℝ)..((N : ℝ) + 1), t ^ (-σ - 1)) +
      ∫ t in Ioi ((M : ℝ) + 1), ‖discreteResidual χ K w ⌊t⌋₊‖ * t ^ (-σ - 1) := by
  let f : ℝ → ℝ := fun t => ‖discreteResidual χ K w ⌊t⌋₊‖ * t ^ (-σ - 1)
  have hf_meas : Measurable f := by
    simpa [f, Pi.mul_def] using
      ((measurable_from_nat (f := fun n : ℕ => ‖discreteResidual χ K w n‖)).comp
        Nat.measurable_floor).mul (measurable_id.pow_const (-σ - 1))
  have hf_int : IntegrableOn f (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => B * t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    change 1 < t at ht
    have ht0 : 0 ≤ t := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg ht0 _)]
    exact mul_le_mul_of_nonneg_right (hB ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht.le)))
      (Real.rpow_nonneg ht0 _)
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have ha : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hab : (M : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hf_Ioc : IntegrableOn f (Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1)) :=
      hf_int.mono_set (fun t ht => lt_of_le_of_lt ha ht.1)
    have hf_Ioi : IntegrableOn f (Ioi (((M + 1 : ℕ) : ℝ) + 1)) :=
      hf_int.mono_set (Ioi_subset_Ioi (ha.trans hab))
    have hunion : Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1) ∪ Ioi (((M + 1 : ℕ) : ℝ) + 1) =
        Ioi ((M : ℝ) + 1) := Ioc_union_Ioi_eq_Ioi hab
    have hsplit : (∫ t in Ioi ((M : ℝ) + 1), f t) =
        (∫ t in Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1), f t) +
          ∫ t in Ioi (((M + 1 : ℕ) : ℝ) + 1), f t := by
      rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_Ioc hf_Ioi]
    have hstep : (∫ t in Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1), f t) =
        ‖discreteResidual χ K w (M + 1)‖ *
          ∫ t in ((M + 1 : ℕ) : ℝ)..(((M + 1 : ℕ) : ℝ) + 1), t ^ (-σ - 1) := by
      have hcast : ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ t in Ioo ((M + 1 : ℕ) : ℝ) (((M + 1 : ℕ) : ℝ) + 1), f t =
          ∫ t in Ioo ((M + 1 : ℕ) : ℝ) (((M + 1 : ℕ) : ℝ) + 1),
            ‖discreteResidual χ K w (M + 1)‖ * t ^ (-σ - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht.1.le
        have hfl : ⌊t⌋₊ = M + 1 := (Nat.floor_eq_iff ht0).mpr ⟨ht.1.le, ht.2⟩
        simp [f, hfl]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
    rw [hsplit, hstep, add_assoc]

/-- **Quantitative Zero-Exclusion / Siegel-Zero Inequality**:
any zero `ρ` of `χ.LFunction` in `1 / 2 < ρ.re < 1` forces a strictly positive lower bound
`(2 * ρ.re - 1) / ‖ρ‖ ^ 2` on `discreteEnergy χ K w`. -/
theorem zero_exclusion_energy_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {ρ : ℂ} (hρ_half : 1 / 2 < ρ.re) (hρ_one : ρ.re < 1) (hzero : χ.LFunction ρ = 0) :
    (2 * ρ.re - 1) / ‖ρ‖ ^ 2 ≤ discreteEnergy χ K w := by
  set σ : ℝ := ρ.re
  have hσ_pos : 0 < σ := by linarith
  have h2σ_pos : 0 < 2 * σ - 1 := by linarith
  have hρ_ne1 : ρ ≠ 1 := by
    intro h
    have hre : ρ.re = 1 := by rw [h]; norm_num
    linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  -- Step 1: Evaluate the analytic continuation identity at `s = ρ`.
  have hident := analytic_continuation_discreteResidual χ K w hB hσ_pos hρ_ne1
  rw [hzero, mul_zero, sub_zero] at hident
  -- Step 2: Take norms and bound by the real improper integral `I`.
  set f : ℝ → ℝ := fun t => ‖discreteResidual χ K w ⌊t⌋₊‖ * t ^ (-σ - 1)
  set I : ℝ := ∫ t in Ioi (1 : ℝ), f t
  have hf_meas : Measurable f := by
    simpa [f, Pi.mul_def] using
      ((measurable_from_nat (f := fun n : ℕ => ‖discreteResidual χ K w n‖)).comp
        Nat.measurable_floor).mul (measurable_id.pow_const (-σ - 1))
  have hf_int : IntegrableOn f (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => B * t ^ (-σ - 1)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
    refine hdom.mono' hf_meas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    change 1 < t at ht
    have ht0 : 0 ≤ t := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (Real.rpow_nonneg ht0 _)]
    exact mul_le_mul_of_nonneg_right (hB ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht.le)))
      (Real.rpow_nonneg ht0 _)
  have h1_le : 1 ≤ ‖ρ‖ * I := by
    have hnorm := congrArg norm hident
    rw [norm_one, norm_mul] at hnorm
    rw [hnorm]
    gcongr
    refine norm_integral_le_of_norm_le hf_int ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    change 1 < t at ht
    have ht_pos : 0 < t := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-ρ - 1).re = -σ - 1 := by simp [σ]
    rw [hre]
  have hρ_norm_pos : 0 < ‖ρ‖ := lt_of_lt_of_le hσ_pos (Complex.re_le_norm ρ)
  have hI_nonneg : 0 ≤ I := by
    refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 ≤ t := le_trans zero_le_one (le_of_lt ht)
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg ht0 _)
  -- Step 3: Nonnegative quadratic form on each unit interval `(N, N + 1)` summed over `1..M`.
  have hquad_M : ∀ (lam : ℝ), 0 ≤ lam → ∀ M : ℕ,
      2 * lam * I ≤ discreteEnergy χ K w + lam ^ 2 / (2 * σ - 1) +
        2 * lam * (B / σ) * ((M : ℝ) + 1) ^ (-σ) := by
    intro lam hlam M
    have hunit : ∀ N ∈ Finset.Icc 1 M,
        2 * lam * (‖discreteResidual χ K w N‖ * ∫ t in (N : ℝ)..((N : ℝ) + 1), t ^ (-σ - 1)) ≤
          ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1)) +
            lam ^ 2 * (((N : ℝ) ^ (1 - 2 * σ) - ((N : ℝ) + 1) ^ (1 - 2 * σ)) / (2 * σ - 1)) := by
      intro N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hN).1
      have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (N : ℝ) ((N : ℝ) + 1) := by
        rw [Set.uIcc_of_le (by linarith)]
        intro hmem
        linarith [hmem.1]
      set AN : ℝ := ‖discreteResidual χ K w N‖
      have hnonneg : 0 ≤ ∫ t in (N : ℝ)..((N : ℝ) + 1), (AN * t ^ (-1 : ℝ) - lam * t ^ (-σ)) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
      have hexpand : (∫ t in (N : ℝ)..((N : ℝ) + 1), (AN * t ^ (-1 : ℝ) - lam * t ^ (-σ)) ^ 2) =
          ∫ t in (N : ℝ)..((N : ℝ) + 1),
            (AN ^ 2 * t ^ (-2 : ℝ) - 2 * lam * AN * t ^ (-σ - 1) + lam ^ 2 * t ^ (-2 * σ)) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hNpos ht.1
        have hp1 : (t ^ (-1 : ℝ)) ^ 2 = t ^ (-2 : ℝ) := by
          rw [sq, ← Real.rpow_add ht_pos]; norm_num
        have hp2 : t ^ (-1 : ℝ) * t ^ (-σ) = t ^ (-σ - 1) := by
          rw [← Real.rpow_add ht_pos]; congr 1; ring
        have hp3 : (t ^ (-σ)) ^ 2 = t ^ (-2 * σ) := by
          rw [sq, ← Real.rpow_add ht_pos]; congr 1; ring
        calc (AN * t ^ (-1 : ℝ) - lam * t ^ (-σ)) ^ 2
            = AN ^ 2 * (t ^ (-1 : ℝ)) ^ 2 - 2 * lam * AN * (t ^ (-1 : ℝ) * t ^ (-σ)) +
                lam ^ 2 * (t ^ (-σ)) ^ 2 := by ring
          _ = AN ^ 2 * t ^ (-2 : ℝ) - 2 * lam * AN * t ^ (-σ - 1) + lam ^ 2 * t ^ (-2 * σ) := by
              rw [hp1, hp2, hp3]
      have hint_rpow : ∀ r : ℝ, IntervalIntegrable (fun t : ℝ => t ^ r) volume (N : ℝ) ((N : ℝ) + 1) := by
        intro r
        refine (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (by linarith)] at ht
        dsimp at *
        linarith [ht.1]
      have hi1 := (hint_rpow (-2)).const_mul (AN ^ 2)
      have hi2 := (hint_rpow (-σ - 1)).const_mul (2 * lam * AN)
      have hi3 := (hint_rpow (-2 * σ)).const_mul (lam ^ 2)
      rw [hexpand, intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hnonneg
      have heval1 : (∫ t in (N : ℝ)..((N : ℝ) + 1), t ^ (-2 : ℝ)) =
          1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
        rw [integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩)]
        have hpN : (N : ℝ) ^ ((-2 : ℝ) + 1) = ((N : ℝ))⁻¹ := by
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        have hpN1 : ((N : ℝ) + 1) ^ ((-2 : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ := by
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        rw [hpN, hpN1]
        field_simp [hNpos.ne', hN1pos.ne']
        try ring
      have heval3 : (∫ t in (N : ℝ)..((N : ℝ) + 1), t ^ (-2 * σ)) =
          (((N : ℝ) ^ (1 - 2 * σ) - ((N : ℝ) + 1) ^ (1 - 2 * σ)) / (2 * σ - 1)) := by
        rw [integral_rpow (Or.inr ⟨by linarith, h0_not_mem⟩)]
        have hexp : -2 * σ + 1 = 1 - 2 * σ := by ring
        rw [hexp]
        field_simp [h2σ_pos.ne', (show (1 - 2 * σ) ≠ 0 by linarith)]
        try ring
      rw [heval1, heval3] at hnonneg
      have hAN : AN ^ 2 * (1 / ((N : ℝ) * ((N : ℝ) + 1))) = AN ^ 2 / ((N : ℝ) * ((N : ℝ) + 1)) :=
        mul_one_div _ _
      linarith
    have hsum_unit := Finset.sum_le_sum hunit
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_unit
    have htel_rpow : ∑ N ∈ Finset.Icc 1 M,
        (((N : ℝ) ^ (1 - 2 * σ) - ((N : ℝ) + 1) ^ (1 - 2 * σ)) / (2 * σ - 1)) ≤
        1 / (2 * σ - 1) := by
      have htel_eq : ∀ m : ℕ, ∑ N ∈ Finset.Icc 1 m,
          (((N : ℝ) ^ (1 - 2 * σ) - ((N : ℝ) + 1) ^ (1 - 2 * σ)) / (2 * σ - 1)) =
          (1 - ((m : ℝ) + 1) ^ (1 - 2 * σ)) / (2 * σ - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm]
          push_cast
          field_simp [h2σ_pos.ne']
          try ring
      rw [htel_eq M]
      have hrp_nonneg : 0 ≤ ((M : ℝ) + 1) ^ (1 - 2 * σ) := Real.rpow_nonneg (by positivity) _
      exact div_le_div_of_nonneg_right (by linarith) h2σ_pos.le
    have htail : ∫ t in Ioi ((M : ℝ) + 1), f t ≤ (B / σ) * ((M : ℝ) + 1) ^ (-σ) := by
      have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hM1_ge1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
      have hdom_tail : IntegrableOn (fun t : ℝ => B * t ^ (-σ - 1)) (Ioi ((M : ℝ) + 1)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hM1_pos).const_mul B
      have hf_tail : IntegrableOn f (Ioi ((M : ℝ) + 1)) :=
        hf_int.mono_set (Ioi_subset_Ioi hM1_ge1)
      have hmono : ∫ t in Ioi ((M : ℝ) + 1), f t ≤
          ∫ t in Ioi ((M : ℝ) + 1), B * t ^ (-σ - 1) := by
        refine setIntegral_mono_on hf_tail hdom_tail measurableSet_Ioi fun t ht => ?_
        have ht1 : 1 < t := lt_of_le_of_lt hM1_ge1 ht
        exact mul_le_mul_of_nonneg_right (hB ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht1.le)))
          (Real.rpow_nonneg (by linarith) _)
      have heval_tail : ∫ t in Ioi ((M : ℝ) + 1), B * t ^ (-σ - 1) =
          (B / σ) * ((M : ℝ) + 1) ^ (-σ) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hM1_pos]
        have hexp : -σ - 1 + 1 = -σ := by ring
        rw [hexp]
        field_simp [hσ_pos.ne']
        try ring
      exact hmono.trans heval_tail.le
    have hsplit := setIntegral_norm_discreteResidual_split χ K w hB hσ_pos M
    have hfin_le := discreteEnergyFin_le_discreteEnergy χ K w hB M
    have hlam_rpow : lam ^ 2 * ∑ N ∈ Finset.Icc 1 M,
        (((N : ℝ) ^ (1 - 2 * σ) - ((N : ℝ) + 1) ^ (1 - 2 * σ)) / (2 * σ - 1)) ≤
        lam ^ 2 / (2 * σ - 1) := by
      calc _ ≤ lam ^ 2 * (1 / (2 * σ - 1)) :=
            mul_le_mul_of_nonneg_left htel_rpow (sq_nonneg lam)
        _ = lam ^ 2 / (2 * σ - 1) := mul_one_div _ _
    have htail_mul : 2 * lam * ∫ t in Ioi ((M : ℝ) + 1), f t ≤
        2 * lam * ((B / σ) * ((M : ℝ) + 1) ^ (-σ)) :=
      mul_le_mul_of_nonneg_left htail (by positivity)
    change 2 * lam * I ≤ _
    rw [show I = _ from hsplit, mul_add]
    unfold discreteEnergyFin at hfin_le
    linarith
  -- Step 4: Let `M → ∞` to drop the `(M + 1)^{-σ}` tail, then specialize `lam = (2 * σ - 1) * I`.
  have hquad : ∀ lam : ℝ, 0 ≤ lam →
      2 * lam * I ≤ discreteEnergy χ K w + lam ^ 2 / (2 * σ - 1) := by
    intro lam hlam
    have htend : Tendsto (fun M : ℕ =>
        discreteEnergy χ K w + lam ^ 2 / (2 * σ - 1) +
          2 * lam * (B / σ) * ((M : ℝ) + 1) ^ (-σ))
        atTop (𝓝 (discreteEnergy χ K w + lam ^ 2 / (2 * σ - 1) + 2 * lam * (B / σ) * 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul _ ?_)
      have hadd : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_rpow_neg_atTop hσ_pos).comp hadd
    rw [mul_zero, add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall (hquad_M lam hlam))
  let lam₀ : ℝ := (2 * σ - 1) * I
  have hlam₀ : 0 ≤ lam₀ := mul_nonneg h2σ_pos.le hI_nonneg
  have hopt := hquad lam₀ hlam₀
  have hsimp : lam₀ ^ 2 / (2 * σ - 1) = (2 * σ - 1) * I ^ 2 := by
    dsimp [lam₀]
    field_simp [h2σ_pos.ne']
    try ring
  have hsimp2 : 2 * lam₀ * I = 2 * ((2 * σ - 1) * I ^ 2) := by
    dsimp [lam₀]; ring
  rw [hsimp, hsimp2] at hopt
  have hI2 : (2 * σ - 1) * I ^ 2 ≤ discreteEnergy χ K w := by linarith
  have hρI2 : 1 ≤ ‖ρ‖ ^ 2 * I ^ 2 := by
    have hsq := pow_le_pow_left₀ zero_le_one h1_le 2
    nlinarith
  have hρ2_pos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos hρ_norm_pos
  rw [div_le_iff₀ hρ2_pos]
  nlinarith

/-- Plain `q = 1` discrete conservation with `ZeroNetDrift` implies `RiemannHypothesis`. -/
theorem rh_of_zero_drift_discrete_conservation
    (h : ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (w : ℕ → ℂ),
      ZeroNetDrift K w ∧ discreteEnergy (1 : DirichletCharacter ℂ 1) K w < ε) :
    RiemannHypothesis := by
  apply LowerLeg.riemannHypothesis_of_no_zeros_right
  intro s hs hs1 hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have hs_lt1 : s.re < 1 := lt_of_not_ge h1
    have hL : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    have hs_pos : 0 < s.re := by linarith
    have hnorm_pos : 0 < ‖s‖ := lt_of_lt_of_le hs_pos (Complex.re_le_norm s)
    have hε : 0 < (2 * s.re - 1) / ‖s‖ ^ 2 := by
      have : 0 < 2 * s.re - 1 := by linarith
      positivity
    obtain ⟨K, w, hdrift, hlt⟩ := h ((2 * s.re - 1) / ‖s‖ ^ 2) hε
    have hB : ∀ N : ℕ, 1 ≤ N →
        ‖discreteResidual (1 : DirichletCharacter ℂ 1) K w N‖ ≤
          1 + ∑ k ∈ Finset.Icc 1 K, ‖w k‖ :=
      fun N _ => norm_discreteResidual_modOne_le_of_zeroNetDrift _ K w hdrift N
    have hge := zero_exclusion_energy_bound (1 : DirichletCharacter ℂ 1) K w hB hs hs_lt1 hL
    linarith

/-- Primitive-character discrete energy conservation implies full `GeneralizedRiemannHypothesis`
(`ZeroNetDrift` is only needed when `χ = 1`, which for primitive characters occurs solely at `q = 1`). -/
theorem grh_of_discrete_conservation
    (h : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ ε : ℝ, 0 < ε → ∃ (K : ℕ) (w : ℕ → ℂ),
        (χ = 1 → ZeroNetDrift K w) ∧ discreteEnergy χ K w < ε) :
    Benchmarks.GeneralizedRiemannHypothesis := by
  apply grh_of_no_zeros_right
  intro q _ χ s hs hu hz
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hs0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by intro heq; simp [heq] at hu
  have hp_zero : χ.primitiveCharacter.LFunction s = 0 :=
    primitiveCharacter_zero χ hs0 hs1 hz
  have hnorm_pos : 0 < ‖s‖ := lt_of_lt_of_le hs0 (Complex.re_le_norm s)
  have hε : 0 < (2 * s.re - 1) / ‖s‖ ^ 2 := by
    have : 0 < 2 * s.re - 1 := by linarith
    positivity
  obtain ⟨K, w, hdrift, hlt⟩ :=
    h χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      ((2 * s.re - 1) / ‖s‖ ^ 2) hε
  have hB : ∀ N : ℕ, 1 ≤ N →
      ‖discreteResidual χ.primitiveCharacter K w N‖ ≤
        1 + (χ.conductor : ℝ) * ∑ k ∈ Finset.Icc 1 K, ‖w k‖ :=
    fun N _ => norm_discreteResidual_le_of_drift_on_one χ.primitiveCharacter K w hdrift N
  have hge := zero_exclusion_energy_bound χ.primitiveCharacter K w hB hs hu hp_zero
  linarith

/-! ### 3. Cross-Modulus Real Progression Ring Identity & Unified Real Conservation -/

/-- Untwisted real divisor-balance discrepancy `a(n) = δ_{n,1} - ∑_{k | n, k ≤ K} v(k)`. -/
def realResidualCoeff (K : ℕ) (v : ℕ → ℝ) (n : ℕ) : ℝ :=
  (if n = 1 then (1 : ℝ) else 0) - ∑ k ∈ n.divisors.filter (· ≤ K), v k

/-- Real progression residual in coprime residue class `r : (ZMod q)ˣ` up to tick `N`. -/
def progressionResidual {q : ℕ} (K : ℕ) (v : ℕ → ℝ) (r : (ZMod q)ˣ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)),
    realResidualCoeff K v n

/-- Twisting real weights `v` by `χ` turns `discreteResidual` for `N ≥ 1` into the `χ`-character
reading of `realResidualCoeff`, grouped by coprime residue classes `r : (ZMod q)ˣ`. -/
theorem discreteResidual_realTwist_eq_sum_units {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (K : ℕ) (v : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N =
      ∑ r : (ZMod q)ˣ, (progressionResidual K v r N : ℂ) * χ (r : ZMod q) := by
  classical
  have h1 : discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N =
      ∑ n ∈ Finset.Icc 1 N, (realResidualCoeff K v n : ℂ) * χ (n : ZMod q) := by
    rw [discreteResidual_eq_one_sub_divisor_sum]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
    have hone : (1 : ℂ) = ∑ n ∈ Finset.Icc 1 N,
        (if n = 1 then (1 : ℂ) else 0) * χ (n : ZMod q) := by
      have hite : ∀ n : ℕ, (if n = 1 then (1 : ℂ) else 0) * χ (n : ZMod q) =
          if n = 1 then χ (1 : ZMod q) else 0 := by
        intro n
        split_ifs with hn1
        · subst hn1; simp
        · simp
      simp_rw [hite]
      rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1 (fun _ => χ (1 : ZMod q))]
      simp [h1mem, map_one]
    have hdiv : ∑ n ∈ Finset.Icc 1 N,
        ∑ k ∈ n.divisors.filter (· ≤ K),
          ((v k : ℂ) * χ (k : ZMod q)) * χ ((n / k : ℕ) : ZMod q) =
        ∑ n ∈ Finset.Icc 1 N,
          (∑ k ∈ n.divisors.filter (· ≤ K), (v k : ℂ)) * χ (n : ZMod q) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Benchmarks.twisted_real_weight_divisor_factorization, mul_comm]
    nth_rw 1 [hone]
    rw [hdiv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [realResidualCoeff, Complex.ofReal_sub, Complex.ofReal_sum]
    split_ifs <;> simp [sub_mul]
  rw [h1]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n : ℕ => IsUnit (n : ZMod q))]
  have hnonunit : ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬ IsUnit (n : ZMod q)),
      (realResidualCoeff K v n : ℂ) * χ (n : ZMod q) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    have hnu : ¬ IsUnit (n : ZMod q) := (Finset.mem_filter.mp hn).2
    rw [MulChar.map_nonunit χ hnu, mul_zero]
  rw [hnonunit, add_zero]
  have hpart : (Finset.Icc 1 N).filter (fun n : ℕ => IsUnit (n : ZMod q)) =
      Finset.univ.biUnion (fun r : (ZMod q)ˣ =>
        (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hn, hu⟩
      exact ⟨hu.unit, hn, hu.unit_spec.symm⟩
    · rintro ⟨r, hn, hr⟩
      exact ⟨hn, hr ▸ r.isUnit⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q)ˣ))
      (fun r : (ZMod q)ˣ => (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q))) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => hne ?_
    exact Units.ext ((Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold progressionResidual
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [(Finset.mem_filter.mp hn).2]

/-- **Cross-Modulus Character Orthogonality (Parseval Identity)**:
summing `‖discreteResidual χ K w_χ N‖ ^ 2` across all `φ(q)` characters modulo `q` (`N ≥ 1`)
equals `φ(q)` times the sum of squared real progression residuals across `(ZMod q)ˣ`. -/
theorem sum_norm_sq_discreteResidual_realTwist {q : ℕ} [NeZero q]
    (K : ℕ) (v : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ χ : DirichletCharacter ℂ q,
      ‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ^ 2 =
      (q.totient : ℝ) * ∑ r : (ZMod q)ˣ,
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)),
          ((if n = 1 then (1 : ℝ) else 0) - ∑ k ∈ n.divisors.filter (· ≤ K), v k)) ^ 2 := by
  have hnormSq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    intro z
    rw [← Complex.normSq_eq_norm_sq]
    refine Complex.ext ?_ ?_
    · simp [Complex.normSq_apply]
    · simp; ring
  let S : (ZMod q)ˣ → ℝ := fun r => progressionResidual K v r N
  have hgoal_S : ∑ χ : DirichletCharacter ℂ q,
      ‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ^ 2 =
      (q.totient : ℝ) * ∑ r : (ZMod q)ˣ, (S r) ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    have hlhs : ∑ χ : DirichletCharacter ℂ q,
        ((‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ^ 2 : ℝ) : ℂ) =
        ∑ χ : DirichletCharacter ℂ q,
          ∑ r₁ : (ZMod q)ˣ, ∑ r₂ : (ZMod q)ˣ,
            ((S r₁ : ℂ) * (S r₂ : ℂ)) * (star (χ (r₁ : ZMod q)) * χ (r₂ : ZMod q)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hnormSq, discreteResidual_realTwist_eq_sum_units χ K v hN]
      change star (∑ r₁ : (ZMod q)ˣ, (S r₁ : ℂ) * χ (r₁ : ZMod q)) *
        (∑ r₂ : (ZMod q)ˣ, (S r₂ : ℂ) * χ (r₂ : ZMod q)) = _
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      have hsr : star ((S r₁ : ℂ) * χ (r₁ : ZMod q)) = (S r₁ : ℂ) * star (χ (r₁ : ZMod q)) := by
        rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [hsr]
      ring
    rw [hlhs, Finset.sum_comm]
    have hswap : ∑ r₁ : (ZMod q)ˣ, ∑ χ : DirichletCharacter ℂ q, ∑ r₂ : (ZMod q)ˣ,
        ((S r₁ : ℂ) * (S r₂ : ℂ)) * (star (χ (r₁ : ZMod q)) * χ (r₂ : ZMod q)) =
        ∑ r₁ : (ZMod q)ˣ, ∑ r₂ : (ZMod q)ˣ,
          ((S r₁ : ℂ) * (S r₂ : ℂ)) *
            ∑ χ : DirichletCharacter ℂ q, star (χ (r₁ : ZMod q)) * χ (r₂ : ZMod q) := by
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [← Finset.mul_sum]
    rw [hswap]
    have horth : ∀ r₁ r₂ : (ZMod q)ˣ,
        (∑ χ : DirichletCharacter ℂ q, star (χ (r₁ : ZMod q)) * χ (r₂ : ZMod q)) =
          if r₁ = r₂ then (q.totient : ℂ) else 0 := by
      intro r₁ r₂
      have hterm : ∀ χ : DirichletCharacter ℂ q,
          star (χ (r₁ : ZMod q)) * χ (r₂ : ZMod q) = χ ((↑(r₁⁻¹ * r₂) : ZMod q)) := by
        intro χ
        rw [MulChar.star_apply']
        have hinv_eq : χ⁻¹ (r₁ : ZMod q) = χ ((↑(r₁⁻¹) : ZMod q)) := by
          have hne : χ (r₁ : ZMod q) ≠ 0 := by
            intro hz
            have hn1 := DirichletCharacter.unit_norm_eq_one χ r₁
            simp [hz] at hn1
          apply mul_right_cancel₀ hne
          have h1 : χ⁻¹ (r₁ : ZMod q) * χ (r₁ : ZMod q) = 1 := by
            change (χ⁻¹ * χ) (r₁ : ZMod q) = 1
            rw [MulChar.inv_mul, MulChar.one_apply_coe]
          have h2 : χ ((↑(r₁⁻¹) : ZMod q)) * χ (r₁ : ZMod q) = 1 := by
            rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
          exact h1.trans h2.symm
        rw [hinv_eq, ← map_mul, ← Units.val_mul]
      simp_rw [hterm]
      rw [DirichletCharacter.sum_characters_eq ℂ ((r₁⁻¹ * r₂ : (ZMod q)ˣ) : ZMod q)]
      have heq_iff : (((r₁⁻¹ * r₂ : (ZMod q)ˣ) : ZMod q) = 1) ↔ r₁ = r₂ := by
        constructor
        · intro h
          have h1 : r₁⁻¹ * r₂ = 1 := Units.ext (by simpa using h)
          exact inv_mul_eq_one.mp h1
        · rintro rfl
          simp
      exact if_congr heq_iff rfl rfl
    simp_rw [horth]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    have hinner : ∑ r₂ : (ZMod q)ˣ,
        ((S r₁ : ℂ) * (S r₂ : ℂ)) * (if r₁ = r₂ then (q.totient : ℂ) else 0) =
        ∑ r₂ : (ZMod q)ˣ, if r₂ = r₁ then ((S r₁ : ℂ) * (S r₁ : ℂ)) * (q.totient : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      by_cases hr : r₁ = r₂
      · subst hr; simp
      · have hr' : r₂ ≠ r₁ := Ne.symm hr
        simp [hr, hr']
    rw [hinner, Finset.sum_ite_eq' Finset.univ r₁]
    simp only [Finset.mem_univ, ↓reduceIte]
    push_cast
    ring
  exact hgoal_S

/-- Finite-horizon real progression energy at modulus `q`, cutoff `K`, and horizon `M`. -/
noncomputable def progressionEnergyFin (q : ℕ) [NeZero q] (K : ℕ) (v : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∑ N ∈ Finset.Icc 1 M,
    (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))

/-- Full infinite-horizon real progression energy (purely real, `ℂ`-free). -/
noncomputable def progressionEnergy (q : ℕ) [NeZero q] (K : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑' N : ℕ, if N = 0 then 0 else
    (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))

/-- Real zero-net-drift condition `∑_{k=1}^K v(k) / k = 0`. -/
def RealZeroNetDrift (K : ℕ) (v : ℕ → ℝ) : Prop :=
  ∑ k ∈ Finset.Icc 1 K, v k / (k : ℝ) = 0

/-- Support of real weights `v` on integers coprime to `q`. -/
def CoprimeSupported (q K : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ k ∈ Finset.Icc 1 K, ¬ Nat.Coprime k q → v k = 0

/-- Coprime-supported real weights with `RealZeroNetDrift` induce `ZeroNetDrift` on the principal character. -/
theorem zeroNetDrift_principal_of_real {q : ℕ} {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) :
    ZeroNetDrift K (fun k => (v k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q)) := by
  unfold ZeroNetDrift
  have hterm : ∑ k ∈ Finset.Icc 1 K,
      ((v k : ℂ) * (1 : DirichletCharacter ℂ q) (k : ZMod q)) / (k : ℂ) =
      ∑ k ∈ Finset.Icc 1 K, ((v k / (k : ℝ) : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hck : Nat.Coprime k q
    · have hu : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hck
      rw [MulChar.one_apply hu, mul_one]
      push_cast
      rfl
    · rw [hcop k hk hck]
      simp
  rw [hterm, ← Complex.ofReal_sum, hdrift, Complex.ofReal_zero]

/-- Exact finite-horizon cross-modulus Parseval identity for `progressionEnergyFin`. -/
theorem sum_discreteEnergyFin_eq_totient_mul_progressionEnergyFin {q : ℕ} [NeZero q]
    (K : ℕ) (v : ℕ → ℝ) (M : ℕ) :
    ∑ χ : DirichletCharacter ℂ q,
      discreteEnergyFin χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) M =
      (q.totient : ℝ) * progressionEnergyFin q K v M := by
  unfold discreteEnergyFin progressionEnergyFin
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun N hN => ?_
  rw [← Finset.sum_div, sum_norm_sq_discreteResidual_realTwist K v (Finset.mem_Icc.mp hN).1,
    mul_div_assoc]
  rfl

/-- Exact infinite-horizon cross-modulus Parseval identity for `progressionEnergy`. -/
theorem sum_discreteEnergy_eq_totient_mul_progressionEnergy {q : ℕ} [NeZero q]
    {K : ℕ} {v : ℕ → ℝ} (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) :
    ∑ χ : DirichletCharacter ℂ q,
      discreteEnergy χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) =
      (q.totient : ℝ) * progressionEnergy q K v := by
  have hsum_χ : ∀ χ : DirichletCharacter ℂ q,
      Summable (fun N : ℕ => if N = 0 then (0 : ℝ) else
        ‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ^ 2 /
          ((N : ℝ) * ((N : ℝ) + 1))) := by
    intro χ
    have hd1 : χ = 1 → ZeroNetDrift K (fun k => (v k : ℂ) * χ (k : ZMod q)) := by
      intro h1
      subst h1
      exact zeroNetDrift_principal_of_real hcop hdrift
    exact summable_discreteEnergy χ K _
      (fun N _ => norm_discreteResidual_le_of_drift_on_one χ K _ hd1 N)
  unfold discreteEnergy progressionEnergy
  rw [← Summable.tsum_finsetSum (fun χ _ => hsum_χ χ), ← tsum_mul_left]
  congr 1
  ext N
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hN0 : N ≠ 0 := hNpos.ne'
    simp only [hN0, ↓reduceIte, ← Finset.sum_div]
    rw [sum_norm_sq_discreteResidual_realTwist K v hNpos, mul_div_assoc]
    rfl

/-- Individual character discrete energy is dominated by `φ(q) * progressionEnergy q K v`. -/
theorem discreteEnergy_le_totient_mul_progressionEnergy {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) :
    discreteEnergy χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) ≤
      (q.totient : ℝ) * progressionEnergy q K v := by
  rw [← sum_discreteEnergy_eq_totient_mul_progressionEnergy hcop hdrift]
  exact Finset.single_le_sum
    (fun ψ _ => discreteEnergy_nonneg ψ K (fun k => (v k : ℂ) * ψ (k : ZMod q)))
    (Finset.mem_univ χ)

/-- Nonnegativity of `progressionEnergy`. -/
theorem progressionEnergy_nonneg (q : ℕ) [NeZero q] (K : ℕ) (v : ℕ → ℝ) :
    0 ≤ progressionEnergy q K v := by
  unfold progressionEnergy
  refine tsum_nonneg fun N => ?_
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Uniform bound on squared real progression residuals across `(ZMod q)ˣ` for `N ≥ 1`
under `CoprimeSupported` and `RealZeroNetDrift`. -/
theorem sum_sq_progressionResidual_le {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 ≤
      (1 + (q : ℝ) * ∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2 := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hparseval : ∑ χ : DirichletCharacter ℂ q,
      ‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ^ 2 =
      (q.totient : ℝ) * ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 :=
    sum_norm_sq_discreteResidual_realTwist K v hN
  let B : ℝ := 1 + (q : ℝ) * ∑ k ∈ Finset.Icc 1 K, |v k|
  have hle : ∑ χ : DirichletCharacter ℂ q,
      ‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ^ 2 ≤
      (q.totient : ℝ) * B ^ 2 := by
    calc ∑ χ : DirichletCharacter ℂ q,
          ‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ^ 2
        ≤ ∑ _χ : DirichletCharacter ℂ q, B ^ 2 := by
          refine Finset.sum_le_sum fun χ _ => ?_
          have hd1 : χ = 1 → ZeroNetDrift K (fun k => (v k : ℂ) * χ (k : ZMod q)) := by
            intro h1; subst h1; exact zeroNetDrift_principal_of_real hcop hdrift
          have hnorm : ‖discreteResidual χ K (fun k => (v k : ℂ) * χ (k : ZMod q)) N‖ ≤ B := by
            refine (norm_discreteResidual_le_of_drift_on_one χ K _ hd1 N).trans ?_
            dsimp [B]
            gcongr with k _
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
          exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (Fintype.card (DirichletCharacter ℂ q) : ℝ) * B ^ 2 := by simp
      _ = (q.totient : ℝ) * B ^ 2 := by
          rw [← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  nlinarith

/-- Partial sums of the real progression energy summand over `Finset.range n` are bounded by
`progressionEnergyFin q K v M + C / (M + 1)`. -/
lemma sum_range_progressionEnergy_term_le {q : ℕ} [NeZero q] (K : ℕ) (v : ℕ → ℝ) {C : ℝ}
    (hC : ∀ N : ℕ, 1 ≤ N → ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 ≤ C)
    (M n : ℕ) :
    (∑ N ∈ Finset.range n, if N = 0 then (0 : ℝ) else
      (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))) ≤
      progressionEnergyFin q K v M + C / ((M : ℝ) + 1) := by
  let term : ℕ → ℝ := fun N => if N = 0 then 0 else
    (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (hC 1 le_rfl)
  have hterm_nonneg : ∀ N : ℕ, 0 ≤ term N := by
    intro N
    dsimp [term]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hrange_M : ∑ N ∈ Finset.range (M + 1), term N = progressionEnergyFin q K v M := by
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : term 0 = 0 := by simp [term]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN0 : N ≠ 0 := by have := (Finset.mem_Icc.mp hN).1; omega
    simp [term, hN0]
  by_cases hn : n ≤ M + 1
  · calc ∑ N ∈ Finset.range n, term N
        ≤ ∑ N ∈ Finset.range (M + 1), term N :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) (fun i _ _ => hterm_nonneg i)
      _ = progressionEnergyFin q K v M := hrange_M
      _ ≤ progressionEnergyFin q K v M + C / ((M : ℝ) + 1) := by
          have : 0 ≤ C / ((M : ℝ) + 1) := by positivity
          linarith
  · have hMn : M + 1 ≤ n := le_of_not_ge hn
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hMn
    rw [Finset.sum_range_add, hrange_M]
    gcongr
    calc ∑ j ∈ Finset.range L, term (M + 1 + j)
        ≤ ∑ j ∈ Finset.range L,
            C * ((1 : ℝ) / (((M + 1 + j : ℕ) : ℝ) * (((M + 1 + j : ℕ) : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj1 : 1 ≤ M + 1 + j := by omega
          have hj0 : M + 1 + j ≠ 0 := by omega
          dsimp [term]
          simp only [hj0, ↓reduceIte]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hC (M + 1 + j) hj1) (by positivity)
      _ = C * ∑ j ∈ Finset.range L,
            (1 : ℝ) / (((M + 1 + j : ℕ) : ℝ) * (((M + 1 + j : ℕ) : ℝ) + 1)) := by
          rw [← Finset.mul_sum]
      _ ≤ C * (1 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le M L) hC0
      _ = C / ((M : ℝ) + 1) := by ring

/-- Summability of the real `progressionEnergy` series from any uniform squared-residual bound. -/
theorem summable_progressionEnergy_of_bound {q : ℕ} [NeZero q] (K : ℕ) (v : ℕ → ℝ) {C : ℝ}
    (hC : ∀ N : ℕ, 1 ≤ N → ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 ≤ C) :
    Summable (fun N : ℕ => if N = 0 then (0 : ℝ) else
      (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))) := by
  refine summable_of_sum_range_le
    (c := progressionEnergyFin q K v 0 + C / (((0 : ℕ) : ℝ) + 1))
    (fun N => by split_ifs; exact le_rfl; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    (fun n => sum_range_progressionEnergy_term_le K v hC 0 n)

/-- Summability of `progressionEnergy` under `CoprimeSupported` and `RealZeroNetDrift`. -/
theorem summable_progressionEnergy {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) :
    Summable (fun N : ℕ => if N = 0 then (0 : ℝ) else
      (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))) :=
  summable_progressionEnergy_of_bound K v fun _ hN => sum_sq_progressionResidual_le hcop hdrift hN

/-- Monotonicity: `progressionEnergyFin` is bounded above by `progressionEnergy`. -/
theorem progressionEnergyFin_le_progressionEnergy {q : ℕ} [NeZero q] (K : ℕ) (v : ℕ → ℝ) {C : ℝ}
    (hC : ∀ N : ℕ, 1 ≤ N → ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 ≤ C) (M : ℕ) :
    progressionEnergyFin q K v M ≤ progressionEnergy q K v := by
  unfold progressionEnergy progressionEnergyFin
  have hsum := summable_progressionEnergy_of_bound K v hC
  have heq : ∑ N ∈ Finset.Icc 1 M,
      (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1)) =
      ∑ N ∈ Finset.Icc 1 M, (if N = 0 then (0 : ℝ) else
        (∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2) / ((N : ℝ) * ((N : ℝ) + 1))) := by
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN0 : N ≠ 0 := by have := (Finset.mem_Icc.mp hN).1; omega
    simp [hN0]
  rw [heq]
  exact hsum.sum_le_tsum (Finset.Icc 1 M) fun N _ => by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Unconditional polynomial tail bound for real `progressionEnergy` via exact telescoping. -/
theorem progressionEnergy_le_fin_add_tail {q : ℕ} [NeZero q] (K : ℕ) (v : ℕ → ℝ) {C : ℝ}
    (hC : ∀ N : ℕ, 1 ≤ N → ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 ≤ C) (M : ℕ) :
    progressionEnergy q K v ≤ progressionEnergyFin q K v M + C / ((M : ℝ) + 1) := by
  unfold progressionEnergy
  refine Real.tsum_le_of_sum_range_le
    (fun N => by split_ifs; exact le_rfl; exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    (fun n => sum_range_progressionEnergy_term_le K v hC M n)

/-- Exact baseline calibration: empty weights (`K = 0`, `v = 0`) have `progressionEnergy q 0 0 = 1`
for every nonzero modulus `q`. -/
theorem progressionEnergy_zero_eq_one {q : ℕ} [NeZero q] :
    progressionEnergy q 0 (fun _ => 0) = 1 := by
  have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsq_eq_one : ∀ N : ℕ, 1 ≤ N →
      ∑ r : (ZMod q)ˣ, (progressionResidual 0 (fun _ => 0) r N) ^ 2 = 1 := by
    intro N hN
    have hp : ∑ χ : DirichletCharacter ℂ q,
        ‖discreteResidual χ 0 (fun k => ((0 : ℝ) : ℂ) * χ (k : ZMod q)) N‖ ^ 2 =
        (q.totient : ℝ) * ∑ r : (ZMod q)ˣ, (progressionResidual 0 (fun _ => 0) r N) ^ 2 :=
      sum_norm_sq_discreteResidual_realTwist 0 (fun _ => 0) hN
    have hlhs : ∑ χ : DirichletCharacter ℂ q,
        ‖discreteResidual χ 0 (fun k => ((0 : ℝ) : ℂ) * χ (k : ZMod q)) N‖ ^ 2 =
        (q.totient : ℝ) := by
      have h1 : ∀ χ : DirichletCharacter ℂ q,
          ‖discreteResidual χ 0 (fun k => ((0 : ℝ) : ℂ) * χ (k : ZMod q)) N‖ ^ 2 = 1 := by
        intro χ
        simp [discreteResidual]
      simp_rw [h1]
      rw [Finset.sum_const, nsmul_one, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    nlinarith
  have hC : ∀ N : ℕ, 1 ≤ N →
      ∑ r : (ZMod q)ˣ, (progressionResidual 0 (fun _ => 0) r N) ^ 2 ≤ 1 :=
    fun N hN => (hsq_eq_one N hN).le
  have hle : progressionEnergy q 0 (fun _ => 0) ≤ 1 := by
    have htail := progressionEnergy_le_fin_add_tail 0 (fun _ => 0) hC 0
    simpa [progressionEnergyFin] using htail
  have hfin_eq : ∀ M : ℕ,
      progressionEnergyFin q 0 (fun _ => 0) M = 1 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => simp [progressionEnergyFin]
    | succ M ih =>
      unfold progressionEnergyFin at ih ⊢
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1), ih, hsq_eq_one (M + 1) (by omega)]
      have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (M : ℝ) + 1 + 1 := by positivity
      push_cast
      field_simp [h1.ne', h2.ne']
      ring
  have hge : 1 ≤ progressionEnergy q 0 (fun _ => 0) := by
    have htend : Tendsto (fun M : ℕ => 1 - (1 : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [sub_zero] at htend
    refine le_of_tendsto htend (Eventually.of_forall fun M => ?_)
    rw [← hfin_eq M]
    exact progressionEnergyFin_le_progressionEnergy 0 (fun _ => 0) hC M
  exact le_antisymm hle hge

/-- Baseline calibration inequality: `progressionEnergy q 0 0 ≤ 1`. -/
theorem progressionEnergy_zero_le_one {q : ℕ} [NeZero q] :
    progressionEnergy q 0 (fun _ => 0) ≤ 1 :=
  progressionEnergy_zero_eq_one.le

/-- Explicit `q = 1`, `K = 2` zero-drift Möbius-pair real weight (`v 1 = 1`, `v 2 = -2`)
strictly breaking the unit baseline (`progressionEnergy 1 2 v ≤ 5 / 12 < 1 / 2`). -/
def moebiusPairWeight (k : ℕ) : ℝ :=
  if k = 1 then 1 else if k = 2 then -2 else 0

theorem progressionEnergy_modOne_moebiusPair_le :
    CoprimeSupported 1 2 moebiusPairWeight ∧
      RealZeroNetDrift 2 moebiusPairWeight ∧
      progressionEnergy 1 2 moebiusPairWeight ≤ 5 / 12 := by
  have hcop : CoprimeSupported 1 2 moebiusPairWeight :=
    fun k _ h => False.elim (h (Nat.coprime_one_right k))
  have hdrift : RealZeroNetDrift 2 moebiusPairWeight := by
    unfold RealZeroNetDrift moebiusPairWeight
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    norm_num
  refine ⟨hcop, hdrift, ?_⟩
  let χ₁ : DirichletCharacter ℂ 1 := 1
  let w₁ : ℕ → ℂ := fun k => (moebiusPairWeight k : ℂ) * χ₁ (k : ZMod 1)
  have hres : ∀ N : ℕ, discreteResidual χ₁ 2 w₁ N = ((1 - (N % 2 : ℕ) : ℝ) : ℂ) := by
    intro N
    unfold discreteResidual w₁ moebiusPairWeight
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), LowerLeg.dirichletChar_one_apply, Nat.div_one]
    have hdiv : (N : ℂ) = 2 * ((N / 2 : ℕ) : ℂ) + ((N % 2 : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod N 2).symm
    linear_combination hdiv
  have hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ₁ 2 w₁ N‖ ≤ 1 := by
    intro N _
    rw [hres N, Complex.norm_real, Real.norm_eq_abs]
    have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  have hfin : discreteEnergyFin χ₁ 2 w₁ 3 = 1 / 6 := by
    unfold discreteEnergyFin
    rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
      hres 1, hres 2, hres 3]
    norm_num
  have htail := discreteEnergy_le_fin_add_tail χ₁ 2 w₁ hB 3
  rw [hfin] at htail
  have hparseval := sum_discreteEnergy_eq_totient_mul_progressionEnergy hcop hdrift
  have huniv : (Finset.univ : Finset (DirichletCharacter ℂ 1)) = {χ₁} := by
    ext χ
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim χ χ₁
  rw [huniv, Finset.sum_singleton, Nat.totient_one, Nat.cast_one, one_mul] at hparseval
  linarith

/-- **Cross-Modulus Real Progression Sufficiency for GRH & RH**:
if for every nonzero modulus `q` (`q ≥ 1`) and `ε > 0`, coprime-supported zero-drift real weights `v`
achieve `progressionEnergy q K v < ε`, then BOTH `GeneralizedRiemannHypothesis` and
`RiemannHypothesis` hold unconditionally. -/
theorem grh_of_real_progression_conservation
    (h : ∀ (q : ℕ) [NeZero q], ∀ ε : ℝ, 0 < ε →
      ∃ (K : ℕ) (v : ℕ → ℝ),
        CoprimeSupported q K v ∧ RealZeroNetDrift K v ∧ progressionEnergy q K v < ε) :
    Benchmarks.GeneralizedRiemannHypothesis ∧ RiemannHypothesis := by
  have hgrh : Benchmarks.GeneralizedRiemannHypothesis := by
    apply grh_of_discrete_conservation
    intro q _ χ _ ε hε
    have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
    have htot_pos : (0 : ℝ) < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hq1
    obtain ⟨K, v, hcop, hdrift, hlt⟩ := h q (ε / (q.totient : ℝ)) (div_pos hε htot_pos)
    refine ⟨K, fun k => (v k : ℂ) * χ (k : ZMod q), ?_, ?_⟩
    · intro h1
      subst h1
      exact zeroNetDrift_principal_of_real hcop hdrift
    · calc discreteEnergy χ K (fun k => (v k : ℂ) * χ (k : ZMod q))
          ≤ (q.totient : ℝ) * progressionEnergy q K v :=
            discreteEnergy_le_totient_mul_progressionEnergy χ hcop hdrift
        _ < (q.totient : ℝ) * (ε / (q.totient : ℝ)) :=
            mul_lt_mul_of_pos_left hlt htot_pos
        _ = ε := mul_div_cancel₀ ε htot_pos.ne'
  exact ⟨hgrh, Benchmarks.rh_of_generalized_riemann_hypothesis hgrh⟩

/-! ### 4. Sharp `q`-Independent Progression Lane Bound & Finite-Window GRH Reduction (`ℂ`-Free) -/

/-- Count of multipliers `m ∈ [1, N / k]` landing in residue class `r` after multiplication by `k`. -/
def laneCount (q k : ℕ) (r : (ZMod q)ˣ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 (N / k)).filter (fun m : ℕ => (k * m : ZMod q) = (r : ZMod q))).card

/-- Purely real (`ℂ`-free) progression lane expansion of `progressionResidual` for `N ≥ 1`. -/
theorem progressionResidual_eq_sub_sum_laneCount {q : ℕ} (K : ℕ) (v : ℕ → ℝ)
    (r : (ZMod q)ˣ) {N : ℕ} (hN : 1 ≤ N) :
    progressionResidual K v r N =
      (if r = 1 then 1 else 0) -
        ∑ k ∈ Finset.Icc 1 K, v k * (laneCount q k r N : ℝ) := by
  classical
  unfold progressionResidual realResidualCoeff
  rw [Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_ite_eq' ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q))) 1]
    have hmem : (1 ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q))) ↔
        r = 1 := by
      simp only [Finset.mem_filter, Finset.mem_Icc, le_rfl, hN, and_self, true_and, Nat.cast_one]
      constructor
      · intro h
        exact Units.ext (h.symm.trans Units.val_one.symm)
      · rintro rfl
        exact Units.val_one.symm
    exact if_congr hmem rfl rfl
  · have hrhs : ∑ k ∈ Finset.Icc 1 K, v k * (laneCount q k r N : ℝ) =
        ∑ k ∈ Finset.Icc 1 K,
          ∑ _m ∈ (Finset.Icc 1 (N / k)).filter (fun m : ℕ => (k * m : ZMod q) = (r : ZMod q)),
            v k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold laneCount
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hrhs,
      ← Finset.sum_sigma ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)))
        (fun n => n.divisors.filter (· ≤ K)) (fun p => v p.2),
      ← Finset.sum_sigma (Finset.Icc 1 K)
        (fun k => (Finset.Icc 1 (N / k)).filter (fun m : ℕ => (k * m : ZMod q) = (r : ZMod q)))
        (fun p => v p.1)]
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨⟨hn1, hnN⟩, hnr⟩, ⟨hdvd, _⟩, hkK⟩ := hp
      have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hdvd hn1
      refine ⟨⟨hkpos, hkK⟩, ⟨Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hkpos, Nat.div_le_div_right hnN⟩, ?_⟩
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, hnr]
    · rintro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hk1, hkK⟩, ⟨⟨hm1, hmN⟩, hkmr⟩⟩ := hp
      have hkm_pos : 0 < k * m := Nat.mul_pos (by omega) (by omega)
      refine ⟨⟨⟨hkm_pos, ?_⟩, ?_⟩, ⟨dvd_mul_right k m, hkm_pos.ne'⟩, hkK⟩
      · calc k * m ≤ k * (N / k) := Nat.mul_le_mul_left k hmN
          _ ≤ N := Nat.mul_div_le N k
      · rw [Nat.cast_mul, hkmr]
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
      ext <;> simp [Nat.mul_div_cancel' hp.2.1.1]
    · rintro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hkpos : 0 < k := by omega
      ext <;> simp [Nat.mul_div_cancel_left m hkpos]
    · rintro ⟨_n, _k⟩ _
      rfl

/-- Unconditional (`∀ N : ℕ`, including `N = 0`) `ℂ`-free progression lane expansion of
`progressionResidual` in terms of `laneCount`. -/
theorem progressionResidual_eq_ite_sub_sum_laneCount {q : ℕ} (K : ℕ) (v : ℕ → ℝ)
    (r : (ZMod q)ˣ) (N : ℕ) :
    progressionResidual K v r N =
      (if 1 ≤ N ∧ r = 1 then 1 else 0) -
        ∑ k ∈ Finset.Icc 1 K, v k * (laneCount q k r N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have h0 : ∀ k : ℕ, laneCount q k r 0 = 0 := fun _ => by simp [laneCount]
    simp [progressionResidual, h0]
  · rw [progressionResidual_eq_sub_sum_laneCount K v r hNpos]
    have h1 : (1 ≤ N ∧ r = 1) ↔ r = 1 := ⟨And.right, fun hr => ⟨hNpos, hr⟩⟩
    rw [if_congr h1 rfl rfl]

/-- Every consecutive interval `[1, M]` hits any single residue class `x₀ : ZMod q` between
`M / q` and `M / q + 1` times (`ℂ`-free). -/
private lemma card_Icc_filter_zmod_eq_bounds {q : ℕ} [NeZero q] (x₀ : ZMod q) (M : ℕ) :
    M / q ≤ ((Finset.Icc 1 M).filter (fun m : ℕ => (m : ZMod q) = x₀)).card ∧
      ((Finset.Icc 1 M).filter (fun m : ℕ => (m : ZMod q) = x₀)).card ≤ M / q + 1 := by
  classical
  have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  let ind : ZMod q → ℕ := fun x => if x = x₀ then 1 else 0
  have hshift_range : ∀ a : ℕ,
      ∑ j ∈ Finset.range q, ind ((a + j : ℕ) : ZMod q) =
        ∑ j ∈ Finset.range q, ind (j : ZMod q) := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      have h1 := Finset.sum_range_succ (fun j => ind ((a + j : ℕ) : ZMod q)) q
      have h2 := Finset.sum_range_succ' (fun j => ind ((a + j : ℕ) : ZMod q)) q
      have hper : ind ((a + q : ℕ) : ZMod q) = ind ((a + 0 : ℕ) : ZMod q) := by
        congr 1
        simp
      have hsh : (∑ j ∈ Finset.range q, ind ((a + 1 + j : ℕ) : ZMod q)) =
          ∑ j ∈ Finset.range q, ind ((a + (j + 1) : ℕ) : ZMod q) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 2
        omega
      rw [hsh]
      have heq : (∑ j ∈ Finset.range q, ind ((a + (j + 1) : ℕ) : ZMod q)) +
          ind ((a + 0 : ℕ) : ZMod q) =
          (∑ j ∈ Finset.range q, ind ((a + j : ℕ) : ZMod q)) +
            ind ((a + q : ℕ) : ZMod q) :=
        h2.symm.trans h1
      rw [hper] at heq
      exact (add_right_cancel heq).trans ih
  have hrange_one : ∑ j ∈ Finset.range q, ind (j : ZMod q) = 1 := by
    have hbij : ∑ j ∈ Finset.range q, ind (j : ZMod q) = ∑ x : ZMod q, ind x := by
      refine Finset.sum_nbij' (fun j => (j : ZMod q)) ZMod.val ?_ ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
      · intro j hj; exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)
      · intro x _; exact ZMod.natCast_zmod_val x
      · intro _ _; rfl
    rw [hbij]
    dsimp [ind]
    rw [Finset.sum_ite_eq' Finset.univ x₀]
    simp
  have hcard_eq : ∀ L : ℕ,
      ((Finset.Icc 1 L).filter (fun m : ℕ => (m : ZMod q) = x₀)).card =
        ∑ m ∈ Finset.Icc 1 L, ind (m : ZMod q) := by
    intro L
    dsimp [ind]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hMq : M < q
    · have hdiv0 : M / q = 0 := Nat.div_eq_of_lt hMq
      rw [hdiv0]
      refine ⟨Nat.zero_le _, ?_⟩
      rw [zero_add, Finset.card_le_one]
      intro m₁ hm₁ m₂ hm₂
      have hm₁_lt : m₁ < q := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).2 hMq
      have hm₂_lt : m₂ < q := lt_of_le_of_lt (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).2 hMq
      have heq : (m₁ : ZMod q) = (m₂ : ZMod q) :=
        (Finset.mem_filter.mp hm₁).2.trans (Finset.mem_filter.mp hm₂).2.symm
      calc m₁ = (m₁ : ZMod q).val := (ZMod.val_natCast_of_lt hm₁_lt).symm
        _ = (m₂ : ZMod q).val := congrArg ZMod.val heq
        _ = m₂ := ZMod.val_natCast_of_lt hm₂_lt
    · have hqM : q ≤ M := le_of_not_gt hMq
      have hstep_card :
          ((Finset.Icc 1 M).filter (fun m : ℕ => (m : ZMod q) = x₀)).card =
            ((Finset.Icc 1 (M - q)).filter (fun m : ℕ => (m : ZMod q) = x₀)).card + 1 := by
        rw [hcard_eq M, hcard_eq (M - q)]
        have hI1 : Finset.Icc 1 M = Finset.Ico 1 (M + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        have hI2 : Finset.Icc 1 (M - q) = Finset.Ico 1 (M - q + 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        rw [hI1, hI2, ← Finset.sum_Ico_consecutive (fun m => ind (m : ZMod q))
          (by omega : 1 ≤ M - q + 1) (by omega : M - q + 1 ≤ M + 1)]
        congr 1
        rw [Finset.sum_Ico_eq_sum_range, show M + 1 - (M - q + 1) = q by omega,
          hshift_range (M - q + 1), hrange_one]
      have hstep_div : M / q = (M - q) / q + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hqM]
        exact Nat.add_div_right (M - q) hqpos
      obtain ⟨hlo, hhi⟩ := ih (M - q) (Nat.sub_lt (by omega) hqpos)
      omega

/-- Exact two-sided integer bracketing of `laneCount q k r N` when `Nat.Coprime k q`:
multiplication by `(k : ZMod q)` is a bijection on `ZMod q`, so `laneCount` lies in
`[N / (k * q), N / (k * q) + 1]`. -/
theorem laneCount_bounds {q k : ℕ} [NeZero q] (hcop : Nat.Coprime k q)
    (r : (ZMod q)ˣ) (N : ℕ) :
    N / (k * q) ≤ laneCount q k r N ∧ laneCount q k r N ≤ N / (k * q) + 1 := by
  have hu : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hcop
  let uk : (ZMod q)ˣ := hu.unit
  let x₀ : ZMod q := ((uk⁻¹ * r : (ZMod q)ˣ) : ZMod q)
  have hfilt : (Finset.Icc 1 (N / k)).filter (fun m : ℕ => (k * m : ZMod q) = (r : ZMod q)) =
      (Finset.Icc 1 (N / k)).filter (fun m : ℕ => (m : ZMod q) = x₀) := by
    refine Finset.filter_congr fun m _ => ?_
    constructor
    · intro h
      rw [← hu.unit_spec] at h
      calc (m : ZMod q) = (((uk⁻¹ * uk : (ZMod q)ˣ) : ZMod q)) * (m : ZMod q) := by simp
        _ = ((uk⁻¹ : (ZMod q)ˣ) : ZMod q) * ((uk : ZMod q) * (m : ZMod q)) := by
            rw [Units.val_mul, mul_assoc]
        _ = x₀ := by rw [h, ← Units.val_mul]
    · intro h
      rw [← hu.unit_spec, h]
      calc (uk : ZMod q) * (((uk⁻¹ * r : (ZMod q)ˣ) : ZMod q)) =
          (((uk * (uk⁻¹ * r) : (ZMod q)ˣ) : ZMod q)) := (Units.val_mul _ _).symm
        _ = (r : ZMod q) := by simp
  unfold laneCount
  rw [hfilt, ← Nat.div_div_eq_div_mul N k q]
  exact card_Icc_filter_zmod_eq_bounds x₀ (N / k)

/-- Unconditional unit-error discrepancy bound `|laneCount q k r N - N / (k * q)| ≤ 1`
for coprime multipliers `Nat.Coprime k q` (`ℂ`-free). -/
theorem abs_laneCount_sub_div_le_one {q k : ℕ} [NeZero q] (hcop : Nat.Coprime k q)
    (r : (ZMod q)ˣ) (N : ℕ) :
    |(laneCount q k r N : ℝ) - (N : ℝ) / ((k : ℝ) * (q : ℝ))| ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [laneCount]
  · have hqpos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hkq_pos : 0 < k * q := Nat.mul_pos hkpos hqpos
    have hkq_ne : ((k * q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hkq_pos.ne'
    obtain ⟨hlo, hhi⟩ := laneCount_bounds hcop r N
    have hlo_r : ((N / (k * q) : ℕ) : ℝ) ≤ (laneCount q k r N : ℝ) := by exact_mod_cast hlo
    have hhi_r : (laneCount q k r N : ℝ) ≤ ((N / (k * q) : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
    have hdiv_eq : (N : ℝ) / ((k : ℝ) * (q : ℝ)) =
        ((N / (k * q) : ℕ) : ℝ) + ((N % (k * q) : ℕ) : ℝ) / ((k * q : ℕ) : ℝ) := by
      have hnat : ((k * q : ℕ) : ℝ) * ((N / (k * q) : ℕ) : ℝ) + ((N % (k * q) : ℕ) : ℝ) =
          (N : ℝ) := by exact_mod_cast Nat.div_add_mod N (k * q)
      have hcast : (k : ℝ) * (q : ℝ) = ((k * q : ℕ) : ℝ) := by push_cast; rfl
      rw [hcast]
      field_simp [hkq_ne]
      linear_combination hnat.symm
    have hrem0 : 0 ≤ ((N % (k * q) : ℕ) : ℝ) / ((k * q : ℕ) : ℝ) := by positivity
    have hrem1 : ((N % (k * q) : ℕ) : ℝ) / ((k * q : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hkq_pos)]
      exact_mod_cast (Nat.mod_lt N hkq_pos).le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Residue-Class-Refined `q`-Independent Lane Bound (`ℂ`-Free)**:
under `CoprimeSupported q K v` and `RealZeroNetDrift K v`, non-unit lanes (`r ≠ 1`) satisfy
`|progressionResidual K v r N| ≤ ∑_{k=1}^K |v k|` without a `+ 1` delta term, while `r = 1`
satisfies `|progressionResidual K v 1 N| ≤ 1 + ∑_{k=1}^K |v k|`. -/
theorem abs_progressionResidual_le_ite {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v)
    (r : (ZMod q)ˣ) (N : ℕ) :
    |progressionResidual K v r N| ≤
      (if r = 1 then 1 else 0) + ∑ k ∈ Finset.Icc 1 K, |v k| := by
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K, |v k| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hite_nonneg : (0 : ℝ) ≤ if r = 1 then 1 else 0 := by
    split_ifs <;> norm_num
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp only [progressionResidual, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0),
      Finset.filter_empty, Finset.sum_empty, abs_zero]
    linarith
  · rw [progressionResidual_eq_sub_sum_laneCount K v r hNpos]
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q)).ne'
    let err : ℕ → ℝ := fun k => (laneCount q k r N : ℝ) - (N : ℝ) / ((k : ℝ) * (q : ℝ))
    have hdecomp : ∑ k ∈ Finset.Icc 1 K, v k * (laneCount q k r N : ℝ) =
        ∑ k ∈ Finset.Icc 1 K, v k * err k := by
      have hsplit : ∑ k ∈ Finset.Icc 1 K, v k * (laneCount q k r N : ℝ) =
          (∑ k ∈ Finset.Icc 1 K, ((N : ℝ) / (q : ℝ)) * (v k / (k : ℝ))) +
            ∑ k ∈ Finset.Icc 1 K, v k * err k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_ne : (k : ℝ) ≠ 0 := by
          exact_mod_cast (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega)
        dsimp [err]
        field_simp [hq_ne, hk_ne]
        ring
      rw [hsplit, ← Finset.mul_sum, hdrift, mul_zero, zero_add]
    rw [hdecomp]
    have hlead : |(if r = 1 then (1 : ℝ) else 0)| = if r = 1 then 1 else 0 := by
      split_ifs <;> norm_num
    calc |(if r = 1 then (1 : ℝ) else 0) - ∑ k ∈ Finset.Icc 1 K, v k * err k|
        ≤ |(if r = 1 then (1 : ℝ) else 0)| + |∑ k ∈ Finset.Icc 1 K, v k * err k| :=
          abs_sub _ _
      _ ≤ (if r = 1 then 1 else 0) + ∑ k ∈ Finset.Icc 1 K, |v k * err k| := by
          rw [hlead]
          exact add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (if r = 1 then 1 else 0) + ∑ k ∈ Finset.Icc 1 K, |v k| := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_)
          by_cases hck : Nat.Coprime k q
          · rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_laneCount_sub_div_le_one hck r N)
          · rw [hcop k hk hck, zero_mul, abs_zero]

/-- **Sharp `q`-Independent Progression Lane Bound (`ℂ`-Free)**:
under `CoprimeSupported q K v` and `RealZeroNetDrift K v`, every progression residual
`progressionResidual K v r N` is bounded in absolute value by `1 + ∑_{k=1}^K |v k|`,
completely independently of the modulus `q`. -/
theorem abs_progressionResidual_le {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v)
    (r : (ZMod q)ˣ) (N : ℕ) :
    |progressionResidual K v r N| ≤ 1 + ∑ k ∈ Finset.Icc 1 K, |v k| := by
  refine (abs_progressionResidual_le_ite hcop hdrift r N).trans ?_
  have hite : (if r = 1 then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  linarith

/-- **Baseline-Exact Squared Progression Residual Bound (`ℂ`-Free)**:
separating `r = 1` from the `φ(q) - 1` non-unit residue classes gives
`∑_r (progressionResidual K v r N)^2 ≤ (1 + ∑ |v k|)^2 + (φ(q) - 1) * (∑ |v k|)^2`,
which recovers the exact unit bound `1` at `v = 0` without complex characters. -/
theorem sum_sq_progressionResidual_le_sharp {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) (N : ℕ) :
    ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 ≤
      (1 + ∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2 +
        ((q.totient : ℝ) - 1) * (∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2 := by
  let S : ℝ := ∑ k ∈ Finset.Icc 1 K, |v k|
  calc ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2
      ≤ ∑ r : (ZMod q)ˣ, ((if r = 1 then (1 : ℝ) else 0) + S) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← sq_abs (progressionResidual K v r N)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_progressionResidual_le_ite hcop hdrift r N) 2
    _ = ∑ r : (ZMod q)ˣ, (S ^ 2 + if r = 1 then 1 + 2 * S else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
    _ = (q.totient : ℝ) * S ^ 2 + (1 + 2 * S) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
          nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ (1 : (ZMod q)ˣ)]
        simp
    _ = (1 + S) ^ 2 + ((q.totient : ℝ) - 1) * S ^ 2 := by ring

/-- **Linear-in-`φ(q)` Squared Progression Residual Bound (`ℂ`-Free)**:
summing `(progressionResidual K v r N)^2` across all `r : (ZMod q)ˣ` improves the
character-mediated `(1 + q * ∑ |v k|)^2` bound to `φ(q) * (1 + ∑ |v k|)^2`. -/
theorem sum_sq_progressionResidual_le_totient_mul {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) (N : ℕ) :
    ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2 ≤
      (q.totient : ℝ) * (1 + ∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2 := by
  have htot_ge : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hS_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K, |v k| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsharp := sum_sq_progressionResidual_le_sharp hcop hdrift N
  nlinarith

/-- **Finite-Window Real Progression Sufficiency for GRH & RH**:
if for every nonzero modulus `q` and `0 < ε ≤ 1`, coprime-supported zero-drift real weights `v`
and a finite horizon `M` satisfy the linear-in-`φ(q)` tail bound
`φ(q) * (1 + ∑_{k=1}^K |v k|)^2 / (M + 1) ≤ ε / 2` and `progressionEnergyFin q K v M < ε / 2`,
then BOTH `GeneralizedRiemannHypothesis` and `RiemannHypothesis` hold unconditionally. -/
theorem grh_of_finite_window_progression_conservation
    (h : ∀ (q : ℕ) [NeZero q], ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (K : ℕ) (v : ℕ → ℝ) (M : ℕ),
        CoprimeSupported q K v ∧
          RealZeroNetDrift K v ∧
          (q.totient : ℝ) * (1 + ∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2 / ((M : ℝ) + 1) ≤ ε / 2 ∧
          progressionEnergyFin q K v M < ε / 2) :
    Benchmarks.GeneralizedRiemannHypothesis ∧ RiemannHypothesis := by
  apply grh_of_real_progression_conservation
  intro q _ ε hε
  by_cases hlarge : 1 < ε
  · refine ⟨0, fun _ => 0, fun _ _ _ => rfl, ?_, ?_⟩
    · simp [RealZeroNetDrift]
    · rw [progressionEnergy_zero_eq_one]
      exact hlarge
  · obtain ⟨K, v, M, hcop, hdrift, htail, hfin⟩ := h q ε hε (le_of_not_gt hlarge)
    refine ⟨K, v, hcop, hdrift, ?_⟩
    have hbound := progressionEnergy_le_fin_add_tail K v
      (fun N _ => sum_sq_progressionResidual_le_totient_mul hcop hdrift N) M
    linarith

/-- Explicit `Nat.ceil` horizon specialization of `grh_of_finite_window_progression_conservation`
at `M = ⌈2 * φ(q) * (1 + ∑_{k=1}^K |v k|)^2 / ε⌉₊`. -/
theorem grh_of_ceil_window_progression_conservation
    (h : ∀ (q : ℕ) [NeZero q], ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (K : ℕ) (v : ℕ → ℝ),
        CoprimeSupported q K v ∧
          RealZeroNetDrift K v ∧
          progressionEnergyFin q K v
            ⌈2 * (q.totient : ℝ) * (1 + ∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2 / ε⌉₊ < ε / 2) :
    Benchmarks.GeneralizedRiemannHypothesis ∧ RiemannHypothesis := by
  apply grh_of_finite_window_progression_conservation
  intro q _ ε hε hε1
  obtain ⟨K, v, hcop, hdrift, hfin⟩ := h q ε hε hε1
  let C : ℝ := (q.totient : ℝ) * (1 + ∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2
  let M : ℕ := ⌈2 * C / ε⌉₊
  refine ⟨K, v, M, hcop, hdrift, ?_, ?_⟩
  · have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hceil : 2 * C / ε ≤ (M : ℝ) := Nat.le_ceil _
    have hle : 2 * C / ε ≤ (M : ℝ) + 1 := by linarith
    have hmul : 2 * C ≤ ((M : ℝ) + 1) * ε := (div_le_iff₀ hε).mp hle
    rw [div_le_iff₀ hM_pos]
    linarith
  · simpa only [C, M, mul_assoc] using hfin

/-! ### 5. Farey Diagonal Coordinates (`fareyCoord`) & Double-Zero-Mode Algebra -/

/-- Real Möbius divisor cancellation `∑_{d | n} μ(d) = δ_{n, 1}`. -/
private lemma sum_moebius_divisors_real (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      if n = 1 then 1 else 0 := by
  have hmoeb_int : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) =
      if n = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using hmul
  rw [← Int.cast_sum, hmoeb_int]
  split_ifs <;> simp

/-- Farey diagonal coordinate `G_d = ∑_{m=1}^{⌊K/d⌋} v(d * m) / m`. -/
noncomputable def fareyCoord (K : ℕ) (v : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else ∑ m ∈ Finset.Icc 1 (K / d), v (d * m) / (m : ℝ)

/-- Inverse Möbius reconstruction `v_k = ∑_{m=1}^{⌊K/k⌋} (μ(m) / m) * G(k * m)` on `1 ≤ k ≤ K`. -/
noncomputable def weightOfFarey (K : ℕ) (G : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 ∨ K < k then 0 else
    ∑ m ∈ Finset.Icc 1 (K / k),
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) / (m : ℝ) * G (k * m)

/-- Exact finite Möbius left-inverse identity: `weightOfFarey` reconstructs `v k` on `1 ≤ k ≤ K`. -/
theorem weightOfFarey_fareyCoord (K : ℕ) (v : ℕ → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    weightOfFarey K (fareyCoord K v) k = v k := by
  have hkpos : 0 < k := by omega
  have hk0 : ¬ (k = 0 ∨ K < k) := by omega
  unfold weightOfFarey
  rw [ite_eq_right hk0]
  have hinner : ∑ m ∈ Finset.Icc 1 (K / k),
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) / (m : ℝ) * fareyCoord K v (k * m) =
      ∑ m ∈ Finset.Icc 1 (K / k),
        ∑ j ∈ Finset.Icc 1 (K / (k * m)),
          ((ArithmeticFunction.moebius m : ℤ) : ℝ) * (v (k * (m * j)) / ((m * j : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hkm0 : k * m ≠ 0 := (Nat.mul_pos hkpos hmpos).ne'
    unfold fareyCoord
    rw [ite_eq_right hkm0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mul_assoc, Nat.cast_mul]
    ring
  rw [hinner,
    ← Finset.sum_sigma (Finset.Icc 1 (K / k)) (fun m => Finset.Icc 1 (K / (k * m)))
      (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) *
        (v (k * (p.1 * p.2)) / ((p.1 * p.2 : ℕ) : ℝ)))]
  have hbij : (∑ p ∈ (Finset.Icc 1 (K / k)).sigma (fun m => Finset.Icc 1 (K / (k * m))),
      ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) *
        (v (k * (p.1 * p.2)) / ((p.1 * p.2 : ℕ) : ℝ))) =
      ∑ p ∈ (Finset.Icc 1 (K / k)).sigma (fun n => n.divisors),
        ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) * (v (k * p.1) / (p.1 : ℝ)) := by
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hm1, _⟩, ⟨hj1, hjK⟩⟩ := hp
      have hmj_pos : 0 < m * j := Nat.mul_pos hm1 hj1
      have hkmj : k * (m * j) ≤ K := by
        rw [← Nat.mul_assoc]
        calc (k * m) * j ≤ (k * m) * (K / (k * m)) := Nat.mul_le_mul_left (k * m) hjK
          _ ≤ K := Nat.mul_div_le K (k * m)
      refine ⟨⟨hmj_pos, ?_⟩, dvd_mul_right m j, hmj_pos.ne'⟩
      calc m * j = (k * (m * j)) / k := (Nat.mul_div_cancel_left (m * j) hkpos).symm
        _ ≤ K / k := Nat.div_le_div_right hkmj
    · rintro ⟨n, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnK⟩, hdvd, _⟩ := hp
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hdvd hn1
      have hkn : k * n ≤ K := by
        calc k * n ≤ k * (K / k) := Nat.mul_le_mul_left k hnK
          _ ≤ K := Nat.mul_div_le K k
      refine ⟨⟨hmpos, (Nat.le_of_dvd hn1 hdvd).trans hnK⟩,
        Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hmpos, ?_⟩
      calc n / m = ((k * m) * (n / m)) / (k * m) :=
            (Nat.mul_div_cancel_left (n / m) (Nat.mul_pos hkpos hmpos)).symm
        _ = (k * n) / (k * m) := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hdvd]
        _ ≤ K / (k * m) := Nat.div_le_div_right hkn
    · rintro ⟨m, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hmpos : 0 < m := hp.1.1
      ext <;> simp [Nat.mul_div_cancel_left j hmpos]
    · rintro ⟨n, m⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      ext <;> simp [Nat.mul_div_cancel' hp.2.1]
    · rintro ⟨_m, _j⟩ _
      rfl
  rw [hbij, Finset.sum_sigma]
  have hcollapse : ∑ n ∈ Finset.Icc 1 (K / k),
      ∑ m ∈ n.divisors, ((ArithmeticFunction.moebius m : ℤ) : ℝ) * (v (k * n) / (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 (K / k), (if n = 1 then v k else 0) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul, sum_moebius_divisors_real n]
    split_ifs with hn1
    · subst hn1; simp
    · simp
  rw [hcollapse, Finset.sum_ite_eq' (Finset.Icc 1 (K / k)) 1]
  have h1mem : 1 ∈ Finset.Icc 1 (K / k) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hkK hkpos⟩
  simp [h1mem]

/-- Exact finite Möbius right-inverse identity: `fareyCoord` of `weightOfFarey` recovers `G d`
on `1 ≤ d ≤ K`. -/
theorem fareyCoord_weightOfFarey (K : ℕ) (G : ℕ → ℝ) {d : ℕ} (hd1 : 1 ≤ d) (hdK : d ≤ K) :
    fareyCoord K (weightOfFarey K G) d = G d := by
  have hdpos : 0 < d := by omega
  unfold fareyCoord
  rw [ite_eq_right hdpos.ne']
  have hinner : ∑ m ∈ Finset.Icc 1 (K / d), weightOfFarey K G (d * m) / (m : ℝ) =
      ∑ m ∈ Finset.Icc 1 (K / d),
        ∑ j ∈ Finset.Icc 1 (K / (d * m)),
          ((ArithmeticFunction.moebius j : ℤ) : ℝ) * (G (d * (m * j)) / ((m * j : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
    have hdm_pos : 0 < d * m := Nat.mul_pos hdpos hm1
    have hdm_le : d * m ≤ K := by
      calc d * m ≤ d * (K / d) := Nat.mul_le_mul_left d hmK
        _ ≤ K := Nat.mul_div_le K d
    have hdm_ok : ¬ (d * m = 0 ∨ K < d * m) := by omega
    unfold weightOfFarey
    rw [ite_eq_right hdm_ok, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.mul_assoc, Nat.cast_mul]
    ring
  rw [hinner,
    ← Finset.sum_sigma (Finset.Icc 1 (K / d)) (fun m => Finset.Icc 1 (K / (d * m)))
      (fun p => ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) *
        (G (d * (p.1 * p.2)) / ((p.1 * p.2 : ℕ) : ℝ)))]
  have hbij : (∑ p ∈ (Finset.Icc 1 (K / d)).sigma (fun m => Finset.Icc 1 (K / (d * m))),
      ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) *
        (G (d * (p.1 * p.2)) / ((p.1 * p.2 : ℕ) : ℝ))) =
      ∑ p ∈ (Finset.Icc 1 (K / d)).sigma (fun n => n.divisors),
        ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) * (G (d * p.1) / (p.1 : ℝ)) := by
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.2⟩) (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨m, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hm1, _⟩, ⟨hj1, hjK⟩⟩ := hp
      have hmj_pos : 0 < m * j := Nat.mul_pos hm1 hj1
      have hdmj : d * (m * j) ≤ K := by
        rw [← Nat.mul_assoc]
        calc (d * m) * j ≤ (d * m) * (K / (d * m)) := Nat.mul_le_mul_left (d * m) hjK
          _ ≤ K := Nat.mul_div_le K (d * m)
      refine ⟨⟨hmj_pos, ?_⟩, dvd_mul_left j m, hmj_pos.ne'⟩
      calc m * j = (d * (m * j)) / d := (Nat.mul_div_cancel_left (m * j) hdpos).symm
        _ ≤ K / d := Nat.div_le_div_right hdmj
    · rintro ⟨n, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnK⟩, hdvd, _⟩ := hp
      have hjpos : 0 < j := Nat.pos_of_dvd_of_pos hdvd hn1
      have hqpos : 0 < n / j := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hjpos
      have hdn : d * n ≤ K := by
        calc d * n ≤ d * (K / d) := Nat.mul_le_mul_left d hnK
          _ ≤ K := Nat.mul_div_le K d
      refine ⟨⟨hqpos, (Nat.div_le_self n j).trans hnK⟩, hjpos, ?_⟩
      calc j = ((d * (n / j)) * j) / (d * (n / j)) :=
            (Nat.mul_div_cancel_left j (Nat.mul_pos hdpos hqpos)).symm
        _ = (d * n) / (d * (n / j)) := by rw [Nat.mul_assoc, Nat.div_mul_cancel hdvd]
        _ ≤ K / (d * (n / j)) := Nat.div_le_div_right hdn
    · rintro ⟨m, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hjpos : 0 < j := hp.2.1
      ext <;> simp [Nat.mul_div_cancel m hjpos]
    · rintro ⟨n, j⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      ext <;> simp [Nat.div_mul_cancel hp.2.1]
    · rintro ⟨_m, _j⟩ _
      rfl
  rw [hbij, Finset.sum_sigma]
  have hcollapse : ∑ n ∈ Finset.Icc 1 (K / d),
      ∑ j ∈ n.divisors, ((ArithmeticFunction.moebius j : ℤ) : ℝ) * (G (d * n) / (n : ℝ)) =
      ∑ n ∈ Finset.Icc 1 (K / d), (if n = 1 then G d else 0) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_mul, sum_moebius_divisors_real n]
    split_ifs with hn1
    · subst hn1; simp
    · simp
  rw [hcollapse, Finset.sum_ite_eq' (Finset.Icc 1 (K / d)) 1]
  have h1mem : 1 ∈ Finset.Icc 1 (K / d) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_pos hdK hdpos⟩
  simp [h1mem]

/-- Global function-level left inverse for profiles supported on `1 ≤ k ≤ K`. -/
theorem weightOfFarey_fareyCoord_eq_self (K : ℕ) {v : ℕ → ℝ}
    (hsupp : ∀ k : ℕ, (k = 0 ∨ K < k) → v k = 0) :
    weightOfFarey K (fareyCoord K v) = v := by
  funext k
  by_cases hk : k = 0 ∨ K < k
  · rw [hsupp k hk]
    unfold weightOfFarey
    rw [ite_eq_left hk]
  · exact weightOfFarey_fareyCoord K v (by omega) (by omega)

/-- Global function-level right inverse for Farey coordinates supported on `1 ≤ d ≤ K`. -/
theorem fareyCoord_weightOfFarey_eq_self (K : ℕ) {G : ℕ → ℝ}
    (hsupp : ∀ d : ℕ, (d = 0 ∨ K < d) → G d = 0) :
    fareyCoord K (weightOfFarey K G) = G := by
  funext d
  rcases eq_or_ne d 0 with rfl | hd0
  · rw [hsupp 0 (Or.inl rfl)]
    simp [fareyCoord]
  · by_cases hdK : d ≤ K
    · exact fareyCoord_weightOfFarey K G (by omega) hdK
    · have hgt : K < d := lt_of_not_ge hdK
      rw [hsupp d (Or.inr hgt)]
      have hdiv0 : K / d = 0 := Nat.div_eq_of_lt hgt
      simp [fareyCoord, hd0, hdiv0]

/-- In Farey diagonal coordinates, `RealZeroNetDrift K v` is simply `fareyCoord K v 1 = 0`. -/
theorem realZeroNetDrift_iff_fareyCoord_one_eq_zero (K : ℕ) (v : ℕ → ℝ) :
    RealZeroNetDrift K v ↔ fareyCoord K v 1 = 0 := by
  simp [RealZeroNetDrift, fareyCoord]

/-- Real zero-DC-offset (`s = 0` mode cancellation) condition `1 + (1 / 2) * ∑_{k=1}^K v k = 0`. -/
def RealZeroDCOffset (K : ℕ) (v : ℕ → ℝ) : Prop :=
  1 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 K, v k = 0

/-- Equivalence between `RealZeroDCOffset K v` and `∑_{k=1}^K v k = -2`. -/
theorem realZeroDCOffset_iff_sum_eq_neg_two {K : ℕ} {v : ℕ → ℝ} :
    RealZeroDCOffset K v ↔ ∑ k ∈ Finset.Icc 1 K, v k = -2 := by
  unfold RealZeroDCOffset
  constructor <;> intro h <;> linarith

/-- Classical Möbius-totient divisor identity `∑_{m | n} μ(m) * (n / m) = φ(n)` in `ℝ`. -/
theorem sum_moebius_mul_div_eq_totient (n : ℕ) :
    ∑ m ∈ n.divisors, ((ArithmeticFunction.moebius m : ℤ) : ℝ) * ((n / m : ℕ) : ℝ) =
      (n.totient : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have htot : ∀ k : ℕ, k > 0 → ∑ i ∈ k.divisors, (i.totient : ℝ) = (k : ℝ) := by
      intro k _
      exact_mod_cast Nat.sum_totient k
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
      (f := fun k => (k.totient : ℝ)) (g := fun k => (k : ℝ))).mp htot n hn
    rw [← Nat.sum_divisorsAntidiagonal
      (fun m q => ((ArithmeticFunction.moebius m : ℤ) : ℝ) * (q : ℝ))]
    exact hinv

/-- Exact Farey-coordinate expansion of the weight sum `∑_{k=1}^K v k` for all real profiles `v`. -/
theorem sum_weight_eq_sum_totient_div_mul_fareyCoord (K : ℕ) (v : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, v k =
      ∑ d ∈ Finset.Icc 1 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K v d := by
  have hrecon : ∑ k ∈ Finset.Icc 1 K, v k =
      ∑ k ∈ Finset.Icc 1 K,
        ∑ m ∈ Finset.Icc 1 (K / k),
          ((ArithmeticFunction.moebius m : ℤ) : ℝ) / (m : ℝ) * fareyCoord K v (k * m) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    rw [← weightOfFarey_fareyCoord K v hk1 hkK]
    have hk0 : ¬ (k = 0 ∨ K < k) := by omega
    unfold weightOfFarey
    rw [ite_eq_right hk0]
  rw [hrecon,
    ← Finset.sum_sigma (Finset.Icc 1 K) (fun k => Finset.Icc 1 (K / k))
      (fun p => ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) / (p.2 : ℝ) *
        fareyCoord K v (p.1 * p.2))]
  have hbij : (∑ p ∈ (Finset.Icc 1 K).sigma (fun k => Finset.Icc 1 (K / k)),
      ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) / (p.2 : ℝ) *
        fareyCoord K v (p.1 * p.2)) =
      ∑ p ∈ (Finset.Icc 1 K).sigma (fun d => d.divisors),
        (((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) * ((p.1 / p.2 : ℕ) : ℝ)) / (p.1 : ℝ) *
          fareyCoord K v p.1 := by
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.2⟩) (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hk1, _⟩, ⟨hm1, hmK⟩⟩ := hp
      have hkm_pos : 0 < k * m := Nat.mul_pos hk1 hm1
      refine ⟨⟨hkm_pos, ?_⟩, dvd_mul_left m k, hkm_pos.ne'⟩
      calc k * m ≤ k * (K / k) := Nat.mul_le_mul_left k hmK
        _ ≤ K := Nat.mul_div_le K k
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hd1, hdK⟩, hdvd, _⟩ := hp
      have hmpos : 0 < m := Nat.pos_of_dvd_of_pos hdvd hd1
      have hqpos : 0 < d / m := Nat.div_pos (Nat.le_of_dvd hd1 hdvd) hmpos
      refine ⟨⟨hqpos, (Nat.div_le_self d m).trans hdK⟩, hmpos, ?_⟩
      calc m = ((d / m) * m) / (d / m) := (Nat.mul_div_cancel_left m hqpos).symm
        _ = d / (d / m) := by rw [Nat.div_mul_cancel hdvd]
        _ ≤ K / (d / m) := Nat.div_le_div_right hdK
    · rintro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hmpos : 0 < m := hp.2.1
      ext <;> simp [Nat.mul_div_cancel k hmpos]
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      ext <;> simp [Nat.div_mul_cancel hp.2.1]
    · rintro ⟨k, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hkpos : 0 < k := hp.1.1
      have hmpos : 0 < m := hp.2.1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hmpos.ne'
      rw [Nat.mul_div_cancel k hmpos, Nat.cast_mul]
      field_simp [hk_ne, hm_ne]
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun d _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.sum_div, sum_moebius_mul_div_eq_totient d]

/-- Under `RealZeroNetDrift K v` (`fareyCoord K v 1 = 0`), the weight sum `∑_{k=1}^K v k`
depends only on the `d ≥ 2` Farey coordinates:
`∑_{k=1}^K v k = ∑_{d=2}^K (φ(d) / d) * fareyCoord K v d`. -/
theorem sum_weight_eq_sum_Icc_two_fareyCoord_of_zeroNetDrift {K : ℕ} {v : ℕ → ℝ}
    (hdrift : RealZeroNetDrift K v) :
    ∑ k ∈ Finset.Icc 1 K, v k =
      ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K v d := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  · rw [sum_weight_eq_sum_totient_div_mul_fareyCoord K v]
    have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
    have hf1 : fareyCoord K v 1 = 0 :=
      (realZeroNetDrift_iff_fareyCoord_one_eq_zero K v).mp hdrift
    rw [hsplit, Finset.sum_insert h1not, hf1, mul_zero, zero_add]

/-- Farey-coordinate shift coefficient enforcing `RealZeroDCOffset` while keeping `G_1 = 0`. -/
noncomputable def doubleZeroModeShift (K : ℕ) (v : ℕ → ℝ) : ℝ :=
  (-2 - ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K v d) /
    ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) ^ 2

/-- Shifted Farey diagonal coordinates with `G_1 = 0` and exact DC cancellation. -/
noncomputable def doubleZeroModeFarey (K : ℕ) (v : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d ∈ Finset.Icc 2 K then
    fareyCoord K v d + doubleZeroModeShift K v * ((d.totient : ℝ) / (d : ℝ))
  else 0

/-- Orthogonal Farey projection mapping any real profile `v` on `K ≥ 2` to a Double-Zero-Mode
profile satisfying both `RealZeroNetDrift` (`s = 1`) and `RealZeroDCOffset` (`s = 0`). -/
noncomputable def doubleZeroModeProject (K : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  weightOfFarey K (doubleZeroModeFarey K v)

/-- Unconditional Double-Zero-Mode projection theorem: for every `K ≥ 2` and any seed profile `v`,
`doubleZeroModeProject K v` satisfies `CoprimeSupported 1 K`, `RealZeroNetDrift K`, and
`RealZeroDCOffset K`. -/
theorem doubleZeroModeProject_spec {K : ℕ} (hK : 2 ≤ K) (v : ℕ → ℝ) :
    CoprimeSupported 1 K (doubleZeroModeProject K v) ∧
      RealZeroNetDrift K (doubleZeroModeProject K v) ∧
      RealZeroDCOffset K (doubleZeroModeProject K v) := by
  let w := doubleZeroModeProject K v
  have hcop : CoprimeSupported 1 K w :=
    fun k _ h => False.elim (h (Nat.coprime_one_right k))
  have hdrift : RealZeroNetDrift K w := by
    rw [realZeroNetDrift_iff_fareyCoord_one_eq_zero]
    dsimp [w, doubleZeroModeProject]
    rw [fareyCoord_weightOfFarey K (doubleZeroModeFarey K v) le_rfl (by omega)]
    simp [doubleZeroModeFarey]
  refine ⟨hcop, hdrift, ?_⟩
  rw [realZeroDCOffset_iff_sum_eq_neg_two, sum_weight_eq_sum_Icc_two_fareyCoord_of_zeroNetDrift hdrift]
  have hcoord : ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K w d =
      (∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K v d) +
        doubleZeroModeShift K v * ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd2, hdK⟩ := Finset.mem_Icc.mp hd
    dsimp [w, doubleZeroModeProject]
    rw [fareyCoord_weightOfFarey K (doubleZeroModeFarey K v) (by omega) hdK]
    unfold doubleZeroModeFarey
    rw [ite_eq_left hd]
    ring
  have hdenom_pos : 0 < ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) ^ 2 := by
    have h2mem : (2 : ℕ) ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨le_rfl, hK⟩
    have h2pos : (0 : ℝ) < ((Nat.totient 2 : ℝ) / (2 : ℝ)) ^ 2 := by norm_num
    exact lt_of_lt_of_le h2pos
      (Finset.single_le_sum (f := fun d : ℕ => ((d.totient : ℝ) / (d : ℝ)) ^ 2)
        (fun d _ => sq_nonneg _) h2mem)
  rw [hcoord]
  unfold doubleZeroModeShift
  rw [div_mul_cancel₀ _ hdenom_pos.ne']
  ring

/-- Non-vacuity and explicit constructibility of Double-Zero-Mode real profiles for all `K ≥ 2`. -/
theorem exists_doubleZeroMode_profile {K : ℕ} (hK : 2 ≤ K) :
    ∃ v : ℕ → ℝ, CoprimeSupported 1 K v ∧ RealZeroNetDrift K v ∧ RealZeroDCOffset K v :=
  ⟨doubleZeroModeProject K (fun _ => 0), doubleZeroModeProject_spec hK (fun _ => 0)⟩

/-- `doubleZeroModeProject K v` kills the `d = 1` Farey coordinate identically for all `K ≥ 1`. -/
theorem fareyCoord_doubleZeroModeProject_one {K : ℕ} (hK : 1 ≤ K) (v : ℕ → ℝ) :
    fareyCoord K (doubleZeroModeProject K v) 1 = 0 := by
  unfold doubleZeroModeProject
  rw [fareyCoord_weightOfFarey K (doubleZeroModeFarey K v) le_rfl hK]
  simp [doubleZeroModeFarey]

/-- Explicit Farey-coordinate perturbation formula for `doubleZeroModeProject K v` on `2 ≤ d ≤ K`. -/
theorem fareyCoord_doubleZeroModeProject_of_mem_Icc {K : ℕ} (v : ℕ → ℝ)
    {d : ℕ} (hd : d ∈ Finset.Icc 2 K) :
    fareyCoord K (doubleZeroModeProject K v) d =
      fareyCoord K v d + doubleZeroModeShift K v * ((d.totient : ℝ) / (d : ℝ)) := by
  obtain ⟨hd2, hdK⟩ := Finset.mem_Icc.mp hd
  unfold doubleZeroModeProject
  rw [fareyCoord_weightOfFarey K (doubleZeroModeFarey K v) (by omega) hdK]
  simp [doubleZeroModeFarey, hd]

/-- Vanishing of `doubleZeroModeShift` whenever `v` already satisfies `RealZeroNetDrift` and
`RealZeroDCOffset`. -/
theorem doubleZeroModeShift_eq_zero {K : ℕ} {v : ℕ → ℝ}
    (hdrift : RealZeroNetDrift K v) (hdc : RealZeroDCOffset K v) :
    doubleZeroModeShift K v = 0 := by
  have hsum : ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K v d = -2 := by
    rw [← sum_weight_eq_sum_Icc_two_fareyCoord_of_zeroNetDrift hdrift]
    exact realZeroDCOffset_iff_sum_eq_neg_two.mp hdc
  unfold doubleZeroModeShift
  rw [hsum]
  ring

/-- Fixed-point idempotence of `doubleZeroModeProject`: if `v` already satisfies both
`RealZeroNetDrift` and `RealZeroDCOffset`, `doubleZeroModeProject K v` leaves `v` unchanged on
`1 ≤ k ≤ K`. -/
theorem doubleZeroModeProject_eq_of_doubleZeroMode {K : ℕ} {v : ℕ → ℝ}
    (hdrift : RealZeroNetDrift K v) (hdc : RealZeroDCOffset K v)
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    doubleZeroModeProject K v k = v k := by
  have hshift0 : doubleZeroModeShift K v = 0 := doubleZeroModeShift_eq_zero hdrift hdc
  have hf1 : fareyCoord K v 1 = 0 :=
    (realZeroNetDrift_iff_fareyCoord_one_eq_zero K v).mp hdrift
  have hG : doubleZeroModeFarey K v = fareyCoord K v := by
    funext d
    by_cases hd : d ∈ Finset.Icc 2 K
    · simp [doubleZeroModeFarey, hd, hshift0]
    · simp only [doubleZeroModeFarey, hd, ↓reduceIte]
      rcases eq_or_ne d 0 with rfl | hd0
      · simp [fareyCoord]
      · rcases eq_or_ne d 1 with rfl | hd1
        · exact hf1.symm
        · have hgt : K < d := by
            simp only [Finset.mem_Icc, not_and_or, not_le] at hd
            omega
          have hdiv0 : K / d = 0 := Nat.div_eq_of_lt hgt
          simp [fareyCoord, hd0, hdiv0]
  unfold doubleZeroModeProject
  rw [hG]
  exact weightOfFarey_fareyCoord K v hk1 hkK

/-- **Exact Pythagorean Orthogonality Identity in Farey Coordinates**:
for every `2 ≤ K`, seed profile `v`, and feasible Double-Zero-Mode profile `w`
(`RealZeroNetDrift K w` and `RealZeroDCOffset K w`), the squared Farey distance from `v` to `w`
splits orthogonally through `doubleZeroModeProject K v`. -/
theorem fareyCoord_sub_doubleZeroModeProject_pythagorean {K : ℕ} (hK : 2 ≤ K)
    (v : ℕ → ℝ) {w : ℕ → ℝ} (hdrift : RealZeroNetDrift K w) (hdc : RealZeroDCOffset K w) :
    ∑ d ∈ Finset.Icc 1 K, (fareyCoord K w d - fareyCoord K v d) ^ 2 =
      ∑ d ∈ Finset.Icc 1 K, (fareyCoord K (doubleZeroModeProject K v) d - fareyCoord K v d) ^ 2 +
        ∑ d ∈ Finset.Icc 2 K,
          (fareyCoord K w d - fareyCoord K (doubleZeroModeProject K v) d) ^ 2 := by
  let p := doubleZeroModeProject K v
  obtain ⟨_, hp_drift, hp_dc⟩ := doubleZeroModeProject_spec hK v
  have hw1 : fareyCoord K w 1 = 0 :=
    (realZeroNetDrift_iff_fareyCoord_one_eq_zero K w).mp hdrift
  have hp1 : fareyCoord K p 1 = 0 :=
    (realZeroNetDrift_iff_fareyCoord_one_eq_zero K p).mp hp_drift
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext d
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
  rw [hsplit, Finset.sum_insert h1not, Finset.sum_insert h1not]
  have hd1_eq : (fareyCoord K w 1 - fareyCoord K v 1) ^ 2 =
      (fareyCoord K p 1 - fareyCoord K v 1) ^ 2 := by
    rw [hw1, hp1]
  have hexpand : ∑ d ∈ Finset.Icc 2 K, (fareyCoord K w d - fareyCoord K v d) ^ 2 =
      (∑ d ∈ Finset.Icc 2 K, (fareyCoord K p d - fareyCoord K v d) ^ 2 +
        ∑ d ∈ Finset.Icc 2 K, (fareyCoord K w d - fareyCoord K p d) ^ 2) +
      2 * doubleZeroModeShift K v *
        ((∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K w d) -
          ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K p d) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hp_d : fareyCoord K p d =
        fareyCoord K v d + doubleZeroModeShift K v * ((d.totient : ℝ) / (d : ℝ)) :=
      fareyCoord_doubleZeroModeProject_of_mem_Icc v hd
    have hdiff : fareyCoord K p d - fareyCoord K v d =
        doubleZeroModeShift K v * ((d.totient : ℝ) / (d : ℝ)) := by linarith
    calc (fareyCoord K w d - fareyCoord K v d) ^ 2
        = ((fareyCoord K w d - fareyCoord K p d) + (fareyCoord K p d - fareyCoord K v d)) ^ 2 := by
            ring
      _ = (fareyCoord K p d - fareyCoord K v d) ^ 2 +
            (fareyCoord K w d - fareyCoord K p d) ^ 2 +
            2 * (fareyCoord K w d - fareyCoord K p d) *
              (fareyCoord K p d - fareyCoord K v d) := by ring
      _ = (fareyCoord K p d - fareyCoord K v d) ^ 2 +
            (fareyCoord K w d - fareyCoord K p d) ^ 2 +
            (2 * doubleZeroModeShift K v * (((d.totient : ℝ) / (d : ℝ)) * fareyCoord K w d) -
              2 * doubleZeroModeShift K v * (((d.totient : ℝ) / (d : ℝ)) * fareyCoord K p d)) := by
            rw [hdiff]
            ring
  have hw_sum : ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K w d = -2 := by
    rw [← sum_weight_eq_sum_Icc_two_fareyCoord_of_zeroNetDrift hdrift]
    exact realZeroDCOffset_iff_sum_eq_neg_two.mp hdc
  have hp_sum : ∑ d ∈ Finset.Icc 2 K, ((d.totient : ℝ) / (d : ℝ)) * fareyCoord K p d = -2 := by
    rw [← sum_weight_eq_sum_Icc_two_fareyCoord_of_zeroNetDrift hp_drift]
    exact realZeroDCOffset_iff_sum_eq_neg_two.mp hp_dc
  change (fareyCoord K w 1 - fareyCoord K v 1) ^ 2 +
      ∑ d ∈ Finset.Icc 2 K, (fareyCoord K w d - fareyCoord K v d) ^ 2 =
    ((fareyCoord K p 1 - fareyCoord K v 1) ^ 2 +
      ∑ d ∈ Finset.Icc 2 K, (fareyCoord K p d - fareyCoord K v d) ^ 2) +
      ∑ d ∈ Finset.Icc 2 K, (fareyCoord K w d - fareyCoord K p d) ^ 2
  rw [hd1_eq, hexpand, hw_sum, hp_sum]
  ring

/-- **Least-Squares Farey Optimality of `doubleZeroModeProject`**:
`doubleZeroModeProject K v` minimizes `∑_{d=1}^K (fareyCoord K w d - fareyCoord K v d)^2`
across all real profiles `w` satisfying `RealZeroNetDrift K w` and `RealZeroDCOffset K w`. -/
theorem sum_sq_fareyCoord_doubleZeroModeProject_sub_le {K : ℕ} (hK : 2 ≤ K)
    (v : ℕ → ℝ) {w : ℕ → ℝ} (hdrift : RealZeroNetDrift K w) (hdc : RealZeroDCOffset K w) :
    ∑ d ∈ Finset.Icc 1 K, (fareyCoord K (doubleZeroModeProject K v) d - fareyCoord K v d) ^ 2 ≤
      ∑ d ∈ Finset.Icc 1 K, (fareyCoord K w d - fareyCoord K v d) ^ 2 := by
  rw [fareyCoord_sub_doubleZeroModeProject_pythagorean hK v hdrift hdc]
  have hnonneg : 0 ≤ ∑ d ∈ Finset.Icc 2 K,
      (fareyCoord K w d - fareyCoord K (doubleZeroModeProject K v) d) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-! ### 6. Exact Zone-I (`1 ≤ N ≤ K`) Prime-vs-Semiprime ("Plus vs. Minus") Selberg Symmetry -/

/-- **Selberg's "Plus" Divisor-Log Identity** (`1 ≤ n`):
`∑_{d | n} μ(d) * (log (n / d))^2 = (Λ * Λ)(n) + Λ(n) * log n`. -/
theorem sum_moebius_mul_log_div_sq_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2 =
    (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n +
      ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) := by
  let f : ℕ → ℝ := fun k =>
    (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) k +
      ArithmeticFunction.vonMangoldt k * Real.log (k : ℝ)
  let g : ℕ → ℝ := fun k => (Real.log (k : ℝ)) ^ 2
  have hfg : ∀ m : ℕ, m > 0 → ∑ d ∈ m.divisors, f d = g m := by
    intro m hm
    dsimp only [f, g]
    rw [Finset.sum_add_distrib]
    have hconv : ∑ d ∈ m.divisors,
        (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) d =
        ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d * Real.log ((m / d : ℕ) : ℝ) := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, mul_assoc,
        ArithmeticFunction.vonMangoldt_mul_zeta, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal
          (fun d q => ArithmeticFunction.vonMangoldt d * ArithmeticFunction.log q)]
      simp only [ArithmeticFunction.log_apply]
    rw [hconv, ← Finset.sum_add_distrib]
    have hlog_add : ∑ d ∈ m.divisors,
        (ArithmeticFunction.vonMangoldt d * Real.log ((m / d : ℕ) : ℝ) +
          ArithmeticFunction.vonMangoldt d * Real.log (d : ℝ)) =
        ∑ d ∈ m.divisors, ArithmeticFunction.vonMangoldt d * Real.log (m : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
      have hqpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hdpos
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
      have hq_ne : ((m / d : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [← mul_add, ← Real.log_mul hq_ne hd_ne]
      have hmul : ((m / d : ℕ) : ℝ) * (d : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [hmul]
    rw [hlog_add, ← Finset.sum_mul, ArithmeticFunction.vonMangoldt_sum, sq]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := f) (g := g)).mp
    hfg n (by omega)
  rw [← Nat.sum_divisorsAntidiagonal
    (fun d q => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log (q : ℝ)) ^ 2)]
  exact hinv

/-- **Selberg's Elementary Symmetry ("Plus" Identity)** on `2 ≤ n`:
`∑_{d | n} μ(d) * (log (n / d))^2 = (Λ * Λ)(n) + Λ(n) * log n`. -/
theorem selberg_symmetry_plus {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ n.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2 =
    (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n +
      ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) :=
  sum_moebius_mul_log_div_sq_eq (Nat.one_le_of_lt hn)

/-- **Zone-I Conservation Residual ("Minus" Identity)** on `1 ≤ n`:
`∑_{d | n} μ(d) * (log d)^2 = (Λ * Λ)(n) - Λ(n) * log n`
(negative `-log^2 p` at primes `p`, positive `+2 log p log q` at semiprimes `p * q`). -/
theorem selberg_symmetry_minus {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log (d : ℝ)) ^ 2 =
    (ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
      ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ) := by
  have hexpand : ∑ d ∈ n.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log (d : ℝ)) ^ 2 =
      ∑ d ∈ n.divisors,
        (((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log ((n / d : ℕ) : ℝ)) ^ 2 -
          ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log (n : ℝ)) ^ 2 +
          2 * Real.log (n : ℝ) * (((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ))) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hlog : Real.log ((n / d : ℕ) : ℝ) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
      rw [Nat.cast_div hdvd hd_ne, Real.log_div hn_ne hd_ne]
    rw [hlog]
    ring
  rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_moebius_mul_log_div_sq_eq hn]
  have hmid : ∑ d ∈ n.divisors,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * (Real.log (n : ℝ)) ^ 2 = 0 := by
    rw [← Finset.sum_mul, sum_moebius_divisors_real n]
    split_ifs with hn1
    · subst hn1; simp
    · simp
  have hlin : ∑ d ∈ n.divisors,
      2 * Real.log (n : ℝ) * (((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ)) =
      2 * Real.log (n : ℝ) * (-ArithmeticFunction.vonMangoldt n) := by
    rw [← Finset.mul_sum]
    congr 1
    simpa [ArithmeticFunction.log_apply] using (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  rw [hmid, hlin]
  ring

/-- Unshifted Selberg sieve weight `μ(k) * (1 - (log k / log K)^2)`. -/
noncomputable def selbergRawWeight (K k : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius k : ℤ) : ℝ) *
    (1 - (Real.log (k : ℝ) / Real.log (K : ℝ)) ^ 2)

/-- Zero-net-drift Selberg real weight profile: `v k = μ(k) * (1 - (log k / log K)^2)` for
`2 ≤ k ≤ K`, `v 1 = -∑_{k=2}^K v k / k`, and `0` outside `1..K`. -/
noncomputable def selbergZeroDriftWeight (K k : ℕ) : ℝ :=
  if k = 1 then
    -∑ j ∈ Finset.Icc 2 K, selbergRawWeight K j / (j : ℝ)
  else if k ∈ Finset.Icc 2 K then
    selbergRawWeight K k
  else 0

/-- Exact `RealZeroNetDrift` property of `selbergZeroDriftWeight K`. -/
theorem realZeroNetDrift_selbergZeroDriftWeight (K : ℕ) :
    RealZeroNetDrift K (selbergZeroDriftWeight K) := by
  unfold RealZeroNetDrift
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  · have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
    rw [hsplit, Finset.sum_insert h1not]
    have htail : ∑ k ∈ Finset.Icc 2 K, selbergZeroDriftWeight K k / (k : ℝ) =
        ∑ k ∈ Finset.Icc 2 K, selbergRawWeight K k / (k : ℝ) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [selbergZeroDriftWeight, hk1, hk]
    rw [htail]
    simp [selbergZeroDriftWeight]

/-- Every real profile is vacuously `CoprimeSupported 1 K`. -/
theorem coprimeSupported_one (K : ℕ) (v : ℕ → ℝ) : CoprimeSupported 1 K v :=
  fun k _ h => False.elim (h (Nat.coprime_one_right k))

/-- In Farey coordinates, the Zone-I linear drift coefficient `1 - selbergZeroDriftWeight K 1`
equals the `d = 1` Farey coordinate of the unshifted Selberg sieve weight (`1 ≤ K`). -/
theorem fareyCoord_selbergRawWeight_one {K : ℕ} (hK : 1 ≤ K) :
    fareyCoord K (selbergRawWeight K) 1 = 1 - selbergZeroDriftWeight K 1 := by
  unfold fareyCoord
  simp only [one_ne_zero, ↓reduceIte, Nat.div_one, one_mul]
  have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
  rw [hsplit, Finset.sum_insert h1not]
  have h1val : selbergRawWeight K 1 / ((1 : ℕ) : ℝ) = 1 := by
    simp [selbergRawWeight]
  rw [h1val]
  simp [selbergZeroDriftWeight, sub_eq_add_neg]

/-- On `d ≥ 2`, `selbergZeroDriftWeight K` has the exact same Farey coordinates as
`selbergRawWeight K` (the `k = 1` drift adjustment does not affect `d ≥ 2`). -/
theorem fareyCoord_selbergZeroDriftWeight_of_two_le (K : ℕ) {d : ℕ} (hd : 2 ≤ d) :
    fareyCoord K (selbergZeroDriftWeight K) d = fareyCoord K (selbergRawWeight K) d := by
  have hd0 : d ≠ 0 := by omega
  unfold fareyCoord
  simp only [hd0, ↓reduceIte]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
  have hdm2 : 2 ≤ d * m := by
    calc 2 = 2 * 1 := by ring
      _ ≤ d * m := Nat.mul_le_mul hd hm1
  have hdmK : d * m ≤ K := by
    calc d * m ≤ d * (K / d) := Nat.mul_le_mul_left d hmK
      _ ≤ K := Nat.mul_div_le K d
  have hdm1 : d * m ≠ 1 := by omega
  have hmem : d * m ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hdm2, hdmK⟩
  simp [selbergZeroDriftWeight, hdm1, hmem]

/-- **Pointwise Zone-I (`1 ≤ n ≤ K`) Residual Coefficient Formula**:
for `2 ≤ K` and every `1 ≤ n ≤ K` (including `n = 1`), `realResidualCoeff K (selbergZeroDriftWeight K) n`
splits into the constant drift `1 - v(1)` plus `(1 / log^2 K) * ((Λ * Λ) n - Λ n * log n)`. -/
theorem realResidualCoeff_selbergZeroDriftWeight_zoneI {K n : ℕ} (hK : 2 ≤ K)
    (hn1 : 1 ≤ n) (hnK : n ≤ K) :
    realResidualCoeff K (selbergZeroDriftWeight K) n =
      (1 - selbergZeroDriftWeight K 1) +
        (1 / (Real.log (K : ℝ)) ^ 2) *
          ((ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
            ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) := by
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast hK)
  have hlogK_ne : Real.log (K : ℝ) ≠ 0 := hlogK_pos.ne'
  unfold realResidualCoeff
  have hfk : n.divisors.filter (· ≤ K) = n.divisors := by
    refine Finset.filter_eq_self.mpr fun k hk => ?_
    exact (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hk)).trans hnK
  rw [hfk]
  have hshift : ∑ k ∈ n.divisors, selbergZeroDriftWeight K k =
      ∑ k ∈ n.divisors,
        (selbergRawWeight K k - if k = 1 then 1 - selbergZeroDriftWeight K 1 else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases hk1 : k = 1
    · subst hk1
      simp [selbergZeroDriftWeight, selbergRawWeight]
    · have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
      have hk2 : 2 ≤ k := by omega
      have hkK : k ≤ K := (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hk)).trans hnK
      have hkmem : k ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hk2, hkK⟩
      simp [selbergZeroDriftWeight, hk1, hkmem]
  rw [hshift, Finset.sum_sub_distrib]
  have h1div : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have h1term : ∑ k ∈ n.divisors,
      (if k = 1 then 1 - selbergZeroDriftWeight K 1 else 0) =
      1 - selbergZeroDriftWeight K 1 := by
    rw [Finset.sum_ite_eq' n.divisors 1]
    simp [h1div]
  have hraw : ∑ k ∈ n.divisors, selbergRawWeight K k =
      (if n = 1 then (1 : ℝ) else 0) -
        (1 / (Real.log (K : ℝ)) ^ 2) *
          ((ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
            ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) := by
    have hexp : ∑ k ∈ n.divisors, selbergRawWeight K k =
        (∑ k ∈ n.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) -
          (1 / (Real.log (K : ℝ)) ^ 2) *
            ∑ k ∈ n.divisors,
              ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold selbergRawWeight
      field_simp [hlogK_ne]
    rw [hexp, sum_moebius_divisors_real n, selberg_symmetry_minus hn1]
  rw [hraw, h1term]
  ring

/-- Exact Zone-I (`1 ≤ N ≤ K`) cumulative divisor sum for `selbergZeroDriftWeight K`:
`∑_{n=1}^N ∑_{k | n} v(k) = 1 - N * (1 - v 1) - (1 / log^2 K) * ∑_{n=1}^N ((Λ * Λ) n - Λ n log n)`. -/
theorem sum_divisor_selbergZeroDriftWeight_zoneI {K N : ℕ} (hK : 2 ≤ K)
    (hN1 : 1 ≤ N) (hNK : N ≤ K) :
    (∑ n ∈ Finset.Icc 1 N, ∑ k ∈ n.divisors, selbergZeroDriftWeight K k) =
      1 - (N : ℝ) * (1 - selbergZeroDriftWeight K 1) -
        (1 / (Real.log (K : ℝ)) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
              ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) := by
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast hK)
  have hlogK_ne : Real.log (K : ℝ) ≠ 0 := hlogK_pos.ne'
  have hpointwise : ∀ n ∈ Finset.Icc 1 N,
      ∑ k ∈ n.divisors, selbergZeroDriftWeight K k =
        (if n = 1 then (1 : ℝ) else 0) - (1 - selbergZeroDriftWeight K 1) -
          (1 / (Real.log (K : ℝ)) ^ 2) *
            ((ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
              ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) := by
    intro n hn
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hshift : ∑ k ∈ n.divisors, selbergZeroDriftWeight K k =
        ∑ k ∈ n.divisors,
          (selbergRawWeight K k - if k = 1 then 1 - selbergZeroDriftWeight K 1 else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hk1 : k = 1
      · subst hk1
        simp [selbergZeroDriftWeight, selbergRawWeight]
      · have hkpos : 0 < k := Nat.pos_of_mem_divisors hk
        have hk2 : 2 ≤ k := by omega
        have hkK : k ≤ K := (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hk)).trans (hnN.trans hNK)
        have hkmem : k ∈ Finset.Icc 2 K := Finset.mem_Icc.mpr ⟨hk2, hkK⟩
        simp [selbergZeroDriftWeight, hk1, hkmem]
    rw [hshift, Finset.sum_sub_distrib]
    have h1div : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
    have h1term : ∑ k ∈ n.divisors,
        (if k = 1 then 1 - selbergZeroDriftWeight K 1 else 0) =
        1 - selbergZeroDriftWeight K 1 := by
      rw [Finset.sum_ite_eq' n.divisors 1]
      simp [h1div]
    have hraw : ∑ k ∈ n.divisors, selbergRawWeight K k =
        (if n = 1 then (1 : ℝ) else 0) -
          (1 / (Real.log (K : ℝ)) ^ 2) *
            ((ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
              ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) := by
      have hexp : ∑ k ∈ n.divisors, selbergRawWeight K k =
          (∑ k ∈ n.divisors, ((ArithmeticFunction.moebius k : ℤ) : ℝ)) -
            (1 / (Real.log (K : ℝ)) ^ 2) *
              ∑ k ∈ n.divisors,
                ((ArithmeticFunction.moebius k : ℤ) : ℝ) * (Real.log (k : ℝ)) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold selbergRawWeight
        field_simp [hlogK_ne]
      rw [hexp, sum_moebius_divisors_real n, selberg_symmetry_minus hn1]
    rw [hraw, h1term]
    ring
  rw [Finset.sum_congr rfl hpointwise, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hlead : ∑ n ∈ Finset.Icc 1 N, (if n = 1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1]
    simp [h1mem]
  have hconst : ∑ _n ∈ Finset.Icc 1 N, (1 - selbergZeroDriftWeight K 1) =
      (N : ℝ) * (1 - selbergZeroDriftWeight K 1) := by
    rw [Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega, nsmul_eq_mul]
  rw [hlead, hconst]

/-- **Exact Zone-I Selberg Residual Formula** (`2 ≤ K`, `1 ≤ N ≤ K`):
at modulus `q = 1`, `progressionResidual K (selbergZeroDriftWeight K) 1 N` equals
`1` minus the cumulative Zone-I divisor sum, cancelling the `1` delta at `n = 1` to leave
`N * (1 - selbergZeroDriftWeight K 1) + (1 / log^2 K) * ∑_{n=1}^N ((Λ * Λ) n - Λ n * log n)`. -/
theorem progressionResidual_selbergZeroDriftWeight_zoneI {K N : ℕ} (hK : 2 ≤ K)
    (hN1 : 1 ≤ N) (hNK : N ≤ K) :
    progressionResidual K (selbergZeroDriftWeight K) (1 : (ZMod 1)ˣ) N =
      (N : ℝ) * (1 - selbergZeroDriftWeight K 1) +
        (1 / (Real.log (K : ℝ)) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N,
            ((ArithmeticFunction.vonMangoldt * ArithmeticFunction.vonMangoldt) n -
              ArithmeticFunction.vonMangoldt n * Real.log (n : ℝ)) := by
  unfold progressionResidual realResidualCoeff
  have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod 1) = ((1 : (ZMod 1)ˣ) : ZMod 1)) =
      Finset.Icc 1 N :=
    Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
  rw [hfilt, Finset.sum_sub_distrib]
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩
  have hlead : ∑ n ∈ Finset.Icc 1 N, (if n = 1 then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq' (Finset.Icc 1 N) 1]
    simp [h1mem]
  have htrunc : ∑ n ∈ Finset.Icc 1 N,
      ∑ k ∈ n.divisors.filter (· ≤ K), selbergZeroDriftWeight K k =
      ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ n.divisors, selbergZeroDriftWeight K k := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
    have hfk : n.divisors.filter (· ≤ K) = n.divisors := by
      refine Finset.filter_eq_self.mpr fun k hk => ?_
      exact (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hk)).trans (hnN.trans hNK)
    rw [hfk]
  rw [hlead, htrunc, sum_divisor_selbergZeroDriftWeight_zoneI hK hN1 hNK]
  ring

/-! ### 7. `ℂ`-Free All-Moduli Antipodal Balance (`EvenLaneBalanced`) & Closed-Form Zero-Drift Symmetrization -/

/-- Real residue-class weight sum `S_a(v) = ∑_{1 ≤ k ≤ K, k ≡ a (mod q)} v(k)` for `a : (ZMod q)ˣ`. -/
def residueWeightSum (q K : ℕ) (v : ℕ → ℝ) (a : (ZMod q)ˣ) : ℝ :=
  ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q)), v k

/-- `ℂ`-free antipodal residue balance: every unit class `a` and its negation `-a` carry equal weight sum. -/
def EvenLaneBalanced (q K : ℕ) (v : ℕ → ℝ) : Prop :=
  ∀ a : (ZMod q)ˣ, residueWeightSum q K v a = residueWeightSum q K v (-a)

/-- For `q = 1` and `q = 2`, `(ZMod q)ˣ` has `a = -a` identically, so every profile is `EvenLaneBalanced`. -/
theorem evenLaneBalanced_of_le_two {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (K : ℕ) (v : ℕ → ℝ) :
    EvenLaneBalanced q K v := by
  let _ : NeZero q := ⟨by omega⟩
  have hcard : Fintype.card (ZMod q)ˣ ≤ 1 := by
    rw [ZMod.card_units_eq_totient]
    have hq_cases : q = 1 ∨ q = 2 := by omega
    rcases hq_cases with rfl | rfl <;> decide
  let _ : Subsingleton (ZMod q)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard
  intro a
  congr 1
  exact Subsingleton.elim a (-a)

/-- Under `EvenLaneBalanced`, the unit-class character sum vanishes for every odd Dirichlet character. -/
theorem sum_units_residueWeightSum_mul_odd_char_eq_zero {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    {χ : DirichletCharacter ℂ q} (hodd : χ (-1 : ZMod q) = -1)
    (hbal : EvenLaneBalanced q K v) :
    ∑ a : (ZMod q)ˣ, (residueWeightSum q K v a : ℂ) * χ (a : ZMod q) = 0 := by
  let S : ℂ := ∑ a : (ZMod q)ˣ, (residueWeightSum q K v a : ℂ) * χ (a : ZMod q)
  have hneg : S = -S := by
    dsimp [S]
    conv_lhs =>
      rw [← Equiv.sum_comp (Equiv.neg (ZMod q)ˣ)]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Equiv.neg_apply, ← hbal a]
    have hval : ((-a : (ZMod q)ˣ) : ZMod q) = (-1 : ZMod q) * (a : ZMod q) := by
      rw [Units.val_neg]
      ring
    rw [hval, map_mul, hodd]
    ring
  have h2 : (2 : ℂ) * S = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **`EvenLaneBalanced` Kills Every Odd Dirichlet Character Sum**:
if `χ (-1 : ZMod q) = -1` and `EvenLaneBalanced q K v`, then `∑_{k=1}^K v(k) χ(k) = 0`. -/
theorem sum_mul_odd_char_eq_zero_of_evenLaneBalanced {q K : ℕ} {v : ℕ → ℝ}
    {χ : DirichletCharacter ℂ q} (hodd : χ (-1 : ZMod q) = -1)
    (hbal : EvenLaneBalanced q K v) :
    ∑ k ∈ Finset.Icc 1 K, (v k : ℂ) * χ (k : ZMod q) = 0 := by
  classical
  rcases eq_or_ne q 0 with rfl | hq0
  · refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
    rcases eq_or_ne k 1 with rfl | hk_ne1
    · have h1 : residueWeightSum 0 K v 1 = v 1 := by
        unfold residueWeightSum
        have hfilt : (Finset.Icc 1 K).filter
            (fun m : ℕ => (m : ZMod 0) = ((1 : (ZMod 0)ˣ) : ZMod 0)) = {1} := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Units.val_one]
          constructor
          · rintro ⟨_, hm⟩
            exact Int.ofNat.inj hm
          · rintro rfl
            exact ⟨⟨le_rfl, hkK⟩, rfl⟩
        rw [hfilt, Finset.sum_singleton]
      have hm1 : residueWeightSum 0 K v (-1) = 0 := by
        unfold residueWeightSum
        refine Finset.sum_eq_zero fun m hm => ?_
        exfalso
        have hmf := Finset.mem_filter.mp hm
        have hm1_le : 1 ≤ m := (Finset.mem_Icc.mp hmf.1).1
        have hcast : (m : ℤ) = -1 := hmf.2
        omega
      have hv1 : v 1 = 0 := by linarith [hbal 1]
      simp [hv1]
    · have hnu : ¬ IsUnit (k : ZMod 0) := by
        intro hu
        rcases Int.isUnit_iff.mp hu with h1 | hm1
        · exact hk_ne1 (Int.ofNat.inj h1)
        · have hcast : (k : ℤ) = -1 := hm1
          omega
      rw [MulChar.map_nonunit χ hnu, mul_zero]
  · let _ : NeZero q := ⟨hq0⟩
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K)
      (fun k : ℕ => IsUnit (k : ZMod q))]
    have hnonunit : ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)),
        (v k : ℂ) * χ (k : ZMod q) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [MulChar.map_nonunit χ (Finset.mem_filter.mp hk).2, mul_zero]
    rw [hnonunit, add_zero]
    have hpart : (Finset.Icc 1 K).filter (fun k : ℕ => IsUnit (k : ZMod q)) =
        Finset.univ.biUnion (fun a : (ZMod q)ˣ =>
          (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q))) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk, hu⟩
        exact ⟨hu.unit, hk, hu.unit_spec.symm⟩
      · rintro ⟨a, hk, ha⟩
        exact ⟨hk, ha ▸ a.isUnit⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q)ˣ))
        (fun a : (ZMod q)ˣ =>
          (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q))) := by
      intro a₁ _ a₂ _ hne
      refine Finset.disjoint_left.mpr fun k hk1 hk2 => hne ?_
      exact Units.ext ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hgroup : (∑ a : (ZMod q)ˣ,
        ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q)),
          (v k : ℂ) * χ (k : ZMod q)) =
        ∑ a : (ZMod q)ˣ, (residueWeightSum q K v a : ℂ) * χ (a : ZMod q) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold residueWeightSum
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [hgroup]
    exact sum_units_residueWeightSum_mul_odd_char_eq_zero hodd hbal

/-- Closed-form antipodal residue discrepancy coefficient `(S_a(v) - S_{-a}(v)) / (2 * q)`. -/
noncomputable def evenLaneShift (q K : ℕ) (v : ℕ → ℝ) (a : (ZMod q)ˣ) : ℝ :=
  (residueWeightSum q K v a - residueWeightSum q K v (-a)) / (2 * (q : ℝ))

/-- **Closed-Form 2-Point Zero-Drift Residue Symmetrizer (`evenLaneProject`)**:
perturbs each unit residue class `a : (ZMod q)ˣ` at its canonical representative `r_a = a.val`
by `+ r_a * c_a` and at `r_a + q` by `- (r_a + q) * c_a`, where `c_a = evenLaneShift q K v a`. -/
noncomputable def evenLaneProject (q K : ℕ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if hq : q = 0 then v k
  else
    letI : NeZero q := ⟨hq⟩
    v k + ∑ a : (ZMod q)ˣ,
      ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
        (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0))

private lemma unit_val_bounds_and_casts {q : ℕ} (hq : 2 ≤ q) (a : (ZMod q)ˣ) :
    1 ≤ (a : ZMod q).val ∧
      (a : ZMod q).val ≤ q - 1 ∧
      (((a : ZMod q).val : ℕ) : ZMod q) = (a : ZMod q) ∧
      ((((a : ZMod q).val + q : ℕ)) : ZMod q) = (a : ZMod q) ∧
      Nat.Coprime (a : ZMod q).val q ∧
      Nat.Coprime ((a : ZMod q).val + q) q := by
  let _ : NeZero q := ⟨by omega⟩
  let _ : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hne0 : (a : ZMod q) ≠ 0 := a.isUnit.ne_zero
  have hval_ne0 : (a : ZMod q).val ≠ 0 := fun h => hne0 ((ZMod.val_eq_zero (a : ZMod q)).mp h)
  have hval_lt : (a : ZMod q).val < q := ZMod.val_lt (a : ZMod q)
  have hcast1 : (((a : ZMod q).val : ℕ) : ZMod q) = (a : ZMod q) :=
    ZMod.natCast_zmod_val (a : ZMod q)
  have hcast2 : ((((a : ZMod q).val + q : ℕ)) : ZMod q) = (a : ZMod q) := by
    rw [Nat.cast_add, hcast1, ZMod.natCast_self, add_zero]
  have hcop1 : Nat.Coprime (a : ZMod q).val q :=
    (ZMod.isUnit_iff_coprime (a : ZMod q).val q).mp (hcast1.symm ▸ a.isUnit)
  have hcop2 : Nat.Coprime ((a : ZMod q).val + q) q :=
    (ZMod.isUnit_iff_coprime ((a : ZMod q).val + q) q).mp (hcast2.symm ▸ a.isUnit)
  refine ⟨by omega, by omega, hcast1, hcast2, hcop1, hcop2⟩

/-- Fixed-point idempotence: if `EvenLaneBalanced q K v` already holds, `evenLaneProject q K v = v`. -/
theorem evenLaneProject_eq_self_of_evenLaneBalanced {q K : ℕ} {v : ℕ → ℝ}
    (hbal : EvenLaneBalanced q K v) :
    evenLaneProject q K v = v := by
  funext k
  unfold evenLaneProject
  split_ifs with hq
  · rfl
  · have hzero : ∀ a : (ZMod q)ˣ, evenLaneShift q K v a = 0 := by
      intro a
      unfold evenLaneShift
      rw [hbal a, sub_self, zero_div]
    simp [hzero]

/-- For `q ≤ 2` (`q ∈ {0, 1, 2}`), `evenLaneProject q K v = v` unconditionally for all `K`. -/
theorem evenLaneProject_eq_self_of_le_two {q : ℕ} (hq : q ≤ 2) (K : ℕ) (v : ℕ → ℝ) :
    evenLaneProject q K v = v := by
  rcases eq_or_ne q 0 with rfl | hq0
  · funext k
    simp [evenLaneProject]
  · exact evenLaneProject_eq_self_of_evenLaneBalanced
      (evenLaneBalanced_of_le_two (Nat.pos_of_ne_zero hq0) hq K v)

/-- Outside `Finset.Icc 1 K` (`k = 0` or `K < k`), `evenLaneProject q K v` leaves `v` unchanged
whenever `2 * q ≤ K`. -/
theorem evenLaneProject_eq_of_not_mem_Icc {q K k : ℕ} (hK : 2 * q ≤ K) (v : ℕ → ℝ)
    (hk : k ∉ Finset.Icc 1 K) :
    evenLaneProject q K v k = v k := by
  by_cases hq2 : q ≤ 2
  · rw [evenLaneProject_eq_self_of_le_two hq2 K v]
  · have hq0 : q ≠ 0 := by omega
    have hq_ge2 : 2 ≤ q := by omega
    let _ : NeZero q := ⟨hq0⟩
    unfold evenLaneProject
    simp only [hq0, ↓reduceDIte]
    suffices h0 : ∑ a : (ZMod q)ˣ,
        ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
          (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0)) = 0 by
      rw [h0, add_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨hr1, hrq, _, _, _, _⟩ := unit_val_bounds_and_casts hq_ge2 a
    have hne1 : k ≠ (a : ZMod q).val := fun heq =>
      hk (heq ▸ Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
    have hne2 : k ≠ (a : ZMod q).val + q := fun heq =>
      hk (heq ▸ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simp [hne1, hne2]

/-- `evenLaneProject` preserves `CoprimeSupported q K` unconditionally for all `q, K : ℕ`. -/
theorem coprimeSupported_evenLaneProject {q K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) :
    CoprimeSupported q K (evenLaneProject q K v) := by
  by_cases hq2 : q ≤ 2
  · rw [evenLaneProject_eq_self_of_le_two hq2 K v]
    exact hcop
  · have hq0 : q ≠ 0 := by omega
    have hq_ge2 : 2 ≤ q := by omega
    intro k hk hnc
    unfold evenLaneProject
    simp only [hq0, ↓reduceDIte]
    rw [hcop k hk hnc, zero_add]
    refine Finset.sum_eq_zero fun a _ => ?_
    obtain ⟨_, _, _, _, hcop1, hcop2⟩ := unit_val_bounds_and_casts hq_ge2 a
    have hne1 : k ≠ (a : ZMod q).val := fun heq => hnc (heq ▸ hcop1)
    have hne2 : k ≠ (a : ZMod q).val + q := fun heq => hnc (heq ▸ hcop2)
    simp [hne1, hne2]

/-- Exact harmonic sum invariance of `evenLaneProject`: each 2-point perturbation cancels
`(r_a * c_a) / r_a - ((r_a + q) * c_a) / (r_a + q) = 0` identically whenever `2 * q ≤ K`. -/
theorem sum_div_evenLaneProject_eq {q K : ℕ} (hK : 2 * q ≤ K) (v : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, evenLaneProject q K v k / (k : ℝ) =
      ∑ k ∈ Finset.Icc 1 K, v k / (k : ℝ) := by
  by_cases hq2 : q ≤ 2
  · rw [evenLaneProject_eq_self_of_le_two hq2 K v]
  · have hq0 : q ≠ 0 := by omega
    have hq_ge2 : 2 ≤ q := by omega
    let _ : NeZero q := ⟨hq0⟩
    have hexpand : ∑ k ∈ Finset.Icc 1 K, evenLaneProject q K v k / (k : ℝ) =
        (∑ k ∈ Finset.Icc 1 K, v k / (k : ℝ)) +
          ∑ k ∈ Finset.Icc 1 K, ∑ a : (ZMod q)ˣ,
            ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ) -
              (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold evenLaneProject
      simp only [hq0, ↓reduceDIte]
      rw [add_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun a _ => sub_div _ _ _
    rw [hexpand, Finset.sum_comm]
    have hpert : ∑ a : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K,
        ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ) -
          (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      obtain ⟨hr1, hrq, _, _, _, _⟩ := unit_val_bounds_and_casts hq_ge2 a
      rw [Finset.sum_sub_distrib]
      have hmem1 : (a : ZMod q).val ∈ Finset.Icc 1 K :=
        Finset.mem_Icc.mpr ⟨hr1, by omega⟩
      have hmem2 : (a : ZMod q).val + q ∈ Finset.Icc 1 K :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hs1 : ∑ k ∈ Finset.Icc 1 K,
          (if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ) =
          evenLaneShift q K v a := by
        have hite : ∀ k : ℕ,
            (if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ) =
              if k = (a : ZMod q).val then evenLaneShift q K v a else 0 := by
          intro k
          split_ifs with h
          · have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            exact mul_div_cancel_left₀ _ hk_ne
          · simp
        simp_rw [hite]
        rw [Finset.sum_ite_eq' (Finset.Icc 1 K) (a : ZMod q).val]
        simp [hmem1]
      have hs2 : ∑ k ∈ Finset.Icc 1 K,
          (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ) =
          evenLaneShift q K v a := by
        have hite : ∀ k : ℕ,
            (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) / (k : ℝ) =
              if k = (a : ZMod q).val + q then evenLaneShift q K v a else 0 := by
          intro k
          split_ifs with h
          · have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            exact mul_div_cancel_left₀ _ hk_ne
          · simp
        simp_rw [hite]
        rw [Finset.sum_ite_eq' (Finset.Icc 1 K) ((a : ZMod q).val + q)]
        simp [hmem2]
      rw [hs1, hs2, sub_self]
    rw [hpert, add_zero]

/-- `evenLaneProject` preserves `RealZeroNetDrift K` identically whenever `2 * q ≤ K`. -/
theorem realZeroNetDrift_evenLaneProject {q K : ℕ} (hK : 2 * q ≤ K) {v : ℕ → ℝ}
    (hdrift : RealZeroNetDrift K v) :
    RealZeroNetDrift K (evenLaneProject q K v) := by
  unfold RealZeroNetDrift at hdrift ⊢
  rw [sum_div_evenLaneProject_eq hK v, hdrift]

/-- Exact total weight-sum conservation of `evenLaneProject`: for `2 * q ≤ K`, the net weight change
across `{r_a, r_a + q}` is `-q * c_a`, which sums to `0` across antipodal pairs `{a, -a}`. -/
theorem sum_evenLaneProject_eq {q K : ℕ} (hK : 2 * q ≤ K) (v : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, evenLaneProject q K v k =
      ∑ k ∈ Finset.Icc 1 K, v k := by
  by_cases hq2 : q ≤ 2
  · rw [evenLaneProject_eq_self_of_le_two hq2 K v]
  · have hq0 : q ≠ 0 := by omega
    have hq_ge2 : 2 ≤ q := by omega
    let _ : NeZero q := ⟨hq0⟩
    have hexpand : ∑ k ∈ Finset.Icc 1 K, evenLaneProject q K v k =
        (∑ k ∈ Finset.Icc 1 K, v k) +
          ∑ a : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K,
            ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
              (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0)) := by
      unfold evenLaneProject
      simp only [hq0, ↓reduceDIte]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    rw [hexpand]
    have ha_sum : ∀ a : (ZMod q)ˣ,
        ∑ k ∈ Finset.Icc 1 K,
          ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
            (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0)) =
        -(q : ℝ) * evenLaneShift q K v a := by
      intro a
      obtain ⟨hr1, hrq, _, _, _, _⟩ := unit_val_bounds_and_casts hq_ge2 a
      rw [Finset.sum_sub_distrib]
      have hmem1 : (a : ZMod q).val ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hr1, by omega⟩
      have hmem2 : (a : ZMod q).val + q ∈ Finset.Icc 1 K :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hs1 : ∑ k ∈ Finset.Icc 1 K,
          (if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) =
          (((a : ZMod q).val : ℕ) : ℝ) * evenLaneShift q K v a := by
        have hite : ∀ k : ℕ,
            (if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) =
              if k = (a : ZMod q).val then
                (((a : ZMod q).val : ℕ) : ℝ) * evenLaneShift q K v a
              else 0 := by
          intro k
          split_ifs with h <;> simp [h]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' (Finset.Icc 1 K) (a : ZMod q).val]
        simp [hmem1]
      have hs2 : ∑ k ∈ Finset.Icc 1 K,
          (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) =
          ((((a : ZMod q).val + q : ℕ)) : ℝ) * evenLaneShift q K v a := by
        have hite : ∀ k : ℕ,
            (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) =
              if k = (a : ZMod q).val + q then
                ((((a : ZMod q).val + q : ℕ)) : ℝ) * evenLaneShift q K v a
              else 0 := by
          intro k
          split_ifs with h <;> simp [h]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' (Finset.Icc 1 K) ((a : ZMod q).val + q)]
        simp [hmem2]
      rw [hs1, hs2, Nat.cast_add]
      ring
    simp_rw [ha_sum, ← Finset.mul_sum]
    have hshift_sum : ∑ a : (ZMod q)ˣ, evenLaneShift q K v a = 0 := by
      let S : ℝ := ∑ a : (ZMod q)ˣ, evenLaneShift q K v a
      have hneg : S = -S := by
        dsimp [S]
        conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod q)ˣ)]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Equiv.neg_apply, evenLaneShift, neg_neg]
        ring
      linarith
    rw [hshift_sum, mul_zero, add_zero]

/-- `evenLaneProject` preserves `RealZeroDCOffset K` (`∑_{k=1}^K v k = -2`) whenever `2 * q ≤ K`. -/
theorem realZeroDCOffset_evenLaneProject {q K : ℕ} (hK : 2 * q ≤ K) {v : ℕ → ℝ}
    (hdc : RealZeroDCOffset K v) :
    RealZeroDCOffset K (evenLaneProject q K v) := by
  unfold RealZeroDCOffset at hdc ⊢
  rw [sum_evenLaneProject_eq hK v]
  exact hdc

/-- **Sharp `q`-Independent `ℓ¹` Stability Bound for `evenLaneProject`**:
for every modulus `q` and cutoff `K`, `evenLaneProject q K v` inflates `∑_{k=1}^K |v k|` by at most
a universal factor of `3` (sharp at `q = 3, K = 6, v = δ_2`), completely independently of `q`
and `K`. -/
theorem sum_abs_evenLaneProject_le (q K : ℕ) (v : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 K, |evenLaneProject q K v k| ≤
      3 * ∑ k ∈ Finset.Icc 1 K, |v k| := by
  classical
  by_cases hq2 : q ≤ 2
  · rw [evenLaneProject_eq_self_of_le_two hq2 K v]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 K, |v k| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have hq0 : q ≠ 0 := by omega
    have hq_ge2 : 2 ≤ q := by omega
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    let _ : NeZero q := ⟨hq0⟩
    have hpt : ∀ k : ℕ, |evenLaneProject q K v k| ≤
        |v k| + ∑ a : (ZMod q)ˣ,
          ((if k = (a : ZMod q).val then (k : ℝ) * |evenLaneShift q K v a| else 0) +
            (if k = (a : ZMod q).val + q then (k : ℝ) * |evenLaneShift q K v a| else 0)) := by
      intro k
      unfold evenLaneProject
      simp only [hq0, ↓reduceDIte]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      calc |v k + ∑ a : (ZMod q)ˣ,
              ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
                (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0))|
          ≤ |v k| + |∑ a : (ZMod q)ˣ,
              ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
                (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0))| :=
            abs_add_le _ _
        _ ≤ |v k| + ∑ a : (ZMod q)ˣ,
              |(if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
                (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0)| :=
            add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ |v k| + ∑ a : (ZMod q)ˣ,
              (|if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0| +
                |if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0|) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun a _ => abs_sub _ _)
        _ = _ := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            have h1 : |if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0| =
                if k = (a : ZMod q).val then (k : ℝ) * |evenLaneShift q K v a| else 0 := by
              split_ifs <;> simp [abs_mul, abs_of_nonneg hk0]
            have h2 : |if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0| =
                if k = (a : ZMod q).val + q then (k : ℝ) * |evenLaneShift q K v a| else 0 := by
              split_ifs <;> simp [abs_mul, abs_of_nonneg hk0]
            rw [h1, h2]
    have hsum_pt : ∑ k ∈ Finset.Icc 1 K, |evenLaneProject q K v k| ≤
        (∑ k ∈ Finset.Icc 1 K, |v k|) +
          ∑ a : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K,
            ((if k = (a : ZMod q).val then (k : ℝ) * |evenLaneShift q K v a| else 0) +
              (if k = (a : ZMod q).val + q then (k : ℝ) * |evenLaneShift q K v a| else 0)) := by
      calc ∑ k ∈ Finset.Icc 1 K, |evenLaneProject q K v k|
          ≤ ∑ k ∈ Finset.Icc 1 K, (|v k| + ∑ a : (ZMod q)ˣ,
              ((if k = (a : ZMod q).val then (k : ℝ) * |evenLaneShift q K v a| else 0) +
                (if k = (a : ZMod q).val + q then (k : ℝ) * |evenLaneShift q K v a| else 0))) :=
            Finset.sum_le_sum fun k _ => hpt k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hite_le : ∀ (m : ℕ) (C : ℝ), 0 ≤ C →
        ∑ k ∈ Finset.Icc 1 K, (if k = m then (k : ℝ) * C else 0) ≤ (m : ℝ) * C := by
      intro m C hC
      have hrew : ∀ k : ℕ, (if k = m then (k : ℝ) * C else 0) =
          if k = m then (m : ℝ) * C else 0 := fun k => by split_ifs with h <;> simp [h]
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' (Finset.Icc 1 K) m]
      split_ifs
      · exact le_rfl
      · positivity
    have hinner : ∑ a : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K,
          ((if k = (a : ZMod q).val then (k : ℝ) * |evenLaneShift q K v a| else 0) +
            (if k = (a : ZMod q).val + q then (k : ℝ) * |evenLaneShift q K v a| else 0)) ≤
        ∑ a : (ZMod q)ˣ,
          (2 * (((a : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) * |evenLaneShift q K v a| := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [Finset.sum_add_distrib]
      have h1 := hite_le (a : ZMod q).val |evenLaneShift q K v a| (abs_nonneg _)
      have h2 := hite_le ((a : ZMod q).val + q) |evenLaneShift q K v a| (abs_nonneg _)
      rw [Nat.cast_add] at h2
      linarith
    have hval_neg_add : ∀ a : (ZMod q)ˣ,
        (a : ZMod q).val + ((-a : (ZMod q)ˣ) : ZMod q).val = q := by
      intro a
      obtain ⟨hr1, hrq, hcast1, _, _, _⟩ := unit_val_bounds_and_casts hq_ge2 a
      obtain ⟨_, hrnq, hcast_neg, _, _, _⟩ := unit_val_bounds_and_casts hq_ge2 (-a)
      have hsub_cast : (((q - (a : ZMod q).val : ℕ)) : ZMod q) =
          (((-a : (ZMod q)ˣ) : ZMod q).val : ZMod q) := by
        have hadd0 : (((q - (a : ZMod q).val : ℕ)) : ZMod q) + (a : ZMod q) = 0 := by
          conv_lhs => rhs; rw [← hcast1]
          rw [← Nat.cast_add, show q - (a : ZMod q).val + (a : ZMod q).val = q by omega,
            ZMod.natCast_self]
        have heq_neg : (((q - (a : ZMod q).val : ℕ)) : ZMod q) = -(a : ZMod q) :=
          eq_neg_of_add_eq_zero_left hadd0
        exact heq_neg.trans ((Units.val_neg a).symm.trans hcast_neg.symm)
      have hval_eq : q - (a : ZMod q).val = ((-a : (ZMod q)ˣ) : ZMod q).val := by
        calc q - (a : ZMod q).val
            = (((q - (a : ZMod q).val : ℕ)) : ZMod q).val :=
              (ZMod.val_natCast_of_lt (by omega)).symm
          _ = (((-a : (ZMod q)ˣ) : ZMod q).val : ZMod q).val := congrArg ZMod.val hsub_cast
          _ = ((-a : (ZMod q)ˣ) : ZMod q).val := ZMod.val_natCast_of_lt (by omega)
      omega
    have habs_shift_neg : ∀ a : (ZMod q)ˣ,
        |evenLaneShift q K v (-a)| = |evenLaneShift q K v a| := by
      intro a
      have hneg_eq : evenLaneShift q K v (-a) = -evenLaneShift q K v a := by
        unfold evenLaneShift
        rw [neg_neg]
        ring
      rw [hneg_eq, abs_neg]
    let T : ℝ := ∑ a : (ZMod q)ˣ,
      (2 * (((a : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) * |evenLaneShift q K v a|
    have hT_eq : T = ∑ a : (ZMod q)ˣ, 2 * (q : ℝ) * |evenLaneShift q K v a| := by
      have hT_neg : T = ∑ a : (ZMod q)ˣ,
          (2 * ((((-a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) *
            |evenLaneShift q K v a| :=
        (Equiv.sum_comp (Equiv.neg (ZMod q)ˣ) (fun a : (ZMod q)ˣ =>
          (2 * (((a : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) * |evenLaneShift q K v a|)).symm.trans
          (Finset.sum_congr rfl fun a _ => by
            change (2 * ((((-a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) *
                |evenLaneShift q K v (-a)| =
              (2 * ((((-a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) *
                |evenLaneShift q K v a|
            rw [habs_shift_neg])
      have h2T : 2 * T = ∑ a : (ZMod q)ˣ, 4 * (q : ℝ) * |evenLaneShift q K v a| := by
        calc 2 * T = T + T := by ring
          _ = (∑ a : (ZMod q)ˣ,
                (2 * (((a : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) * |evenLaneShift q K v a|) +
              ∑ a : (ZMod q)ˣ,
                (2 * ((((-a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) + (q : ℝ)) *
                  |evenLaneShift q K v a| := by
              conv_lhs => rhs; rw [hT_neg]
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              have hv : (((a : ZMod q).val : ℕ) : ℝ) +
                  ((((-a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℝ) = (q : ℝ) := by
                exact_mod_cast hval_neg_add a
              linear_combination 2 * |evenLaneShift q K v a| * hv
      have hdiv2 : ∑ a : (ZMod q)ˣ, 4 * (q : ℝ) * |evenLaneShift q K v a| =
          2 * ∑ a : (ZMod q)ˣ, 2 * (q : ℝ) * |evenLaneShift q K v a| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      linarith
    have hT_le_res : (∑ a : (ZMod q)ˣ, 2 * (q : ℝ) * |evenLaneShift q K v a|) ≤
        2 * ∑ a : (ZMod q)ˣ, |residueWeightSum q K v a| := by
      have hterm : ∀ a : (ZMod q)ˣ, 2 * (q : ℝ) * |evenLaneShift q K v a| ≤
          |residueWeightSum q K v a| + |residueWeightSum q K v (-a)| := by
        intro a
        unfold evenLaneShift
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * (q : ℝ)),
          mul_div_cancel₀ _ (by positivity : (2 * (q : ℝ)) ≠ 0)]
        exact abs_sub _ _
      calc ∑ a : (ZMod q)ˣ, 2 * (q : ℝ) * |evenLaneShift q K v a|
          ≤ ∑ a : (ZMod q)ˣ, (|residueWeightSum q K v a| + |residueWeightSum q K v (-a)|) :=
            Finset.sum_le_sum fun a _ => hterm a
        _ = (∑ a : (ZMod q)ˣ, |residueWeightSum q K v a|) +
              ∑ a : (ZMod q)ˣ, |residueWeightSum q K v (-a)| := Finset.sum_add_distrib
        _ = 2 * ∑ a : (ZMod q)ˣ, |residueWeightSum q K v a| := by
            have hneg_sum : (∑ a : (ZMod q)ˣ, |residueWeightSum q K v (-a)|) =
                ∑ a : (ZMod q)ˣ, |residueWeightSum q K v a| := by
              conv_rhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod q)ˣ)]
              rfl
            linarith
    have hres_le_v : ∑ a : (ZMod q)ˣ, |residueWeightSum q K v a| ≤
        ∑ k ∈ Finset.Icc 1 K, |v k| := by
      have hpart : (Finset.Icc 1 K).filter (fun k : ℕ => IsUnit (k : ZMod q)) =
          Finset.univ.biUnion (fun a : (ZMod q)ˣ =>
            (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q))) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hk, hu⟩; exact ⟨hu.unit, hk, hu.unit_spec.symm⟩
        · rintro ⟨a, hk, ha⟩; exact ⟨hk, ha ▸ a.isUnit⟩
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q)ˣ))
          (fun a : (ZMod q)ˣ =>
            (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q))) := by
        intro a₁ _ a₂ _ hne
        refine Finset.disjoint_left.mpr fun k hk1 hk2 => hne ?_
        exact Units.ext ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
      calc ∑ a : (ZMod q)ˣ, |residueWeightSum q K v a|
          ≤ ∑ a : (ZMod q)ˣ,
              ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q)), |v k| :=
            Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ => IsUnit (k : ZMod q)), |v k| := by
            rw [hpart, Finset.sum_biUnion hdisj]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, |v k| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => abs_nonneg _)
    linarith

/-- Exact closed-form evaluation of `residueWeightSum` after `evenLaneProject`:
every unit residue class `b` has symmetrized weight sum `(S_b(v) + S_{-b}(v)) / 2`. -/
theorem residueWeightSum_evenLaneProject {q K : ℕ} (hq : 1 ≤ q) (hK : 2 * q ≤ K)
    (v : ℕ → ℝ) (b : (ZMod q)ˣ) :
    residueWeightSum q K (evenLaneProject q K v) b =
      (residueWeightSum q K v b + residueWeightSum q K v (-b)) / 2 := by
  rcases eq_or_ne q 1 with rfl | hq1
  · have hbal1 := evenLaneBalanced_of_le_two le_rfl (by omega) K v
    rw [evenLaneProject_eq_self_of_evenLaneBalanced hbal1, ← hbal1 b]
    ring
  · have hq0 : q ≠ 0 := by omega
    have hq2 : 2 ≤ q := by omega
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    let _ : NeZero q := ⟨hq0⟩
    let Fb := (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (b : ZMod q))
    have hexpand : residueWeightSum q K (evenLaneProject q K v) b =
        residueWeightSum q K v b +
          ∑ a : (ZMod q)ˣ, ∑ k ∈ Fb,
            ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
              (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0)) := by
      unfold residueWeightSum evenLaneProject
      simp only [hq0, ↓reduceDIte]
      change ∑ k ∈ Fb, (v k + _) = (∑ k ∈ Fb, v k) + _
      rw [Finset.sum_add_distrib, Finset.sum_comm]
    rw [hexpand]
    have ha_eval : ∀ a : (ZMod q)ˣ,
        ∑ k ∈ Fb,
          ((if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) -
            (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0)) =
        if a = b then -(q : ℝ) * evenLaneShift q K v b else 0 := by
      intro a
      obtain ⟨hr1, hrq, hcast1, hcast2, _, _⟩ := unit_val_bounds_and_casts hq2 a
      rw [Finset.sum_sub_distrib]
      have hmem1_iff : ((a : ZMod q).val ∈ Fb) ↔ a = b := by
        simp only [Fb, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨_, hmod⟩
          exact Units.ext (hcast1.symm.trans hmod)
        · rintro rfl
          exact ⟨⟨hr1, by omega⟩, hcast1⟩
      have hmem2_iff : ((a : ZMod q).val + q ∈ Fb) ↔ a = b := by
        simp only [Fb, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨_, hmod⟩
          exact Units.ext (hcast2.symm.trans hmod)
        · rintro rfl
          exact ⟨⟨by omega, by omega⟩, hcast2⟩
      have hs1 : ∑ k ∈ Fb,
          (if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) =
          if a = b then (((a : ZMod q).val : ℕ) : ℝ) * evenLaneShift q K v a else 0 := by
        have hite : ∀ k : ℕ,
            (if k = (a : ZMod q).val then (k : ℝ) * evenLaneShift q K v a else 0) =
              if k = (a : ZMod q).val then
                (((a : ZMod q).val : ℕ) : ℝ) * evenLaneShift q K v a
              else 0 := by
          intro k
          split_ifs with h <;> simp [h]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Fb (a : ZMod q).val]
        exact if_congr hmem1_iff rfl rfl
      have hs2 : ∑ k ∈ Fb,
          (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) =
          if a = b then ((((a : ZMod q).val + q : ℕ)) : ℝ) * evenLaneShift q K v a else 0 := by
        have hite : ∀ k : ℕ,
            (if k = (a : ZMod q).val + q then (k : ℝ) * evenLaneShift q K v a else 0) =
              if k = (a : ZMod q).val + q then
                ((((a : ZMod q).val + q : ℕ)) : ℝ) * evenLaneShift q K v a
              else 0 := by
          intro k
          split_ifs with h <;> simp [h]
        simp_rw [hite]
        rw [Finset.sum_ite_eq' Fb ((a : ZMod q).val + q)]
        exact if_congr hmem2_iff rfl rfl
      rw [hs1, hs2]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, Nat.cast_add]
        ring
      · simp [hab]
    simp_rw [ha_eval]
    rw [Finset.sum_ite_eq' Finset.univ b]
    simp only [Finset.mem_univ, ↓reduceIte]
    unfold evenLaneShift
    field_simp [hq_ne]
    ring

/-- `evenLaneProject q K v` achieves `EvenLaneBalanced q K` for all `1 ≤ q` and `2 * q ≤ K`. -/
theorem evenLaneBalanced_evenLaneProject {q K : ℕ} (hq : 1 ≤ q) (hK : 2 * q ≤ K) (v : ℕ → ℝ) :
    EvenLaneBalanced q K (evenLaneProject q K v) := by
  intro a
  rw [residueWeightSum_evenLaneProject hq hK v a,
    residueWeightSum_evenLaneProject hq hK v (-a), neg_neg]
  ring

/-- Exact projector idempotence: `evenLaneProject q K (evenLaneProject q K v) = evenLaneProject q K v`
whenever `2 * q ≤ K`. -/
theorem evenLaneProject_idem {q K : ℕ} (hK : 2 * q ≤ K) (v : ℕ → ℝ) :
    evenLaneProject q K (evenLaneProject q K v) = evenLaneProject q K v := by
  rcases eq_or_ne q 0 with rfl | hq0
  · exact evenLaneProject_eq_self_of_le_two (by omega) K _
  · exact evenLaneProject_eq_self_of_evenLaneBalanced
      (evenLaneBalanced_evenLaneProject (Nat.pos_of_ne_zero hq0) hK v)

/-- **Unified 2-Point Residue Symmetrization Specification (`3 ≤ q`, `2 * q ≤ K`)**:
`evenLaneProject q K v` simultaneously preserves `CoprimeSupported q K` and `RealZeroNetDrift K`
while achieving `EvenLaneBalanced q K` in closed rational form without matrix inversion or
Bernoulli division. -/
theorem evenLaneProject_spec {q K : ℕ} (hq : 3 ≤ q) (hK : 2 * q ≤ K) {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) :
    CoprimeSupported q K (evenLaneProject q K v) ∧
      RealZeroNetDrift K (evenLaneProject q K v) ∧
      EvenLaneBalanced q K (evenLaneProject q K v) :=
  ⟨coprimeSupported_evenLaneProject hcop,
    realZeroNetDrift_evenLaneProject hK hdrift,
    evenLaneBalanced_evenLaneProject (by omega) hK v⟩

/-- **Simultaneous Double-Zero-Mode & Antipodal-Balance Specification (`1 ≤ q`, `2 * q ≤ K`)**:
`evenLaneProject q K v` preserves `CoprimeSupported q K`, `RealZeroNetDrift K`, and
`RealZeroDCOffset K`, achieves `EvenLaneBalanced q K`, and obeys the `q`-independent `3×` `ℓ¹`
bound `∑_{k=1}^K |evenLaneProject q K v k| ≤ 3 * ∑_{k=1}^K |v k|`. -/
theorem evenLaneProject_doubleZeroMode_spec {q K : ℕ} (hq : 1 ≤ q) (hK : 2 * q ≤ K) {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v)
    (hdc : RealZeroDCOffset K v) :
    CoprimeSupported q K (evenLaneProject q K v) ∧
      RealZeroNetDrift K (evenLaneProject q K v) ∧
      RealZeroDCOffset K (evenLaneProject q K v) ∧
      EvenLaneBalanced q K (evenLaneProject q K v) ∧
      ∑ k ∈ Finset.Icc 1 K, |evenLaneProject q K v k| ≤
        3 * ∑ k ∈ Finset.Icc 1 K, |v k| :=
  ⟨coprimeSupported_evenLaneProject hcop,
    realZeroNetDrift_evenLaneProject hK hdrift,
    realZeroDCOffset_evenLaneProject hK hdc,
    evenLaneBalanced_evenLaneProject hq hK v,
    sum_abs_evenLaneProject_le q K v⟩

/-! ### 8. Finite-Window Convex Duality, Positive Discrete Hardy–Virial Identity & Zone-I Möbius Elimination (`ℂ`-Free) -/

/-- Finite-horizon dual `+1`-shift Virial energy `∑_{N=1}^M N(N + 1)(W_N - W_{N+1})^2`. -/
def dualVirialEnergy (M : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ N ∈ Finset.Icc 1 M, (N : ℝ) * ((N : ℝ) + 1) * (W N - W (N + 1)) ^ 2

/-- Modulus `q = 1` sublattice sum `(T_k W) = ∑_{m=1}^{⌊M/k⌋} W(k * m)`. -/
def sublatticeSum (k M : ℕ) (W : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 (M / k), W (k * m)

private lemma sum_Icc_sub_succ_eq (W : ℕ → ℝ) {n M : ℕ} (hnM : n ≤ M) :
    ∑ N ∈ Finset.Icc n M, (W N - W (N + 1)) = W n - W (M + 1) := by
  induction M, hnM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ihm =>
    rw [Finset.sum_Icc_succ_top (by omega : n ≤ m + 1), ihm]
    ring

/-- **Exact Discrete Summation-by-Parts Pairing (`ℂ`-Free)**:
for any horizon `M : ℕ`, primal weights `v`, and dual potential `W` vanishing at `M + 1`,
pairing `progressionResidual K v 1` against `W N - W (N + 1)` extracts `W 1` minus the primal-dual
sublattice pairing `∑_{k=1}^K v(k) * sublatticeSum k M W`. -/
theorem sum_progressionResidual_mul_diff_eq (K M : ℕ) (v : ℕ → ℝ) {W : ℕ → ℝ}
    (hWM : W (M + 1) = 0) :
    ∑ N ∈ Finset.Icc 1 M,
        progressionResidual K v (1 : (ZMod 1)ˣ) N * (W N - W (N + 1)) =
      W 1 - ∑ k ∈ Finset.Icc 1 K, v k * sublatticeSum k M W := by
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · simp [sublatticeSum, hWM]
  · have hP : ∀ N : ℕ,
        progressionResidual K v (1 : (ZMod 1)ˣ) N =
          ∑ n ∈ Finset.Icc 1 N, realResidualCoeff K v n := by
      intro N
      unfold progressionResidual
      have hfilt : (Finset.Icc 1 N).filter
          (fun n : ℕ => (n : ZMod 1) = ((1 : (ZMod 1)ˣ) : ZMod 1)) = Finset.Icc 1 N :=
        Finset.filter_true_of_mem fun _ _ => Subsingleton.elim _ _
      rw [hfilt]
    simp_rw [hP, Finset.sum_mul]
    rw [← Finset.sum_sigma (Finset.Icc 1 M) (fun N => Finset.Icc 1 N)
      (fun p => realResidualCoeff K v p.2 * (W p.1 - W (p.1 + 1)))]
    have hswap : (∑ p ∈ (Finset.Icc 1 M).sigma (fun N => Finset.Icc 1 N),
        realResidualCoeff K v p.2 * (W p.1 - W (p.1 + 1))) =
        ∑ p ∈ (Finset.Icc 1 M).sigma (fun n => Finset.Icc n M),
          realResidualCoeff K v p.1 * (W p.2 - W (p.2 + 1)) := by
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨N, n⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · rintro ⟨n, N⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢
        omega
      · rintro ⟨_, _⟩ _; rfl
      · rintro ⟨_, _⟩ _; rfl
      · rintro ⟨_, _⟩ _; rfl
    rw [hswap, Finset.sum_sigma]
    have htel : ∑ n ∈ Finset.Icc 1 M,
        ∑ N ∈ Finset.Icc n M, realResidualCoeff K v n * (W N - W (N + 1)) =
        ∑ n ∈ Finset.Icc 1 M, realResidualCoeff K v n * W n := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [← Finset.mul_sum, sum_Icc_sub_succ_eq W (Finset.mem_Icc.mp hn).2, hWM, sub_zero]
    rw [htel]
    unfold realResidualCoeff
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    congr 1
    · have h1mem : (1 : ℕ) ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hMpos⟩
      have hite : ∀ n : ℕ, (if n = 1 then (1 : ℝ) else 0) * W n = if n = 1 then W 1 else 0 := by
        intro n
        split_ifs with hn1
        · subst hn1; simp
        · simp
      simp_rw [hite]
      rw [Finset.sum_ite_eq' (Finset.Icc 1 M) 1]
      simp [h1mem]
    · simp_rw [Finset.sum_mul]
      rw [← Finset.sum_sigma (Finset.Icc 1 M) (fun n => n.divisors.filter (· ≤ K))
          (fun p => v p.2 * W p.1)]
      unfold sublatticeSum
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sigma (Finset.Icc 1 K) (fun k => Finset.Icc 1 (M / k))
          (fun p => v p.1 * W (p.1 * p.2))]
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 / p.2⟩) (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨n, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hn1, hnM⟩, ⟨hdvd, _⟩, hkK⟩ := hp
        have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hdvd hn1
        exact ⟨⟨hkpos, hkK⟩, Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hkpos, Nat.div_le_div_right hnM⟩
      · rintro ⟨k, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
        obtain ⟨⟨hk1, hkK⟩, ⟨hm1, hmM⟩⟩ := hp
        have hkm_pos : 0 < k * m := Nat.mul_pos hk1 hm1
        refine ⟨⟨hkm_pos, ?_⟩, ⟨dvd_mul_right k m, hkm_pos.ne'⟩, hkK⟩
        calc k * m ≤ k * (M / k) := Nat.mul_le_mul_left k hmM
          _ ≤ M := Nat.mul_div_le M k
      · rintro ⟨n, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
        ext <;> simp [Nat.mul_div_cancel' hp.2.1.1]
      · rintro ⟨k, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        have hkpos : 0 < k := hp.1.1
        ext <;> simp [Nat.mul_div_cancel_left m hkpos]
      · rintro ⟨n, k⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
        simp [Nat.mul_div_cancel' hp.2.1.1]

/-- **General Finite-Window Cauchy–Schwarz Pairing Inequality (`ℂ`-Free)**:
for any `v, W : ℕ → ℝ` with `W (M + 1) = 0`, the squared primal-dual boundary discrepancy is
bounded by `progressionEnergyFin 1 K v M * dualVirialEnergy M W`. -/
theorem sq_pairing_le_progressionEnergyFin_mul_dualVirialEnergy (K M : ℕ) (v : ℕ → ℝ)
    {W : ℕ → ℝ} (hWM : W (M + 1) = 0) :
    (W 1 - ∑ k ∈ Finset.Icc 1 K, v k * sublatticeSum k M W) ^ 2 ≤
      progressionEnergyFin 1 K v M * dualVirialEnergy M W := by
  rw [← sum_progressionResidual_mul_diff_eq K M v hWM]
  let f : ℕ → ℝ := fun N =>
    progressionResidual K v (1 : (ZMod 1)ˣ) N / Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))
  let g : ℕ → ℝ := fun N =>
    Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) * (W N - W (N + 1))
  have hfg : ∑ N ∈ Finset.Icc 1 M,
      progressionResidual K v (1 : (ZMod 1)ˣ) N * (W N - W (N + 1)) =
      ∑ N ∈ Finset.Icc 1 M, f N * g N := by
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hpos : 0 < (N : ℝ) * ((N : ℝ) + 1) := by positivity
    have hsqrt_ne : Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    dsimp [f, g]
    rw [← mul_assoc, div_mul_cancel₀ _ hsqrt_ne]
  have hf2 : ∑ N ∈ Finset.Icc 1 M, (f N) ^ 2 = progressionEnergyFin 1 K v M := by
    unfold progressionEnergyFin
    have huniv : (Finset.univ : Finset (ZMod 1)ˣ) = {1} := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim r 1
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hnonneg : 0 ≤ (N : ℝ) * ((N : ℝ) + 1) := by positivity
    dsimp [f]
    rw [div_pow, Real.sq_sqrt hnonneg, huniv, Finset.sum_singleton]
  have hg2 : ∑ N ∈ Finset.Icc 1 M, (g N) ^ 2 = dualVirialEnergy M W := by
    unfold dualVirialEnergy
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN1 : 1 ≤ N := (Finset.mem_Icc.mp hN).1
    have hnonneg : 0 ≤ (N : ℝ) * ((N : ℝ) + 1) := by positivity
    dsimp [g]
    rw [mul_pow, Real.sq_sqrt hnonneg]
  rw [hfg, ← hf2, ← hg2]
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M) f g

/-- **Finite-Window Cauchy–Schwarz Weak Duality (`ℂ`-Free)**:
every dual vector `W` vanishing at `M + 1` and annihilating `sublatticeSum k M W` for `1 ≤ k ≤ K`
certifies the primal lower bound `(W 1)^2 ≤ progressionEnergyFin 1 K v M * dualVirialEnergy M W`. -/
theorem sq_le_progressionEnergyFin_mul_dualVirialEnergy (K M : ℕ) (v : ℕ → ℝ)
    {W : ℕ → ℝ} (hWM : W (M + 1) = 0)
    (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = 0) :
    (W 1) ^ 2 ≤ progressionEnergyFin 1 K v M * dualVirialEnergy M W := by
  have hsum0 : ∑ k ∈ Finset.Icc 1 K, v k * sublatticeSum k M W = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hker k hk, mul_zero]
  simpa [hsum0] using sq_pairing_le_progressionEnergyFin_mul_dualVirialEnergy K M v hWM

/-- **Affine `RealZeroNetDrift` Finite-Window Weak Duality (`ℂ`-Free)**:
when `RealZeroNetDrift K v` holds, dual feasibility relaxes from `sublatticeSum k M W = 0` to
`sublatticeSum k M W = c / k` for any scalar Lagrange multiplier `c : ℝ`. -/
theorem sq_le_progressionEnergyFin_mul_dualVirialEnergy_of_zeroNetDrift {K : ℕ} (M : ℕ)
    {v : ℕ → ℝ} (hdrift : RealZeroNetDrift K v) {W : ℕ → ℝ} (hWM : W (M + 1) = 0)
    {c : ℝ} (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = c / (k : ℝ)) :
    (W 1) ^ 2 ≤ progressionEnergyFin 1 K v M * dualVirialEnergy M W := by
  have hsum0 : ∑ k ∈ Finset.Icc 1 K, v k * sublatticeSum k M W = 0 := by
    have hrew : ∑ k ∈ Finset.Icc 1 K, v k * sublatticeSum k M W =
        c * ∑ k ∈ Finset.Icc 1 K, v k / (k : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hker k hk]
      ring
    rw [hrew, hdrift, mul_zero]
  simpa [hsum0] using sq_pairing_le_progressionEnergyFin_mul_dualVirialEnergy K M v hWM

/-- **Affine Double-Zero-Mode (`RealZeroNetDrift` & `RealZeroDCOffset`) Weak Duality (`ℂ`-Free)**:
under both `RealZeroNetDrift K v` and `RealZeroDCOffset K v`, any dual vector satisfying
`sublatticeSum k M W = c₁ / k + c₀` on `1 ≤ k ≤ K` certifies
`(W 1 + 2 * c₀)^2 ≤ progressionEnergyFin 1 K v M * dualVirialEnergy M W`. -/
theorem sq_le_progressionEnergyFin_mul_dualVirialEnergy_of_doubleZeroMode {K : ℕ} (M : ℕ)
    {v : ℕ → ℝ} (hdrift : RealZeroNetDrift K v) (hdc : RealZeroDCOffset K v)
    {W : ℕ → ℝ} (hWM : W (M + 1) = 0) {c₁ c₀ : ℝ}
    (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = c₁ / (k : ℝ) + c₀) :
    (W 1 + 2 * c₀) ^ 2 ≤ progressionEnergyFin 1 K v M * dualVirialEnergy M W := by
  have hsum : ∑ k ∈ Finset.Icc 1 K, v k * sublatticeSum k M W = -2 * c₀ := by
    have hrew : ∑ k ∈ Finset.Icc 1 K, v k * sublatticeSum k M W =
        c₁ * (∑ k ∈ Finset.Icc 1 K, v k / (k : ℝ)) +
          (∑ k ∈ Finset.Icc 1 K, v k) * c₀ := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hker k hk]
      ring
    rw [hrew, hdrift, realZeroDCOffset_iff_sum_eq_neg_two.mp hdc]
    ring
  have hpair := sq_pairing_le_progressionEnergyFin_mul_dualVirialEnergy K M v hWM
  rw [hsum] at hpair
  have heq : (W 1 - -2 * c₀) ^ 2 = (W 1 + 2 * c₀) ^ 2 := by ring
  rwa [heq] at hpair

/-- Direct finite-window weak-duality specialization to Section 6's `selbergZeroDriftWeight K`:
for any horizon `M : ℕ`, scalar drift multiplier `c : ℝ`, and dual test vector `W` with
`W (M + 1) = 0` and `sublatticeSum k M W = c / k` on `1 ≤ k ≤ K`,
`(W 1)^2 ≤ progressionEnergyFin 1 K (selbergZeroDriftWeight K) M * dualVirialEnergy M W`. -/
theorem sq_le_progressionEnergyFin_selbergZeroDriftWeight_mul_dualVirialEnergy
    (K M : ℕ) {W : ℕ → ℝ} (hWM : W (M + 1) = 0) {c : ℝ}
    (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = c / (k : ℝ)) :
    (W 1) ^ 2 ≤
      progressionEnergyFin 1 K (selbergZeroDriftWeight K) M * dualVirialEnergy M W :=
  sq_le_progressionEnergyFin_mul_dualVirialEnergy_of_zeroNetDrift M
    (realZeroNetDrift_selbergZeroDriftWeight K) hWM hker

/-- **Exact Positive Discrete Hardy–Virial Identity (`ℂ`-Free)**:
substituting `u N = √N * W N` with `W (M + 1) = 0` decomposes `dualVirialEnergy M W` into a
boundary term `(2 - √2) u_1^2`, a weighted discrete Dirichlet gradient energy, and a strictly
positive `1 / (4 N)` discrete Hardy curvature potential on `2 ≤ N ≤ M`. -/
theorem dualVirialEnergy_eq_hardy_virial {M : ℕ} (hM : 1 ≤ M) {W : ℕ → ℝ}
    (hWM : W (M + 1) = 0) :
    let u : ℕ → ℝ := fun N => Real.sqrt (N : ℝ) * W N
    dualVirialEnergy M W =
      (2 - Real.sqrt 2) * (u 1) ^ 2 +
        (∑ N ∈ Finset.Icc 1 M,
          Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) * (u N - u (N + 1)) ^ 2) +
        ∑ N ∈ Finset.Icc 2 M,
          (2 * (N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) -
            Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * (u N) ^ 2 := by
  intro u
  have hterm : ∀ N ∈ Finset.Icc 1 M,
      (N : ℝ) * ((N : ℝ) + 1) * (W N - W (N + 1)) ^ 2 =
        Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) * (u N - u (N + 1)) ^ 2 +
          (((N : ℝ) + 1 - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * (u N) ^ 2 +
            ((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * (u (N + 1)) ^ 2) := by
    intro N _
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN1_0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
    let a : ℝ := Real.sqrt (N : ℝ)
    let b : ℝ := Real.sqrt ((N : ℝ) + 1)
    have ha2 : a ^ 2 = (N : ℝ) := Real.sq_sqrt hN0
    have hb2 : b ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hN1_0
    have hab : Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) = a * b := Real.sqrt_mul hN0 ((N : ℝ) + 1)
    have huN : u N = a * W N := rfl
    have huN1 : u (N + 1) = b * W (N + 1) := by
      dsimp [u, b]
      rw [Nat.cast_add, Nat.cast_one]
    rw [hab, huN, huN1, ← hb2, ← ha2]
    ring
  unfold dualVirialEnergy
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hsplit1 : (∑ N ∈ Finset.Icc 1 M,
      ((N : ℝ) + 1 - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * (u N) ^ 2) =
      (2 - Real.sqrt 2) * (u 1) ^ 2 +
        ∑ N ∈ Finset.Icc 2 M,
          ((N : ℝ) + 1 - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * (u N) ^ 2 := by
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext N
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
    rw [hIcc, Finset.sum_insert h1not]
    congr 1
    norm_num
  have hshift2 : (∑ N ∈ Finset.Icc 1 M,
      ((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * (u (N + 1)) ^ 2) =
      ∑ N ∈ Finset.Icc 2 M,
        ((N : ℝ) - 1 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * (u N) ^ 2 := by
    have hbij : (∑ N ∈ Finset.Icc 1 M,
        ((N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * (u (N + 1)) ^ 2) =
        ∑ m ∈ Finset.Icc 2 (M + 1),
          ((m : ℝ) - 1 - Real.sqrt ((m : ℝ) * ((m : ℝ) - 1))) * (u m) ^ 2 := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro N hN
        simp only [Finset.mem_Icc] at hN ⊢
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro N _; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        omega
      · intro N _
        have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        congr 1
        have hmul : ((N : ℝ) + 1) * ((N : ℝ) + 1 - 1) = (N : ℝ) * ((N : ℝ) + 1) := by ring
        rw [hmul]
        ring
    rw [hbij, Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 1)]
    have huM1 : u (M + 1) = 0 := by simp [u, hWM]
    rw [huM1]
    simp
  rw [hsplit1, hshift2]
  have hcomb : (∑ N ∈ Finset.Icc 2 M,
        ((N : ℝ) + 1 - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1))) * (u N) ^ 2) +
      (∑ N ∈ Finset.Icc 2 M,
        ((N : ℝ) - 1 - Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * (u N) ^ 2) =
      ∑ N ∈ Finset.Icc 2 M,
        (2 * (N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) -
          Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) * (u N) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun N _ => by ring
  linarith

/-- **Strict Positivity & `1 / (4 N)` Lower Bound for the Discrete Hardy–Virial Curvature Potential**:
for all `2 ≤ N`, `1 / (4 * N) < 2 * N - √(N * (N + 1)) - √(N * (N - 1))`. -/
theorem one_div_four_mul_lt_hardy_virial_potential {N : ℕ} (hN : 2 ≤ N) :
    1 / (4 * (N : ℝ)) <
      2 * (N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) -
        Real.sqrt ((N : ℝ) * ((N : ℝ) - 1)) := by
  have hx2' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set x : ℝ := (N : ℝ)
  have hx2 : 2 ≤ x := hx2'
  have hx_pos : 0 < x := by linarith
  have hx_ne : x ≠ 0 := hx_pos.ne'
  set A : ℝ := Real.sqrt (x * (x + 1))
  set B : ℝ := Real.sqrt (x * (x - 1))
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = x * (x + 1) := Real.sq_sqrt (by nlinarith)
  have hB2 : B ^ 2 = x * (x - 1) := Real.sq_sqrt (by nlinarith)
  have h2AB_lt : 2 * (A * B) < 2 * x ^ 2 - 1 := by
    by_contra hge
    have h1 : 2 * x ^ 2 - 1 ≤ 2 * (A * B) := le_of_not_gt hge
    have hpos : 0 ≤ 2 * x ^ 2 - 1 := by nlinarith
    have hsq : (2 * x ^ 2 - 1) ^ 2 ≤ (2 * (A * B)) ^ 2 :=
      pow_le_pow_left₀ hpos h1 2
    have hAB2 : (2 * (A * B)) ^ 2 = 4 * x ^ 4 - 4 * x ^ 2 := by
      calc (2 * (A * B)) ^ 2 = 4 * A ^ 2 * B ^ 2 := by ring
        _ = 4 * (x * (x + 1)) * (x * (x - 1)) := by rw [hA2, hB2]
        _ = 4 * x ^ 4 - 4 * x ^ 2 := by ring
    nlinarith
  have hsum_sq : (A + B) ^ 2 < (2 * x - 1 / (4 * x)) ^ 2 := by
    have hlhs : (A + B) ^ 2 < 4 * x ^ 2 - 1 := by
      calc (A + B) ^ 2 = A ^ 2 + B ^ 2 + 2 * (A * B) := by ring
        _ = 2 * x ^ 2 + 2 * (A * B) := by rw [hA2, hB2]; ring
        _ < 2 * x ^ 2 + (2 * x ^ 2 - 1) := by linarith
        _ = 4 * x ^ 2 - 1 := by ring
    have hrhs : 4 * x ^ 2 - 1 < (2 * x - 1 / (4 * x)) ^ 2 := by
      have hexp : (2 * x - 1 / (4 * x)) ^ 2 = 4 * x ^ 2 - 1 + (1 / (4 * x)) ^ 2 := by
        field_simp [hx_ne]
        ring
      have hpos : 0 < (1 / (4 * x)) ^ 2 := by positivity
      linarith
    exact hlhs.trans hrhs
  have hAB_lt : A + B < 2 * x - 1 / (4 * x) := by
    by_contra hge
    have h1 : 2 * x - 1 / (4 * x) ≤ A + B := le_of_not_gt hge
    have hinv_le : 1 / (4 * x) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hpos : 0 ≤ 2 * x - 1 / (4 * x) := by linarith
    have hsq : (2 * x - 1 / (4 * x)) ^ 2 ≤ (A + B) ^ 2 :=
      pow_le_pow_left₀ hpos h1 2
    linarith
  linarith

/-- **Quantitative Discrete Hardy–Virial Lower Bound (`ℂ`-Free)**:
combining `dualVirialEnergy_eq_hardy_virial` with `one_div_four_mul_lt_hardy_virial_potential`
drops the nonnegative gradient sum and cancels `(1 / (4 N)) * (√N * W N)^2 = (1 / 4) * (W N)^2`
for every `1 ≤ M` and `W (M + 1) = 0`. -/
theorem hardy_virial_lower_bound {M : ℕ} (hM : 1 ≤ M) {W : ℕ → ℝ} (hWM : W (M + 1) = 0) :
    (2 - Real.sqrt 2) * (W 1) ^ 2 +
        (1 / 4 : ℝ) * ∑ N ∈ Finset.Icc 2 M, (W N) ^ 2 ≤
      dualVirialEnergy M W := by
  have hident := dualVirialEnergy_eq_hardy_virial hM hWM
  dsimp only at hident
  rw [hident]
  have hu1 : (Real.sqrt ((1 : ℕ) : ℝ) * W 1) ^ 2 = (W 1) ^ 2 := by simp
  have hgrad_nonneg : 0 ≤ ∑ N ∈ Finset.Icc 1 M,
      Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) *
        (Real.sqrt (N : ℝ) * W N - Real.sqrt ((N + 1 : ℕ) : ℝ) * W (N + 1)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hpot_ge : (1 / 4 : ℝ) * ∑ N ∈ Finset.Icc 2 M, (W N) ^ 2 ≤
      ∑ N ∈ Finset.Icc 2 M,
        (2 * (N : ℝ) - Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) -
          Real.sqrt ((N : ℝ) * ((N : ℝ) - 1))) *
          (Real.sqrt (N : ℝ) * W N) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun N hN => ?_
    have hN2 : 2 ≤ N := (Finset.mem_Icc.mp hN).1
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hpot := (one_div_four_mul_lt_hardy_virial_potential hN2).le
    have huN_sq : (Real.sqrt (N : ℝ) * W N) ^ 2 = (N : ℝ) * (W N) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN0]
    have hq : (1 / 4 : ℝ) * (W N) ^ 2 =
        (1 / (4 * (N : ℝ))) * ((N : ℝ) * (W N) ^ 2) := by
      field_simp [hN_ne]
    rw [huN_sq, hq]
    exact mul_le_mul_of_nonneg_right hpot (by positivity)
  linarith

/-- **Sharp `1 / 4` Discrete Hardy Inequality (`ℂ`-Free)**:
for every horizon `M : ℕ` and dual vector `W` with `W (M + 1) = 0`,
`(1 / 4) * ∑_{N=1}^M (W N)^2 ≤ dualVirialEnergy M W`. -/
theorem quarter_sum_sq_le_dualVirialEnergy (M : ℕ) {W : ℕ → ℝ} (hWM : W (M + 1) = 0) :
    (1 / 4 : ℝ) * ∑ N ∈ Finset.Icc 1 M, (W N) ^ 2 ≤ dualVirialEnergy M W := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [dualVirialEnergy]
  · have hhv := hardy_virial_lower_bound hM hWM
    have hIcc : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext N
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 M := by simp
    rw [hIcc, Finset.sum_insert h1not, mul_add]
    have hsqrt2 : Real.sqrt 2 ≤ 7 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hw1 : (1 / 4 : ℝ) * (W 1) ^ 2 ≤ (2 - Real.sqrt 2) * (W 1) ^ 2 := by
      nlinarith [sq_nonneg (W 1)]
    linarith

/-- **Exact Zone-I-from-Zone-II Möbius Boundary Elimination (`ℂ`-Free)**:
if `sublatticeSum k M W = 0` for all `1 ≤ k ≤ K`, then every Zone-I coordinate `W r` (`1 ≤ r ≤ K`,
`r ≤ M`) is uniquely determined by Zone-II multiples `r * n` (`K / r + 1 ≤ n ≤ M / r`) weighted by
the truncated Möbius sum `M(⌊K / r⌋; n)`. -/
theorem zoneI_eq_neg_sum_zoneII_of_sublatticeSum_eq_zero {K M r : ℕ} {W : ℕ → ℝ}
    (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = 0)
    (hr : r ∈ Finset.Icc 1 K) (hrM : r ≤ M) :
    W r =
      -∑ n ∈ Finset.Icc (K / r + 1) (M / r),
        (∑ d ∈ n.divisors.filter (· ≤ K / r), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          W (r * n) := by
  obtain ⟨hr1, hrK⟩ := Finset.mem_Icc.mp hr
  have hrpos : 0 < r := hr1
  have hKr_pos : 1 ≤ K / r := Nat.div_pos hrK hrpos
  have hMr_pos : 1 ≤ M / r := Nat.div_pos hrM hrpos
  have hzero_comb : ∑ d ∈ Finset.Icc 1 (K / r),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * sublatticeSum (r * d) M W = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hd1, hdK⟩ := Finset.mem_Icc.mp hd
    have hrd_mem : r * d ∈ Finset.Icc 1 K := by
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hrpos hd1, ?_⟩
      calc r * d ≤ r * (K / r) := Nat.mul_le_mul_left r hdK
        _ ≤ K := Nat.mul_div_le K r
    rw [hker (r * d) hrd_mem, mul_zero]
  have hbij : ∑ d ∈ Finset.Icc 1 (K / r),
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * sublatticeSum (r * d) M W =
      ∑ n ∈ Finset.Icc 1 (M / r),
        (∑ d ∈ n.divisors.filter (· ≤ K / r), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          W (r * n) := by
    unfold sublatticeSum
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sigma (Finset.Icc 1 (K / r)) (fun d => Finset.Icc 1 (M / (r * d)))
        (fun p => ((ArithmeticFunction.moebius p.1 : ℤ) : ℝ) * W ((r * p.1) * p.2)),
      ← Finset.sum_sigma (Finset.Icc 1 (M / r)) (fun n => n.divisors.filter (· ≤ K / r))
        (fun p => ((ArithmeticFunction.moebius p.2 : ℤ) : ℝ) * W (r * p.1))]
    refine Finset.sum_nbij' (fun p => ⟨p.1 * p.2, p.1⟩) (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hd1, hdKr⟩, ⟨hm1, hmM⟩⟩ := hp
      have hdm_pos : 0 < d * m := Nat.mul_pos hd1 hm1
      rw [← Nat.div_div_eq_div_mul M r d] at hmM
      refine ⟨⟨hdm_pos, ?_⟩, ⟨dvd_mul_right d m, hdm_pos.ne'⟩, hdKr⟩
      calc d * m ≤ d * ((M / r) / d) := Nat.mul_le_mul_left d hmM
        _ ≤ M / r := Nat.mul_div_le (M / r) d
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hn1, hnMr⟩, ⟨hdvd, _⟩, hdKr⟩ := hp
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hn1
      rw [← Nat.div_div_eq_div_mul M r d]
      exact ⟨⟨hdpos, hdKr⟩, Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hdpos, Nat.div_le_div_right hnMr⟩
    · rintro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      ext <;> simp [Nat.mul_div_cancel_left m hp.1.1]
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
      ext <;> simp [Nat.mul_div_cancel' hp.2.1.1]
    · rintro ⟨d, m⟩ _
      simp [Nat.mul_assoc]
  rw [hbij] at hzero_comb
  let L : ℕ := min (K / r) (M / r)
  have hsplit : Finset.Icc 1 (M / r) =
      Finset.Icc 1 L ∪ Finset.Icc (K / r + 1) (M / r) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, L, Nat.le_min]
    omega
  have hdisj : Disjoint (Finset.Icc 1 L) (Finset.Icc (K / r + 1) (M / r)) := by
    refine Finset.disjoint_left.mpr fun n hn1 hn2 => ?_
    simp only [Finset.mem_Icc, L, Nat.le_min] at hn1 hn2
    omega
  rw [hsplit, Finset.sum_union hdisj] at hzero_comb
  have hzoneI : ∑ n ∈ Finset.Icc 1 L,
      (∑ d ∈ n.divisors.filter (· ≤ K / r), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
        W (r * n) = W r := by
    have hterm : ∀ n ∈ Finset.Icc 1 L,
        (∑ d ∈ n.divisors.filter (· ≤ K / r), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          W (r * n) = if n = 1 then W r else 0 := by
      intro n hn
      obtain ⟨hn1, hnL⟩ := Finset.mem_Icc.mp hn
      have hnKr : n ≤ K / r := hnL.trans (Nat.min_le_left _ _)
      have hfilt : n.divisors.filter (· ≤ K / r) = n.divisors := by
        refine Finset.filter_eq_self.mpr fun d hd => ?_
        exact (Nat.le_of_dvd hn1 (Nat.dvd_of_mem_divisors hd)).trans hnKr
      rw [hfilt, sum_moebius_divisors_real n]
      split_ifs with heq
      · subst heq; simp
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.Icc 1 L) 1]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 L :=
      Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_min.mpr ⟨hKr_pos, hMr_pos⟩⟩
    simp [h1mem]
  linarith

/-- **Zone-II Nonvanishing Theorem (`ℂ`-Free)**:
no dual vector `W` normalized by `W 1 = 1` on a nonempty window (`1 ≤ K`, `1 ≤ M`) can annihilate
all `K` sublattice sums while vanishing identically on Zone II (`K + 1 ≤ n ≤ M`). -/
theorem exists_zoneII_ne_zero_of_sublatticeSum_eq_zero {K M : ℕ} {W : ℕ → ℝ}
    (hK : 1 ≤ K) (hM : 1 ≤ M)
    (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = 0)
    (hW1 : W 1 = 1) :
    ∃ n ∈ Finset.Icc (K + 1) M, W n ≠ 0 := by
  have h1 := zoneI_eq_neg_sum_zoneII_of_sublatticeSum_eq_zero hker
    (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩) hM
  simp only [Nat.div_one, one_mul, hW1] at h1
  by_contra hall
  push Not at hall
  have hsum0 : ∑ n ∈ Finset.Icc (K + 1) M,
      (∑ d ∈ n.divisors.filter (· ≤ K), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) * W n = 0 :=
    Finset.sum_eq_zero fun n hn => by rw [hall n hn, mul_zero]
  linarith

/-- Finite-support form of `zoneI_eq_neg_sum_zoneII_of_sublatticeSum_eq_zero`: when `W` vanishes
above the window horizon `M` (`∀ n, M < n → W n = 0`), the Zone-I Möbius elimination formula holds
for **every** `r ∈ Finset.Icc 1 K` without requiring `r ≤ M`. -/
theorem zoneI_eq_neg_sum_zoneII_of_supported {K M r : ℕ} {W : ℕ → ℝ}
    (hsupp : ∀ n : ℕ, M < n → W n = 0)
    (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = 0)
    (hr : r ∈ Finset.Icc 1 K) :
    W r =
      -∑ n ∈ Finset.Icc (K / r + 1) (M / r),
        (∑ d ∈ n.divisors.filter (· ≤ K / r), ((ArithmeticFunction.moebius d : ℤ) : ℝ)) *
          W (r * n) := by
  by_cases hrM : r ≤ M
  · exact zoneI_eq_neg_sum_zoneII_of_sublatticeSum_eq_zero hker hr hrM
  · have hMr0 : M / r = 0 := Nat.div_eq_of_lt (lt_of_not_ge hrM)
    have hWr0 : W r = 0 := hsupp r (lt_of_not_ge hrM)
    rw [hMr0, hWr0, Finset.Icc_eq_empty_of_lt (Nat.succ_pos _), Finset.sum_empty, neg_zero]

/-- Boundary-vanishing form of `exists_zoneII_ne_zero_of_sublatticeSum_eq_zero`: under the
standard dual boundary condition `W (M + 1) = 0`, `W 1 = 1` automatically forces `1 ≤ M`, so
Zone II (`K + 1 ≤ n ≤ M`) cannot vanish for any `1 ≤ K` and `M : ℕ`. -/
theorem exists_zoneII_ne_zero_of_boundary_zero {K M : ℕ} {W : ℕ → ℝ}
    (hK : 1 ≤ K) (hWM : W (M + 1) = 0)
    (hker : ∀ k ∈ Finset.Icc 1 K, sublatticeSum k M W = 0)
    (hW1 : W 1 = 1) :
    ∃ n ∈ Finset.Icc (K + 1) M, W n ≠ 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exfalso; linarith
  · exact exists_zoneII_ne_zero_of_sublatticeSum_eq_zero hK hM hker hW1

/-- **Zone-II Buchstab Prime Evaluation (`M(X; p) = +1`)**:
every prime `p > X` (`1 ≤ X`) has truncated Möbius boundary weight `+1`. -/
theorem truncated_moebius_prime_eq_one {X p : ℕ} (hp : p.Prime) (hX : 1 ≤ X) (hpX : X < p) :
    ∑ d ∈ p.divisors.filter (· ≤ X), ((ArithmeticFunction.moebius d : ℤ) : ℝ) = 1 := by
  have hfilt : p.divisors.filter (· ≤ X) = {1} := by
    rw [hp.divisors]
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hfilt, Finset.sum_singleton]
  simp

/-- **Zone-II Buchstab Semiprime Evaluation (`M(X; p * q) = -1`)**:
every semiprime `p * q > X` formed from distinct primes `p, q ≤ X` has truncated Möbius boundary
weight `-1`. -/
theorem truncated_moebius_semiprime_eq_neg_one {X p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpX : p ≤ X) (hqX : q ≤ X) (hpqX : X < p * q) :
    ∑ d ∈ (p * q).divisors.filter (· ≤ X), ((ArithmeticFunction.moebius d : ℤ) : ℝ) = -1 := by
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hne
  have hpq_ne1 : p * q ≠ 1 := by
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    nlinarith
  have htot := sum_moebius_divisors_real (p * q)
  rw [ite_eq_right hpq_ne1,
    ← Finset.sum_filter_add_sum_filter_not (p * q).divisors (· ≤ X)] at htot
  have hcomp : (p * q).divisors.filter (fun d => ¬ d ≤ X) = {p * q} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hgt⟩
      have hpd : p ∣ d := by
        by_contra hnp
        have hcp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnp).symm
        have hd_le_q : d ≤ q := Nat.le_of_dvd hq.pos (hcp.dvd_of_dvd_mul_left hdvd)
        omega
      have hqd : q ∣ d := by
        by_contra hnq
        have hcq : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hnq).symm
        have hd_le_p : d ≤ p := Nat.le_of_dvd hp.pos (hcq.dvd_of_dvd_mul_right hdvd)
        omega
      exact Nat.dvd_antisymm hdvd (hcop.mul_dvd_of_dvd_of_dvd hpd hqd)
    · rintro rfl
      exact ⟨⟨dvd_rfl, (Nat.mul_pos hp.pos hq.pos).ne'⟩, by omega⟩
  have hmu_pq : ((ArithmeticFunction.moebius (p * q) : ℤ) : ℝ) = 1 := by
    have hmul := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_prime hq] at hmul
    norm_num [hmul]
  rw [hcomp, Finset.sum_singleton, hmu_pq] at htot
  linarith

/-- **Zone-II Buchstab Composite-Multiple Elimination (`M(X; m * p) = 0`)**:
for any prime `p > X` and multiplier `2 ≤ m ≤ X` (which covers all composites `m * p ≤ X^2` with
a prime factor `p > X`), the truncated Möbius boundary weight vanishes identically. -/
theorem truncated_moebius_mul_prime_eq_zero {X m p : ℕ}
    (hp : p.Prime) (hm2 : 2 ≤ m) (hmX : m ≤ X) (hpX : X < p) :
    ∑ d ∈ (m * p).divisors.filter (· ≤ X), ((ArithmeticFunction.moebius d : ℤ) : ℝ) = 0 := by
  have hfilt : (m * p).divisors.filter (· ≤ X) = m.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, _⟩, hdX⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.mul_pos (by omega) hp.pos)
      have hnp : ¬ p ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos (by omega)
      have hcp : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnp).symm
      exact ⟨hcp.dvd_of_dvd_mul_right hdvd, by omega⟩
    · rintro ⟨hdvd, _⟩
      have hd_le_m : d ≤ m := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨dvd_mul_of_dvd_left hdvd p, (Nat.mul_pos (by omega) hp.pos).ne'⟩, by omega⟩
  rw [hfilt, sum_moebius_divisors_real m, ite_eq_right (by omega : m ≠ 1)]

/-! ### 9. Exact 2-Zero Complex Cauchy–Blaschke `Home` Bound & Real Quadratic Convolution Positivity -/

private lemma star_ofReal_cpow {t : ℝ} (ht : 0 < t) (s : ℂ) :
    star ((t : ℂ) ^ s) = (t : ℂ) ^ (star s) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.cpow_def_of_ne_zero ht_ne,
    ← Complex.ofReal_log ht.le, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal]

private lemma continuousOn_ofReal_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ s) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have heq : Set.EqOn (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * s))
      (fun t : ℝ => (t : ℂ) ^ s) (Set.Icc a b) := by
    intro t ht
    dsimp only
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht_pos.le]
  refine ContinuousOn.congr ?_ heq.symm
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le ha ht.1).ne'
  exact Complex.continuous_exp.comp_continuousOn
    ((Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)

private lemma intervalIntegrable_ofReal_cpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) :
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ s) volume a b :=
  (continuousOn_ofReal_cpow ha hab s).intervalIntegrable

private lemma intervalIntegrable_re_of_continuousOn {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    IntervalIntegrable (fun t => (f t).re) volume a b :=
  (Complex.continuous_re.comp_continuousOn hf).intervalIntegrable

private lemma intervalIntegral_re_of_continuousOn {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    (∫ t in a..b, (f t).re) = (∫ t in a..b, f t).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume))
  simpa only [Function.comp_def, Complex.reCLM_apply] using h

private lemma hasDerivAt_ofReal_cpow_antideriv {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z + 1 ≠ 0) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (z + 1) / (z + 1)) ((t : ℂ) ^ z) t := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_log ht.ne').ofReal_comp
  have hlin : HasDerivAt (fun x : ℝ => (Real.log x : ℂ) * (z + 1))
      (((t⁻¹ : ℝ) : ℂ) * (z + 1)) t := hlog.mul_const (z + 1)
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (z + 1)))
      (Complex.exp ((Real.log t : ℂ) * (z + 1)) * (((t⁻¹ : ℝ) : ℂ) * (z + 1))) t :=
    hlin.cexp
  have hdiv : HasDerivAt (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (z + 1)) / (z + 1))
      (Complex.exp ((Real.log t : ℂ) * (z + 1)) * (((t⁻¹ : ℝ) : ℂ) * (z + 1)) / (z + 1)) t :=
    hexp.div_const (z + 1)
  have hval : Complex.exp ((Real.log t : ℂ) * (z + 1)) * (((t⁻¹ : ℝ) : ℂ) * (z + 1)) / (z + 1) =
      (t : ℂ) ^ z := by
    have h1 : Complex.exp ((Real.log t : ℂ) * (z + 1)) = (t : ℂ) ^ (z + 1) := by
      rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht.le]
    have h2 : ((t⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (-1 : ℂ) := by
      rw [Complex.ofReal_inv, Complex.cpow_neg_one]
    have hcancel : (t : ℂ) ^ (z + 1) * ((t : ℂ) ^ (-1 : ℂ) * (z + 1)) / (z + 1) =
        (t : ℂ) ^ (z + 1) * (t : ℂ) ^ (-1 : ℂ) := by
      rw [← mul_assoc, mul_div_cancel_right₀ _ hz]
    rw [h1, h2, hcancel, ← Complex.cpow_add _ _ ht_ne]
    congr 1
    ring
  rw [hval] at hdiv
  refine hdiv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with x hx
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx_ne, ← Complex.ofReal_log hx.le]

private lemma intervalIntegral_ofReal_cpow_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {z : ℂ} (hz : z + 1 ≠ 0) :
    (∫ t in a..b, (t : ℂ) ^ z) = ((b : ℂ) ^ (z + 1) - (a : ℂ) ^ (z + 1)) / (z + 1) := by
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (z + 1) / (z + 1)) ((t : ℂ) ^ z) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_ofReal_cpow_antideriv (lt_of_lt_of_le ha ht.1) hz
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_ofReal_cpow ha hab z)]
  ring

private lemma tendsto_sum_intervalIntegral_cpow {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun M : ℕ => ∑ N ∈ Finset.Icc 1 M, ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-s))
      atTop (𝓝 (1 / (s - 1))) := by
  have hs1_ne : s - 1 ≠ 0 := by
    intro h
    have hre : (s - 1).re = 0 := by rw [h]; simp
    simp only [sub_re, one_re] at hre
    linarith
  have hz_ne : -s + 1 ≠ 0 := by
    intro h
    apply hs1_ne
    linear_combination -h
  have htel : ∀ M : ℕ,
      (∑ N ∈ Finset.Icc 1 M, ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-s)) =
        (1 - (((M : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) := by
    intro M
    induction M with
    | zero =>
      simp
    | succ m ihm =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ihm]
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 := by linarith
      rw [intervalIntegral_ofReal_cpow_eq hm_pos hm_le hz_ne]
      have hexp : -s + 1 = 1 - s := by ring
      have hcast1 : (((m + 1 : ℕ) : ℝ) : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      have hcast2 : ((((m + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) =
          ((((m + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := rfl
      rw [hexp, hcast1]
      push_cast
      field_simp [hs1_ne, (show (1 - s) ≠ 0 by intro h; apply hs1_ne; linear_combination -h)]
      ring
  simp_rw [htel]
  have htend_norm : Tendsto (fun M : ℕ => ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)‖) atTop (𝓝 0) := by
    have heq : (fun M : ℕ => ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)‖) =
        fun M : ℕ => ((M : ℝ) + 1) ^ (-(s.re - 1)) := by
      ext M
      have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
      congr 1
      simp only [sub_re, one_re]
      ring
    rw [heq]
    have hadd : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp hadd
  have htend_zero : Tendsto (fun M : ℕ => (((M : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr htend_norm
  have htend_sub := (tendsto_const_nhds (x := (1 : ℂ))).sub htend_zero
  rw [sub_zero] at htend_sub
  exact htend_sub.div_const (s - 1)

private lemma setIntegral_discreteResidual_cpow_split {q : ℕ} (χ : DirichletCharacter ℂ q)
    (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) (M : ℕ) :
    (∫ t in Ioi (1 : ℝ), discreteResidual χ K w ⌊t⌋₊ * (t : ℂ) ^ (-s - 1)) =
      (∑ N ∈ Finset.Icc 1 M,
        discreteResidual χ K w N * ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-s - 1)) +
      ∫ t in Ioi ((M : ℝ) + 1), discreteResidual χ K w ⌊t⌋₊ * (t : ℂ) ^ (-s - 1) := by
  let f : ℝ → ℂ := fun t => discreteResidual χ K w ⌊t⌋₊ * (t : ℂ) ^ (-s - 1)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (1 : ℝ))) := by
    have hstep_meas : Measurable (fun t : ℝ => discreteResidual χ K w ⌊t⌋₊) :=
      (measurable_from_nat (f := fun n : ℕ => discreteResidual χ K w n)).comp Nat.measurable_floor
    have hcpow_cont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
      have heq : Set.EqOn (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (-s - 1)))
          (fun t : ℝ => (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
        intro t ht
        dsimp only
        have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
        rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht_pos.le]
      refine ContinuousOn.congr ?_ heq.symm
      have hlog : ContinuousOn Real.log (Ioi (1 : ℝ)) :=
        Real.continuousOn_log.mono fun t ht => (lt_trans zero_lt_one ht).ne'
      exact Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)
    exact hstep_meas.aestronglyMeasurable.mul
      (hcpow_cont.aestronglyMeasurable measurableSet_Ioi)
  have hf_int : IntegrableOn f (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => B * t ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
    refine hdom.mono' hf_meas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    change 1 < t at ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    dsimp [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hB ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht.le)))
      (Real.rpow_nonneg ht_pos.le _)
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 1)]
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have ha : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
    have hab : (M : ℝ) + 1 ≤ ((M + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    have hf_Ioc : IntegrableOn f (Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1)) :=
      hf_int.mono_set (fun t ht => lt_of_le_of_lt ha ht.1)
    have hf_Ioi : IntegrableOn f (Ioi (((M + 1 : ℕ) : ℝ) + 1)) :=
      hf_int.mono_set (Ioi_subset_Ioi (ha.trans hab))
    have hunion : Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1) ∪ Ioi (((M + 1 : ℕ) : ℝ) + 1) =
        Ioi ((M : ℝ) + 1) := Ioc_union_Ioi_eq_Ioi hab
    have hsplit : (∫ t in Ioi ((M : ℝ) + 1), f t) =
        (∫ t in Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1), f t) +
          ∫ t in Ioi (((M + 1 : ℕ) : ℝ) + 1), f t := by
      rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hf_Ioc hf_Ioi]
    have hstep : (∫ t in Ioc ((M : ℝ) + 1) (((M + 1 : ℕ) : ℝ) + 1), f t) =
        discreteResidual χ K w (M + 1) *
          ∫ t in ((M + 1 : ℕ) : ℝ)..(((M + 1 : ℕ) : ℝ) + 1), (t : ℂ) ^ (-s - 1) := by
      have hcast : ((M : ℝ) + 1) = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ t in Ioo ((M + 1 : ℕ) : ℝ) (((M + 1 : ℕ) : ℝ) + 1), f t =
          ∫ t in Ioo ((M + 1 : ℕ) : ℝ) (((M + 1 : ℕ) : ℝ) + 1),
            discreteResidual χ K w (M + 1) * (t : ℂ) ^ (-s - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht.1.le
        have hfl : ⌊t⌋₊ = M + 1 := (Nat.floor_eq_iff ht0).mpr ⟨ht.1.le, ht.2⟩
        simp [f, hfl]
      rw [hcongr, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul]
    rw [hsplit, hstep, add_assoc]

private lemma tendsto_sum_discreteResidual_cpow_of_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {ρ : ℂ} (hρ_pos : 0 < ρ.re) (hρ_one : ρ.re < 1) (hzero : χ.LFunction ρ = 0) :
    Tendsto (fun M : ℕ => ∑ N ∈ Finset.Icc 1 M,
        discreteResidual χ K w N * ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ - 1))
      atTop (𝓝 (1 / ρ)) := by
  have hρ_ne0 : ρ ≠ 0 := by intro h; simp [h] at hρ_pos
  have hρ_ne1 : ρ ≠ 1 := by intro h; simp [h] at hρ_one
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 1 le_rfl)
  have hident := analytic_continuation_discreteResidual χ K w hB hρ_pos hρ_ne1
  rw [hzero, mul_zero, sub_zero] at hident
  set I : ℂ := ∫ t in Ioi (1 : ℝ), discreteResidual χ K w ⌊t⌋₊ * (t : ℂ) ^ (-ρ - 1)
  have hI_eq : I = 1 / ρ := by
    apply mul_left_cancel₀ hρ_ne0
    rw [← hident, mul_one_div_cancel hρ_ne0]
  rw [← hI_eq]
  let f : ℝ → ℂ := fun t => discreteResidual χ K w ⌊t⌋₊ * (t : ℂ) ^ (-ρ - 1)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi (1 : ℝ))) := by
    have hstep_meas : Measurable (fun t : ℝ => discreteResidual χ K w ⌊t⌋₊) :=
      (measurable_from_nat (f := fun n : ℕ => discreteResidual χ K w n)).comp Nat.measurable_floor
    have hcpow_cont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-ρ - 1)) (Ioi (1 : ℝ)) := by
      have heq : Set.EqOn (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (-ρ - 1)))
          (fun t : ℝ => (t : ℂ) ^ (-ρ - 1)) (Ioi (1 : ℝ)) := by
        intro t ht
        dsimp only
        have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
        rw [Complex.cpow_def_of_ne_zero ht_ne, ← Complex.ofReal_log ht_pos.le]
      refine ContinuousOn.congr ?_ heq.symm
      have hlog : ContinuousOn Real.log (Ioi (1 : ℝ)) :=
        Real.continuousOn_log.mono fun t ht => (lt_trans zero_lt_one ht).ne'
      exact Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn hlog).mul continuousOn_const)
    exact hstep_meas.aestronglyMeasurable.mul
      (hcpow_cont.aestronglyMeasurable measurableSet_Ioi)
  have hf_int : IntegrableOn f (Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => B * t ^ (-ρ.re - 1)) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul B
    refine hdom.mono' hf_meas ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    change 1 < t at ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    dsimp [f]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-ρ - 1).re = -ρ.re - 1 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hB ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht.le)))
      (Real.rpow_nonneg ht_pos.le _)
  have htail_zero : Tendsto (fun M : ℕ => ∫ t in Ioi ((M : ℝ) + 1), f t) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero (g := fun M : ℕ => (B / ρ.re) * ((M : ℝ) + 1) ^ (-ρ.re))
      (fun _ => norm_nonneg _) (fun M => ?_) ?_
    · have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hM1_ge1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith
      have hdom_tail : IntegrableOn (fun t : ℝ => B * t ^ (-ρ.re - 1)) (Ioi ((M : ℝ) + 1)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hM1_pos).const_mul B
      have hf_tail : IntegrableOn f (Ioi ((M : ℝ) + 1)) :=
        hf_int.mono_set (Ioi_subset_Ioi hM1_ge1)
      have hle : ‖∫ t in Ioi ((M : ℝ) + 1), f t‖ ≤
          ∫ t in Ioi ((M : ℝ) + 1), B * t ^ (-ρ.re - 1) := by
        refine norm_integral_le_of_norm_le hdom_tail ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 < t := lt_of_le_of_lt hM1_ge1 ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht1
        dsimp [f]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        have hre : (-ρ - 1).re = -ρ.re - 1 := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hB ⌊t⌋₊ (Nat.le_floor (by exact_mod_cast ht1.le)))
          (Real.rpow_nonneg ht_pos.le _)
      have heval : ∫ t in Ioi ((M : ℝ) + 1), B * t ^ (-ρ.re - 1) =
          (B / ρ.re) * ((M : ℝ) + 1) ^ (-ρ.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hM1_pos]
        have hexp : -ρ.re - 1 + 1 = -ρ.re := by ring
        rw [hexp]
        field_simp [hρ_pos.ne']
      exact hle.trans heval.le
    · have hadd : Tendsto (fun M : ℕ => (M : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa using ((tendsto_rpow_neg_atTop hρ_pos).comp hadd).const_mul (B / ρ.re)
  have hrew : (fun M : ℕ => ∑ N ∈ Finset.Icc 1 M,
      discreteResidual χ K w N * ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ - 1)) =
      fun M : ℕ => I - ∫ t in Ioi ((M : ℝ) + 1), f t := by
    ext M
    have hsp := setIntegral_discreteResidual_cpow_split χ K w hB hρ_pos M
    change I = _ + ∫ t in Ioi ((M : ℝ) + 1), f t at hsp
    linear_combination -hsp
  rw [hrew]
  simpa using (tendsto_const_nhds (x := I)).sub htail_zero

/-- **Exact 2-Zero Complex Cauchy–Blaschke `Home` Bound (Uniform Residual Bound Form)**:
any two distinct zeros `ρ₁ ≠ ρ₂` of `χ.LFunction` in `{1 / 2 < Re(s) < 1}` force the exact
2-factor Blaschke deficit `1 - (‖1 - ρ₁‖^2 / ‖ρ₁‖^2) * (‖1 - ρ₂‖^2 / ‖ρ₂‖^2)` as a lower bound on
`discreteEnergy χ K w`. -/
theorem two_zero_blaschke_energy_bound_of_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℕ) (w : ℕ → ℂ) {B : ℝ}
    (hB : ∀ N : ℕ, 1 ≤ N → ‖discreteResidual χ K w N‖ ≤ B)
    {ρ₁ ρ₂ : ℂ} (hne : ρ₁ ≠ ρ₂)
    (hρ₁_half : 1 / 2 < ρ₁.re) (hρ₁_one : ρ₁.re < 1)
    (hρ₂_half : 1 / 2 < ρ₂.re) (hρ₂_one : ρ₂.re < 1)
    (hzero₁ : χ.LFunction ρ₁ = 0) (hzero₂ : χ.LFunction ρ₂ = 0) :
    1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) ≤
      discreteEnergy χ K w := by
  have hρ₁_pos : 0 < ρ₁.re := by linarith
  have hρ₂_pos : 0 < ρ₂.re := by linarith
  have hρ₁_ne0 : ρ₁ ≠ 0 := by intro h; simp [h] at hρ₁_pos
  have hρ₂_ne0 : ρ₂ ≠ 0 := by intro h; simp [h] at hρ₂_pos
  have hstar_ρ₁_ne0 : star ρ₁ ≠ 0 := star_ne_zero.mpr hρ₁_ne0
  have hstar_ρ₂_ne0 : star ρ₂ ≠ 0 := star_ne_zero.mpr hρ₂_ne0
  have hstar_diff_ne : star ρ₁ - star ρ₂ ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (star_injective h)
  have hs11 : 1 < (ρ₁ + star ρ₁).re := by simp; linarith
  have hs12 : 1 < (ρ₁ + star ρ₂).re := by simp; linarith
  have hs21 : 1 < (ρ₂ + star ρ₁).re := by simp; linarith
  have hs22 : 1 < (ρ₂ + star ρ₂).re := by simp; linarith
  have hd11 : ρ₁ + star ρ₁ - 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd12 : ρ₁ + star ρ₂ - 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd21 : ρ₂ + star ρ₁ - 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have hd22 : ρ₂ + star ρ₂ - 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  -- Closed-form Cramer solution of the 2x2 Cauchy Gram system
  let D : ℂ := ρ₁ * ρ₂ * (star ρ₁ - star ρ₂)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero hρ₁_ne0 hρ₂_ne0) hstar_diff_ne
  let c₁ : ℂ :=
    (1 - star ρ₂) * (ρ₁ + star ρ₁ - 1) * (ρ₂ + star ρ₁ - 1) / D
  let c₂ : ℂ :=
    -((1 - star ρ₁) * (ρ₂ + star ρ₂ - 1) * (ρ₁ + star ρ₂ - 1)) / D
  have hcauchy₁ : c₁ / (ρ₁ + star ρ₁ - 1) + c₂ / (ρ₁ + star ρ₂ - 1) = 1 / ρ₁ := by
    have hc1_div : c₁ / (ρ₁ + star ρ₁ - 1) = (1 - star ρ₂) * (ρ₂ + star ρ₁ - 1) / D := by
      dsimp only [c₁]
      rw [div_div, div_eq_div_iff (mul_ne_zero hD hd11) hD]
      ring
    have hc2_div : c₂ / (ρ₁ + star ρ₂ - 1) = -((1 - star ρ₁) * (ρ₂ + star ρ₂ - 1)) / D := by
      dsimp only [c₂]
      rw [div_div, div_eq_div_iff (mul_ne_zero hD hd12) hD]
      ring
    rw [hc1_div, hc2_div, ← add_div, div_eq_div_iff hD hρ₁_ne0]
    dsimp only [D]
    ring
  have hcauchy₂ : c₁ / (ρ₂ + star ρ₁ - 1) + c₂ / (ρ₂ + star ρ₂ - 1) = 1 / ρ₂ := by
    have hc1_div : c₁ / (ρ₂ + star ρ₁ - 1) = (1 - star ρ₂) * (ρ₁ + star ρ₁ - 1) / D := by
      dsimp only [c₁]
      rw [div_div, div_eq_div_iff (mul_ne_zero hD hd21) hD]
      ring
    have hc2_div : c₂ / (ρ₂ + star ρ₂ - 1) = -((1 - star ρ₁) * (ρ₁ + star ρ₂ - 1)) / D := by
      dsimp only [c₂]
      rw [div_div, div_eq_div_iff (mul_ne_zero hD hd22) hD]
      ring
    rw [hc1_div, hc2_div, ← add_div, div_eq_div_iff hD hρ₂_ne0]
    dsimp only [D]
    ring
  -- Unit-interval L² projection inequality summed over N = 1..M
  let J₁ : ℕ → ℂ := fun M => ∑ N ∈ Finset.Icc 1 M,
    discreteResidual χ K w N * ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₁ - 1)
  let J₂ : ℕ → ℂ := fun M => ∑ N ∈ Finset.Icc 1 M,
    discreteResidual χ K w N * ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₂ - 1)
  let T₁₁ : ℕ → ℂ := fun M => ∑ N ∈ Finset.Icc 1 M,
    ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₁))
  let T₁₂ : ℕ → ℂ := fun M => ∑ N ∈ Finset.Icc 1 M,
    ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₂))
  let T₂₁ : ℕ → ℂ := fun M => ∑ N ∈ Finset.Icc 1 M,
    ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₁))
  let T₂₂ : ℕ → ℂ := fun M => ∑ N ∈ Finset.Icc 1 M,
    ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₂))
  have hnonneg_M : ∀ M : ℕ,
      0 ≤ discreteEnergy χ K w -
        2 * (star c₁ * J₁ M + star c₂ * J₂ M).re +
        (star c₁ * c₁ * T₁₁ M + star c₁ * c₂ * T₁₂ M +
          star c₂ * c₁ * T₂₁ M + star c₂ * c₂ * T₂₂ M).re := by
    intro M
    have hunit : ∀ N ∈ Finset.Icc 1 M,
        0 ≤ ‖discreteResidual χ K w N‖ ^ 2 / ((N : ℝ) * ((N : ℝ) + 1)) -
          2 * (star c₁ * (discreteResidual χ K w N *
                ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₁ - 1)) +
              star c₂ * (discreteResidual χ K w N *
                ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₂ - 1))).re +
          (star c₁ * c₁ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₁))) +
            star c₁ * c₂ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₂))) +
            star c₂ * c₁ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₁))) +
            star c₂ * c₂ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₂)))).re := by
      intro N hN
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hN).1
      have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hle : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
      have h0_not_mem : (0 : ℝ) ∉ Set.uIcc (N : ℝ) ((N : ℝ) + 1) := by
        rw [Set.uIcc_of_le hle]
        intro hmem
        linarith [hmem.1]
      let AN : ℂ := discreteResidual χ K w N
      let g : ℝ → ℂ := fun t => c₁ * (t : ℂ) ^ (-star ρ₁) + c₂ * (t : ℂ) ^ (-star ρ₂)
      have hsq_nonneg : 0 ≤ ∫ t in (N : ℝ)..((N : ℝ) + 1),
          ‖AN * (t : ℂ) ^ (-1 : ℂ) - g t‖ ^ 2 :=
        intervalIntegral.integral_nonneg hle fun _ _ => sq_nonneg _
      have hexpand : (∫ t in (N : ℝ)..((N : ℝ) + 1), ‖AN * (t : ℂ) ^ (-1 : ℂ) - g t‖ ^ 2) =
          ∫ t in (N : ℝ)..((N : ℝ) + 1),
            (‖AN‖ ^ 2 * t ^ (-2 : ℝ) -
              2 * (star c₁ * (AN * (t : ℂ) ^ (-ρ₁ - 1)) +
                star c₂ * (AN * (t : ℂ) ^ (-ρ₂ - 1))).re +
              (star c₁ * c₁ * (t : ℂ) ^ (-(ρ₁ + star ρ₁)) +
                star c₁ * c₂ * (t : ℂ) ^ (-(ρ₁ + star ρ₂)) +
                star c₂ * c₁ * (t : ℂ) ^ (-(ρ₂ + star ρ₁)) +
                star c₂ * c₂ * (t : ℂ) ^ (-(ρ₂ + star ρ₂))).re) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hle] at ht
        have ht_pos : 0 < t := lt_of_lt_of_le hNpos ht.1
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
        have hnormSq_eq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := by
          intro z
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        rw [hnormSq_eq]
        have hdiff_star : star (AN * (t : ℂ) ^ (-1 : ℂ) - g t) *
            (AN * (t : ℂ) ^ (-1 : ℂ) - g t) =
            (star AN * AN) * ((t : ℂ) ^ (-1 : ℂ) * (t : ℂ) ^ (-1 : ℂ)) -
              (star (g t) * (AN * (t : ℂ) ^ (-1 : ℂ)) +
                star (star (g t) * (AN * (t : ℂ) ^ (-1 : ℂ)))) +
              star (g t) * g t := by
          have hs1 : star ((t : ℂ) ^ (-1 : ℂ)) = (t : ℂ) ^ (-1 : ℂ) := by
            rw [star_ofReal_cpow ht_pos]; simp
          simp only [star_sub, star_mul', star_star, hs1]
          ring
        rw [hdiff_star]
        have ht_m2 : ((star AN * AN) * ((t : ℂ) ^ (-1 : ℂ) * (t : ℂ) ^ (-1 : ℂ))).re =
            ‖AN‖ ^ 2 * t ^ (-2 : ℝ) := by
          have hAN2 : star AN * AN = ((‖AN‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          have htp : (t : ℂ) ^ (-1 : ℂ) * (t : ℂ) ^ (-1 : ℂ) = ((t ^ (-2 : ℝ) : ℝ) : ℂ) := by
            rw [← Complex.cpow_add _ _ ht_ne, show (-1 : ℂ) + (-1 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num,
              Complex.ofReal_cpow ht_pos.le]
          rw [hAN2, htp, ← Complex.ofReal_mul, Complex.ofReal_re]
        have hcross : star (g t) * (AN * (t : ℂ) ^ (-1 : ℂ)) =
            star c₁ * (AN * (t : ℂ) ^ (-ρ₁ - 1)) +
              star c₂ * (AN * (t : ℂ) ^ (-ρ₂ - 1)) := by
          dsimp only [g]
          rw [star_add, star_mul', star_mul', star_ofReal_cpow ht_pos, star_ofReal_cpow ht_pos,
            star_neg, star_star, star_neg, star_star]
          have hp1 : (t : ℂ) ^ (-ρ₁) * (t : ℂ) ^ (-1 : ℂ) = (t : ℂ) ^ (-ρ₁ - 1) := by
            rw [← Complex.cpow_add _ _ ht_ne, sub_eq_add_neg]
          have hp2 : (t : ℂ) ^ (-ρ₂) * (t : ℂ) ^ (-1 : ℂ) = (t : ℂ) ^ (-ρ₂ - 1) := by
            rw [← Complex.cpow_add _ _ ht_ne, sub_eq_add_neg]
          calc (star c₁ * (t : ℂ) ^ (-ρ₁) + star c₂ * (t : ℂ) ^ (-ρ₂)) *
                (AN * (t : ℂ) ^ (-1 : ℂ))
              = star c₁ * (AN * ((t : ℂ) ^ (-ρ₁) * (t : ℂ) ^ (-1 : ℂ))) +
                  star c₂ * (AN * ((t : ℂ) ^ (-ρ₂) * (t : ℂ) ^ (-1 : ℂ))) := by ring
            _ = _ := by rw [hp1, hp2]
        have hgram : star (g t) * g t =
            star c₁ * c₁ * (t : ℂ) ^ (-(ρ₁ + star ρ₁)) +
              star c₁ * c₂ * (t : ℂ) ^ (-(ρ₁ + star ρ₂)) +
              star c₂ * c₁ * (t : ℂ) ^ (-(ρ₂ + star ρ₁)) +
              star c₂ * c₂ * (t : ℂ) ^ (-(ρ₂ + star ρ₂)) := by
          dsimp only [g]
          rw [star_add, star_mul', star_mul', star_ofReal_cpow ht_pos, star_ofReal_cpow ht_pos,
            star_neg, star_star, star_neg, star_star]
          have hp11 : (t : ℂ) ^ (-ρ₁) * (t : ℂ) ^ (-star ρ₁) = (t : ℂ) ^ (-(ρ₁ + star ρ₁)) := by
            rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
          have hp12 : (t : ℂ) ^ (-ρ₁) * (t : ℂ) ^ (-star ρ₂) = (t : ℂ) ^ (-(ρ₁ + star ρ₂)) := by
            rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
          have hp21 : (t : ℂ) ^ (-ρ₂) * (t : ℂ) ^ (-star ρ₁) = (t : ℂ) ^ (-(ρ₂ + star ρ₁)) := by
            rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
          have hp22 : (t : ℂ) ^ (-ρ₂) * (t : ℂ) ^ (-star ρ₂) = (t : ℂ) ^ (-(ρ₂ + star ρ₂)) := by
            rw [← Complex.cpow_add _ _ ht_ne]; congr 1; ring
          calc (star c₁ * (t : ℂ) ^ (-ρ₁) + star c₂ * (t : ℂ) ^ (-ρ₂)) *
                (c₁ * (t : ℂ) ^ (-star ρ₁) + c₂ * (t : ℂ) ^ (-star ρ₂))
              = star c₁ * c₁ * ((t : ℂ) ^ (-ρ₁) * (t : ℂ) ^ (-star ρ₁)) +
                  star c₁ * c₂ * ((t : ℂ) ^ (-ρ₁) * (t : ℂ) ^ (-star ρ₂)) +
                  star c₂ * c₁ * ((t : ℂ) ^ (-ρ₂) * (t : ℂ) ^ (-star ρ₁)) +
                  star c₂ * c₂ * ((t : ℂ) ^ (-ρ₂) * (t : ℂ) ^ (-star ρ₂)) := by ring
            _ = _ := by rw [hp11, hp12, hp21, hp22]
        have h2re : ∀ z : ℂ, (z + star z).re = 2 * z.re := fun z => by
          simp
          ring
        rw [add_re, sub_re, ht_m2, h2re, hcross, hgram]
      rw [hexpand] at hsq_nonneg
      have hint_rpow : IntervalIntegrable (fun t : ℝ => ‖AN‖ ^ 2 * t ^ (-2 : ℝ))
          volume (N : ℝ) ((N : ℝ) + 1) := by
        refine ((ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_).intervalIntegrable).const_mul _
        rw [Set.uIcc_of_le hle] at ht
        dsimp at *
        linarith [ht.1]
      have hcont_cross : ContinuousOn
          (fun t : ℝ => star c₁ * (AN * (t : ℂ) ^ (-ρ₁ - 1)) +
            star c₂ * (AN * (t : ℂ) ^ (-ρ₂ - 1))) (Set.uIcc (N : ℝ) ((N : ℝ) + 1)) :=
        (continuousOn_const.mul (continuousOn_const.mul (continuousOn_ofReal_cpow hNpos hle (-ρ₁ - 1)))).add
          (continuousOn_const.mul (continuousOn_const.mul (continuousOn_ofReal_cpow hNpos hle (-ρ₂ - 1))))
      have hcont_gram : ContinuousOn
          (fun t : ℝ => star c₁ * c₁ * (t : ℂ) ^ (-(ρ₁ + star ρ₁)) +
            star c₁ * c₂ * (t : ℂ) ^ (-(ρ₁ + star ρ₂)) +
            star c₂ * c₁ * (t : ℂ) ^ (-(ρ₂ + star ρ₁)) +
            star c₂ * c₂ * (t : ℂ) ^ (-(ρ₂ + star ρ₂))) (Set.uIcc (N : ℝ) ((N : ℝ) + 1)) :=
        (((continuousOn_const.mul (continuousOn_ofReal_cpow hNpos hle (-(ρ₁ + star ρ₁)))).add
          (continuousOn_const.mul (continuousOn_ofReal_cpow hNpos hle (-(ρ₁ + star ρ₂))))).add
          (continuousOn_const.mul (continuousOn_ofReal_cpow hNpos hle (-(ρ₂ + star ρ₁))))).add
          (continuousOn_const.mul (continuousOn_ofReal_cpow hNpos hle (-(ρ₂ + star ρ₂))))
      have hi_cross_re : IntervalIntegrable
          (fun t : ℝ => 2 * (star c₁ * (AN * (t : ℂ) ^ (-ρ₁ - 1)) +
            star c₂ * (AN * (t : ℂ) ^ (-ρ₂ - 1))).re) volume (N : ℝ) ((N : ℝ) + 1) :=
        (intervalIntegrable_re_of_continuousOn hcont_cross).const_mul 2
      have hi_gram_re : IntervalIntegrable
          (fun t : ℝ => (star c₁ * c₁ * (t : ℂ) ^ (-(ρ₁ + star ρ₁)) +
            star c₁ * c₂ * (t : ℂ) ^ (-(ρ₁ + star ρ₂)) +
            star c₂ * c₁ * (t : ℂ) ^ (-(ρ₂ + star ρ₁)) +
            star c₂ * c₂ * (t : ℂ) ^ (-(ρ₂ + star ρ₂))).re) volume (N : ℝ) ((N : ℝ) + 1) :=
        intervalIntegrable_re_of_continuousOn hcont_gram
      rw [intervalIntegral.integral_add (hint_rpow.sub hi_cross_re) hi_gram_re,
        intervalIntegral.integral_sub hint_rpow hi_cross_re,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsq_nonneg
      have heval_rpow : (∫ t in (N : ℝ)..((N : ℝ) + 1), t ^ (-2 : ℝ)) =
          1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
        rw [integral_rpow (Or.inr ⟨by norm_num, h0_not_mem⟩)]
        have hpN : (N : ℝ) ^ ((-2 : ℝ) + 1) = ((N : ℝ))⁻¹ := by
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        have hpN1 : ((N : ℝ) + 1) ^ ((-2 : ℝ) + 1) = ((N : ℝ) + 1)⁻¹ := by
          rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
        rw [hpN, hpN1]
        field_simp [hNpos.ne', hN1pos.ne']
        ring
      have hre_cross : (∫ t in (N : ℝ)..((N : ℝ) + 1),
          (star c₁ * (AN * (t : ℂ) ^ (-ρ₁ - 1)) +
            star c₂ * (AN * (t : ℂ) ^ (-ρ₂ - 1))).re) =
          (star c₁ * (AN * ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₁ - 1)) +
            star c₂ * (AN * ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₂ - 1))).re := by
        rw [intervalIntegral_re_of_continuousOn hcont_cross]
        have hi1 := ((intervalIntegrable_ofReal_cpow hNpos hle (-ρ₁ - 1)).const_mul AN).const_mul (star c₁)
        have hi2 := ((intervalIntegrable_ofReal_cpow hNpos hle (-ρ₂ - 1)).const_mul AN).const_mul (star c₂)
        rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hre_gram : (∫ t in (N : ℝ)..((N : ℝ) + 1),
          (star c₁ * c₁ * (t : ℂ) ^ (-(ρ₁ + star ρ₁)) +
            star c₁ * c₂ * (t : ℂ) ^ (-(ρ₁ + star ρ₂)) +
            star c₂ * c₁ * (t : ℂ) ^ (-(ρ₂ + star ρ₁)) +
            star c₂ * c₂ * (t : ℂ) ^ (-(ρ₂ + star ρ₂))).re) =
          (star c₁ * c₁ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₁))) +
            star c₁ * c₂ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₂))) +
            star c₂ * c₁ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₁))) +
            star c₂ * c₂ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₂)))).re := by
        rw [intervalIntegral_re_of_continuousOn hcont_gram]
        have hi11 := (intervalIntegrable_ofReal_cpow hNpos hle (-(ρ₁ + star ρ₁))).const_mul (star c₁ * c₁)
        have hi12 := (intervalIntegrable_ofReal_cpow hNpos hle (-(ρ₁ + star ρ₂))).const_mul (star c₁ * c₂)
        have hi21 := (intervalIntegrable_ofReal_cpow hNpos hle (-(ρ₂ + star ρ₁))).const_mul (star c₂ * c₁)
        have hi22 := (intervalIntegrable_ofReal_cpow hNpos hle (-(ρ₂ + star ρ₂))).const_mul (star c₂ * c₂)
        rw [intervalIntegral.integral_add ((hi11.add hi12).add hi21) hi22,
          intervalIntegral.integral_add (hi11.add hi12) hi21,
          intervalIntegral.integral_add hi11 hi12,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [heval_rpow, hre_cross, hre_gram, mul_one_div] at hsq_nonneg
      exact hsq_nonneg
    have hsum := Finset.sum_nonneg hunit
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hsum_cross : (∑ N ∈ Finset.Icc 1 M,
        (star c₁ * (discreteResidual χ K w N *
              ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₁ - 1)) +
            star c₂ * (discreteResidual χ K w N *
              ∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-ρ₂ - 1))).re) =
        (star c₁ * J₁ M + star c₂ * J₂ M).re := by
      simp only [J₁, J₂, Finset.mul_sum, ← Finset.sum_add_distrib, ← Complex.re_sum]
    have hsum_gram : (∑ N ∈ Finset.Icc 1 M,
        (star c₁ * c₁ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₁))) +
          star c₁ * c₂ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₁ + star ρ₂))) +
          star c₂ * c₁ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₁))) +
          star c₂ * c₂ * (∫ t in (N : ℝ)..((N : ℝ) + 1), (t : ℂ) ^ (-(ρ₂ + star ρ₂)))).re) =
        (star c₁ * c₁ * T₁₁ M + star c₁ * c₂ * T₁₂ M +
          star c₂ * c₁ * T₂₁ M + star c₂ * c₂ * T₂₂ M).re := by
      simp only [T₁₁, T₁₂, T₂₁, T₂₂, Finset.mul_sum, ← Finset.sum_add_distrib, ← Complex.re_sum]
    rw [hsum_cross, hsum_gram] at hsum
    have hfin_le := discreteEnergyFin_le_discreteEnergy χ K w hB M
    unfold discreteEnergyFin at hfin_le
    linarith
  -- Pass to M → ∞ limit
  have htJ₁ : Tendsto J₁ atTop (𝓝 (1 / ρ₁)) :=
    tendsto_sum_discreteResidual_cpow_of_zero χ K w hB hρ₁_pos hρ₁_one hzero₁
  have htJ₂ : Tendsto J₂ atTop (𝓝 (1 / ρ₂)) :=
    tendsto_sum_discreteResidual_cpow_of_zero χ K w hB hρ₂_pos hρ₂_one hzero₂
  have htT₁₁ : Tendsto T₁₁ atTop (𝓝 (1 / (ρ₁ + star ρ₁ - 1))) :=
    tendsto_sum_intervalIntegral_cpow hs11
  have htT₁₂ : Tendsto T₁₂ atTop (𝓝 (1 / (ρ₁ + star ρ₂ - 1))) :=
    tendsto_sum_intervalIntegral_cpow hs12
  have htT₂₁ : Tendsto T₂₁ atTop (𝓝 (1 / (ρ₂ + star ρ₁ - 1))) :=
    tendsto_sum_intervalIntegral_cpow hs21
  have htT₂₂ : Tendsto T₂₂ atTop (𝓝 (1 / (ρ₂ + star ρ₂ - 1))) :=
    tendsto_sum_intervalIntegral_cpow hs22
  have ht_cross : Tendsto (fun M : ℕ => 2 * (star c₁ * J₁ M + star c₂ * J₂ M).re) atTop
      (𝓝 (2 * (star c₁ * (1 / ρ₁) + star c₂ * (1 / ρ₂)).re)) :=
    ((Complex.continuous_re.tendsto _).comp
      ((htJ₁.const_mul (star c₁)).add (htJ₂.const_mul (star c₂)))).const_mul 2
  have ht_gram : Tendsto (fun M : ℕ =>
      (star c₁ * c₁ * T₁₁ M + star c₁ * c₂ * T₁₂ M +
        star c₂ * c₁ * T₂₁ M + star c₂ * c₂ * T₂₂ M).re) atTop
      (𝓝 ((star c₁ * c₁ * (1 / (ρ₁ + star ρ₁ - 1)) +
        star c₁ * c₂ * (1 / (ρ₁ + star ρ₂ - 1)) +
        star c₂ * c₁ * (1 / (ρ₂ + star ρ₁ - 1)) +
        star c₂ * c₂ * (1 / (ρ₂ + star ρ₂ - 1))).re)) :=
    (Complex.continuous_re.tendsto _).comp
      (((((htT₁₁.const_mul (star c₁ * c₁)).add (htT₁₂.const_mul (star c₁ * c₂))).add
        (htT₂₁.const_mul (star c₂ * c₁))).add (htT₂₂.const_mul (star c₂ * c₂))))
  have ht_rhs := ((tendsto_const_nhds (x := discreteEnergy χ K w)).sub ht_cross).add ht_gram
  have hlim_nonneg : 0 ≤ discreteEnergy χ K w -
      2 * (star c₁ * (1 / ρ₁) + star c₂ * (1 / ρ₂)).re +
      (star c₁ * c₁ * (1 / (ρ₁ + star ρ₁ - 1)) +
        star c₁ * c₂ * (1 / (ρ₁ + star ρ₂ - 1)) +
        star c₂ * c₁ * (1 / (ρ₂ + star ρ₁ - 1)) +
        star c₂ * c₂ * (1 / (ρ₂ + star ρ₂ - 1))).re :=
    ge_of_tendsto ht_rhs (Eventually.of_forall hnonneg_M)
  have hgram_eq : star c₁ * c₁ * (1 / (ρ₁ + star ρ₁ - 1)) +
      star c₁ * c₂ * (1 / (ρ₁ + star ρ₂ - 1)) +
      star c₂ * c₁ * (1 / (ρ₂ + star ρ₁ - 1)) +
      star c₂ * c₂ * (1 / (ρ₂ + star ρ₂ - 1)) =
      star c₁ * (1 / ρ₁) + star c₂ * (1 / ρ₂) := by
    calc _ = star c₁ * (c₁ / (ρ₁ + star ρ₁ - 1) + c₂ / (ρ₁ + star ρ₂ - 1)) +
            star c₂ * (c₁ / (ρ₂ + star ρ₁ - 1) + c₂ / (ρ₂ + star ρ₂ - 1)) := by ring
      _ = star c₁ * (1 / ρ₁) + star c₂ * (1 / ρ₂) := by rw [hcauchy₁, hcauchy₂]
  rw [hgram_eq] at hlim_nonneg
  -- Collapse star c₁ / ρ₁ + star c₂ / ρ₂ to the exact 2-zero Blaschke product
  have hblaschke_conj : c₁ / star ρ₁ + c₂ / star ρ₂ =
      1 - ((1 - ρ₁) * (1 - star ρ₁) * ((1 - ρ₂) * (1 - star ρ₂))) /
        ((ρ₁ * star ρ₁) * (ρ₂ * star ρ₂)) := by
    have hd_prod : (ρ₁ * star ρ₁) * (ρ₂ * star ρ₂) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hρ₁_ne0 hstar_ρ₁_ne0) (mul_ne_zero hρ₂_ne0 hstar_ρ₂_ne0)
    dsimp only [c₁, c₂]
    rw [div_div, div_div,
      div_add_div _ _ (mul_ne_zero hD hstar_ρ₁_ne0) (mul_ne_zero hD hstar_ρ₂_ne0),
      one_sub_div hd_prod,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hD hstar_ρ₁_ne0) (mul_ne_zero hD hstar_ρ₂_ne0))
        hd_prod]
    dsimp only [D]
    ring
  have hnorm_prod : (((1 - ρ₁) * (1 - star ρ₁) * ((1 - ρ₂) * (1 - star ρ₂))) /
      ((ρ₁ * star ρ₁) * (ρ₂ * star ρ₂))) =
      ((((‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) : ℝ)) : ℂ) := by
    have hmul_conj : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hs_1m1 : 1 - star ρ₁ = star (1 - ρ₁) := by simp
    have hs_1m2 : 1 - star ρ₂ = star (1 - ρ₂) := by simp
    rw [hs_1m1, hs_1m2, hmul_conj (1 - ρ₁), hmul_conj (1 - ρ₂), hmul_conj ρ₁, hmul_conj ρ₂]
    push_cast
    ring
  have hre_eval : (star c₁ * (1 / ρ₁) + star c₂ * (1 / ρ₂)).re =
      1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) := by
    have hst : star (c₁ / star ρ₁ + c₂ / star ρ₂) =
        star c₁ * (1 / ρ₁) + star c₂ * (1 / ρ₂) := by
      simp [div_eq_mul_inv]
    rw [← hst, hblaschke_conj, hnorm_prod]
    have hreal_cast : (1 : ℂ) -
        ((((‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) : ℝ)) : ℂ) =
        (((1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) : ℝ)) : ℂ) := by
      push_cast; rfl
    rw [hreal_cast, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re]
  linarith

/-- **Exact 2-Zero Complex Cauchy–Blaschke `Home` Bound (`two_zero_blaschke_energy_bound`)**:
under `(χ = 1 → ZeroNetDrift K w)`, any pair of distinct zeros `ρ₁ ≠ ρ₂` of `χ.LFunction` in
`1 / 2 < Re(s) < 1` forces `1 - (‖1 - ρ₁‖^2 / ‖ρ₁‖^2) * (‖1 - ρ₂‖^2 / ‖ρ₂‖^2) ≤ discreteEnergy χ K w`. -/
theorem two_zero_blaschke_energy_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (K : ℕ) (w : ℕ → ℂ)
    (hdrift : χ = 1 → ZeroNetDrift K w)
    {ρ₁ ρ₂ : ℂ} (hne : ρ₁ ≠ ρ₂)
    (hρ₁_half : 1 / 2 < ρ₁.re) (hρ₁_one : ρ₁.re < 1)
    (hρ₂_half : 1 / 2 < ρ₂.re) (hρ₂_one : ρ₂.re < 1)
    (hzero₁ : χ.LFunction ρ₁ = 0) (hzero₂ : χ.LFunction ρ₂ = 0) :
    1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) ≤
      discreteEnergy χ K w :=
  two_zero_blaschke_energy_bound_of_bound χ K w
    (fun N _ => norm_discreteResidual_le_of_drift_on_one χ K w hdrift N)
    hne hρ₁_half hρ₁_one hρ₂_half hρ₂_one hzero₁ hzero₂

/-- **Strict Monotonicity & Inclusion-Exclusion Form of the 2-Zero Blaschke Bound**:
for any `ρ₁, ρ₂ : ℂ` in `{1 / 2 < Re(s) < 1}` with single-zero deficits
`δ_j = (2 * ρ_j.re - 1) / ‖ρ_j‖^2`, the 2-zero Blaschke deficit equals `δ₁ + δ₂ - δ₁ * δ₂` and
strictly dominates `(2 * ρ₁.re - 1) / ‖ρ₁‖^2` while remaining strictly below `1`. -/
theorem single_zero_lt_two_zero_blaschke {ρ₁ ρ₂ : ℂ}
    (hρ₁_half : 1 / 2 < ρ₁.re) (hρ₁_one : ρ₁.re < 1)
    (hρ₂_half : 1 / 2 < ρ₂.re) (hρ₂_one : ρ₂.re < 1) :
    1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) =
        ((2 * ρ₁.re - 1) / ‖ρ₁‖ ^ 2) + ((2 * ρ₂.re - 1) / ‖ρ₂‖ ^ 2) -
          ((2 * ρ₁.re - 1) / ‖ρ₁‖ ^ 2) * ((2 * ρ₂.re - 1) / ‖ρ₂‖ ^ 2) ∧
      (2 * ρ₁.re - 1) / ‖ρ₁‖ ^ 2 <
        1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) ∧
      1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) < 1 := by
  have h1_pos : 0 < ρ₁.re := by linarith
  have h2_pos : 0 < ρ₂.re := by linarith
  have hn1_pos : 0 < ‖ρ₁‖ := lt_of_lt_of_le h1_pos (Complex.re_le_norm ρ₁)
  have hn2_pos : 0 < ‖ρ₂‖ := lt_of_lt_of_le h2_pos (Complex.re_le_norm ρ₂)
  have hn1_sq_pos : 0 < ‖ρ₁‖ ^ 2 := sq_pos_of_pos hn1_pos
  have hn2_sq_pos : 0 < ‖ρ₂‖ ^ 2 := sq_pos_of_pos hn2_pos
  have h1m1_ne : 1 - ρ₁ ≠ 0 := sub_ne_zero.mpr fun h => by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have h1m2_ne : 1 - ρ₂ ≠ 0 := sub_ne_zero.mpr fun h => by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have h1m1_pos : 0 < ‖1 - ρ₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1m1_ne)
  have h1m2_pos : 0 < ‖1 - ρ₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1m2_ne)
  have hb1_pos : 0 < ‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2 := div_pos h1m1_pos hn1_sq_pos
  have hb2_pos : 0 < ‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2 := div_pos h1m2_pos hn2_sq_pos
  have hsq1 : ‖1 - ρ₁‖ ^ 2 = ‖ρ₁‖ ^ 2 - (2 * ρ₁.re - 1) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have hsq2 : ‖1 - ρ₂‖ ^ 2 = ‖ρ₂‖ ^ 2 - (2 * ρ₂.re - 1) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]; ring
  have hrel1 : ‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2 = 1 - (2 * ρ₁.re - 1) / ‖ρ₁‖ ^ 2 := by
    rw [hsq1]; field_simp [hn1_sq_pos.ne']
  have hrel2 : ‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2 = 1 - (2 * ρ₂.re - 1) / ‖ρ₂‖ ^ 2 := by
    rw [hsq2]; field_simp [hn2_sq_pos.ne']
  have hd2_pos : 0 < (2 * ρ₂.re - 1) / ‖ρ₂‖ ^ 2 := div_pos (by linarith) hn2_sq_pos
  have hid : 1 - (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) =
      ((2 * ρ₁.re - 1) / ‖ρ₁‖ ^ 2) + ((2 * ρ₂.re - 1) / ‖ρ₂‖ ^ 2) -
        ((2 * ρ₁.re - 1) / ‖ρ₁‖ ^ 2) * ((2 * ρ₂.re - 1) / ‖ρ₂‖ ^ 2) := by
    rw [hrel1, hrel2]; ring
  refine ⟨hid, ?_, ?_⟩
  · have hprod_pos : 0 < (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * ((2 * ρ₂.re - 1) / ‖ρ₂‖ ^ 2) :=
      mul_pos hb1_pos hd2_pos
    rw [hrel1] at hprod_pos
    linarith
  · have hprod_pos : 0 < (‖1 - ρ₁‖ ^ 2 / ‖ρ₁‖ ^ 2) * (‖1 - ρ₂‖ ^ 2 / ‖ρ₂‖ ^ 2) :=
      mul_pos hb1_pos hb2_pos
    linarith

/-- **Schwarz Reflection of `χ.LFunction` for Real-Valued Dirichlet Characters**:
if `∀ x : ZMod q, (χ x).im = 0`, then `χ.LFunction (star s) = star (χ.LFunction s)` on the entire
punctured right half-plane `{0 < s.re, s ≠ 1}`. -/
theorem LFunction_star_of_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hreal : ∀ x : ZMod q, (χ x).im = 0) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    χ.LFunction (star s) = star (χ.LFunction s) := by
  let w₂ : ℕ → ℂ := fun k => if k = 1 then 1 else if k = 2 then -2 else 0
  have hdrift₂ : ZeroNetDrift 2 w₂ := by
    unfold ZeroNetDrift w₂
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
    norm_num
  have hB₂ : ∀ N : ℕ, 1 ≤ N →
      ‖discreteResidual χ 2 w₂ N‖ ≤ 1 + (q : ℝ) * ∑ k ∈ Finset.Icc 1 2, ‖w₂ k‖ :=
    fun N _ => norm_discreteResidual_le_of_drift_on_one χ 2 w₂ (fun _ => hdrift₂) N
  have hχ_star : ∀ x : ZMod q, star (χ x) = χ x := fun x =>
    Complex.ext (by simp) (by simp [hreal x])
  have hw_star : ∀ k : ℕ, star (w₂ k) = w₂ k := by
    intro k
    dsimp only [w₂]
    split_ifs <;> exact Complex.ext (by simp) (by simp)
  have hA_star : ∀ N : ℕ, star (discreteResidual χ 2 w₂ N) = discreteResidual χ 2 w₂ N := by
    intro N
    unfold discreteResidual
    rw [star_sub, star_one, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', hw_star k, star_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => hχ_star (m : ZMod q)
  have hoff_one : ∀ z : ℂ, 0 < z.re → z.re ≠ 1 → χ.LFunction (star z) = star (χ.LFunction z) := by
    intro z hz hz_re1
    have hz1 : z ≠ 1 := by intro h; apply hz_re1; rw [h]; simp
    have hsz_re : 0 < (star z).re := by simpa using hz
    have hsz1 : star z ≠ 1 := fun h => hz1 (star_injective (by simpa using h))
    have hc1 := analytic_continuation_discreteResidual χ 2 w₂ hB₂ hz hz1
    have hc2 := analytic_continuation_discreteResidual χ 2 w₂ hB₂ hsz_re hsz1
    have hc1_star := congrArg star hc1
    have hrhs_eq : star (z * ∫ t in Ioi (1 : ℝ), discreteResidual χ 2 w₂ ⌊t⌋₊ * (t : ℂ) ^ (-z - 1)) =
        star z * ∫ t in Ioi (1 : ℝ), discreteResidual χ 2 w₂ ⌊t⌋₊ * (t : ℂ) ^ (-star z - 1) := by
      rw [star_mul']
      congr 1
      rw [Complex.star_def, ← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht_pos : (0 : ℝ) < t := lt_trans zero_lt_one ht
      rw [← Complex.star_def, star_mul', hA_star ⌊t⌋₊, star_ofReal_cpow ht_pos]
      congr 2
      simp
    have hpoly_eq : ∀ ξ : ℂ, ∑ k ∈ Finset.Icc 1 2, w₂ k * (k : ℂ) ^ (-ξ) =
        1 - 2 * (2 : ℂ) ^ (-ξ) := by
      intro ξ
      rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
      simp [w₂, sub_eq_add_neg]
    rw [hpoly_eq z] at hc1_star
    rw [hpoly_eq (star z)] at hc2
    have hpoly_star : star (1 - (1 - 2 * (2 : ℂ) ^ (-z)) * χ.LFunction z) =
        1 - (1 - 2 * (2 : ℂ) ^ (-star z)) * star (χ.LFunction z) := by
      have h2s : star ((2 : ℂ) ^ (-z)) = (2 : ℂ) ^ (-star z) := by
        simpa using star_ofReal_cpow (by norm_num : (0 : ℝ) < 2) (-z)
      have h2c : star (2 : ℂ) = 2 := Complex.ext (by simp) (by simp)
      rw [star_sub, star_one, star_mul', star_sub, star_one, star_mul', h2c, h2s]
    rw [hpoly_star, hrhs_eq, ← hc2] at hc1_star
    have hmul_eq : (1 - 2 * (2 : ℂ) ^ (-star z)) * χ.LFunction (star z) =
        (1 - 2 * (2 : ℂ) ^ (-star z)) * star (χ.LFunction z) := by
      linear_combination hc1_star
    have hfac_ne : 1 - 2 * (2 : ℂ) ^ (-star z) ≠ 0 := by
      intro h0
      have heq : 2 * (2 : ℂ) ^ (-star z) = 1 := (sub_eq_zero.mp h0).symm
      have hnorm := congrArg norm heq
      have h2pos : (0 : ℝ) < 2 := by norm_num
      rw [norm_mul, norm_one, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pos] at hnorm
      have hexp : (2 : ℝ) * (2 : ℝ) ^ ((-star z).re) = (2 : ℝ) ^ (1 - z.re) := by
        have h1 : (1 : ℝ) - z.re = 1 + (-star z).re := by simp; ring
        rw [h1, Real.rpow_add h2pos, Real.rpow_one]
      rw [hexp] at hnorm
      have h1z : 1 - z.re ≠ 0 := sub_ne_zero.mpr hz_re1.symm
      rcases lt_or_gt_of_ne h1z with hlt | hgt
      · linarith [Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hlt]
      · linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hgt]
    exact mul_left_cancel₀ hfac_ne hmul_eq
  by_cases hs_re1 : s.re ≠ 1
  · exact hoff_one s hs hs_re1
  · have hs_re_eq1 : s.re = 1 := not_ne_iff.mp hs_re1
    let invSeq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
    let seq : ℕ → ℂ := fun n => s + (invSeq n : ℂ)
    have htend_inv : Tendsto (fun n : ℕ => (invSeq n : ℂ)) atTop (𝓝 0) := by
      have hreal_inv : Tendsto invSeq atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal_inv
    have htend_seq : Tendsto seq atTop (𝓝 s) := by
      simpa [seq] using (tendsto_const_nhds (x := s)).add htend_inv
    have htend_star_seq : Tendsto (fun n => star (seq n)) atTop (𝓝 (star s)) :=
      (continuous_star.tendsto s).comp htend_seq
    have hsz1 : star s ≠ 1 := fun h => hs1 (star_injective (by simpa using h))
    have hcont_s : ContinuousAt χ.LFunction s :=
      (χ.differentiableAt_LFunction s (.inl hs1)).continuousAt
    have hcont_ss : ContinuousAt χ.LFunction (star s) :=
      (χ.differentiableAt_LFunction (star s) (.inl hsz1)).continuousAt
    have ht1 : Tendsto (fun n => χ.LFunction (star (seq n))) atTop (𝓝 (χ.LFunction (star s))) :=
      hcont_ss.tendsto.comp htend_star_seq
    have ht2 : Tendsto (fun n => star (χ.LFunction (seq n))) atTop (𝓝 (star (χ.LFunction s))) :=
      (continuous_star.tendsto _).comp (hcont_s.tendsto.comp htend_seq)
    have heq_seq : (fun n => χ.LFunction (star (seq n))) =
        fun n => star (χ.LFunction (seq n)) := by
      ext n
      have hinv_pos : (0 : ℝ) < invSeq n := by dsimp [invSeq]; positivity
      have hpos : 0 < (seq n).re := by
        change 0 < s.re + invSeq n
        linarith
      have hne1 : (seq n).re ≠ 1 := by
        change s.re + invSeq n ≠ 1
        linarith
      exact hoff_one (seq n) hpos hne1
    rw [heq_seq] at ht1
    exact tendsto_nhds_unique ht1 ht2

/-- **Conjugate-Pair `2×` Sharpening Corollary (`conjugate_zero_blaschke_energy_bound`)**:
when `χ` takes real values (`∀ x, (χ x).im = 0`), any non-real zero `ρ` (`ρ.im ≠ 0`) of
`χ.LFunction` in `1 / 2 < ρ.re < 1` automatically brings its distinct Schwarz conjugate `star ρ`,
forcing `1 - (‖1 - ρ‖^2 / ‖ρ‖^2)^2 = 2 * δ - δ^2 ≤ discreteEnergy χ K w` (where
`δ = (2 * ρ.re - 1) / ‖ρ‖^2` is the single-zero bound). -/
theorem conjugate_zero_blaschke_energy_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hreal : ∀ x : ZMod q, (χ x).im = 0)
    (K : ℕ) (w : ℕ → ℂ) (hdrift : χ = 1 → ZeroNetDrift K w)
    {ρ : ℂ} (hρ_half : 1 / 2 < ρ.re) (hρ_one : ρ.re < 1) (hρ_im : ρ.im ≠ 0)
    (hzero : χ.LFunction ρ = 0) :
    1 - (‖1 - ρ‖ ^ 2 / ‖ρ‖ ^ 2) ^ 2 ≤ discreteEnergy χ K w ∧
      1 - (‖1 - ρ‖ ^ 2 / ‖ρ‖ ^ 2) ^ 2 =
        2 * ((2 * ρ.re - 1) / ‖ρ‖ ^ 2) - ((2 * ρ.re - 1) / ‖ρ‖ ^ 2) ^ 2 := by
  have hne : ρ ≠ star ρ := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at him
    exact hρ_im (by linarith)
  have hρ_pos : 0 < ρ.re := by linarith
  have hρ_ne1 : ρ ≠ 1 := by intro h; simp [h] at hρ_one
  have hzero_star : χ.LFunction (star ρ) = 0 := by
    rw [LFunction_star_of_real χ hreal hρ_pos hρ_ne1, hzero, star_zero]
  have hbound := two_zero_blaschke_energy_bound χ K w hdrift hne
    hρ_half hρ_one (by simpa using hρ_half) (by simpa using hρ_one) hzero hzero_star
  have hnorm_star : ‖star ρ‖ = ‖ρ‖ := norm_star ρ
  have hnorm_sub_star : ‖1 - star ρ‖ = ‖1 - ρ‖ := by
    have hs : 1 - star ρ = star (1 - ρ) := by simp
    rw [hs, norm_star]
  rw [hnorm_star, hnorm_sub_star, ← sq] at hbound
  refine ⟨hbound, ?_⟩
  have hρ_norm_pos : 0 < ‖ρ‖ := lt_of_lt_of_le hρ_pos (Complex.re_le_norm ρ)
  have hρ2_ne : ‖ρ‖ ^ 2 ≠ 0 := (sq_pos_of_pos hρ_norm_pos).ne'
  have h1mρ : ‖1 - ρ‖ ^ 2 = ‖ρ‖ ^ 2 - (2 * ρ.re - 1) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  rw [h1mρ]
  field_simp [hρ2_ne]
  ring

/-- Every real-valued Dirichlet character mod `q` (for any `q : ℕ`, including `q = 0`) takes values
in `{-1, 1}` on units. -/
theorem unit_eq_one_or_neg_one_of_im_eq_zero {q : ℕ}
    {χ : DirichletCharacter ℂ q} (hreal : ∀ x : ZMod q, (χ x).im = 0)
    (x : ZMod q) (hx : IsUnit x) :
    χ x = 1 ∨ χ x = -1 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · have hx2 : x ^ 2 = 1 := by
      rcases Int.isUnit_iff.mp hx with h1 | hm1
      · have hx1 : x = (1 : ZMod 0) := h1
        rw [hx1]
        exact one_pow 2
      · have hxm1 : x = (-1 : ZMod 0) := hm1
        rw [hxm1]
        exact neg_one_sq
    have hχ2 : (χ x) ^ 2 = 1 := by
      rw [← map_pow, hx2, map_one]
    exact sq_eq_one_iff.mp hχ2
  · let _ : NeZero q := ⟨hq0⟩
    have hnorm : ‖χ x‖ = 1 := by
      rw [← hx.unit_spec]
      exact DirichletCharacter.unit_norm_eq_one χ hx.unit
    have hsq : (χ x).re ^ 2 = 1 := by
      have hn : Complex.normSq (χ x) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
      rw [Complex.normSq_apply, hreal x] at hn
      nlinarith
    have hre : (χ x).re = 1 ∨ (χ x).re = -1 := sq_eq_one_iff.mp hsq
    rcases hre with h1 | hm1
    · left; exact Complex.ext (by simp [h1]) (by simp [hreal x])
    · right; exact Complex.ext (by simp [hm1]) (by simp [hreal x])

private lemma real_char_im_eq_zero_and_values {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hquad : ∀ x : ZMod q, IsUnit x → (χ x = 1 ∨ χ x = -1)) (x : ZMod q) :
    (χ x).im = 0 ∧ ((χ x).re = 1 ∨ (χ x).re = -1 ∨ (χ x).re = 0) := by
  by_cases hx : IsUnit x
  · rcases hquad x hx with h1 | hm1
    · simp [h1]
    · simp [hm1]
  · rw [MulChar.map_nonunit χ hx]
    simp

private lemma sum_range_neg_one_pow_eq (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), (-1 : ℝ) ^ i) = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := fun h => Nat.even_add_one.mp h hk
      have hpow : (-1 : ℝ) ^ (k + 1) = -1 := by
        rw [pow_succ, hk.neg_one_pow, one_mul]
      simp [hk, hk1, hpow]
    · have hk1 : Even (k + 1) := Nat.even_add_one.mpr hk
      have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      have hpow : (-1 : ℝ) ^ (k + 1) = 1 := by
        rw [pow_succ, hodd.neg_one_pow]
        ring
      simp [hk, hk1, hpow]

private lemma sum_divisors_real_char_prime_pow {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hquad : ∀ x : ZMod q, IsUnit x → (χ x = 1 ∨ χ x = -1))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ ∑ d ∈ (p ^ k).divisors, (χ (d : ZMod q)).re ∧
      (Even k → 1 ≤ ∑ d ∈ (p ^ k).divisors, (χ (d : ZMod q)).re) := by
  have hmul : ∀ a b : ℕ, (χ ((a * b : ℕ) : ZMod q)).re =
      (χ (a : ZMod q)).re * (χ (b : ZMod q)).re := by
    intro a b
    rw [Nat.cast_mul, map_mul, Complex.mul_re,
      (real_char_im_eq_zero_and_values hquad (a : ZMod q)).1,
      (real_char_im_eq_zero_and_values hquad (b : ZMod q)).1, mul_zero, sub_zero]
  have hpow : ∀ i : ℕ, (χ ((p ^ i : ℕ) : ZMod q)).re = ((χ (p : ZMod q)).re) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, hmul, ih, pow_succ]
  rw [Nat.divisors_prime_pow hp k, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, hpow]
  rcases (real_char_im_eq_zero_and_values hquad (p : ZMod q)).2 with h1 | hm1 | h0
  · rw [h1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ⟨by positivity, fun _ => by norm_cast; omega⟩
  · rw [hm1, sum_range_neg_one_pow_eq]
    refine ⟨by split_ifs <;> norm_num, fun hev => by simp [hev]⟩
  · rw [h0, Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range k, (0 : ℝ) ^ (x + 1) = 0 :=
      Finset.sum_eq_zero fun x _ => zero_pow (by omega)
    rw [htail, pow_zero, zero_add]
    exact ⟨by norm_num, fun _ => le_rfl⟩

private lemma sum_divisors_real_char_mul_of_coprime {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hquad : ∀ x : ZMod q, IsUnit x → (χ x = 1 ∨ χ x = -1))
    {a b : ℕ} (hab : Nat.Coprime a b) :
    (∑ d ∈ (a * b).divisors, (χ (d : ZMod q)).re) =
      (∑ d ∈ a.divisors, (χ (d : ZMod q)).re) * ∑ d ∈ b.divisors, (χ (d : ZMod q)).re := by
  let af : ArithmeticFunction ℝ := ⟨fun n => if n = 0 then 0 else (χ (n : ZMod q)).re, rfl⟩
  have haf_mult : af.IsMultiplicative := by
    refine ⟨by simp [af], ?_⟩
    intro x y _
    by_cases hx : x = 0
    · simp [af, hx]
    · by_cases hy : y = 0
      · simp [af, hy]
      · have hxy : x * y ≠ 0 := Nat.mul_ne_zero hx hy
        simp only [af, ArithmeticFunction.coe_mk, hx, hy, hxy, ↓reduceIte]
        rw [Nat.cast_mul, map_mul, Complex.mul_re,
          (real_char_im_eq_zero_and_values hquad (x : ZMod q)).1,
          (real_char_im_eq_zero_and_values hquad (y : ZMod q)).1, mul_zero, sub_zero]
  have hconv_mult : (af * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    haf_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have heval : ∀ n : ℕ, (af * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ d ∈ n.divisors, (χ (d : ZMod q)).re := by
    intro n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [af, hd0]
  rw [← heval (a * b), ← heval a, ← heval b]
  exact hconv_mult.map_mul_of_coprime hab

/-- **Elementary Real Character Convolution Nonnegativity (`1 * χ ≥ 0`)**:
for any quadratic/real Dirichlet character `χ` (`χ(x) ∈ {-1, 1}` on units), the Dirichlet
convolution `(1 * χ)(n) = ∑_{d | n} Re(χ(d))` is nonnegative for every `n : ℕ`. -/
theorem sum_divisors_real_char_nonneg {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hquad : ∀ x : ZMod q, IsUnit x → (χ x = 1 ∨ χ x = -1)) (n : ℕ) :
    0 ≤ ∑ d ∈ n.divisors, (χ (d : ZMod q)).re := by
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ n
  · intro p k hp _
    exact (sum_divisors_real_char_prime_pow hquad hp k).1
  · simp
  · simp
  · intro a b _ _ hab iha ihb
    rw [sum_divisors_real_char_mul_of_coprime hquad hab]
    exact mul_nonneg iha ihb

/-- **Real Character Convolution Square Positivity (`(1 * χ)(m^2) ≥ 1`)**:
for any quadratic/real Dirichlet character `χ` (`χ(x) ∈ {-1, 1}` on units) and every `1 ≤ m`
(in particular whenever `Nat.Coprime m q`), `1 ≤ ∑_{d | m^2} Re(χ(d))`. -/
theorem sum_divisors_real_char_sq_ge_one {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hquad : ∀ x : ZMod q, IsUnit x → (χ x = 1 ∨ χ x = -1)) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ ∑ d ∈ (m * m).divisors, (χ (d : ZMod q)).re := by
  revert hm
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ m
  · intro p k hp _ _
    have hmul : p ^ k * p ^ k = p ^ (2 * k) := by rw [← pow_add, two_mul]
    rw [hmul]
    exact (sum_divisors_real_char_prime_pow hquad hp (2 * k)).2 (even_two_mul k)
  · intro hm
    omega
  · intro _
    simp
  · intro a b ha hb hab iha ihb _
    have hmul : (a * b) * (a * b) = (a * a) * (b * b) := by ring
    have hcop_sq : Nat.Coprime (a * a) (b * b) :=
      (hab.mul_left hab).mul_right (hab.mul_left hab)
    rw [hmul, sum_divisors_real_char_mul_of_coprime hquad hcop_sq]
    have ha1 : 1 ≤ ∑ d ∈ (a * a).divisors, (χ (d : ZMod q)).re := iha (by omega)
    have hb1 : 1 ≤ ∑ d ∈ (b * b).divisors, (χ (d : ZMod q)).re := ihb (by omega)
    nlinarith

/-- **Cumulative Square-Root Growth of Real Character Convolutions (`∑_{n=1}^N (1 * χ)(n) ≥ ⌊√N⌋`)**:
for any quadratic/real Dirichlet character `χ` (`χ(x) ∈ {-1, 1}` on units) and every `N : ℕ`,
restricting the nonnegative summands `(1 * χ)(n) ≥ 0` to perfect squares `m^2 ≤ N` yields the
modulus-independent lower bound `(Nat.sqrt N : ℝ) ≤ ∑_{n=1}^N ∑_{d | n} Re(χ(d))`. -/
theorem natSqrt_le_sum_Icc_sum_divisors_real_char {q : ℕ} {χ : DirichletCharacter ℂ q}
    (hquad : ∀ x : ZMod q, IsUnit x → (χ x = 1 ∨ χ x = -1)) (N : ℕ) :
    (Nat.sqrt N : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (χ (d : ZMod q)).re := by
  let sqEmb : ℕ ↪ ℕ := ⟨fun m => m * m, fun a b h => by dsimp at h; nlinarith⟩
  let sqSet : Finset ℕ := (Finset.Icc 1 (Nat.sqrt N)).map sqEmb
  have hsub : sqSet ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_map.mp hn
    obtain ⟨hm1, hmS⟩ := Finset.mem_Icc.mp hm
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hm1 hm1, ?_⟩
    calc m * m ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hmS hmS
      _ ≤ N := Nat.sqrt_le N
  have hle1 : ∑ n ∈ sqSet, (∑ d ∈ n.divisors, (χ (d : ZMod q)).re) ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, (χ (d : ZMod q)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => sum_divisors_real_char_nonneg hquad n)
  rw [Finset.sum_map] at hle1
  have hle2 : (Nat.sqrt N : ℝ) ≤
      ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ∑ d ∈ (sqEmb m).divisors, (χ (d : ZMod q)).re := by
    calc (Nat.sqrt N : ℝ)
        = ∑ _m ∈ Finset.Icc 1 (Nat.sqrt N), (1 : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show Nat.sqrt N + 1 - 1 = Nat.sqrt N by omega,
            nsmul_eq_mul, mul_one]
      _ ≤ ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ∑ d ∈ (sqEmb m).divisors, (χ (d : ZMod q)).re := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact sum_divisors_real_char_sq_ge_one hquad (Finset.mem_Icc.mp hm).1
  exact hle2.trans hle1

/-! ### 10. Modulo-`q` Periodic Lane Decomposition, Antipodal Period Mean & Sharp Abel Tail Bound -/

/-- Unique representative in `{1, ..., q}` solving `k * c ≡ r (mod q)` when `Nat.Coprime k q`
(`1` for `q ≤ 1`, and `(((ZMod.unitOfCoprime k hkq)⁻¹ * r) : ZMod q).val` for `q ≥ 2`). -/
def laneRep (q k : ℕ) (r : (ZMod q)ˣ) : ℕ :=
  if q ≤ 1 then 1
  else if hkq : Nat.Coprime k q then
    (((ZMod.unitOfCoprime k hkq)⁻¹ * r : (ZMod q)ˣ) : ZMod q).val
  else 1

/-- Lower bound `1 ≤ laneRep q k r` for all `q, k, r`. -/
theorem laneRep_pos (q k : ℕ) (r : (ZMod q)ˣ) :
    1 ≤ laneRep q k r := by
  unfold laneRep
  by_cases hq1 : q ≤ 1
  · simp [hq1]
  · rw [ite_eq_right hq1]
    by_cases hkq : Nat.Coprime k q
    · rw [dite_eq_left hkq]
      have : NeZero q := ⟨by omega⟩
      have : Fact (1 < q) := ⟨by omega⟩
      let u : (ZMod q)ˣ := (ZMod.unitOfCoprime k hkq)⁻¹ * r
      have hne : (u : ZMod q).val ≠ 0 := by
        intro h0
        have hu0 : (u : ZMod q) = 0 := by
          rw [← ZMod.natCast_zmod_val (u : ZMod q), h0, Nat.cast_zero]
        exact u.ne_zero hu0
      exact Nat.one_le_iff_ne_zero.mpr hne
    · rw [dite_eq_right hkq]

/-- Upper bound `laneRep q k r ≤ q` for all `q ≥ 1`. -/
theorem laneRep_le {q k : ℕ} (hq : 1 ≤ q) (r : (ZMod q)ˣ) :
    laneRep q k r ≤ q := by
  unfold laneRep
  by_cases hq1 : q ≤ 1
  · simp [hq1, hq]
  · rw [ite_eq_right hq1]
    by_cases hkq : Nat.Coprime k q
    · rw [dite_eq_left hkq]
      have : NeZero q := ⟨by omega⟩
      exact (ZMod.val_lt _).le
    · rw [dite_eq_right hkq]
      exact hq

/-- Strict upper bound `laneRep q k r < q` for `q ≥ 2`. -/
theorem laneRep_lt_of_two_le {q k : ℕ} (hq : 2 ≤ q) (r : (ZMod q)ˣ) :
    laneRep q k r < q := by
  have hnot1 : ¬ q ≤ 1 := by omega
  unfold laneRep
  rw [ite_eq_right hnot1]
  by_cases hkq : Nat.Coprime k q
  · rw [dite_eq_left hkq]
    have : NeZero q := ⟨by omega⟩
    exact ZMod.val_lt _
  · rw [dite_eq_right hkq]
    omega

/-- Defining congruence `k * laneRep q k r ≡ r (mod q)` whenever `1 ≤ q` and `Nat.Coprime k q`. -/
theorem mul_laneRep_zmod_eq {q k : ℕ} (hq : 1 ≤ q) (hkq : Nat.Coprime k q) (r : (ZMod q)ˣ) :
    ((k * laneRep q k r : ℕ) : ZMod q) = (r : ZMod q) := by
  by_cases hq1 : q ≤ 1
  · have hqe : q = 1 := by omega
    subst hqe
    exact Subsingleton.elim _ _
  · have : NeZero q := ⟨by omega⟩
    unfold laneRep
    rw [ite_eq_right hq1, dite_eq_left hkq, Nat.cast_mul, ZMod.natCast_zmod_val,
      ← ZMod.coe_unitOfCoprime k hkq, ← Units.val_mul, mul_inv_cancel_left]

private lemma eq_of_Icc_zmod_eq {q a b : ℕ} (ha1 : 1 ≤ a) (haq : a ≤ q)
    (hb1 : 1 ≤ b) (hbq : b ≤ q) (hab : (a : ZMod q) = (b : ZMod q)) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd_pos : 0 < b - a := by omega
    have hd_lt : b - a < q := by omega
    have hsum : a + (b - a) = b := by omega
    have hz : ((b - a : ℕ) : ZMod q) = 0 := by
      have hc : ((a + (b - a) : ℕ) : ZMod q) = (b : ZMod q) := congrArg Nat.cast hsum
      rw [Nat.cast_add, hab] at hc
      exact add_left_cancel (hc.trans (add_zero _).symm)
    have hdvd : q ∣ (b - a) := (ZMod.natCast_eq_zero_iff (b - a) q).mp hz
    exact absurd (Nat.le_of_dvd hd_pos hdvd) (by omega)
  · have hd_pos : 0 < a - b := by omega
    have hd_lt : a - b < q := by omega
    have hsum : b + (a - b) = a := by omega
    have hz : ((a - b : ℕ) : ZMod q) = 0 := by
      have hc : ((b + (a - b) : ℕ) : ZMod q) = (a : ZMod q) := congrArg Nat.cast hsum
      rw [Nat.cast_add, ← hab] at hc
      exact add_left_cancel (hc.trans (add_zero _).symm)
    have hdvd : q ∣ (a - b) := (ZMod.natCast_eq_zero_iff (a - b) q).mp hz
    exact absurd (Nat.le_of_dvd hd_pos hdvd) (by omega)

/-- Uniqueness of `laneRep q k r` in `{1, ..., q}` solving `k * c ≡ r (mod q)`. -/
theorem laneRep_unique {q k c : ℕ} (hq : 1 ≤ q) (hkq : Nat.Coprime k q) (r : (ZMod q)ˣ)
    (hc1 : 1 ≤ c) (hcq : c ≤ q) (hmod : ((k * c : ℕ) : ZMod q) = (r : ZMod q)) :
    c = laneRep q k r := by
  apply eq_of_Icc_zmod_eq hc1 hcq (laneRep_pos q k r) (laneRep_le hq r)
  let uk : (ZMod q)ˣ := ZMod.unitOfCoprime k hkq
  have hmul : (uk : ZMod q) * (c : ZMod q) = (uk : ZMod q) * (laneRep q k r : ZMod q) := by
    rw [ZMod.coe_unitOfCoprime k hkq, ← Nat.cast_mul, ← Nat.cast_mul, hmod,
      mul_laneRep_zmod_eq hq hkq r]
  calc (c : ZMod q) = (((uk⁻¹ * uk : (ZMod q)ˣ) : ZMod q)) * (c : ZMod q) := by simp
    _ = ((uk⁻¹ : (ZMod q)ˣ) : ZMod q) * ((uk : ZMod q) * (c : ZMod q)) := by
        rw [Units.val_mul, mul_assoc]
    _ = ((uk⁻¹ : (ZMod q)ˣ) : ZMod q) * ((uk : ZMod q) * (laneRep q k r : ZMod q)) := by
        rw [hmul]
    _ = (((uk⁻¹ * uk : (ZMod q)ˣ) : ZMod q)) * (laneRep q k r : ZMod q) := by
        rw [Units.val_mul, mul_assoc]
    _ = (laneRep q k r : ZMod q) := by simp

private lemma card_Icc_filter_zmod_eq_div {q c : ℕ} (hq : 1 ≤ q) (hc1 : 1 ≤ c) (hcq : c ≤ q)
    (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun m : ℕ => (m : ZMod q) = (c : ZMod q))).card =
      (M + (q - c)) / q := by
  classical
  have hqpos : 0 < q := by omega
  rw [← Finset.card_range ((M + (q - c)) / q)]
  refine Finset.card_nbij' (fun m => (m - 1) / q) (fun j => j * q + c) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢
    obtain ⟨⟨hm1, hmM⟩, hmc⟩ := hm
    let r' : ℕ := (m - 1) % q + 1
    have hr1 : 1 ≤ r' := by omega
    have hrq : r' ≤ q := by
      have hlt : (m - 1) % q < q := Nat.mod_lt (m - 1) hqpos
      omega
    have hm_decomp : ((m - 1) / q) * q + r' = m := by
      have hdiv := Nat.div_add_mod' (m - 1) q
      dsimp [r']
      omega
    have hr_zmod : (r' : ZMod q) = (c : ZMod q) := by
      have hcast : ((((m - 1) / q) * q + r' : ℕ) : ZMod q) = (m : ZMod q) :=
        congrArg Nat.cast hm_decomp
      simpa using hcast.trans hmc
    have hrc : r' = c := eq_of_Icc_zmod_eq hr1 hrq hc1 hcq hr_zmod
    have hle_mul : (((m - 1) / q) + 1) * q ≤ M + (q - c) := by
      have hmc_eq : ((m - 1) / q) * q + c = m := hrc ▸ hm_decomp
      have hdist : (((m - 1) / q) + 1) * q = ((m - 1) / q) * q + q := Nat.succ_mul _ q
      omega
    have hle_div : (m - 1) / q + 1 ≤ (M + (q - c)) / q :=
      (Nat.le_div_iff_mul_le hqpos).mpr hle_mul
    omega
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    have hj_le : j + 1 ≤ (M + (q - c)) / q := by omega
    have hmul_le : (j + 1) * q ≤ M + (q - c) := (Nat.le_div_iff_mul_le hqpos).mp hj_le
    have hdist : (j + 1) * q = j * q + q := Nat.succ_mul j q
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    simp
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm
    dsimp only
    obtain ⟨⟨hm1, _⟩, hmc⟩ := hm
    let r' : ℕ := (m - 1) % q + 1
    have hr1 : 1 ≤ r' := by omega
    have hrq : r' ≤ q := by
      have hlt : (m - 1) % q < q := Nat.mod_lt (m - 1) hqpos
      omega
    have hm_decomp : ((m - 1) / q) * q + r' = m := by
      have hdiv := Nat.div_add_mod' (m - 1) q
      dsimp [r']
      omega
    have hr_zmod : (r' : ZMod q) = (c : ZMod q) := by
      have hcast : ((((m - 1) / q) * q + r' : ℕ) : ZMod q) = (m : ZMod q) :=
        congrArg Nat.cast hm_decomp
      simpa using hcast.trans hmc
    have hrc : r' = c := eq_of_Icc_zmod_eq hr1 hrq hc1 hcq hr_zmod
    exact hrc ▸ hm_decomp
  · intro j _
    dsimp only
    have hsub : j * q + c - 1 = (c - 1) + j * q := by omega
    have hc_lt : (c - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
    rw [hsub, Nat.add_mul_div_right (c - 1) j hqpos, hc_lt, zero_add]

/-- **Closed-Form Integer Division Formula for `laneCount`**:
for `1 ≤ q`, `1 ≤ k`, `Nat.Coprime k q`, `r : (ZMod q)ˣ`, and ALL `N : ℕ`,
`laneCount q k r N = (N + k * (q - laneRep q k r)) / (q * k)`. -/
theorem laneCount_eq_div {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hkq : Nat.Coprime k q)
    (r : (ZMod q)ˣ) (N : ℕ) :
    laneCount q k r N = (N + k * (q - laneRep q k r)) / (q * k) := by
  classical
  let c : ℕ := laneRep q k r
  let uk : (ZMod q)ˣ := ZMod.unitOfCoprime k hkq
  have hfilt : (Finset.Icc 1 (N / k)).filter (fun m : ℕ => (k * m : ZMod q) = (r : ZMod q)) =
      (Finset.Icc 1 (N / k)).filter (fun m : ℕ => (m : ZMod q) = (c : ZMod q)) := by
    refine Finset.filter_congr fun m _ => ?_
    have hkc : (k : ZMod q) * (c : ZMod q) = (r : ZMod q) := by
      rw [← Nat.cast_mul]
      exact mul_laneRep_zmod_eq hq hkq r
    constructor
    · intro h
      have hmul : (uk : ZMod q) * (m : ZMod q) = (uk : ZMod q) * (c : ZMod q) := by
        rw [ZMod.coe_unitOfCoprime k hkq, h, hkc]
      calc (m : ZMod q) = (((uk⁻¹ * uk : (ZMod q)ˣ) : ZMod q)) * (m : ZMod q) := by simp
        _ = ((uk⁻¹ : (ZMod q)ˣ) : ZMod q) * ((uk : ZMod q) * (m : ZMod q)) := by
            rw [Units.val_mul, mul_assoc]
        _ = ((uk⁻¹ : (ZMod q)ˣ) : ZMod q) * ((uk : ZMod q) * (c : ZMod q)) := by rw [hmul]
        _ = (((uk⁻¹ * uk : (ZMod q)ˣ) : ZMod q)) * (c : ZMod q) := by
            rw [Units.val_mul, mul_assoc]
        _ = (c : ZMod q) := by simp
    · intro h
      rw [h, hkc]
  unfold laneCount
  rw [hfilt, card_Icc_filter_zmod_eq_div hq (laneRep_pos q k r) (laneRep_le hq r) (N / k)]
  have hdiv : N / k + (q - c) = (N + k * (q - c)) / k :=
    (Nat.add_mul_div_left N (q - c) (by omega : 0 < k)).symm
  rw [hdiv, Nat.div_div_eq_div_mul, Nat.mul_comm k q]

/-- **Exact Shift Periodicity of `laneCount`**:
advancing `N` by `q * k * m` increments `laneCount q k r` by exactly `m`. -/
theorem laneCount_add_mul {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hkq : Nat.Coprime k q)
    (r : (ZMod q)ˣ) (N m : ℕ) :
    laneCount q k r (N + q * k * m) = laneCount q k r N + m := by
  rw [laneCount_eq_div hq hk hkq r (N + q * k * m), laneCount_eq_div hq hk hkq r N]
  have hpos : 0 < q * k := Nat.mul_pos (by omega) (by omega)
  have hrew : N + q * k * m + k * (q - laneRep q k r) =
      (N + k * (q - laneRep q k r)) + m * (q * k) := by ring
  rw [hrew, Nat.add_mul_div_right _ m hpos]

/-- Global progression period `L(q, K) = q * lcm(1, ..., K)` of `progressionResidual`. -/
def progressionPeriod (q K : ℕ) : ℕ :=
  q * (Finset.Icc 1 K).lcm id

/-- Positivity `1 ≤ progressionPeriod q K` whenever `1 ≤ q`. -/
theorem progressionPeriod_pos {q : ℕ} (hq : 1 ≤ q) (K : ℕ) :
    1 ≤ progressionPeriod q K := by
  unfold progressionPeriod
  have hlcm_ne : (Finset.Icc 1 K).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp
    omega
  exact Nat.mul_pos hq (Nat.pos_of_ne_zero hlcm_ne)

/-- **Exact Periodicity of `progressionResidual`**:
under `1 ≤ q`, `CoprimeSupported q K v`, and `RealZeroNetDrift K v`, `progressionResidual K v r N`
is strictly periodic with period `progressionPeriod q K = q * lcm(1, ..., K)` for all `N ≥ 1`. -/
theorem progressionResidual_periodic {q K : ℕ} {v : ℕ → ℝ} (hq : 1 ≤ q)
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v)
    (r : (ZMod q)ˣ) {N : ℕ} (hN : 1 ≤ N) :
    progressionResidual K v r (N + progressionPeriod q K) = progressionResidual K v r N := by
  let L : ℕ := (Finset.Icc 1 K).lcm id
  have hNP : 1 ≤ N + progressionPeriod q K := by omega
  rw [progressionResidual_eq_sub_sum_laneCount K v r hNP,
    progressionResidual_eq_sub_sum_laneCount K v r hN]
  congr 1
  have hsum : ∑ k ∈ Finset.Icc 1 K, v k * (laneCount q k r (N + progressionPeriod q K) : ℝ) =
      ∑ k ∈ Finset.Icc 1 K,
        (v k * (laneCount q k r N : ℝ) + (L : ℝ) * (v k / (k : ℝ))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    by_cases hkq : Nat.Coprime k q
    · have hdvd : k ∣ L := Finset.dvd_lcm hk
      have hkm : k * (L / k) = L := Nat.mul_div_cancel' hdvd
      have hper : N + progressionPeriod q K = N + q * k * (L / k) := by
        unfold progressionPeriod
        dsimp [L] at hkm ⊢
        calc N + q * L = N + q * (k * (L / k)) := by rw [hkm]
          _ = N + q * k * (L / k) := by ring
      rw [hper, laneCount_add_mul hq hk1 hkq r N (L / k), Nat.cast_add]
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hcast_div : ((L / k : ℕ) : ℝ) = (L : ℝ) / (k : ℝ) := by
        have hcast_mul : (k : ℝ) * ((L / k : ℕ) : ℝ) = (L : ℝ) := by exact_mod_cast hkm
        field_simp [hk_ne]
        linear_combination hcast_mul
      rw [hcast_div]
      ring
    · rw [hcop k hk hkq]
      simp
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, hdrift, mul_zero, add_zero]

/-- Multi-period shift invariance of `progressionResidual` for all `N ≥ 1` and `m : ℕ`. -/
theorem progressionResidual_add_mul_period {q K : ℕ} {v : ℕ → ℝ} (hq : 1 ≤ q)
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v)
    (r : (ZMod q)ˣ) {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    progressionResidual K v r (N + progressionPeriod q K * m) = progressionResidual K v r N := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : N + progressionPeriod q K * (m + 1) =
        (N + progressionPeriod q K * m) + progressionPeriod q K := by ring
    rw [hstep, progressionResidual_periodic hq hcop hdrift r (by omega), ih]

/-! #### Centered Lane Sawtooth, Period Mean & Antipodal Symmetry -/

/-- Centered `(q * k)`-periodic discrete sawtooth on lane `(q, k, c)` at tick `N`. -/
noncomputable def centeredLaneSawtooth (q k c N : ℕ) : ℝ :=
  (((N + k * (q - c)) % (q * k) : ℕ) : ℝ) / ((q * k : ℕ) : ℝ) -
    ((q * k - 1 : ℕ) : ℝ) / (2 * ((q * k : ℕ) : ℝ))

/-- Exact `(q * k)`-periodicity of `centeredLaneSawtooth`. -/
theorem centeredLaneSawtooth_periodic (q k c N : ℕ) :
    centeredLaneSawtooth q k c (N + q * k) = centeredLaneSawtooth q k c N := by
  unfold centeredLaneSawtooth
  have hmod : (N + q * k + k * (q - c)) % (q * k) = (N + k * (q - c)) % (q * k) := by
    rw [show N + q * k + k * (q - c) = (N + k * (q - c)) + q * k by ring, Nat.add_mod_right]
  rw [hmod]

/-- Multi-period shift invariance `centeredLaneSawtooth q k c (N + q * k * m) = centeredLaneSawtooth q k c N`. -/
theorem centeredLaneSawtooth_add_mul (q k c N m : ℕ) :
    centeredLaneSawtooth q k c (N + q * k * m) = centeredLaneSawtooth q k c N := by
  unfold centeredLaneSawtooth
  have hmod : (N + q * k * m + k * (q - c)) % (q * k) = (N + k * (q - c)) % (q * k) := by
    rw [show N + q * k * m + k * (q - c) = (N + k * (q - c)) + (q * k) * m by ring,
      Nat.add_mul_mod_self_left]
  rw [hmod]

/-- Uniform amplitude bound `|centeredLaneSawtooth q k c N| ≤ 1 / 2` for `1 ≤ q`, `1 ≤ k`. -/
theorem abs_centeredLaneSawtooth_le_half {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (c N : ℕ) :
    |centeredLaneSawtooth q k c N| ≤ 1 / 2 := by
  let P : ℕ := q * k
  have hPpos : 0 < P := Nat.mul_pos hq hk
  have hP_real : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  have hP_ne : (P : ℝ) ≠ 0 := hP_real.ne'
  let rm : ℕ := (N + k * (q - c)) % P
  have hrm0 : (0 : ℝ) ≤ (rm : ℝ) := Nat.cast_nonneg rm
  have hrm_lt : rm < P := Nat.mod_lt _ hPpos
  have hrm_le : (rm : ℝ) ≤ (P : ℝ) - 1 := by
    have hnat : rm + 1 ≤ P := hrm_lt
    have hcast : (rm : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast hnat
    linarith
  have hPsub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
    have h1 : 1 ≤ P := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  unfold centeredLaneSawtooth
  change (|(rm : ℝ) / (P : ℝ) - ((P - 1 : ℕ) : ℝ) / (2 * (P : ℝ))| ≤ 1 / 2)
  rw [hPsub]
  have hrew : (rm : ℝ) / (P : ℝ) - ((P : ℝ) - 1) / (2 * (P : ℝ)) =
      (2 * (rm : ℝ) - ((P : ℝ) - 1)) / (2 * (P : ℝ)) := by
    field_simp [hP_ne]
  rw [hrew, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P : ℝ))]
    linarith
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (P : ℝ))]
    linarith

private lemma sum_range_periodic_shift {P : ℕ} {g : ℕ → ℝ}
    (hper : ∀ n : ℕ, g (n + P) = g n) (A : ℕ) :
    ∑ j ∈ Finset.range P, g (A + j) = ∑ j ∈ Finset.range P, g j := by
  induction A with
  | zero => simp
  | succ A ih =>
    have h1 := Finset.sum_range_succ (fun j => g (A + j)) P
    have h2 := Finset.sum_range_succ' (fun j => g (A + j)) P
    have hsh : (∑ j ∈ Finset.range P, g (A + 1 + j)) =
        ∑ j ∈ Finset.range P, g (A + (j + 1)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      omega
    have hp : g (A + P) = g (A + 0) := by simpa using hper A
    linarith

private lemma sum_range_mul_periodic {P : ℕ} {g : ℕ → ℝ}
    (hper : ∀ n : ℕ, g (n + P) = g n) (A m : ℕ) :
    ∑ j ∈ Finset.range (m * P), g (A + j) = (m : ℝ) * ∑ j ∈ Finset.range P, g j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add]
    have hsh : (∑ x ∈ Finset.range P, g (A + (m * P + x))) =
        ∑ x ∈ Finset.range P, g ((A + m * P) + x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      omega
    rw [hsh, sum_range_periodic_shift hper (A + m * P), ih]
    push_cast
    ring

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℝ) (M J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, g (M + j) = ∑ i ∈ Finset.range J, g (M + 1 + i) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1), Finset.sum_range_succ, ih]
    congr 2
    omega

private lemma abs_sum_Icc_periodic_zero_sum_le {P : ℕ} (hP : 1 ≤ P) {g : ℕ → ℝ}
    (hper : ∀ n : ℕ, g (n + P) = g n) (hzero : ∑ j ∈ Finset.range P, g j = 0)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ n : ℕ, |g n| ≤ B) (M J : ℕ) :
    |∑ j ∈ Finset.Icc 1 J, g (M + j)| ≤ (P : ℝ) * B := by
  rw [sum_Icc_one_eq_sum_range g M J, ← Nat.div_add_mod' J P, Finset.sum_range_add,
    sum_range_mul_periodic hper (M + 1) (J / P), hzero, mul_zero, zero_add]
  calc |∑ i ∈ Finset.range (J % P), g (M + 1 + ((J / P) * P + i))|
      ≤ ∑ i ∈ Finset.range (J % P), |g (M + 1 + ((J / P) * P + i))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (J % P), B := Finset.sum_le_sum fun i _ => hB _
    _ = ((J % P : ℕ) : ℝ) * B := by simp
    _ ≤ (P : ℝ) * B :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt J hP).le) hB0

private lemma two_mul_sum_range_cast (P : ℕ) :
    2 * (∑ j ∈ Finset.range P, (j : ℝ)) = (P : ℝ) * ((P : ℝ) - 1) := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Zero period sum: `centeredLaneSawtooth q k c` sums to `0` over any `q * k` consecutive ticks. -/
theorem sum_centeredLaneSawtooth_period_eq_zero {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (c N : ℕ) :
    ∑ j ∈ Finset.range (q * k), centeredLaneSawtooth q k c (N + j) = 0 := by
  let P : ℕ := q * k
  have hPpos : 0 < P := Nat.mul_pos hq hk
  have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
  have hPsub : ((P - 1 : ℕ) : ℝ) = (P : ℝ) - 1 := by
    have h1 : 1 ≤ P := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  let f0 : ℕ → ℝ := fun m =>
    ((m % P : ℕ) : ℝ) / (P : ℝ) - ((P - 1 : ℕ) : ℝ) / (2 * (P : ℝ))
  have hf0_per : ∀ n : ℕ, f0 (n + P) = f0 n := by
    intro n
    dsimp [f0]
    rw [Nat.add_mod_right]
  have hrew : ∑ j ∈ Finset.range P, centeredLaneSawtooth q k c (N + j) =
      ∑ j ∈ Finset.range P, f0 ((N + k * (q - c)) + j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold centeredLaneSawtooth
    dsimp [f0, P]
    rw [show N + j + k * (q - c) = N + k * (q - c) + j by omega]
  rw [hrew, sum_range_periodic_shift hf0_per (N + k * (q - c))]
  have hbase : ∑ j ∈ Finset.range P, f0 j =
      (∑ j ∈ Finset.range P, (j : ℝ)) / (P : ℝ) -
        (P : ℝ) * (((P : ℝ) - 1) / (2 * (P : ℝ))) := by
    have hcongr : ∑ j ∈ Finset.range P, f0 j =
        ∑ j ∈ Finset.range P, ((j : ℝ) / (P : ℝ) - ((P : ℝ) - 1) / (2 * (P : ℝ))) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      dsimp [f0]
      rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hj), hPsub]
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hbase]
  have hgauss := two_mul_sum_range_cast P
  field_simp [hP_ne]
  linarith

/-- Uniform partial-sum bound `|∑_{j=1}^J centeredLaneSawtooth q k c (M + j)| ≤ (q * k) / 2`
for ALL horizons `M, J : ℕ`. -/
theorem abs_sum_centeredLaneSawtooth_Icc_le {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (c M J : ℕ) :
    |∑ j ∈ Finset.Icc 1 J, centeredLaneSawtooth q k c (M + j)| ≤
      (q * k : ℝ) / 2 := by
  have hle := abs_sum_Icc_periodic_zero_sum_le
    (P := q * k) (Nat.mul_pos hq hk)
    (centeredLaneSawtooth_periodic q k c)
    (by simpa using sum_centeredLaneSawtooth_period_eq_zero hq hk c 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun n => abs_centeredLaneSawtooth_le_half hq hk c n) M J
  calc |∑ j ∈ Finset.Icc 1 J, centeredLaneSawtooth q k c (M + j)|
      ≤ ((q * k : ℕ) : ℝ) * (1 / 2) := hle
    _ = (q * k : ℝ) / 2 := by push_cast; ring

/-- Exact modulo-`q` progression period mean `μ_{0, r}(v)` in residue class `r : (ZMod q)ˣ`. -/
noncomputable def progressionMean (q K : ℕ) (v : ℕ → ℝ) (r : (ZMod q)ˣ) : ℝ :=
  (if r = 1 then 1 else 0) +
    ∑ k ∈ Finset.Icc 1 K, v k * ((laneRep q k r : ℝ) / (q : ℝ) - 1 / 2)

/-- **Exact Centered Sawtooth Expansion of `progressionResidual`**:
under `1 ≤ q`, `CoprimeSupported q K v`, and `RealZeroNetDrift K v`, both the `N / (q * k)` linear
drift and the `-1 / (2 * q * k)` discrete remainder shift cancel identically, leaving
`progressionResidual K v r N = progressionMean q K v r + ∑_{k=1}^K v k * centeredLaneSawtooth ...`
for every `N ≥ 1`. -/
theorem progressionResidual_eq_mean_add_sawtooth {q K : ℕ} {v : ℕ → ℝ} (hq : 1 ≤ q)
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v)
    (r : (ZMod q)ˣ) {N : ℕ} (hN : 1 ≤ N) :
    progressionResidual K v r N =
      progressionMean q K v r +
        ∑ k ∈ Finset.Icc 1 K, v k * centeredLaneSawtooth q k (laneRep q k r) N := by
  rw [progressionResidual_eq_sub_sum_laneCount K v r hN]
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hterm : ∑ k ∈ Finset.Icc 1 K, v k * (laneCount q k r N : ℝ) =
      ∑ k ∈ Finset.Icc 1 K,
        ((((N : ℝ) + 1 / 2) / (q : ℝ)) * (v k / (k : ℝ)) -
          (v k * ((laneRep q k r : ℝ) / (q : ℝ) - 1 / 2) +
            v k * centeredLaneSawtooth q k (laneRep q k r) N)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
    by_cases hkq : Nat.Coprime k q
    · let c : ℕ := laneRep q k r
      let P : ℕ := q * k
      have hPpos : 0 < P := Nat.mul_pos hq hk1
      have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      have hcq : c ≤ q := laneRep_le hq r
      have hdiv_eq := laneCount_eq_div hq hk1 hkq r N
      have heucl : ((P : ℕ) : ℝ) * (laneCount q k r N : ℝ) +
          (((N + k * (q - c)) % P : ℕ) : ℝ) = ((N + k * (q - c) : ℕ) : ℝ) := by
        rw [hdiv_eq]
        exact_mod_cast Nat.div_add_mod (N + k * (q - c)) P
      have hrhs_cast : ((N + k * (q - c) : ℕ) : ℝ) =
          (N : ℝ) + (k : ℝ) * ((q : ℝ) - (c : ℝ)) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hcq]
      have hP_cast : ((P : ℕ) : ℝ) = (q : ℝ) * (k : ℝ) := by
        dsimp [P]; push_cast; rfl
      have hPsub_cast : ((P - 1 : ℕ) : ℝ) = (q : ℝ) * (k : ℝ) - 1 := by
        have h1 : 1 ≤ P := by omega
        rw [Nat.cast_sub h1, Nat.cast_one, hP_cast]
      unfold centeredLaneSawtooth
      change v k * (laneCount q k r N : ℝ) =
        (((N : ℝ) + 1 / 2) / (q : ℝ)) * (v k / (k : ℝ)) -
          (v k * ((c : ℝ) / (q : ℝ) - 1 / 2) +
            v k * ((((N + k * (q - c)) % P : ℕ) : ℝ) / ((P : ℕ) : ℝ) -
              ((P - 1 : ℕ) : ℝ) / (2 * ((P : ℕ) : ℝ))))
      rw [hP_cast, hPsub_cast]
      rw [hP_cast, hrhs_cast] at heucl
      field_simp [hq_ne, hk_ne]
      linear_combination (v k) * 2 * heucl
    · rw [hcop k hk hkq]
      simp
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hdrift, mul_zero, zero_sub,
    Finset.sum_add_distrib]
  unfold progressionMean
  ring

/-- At `q = 1`, vanishing of `progressionMean 1 K v r` is equivalent to `RealZeroDCOffset K v`. -/
theorem progressionMean_modOne_eq_zero_iff (K : ℕ) (v : ℕ → ℝ) (r : (ZMod 1)ˣ) :
    progressionMean 1 K v r = 0 ↔ RealZeroDCOffset K v := by
  have hr1 : r = 1 := Subsingleton.elim r 1
  have hrep : ∀ k : ℕ, laneRep 1 k 1 = 1 := fun _ => by simp [laneRep]
  unfold progressionMean RealZeroDCOffset
  simp only [hr1, ↓reduceIte, hrep, Nat.cast_one, div_one]
  have hsum : ∑ k ∈ Finset.Icc 1 K, v k * ((1 : ℝ) - 1 / 2) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 K, v k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]

/-- **Antipodal Lane Representative Reflection (`c_k(r) + c_{-k}(r) = q`)**:
for `2 ≤ q` and `Nat.Coprime k q`, whenever `(k' : ZMod q) = -(k : ZMod q)`, the lane
representatives satisfy `laneRep q k r + laneRep q k' r = q`. -/
theorem laneRep_add_of_zmod_neg {q k k' : ℕ} (hq : 2 ≤ q) (hkq : Nat.Coprime k q)
    (hneg : (k' : ZMod q) = -(k : ZMod q)) (r : (ZMod q)ˣ) :
    laneRep q k r + laneRep q k' r = q := by
  have hq1 : 1 ≤ q := by omega
  have hk_unit : IsUnit (k : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hkq
  have hk'_unit : IsUnit (k' : ZMod q) := by
    rw [hneg]
    exact hk_unit.neg
  have hk'q : Nat.Coprime k' q := (ZMod.isUnit_iff_coprime k' q).mp hk'_unit
  let c : ℕ := laneRep q k r
  have hc1 : 1 ≤ c := laneRep_pos q k r
  have hclt : c < q := laneRep_lt_of_two_le hq r
  let c' : ℕ := q - c
  have hc'_mod : ((k' * c' : ℕ) : ZMod q) = (r : ZMod q) := by
    have hsum_zmod : (c : ZMod q) + (c' : ZMod q) = 0 := by
      have hsum_nat : c + c' = q := by omega
      have hcast : ((c + c' : ℕ) : ZMod q) = (q : ZMod q) := congrArg Nat.cast hsum_nat
      simpa using hcast
    have hc'_neg : (c' : ZMod q) = -(c : ZMod q) := eq_neg_of_add_eq_zero_right hsum_zmod
    calc ((k' * c' : ℕ) : ZMod q) = (k' : ZMod q) * (c' : ZMod q) := Nat.cast_mul k' c'
      _ = (-(k : ZMod q)) * (-(c : ZMod q)) := by rw [hneg, hc'_neg]
      _ = (k : ZMod q) * (c : ZMod q) := neg_mul_neg _ _
      _ = ((k * c : ℕ) : ZMod q) := (Nat.cast_mul k c).symm
      _ = (r : ZMod q) := mul_laneRep_zmod_eq hq1 hkq r
  have hc'_eq : c' = laneRep q k' r :=
    laneRep_unique hq1 hk'q r (by omega) (by omega) hc'_mod
  omega

/-- Grouping `progressionMean` by coprime residue classes `a : (ZMod q)ˣ` for `q ≥ 2` under
`CoprimeSupported q K v`. -/
theorem progressionMean_eq_ite_add_sum_units {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hq : 2 ≤ q) (hcop : CoprimeSupported q K v) (r : (ZMod q)ˣ) :
    progressionMean q K v r =
      (if r = 1 then 1 else 0) +
        ∑ a : (ZMod q)ˣ,
          residueWeightSum q K v a *
            ((laneRep q (a : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2) := by
  classical
  have hq1 : 1 ≤ q := by omega
  unfold progressionMean
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K)
    (fun k : ℕ => IsUnit (k : ZMod q))]
  have hnonunit : ∑ k ∈ (Finset.Icc 1 K).filter (fun k : ℕ => ¬ IsUnit (k : ZMod q)),
      v k * ((laneRep q k r : ℝ) / (q : ℝ) - 1 / 2) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨hkIcc, hnu⟩ := Finset.mem_filter.mp hk
    have hncop : ¬ Nat.Coprime k q := fun hc => hnu ((ZMod.isUnit_iff_coprime k q).mpr hc)
    rw [hcop k hkIcc hncop, zero_mul]
  rw [hnonunit, add_zero]
  have hpart : (Finset.Icc 1 K).filter (fun k : ℕ => IsUnit (k : ZMod q)) =
      Finset.univ.biUnion (fun a : (ZMod q)ˣ =>
        (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q))) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hk, hu⟩
      exact ⟨hu.unit, hk, hu.unit_spec.symm⟩
    · rintro ⟨a, hk, ha⟩
      exact ⟨hk, ha ▸ a.isUnit⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod q)ˣ))
      (fun a : (ZMod q)ˣ => (Finset.Icc 1 K).filter (fun k : ℕ => (k : ZMod q) = (a : ZMod q))) := by
    intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun k hk1 hk2 => hne ?_
    exact Units.ext ((Finset.mem_filter.mp hk1).2.symm.trans (Finset.mem_filter.mp hk2).2)
  rw [hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold residueWeightSum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hka : (k : ZMod q) = (a : ZMod q) := (Finset.mem_filter.mp hk).2
  have hkq : Nat.Coprime k q :=
    (ZMod.isUnit_iff_coprime k q).mp (hka ▸ a.isUnit)
  have hval_cast : (((a : ZMod q).val : ℕ) : ZMod q) = (a : ZMod q) :=
    ZMod.natCast_zmod_val (a : ZMod q)
  have hval_cop : Nat.Coprime (a : ZMod q).val q :=
    (ZMod.isUnit_iff_coprime (a : ZMod q).val q).mp (hval_cast.symm ▸ a.isUnit)
  have hrep_eq : laneRep q k r = laneRep q (a : ZMod q).val r := by
    symm
    refine laneRep_unique hq1 hkq r (laneRep_pos q _ r) (laneRep_le hq1 r) ?_
    calc ((k * laneRep q (a : ZMod q).val r : ℕ) : ZMod q)
        = (k : ZMod q) * (laneRep q (a : ZMod q).val r : ZMod q) := Nat.cast_mul _ _
      _ = (((a : ZMod q).val : ℕ) : ZMod q) * (laneRep q (a : ZMod q).val r : ZMod q) := by
          rw [hka, hval_cast]
      _ = (((a : ZMod q).val * laneRep q (a : ZMod q).val r : ℕ) : ZMod q) :=
          (Nat.cast_mul _ _).symm
      _ = (r : ZMod q) := mul_laneRep_zmod_eq hq1 hval_cop r
  rw [hrep_eq]

/-- Under `2 ≤ q`, `CoprimeSupported q K v`, and `EvenLaneBalanced q K v`, antipodal residue
pairing cancels the `s = 0` shift identically, pinning `progressionMean q K v r` to `δ_{r, 1}`. -/
theorem progressionMean_eq_ite_of_two_le_of_evenLaneBalanced {q K : ℕ} {v : ℕ → ℝ} (hq : 2 ≤ q)
    (hcop : CoprimeSupported q K v) (hbal : EvenLaneBalanced q K v) (r : (ZMod q)ˣ) :
    progressionMean q K v r = if r = 1 then 1 else 0 := by
  have : NeZero q := ⟨by omega⟩
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [progressionMean_eq_ite_add_sum_units hq hcop r]
  let g : (ZMod q)ˣ → ℝ := fun a =>
    residueWeightSum q K v a * ((laneRep q (a : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2)
  suffices hS : ∑ a : (ZMod q)ˣ, g a = 0 by
    change (if r = 1 then (1 : ℝ) else 0) + ∑ a : (ZMod q)ˣ, g a = _
    rw [hS, add_zero]
  have hneg_sum : ∑ a : (ZMod q)ˣ, g a = ∑ a : (ZMod q)ˣ, g (-a) := by
    symm
    exact Equiv.sum_comp (Equiv.neg (ZMod q)ˣ) g
  have hpair_zero : ∀ a : (ZMod q)ˣ, g a + g (-a) = 0 := by
    intro a
    dsimp [g]
    rw [← hbal a]
    have hval_cast : (((a : ZMod q).val : ℕ) : ZMod q) = (a : ZMod q) :=
      ZMod.natCast_zmod_val (a : ZMod q)
    have hval_cop : Nat.Coprime (a : ZMod q).val q :=
      (ZMod.isUnit_iff_coprime (a : ZMod q).val q).mp (hval_cast.symm ▸ a.isUnit)
    have hneg_cast : ((((-a : (ZMod q)ˣ) : ZMod q).val : ℕ) : ZMod q) =
        -(((a : ZMod q).val : ℕ) : ZMod q) := by
      rw [ZMod.natCast_zmod_val, hval_cast, Units.val_neg]
    have hadd_rep : laneRep q (a : ZMod q).val r +
        laneRep q ((-a : (ZMod q)ˣ) : ZMod q).val r = q :=
      laneRep_add_of_zmod_neg hq hval_cop hneg_cast r
    have hadd_real : (laneRep q (a : ZMod q).val r : ℝ) +
        (laneRep q ((-a : (ZMod q)ˣ) : ZMod q).val r : ℝ) = (q : ℝ) := by
      exact_mod_cast hadd_rep
    have hcancel : ((laneRep q (a : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2) +
        ((laneRep q ((-a : (ZMod q)ˣ) : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2) = 0 := by
      field_simp [hq_ne]
      linarith
    calc residueWeightSum q K v a *
            ((laneRep q (a : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2) +
          residueWeightSum q K v a *
            ((laneRep q ((-a : (ZMod q)ˣ) : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2)
        = residueWeightSum q K v a *
            (((laneRep q (a : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2) +
              ((laneRep q ((-a : (ZMod q)ˣ) : ZMod q).val r : ℝ) / (q : ℝ) - 1 / 2)) :=
          (mul_add _ _ _).symm
      _ = 0 := by rw [hcancel, mul_zero]
  have htwo : 2 * (∑ a : (ZMod q)ˣ, g a) = 0 := by
    calc 2 * (∑ a : (ZMod q)ˣ, g a)
        = (∑ a : (ZMod q)ˣ, g a) + ∑ a : (ZMod q)ˣ, g a := two_mul _
      _ = (∑ a : (ZMod q)ˣ, g a) + ∑ a : (ZMod q)ˣ, g (-a) := by rw [← hneg_sum]
      _ = ∑ a : (ZMod q)ˣ, (g a + g (-a)) := Finset.sum_add_distrib.symm
      _ = 0 := Finset.sum_eq_zero fun a _ => hpair_zero a
  linarith

/-- **Antipodal Period Mean Identity (`progressionMean = δ_{r, 1}` for `q ≥ 3`)**:
under `3 ≤ q`, `CoprimeSupported q K v`, and `EvenLaneBalanced q K v`, every progression mean
`progressionMean q K v r` equals `if r = 1 then 1 else 0`, eliminating all odd-character
Bernoulli divisions (including imprimitive moduli such as `q = 21`). -/
theorem progressionMean_eq_ite_of_evenLaneBalanced {q K : ℕ} {v : ℕ → ℝ} (hq : 3 ≤ q)
    (hcop : CoprimeSupported q K v) (hbal : EvenLaneBalanced q K v) (r : (ZMod q)ˣ) :
    progressionMean q K v r = if r = 1 then 1 else 0 :=
  progressionMean_eq_ite_of_two_le_of_evenLaneBalanced (by omega) hcop hbal r

/-- At `q = 2`, `(ZMod 2)ˣ` is a subsingleton (`-a = a`), so every coprime-supported profile
automatically satisfies `progressionMean 2 K v r = if r = 1 then 1 else 0` without any balance
hypothesis. -/
theorem progressionMean_modTwo_eq_ite {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported 2 K v) (r : (ZMod 2)ˣ) :
    progressionMean 2 K v r = if r = 1 then 1 else 0 := by
  have hbal : EvenLaneBalanced 2 K v := fun a => by
    rw [show (-a : (ZMod 2)ˣ) = a from Subsingleton.elim (-a) a]
  exact progressionMean_eq_ite_of_two_le_of_evenLaneBalanced le_rfl hcop hbal r

/-- Unit period mean-square law `∑_r μ_{0, r}^2 = 1` for all `2 ≤ q` under `EvenLaneBalanced`. -/
theorem sum_sq_progressionMean_eq_one_of_two_le_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 2 ≤ q) (hcop : CoprimeSupported q K v)
    (hbal : EvenLaneBalanced q K v) :
    ∑ r : (ZMod q)ˣ, (progressionMean q K v r) ^ 2 = 1 := by
  have hcongr : ∑ r : (ZMod q)ˣ, (progressionMean q K v r) ^ 2 =
      ∑ r : (ZMod q)ˣ, (if r = 1 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [progressionMean_eq_ite_of_two_le_of_evenLaneBalanced hq hcop hbal r]
    split_ifs <;> norm_num
  rw [hcongr, Finset.sum_ite_eq' Finset.univ (1 : (ZMod q)ˣ)]
  simp

/-- `q`-independent `L¹` period-mean sum `∑_r |μ_{0, r}| = 1` for all `2 ≤ q` under
`EvenLaneBalanced`. -/
theorem sum_abs_progressionMean_eq_one_of_two_le_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 2 ≤ q) (hcop : CoprimeSupported q K v)
    (hbal : EvenLaneBalanced q K v) :
    ∑ r : (ZMod q)ˣ, |progressionMean q K v r| = 1 := by
  have hcongr : ∑ r : (ZMod q)ˣ, |progressionMean q K v r| =
      ∑ r : (ZMod q)ˣ, (if r = 1 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [progressionMean_eq_ite_of_two_le_of_evenLaneBalanced hq hcop hbal r]
    split_ifs <;> norm_num
  rw [hcongr, Finset.sum_ite_eq' Finset.univ (1 : (ZMod q)ˣ)]
  simp

/-- Unconditional unit period mean-square law at `q = 2` under `CoprimeSupported 2 K v` alone. -/
theorem sum_sq_progressionMean_modTwo_eq_one {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported 2 K v) :
    ∑ r : (ZMod 2)ˣ, (progressionMean 2 K v r) ^ 2 = 1 := by
  have hbal : EvenLaneBalanced 2 K v := fun a => by
    rw [show (-a : (ZMod 2)ˣ) = a from Subsingleton.elim (-a) a]
  exact sum_sq_progressionMean_eq_one_of_two_le_of_evenLaneBalanced le_rfl hcop hbal

/-- **`q`-Independent Unit Period Mean-Square Law (`∑_r μ_{0, r}^2 = 1`)**:
for `3 ≤ q`, `CoprimeSupported q K v`, and `EvenLaneBalanced q K v`, the sum of squared
progression means across `(ZMod q)ˣ` equals `1`, completely independently of `q`. -/
theorem sum_sq_progressionMean_eq_one_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 3 ≤ q) (hcop : CoprimeSupported q K v)
    (hbal : EvenLaneBalanced q K v) :
    ∑ r : (ZMod q)ˣ, (progressionMean q K v r) ^ 2 = 1 :=
  sum_sq_progressionMean_eq_one_of_two_le_of_evenLaneBalanced (by omega) hcop hbal

/-- `q`-independent `L¹` period-mean sum `∑_r |μ_{0, r}| = 1` under `EvenLaneBalanced`. -/
theorem sum_abs_progressionMean_eq_one_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 3 ≤ q) (hcop : CoprimeSupported q K v)
    (hbal : EvenLaneBalanced q K v) :
    ∑ r : (ZMod q)ˣ, |progressionMean q K v r| = 1 :=
  sum_abs_progressionMean_eq_one_of_two_le_of_evenLaneBalanced (by omega) hcop hbal

/-! #### Sharp Abel Summation-by-Parts Tail Inequality & Pairwise-Periodic Horizon Collapse -/

/-- Exact two-sided Abel summation-by-parts bound on centered `1 / ((M + j)(M + j + 1))` tails:
if `|∑_{i=1}^j g (M + i)| ≤ C_osc` for `1 ≤ j ≤ J` (`0 ≤ C_osc`), then
`|∑_{j=1}^J g (M + j) / ((M + j)(M + j + 1))| ≤ C_osc / ((M + 1)(M + 2))`. -/
theorem abs_sum_Icc_centered_div_mul_succ_le (g : ℕ → ℝ) {C_osc : ℝ} (hC : 0 ≤ C_osc)
    (M J : ℕ) (hosc : ∀ j ∈ Finset.Icc 1 J, |∑ i ∈ Finset.Icc 1 j, g (M + i)| ≤ C_osc) :
    |∑ j ∈ Finset.Icc 1 J,
        g (M + j) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1))| ≤
      C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty, abs_zero]
    positivity
  · obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hJpos
    rw [Nat.add_comm 1 L] at hosc ⊢
    let w : ℕ → ℝ := fun j => 1 / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1))
    let F : ℕ → ℝ := fun j => ∑ i ∈ Finset.Icc 1 j, g (M + i)
    have habel : ∀ m : ℕ,
        ∑ j ∈ Finset.Icc 1 (m + 1), g (M + j) * w j =
          F (m + 1) * w (m + 1) + ∑ j ∈ Finset.Icc 1 m, F j * (w j - w (j + 1)) := by
      intro m
      induction m with
      | zero =>
        simp [F]
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1), ih]
        have hFstep : F (m + 1 + 1) = F (m + 1) + g (M + (m + 1 + 1)) := by
          dsimp [F]
          exact Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1) (fun i => g (M + i))
        have hg : g (M + (m + 1 + 1)) = F (m + 1 + 1) - F (m + 1) := by linarith
        rw [hg, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        ring
    have hwtel : ∀ m : ℕ,
        w (m + 1) + ∑ j ∈ Finset.Icc 1 m, (w j - w (j + 1)) = w 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        linarith
    have hw_nonneg : ∀ j : ℕ, 0 ≤ w j := fun j => by dsimp [w]; positivity
    have hw_diff_nonneg : ∀ j : ℕ, 1 ≤ j → 0 ≤ w j - w (j + 1) := by
      intro j hj1
      dsimp [w]
      have hpos : (0 : ℝ) < ((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1) := by
        have hMj : 1 ≤ M + j := by omega
        have hMj_r : (1 : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast hMj
        positivity
      have hle : ((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1) ≤
          ((M + (j + 1) : ℕ) : ℝ) * (((M + (j + 1) : ℕ) : ℝ) + 1) := by
        have hcast : ((M + (j + 1) : ℕ) : ℝ) = ((M + j : ℕ) : ℝ) + 1 := by push_cast; ring
        have h0 : (0 : ℝ) ≤ ((M + j : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [hcast]
        nlinarith
      have hdiv := one_div_le_one_div_of_le hpos hle
      linarith
    have hrew : ∑ j ∈ Finset.Icc 1 (L + 1),
        g (M + j) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1)) =
        ∑ j ∈ Finset.Icc 1 (L + 1), g (M + j) * w j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [w]
      ring
    rw [hrew, habel L]
    have hFL : |F (L + 1)| ≤ C_osc := hosc (L + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    calc |F (L + 1) * w (L + 1) + ∑ j ∈ Finset.Icc 1 L, F j * (w j - w (j + 1))|
        ≤ |F (L + 1) * w (L + 1)| +
            |∑ j ∈ Finset.Icc 1 L, F j * (w j - w (j + 1))| := abs_add_le _ _
      _ ≤ |F (L + 1)| * w (L + 1) +
            ∑ j ∈ Finset.Icc 1 L, |F j| * (w j - w (j + 1)) := by
          rw [abs_mul, abs_of_nonneg (hw_nonneg (L + 1))]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_of_nonneg (hw_diff_nonneg j (Finset.mem_Icc.mp hj).1)]
      _ ≤ C_osc * w (L + 1) + ∑ j ∈ Finset.Icc 1 L, C_osc * (w j - w (j + 1)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right hFL (hw_nonneg (L + 1))) ?_
          refine Finset.sum_le_sum fun j hj => ?_
          obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
          exact mul_le_mul_of_nonneg_right
            (hosc j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)) (hw_diff_nonneg j hj1)
      _ = C_osc * (w (L + 1) + ∑ j ∈ Finset.Icc 1 L, (w j - w (j + 1))) := by
          rw [← Finset.mul_sum, mul_add]
      _ = C_osc * w 1 := by rw [hwtel L]
      _ = C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
          dsimp [w]
          push_cast
          ring

/-- **Sharp Abel Summation-by-Parts Tail Inequality**:
for any `f : ℕ → ℝ`, `0 ≤ V`, `0 ≤ C_osc`, and `M, J : ℕ`, if all centered partial sums satisfy
`|∑_{i=1}^j (f (M + i) - V)| ≤ C_osc` for `1 ≤ j ≤ J`, then
`∑_{j=1}^J f (M + j) / ((M + j)(M + j + 1)) ≤ V / (M + 1) + C_osc / ((M + 1)(M + 2))`. -/
theorem sum_Icc_div_mul_succ_le_of_centered_bound (f : ℕ → ℝ) {V C_osc : ℝ}
    (hV : 0 ≤ V) (hC : 0 ≤ C_osc) (M J : ℕ)
    (hosc : ∀ j ∈ Finset.Icc 1 J, |∑ i ∈ Finset.Icc 1 j, (f (M + i) - V)| ≤ C_osc) :
    ∑ j ∈ Finset.Icc 1 J,
      f (M + j) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1)) ≤
      V / ((M : ℝ) + 1) + C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  have hsplit : ∑ j ∈ Finset.Icc 1 J,
      f (M + j) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1)) =
      V * (∑ j ∈ Finset.Icc 1 J,
        (1 : ℝ) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1))) +
      ∑ j ∈ Finset.Icc 1 J,
        (f (M + j) - V) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmain_le : V * (∑ j ∈ Finset.Icc 1 J,
        (1 : ℝ) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1))) ≤
      V / ((M : ℝ) + 1) := by
    rw [sum_Icc_one_eq_sum_range
      (fun n => (1 : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))) M J]
    calc V * ∑ i ∈ Finset.range J,
            (1 : ℝ) / (((M + 1 + i : ℕ) : ℝ) * (((M + 1 + i : ℕ) : ℝ) + 1))
        ≤ V * (1 / ((M : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_mul_succ_le M J) hV
      _ = V / ((M : ℝ) + 1) := by ring
  have hosc_le : ∑ j ∈ Finset.Icc 1 J,
        (f (M + j) - V) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1)) ≤
      C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) :=
    le_of_abs_le (abs_sum_Icc_centered_div_mul_succ_le (fun n => f n - V) hC M J hosc)
  linarith

/-- Infinite-horizon tail bound on `progressionEnergy q K v - progressionEnergyFin q K v M`
from any uniform centered partial-sum bound above `M`. -/
theorem progressionEnergy_sub_fin_le_of_centered_bound {q : ℕ} [NeZero q]
    (K : ℕ) (v : ℕ → ℝ) {V C_osc : ℝ} (hV : 0 ≤ V) (hC : 0 ≤ C_osc) (M : ℕ)
    (hosc : ∀ j : ℕ, 1 ≤ j →
      |∑ i ∈ Finset.Icc 1 j,
        ((∑ r : (ZMod q)ˣ, (progressionResidual K v r (M + i)) ^ 2) - V)| ≤ C_osc) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      V / ((M : ℝ) + 1) + C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  let f : ℕ → ℝ := fun N => ∑ r : (ZMod q)ˣ, (progressionResidual K v r N) ^ 2
  let term : ℕ → ℝ := fun N => if N = 0 then 0 else f N / ((N : ℝ) * ((N : ℝ) + 1))
  have hterm_nonneg : ∀ N : ℕ, 0 ≤ term N := by
    intro N
    dsimp [term, f]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hrange_M : ∑ N ∈ Finset.range (M + 1), term N = progressionEnergyFin q K v M := by
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have h0 : term 0 = 0 := by simp [term]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun N hN => ?_
    have hN0 : N ≠ 0 := by have := (Finset.mem_Icc.mp hN).1; omega
    simp [term, f, hN0]
  have hrange_bound : ∀ n : ℕ,
      ∑ N ∈ Finset.range n, term N ≤
        progressionEnergyFin q K v M + V / ((M : ℝ) + 1) +
          C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
    intro n
    by_cases hn : n ≤ M + 1
    · calc ∑ N ∈ Finset.range n, term N
          ≤ ∑ N ∈ Finset.range (M + 1), term N :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono hn) (fun i _ _ => hterm_nonneg i)
        _ = progressionEnergyFin q K v M := hrange_M
        _ ≤ progressionEnergyFin q K v M + V / ((M : ℝ) + 1) +
              C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
            have h1 : 0 ≤ V / ((M : ℝ) + 1) := by positivity
            have h2 : 0 ≤ C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by positivity
            linarith
    · have hMn : M + 1 ≤ n := le_of_not_ge hn
      obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le hMn
      rw [Finset.sum_range_add, hrange_M]
      have htail_eq : ∑ i ∈ Finset.range J, term (M + 1 + i) =
          ∑ j ∈ Finset.Icc 1 J,
            f (M + j) / (((M + j : ℕ) : ℝ) * (((M + j : ℕ) : ℝ) + 1)) := by
        rw [sum_Icc_one_eq_sum_range
          (fun N => f N / ((N : ℝ) * ((N : ℝ) + 1))) M J]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [term]
      rw [htail_eq, add_assoc]
      gcongr
      exact sum_Icc_div_mul_succ_le_of_centered_bound f hV hC M J
        fun j hj => hosc j (Finset.mem_Icc.mp hj).1
  have htsum_le : progressionEnergy q K v ≤
      progressionEnergyFin q K v M + V / ((M : ℝ) + 1) +
        C_osc / (((M : ℝ) + 1) * ((M : ℝ) + 2)) :=
    Real.tsum_le_of_sum_range_le hterm_nonneg hrange_bound
  linarith

/-- Exact period covariance of two centered sawtooth lanes `(q, k, c₁)` and `(q, k', c₂)`
over their pairwise period `q * Nat.lcm k k'`. -/
noncomputable def lanePairCovariance (q k k' c₁ c₂ : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (q * Nat.lcm k k'),
    centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n) /
    ((q * Nat.lcm k k' : ℕ) : ℝ)

/-- Total modulo-`q` periodic variance of `progressionResidual` across `(ZMod q)ˣ`. -/
noncomputable def progressionPeriodicVariance (q : ℕ) [NeZero q] (K : ℕ) (v : ℕ → ℝ) : ℝ :=
  ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
    v k * v k' * lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r)

/-- Exact `(q * Nat.lcm k k')`-periodicity of the pairwise sawtooth product. -/
theorem centeredLaneSawtooth_mul_periodic (q k k' c₁ c₂ N : ℕ) :
    centeredLaneSawtooth q k c₁ (N + q * Nat.lcm k k') *
        centeredLaneSawtooth q k' c₂ (N + q * Nat.lcm k k') =
      centeredLaneSawtooth q k c₁ N * centeredLaneSawtooth q k' c₂ N := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp
  · rcases Nat.eq_zero_or_pos k' with rfl | hk'pos
    · simp
    · have hd1 : k ∣ Nat.lcm k k' := Nat.dvd_lcm_left k k'
      have hd2 : k' ∣ Nat.lcm k k' := Nat.dvd_lcm_right k k'
      have hm1 : N + q * Nat.lcm k k' = N + q * k * (Nat.lcm k k' / k) := by
        calc N + q * Nat.lcm k k' = N + q * (k * (Nat.lcm k k' / k)) := by
              rw [Nat.mul_div_cancel' hd1]
          _ = N + q * k * (Nat.lcm k k' / k) := by ring
      have hm2 : N + q * Nat.lcm k k' = N + q * k' * (Nat.lcm k k' / k') := by
        calc N + q * Nat.lcm k k' = N + q * (k' * (Nat.lcm k k' / k')) := by
              rw [Nat.mul_div_cancel' hd2]
          _ = N + q * k' * (Nat.lcm k k' / k') := by ring
      rw [hm1, centeredLaneSawtooth_add_mul]
      rw [← hm1, hm2, centeredLaneSawtooth_add_mul]

/-- Uniform covariance amplitude bound `|lanePairCovariance q k k' c₁ c₂| ≤ 1 / 4`
for `1 ≤ q`, `1 ≤ k`, `1 ≤ k'`. -/
theorem abs_lanePairCovariance_le_quarter {q k k' : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (c₁ c₂ : ℕ) :
    |lanePairCovariance q k k' c₁ c₂| ≤ 1 / 4 := by
  let P : ℕ := q * Nat.lcm k k'
  have hPpos : 0 < P := Nat.mul_pos hq (Nat.lcm_pos hk hk')
  have hP_real : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hPpos
  unfold lanePairCovariance
  change |(∑ n ∈ Finset.range P,
      centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n) / (P : ℝ)| ≤ 1 / 4
  rw [abs_div, abs_of_pos hP_real, div_le_iff₀ hP_real]
  calc |∑ n ∈ Finset.range P,
          centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n|
      ≤ ∑ n ∈ Finset.range P,
          |centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range P, (1 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_mul]
        calc |centeredLaneSawtooth q k c₁ n| * |centeredLaneSawtooth q k' c₂ n|
            ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
              mul_le_mul (abs_centeredLaneSawtooth_le_half hq hk c₁ n)
                (abs_centeredLaneSawtooth_le_half hq hk' c₂ n) (abs_nonneg _) (by norm_num)
          _ = 1 / 4 := by norm_num
    _ = 1 / 4 * (P : ℝ) := by simp [mul_comm]

/-- **Pairwise Centered Sawtooth Partial-Sum Bound (`≤ (q * k * k') / 2`)**:
for `1 ≤ q`, `1 ≤ k`, `1 ≤ k'`, centered partial sums of `centeredLaneSawtooth * centeredLaneSawtooth`
around `lanePairCovariance` are bounded by `(q * k * k') / 2` for ALL horizons `M, J : ℕ`. -/
theorem abs_sum_centeredLaneSawtooth_mul_sub_covariance_Icc_le {q k k' : ℕ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hk' : 1 ≤ k') (c₁ c₂ M J : ℕ) :
    |∑ j ∈ Finset.Icc 1 J,
        (centeredLaneSawtooth q k c₁ (M + j) * centeredLaneSawtooth q k' c₂ (M + j) -
          lanePairCovariance q k k' c₁ c₂)| ≤
      (q * k * k' : ℝ) / 2 := by
  let P : ℕ := q * Nat.lcm k k'
  have hPpos : 0 < P := Nat.mul_pos hq (Nat.lcm_pos hk hk')
  have hP_ne : (P : ℝ) ≠ 0 := by exact_mod_cast hPpos.ne'
  let h : ℕ → ℝ := fun n =>
    centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n -
      lanePairCovariance q k k' c₁ c₂
  have hh_per : ∀ n : ℕ, h (n + P) = h n := by
    intro n
    dsimp [h, P]
    rw [centeredLaneSawtooth_mul_periodic]
  have hh_zero : ∑ n ∈ Finset.range P, h n = 0 := by
    dsimp [h]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    unfold lanePairCovariance
    change (∑ n ∈ Finset.range P,
        centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n) -
      (P : ℝ) * ((∑ n ∈ Finset.range P,
        centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n) / (P : ℝ)) = 0
    rw [mul_div_cancel₀ _ hP_ne, sub_self]
  have hh_amp : ∀ n : ℕ, |h n| ≤ 1 / 2 := by
    intro n
    dsimp [h]
    have hprod : |centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n| ≤ 1 / 4 := by
      rw [abs_mul]
      calc |centeredLaneSawtooth q k c₁ n| * |centeredLaneSawtooth q k' c₂ n|
          ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
            mul_le_mul (abs_centeredLaneSawtooth_le_half hq hk c₁ n)
              (abs_centeredLaneSawtooth_le_half hq hk' c₂ n) (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := by norm_num
    have hcov := abs_lanePairCovariance_le_quarter hq hk hk' c₁ c₂
    calc |centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n -
            lanePairCovariance q k k' c₁ c₂|
        ≤ |centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n| +
            |lanePairCovariance q k k' c₁ c₂| := abs_sub _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hprod hcov
      _ = 1 / 2 := by norm_num
  have hP_le : P ≤ q * (k * k') := by
    dsimp [P]
    refine Nat.mul_le_mul_left q ?_
    have hgpos : 1 ≤ Nat.gcd k k' := Nat.gcd_pos_of_pos_left k' hk
    calc Nat.lcm k k' = 1 * Nat.lcm k k' := (one_mul _).symm
      _ ≤ Nat.gcd k k' * Nat.lcm k k' := Nat.mul_le_mul_right _ hgpos
      _ = k * k' := Nat.gcd_mul_lcm k k'
  have hP_real : (P : ℝ) ≤ (q : ℝ) * (k : ℝ) * (k' : ℝ) := by
    have hc : (P : ℝ) ≤ ((q * (k * k') : ℕ) : ℝ) := by exact_mod_cast hP_le
    calc (P : ℝ) ≤ ((q * (k * k') : ℕ) : ℝ) := hc
      _ = (q : ℝ) * (k : ℝ) * (k' : ℝ) := by push_cast; ring
  have hbound := abs_sum_Icc_periodic_zero_sum_le hPpos hh_per hh_zero
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hh_amp M J
  calc |∑ j ∈ Finset.Icc 1 J, h (M + j)|
      ≤ (P : ℝ) * (1 / 2) := hbound
    _ ≤ ((q : ℝ) * (k : ℝ) * (k' : ℝ)) * (1 / 2) := by linarith
    _ = (q * k * k' : ℝ) / 2 := by ring

private lemma exists_mul_pairPeriod_eq_progressionPeriod {q K k k' : ℕ} (hq : 1 ≤ q)
    (hk : k ∈ Finset.Icc 1 K) (hk' : k' ∈ Finset.Icc 1 K) :
    ∃ m : ℕ, 1 ≤ m ∧ m * (q * Nat.lcm k k') = progressionPeriod q K := by
  let L0 : ℕ := (Finset.Icc 1 K).lcm id
  have hdvd : Nat.lcm k k' ∣ L0 :=
    Nat.lcm_dvd (Finset.dvd_lcm hk) (Finset.dvd_lcm hk')
  refine ⟨L0 / Nat.lcm k k', ?_, ?_⟩
  · have hpos : 0 < progressionPeriod q K := progressionPeriod_pos hq K
    have hm_ne : L0 / Nat.lcm k k' ≠ 0 := by
      intro h0
      have hmP : (L0 / Nat.lcm k k') * (q * Nat.lcm k k') = progressionPeriod q K := by
        unfold progressionPeriod
        dsimp [L0] at hdvd ⊢
        calc (L0 / Nat.lcm k k') * (q * Nat.lcm k k') =
              q * (Nat.lcm k k' * (L0 / Nat.lcm k k')) := by ring
          _ = q * L0 := by rw [Nat.mul_div_cancel' hdvd]
      rw [h0, zero_mul] at hmP
      omega
    exact Nat.one_le_iff_ne_zero.mpr hm_ne
  · unfold progressionPeriod
    dsimp [L0] at hdvd ⊢
    calc (L0 / Nat.lcm k k') * (q * Nat.lcm k k') =
          q * (Nat.lcm k k' * (L0 / Nat.lcm k k')) := by ring
      _ = q * L0 := by rw [Nat.mul_div_cancel' hdvd]

/-- Exact identity expressing `progressionPeriodicVariance q K v` as the global-period mean of
squared sawtooth sums over `Finset.range (progressionPeriod q K)`. -/
theorem progressionPeriodicVariance_eq_period_avg {q : ℕ} [NeZero q] (K : ℕ) (v : ℕ → ℝ) :
    progressionPeriodicVariance q K v =
      (∑ n ∈ Finset.range (progressionPeriod q K),
        ∑ r : (ZMod q)ˣ,
          (∑ k ∈ Finset.Icc 1 K,
            v k * centeredLaneSawtooth q k (laneRep q k r) n) ^ 2) /
        (progressionPeriod q K : ℝ) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, progressionPeriod q K = L := ⟨_, rfl⟩
  rw [hL]
  have hcov_L : ∀ {k k' : ℕ}, k ∈ Finset.Icc 1 K → k' ∈ Finset.Icc 1 K →
      ∀ c₁ c₂ : ℕ, lanePairCovariance q k k' c₁ c₂ =
        (∑ n ∈ Finset.range L,
          centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n) / (L : ℝ) := by
    intro k k' hk hk' c₁ c₂
    obtain ⟨m, hm1, hmP⟩ := exists_mul_pairPeriod_eq_progressionPeriod hq hk hk'
    rw [hL] at hmP
    let P : ℕ := q * Nat.lcm k k'
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hsum_m := sum_range_mul_periodic
      (P := P)
      (g := fun n => centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n)
      (centeredLaneSawtooth_mul_periodic q k k' c₁ c₂) 0 m
    simp only [zero_add] at hsum_m
    rw [hmP] at hsum_m
    have hL_cast : (L : ℝ) = (m : ℝ) * (P : ℝ) := by exact_mod_cast hmP.symm
    unfold lanePairCovariance
    change (∑ n ∈ Finset.range P,
        centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n) / (P : ℝ) = _
    rw [hsum_m, hL_cast, mul_div_mul_left _ _ hm_ne]
  unfold progressionPeriodicVariance
  have hrw : ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
      v k * v k' * lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r) =
      ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
        (∑ n ∈ Finset.range L,
          (v k * centeredLaneSawtooth q k (laneRep q k r) n) *
            (v k' * centeredLaneSawtooth q k' (laneRep q k' r) n)) / (L : ℝ) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    refine Finset.sum_congr rfl fun k' hk' => ?_
    rw [hcov_L hk hk' (laneRep q k r) (laneRep q k' r), ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrw]
  simp_rw [← Finset.sum_div]
  congr 1
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsq : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 K, v k * centeredLaneSawtooth q k (laneRep q k r) n) ^ 2 =
      ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
        (v k * centeredLaneSawtooth q k (laneRep q k r) n) *
          (v k' * centeredLaneSawtooth q k' (laneRep q k' r) n) := by
    intro n
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- Nonnegativity `0 ≤ progressionPeriodicVariance q K v` for all nonzero `q`. -/
theorem progressionPeriodicVariance_nonneg {q : ℕ} [NeZero q] (K : ℕ) (v : ℕ → ℝ) :
    0 ≤ progressionPeriodicVariance q K v := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [progressionPeriodicVariance_eq_period_avg K v]
  have hLpos : (0 : ℝ) < (progressionPeriod q K : ℝ) := by
    exact_mod_cast progressionPeriod_pos hq K
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hLpos.le

/-- Uniform upper bound `progressionPeriodicVariance q K v ≤ (φ(q) / 4) * (∑_{k=1}^K |v k|)^2`. -/
theorem progressionPeriodicVariance_le {q : ℕ} [NeZero q] (K : ℕ) (v : ℕ → ℝ) :
    progressionPeriodicVariance q K v ≤
      ((q.totient : ℝ) / 4) * (∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2 := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  let L : ℕ := progressionPeriod q K
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast progressionPeriod_pos hq K
  let S : ℝ := ∑ k ∈ Finset.Icc 1 K, |v k|
  rw [progressionPeriodicVariance_eq_period_avg K v]
  rw [div_le_iff₀ hLpos]
  calc ∑ n ∈ Finset.range L, ∑ r : (ZMod q)ˣ,
          (∑ k ∈ Finset.Icc 1 K, v k * centeredLaneSawtooth q k (laneRep q k r) n) ^ 2
      ≤ ∑ _n ∈ Finset.range L, ∑ _r : (ZMod q)ˣ, (S / 2) ^ 2 := by
        refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun r _ => ?_
        rw [← sq_abs (∑ k ∈ Finset.Icc 1 K, v k * centeredLaneSawtooth q k (laneRep q k r) n)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |∑ k ∈ Finset.Icc 1 K, v k * centeredLaneSawtooth q k (laneRep q k r) n|
            ≤ ∑ k ∈ Finset.Icc 1 K, |v k * centeredLaneSawtooth q k (laneRep q k r) n| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.Icc 1 K, |v k| * (1 / 2) := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (abs_centeredLaneSawtooth_le_half hq (Finset.mem_Icc.mp hk).1 _ n) (abs_nonneg _)
          _ = S / 2 := by
              dsimp [S]
              rw [← Finset.sum_mul]
              ring
    _ = (L : ℝ) * ((q.totient : ℝ) * ((S / 2) ^ 2)) := by
        simp [Finset.card_univ, ZMod.card_units_eq_totient]
    _ = ((q.totient : ℝ) / 4) * S ^ 2 * (L : ℝ) := by ring

/-- **All-Moduli `ε`-Independent Infinite-Horizon Periodic Tail Bound**:
under `CoprimeSupported q K v` and `RealZeroNetDrift K v`, pairwise sawtooth periodicity
(`q * lcm(k, k') ≤ q * k * k'`) and Abel summation by parts yield an explicit infinite-horizon
bound on `progressionEnergy q K v - progressionEnergyFin q K v M` for ALL `M : ℕ` (`M ≥ 1` and `M = 0`). -/
theorem progressionEnergy_sub_fin_le_periodic_tail {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) (M : ℕ) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      ((∑ r : (ZMod q)ˣ, (progressionMean q K v r) ^ 2) +
          progressionPeriodicVariance q K v) / ((M : ℝ) + 1) +
        ((q : ℝ) * (∑ r : (ZMod q)ˣ, |progressionMean q K v r|) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          ((q.totient : ℝ) * (q : ℝ) / 2) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  let V : ℝ := (∑ r : (ZMod q)ˣ, (progressionMean q K v r) ^ 2) +
    progressionPeriodicVariance q K v
  let W₁ : ℝ := ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|
  let M₁ : ℝ := ∑ r : (ZMod q)ˣ, |progressionMean q K v r|
  let C_osc : ℝ := (q : ℝ) * M₁ * W₁ + ((q.totient : ℝ) * (q : ℝ) / 2) * W₁ ^ 2
  have hV0 : 0 ≤ V := add_nonneg
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (progressionPeriodicVariance_nonneg K v)
  have hW₁0 : 0 ≤ W₁ := Finset.sum_nonneg fun k _ => by positivity
  have hM₁0 : 0 ≤ M₁ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hC0 : 0 ≤ C_osc := by dsimp [C_osc]; positivity
  refine progressionEnergy_sub_fin_le_of_centered_bound K v hV0 hC0 M ?_
  intro j _hj1
  let s : (ZMod q)ˣ → ℕ → ℕ → ℝ := fun r k N =>
    centeredLaneSawtooth q k (laneRep q k r) N
  have hpointwise : ∀ i ∈ Finset.Icc 1 j,
      (∑ r : (ZMod q)ˣ, (progressionResidual K v r (M + i)) ^ 2) - V =
        (2 * ∑ r : (ZMod q)ˣ, progressionMean q K v r *
            ∑ k ∈ Finset.Icc 1 K, v k * s r k (M + i)) +
          ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            v k * v k' * (s r k (M + i) * s r k' (M + i) -
              lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r)) := by
    intro i hi
    have hMi : 1 ≤ M + i := by have := (Finset.mem_Icc.mp hi).1; omega
    have hexp : ∑ r : (ZMod q)ˣ, (progressionResidual K v r (M + i)) ^ 2 =
        (∑ r : (ZMod q)ˣ, (progressionMean q K v r) ^ 2) +
          (2 * ∑ r : (ZMod q)ˣ, progressionMean q K v r *
              ∑ k ∈ Finset.Icc 1 K, v k * s r k (M + i)) +
          ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            v k * v k' * (s r k (M + i) * s r k' (M + i)) := by
      have hcongr : ∑ r : (ZMod q)ˣ, (progressionResidual K v r (M + i)) ^ 2 =
          ∑ r : (ZMod q)ˣ,
            ((progressionMean q K v r) ^ 2 +
              (2 * (progressionMean q K v r *
                ∑ k ∈ Finset.Icc 1 K, v k * s r k (M + i))) +
              ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
                v k * v k' * (s r k (M + i) * s r k' (M + i))) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [progressionResidual_eq_mean_add_sawtooth hq hcop hdrift r hMi]
        dsimp [s]
        have hsq : (∑ k ∈ Finset.Icc 1 K, v k * centeredLaneSawtooth q k (laneRep q k r) (M + i)) ^ 2 =
            ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
              v k * v k' * (centeredLaneSawtooth q k (laneRep q k r) (M + i) *
                centeredLaneSawtooth q k' (laneRep q k' r) (M + i)) := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => by ring
        rw [add_sq, hsq]
        ring
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hexp]
    dsimp [V]
    unfold progressionPeriodicVariance
    have hsub : (∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          v k * v k' * (s r k (M + i) * s r k' (M + i))) -
        (∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          v k * v k' * lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r)) =
        ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          v k * v k' * (s r k (M + i) * s r k' (M + i) -
            lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k' _ => by ring
    linarith
  rw [Finset.sum_congr rfl hpointwise, Finset.sum_add_distrib]
  have hcross_bound : |∑ i ∈ Finset.Icc 1 j,
        2 * ∑ r : (ZMod q)ˣ, progressionMean q K v r *
          ∑ k ∈ Finset.Icc 1 K, v k * s r k (M + i)| ≤
      (q : ℝ) * M₁ * W₁ := by
    have hswap1 : (∑ i ∈ Finset.Icc 1 j,
          2 * ∑ r : (ZMod q)ˣ, progressionMean q K v r *
            ∑ k ∈ Finset.Icc 1 K, v k * s r k (M + i)) =
        ∑ r : (ZMod q)ˣ, 2 * progressionMean q K v r *
          ∑ k ∈ Finset.Icc 1 K, v k * ∑ i ∈ Finset.Icc 1 j, s r k (M + i) := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
      congr 2
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hswap1]
    calc |∑ r : (ZMod q)ˣ, 2 * progressionMean q K v r *
            ∑ k ∈ Finset.Icc 1 K, v k * ∑ i ∈ Finset.Icc 1 j, s r k (M + i)|
        ≤ ∑ r : (ZMod q)ˣ, |2 * progressionMean q K v r *
            ∑ k ∈ Finset.Icc 1 K, v k * ∑ i ∈ Finset.Icc 1 j, s r k (M + i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : (ZMod q)ˣ, 2 * |progressionMean q K v r| *
            ∑ k ∈ Finset.Icc 1 K, |v k| * ((q * k : ℝ) / 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_sum_centeredLaneSawtooth_Icc_le hq (Finset.mem_Icc.mp hk).1 _ M j)
            (abs_nonneg _)
      _ = (q : ℝ) * M₁ * W₁ := by
          have hinner : ∑ k ∈ Finset.Icc 1 K, |v k| * ((q * k : ℝ) / 2) =
              ((q : ℝ) / 2) * W₁ := by
            dsimp [W₁]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [hinner]
          rw [← Finset.sum_mul]
          have houter : ∑ r : (ZMod q)ˣ, 2 * |progressionMean q K v r| = 2 * M₁ :=
            (Finset.mul_sum _ _ _).symm
          rw [houter]
          ring
  have hquad_bound : |∑ i ∈ Finset.Icc 1 j,
        ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          v k * v k' * (s r k (M + i) * s r k' (M + i) -
            lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r))| ≤
      ((q.totient : ℝ) * (q : ℝ) / 2) * W₁ ^ 2 := by
    have hswap2 : (∑ i ∈ Finset.Icc 1 j,
          ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            v k * v k' * (s r k (M + i) * s r k' (M + i) -
              lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r))) =
        ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          v k * v k' * ∑ i ∈ Finset.Icc 1 j,
            (s r k (M + i) * s r k' (M + i) -
              lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ => (Finset.mul_sum _ _ _).symm
    rw [hswap2]
    calc |∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            v k * v k' * ∑ i ∈ Finset.Icc 1 j,
              (s r k (M + i) * s r k' (M + i) -
                lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r))|
        ≤ ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            |v k * v k' * ∑ i ∈ Finset.Icc 1 j,
              (s r k (M + i) * s r k' (M + i) -
                lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            |v k| * |v k'| * ((q * k * k' : ℝ) / 2) := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun k hk =>
            Finset.sum_le_sum fun k' hk' => ?_
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_sum_centeredLaneSawtooth_mul_sub_covariance_Icc_le
              hq (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk').1 _ _ M j)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = ((q.totient : ℝ) * (q : ℝ) / 2) * W₁ ^ 2 := by
          have hpair : ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
              |v k| * |v k'| * ((q * k * k' : ℝ) / 2) =
              ((q : ℝ) / 2) * W₁ ^ 2 := by
            dsimp [W₁]
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ => by ring
          simp [hpair, Finset.card_univ, ZMod.card_units_eq_totient]
          ring
  calc |(∑ i ∈ Finset.Icc 1 j,
          2 * ∑ r : (ZMod q)ˣ, progressionMean q K v r *
            ∑ k ∈ Finset.Icc 1 K, v k * s r k (M + i)) +
        ∑ i ∈ Finset.Icc 1 j,
          ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            v k * v k' * (s r k (M + i) * s r k' (M + i) -
              lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r))|
      ≤ |∑ i ∈ Finset.Icc 1 j,
          2 * ∑ r : (ZMod q)ˣ, progressionMean q K v r *
            ∑ k ∈ Finset.Icc 1 K, v k * s r k (M + i)| +
        |∑ i ∈ Finset.Icc 1 j,
          ∑ r : (ZMod q)ˣ, ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            v k * v k' * (s r k (M + i) * s r k' (M + i) -
              lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r))| := abs_add_le _ _
    _ ≤ (q : ℝ) * M₁ * W₁ + ((q.totient : ℝ) * (q : ℝ) / 2) * W₁ ^ 2 :=
        add_le_add hcross_bound hquad_bound

/-- **`ε`-Independent Infinite-Horizon Tail Bound under `EvenLaneBalanced` (`q ≥ 2`)**:
combining `∑_r μ_{0, r}^2 = 1` with pairwise sawtooth Abel summation yields an explicit
`ε`-independent bound on `progressionEnergy q K v - progressionEnergyFin q K v M` for ALL `M : ℕ`
and all `q ≥ 2`. -/
theorem progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 2 ≤ q) (hcop : CoprimeSupported q K v)
    (hdrift : RealZeroNetDrift K v) (hbal : EvenLaneBalanced q K v) (M : ℕ) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      (1 + progressionPeriodicVariance q K v) / ((M : ℝ) + 1) +
        ((q : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          ((q.totient : ℝ) * (q : ℝ) / 2) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  have hmain := progressionEnergy_sub_fin_le_periodic_tail hcop hdrift M
  rw [sum_sq_progressionMean_eq_one_of_two_le_of_evenLaneBalanced hq hcop hbal,
    sum_abs_progressionMean_eq_one_of_two_le_of_evenLaneBalanced hq hcop hbal, mul_one] at hmain
  exact hmain

/-- Closed-form norm-only specialization of `progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced`
for all `q ≥ 2`. -/
theorem progressionEnergy_sub_fin_le_norm_of_two_le_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 2 ≤ q) (hcop : CoprimeSupported q K v)
    (hdrift : RealZeroNetDrift K v) (hbal : EvenLaneBalanced q K v) (M : ℕ) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      (1 + ((q.totient : ℝ) / 4) * (∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2) / ((M : ℝ) + 1) +
        ((q : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          ((q.totient : ℝ) * (q : ℝ) / 2) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  refine (progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced hq hcop hdrift hbal M).trans ?_
  have hvar := progressionPeriodicVariance_le (q := q) K v
  have hMpos : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  gcongr

/-- Unconditional `ε`-independent infinite-horizon tail bound at `q = 2` (where `EvenLaneBalanced`
holds automatically for every profile). -/
theorem progressionEnergy_modTwo_sub_fin_le {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported 2 K v) (hdrift : RealZeroNetDrift K v) (M : ℕ) :
    progressionEnergy 2 K v - progressionEnergyFin 2 K v M ≤
      (1 + progressionPeriodicVariance 2 K v) / ((M : ℝ) + 1) +
        (2 * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  have hbal : EvenLaneBalanced 2 K v := fun a => by
    rw [show (-a : (ZMod 2)ˣ) = a from Subsingleton.elim (-a) a]
  have hmain := progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced
    (q := 2) le_rfl hcop hdrift hbal M
  have htot : (Nat.totient 2 : ℝ) * (2 : ℝ) / 2 = 1 := by norm_num
  rw [Nat.cast_ofNat, htot, one_mul] at hmain
  exact hmain

/-- **`ε`-Independent Infinite-Horizon Tail Bound under `EvenLaneBalanced` (`q ≥ 3`)**:
combining `∑_r μ_{0, r}^2 = 1` with pairwise sawtooth Abel summation yields an explicit
`ε`-independent bound on `progressionEnergy q K v - progressionEnergyFin q K v M` for ALL `M : ℕ`. -/
theorem progressionEnergy_sub_fin_le_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 3 ≤ q) (hcop : CoprimeSupported q K v)
    (hdrift : RealZeroNetDrift K v) (hbal : EvenLaneBalanced q K v) (M : ℕ) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      (1 + progressionPeriodicVariance q K v) / ((M : ℝ) + 1) +
        ((q : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          ((q.totient : ℝ) * (q : ℝ) / 2) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) :=
  progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced (by omega) hcop hdrift hbal M

/-- Closed-form norm-only specialization of `progressionEnergy_sub_fin_le_of_evenLaneBalanced`
eliminating period-sum evaluation via `progressionPeriodicVariance_le`. -/
theorem progressionEnergy_sub_fin_le_norm_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 3 ≤ q) (hcop : CoprimeSupported q K v)
    (hdrift : RealZeroNetDrift K v) (hbal : EvenLaneBalanced q K v) (M : ℕ) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      (1 + ((q.totient : ℝ) / 4) * (∑ k ∈ Finset.Icc 1 K, |v k|) ^ 2) / ((M : ℝ) + 1) +
        ((q : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          ((q.totient : ℝ) * (q : ℝ) / 2) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) :=
  progressionEnergy_sub_fin_le_norm_of_two_le_of_evenLaneBalanced (by omega) hcop hdrift hbal M

/-- **`ε`-Independent Infinite-Horizon Tail Bound at `q = 1` under Double-Zero-Mode**:
when `RealZeroNetDrift K v` and `RealZeroDCOffset K v` both hold, `progressionMean 1 K v = 0`,
eliminating both the `1 / (M + 1)` DC drift and the linear sawtooth cross term. -/
theorem progressionEnergy_modOne_sub_fin_le_of_doubleZeroMode {K : ℕ} {v : ℕ → ℝ}
    (hdrift : RealZeroNetDrift K v) (hdc : RealZeroDCOffset K v) (M : ℕ) :
    progressionEnergy 1 K v - progressionEnergyFin 1 K v M ≤
      progressionPeriodicVariance 1 K v / ((M : ℝ) + 1) +
        ((1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  have hcop : CoprimeSupported 1 K v :=
    fun k _ h => False.elim (h (Nat.coprime_one_right k))
  have hmean0 : ∀ r : (ZMod 1)ˣ, progressionMean 1 K v r = 0 :=
    fun r => (progressionMean_modOne_eq_zero_iff K v r).mpr hdc
  have hmain := progressionEnergy_sub_fin_le_periodic_tail hcop hdrift M
  simp only [hmean0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, abs_zero, Nat.cast_one, Nat.totient_one,
    mul_zero, zero_mul, one_mul] at hmain
  exact hmain

/-! #### Closed-Form Pairwise Sawtooth Covariance & Modulo-`q` Franel–Jordan Variance Identity -/

private lemma six_mul_sum_range_sq_cast (D : ℕ) :
    6 * (∑ u ∈ Finset.range D, (u : ℝ) ^ 2) =
      (D : ℝ) * ((D : ℝ) - 1) * (2 * (D : ℝ) - 1) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma sum_range_centered_sawtooth_sq {D : ℕ} (hD : 1 ≤ D) :
    ∑ u ∈ Finset.range D,
        ((u : ℝ) / (D : ℝ) - ((D : ℝ) - 1) / (2 * (D : ℝ))) ^ 2 =
      ((D : ℝ) ^ 2 - 1) / (12 * (D : ℝ)) := by
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have hrew : ∑ u ∈ Finset.range D,
        ((u : ℝ) / (D : ℝ) - ((D : ℝ) - 1) / (2 * (D : ℝ))) ^ 2 =
      (∑ u ∈ Finset.range D,
        (4 * (u : ℝ) ^ 2 - 4 * ((D : ℝ) - 1) * (u : ℝ) + ((D : ℝ) - 1) ^ 2)) /
        (4 * (D : ℝ) ^ 2) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp [hD_ne]
    ring
  have h6 : 6 * ∑ u ∈ Finset.range D,
        (4 * (u : ℝ) ^ 2 - 4 * ((D : ℝ) - 1) * (u : ℝ) + ((D : ℝ) - 1) ^ 2) =
      2 * (D : ℝ) * ((D : ℝ) ^ 2 - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1 := two_mul_sum_range_cast D
    have h2 := six_mul_sum_range_sq_cast D
    linear_combination 4 * h2 - 12 * ((D : ℝ) - 1) * h1
  have hS : ∑ u ∈ Finset.range D,
        (4 * (u : ℝ) ^ 2 - 4 * ((D : ℝ) - 1) * (u : ℝ) + ((D : ℝ) - 1) ^ 2) =
      (D : ℝ) * ((D : ℝ) ^ 2 - 1) / 3 := by
    linarith [h6]
  rw [hrew, hS]
  field_simp [hD_ne]
  ring

private lemma sum_range_subgrid_sawtooth {D a u : ℕ} (hD : 1 ≤ D) (ha : 1 ≤ a) :
    ∑ i ∈ Finset.range a,
        (((i * D + u : ℕ) : ℝ) / ((D * a : ℕ) : ℝ) -
          ((D * a - 1 : ℕ) : ℝ) / (2 * ((D * a : ℕ) : ℝ))) =
      (u : ℝ) / (D : ℝ) - ((D : ℝ) - 1) / (2 * (D : ℝ)) := by
  have hDa_pos : 1 ≤ D * a := Nat.mul_pos hD ha
  have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hDa_cast : ((D * a : ℕ) : ℝ) = (D : ℝ) * (a : ℝ) := by push_cast; rfl
  have hDa_sub : ((D * a - 1 : ℕ) : ℝ) = (D : ℝ) * (a : ℝ) - 1 := by
    rw [Nat.cast_sub hDa_pos, Nat.cast_one, hDa_cast]
  have hcongr : ∑ i ∈ Finset.range a,
        (((i * D + u : ℕ) : ℝ) / ((D * a : ℕ) : ℝ) -
          ((D * a - 1 : ℕ) : ℝ) / (2 * ((D * a : ℕ) : ℝ))) =
      (∑ i ∈ Finset.range a, ((i : ℝ) * (D : ℝ) + (u : ℝ))) / ((D : ℝ) * (a : ℝ)) -
        (a : ℝ) * (((D : ℝ) * (a : ℝ) - 1) / (2 * ((D : ℝ) * (a : ℝ)))) := by
    have hc : ∑ i ∈ Finset.range a,
          (((i * D + u : ℕ) : ℝ) / ((D * a : ℕ) : ℝ) -
            ((D * a - 1 : ℕ) : ℝ) / (2 * ((D * a : ℕ) : ℝ))) =
        ∑ i ∈ Finset.range a,
          (((i : ℝ) * (D : ℝ) + (u : ℝ)) / ((D : ℝ) * (a : ℝ)) -
            ((D : ℝ) * (a : ℝ) - 1) / (2 * ((D : ℝ) * (a : ℝ)))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hDa_cast, hDa_sub]
      push_cast
      rfl
    rw [hc, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  have h1 := two_mul_sum_range_cast a
  field_simp [hD_ne, ha_ne]
  linear_combination (D : ℝ) * h1

/-- Exact closed-form evaluation of the zero-shift (`c₁ = c₂ = q`) pairwise sawtooth covariance. -/
theorem lanePairCovariance_zero_shift_eq {q k k' : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    lanePairCovariance q k k' q q =
      (1 / 12 : ℝ) *
        (((Nat.gcd k k' : ℝ) ^ 2) / ((k : ℝ) * (k' : ℝ)) -
          1 / ((q : ℝ) ^ 2 * (k : ℝ) * (k' : ℝ))) := by
  let g : ℕ := Nat.gcd k k'
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k' hk
  let D : ℕ := q * g
  have hD_pos : 0 < D := Nat.mul_pos hq hg_pos
  let a : ℕ := k / g
  let b : ℕ := k' / g
  have hga : g * a = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k k')
  have hgb : g * b = k' := Nat.mul_div_cancel' (Nat.gcd_dvd_right k k')
  have ha_pos : 0 < a := Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_left k k')) hg_pos
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hk' (Nat.gcd_dvd_right k k')) hg_pos
  have hab_pos : 0 < a * b := Nat.mul_pos ha_pos hb_pos
  have hab_cop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have hlcm : Nat.lcm k k' = g * (a * b) := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * Nat.lcm k k' = k * k' := Nat.gcd_mul_lcm k k'
      _ = (g * a) * (g * b) := by rw [hga, hgb]
      _ = g * (g * (a * b)) := by ring
  have hP_eq : q * Nat.lcm k k' = (a * b) * D := by
    rw [hlcm]
    dsimp [D]
    ring
  have hqk : q * k = D * a := by
    rw [← hga]
    dsimp [D]
    ring
  have hqk' : q * k' = D * b := by
    rw [← hgb]
    dsimp [D]
    ring
  unfold lanePairCovariance
  rw [hP_eq]
  -- Step 1: Decompose n ∈ range ((a * b) * D) as m * D + u with m < a * b, u < D
  have hbij1 : (∑ n ∈ Finset.range ((a * b) * D),
        centeredLaneSawtooth q k q n * centeredLaneSawtooth q k' q n) =
      ∑ p ∈ (Finset.range (a * b)).sigma (fun _ => Finset.range D),
        centeredLaneSawtooth q k q (p.1 * D + p.2) *
          centeredLaneSawtooth q k' q (p.1 * D + p.2) := by
    refine Finset.sum_nbij' (fun n => ⟨n / D, n % D⟩) (fun p => p.1 * D + p.2) ?_ ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_range, Finset.mem_sigma] at hn ⊢
      exact ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt n hD_pos⟩
    · rintro ⟨m, u⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      have hm1 : (m + 1) * D ≤ (a * b) * D := Nat.mul_le_mul_right D hp.1
      have hdist : (m + 1) * D = m * D + D := Nat.succ_mul m D
      omega
    · intro n _
      exact Nat.div_add_mod' n D
    · rintro ⟨m, u⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      ext
      · dsimp
        rw [Nat.add_comm, Nat.add_mul_div_right u m hD_pos, Nat.div_eq_of_lt hp.2, zero_add]
      · dsimp
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
    · intro n _
      dsimp only
      rw [Nat.div_add_mod' n D]
  rw [hbij1, Finset.sum_sigma, Finset.sum_comm]
  -- Step 2: For fixed u < D, use CRT on m ∈ range (a * b) ↔ (i, j) ∈ range a × range b
  have hmod_sub : ∀ {s : ℕ} (hs : 0 < s) (m : ℕ) {u : ℕ} (hu : u < D),
      (m * D + u) % (D * s) = (m % s) * D + u := by
    intro s hs m u hu
    have hm_div : m = m % s + s * (m / s) := (Nat.mod_add_div m s).symm
    have hrew : m * D + u = ((m % s) * D + u) + (m / s) * (D * s) := by
      conv_lhs => rw [hm_div]
      ring
    have hlt : (m % s) * D + u < D * s := by
      have hms : (m % s + 1) * D ≤ s * D := Nat.mul_le_mul_right D (Nat.mod_lt m hs)
      have hdist : (m % s + 1) * D = (m % s) * D + D := Nat.succ_mul _ D
      have hcomm : s * D = D * s := Nat.mul_comm s D
      omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  have : NeZero a := ⟨ha_pos.ne'⟩
  have : NeZero b := ⟨hb_pos.ne'⟩
  have : NeZero (a * b) := ⟨hab_pos.ne'⟩
  let e := ZMod.chineseRemainder hab_cop
  have hinner : ∀ u ∈ Finset.range D,
      (∑ m ∈ Finset.range (a * b),
        centeredLaneSawtooth q k q (m * D + u) *
          centeredLaneSawtooth q k' q (m * D + u)) =
      ((u : ℝ) / (D : ℝ) - ((D : ℝ) - 1) / (2 * (D : ℝ))) ^ 2 := by
    intro u hu_mem
    have hu : u < D := Finset.mem_range.mp hu_mem
    let fa : ℕ → ℝ := fun i =>
      (((i * D + u : ℕ) : ℝ) / ((D * a : ℕ) : ℝ) -
        ((D * a - 1 : ℕ) : ℝ) / (2 * ((D * a : ℕ) : ℝ)))
    let fb : ℕ → ℝ := fun j =>
      (((j * D + u : ℕ) : ℝ) / ((D * b : ℕ) : ℝ) -
        ((D * b - 1 : ℕ) : ℝ) / (2 * ((D * b : ℕ) : ℝ)))
    have hcongr_m : ∀ m : ℕ,
        centeredLaneSawtooth q k q (m * D + u) *
          centeredLaneSawtooth q k' q (m * D + u) =
        fa (m % a) * fb (m % b) := by
      intro m
      unfold centeredLaneSawtooth
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      rw [hqk, hqk', hmod_sub ha_pos m hu, hmod_sub hb_pos m hu]
    simp_rw [hcongr_m]
    have hcrt : (∑ m ∈ Finset.range (a * b), fa (m % a) * fb (m % b)) =
        ∑ p ∈ (Finset.range a).sigma (fun _ => Finset.range b), fa p.1 * fb p.2 := by
      refine Finset.sum_nbij'
        (fun m => ⟨m % a, m % b⟩)
        (fun p => (e.symm ((p.1 : ZMod a), (p.2 : ZMod b))).val) ?_ ?_ ?_ ?_ ?_
      · intro m _
        simp only [Finset.mem_sigma, Finset.mem_range]
        exact ⟨Nat.mod_lt m ha_pos, Nat.mod_lt m hb_pos⟩
      · rintro ⟨i, j⟩ _
        exact Finset.mem_range.mpr (@ZMod.val_lt (a * b) ⟨hab_pos.ne'⟩ _)
      · intro m hm
        have hm_lt : m < a * b := Finset.mem_range.mp hm
        have he_m : e (m : ZMod (a * b)) = (((m % a : ℕ) : ZMod a), ((m % b : ℕ) : ZMod b)) := by
          have h1 : (e (m : ZMod (a * b))).1 = ((m % a : ℕ) : ZMod a) := by
            rw [ZMod.natCast_mod]; exact map_natCast (RingHom.fst (ZMod a) (ZMod b) |>.comp e.toRingHom) m
          have h2 : (e (m : ZMod (a * b))).2 = ((m % b : ℕ) : ZMod b) := by
            rw [ZMod.natCast_mod]; exact map_natCast (RingHom.snd (ZMod a) (ZMod b) |>.comp e.toRingHom) m
          exact Prod.ext h1 h2
        dsimp only
        rw [← he_m, e.symm_apply_apply, ZMod.val_natCast_of_lt hm_lt]
      · rintro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        let x : ZMod (a * b) := e.symm ((i : ZMod a), (j : ZMod b))
        have hx1 : (x.val : ZMod a) = (i : ZMod a) := by
          have hfst : (e (x.val : ZMod (a * b))).1 = (x.val : ZMod a) :=
            map_natCast (RingHom.fst (ZMod a) (ZMod b) |>.comp e.toRingHom) x.val
          rw [← hfst, @ZMod.natCast_zmod_val (a * b) ⟨hab_pos.ne'⟩ x, e.apply_symm_apply]
        have hx2 : (x.val : ZMod b) = (j : ZMod b) := by
          have hsnd : (e (x.val : ZMod (a * b))).2 = (x.val : ZMod b) :=
            map_natCast (RingHom.snd (ZMod a) (ZMod b) |>.comp e.toRingHom) x.val
          rw [← hsnd, @ZMod.natCast_zmod_val (a * b) ⟨hab_pos.ne'⟩ x, e.apply_symm_apply]
        have hmod_a : x.val % a = i := by
          calc x.val % a = ((x.val % a : ℕ) : ZMod a).val :=
                (ZMod.val_natCast_of_lt (Nat.mod_lt x.val ha_pos)).symm
            _ = (x.val : ZMod a).val := by rw [ZMod.natCast_mod]
            _ = (i : ZMod a).val := congrArg ZMod.val hx1
            _ = i := ZMod.val_natCast_of_lt hp.1
        have hmod_b : x.val % b = j := by
          calc x.val % b = ((x.val % b : ℕ) : ZMod b).val :=
                (ZMod.val_natCast_of_lt (Nat.mod_lt x.val hb_pos)).symm
            _ = (x.val : ZMod b).val := by rw [ZMod.natCast_mod]
            _ = (j : ZMod b).val := congrArg ZMod.val hx2
            _ = j := ZMod.val_natCast_of_lt hp.2
        exact Sigma.ext hmod_a (heq_of_eq hmod_b)
      · intro _ _
        rfl
    rw [hcrt, Finset.sum_sigma]
    have hfact : (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, fa i * fb j) =
        (∑ i ∈ Finset.range a, fa i) * (∑ j ∈ Finset.range b, fb j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hfact, sum_range_subgrid_sawtooth hD_pos ha_pos,
      sum_range_subgrid_sawtooth hD_pos hb_pos, sq]
  rw [Finset.sum_congr rfl hinner, sum_range_centered_sawtooth_sq hD_pos]
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hk'_ne : (k' : ℝ) ≠ 0 := by exact_mod_cast (show k' ≠ 0 by omega)
  have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hD_cast : (D : ℝ) = (q : ℝ) * (g : ℝ) := by dsimp [D]; push_cast; rfl
  have hga_cast : (g : ℝ) * (a : ℝ) = (k : ℝ) := by exact_mod_cast hga
  have hgb_cast : (g : ℝ) * (b : ℝ) = (k' : ℝ) := by exact_mod_cast hgb
  have habD_cast : (((a * b) * D : ℕ) : ℝ) = (a : ℝ) * (b : ℝ) * ((q : ℝ) * (g : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_mul, hD_cast]
  rw [habD_cast, hD_cast]
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast ha_pos.ne'
  have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb_pos.ne'
  rw [← hga_cast, ← hgb_cast]
  field_simp [hq_ne, hg_ne, ha_ne, hb_ne]
  ring

/-- **Exact Residue-Class-Independent Pairwise Sawtooth Covariance (`lanePairCovariance_laneRep_eq`)**:
for any `1 ≤ q`, `1 ≤ k`, `1 ≤ k'` with `Nat.Coprime k q` and `Nat.Coprime k' q`, and ANY unit
residue class `r : (ZMod q)ˣ`, simultaneous CRT shift elimination reduces `lanePairCovariance` at
`(laneRep q k r, laneRep q k' r)` to `(1 / 12) * (gcd(k, k')^2 / (k * k') - 1 / (q^2 * k * k'))`,
completely independently of `r`. -/
theorem lanePairCovariance_laneRep_eq {q k k' : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hkq : Nat.Coprime k q) (hk'q : Nat.Coprime k' q) (r : (ZMod q)ˣ) :
    lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r) =
      (1 / 12 : ℝ) *
        (((Nat.gcd k k' : ℝ) ^ 2) / ((k : ℝ) * (k' : ℝ)) -
          1 / ((q : ℝ) ^ 2 * (k : ℝ) * (k' : ℝ))) := by
  let c₁ : ℕ := laneRep q k r
  let c₂ : ℕ := laneRep q k' r
  let s₁ : ℕ := k * (q - c₁)
  let s₂ : ℕ := k' * (q - c₂)
  let A : ℕ := q * k
  let B : ℕ := q * k'
  let g : ℕ := Nat.gcd k k'
  have hc₁_le : c₁ ≤ q := laneRep_le hq r
  have hc₂_le : c₂ ≤ q := laneRep_le hq r
  have hA_pos : 0 < A := Nat.mul_pos hq hk
  have hB_pos : 0 < B := Nat.mul_pos hq hk'
  have hAB_pos : 0 < A * B := Nat.mul_pos hA_pos hB_pos
  -- Show gcd(A, B) = q * g divides s₂ - s₁ in ℤ
  have hq_dvd_kc : (q : ℤ) ∣ ((k * c₁ : ℕ) : ℤ) - ((k' * c₂ : ℕ) : ℤ) := by
    have hzmod : (((k' * c₂ : ℕ) : ℤ) : ZMod q) = (((k * c₁ : ℕ) : ℤ) : ZMod q) := by
      rw [Int.cast_natCast, Int.cast_natCast]
      dsimp [c₁, c₂]
      rw [mul_laneRep_zmod_eq hq hk'q r, mul_laneRep_zmod_eq hq hkq r]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ q).mp hzmod
  have hq_dvd : (q : ℤ) ∣ (s₂ : ℤ) - (s₁ : ℤ) := by
    obtain ⟨m, hm⟩ := hq_dvd_kc
    have hqc₁ : ((q - c₁ : ℕ) : ℤ) = (q : ℤ) - (c₁ : ℤ) := by omega
    have hqc₂ : ((q - c₂ : ℕ) : ℤ) = (q : ℤ) - (c₂ : ℤ) := by omega
    have hs₁_cast : (s₁ : ℤ) = (k : ℤ) * ((q : ℤ) - (c₁ : ℤ)) := by
      change ((k * (q - c₁) : ℕ) : ℤ) = _
      rw [Nat.cast_mul, hqc₁]
    have hs₂_cast : (s₂ : ℤ) = (k' : ℤ) * ((q : ℤ) - (c₂ : ℤ)) := by
      change ((k' * (q - c₂) : ℕ) : ℤ) = _
      rw [Nat.cast_mul, hqc₂]
    have hkc₁ : ((k * c₁ : ℕ) : ℤ) = (k : ℤ) * (c₁ : ℤ) := Nat.cast_mul k c₁
    have hkc₂ : ((k' * c₂ : ℕ) : ℤ) = (k' : ℤ) * (c₂ : ℤ) := Nat.cast_mul k' c₂
    refine ⟨(k' : ℤ) - (k : ℤ) + m, ?_⟩
    rw [hs₁_cast, hs₂_cast]
    rw [hkc₁, hkc₂] at hm
    linear_combination hm
  have hg_dvd : (g : ℤ) ∣ (s₂ : ℤ) - (s₁ : ℤ) := by
    have hd1 : g ∣ s₁ := dvd_mul_of_dvd_left (Nat.gcd_dvd_left k k') _
    have hd2 : g ∣ s₂ := dvd_mul_of_dvd_left (Nat.gcd_dvd_right k k') _
    exact dvd_sub (Int.ofNat_dvd.mpr hd2) (Int.ofNat_dvd.mpr hd1)
  have hqg_cop : IsCoprime (q : ℤ) (g : ℤ) :=
    (hkq.coprime_dvd_left (Nat.gcd_dvd_left k k')).symm.isCoprime
  have hD_dvd : (Nat.gcd A B : ℤ) ∣ (s₂ : ℤ) - (s₁ : ℤ) := by
    have hgcd_AB : Nat.gcd A B = q * g := Nat.gcd_mul_left q k k'
    rw [hgcd_AB, Nat.cast_mul]
    exact hqg_cop.mul_dvd hq_dvd hg_dvd
  obtain ⟨t, ht⟩ := hD_dvd
  let X : ℤ := -(s₁ : ℤ) - (A : ℤ) * (Nat.gcdA A B * t)
  have hbezout := Nat.gcd_eq_gcd_ab A B
  have hA_dvd_X : (A : ℤ) ∣ X + (s₁ : ℤ) :=
    ⟨-(Nat.gcdA A B * t), by dsimp [X]; ring⟩
  have hB_dvd_X : (B : ℤ) ∣ X + (s₂ : ℤ) := by
    refine ⟨Nat.gcdB A B * t, ?_⟩
    have hexp : X + (s₂ : ℤ) = (X + (s₁ : ℤ)) + ((s₂ : ℤ) - (s₁ : ℤ)) := by ring
    rw [hexp, ht, hbezout]
    dsimp [X]
    ring
  let M : ℕ := A * B
  have hM_ne : ((M : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hAB_pos.ne'
  let n₀ : ℕ := (X % (M : ℤ)).toNat
  have hn₀_cast : (n₀ : ℤ) = X % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg X hM_ne)
  have hn₀_ediv : (n₀ : ℤ) = X - (M : ℤ) * (X / (M : ℤ)) := by
    rw [hn₀_cast, Int.emod_def]
  have hns₁_mod : (n₀ + s₁) % A = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_add, hn₀_ediv]
    obtain ⟨y, hy⟩ := hA_dvd_X
    refine ⟨y - (B : ℤ) * (X / (M : ℤ)), ?_⟩
    dsimp [M]
    linear_combination hy
  have hns₂_mod : (n₀ + s₂) % B = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    apply Int.ofNat_dvd.mp
    rw [Nat.cast_add, hn₀_ediv]
    obtain ⟨y, hy⟩ := hB_dvd_X
    refine ⟨y - (A : ℤ) * (X / (M : ℤ)), ?_⟩
    dsimp [M]
    linear_combination hy
  have hshift1 : ∀ n : ℕ,
      centeredLaneSawtooth q k c₁ (n₀ + n) = centeredLaneSawtooth q k q n := by
    intro n
    unfold centeredLaneSawtooth
    have hm : (n₀ + n + k * (q - c₁)) % (q * k) = (n + k * (q - q)) % (q * k) := by
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      change (n₀ + n + s₁) % A = n % A
      rw [show n₀ + n + s₁ = n + (n₀ + s₁) by omega, Nat.add_mod, hns₁_mod, add_zero, Nat.mod_mod]
    rw [hm]
  have hshift2 : ∀ n : ℕ,
      centeredLaneSawtooth q k' c₂ (n₀ + n) = centeredLaneSawtooth q k' q n := by
    intro n
    unfold centeredLaneSawtooth
    have hm : (n₀ + n + k' * (q - c₂)) % (q * k') = (n + k' * (q - q)) % (q * k') := by
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      change (n₀ + n + s₂) % B = n % B
      rw [show n₀ + n + s₂ = n + (n₀ + s₂) by omega, Nat.add_mod, hns₂_mod, add_zero, Nat.mod_mod]
    rw [hm]
  have heq_zero_shift : lanePairCovariance q k k' c₁ c₂ = lanePairCovariance q k k' q q := by
    unfold lanePairCovariance
    congr 1
    rw [← sum_range_periodic_shift
      (g := fun n => centeredLaneSawtooth q k c₁ n * centeredLaneSawtooth q k' c₂ n)
      (centeredLaneSawtooth_mul_periodic q k k' c₁ c₂) n₀]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hshift1 n, hshift2 n]
  rw [heq_zero_shift]
  exact lanePairCovariance_zero_shift_eq hq hk hk'

/-- Jordan's second totient function `J₂(d) = ∑_{m | d} μ(m) * (d / m)^2` (real-valued). -/
def jordanTotientTwo (d : ℕ) : ℝ :=
  ∑ m ∈ d.divisors, ((ArithmeticFunction.moebius m : ℤ) : ℝ) * ((d / m : ℕ) : ℝ) ^ 2

private lemma sum_moebius_divisors_real_sec10 (n : ℕ) :
    ∑ d ∈ n.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℝ) =
      if n = 1 then 1 else 0 := by
  have hmoeb_int : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) =
      if n = 1 then 1 else 0 := by
    have hmul := congrArg (fun f : ArithmeticFunction ℤ => f n)
      ArithmeticFunction.moebius_mul_coe_zeta
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] using hmul
  rw [← Int.cast_sum, hmoeb_int]
  split_ifs <;> simp

/-- Classical Jordan divisor-sum identity `∑_{d | n} J₂(d) = n^2` for `1 ≤ n`. -/
theorem sum_jordanTotientTwo_divisors {n : ℕ} (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, jordanTotientTwo d = (n : ℝ) ^ 2 := by
  let sqAF : ArithmeticFunction ℝ := ⟨fun k => if k = 0 then 0 else (k : ℝ) ^ 2, rfl⟩
  let j2AF : ArithmeticFunction ℝ :=
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) * sqAF
  have hj2_eq : ∀ d : ℕ, j2AF d = jordanTotientTwo d := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp [jordanTotientTwo]
    · change ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) * sqAF) d = jordanTotientTwo d
      rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (fun m q =>
          ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) m) * sqAF q)]
      unfold jordanTotientTwo
      refine Finset.sum_congr rfl fun m hm => ?_
      have hdvd : m ∣ d := Nat.dvd_of_mem_divisors hm
      have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
      have hq_ne : d / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) hm_pos).ne'
      simp [sqAF, hq_ne]
  have hconv : (j2AF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n = sqAF n := by
    have hassoc : j2AF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = sqAF := by
      dsimp [j2AF]
      rw [mul_comm (ArithmeticFunction.moebius : ArithmeticFunction ℝ) sqAF, mul_assoc]
      have hmz : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 := by
        ext k
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simp
        · rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply]
          simpa using sum_moebius_divisors_real_sec10 k
      rw [hmz, mul_one]
    rw [hassoc]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hconv
  simp only [hj2_eq, sqAF, ArithmeticFunction.coe_mk, (show n ≠ 0 by omega), ↓reduceIte] at hconv
  exact hconv

private lemma jordanTotientTwo_eq_card_coprime_pairs {d : ℕ} (hd : 1 ≤ d) :
    jordanTotientTwo d =
      ((((Finset.Icc 1 d).sigma (fun _ => Finset.Icc 1 d)).filter
        (fun p => Nat.gcd (Nat.gcd p.1 p.2) d = 1)).card : ℝ) := by
  classical
  let S := (Finset.Icc 1 d).sigma (fun _ => Finset.Icc 1 d)
  have hcard : (((S.filter (fun p => Nat.gcd (Nat.gcd p.1 p.2) d = 1)).card : ℕ) : ℝ) =
      ∑ p ∈ S, if Nat.gcd (Nat.gcd p.1 p.2) d = 1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hcard]
  have hmoeb : ∀ p ∈ S,
      (if Nat.gcd (Nat.gcd p.1 p.2) d = 1 then (1 : ℝ) else 0) =
        ∑ m ∈ d.divisors,
          if m ∣ p.1 ∧ m ∣ p.2 then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0 := by
    intro p _
    let g := Nat.gcd (Nat.gcd p.1 p.2) d
    rw [← sum_moebius_divisors_real_sec10 g]
    have hsub : g.divisors = d.divisors.filter (fun m => m ∣ p.1 ∧ m ∣ p.2) := by
      ext m
      simp only [Nat.mem_divisors, Finset.mem_filter, g, Nat.dvd_gcd_iff]
      have hd0 : d ≠ 0 := by omega
      have hg0 : Nat.gcd (Nat.gcd p.1 p.2) d ≠ 0 :=
        (Nat.gcd_pos_of_pos_right _ hd).ne'
      tauto
    rw [hsub, Finset.sum_filter]
  rw [Finset.sum_congr rfl hmoeb, Finset.sum_comm]
  unfold jordanTotientTwo
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_pos : 1 ≤ m := Nat.pos_of_mem_divisors hm
  have hdiv_card : (((Finset.Icc 1 d).filter (fun x => m ∣ x)).card : ℝ) =
      ((d / m : ℕ) : ℝ) := by
    have hfilt : (Finset.Icc 1 d).filter (fun x => m ∣ x) =
        (Finset.Icc 1 d).filter (fun x : ℕ => (x : ZMod m) = (m : ZMod m)) := by
      refine Finset.filter_congr fun x _ => ?_
      rw [ZMod.natCast_self, ZMod.natCast_eq_zero_iff]
    rw [hfilt, card_Icc_filter_zmod_eq_div hm_pos hm_pos le_rfl d, Nat.sub_self, Nat.add_zero]
  have hprod : (∑ p ∈ S,
        if m ∣ p.1 ∧ m ∣ p.2 then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) =
      ((ArithmeticFunction.moebius m : ℤ) : ℝ) *
        (((Finset.Icc 1 d).filter (fun x => m ∣ x)).card : ℝ) ^ 2 := by
    dsimp [S]
    rw [Finset.sum_sigma]
    have hrow : ∀ x : ℕ,
        (∑ y ∈ Finset.Icc 1 d,
          if m ∣ x ∧ m ∣ y then ((ArithmeticFunction.moebius m : ℤ) : ℝ) else 0) =
        (if m ∣ x then 1 else 0) *
          (((ArithmeticFunction.moebius m : ℤ) : ℝ) *
            (((Finset.Icc 1 d).filter (fun y => m ∣ y)).card : ℝ)) := by
      intro x
      by_cases hmx : m ∣ x
      · simp only [hmx, true_and, ↓reduceIte, one_mul, Finset.sum_ite,
          Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · simp [hmx]
    simp_rw [hrow]
    rw [← Finset.sum_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  rw [hprod, hdiv_card]

/-- Nonnegativity `0 ≤ jordanTotientTwo d` for all `d : ℕ`. -/
theorem jordanTotientTwo_nonneg (d : ℕ) : 0 ≤ jordanTotientTwo d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [jordanTotientTwo]
  · rw [jordanTotientTwo_eq_card_coprime_pairs hd]
    exact Nat.cast_nonneg _

/-- Upper bound `jordanTotientTwo d ≤ (d : ℝ) ^ 2` for all `d : ℕ`. -/
theorem jordanTotientTwo_le_sq (d : ℕ) : jordanTotientTwo d ≤ (d : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [jordanTotientTwo]
  · rw [jordanTotientTwo_eq_card_coprime_pairs hd]
    have hle : (((Finset.Icc 1 d).sigma (fun _ => Finset.Icc 1 d)).filter
        (fun p => Nat.gcd (Nat.gcd p.1 p.2) d = 1)).card ≤ d * d := by
      calc _ ≤ ((Finset.Icc 1 d).sigma (fun _ => Finset.Icc 1 d)).card :=
            Finset.card_filter_le _ _
        _ = d * d := by simp [Finset.card_sigma]
    calc ((((Finset.Icc 1 d).sigma (fun _ => Finset.Icc 1 d)).filter
            (fun p => Nat.gcd (Nat.gcd p.1 p.2) d = 1)).card : ℝ)
        ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (d : ℝ) ^ 2 := by push_cast; ring

/-- Under `CoprimeSupported q K v`, every Farey coordinate `fareyCoord K v d` with
`¬ Nat.Coprime d q` vanishes identically. -/
theorem fareyCoord_eq_zero_of_not_coprime {q K d : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hnd : ¬ Nat.Coprime d q) :
    fareyCoord K v d = 0 := by
  unfold fareyCoord
  split_ifs with hd0
  · rfl
  · refine Finset.sum_eq_zero fun m hm => ?_
    obtain ⟨hm1, hmK⟩ := Finset.mem_Icc.mp hm
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    have hdm_mem : d * m ∈ Finset.Icc 1 K := by
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos hm1, ?_⟩
      calc d * m ≤ d * (K / d) := Nat.mul_le_mul_left d hmK
        _ ≤ K := Nat.mul_div_le K d
    have hndm : ¬ Nat.Coprime (d * m) q :=
      fun hc => hnd (Nat.Coprime.coprime_dvd_left (dvd_mul_right d m) hc)
    rw [hcop (d * m) hdm_mem hndm, zero_div]

/-- **Exact Modulo-`q` Franel–Jordan Periodic Variance Identity (`ℂ`-Free)**:
under `CoprimeSupported q K v` and `RealZeroNetDrift K v`, both the `-1 / (12 * q^2 * k * k')`
discrete remainder shift and the `d = 1` Farey mode cancel identically, collapsing
`progressionPeriodicVariance q K v` to `(φ(q) / 12) * ∑_{d=2}^K (J₂(d) / d^2) * (fareyCoord K v d)^2`. -/
theorem progressionPeriodicVariance_eq_franel_jordan {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) :
    progressionPeriodicVariance q K v =
      ((q.totient : ℝ) / 12) *
        ∑ d ∈ Finset.Icc 2 K,
          (jordanTotientTwo d / (d : ℝ) ^ 2) * (fareyCoord K v d) ^ 2 := by
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  unfold progressionPeriodicVariance
  -- Step 1: Replace each coprime pair covariance by its r-independent closed form
  have hr_indep : ∀ r : (ZMod q)ˣ,
      (∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
        v k * v k' * lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r)) =
      (1 / 12 : ℝ) *
        ((∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            v k * v k' * (((Nat.gcd k k' : ℝ) ^ 2) / ((k : ℝ) * (k' : ℝ)))) -
          (1 / (q : ℝ) ^ 2) *
            ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
              (v k / (k : ℝ)) * (v k' / (k' : ℝ))) := by
    intro r
    have hterm : ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          v k * v k' * lanePairCovariance q k k' (laneRep q k r) (laneRep q k' r) =
        ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          ((1 / 12 : ℝ) * (v k * v k' * (((Nat.gcd k k' : ℝ) ^ 2) / ((k : ℝ) * (k' : ℝ)))) -
            (1 / 12 : ℝ) * ((1 / (q : ℝ) ^ 2) * ((v k / (k : ℝ)) * (v k' / (k' : ℝ))))) := by
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun k' hk' => ?_
      by_cases hkq : Nat.Coprime k q
      · by_cases hk'q : Nat.Coprime k' q
        · rw [lanePairCovariance_laneRep_eq hq (Finset.mem_Icc.mp hk).1
            (Finset.mem_Icc.mp hk').1 hkq hk'q r]
          ring
        · rw [hcop k' hk' hk'q]
          ring
      · rw [hcop k hk hkq]
        ring
    rw [hterm]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  simp_rw [hr_indep]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  -- Step 2: Kill the -1 / q^2 discrete correction via RealZeroNetDrift
  have hdrift_sq : ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
      (v k / (k : ℝ)) * (v k' / (k' : ℝ)) = 0 := by
    have hfact : (∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          (v k / (k : ℝ)) * (v k' / (k' : ℝ))) =
        (∑ k ∈ Finset.Icc 1 K, v k / (k : ℝ)) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    rw [hfact, hdrift, zero_pow (by decide)]
  rw [hdrift_sq, mul_zero, sub_zero]
  -- Step 3: Expand gcd(k, k')^2 = ∑_{d | gcd(k, k')} J₂(d) and swap to Farey coordinates
  have hgcd_farey : ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
        v k * v k' * (((Nat.gcd k k' : ℝ) ^ 2) / ((k : ℝ) * (k' : ℝ))) =
      ∑ d ∈ Finset.Icc 1 K,
        (jordanTotientTwo d / (d : ℝ) ^ 2) * (fareyCoord K v d) ^ 2 := by
    have hexp : ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          v k * v k' * (((Nat.gcd k k' : ℝ) ^ 2) / ((k : ℝ) * (k' : ℝ))) =
        ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          ∑ d ∈ Finset.Icc 1 K,
            if d ∣ k ∧ d ∣ k' then
              jordanTotientTwo d * ((v k / (k : ℝ)) * (v k' / (k' : ℝ)))
            else 0 := by
      refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun k' hk' => ?_
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      have hg1 : 1 ≤ Nat.gcd k k' := Nat.gcd_pos_of_pos_left k' hk1
      rw [← sum_jordanTotientTwo_divisors hg1]
      have hdiv_eq : (Nat.gcd k k').divisors =
          (Finset.Icc 1 K).filter (fun d => d ∣ k ∧ d ∣ k') := by
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hdk, hdk'⟩, _⟩
          exact ⟨⟨Nat.pos_of_dvd_of_pos hdk hk1, (Nat.le_of_dvd hk1 hdk).trans hkK⟩, hdk, hdk'⟩
        · rintro ⟨⟨hd1, _⟩, hdk, hdk'⟩
          exact ⟨⟨hdk, hdk'⟩, by omega⟩
      rw [hdiv_eq, Finset.sum_filter]
      have hmul : v k * v k' *
            ((∑ x ∈ Finset.Icc 1 K, if x ∣ k ∧ x ∣ k' then jordanTotientTwo x else 0) /
              ((k : ℝ) * (k' : ℝ))) =
          (∑ x ∈ Finset.Icc 1 K, if x ∣ k ∧ x ∣ k' then jordanTotientTwo x else 0) *
            ((v k / (k : ℝ)) * (v k' / (k' : ℝ))) := by ring
      rw [hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
    rw [hexp]
    have hswap : (∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          ∑ d ∈ Finset.Icc 1 K,
            if d ∣ k ∧ d ∣ k' then
              jordanTotientTwo d * ((v k / (k : ℝ)) * (v k' / (k' : ℝ)))
            else 0) =
        ∑ d ∈ Finset.Icc 1 K,
          ∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
            if d ∣ k ∧ d ∣ k' then
              jordanTotientTwo d * ((v k / (k : ℝ)) * (v k' / (k' : ℝ)))
            else 0 := by
      conv_lhs =>
        arg 2
        ext k
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hsub_sum : (∑ k ∈ Finset.Icc 1 K, if d ∣ k then v k / (k : ℝ) else 0) =
        fareyCoord K v d / (d : ℝ) := by
      rw [← Finset.sum_filter]
      unfold fareyCoord
      rw [ite_eq_right (show d ≠ 0 by omega), Finset.sum_div]
      refine Finset.sum_nbij' (fun k => k / d) (fun m => d * m) ?_ ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hk.1.1 hk.2) hd1, Nat.div_le_div_right hk.1.2⟩
      · intro m hm
        simp only [Finset.mem_Icc, Finset.mem_filter] at hm ⊢
        refine ⟨⟨Nat.mul_pos hd1 hm.1, ?_⟩, dvd_mul_right d m⟩
        calc d * m ≤ d * (K / d) := Nat.mul_le_mul_left d hm.2
          _ ≤ K := Nat.mul_div_le K d
      · intro k hk
        exact Nat.mul_div_cancel' (Finset.mem_filter.mp hk).2
      · intro m _
        exact Nat.mul_div_cancel_left m hd1
      · intro k hk
        have hdvd : d ∣ k := (Finset.mem_filter.mp hk).2
        have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
        conv_lhs => rw [← hmul]
        push_cast
        ring
    have hfact_d : (∑ k ∈ Finset.Icc 1 K, ∑ k' ∈ Finset.Icc 1 K,
          if d ∣ k ∧ d ∣ k' then
            jordanTotientTwo d * ((v k / (k : ℝ)) * (v k' / (k' : ℝ)))
          else 0) =
        jordanTotientTwo d *
          (∑ k ∈ Finset.Icc 1 K, if d ∣ k then v k / (k : ℝ) else 0) ^ 2 := by
      have h1 : ∀ k : ℕ,
          (∑ k' ∈ Finset.Icc 1 K,
            if d ∣ k ∧ d ∣ k' then
              jordanTotientTwo d * ((v k / (k : ℝ)) * (v k' / (k' : ℝ)))
            else 0) =
          jordanTotientTwo d *
            ((if d ∣ k then v k / (k : ℝ) else 0) *
              ∑ k' ∈ Finset.Icc 1 K, if d ∣ k' then v k' / (k' : ℝ) else 0) := by
        intro k
        by_cases hdk : d ∣ k
        · simp only [hdk, true_and, ↓reduceIte]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ => by split_ifs <;> ring
        · simp [hdk]
      simp_rw [h1]
      rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hfact_d, hsub_sum]
    field_simp [hd_ne]
  rw [hgcd_farey]
  -- Step 4: Drop d = 1 since fareyCoord K v 1 = 0 by RealZeroNetDrift
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · simp
  · have hsplit : Finset.Icc 1 K = insert 1 (Finset.Icc 2 K) := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h1not : (1 : ℕ) ∉ Finset.Icc 2 K := by simp
    have hf1 : fareyCoord K v 1 = 0 := by
      simpa [fareyCoord, RealZeroNetDrift] using hdrift
    rw [hsplit, Finset.sum_insert h1not, hf1]
    ring

/-- **Farey-Coordinate Periodic Variance Bound (`progressionPeriodicVariance_le_fareyCoord`)**:
under `CoprimeSupported q K v` and `RealZeroNetDrift K v`, `J₂(d) ≤ d^2` yields
`progressionPeriodicVariance q K v ≤ (φ(q) / 12) * ∑_{d=2}^K (fareyCoord K v d)^2`,
improving `(φ(q) / 4) * (∑ |v k|)^2` from divergent `O(log^2 K)` to decaying `O(1 / log^3 K)`
on Selberg weights. -/
theorem progressionPeriodicVariance_le_fareyCoord {q : ℕ} [NeZero q] {K : ℕ} {v : ℕ → ℝ}
    (hcop : CoprimeSupported q K v) (hdrift : RealZeroNetDrift K v) :
    progressionPeriodicVariance q K v ≤
      ((q.totient : ℝ) / 12) * ∑ d ∈ Finset.Icc 2 K, (fareyCoord K v d) ^ 2 := by
  rw [progressionPeriodicVariance_eq_franel_jordan hcop hdrift]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun d hd => ?_
  have hd_pos : 0 < (d : ℝ) ^ 2 := by
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
    positivity
  have hdiv_le : jordanTotientTwo d / (d : ℝ) ^ 2 ≤ 1 :=
    (div_le_one hd_pos).mpr (jordanTotientTwo_le_sq d)
  simpa using mul_le_mul_of_nonneg_right hdiv_le (sq_nonneg _)

/-- **Farey-Coordinate Infinite-Horizon Tail Bound under `EvenLaneBalanced` (`q ≥ 2`)**:
combining `progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced` with the Modulo-`q`
Franel–Jordan bound `progressionPeriodicVariance_le_fareyCoord` controls the `1 / (M + 1)` tail
numerator purely in terms of `1 + (φ(q) / 12) * ∑_{d=2}^K (fareyCoord K v d)^2`. -/
theorem progressionEnergy_sub_fin_le_fareyCoord_of_two_le_of_evenLaneBalanced {q : ℕ} [NeZero q]
    {K : ℕ} {v : ℕ → ℝ} (hq : 2 ≤ q) (hcop : CoprimeSupported q K v)
    (hdrift : RealZeroNetDrift K v) (hbal : EvenLaneBalanced q K v) (M : ℕ) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      (1 + ((q.totient : ℝ) / 12) * ∑ d ∈ Finset.Icc 2 K, (fareyCoord K v d) ^ 2) /
          ((M : ℝ) + 1) +
        ((q : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          ((q.totient : ℝ) * (q : ℝ) / 2) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  refine (progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced hq hcop hdrift hbal M).trans ?_
  have hvar := progressionPeriodicVariance_le_fareyCoord hcop hdrift
  have hMpos : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  gcongr

/-- **Farey-Coordinate Infinite-Horizon Tail Bound under `EvenLaneBalanced` (`q ≥ 3`)**:
combining `progressionEnergy_sub_fin_le_of_evenLaneBalanced` with the Modulo-`q` Franel–Jordan
bound `progressionPeriodicVariance_le_fareyCoord` controls the `1 / (M + 1)` tail numerator purely
in terms of `1 + (φ(q) / 12) * ∑_{d=2}^K (fareyCoord K v d)^2`. -/
theorem progressionEnergy_sub_fin_le_fareyCoord_of_evenLaneBalanced {q : ℕ} [NeZero q] {K : ℕ}
    {v : ℕ → ℝ} (hq : 3 ≤ q) (hcop : CoprimeSupported q K v)
    (hdrift : RealZeroNetDrift K v) (hbal : EvenLaneBalanced q K v) (M : ℕ) :
    progressionEnergy q K v - progressionEnergyFin q K v M ≤
      (1 + ((q.totient : ℝ) / 12) * ∑ d ∈ Finset.Icc 2 K, (fareyCoord K v d) ^ 2) /
          ((M : ℝ) + 1) +
        ((q : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) +
          ((q.totient : ℝ) * (q : ℝ) / 2) *
            (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) :=
  progressionEnergy_sub_fin_le_fareyCoord_of_two_le_of_evenLaneBalanced
    (by omega) hcop hdrift hbal M

/-- **Farey-Coordinate Infinite-Horizon Tail Bound at `q = 1` under Double-Zero-Mode**:
controls the `1 / (M + 1)` tail numerator purely by `(1 / 12) * ∑_{d=2}^K (fareyCoord K v d)^2`
with zero DC drift and zero linear cross term. -/
theorem progressionEnergy_modOne_sub_fin_le_fareyCoord_of_doubleZeroMode {K : ℕ} {v : ℕ → ℝ}
    (hdrift : RealZeroNetDrift K v) (hdc : RealZeroDCOffset K v) (M : ℕ) :
    progressionEnergy 1 K v - progressionEnergyFin 1 K v M ≤
      ((1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 2 K, (fareyCoord K v d) ^ 2) / ((M : ℝ) + 1) +
        ((1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 K, (k : ℝ) * |v k|) ^ 2) /
          (((M : ℝ) + 1) * ((M : ℝ) + 2)) := by
  refine (progressionEnergy_modOne_sub_fin_le_of_doubleZeroMode hdrift hdc M).trans ?_
  have hcop : CoprimeSupported 1 K v :=
    fun k _ h => False.elim (h (Nat.coprime_one_right k))
  have hvar := progressionPeriodicVariance_le_fareyCoord hcop hdrift
  simp only [Nat.totient_one, Nat.cast_one] at hvar
  have hMpos : (0 : ℝ) ≤ (M : ℝ) + 1 := by positivity
  gcongr


end Benchmarks.Twisted

#print axioms Benchmarks.Twisted.grh_of_correlation_bound
#print axioms Benchmarks.Twisted.grh_of_tickSpin_bound
#print axioms Benchmarks.Twisted.discreteResidual_eq_one_sub_divisor_sum
#print axioms Benchmarks.Twisted.discreteResidual_tickSpin_eq_zero
#print axioms Benchmarks.Twisted.norm_sum_char_Icc_le_of_ne_one
#print axioms Benchmarks.Twisted.norm_discreteResidual_le_of_ne_one
#print axioms Benchmarks.Twisted.norm_discreteResidual_modOne_le_of_zeroNetDrift
#print axioms Benchmarks.Twisted.norm_discreteResidual_one_le_totient_of_zeroNetDrift
#print axioms Benchmarks.Twisted.norm_discreteResidual_one_le_of_zeroNetDrift
#print axioms Benchmarks.Twisted.norm_discreteResidual_le_of_drift_on_one
#print axioms Benchmarks.Twisted.summable_discreteEnergy
#print axioms Benchmarks.Twisted.discreteEnergyFin_le_discreteEnergy
#print axioms Benchmarks.Twisted.discreteEnergy_le_fin_add_tail
#print axioms Benchmarks.Twisted.discreteEnergy_nonneg
#print axioms Benchmarks.Twisted.analytic_continuation_discreteResidual
#print axioms Benchmarks.Twisted.zero_exclusion_energy_bound
#print axioms Benchmarks.Twisted.rh_of_zero_drift_discrete_conservation
#print axioms Benchmarks.Twisted.grh_of_discrete_conservation
#print axioms Benchmarks.Twisted.discreteResidual_realTwist_eq_sum_units
#print axioms Benchmarks.Twisted.sum_norm_sq_discreteResidual_realTwist
#print axioms Benchmarks.Twisted.zeroNetDrift_principal_of_real
#print axioms Benchmarks.Twisted.sum_discreteEnergyFin_eq_totient_mul_progressionEnergyFin
#print axioms Benchmarks.Twisted.sum_discreteEnergy_eq_totient_mul_progressionEnergy
#print axioms Benchmarks.Twisted.discreteEnergy_le_totient_mul_progressionEnergy
#print axioms Benchmarks.Twisted.progressionEnergy_nonneg
#print axioms Benchmarks.Twisted.sum_sq_progressionResidual_le
#print axioms Benchmarks.Twisted.summable_progressionEnergy_of_bound
#print axioms Benchmarks.Twisted.summable_progressionEnergy
#print axioms Benchmarks.Twisted.progressionEnergyFin_le_progressionEnergy
#print axioms Benchmarks.Twisted.progressionEnergy_le_fin_add_tail
#print axioms Benchmarks.Twisted.progressionEnergy_zero_eq_one
#print axioms Benchmarks.Twisted.progressionEnergy_zero_le_one
#print axioms Benchmarks.Twisted.progressionEnergy_modOne_moebiusPair_le
#print axioms Benchmarks.Twisted.grh_of_real_progression_conservation
#print axioms Benchmarks.Twisted.progressionResidual_eq_sub_sum_laneCount
#print axioms Benchmarks.Twisted.progressionResidual_eq_ite_sub_sum_laneCount
#print axioms Benchmarks.Twisted.laneCount_bounds
#print axioms Benchmarks.Twisted.abs_laneCount_sub_div_le_one
#print axioms Benchmarks.Twisted.abs_progressionResidual_le_ite
#print axioms Benchmarks.Twisted.abs_progressionResidual_le
#print axioms Benchmarks.Twisted.sum_sq_progressionResidual_le_sharp
#print axioms Benchmarks.Twisted.sum_sq_progressionResidual_le_totient_mul
#print axioms Benchmarks.Twisted.grh_of_finite_window_progression_conservation
#print axioms Benchmarks.Twisted.grh_of_ceil_window_progression_conservation
#print axioms Benchmarks.Twisted.weightOfFarey_fareyCoord
#print axioms Benchmarks.Twisted.fareyCoord_weightOfFarey
#print axioms Benchmarks.Twisted.weightOfFarey_fareyCoord_eq_self
#print axioms Benchmarks.Twisted.fareyCoord_weightOfFarey_eq_self
#print axioms Benchmarks.Twisted.realZeroNetDrift_iff_fareyCoord_one_eq_zero
#print axioms Benchmarks.Twisted.realZeroDCOffset_iff_sum_eq_neg_two
#print axioms Benchmarks.Twisted.sum_moebius_mul_div_eq_totient
#print axioms Benchmarks.Twisted.sum_weight_eq_sum_totient_div_mul_fareyCoord
#print axioms Benchmarks.Twisted.sum_weight_eq_sum_Icc_two_fareyCoord_of_zeroNetDrift
#print axioms Benchmarks.Twisted.doubleZeroModeProject_spec
#print axioms Benchmarks.Twisted.exists_doubleZeroMode_profile
#print axioms Benchmarks.Twisted.fareyCoord_doubleZeroModeProject_one
#print axioms Benchmarks.Twisted.fareyCoord_doubleZeroModeProject_of_mem_Icc
#print axioms Benchmarks.Twisted.doubleZeroModeShift_eq_zero
#print axioms Benchmarks.Twisted.doubleZeroModeProject_eq_of_doubleZeroMode
#print axioms Benchmarks.Twisted.fareyCoord_sub_doubleZeroModeProject_pythagorean
#print axioms Benchmarks.Twisted.sum_sq_fareyCoord_doubleZeroModeProject_sub_le
#print axioms Benchmarks.Twisted.sum_moebius_mul_log_div_sq_eq
#print axioms Benchmarks.Twisted.selberg_symmetry_plus
#print axioms Benchmarks.Twisted.selberg_symmetry_minus
#print axioms Benchmarks.Twisted.realZeroNetDrift_selbergZeroDriftWeight
#print axioms Benchmarks.Twisted.coprimeSupported_one
#print axioms Benchmarks.Twisted.fareyCoord_selbergRawWeight_one
#print axioms Benchmarks.Twisted.fareyCoord_selbergZeroDriftWeight_of_two_le
#print axioms Benchmarks.Twisted.realResidualCoeff_selbergZeroDriftWeight_zoneI
#print axioms Benchmarks.Twisted.sum_divisor_selbergZeroDriftWeight_zoneI
#print axioms Benchmarks.Twisted.progressionResidual_selbergZeroDriftWeight_zoneI
#print axioms Benchmarks.Twisted.evenLaneBalanced_of_le_two
#print axioms Benchmarks.Twisted.sum_units_residueWeightSum_mul_odd_char_eq_zero
#print axioms Benchmarks.Twisted.sum_mul_odd_char_eq_zero_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.evenLaneProject_eq_self_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.evenLaneProject_eq_self_of_le_two
#print axioms Benchmarks.Twisted.evenLaneProject_eq_of_not_mem_Icc
#print axioms Benchmarks.Twisted.coprimeSupported_evenLaneProject
#print axioms Benchmarks.Twisted.sum_div_evenLaneProject_eq
#print axioms Benchmarks.Twisted.realZeroNetDrift_evenLaneProject
#print axioms Benchmarks.Twisted.sum_evenLaneProject_eq
#print axioms Benchmarks.Twisted.realZeroDCOffset_evenLaneProject
#print axioms Benchmarks.Twisted.sum_abs_evenLaneProject_le
#print axioms Benchmarks.Twisted.residueWeightSum_evenLaneProject
#print axioms Benchmarks.Twisted.evenLaneBalanced_evenLaneProject
#print axioms Benchmarks.Twisted.evenLaneProject_idem
#print axioms Benchmarks.Twisted.evenLaneProject_spec
#print axioms Benchmarks.Twisted.evenLaneProject_doubleZeroMode_spec
#print axioms Benchmarks.Twisted.sum_progressionResidual_mul_diff_eq
#print axioms Benchmarks.Twisted.sq_pairing_le_progressionEnergyFin_mul_dualVirialEnergy
#print axioms Benchmarks.Twisted.sq_le_progressionEnergyFin_mul_dualVirialEnergy
#print axioms Benchmarks.Twisted.sq_le_progressionEnergyFin_mul_dualVirialEnergy_of_zeroNetDrift
#print axioms Benchmarks.Twisted.sq_le_progressionEnergyFin_mul_dualVirialEnergy_of_doubleZeroMode
#print axioms Benchmarks.Twisted.sq_le_progressionEnergyFin_selbergZeroDriftWeight_mul_dualVirialEnergy
#print axioms Benchmarks.Twisted.dualVirialEnergy_eq_hardy_virial
#print axioms Benchmarks.Twisted.one_div_four_mul_lt_hardy_virial_potential
#print axioms Benchmarks.Twisted.hardy_virial_lower_bound
#print axioms Benchmarks.Twisted.quarter_sum_sq_le_dualVirialEnergy
#print axioms Benchmarks.Twisted.zoneI_eq_neg_sum_zoneII_of_sublatticeSum_eq_zero
#print axioms Benchmarks.Twisted.exists_zoneII_ne_zero_of_sublatticeSum_eq_zero
#print axioms Benchmarks.Twisted.zoneI_eq_neg_sum_zoneII_of_supported
#print axioms Benchmarks.Twisted.exists_zoneII_ne_zero_of_boundary_zero
#print axioms Benchmarks.Twisted.truncated_moebius_prime_eq_one
#print axioms Benchmarks.Twisted.truncated_moebius_semiprime_eq_neg_one
#print axioms Benchmarks.Twisted.truncated_moebius_mul_prime_eq_zero
#print axioms Benchmarks.Twisted.two_zero_blaschke_energy_bound_of_bound
#print axioms Benchmarks.Twisted.two_zero_blaschke_energy_bound
#print axioms Benchmarks.Twisted.single_zero_lt_two_zero_blaschke
#print axioms Benchmarks.Twisted.LFunction_star_of_real
#print axioms Benchmarks.Twisted.conjugate_zero_blaschke_energy_bound
#print axioms Benchmarks.Twisted.unit_eq_one_or_neg_one_of_im_eq_zero
#print axioms Benchmarks.Twisted.sum_divisors_real_char_nonneg
#print axioms Benchmarks.Twisted.sum_divisors_real_char_sq_ge_one
#print axioms Benchmarks.Twisted.natSqrt_le_sum_Icc_sum_divisors_real_char
#print axioms Benchmarks.Twisted.laneRep_pos
#print axioms Benchmarks.Twisted.laneRep_le
#print axioms Benchmarks.Twisted.laneRep_lt_of_two_le
#print axioms Benchmarks.Twisted.mul_laneRep_zmod_eq
#print axioms Benchmarks.Twisted.laneRep_unique
#print axioms Benchmarks.Twisted.laneCount_eq_div
#print axioms Benchmarks.Twisted.laneCount_add_mul
#print axioms Benchmarks.Twisted.progressionPeriod_pos
#print axioms Benchmarks.Twisted.progressionResidual_periodic
#print axioms Benchmarks.Twisted.progressionResidual_add_mul_period
#print axioms Benchmarks.Twisted.centeredLaneSawtooth_periodic
#print axioms Benchmarks.Twisted.centeredLaneSawtooth_add_mul
#print axioms Benchmarks.Twisted.abs_centeredLaneSawtooth_le_half
#print axioms Benchmarks.Twisted.sum_centeredLaneSawtooth_period_eq_zero
#print axioms Benchmarks.Twisted.abs_sum_centeredLaneSawtooth_Icc_le
#print axioms Benchmarks.Twisted.progressionResidual_eq_mean_add_sawtooth
#print axioms Benchmarks.Twisted.progressionMean_modOne_eq_zero_iff
#print axioms Benchmarks.Twisted.laneRep_add_of_zmod_neg
#print axioms Benchmarks.Twisted.progressionMean_eq_ite_add_sum_units
#print axioms Benchmarks.Twisted.progressionMean_eq_ite_of_two_le_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionMean_eq_ite_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionMean_modTwo_eq_ite
#print axioms Benchmarks.Twisted.sum_sq_progressionMean_eq_one_of_two_le_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.sum_abs_progressionMean_eq_one_of_two_le_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.sum_sq_progressionMean_modTwo_eq_one
#print axioms Benchmarks.Twisted.sum_sq_progressionMean_eq_one_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.sum_abs_progressionMean_eq_one_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.abs_sum_Icc_centered_div_mul_succ_le
#print axioms Benchmarks.Twisted.sum_Icc_div_mul_succ_le_of_centered_bound
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_of_centered_bound
#print axioms Benchmarks.Twisted.centeredLaneSawtooth_mul_periodic
#print axioms Benchmarks.Twisted.abs_lanePairCovariance_le_quarter
#print axioms Benchmarks.Twisted.abs_sum_centeredLaneSawtooth_mul_sub_covariance_Icc_le
#print axioms Benchmarks.Twisted.progressionPeriodicVariance_eq_period_avg
#print axioms Benchmarks.Twisted.progressionPeriodicVariance_nonneg
#print axioms Benchmarks.Twisted.progressionPeriodicVariance_le
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_periodic_tail
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_of_two_le_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_norm_of_two_le_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionEnergy_modTwo_sub_fin_le
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_norm_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionEnergy_modOne_sub_fin_le_of_doubleZeroMode
#print axioms Benchmarks.Twisted.lanePairCovariance_zero_shift_eq
#print axioms Benchmarks.Twisted.lanePairCovariance_laneRep_eq
#print axioms Benchmarks.Twisted.sum_jordanTotientTwo_divisors
#print axioms Benchmarks.Twisted.jordanTotientTwo_nonneg
#print axioms Benchmarks.Twisted.jordanTotientTwo_le_sq
#print axioms Benchmarks.Twisted.fareyCoord_eq_zero_of_not_coprime
#print axioms Benchmarks.Twisted.progressionPeriodicVariance_eq_franel_jordan
#print axioms Benchmarks.Twisted.progressionPeriodicVariance_le_fareyCoord
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_fareyCoord_of_two_le_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionEnergy_sub_fin_le_fareyCoord_of_evenLaneBalanced
#print axioms Benchmarks.Twisted.progressionEnergy_modOne_sub_fin_le_fareyCoord_of_doubleZeroMode
