import WalkToRH
import OAI.NumberTheory.TwoPointCorrelations.FinalMain

/-! # What the two-point shift law says about the walk

Notation: `L N = Σ_{n ≤ N} λ(n)` (the direction walk, `NoPriors.L`) and
`corr h M = Σ_{n ≤ M} λ(n) λ(n + h)` (the two-point correlation at shift h).

1. `walk_sq_eq`: the exact identity L(N)² = N + 2 Σ_{h=1}^{N-1} corr h (N - h).
   The walk's square is the sum of ALL two-point correlations, each shift once.
2. `window_sq_sum_eq`: the short-window version, Σ_{x<X} (L(x+H) − L(x))² =
   H·X + 2 Σ_{1≤h<H} Σ_{0≤i<H−h} (corr h (X+i) − corr h i).
3. `window_variance_law` (unconditional, from OpenAI's log saving): for every
   fixed window H, Σ_{x<X} (L(x+H) − L(x))² = H·X + O_H(X/(log X)^c): short
   steps of the walk have exactly the mean square of a fair coin walk.
4. `walk_steps_cancel` (unconditional, MRT Theorem 1.3 in the library):
   Σ_{x<X} |L(x+H) − L(x)| ≤ C·H·X·(log log H / log H + (log X)^(-1/700)).
5. `walkTheta_of_uniform_shift_law` and `zeros_of_uniform_shift_law`: a shift law
   with exponent β, uniform in h, gives walk exponent (1+β)/2 and zeros in
   (1−β)/2 ≤ Re s ≤ (1+β)/2. Even β = 1/2 (square-root cancellation at every
   shift) stops at 3/4: RH needs cancellation between different shifts.
6. `double_corr`: λ(n)λ(2n) = −1, so Σ λ(n)λ(2n) = −N: the nondegeneracy
   condition a₁b₂ ≠ a₂b₁ in the affine law cannot be dropped; `double_next_law`:
   Σ λ(n)λ(2n+1) ≪ N/(log N)^c. -/

open ArithmeticFunction Finset NoPriors

namespace Parity

/-! ## Algebra: the square of a sum is the sum of its correlations -/

/-- Sum of g(i) g(i + k + 1) over all pairs inside range N, organised by shift k+1. -/
def pairSum (g : ℕ → ℤ) (N : ℕ) : ℤ :=
  ∑ k ∈ range N, ∑ i ∈ range (N - k - 1), g i * g (i + k + 1)

theorem pairSum_succ (g : ℕ → ℤ) (N : ℕ) :
    pairSum g (N + 1) = pairSum g N + g N * ∑ i ∈ range N, g i := by
  unfold pairSum
  rw [sum_range_succ, show N + 1 - N - 1 = 0 by omega, range_zero, sum_empty, add_zero]
  have h1 : ∀ k ∈ range N, ∑ i ∈ range (N + 1 - k - 1), g i * g (i + k + 1) =
      ∑ i ∈ range (N - k - 1), g i * g (i + k + 1) + g (N - 1 - k) * g N := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [show N + 1 - k - 1 = (N - k - 1) + 1 by omega, sum_range_succ,
      show N - k - 1 + k + 1 = N by omega, show N - k - 1 = N - 1 - k by omega]
  rw [sum_congr rfl h1, sum_add_distrib, ← sum_mul, sum_range_reflect, mul_comm]

/-- (Σ g)² = Σ g² + 2 · (all pair products, by shift). -/
theorem sq_sum_range (g : ℕ → ℤ) (N : ℕ) :
    (∑ i ∈ range N, g i) ^ 2 = ∑ i ∈ range N, g i ^ 2 + 2 * pairSum g N := by
  induction N with
  | zero => simp [pairSum]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, pairSum_succ]
    linear_combination ih


/-! ## The walk and the correlations, exactly -/

/-- The two-point correlation of directions at shift h, up to M. -/
def corr (h M : ℕ) : ℤ := ∑ n ∈ Icc 1 M, liouville n * liouville (n + h)

theorem sum_Icc_one_eq_range (f : ℕ → ℤ) (M : ℕ) :
    ∑ n ∈ Icc 1 M, f n = ∑ i ∈ range M, f (i + 1) := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem liouville_sq {n : ℕ} (hn : n ≠ 0) : liouville n ^ 2 = 1 := by
  rw [liouville_apply hn, ← pow_mul, mul_comm, pow_mul]; simp

theorem abs_liouville_le (n : ℕ) : |liouville n| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [liouville_apply hn.ne', abs_pow]; simp

theorem corr_abs_le (h M : ℕ) : |corr h M| ≤ M := by
  unfold corr
  calc |∑ n ∈ Icc 1 M, liouville n * liouville (n + h)|
      ≤ ∑ n ∈ Icc 1 M, |liouville n * liouville (n + h)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Icc 1 M, (1 : ℤ) := by
        refine sum_le_sum fun n _ => ?_
        rw [abs_mul]
        nlinarith [abs_liouville_le n, abs_liouville_le (n + h), abs_nonneg (liouville n),
          abs_nonneg (liouville (n + h))]
    _ = M := by simp

theorem L_eq_range (N : ℕ) : L N = ∑ i ∈ range N, liouville (i + 1) := by
  rw [L, sum_Icc_one_eq_range]

theorem sum_range_liouville_sq (x N : ℕ) :
    ∑ i ∈ range N, liouville (x + i + 1) ^ 2 = N := by
  rw [sum_congr rfl fun i _ => liouville_sq (by omega : x + i + 1 ≠ 0)]; simp

/-- **The walk is all the correlations.** L(N)² = N + 2 Σ_{h=1}^{N-1} corr h (N − h):
the square of the walk is the sum of the two-point correlations at every shift. -/
theorem walk_sq_eq (N : ℕ) :
    L N ^ 2 = N + 2 * ∑ k ∈ range N, corr (k + 1) (N - k - 1) := by
  have hsq : ∑ i ∈ range N, liouville (i + 1) ^ 2 = N := by
    simpa using sum_range_liouville_sq 0 N
  have key : pairSum (fun i => liouville (i + 1)) N =
      ∑ k ∈ range N, corr (k + 1) (N - k - 1) := by
    unfold pairSum
    refine sum_congr rfl fun k _ => ?_
    rw [corr, sum_Icc_one_eq_range]
    exact sum_congr rfl fun i _ => by ring_nf
  rw [L_eq_range, sq_sum_range, hsq, key]

/-- A window of the walk: L(x + H) − L(x) = Σ_{i<H} λ(x + i + 1). -/
theorem window_eq (x H : ℕ) : L (x + H) - L x = ∑ i ∈ range H, liouville (x + i + 1) := by
  rw [L_eq_range, L_eq_range, sum_range_add]
  simp only [add_sub_cancel_left]

theorem shifted_corr (h i X : ℕ) :
    ∑ x ∈ range X, liouville (x + i + 1) * liouville (x + i + 1 + h) =
      corr h (i + X) - corr h i := by
  rw [corr, corr, sum_Icc_one_eq_range, sum_Icc_one_eq_range, sum_range_add,
    add_sub_cancel_left]
  exact sum_congr rfl fun x _ => by ring_nf

/-- **Short-window variance identity.** Σ_{x<X} (L(x+H) − L(x))² equals H·X plus twice the
correlations at the shifts h < H, each read on a window shifted by i < H − h. -/
theorem window_sq_sum_eq (X H : ℕ) :
    ∑ x ∈ range X, (L (x + H) - L x) ^ 2 =
      H * X + 2 * ∑ k ∈ range H, ∑ i ∈ range (H - k - 1),
        (corr (k + 1) (i + X) - corr (k + 1) i) := by
  have key : ∀ x, pairSum (fun i => liouville (x + i + 1)) H =
      ∑ k ∈ range H, ∑ i ∈ range (H - k - 1),
        liouville (x + i + 1) * liouville (x + i + 1 + (k + 1)) := by
    intro x
    unfold pairSum
    exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => by ring_nf
  simp_rw [window_eq, sq_sum_range, sum_range_liouville_sq, key]
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_comm (X : ℤ)]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => shifted_corr (k + 1) i X

/-! ## Proportional pairs are exactly correlated -/

theorem liouville_two : liouville 2 = -1 := by
  rw [liouville_apply (by norm_num), cardFactors_apply_prime Nat.prime_two]; norm_num

/-- Doubling a word flips its direction (one more glyph ◆). -/
theorem double_flips (n : ℕ) : liouville (2 * n) = -liouville n := by
  rw [liouville_apply_mul, liouville_two]; ring

/-- So the pair (n, 2n) is not "unrelated on average": Σ_{n≤N} λ(n)λ(2n) = −N. The
affine law's condition a₁b₂ ≠ a₂b₁ (here 1·0 = 2·0) cannot be dropped. -/
theorem double_corr (N : ℕ) : ∑ n ∈ Icc 1 N, liouville n * liouville (2 * n) = -N := by
  rw [sum_congr rfl fun n hn => show liouville n * liouville (2 * n) = -1 by
    rw [double_flips, mul_neg, ← sq, liouville_sq (by simp at hn; omega)]]
  simp

/-! ## The unconditional shift law at every shift, and its affine relatives -/

/-- One exponent c for all shifts; the constant depends on the shift. -/
theorem shift_law_all : ∃ c : ℝ, 0 < c ∧ ∀ h : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 3 ≤ M →
    |(corr (h + 1) M : ℝ)| ≤ C * M / (Real.log M).rpow c := by
  obtain ⟨c, hc, hall⟩ := OAI.OrdinaryTwoPointCorrelations.liouville_log_saving
  refine ⟨c, hc, fun h => ?_⟩
  obtain ⟨C, hC, hX⟩ := hall 1 1 0 (h + 1) one_pos one_pos (by omega)
  refine ⟨C, hC, fun M hM => ?_⟩
  have := hX M (by exact_mod_cast hM)
  rw [Nat.floor_natCast] at this
  have hsum : OAI.TwoPointCorrelations.affineSum OAI.TwoPointCorrelations.liouville
      OAI.TwoPointCorrelations.liouville 1 1 0 (h + 1) M = ((corr (h + 1) M : ℤ) : ℂ) := by
    simp [OAI.TwoPointCorrelations.affineSum, OAI.TwoPointCorrelations.liouville, corr]
  rw [hsum, Complex.norm_intCast] at this
  exact this

/-- **A word and the word after its double are unrelated on average.**
Σ_{n≤N} λ(n) λ(2n + 1) ≪ N/(log N)^c. (Contrast `double_corr`: λ(n)λ(2n) = −1.) -/
theorem double_next_law : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
    |(∑ n ∈ Icc 1 N, liouville n * liouville (2 * n + 1) : ℤ)| ≤
      C * N / (Real.log N).rpow c := by
  obtain ⟨c, hc, hall⟩ := OAI.OrdinaryTwoPointCorrelations.liouville_log_saving
  obtain ⟨C, hC, hX⟩ := hall 1 2 0 1 one_pos two_pos (by norm_num)
  refine ⟨c, hc, C, hC, fun N hN => ?_⟩
  have := hX N (by exact_mod_cast hN)
  rw [Nat.floor_natCast] at this
  have hsum : OAI.TwoPointCorrelations.affineSum OAI.TwoPointCorrelations.liouville
      OAI.TwoPointCorrelations.liouville 1 2 0 1 N =
      ((∑ n ∈ Icc 1 N, liouville n * liouville (2 * n + 1) : ℤ) : ℂ) := by
    simp [OAI.TwoPointCorrelations.affineSum, OAI.TwoPointCorrelations.liouville]
  rw [hsum, Complex.norm_intCast] at this
  exact_mod_cast this

/-! ## Fixed windows: the walk's short steps have the mean square of a fair coin -/

theorem log_rpow_mono {c : ℝ} (hc : 0 ≤ c) {X M : ℕ} (hX : 3 ≤ X) (hXM : X ≤ M) :
    (Real.log X).rpow c ≤ (Real.log M).rpow c := by
  have h3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hXM' : (X : ℝ) ≤ M := by exact_mod_cast hXM
  exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
    (Real.log_le_log (by linarith) hXM') hc

/-- **Window variance law (unconditional).** For every fixed window length H,
Σ_{x<X} (L(x+H) − L(x))² = H·X + O_H(X/(log X)^c + 1). -/
theorem window_variance_law : ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ X : ℕ, 3 ≤ X → H ≤ X →
      |((∑ x ∈ range X, (L (x + H) - L x) ^ 2 : ℤ) : ℝ) - H * X| ≤
        C * (X / (Real.log X).rpow c + 1) := by
  obtain ⟨c, hc, hall⟩ := shift_law_all
  choose Cs hCs hb using hall
  refine ⟨c, hc, fun H => ?_⟩
  set Csum : ℝ := ∑ k ∈ range H, Cs k
  have hCsum : ∀ k ∈ range H, Cs k ≤ Csum := fun k hk =>
    single_le_sum (f := Cs) (fun j _ => (hCs j).le) hk
  set K : ℝ := 2 * Csum + H
  have hK0 : 0 ≤ K := by
    have : 0 ≤ Csum := sum_nonneg fun j _ => (hCs j).le
    simp only [K]; positivity
  have hpos : 0 < 2 * (H : ℝ) * H * K + 1 := by
    have : 0 ≤ 2 * (H : ℝ) * H * K := by positivity
    linarith
  refine ⟨2 * H * H * K + 1, hpos, fun X hX hHX => ?_⟩
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hlogpos : 0 < (Real.log X).rpow c :=
    Real.rpow_pos_of_pos (Real.log_pos (by linarith)) c
  set E : ℝ := X / (Real.log X).rpow c + 1
  have hE1 : 1 ≤ E := by simp only [E]; have := div_nonneg (by linarith : (0:ℝ) ≤ X) hlogpos.le; linarith
  have hE0 : 0 ≤ E := by linarith
  -- each corrected correlation is at most K · E
  have hterm : ∀ k ∈ range H, ∀ i ∈ range H,
      |((corr (k + 1) (i + X) - corr (k + 1) i : ℤ) : ℝ)| ≤ K * E := by
    intro k hk i hi
    have hi' : i < H := mem_range.mp hi
    have hbig := hb k (i + X) (by omega)
    have hmono := log_rpow_mono hc.le hX (by omega : X ≤ i + X)
    have hiX : ((i + X : ℕ) : ℝ) ≤ 2 * X := by
      have hiX' : i ≤ X := by omega
      have : (i : ℝ) ≤ X := by exact_mod_cast hiX'
      push_cast
      linarith
    have h1 : |(corr (k + 1) (i + X) : ℝ)| ≤ Cs k * (2 * (X / (Real.log X).rpow c)) := by
      refine hbig.trans ?_
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hCs k).le
      calc ((i + X : ℕ) : ℝ) / (Real.log ((i + X : ℕ) : ℝ)).rpow c
          ≤ (2 * X) / (Real.log X).rpow c :=
            div_le_div₀ (by positivity) hiX hlogpos hmono
        _ = 2 * (X / (Real.log X).rpow c) := by ring
    have h2 : |(corr (k + 1) i : ℝ)| ≤ H := by
      have := corr_abs_le (k + 1) i
      have : |(corr (k + 1) i : ℝ)| ≤ i := by exact_mod_cast this
      have : (i : ℝ) ≤ H := by exact_mod_cast hi'.le
      linarith
    have hCk := hCsum k hk
    have hXE : X / (Real.log X).rpow c ≤ E := by simp only [E]; linarith
    have hXE0 : 0 ≤ X / (Real.log X).rpow c := div_nonneg (by linarith) hlogpos.le
    rw [Int.cast_sub]
    calc |(corr (k + 1) (i + X) : ℝ) - corr (k + 1) i|
        ≤ |(corr (k + 1) (i + X) : ℝ)| + |(corr (k + 1) i : ℝ)| := abs_sub _ _
      _ ≤ Cs k * (2 * (X / (Real.log X).rpow c)) + H := add_le_add h1 h2
      _ ≤ Csum * (2 * E) + H * E := by
          have hH0 : (0 : ℝ) ≤ H := by positivity
          have hCk0 := (hCs k).le
          nlinarith [mul_le_mul hCk (by linarith : 2 * (X / (Real.log X).rpow c) ≤ 2 * E)
            (by linarith) (le_trans hCk0 hCk)]
      _ = K * E := by simp only [K]; ring
  have hid := window_sq_sum_eq X H
  have hid' : ((∑ x ∈ range X, (L (x + H) - L x) ^ 2 : ℤ) : ℝ) - H * X =
      2 * ∑ k ∈ range H, ∑ i ∈ range (H - k - 1),
        ((corr (k + 1) (i + X) - corr (k + 1) i : ℤ) : ℝ) := by
    rw [hid]; push_cast; ring
  rw [hid', abs_mul, abs_two]
  calc 2 * |∑ k ∈ range H, ∑ i ∈ range (H - k - 1),
          ((corr (k + 1) (i + X) - corr (k + 1) i : ℤ) : ℝ)|
      ≤ 2 * ∑ k ∈ range H, ∑ i ∈ range H, K * E := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
        refine (abs_sum_le_sum_abs _ _).trans ?_
        refine (sum_le_sum_of_subset_of_nonneg
          (show range (H - k - 1) ⊆ range H from range_subset_range.mpr (by omega))
          (fun _ _ _ => abs_nonneg _)).trans ?_
        exact sum_le_sum fun i hi => hterm k hk i hi
    _ = 2 * H * H * K * E := by simp; ring
    _ ≤ (2 * H * H * K + 1) * E := by nlinarith

/-! ## Uniform shift laws and the walk exponent -/

/-- **What a uniform shift law would give.** If |corr h M| ≤ C·M^β for every shift h ≥ 1
and every M (uniformly in h), the walk has exponent (1 + β)/2. -/
theorem walkTheta_of_uniform_shift_law {β : ℝ} (hβ0 : 0 ≤ β)
    (h : ∃ C : ℝ, ∀ h M : ℕ, 1 ≤ h → |(corr h M : ℝ)| ≤ C * (M : ℝ) ^ β) :
    ThetaBound ((1 + β) / 2) L := by
  obtain ⟨C, hC⟩ := h
  set C' := max C 0
  intro ε hε
  refine ⟨Real.sqrt (1 + 2 * C'), fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hC' : 0 ≤ C' := le_max_right _ _
  have hNβ : (N : ℝ) ≤ (N : ℝ) ^ (1 + β) := by
    calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (N : ℝ) ^ (1 + β) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsq : ((L N : ℤ) : ℝ) ^ 2 ≤ (1 + 2 * C') * (N : ℝ) ^ (1 + β) := by
    have hid : ((L N : ℤ) : ℝ) ^ 2 = N + 2 * ∑ k ∈ range N, (corr (k + 1) (N - k - 1) : ℝ) := by
      have := walk_sq_eq N
      exact_mod_cast this
    have hbound : ∑ k ∈ range N, (corr (k + 1) (N - k - 1) : ℝ) ≤
        ∑ _k ∈ range N, C' * (N : ℝ) ^ β := by
      refine sum_le_sum fun k hk => ?_
      have h1 := hC (k + 1) (N - k - 1) (by omega)
      have h2 : ((N - k - 1 : ℕ) : ℝ) ^ β ≤ (N : ℝ) ^ β :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : N - k - 1 ≤ N)) hβ0
      calc (corr (k + 1) (N - k - 1) : ℝ) ≤ |(corr (k + 1) (N - k - 1) : ℝ)| := le_abs_self _
        _ ≤ C * ((N - k - 1 : ℕ) : ℝ) ^ β := h1
        _ ≤ C' * ((N - k - 1 : ℕ) : ℝ) ^ β :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ C' * (N : ℝ) ^ β := mul_le_mul_of_nonneg_left h2 hC'
    rw [sum_const, card_range, nsmul_eq_mul] at hbound
    have hpow : (N : ℝ) * (N : ℝ) ^ β = (N : ℝ) ^ (1 + β) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
    rw [hid]
    nlinarith
  have habs : |((L N : ℤ) : ℝ)| ≤ Real.sqrt (1 + 2 * C') * (N : ℝ) ^ ((1 + β) / 2) := by
    refine (Real.abs_le_sqrt hsq).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hN0.le]
    ring_nf
  refine habs.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- **Uniform shift law with exponent β < 1 confines the zeros** to
(1 − β)/2 ≤ Re s ≤ (1 + β)/2. Square-root cancellation at every shift (β = 1/2)
gives only the strip [1/4, 3/4]. -/
theorem zeros_of_uniform_shift_law {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (h : ∃ C : ℝ, ∀ h M : ℕ, 1 ≤ h → |(corr h M : ℝ)| ≤ C * (M : ℝ) ^ β)
    (s : ℂ) (hz : riemannZeta s = 0) (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (hs1 : s ≠ 1) :
    (1 - β) / 2 ≤ s.re ∧ s.re ≤ (1 + β) / 2 := by
  have := walkTheta_confines_zeros (θ := (1 + β) / 2) (by linarith) (by linarith)
    (walkTheta_of_uniform_shift_law hβ0 h) s hz htriv hs1
  constructor <;> linarith [this.1, this.2]

/-! ## Short steps of the walk cancel on average (Matomäki–Radziwiłł, MRT Thm 1.3) -/

theorem window_Icc (x H : ℕ) : ∑ n ∈ Icc (x + 1) (x + H), liouville n = L (x + H) - L x := by
  rw [window_eq, show Icc (x + 1) (x + H) = Ico (x + 1) (x + H + 1) by ext; simp only [mem_Icc, mem_Ico]; omega,
    sum_Ico_eq_sum_range, show x + H + 1 - (x + 1) = H by omega]
  exact sum_congr rfl fun i _ => by ring_nf

open MeasureTheory in
/-- **The walk's short steps cancel on average (unconditional).** For 10 ≤ H ≤ X,
Σ_{x<X} |L(x+H) − L(x)| ≤ C·H·X·(log log H / log H + (log X)^(−1/700)).
Almost every window of length H → ∞ has direction count o(H). -/
theorem walk_steps_cancel : ∃ C : ℝ, 0 < C ∧ ∀ X H : ℕ, 10 ≤ H → H ≤ X →
    ∑ x ∈ range X, |((L (x + H) - L x : ℤ) : ℝ)| ≤
      C * H * X * (Real.log (Real.log H) / Real.log H + (Real.log X) ^ (-1 / (700 : ℝ))) := by
  obtain ⟨C, hC, hmr⟩ := OAI.TwoPointCorrelations.mrtLiouvilleShortInput
  refine ⟨C, hC, fun X H hH hHX => ?_⟩
  have hint := hmr X H hH hHX 0
  unfold OAI.TwoPointCorrelations.shortExponentialIntegral
    OAI.TwoPointCorrelations.mrtShortError at hint
  set F : ℝ → ℝ := fun y =>
    ‖OAI.TwoPointCorrelations.shortExponentialSum OAI.TwoPointCorrelations.liouville H 0 y‖
    with hF
  have hEq : ∀ x : ℕ, Set.EqOn F (fun _ => |((L (x + H) - L x : ℤ) : ℝ)|)
      (Set.Ioo (x : ℝ) (x + 1)) := by
    intro x y hy
    have hy0 : 0 ≤ y := le_trans (Nat.cast_nonneg x) hy.1.le
    have hfl : ⌊y⌋₊ = x := (Nat.floor_eq_iff hy0).mpr ⟨hy.1.le, hy.2⟩
    have hfl2 : ⌊y + (H : ℝ)⌋₊ = x + H := by rw [Nat.floor_add_natCast hy0, hfl]
    simp only [F, OAI.TwoPointCorrelations.shortExponentialSum, hfl, hfl2,
      OAI.TwoPointCorrelations.additiveCharacter, OAI.TwoPointCorrelations.liouville]
    simp only [mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [← Int.cast_sum, window_Icc, Complex.norm_intCast]
  have hII : ∀ x : ℕ, IntervalIntegrable F volume (x : ℝ) ((x : ℝ) + 1) := by
    intro x
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith),
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_const (by simp)).congr_fun (hEq x).symm measurableSet_Ioo
  have hpiece : ∀ x : ℕ, ∫ y in (x : ℝ)..((x : ℝ) + 1), F y = |((L (x + H) - L x : ℤ) : ℝ)| := by
    intro x
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (hEq x)]
    simp
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := F) (μ := volume)
    (a := fun k : ℕ => (k : ℝ)) (n := X) (fun k _ => by simpa using hII k)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at hsum
  rw [sum_congr rfl fun k _ => hpiece k] at hsum
  rw [hsum]
  exact hint

end Parity

#print axioms Parity.walk_sq_eq
#print axioms Parity.window_sq_sum_eq
#print axioms Parity.double_corr
#print axioms Parity.shift_law_all
#print axioms Parity.double_next_law
#print axioms Parity.window_variance_law
#print axioms Parity.walkTheta_of_uniform_shift_law
#print axioms Parity.zeros_of_uniform_shift_law
#print axioms Parity.walk_steps_cancel
