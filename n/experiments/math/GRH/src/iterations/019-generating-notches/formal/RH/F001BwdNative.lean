import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.PSeries

/-!
# F001BwdNative: RH-equivalent statements written in Pedro's prime language

Iteration 001, backward front, native angle. Notes: `iterations/001/backward-native.md`.

Pedro's language: a positive integer is its count vector `counts n` (how many times each
prime occurs) and its label is `∏ p ^ (counts n p)`. Composition adds counts and multiplies
labels.

What is proved here (no `sorry`, no new axioms):
* the language laws (`counts_mul`, `label_counts`), divisibility = countwise `≤`
  (`dvd_iff_counts_le`), and the size order of labels read in counts (`le_iff_weighted_counts`);
* `moves` (total number of moves) is Ω, adds under composition; Liouville's sign `lam` turns
  composition into multiplication of signs and is the same function on every prime branch;
  Möbius is also the same function on every branch, `σ` is not;
* `L x = E x - O x` (even-move labels minus odd-move labels up to `x`);
* `native_iff_real`: the all-integer statement "for every k ≥ 1 there is C with
  F(x)^(2k) ≤ C·x^(k+2) for all x" is equivalent to "F(x) = O(x^(1/2+ε)) for every ε > 0";
* `sigma_native`: `σ n = ∏ over prime directions of (p^(e+1) - 1)/(p - 1)`;
* halving every count (`v = 2w + u`, `u_p ∈ {0,1}`): `L_eq_sum_M` (`L(x) = ∑_d M(⌊x/d²⌋)`),
  `M_eq_sum_mu_L` (`M(x) = ∑_d μ(d) L(⌊x/d²⌋)`), hence `realBound_L_iff_M` and
  `liouvilleNative_iff_mertensNative` (the Liouville and Mertens bounds are equivalent);
* `rh_iff_liouvilleNative_of_mertensCriterion`: IF Littlewood's criterion
  `RH ↔ M(x) = O(x^(1/2+ε))` holds (passed as a hypothesis, not an axiom), THEN RH is
  equivalent to the native integer statement about `L = E - O`.

What is NOT proved here: any of the literature equivalences with `RiemannHypothesis`
(Littlewood 1912, Robin 1984, Lagarias 2002). They are recorded only as `Prop`s
(`LiouvilleCriterion`, `MertensCriterion`, `LagariasCriterion`, `RobinCriterion`).
-/

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega ArithmeticFunction.sigma

namespace RH.F001Bwd

/-! ## 1. The language: counts and labels -/

/-- The count vector of a label: `counts n p` is the number of occurrences of the prime `p`. -/
noncomputable def counts (n : ℕ) : ℕ →₀ ℕ := n.factorization

/-- The label of a count vector: `∏ p ^ (v p)`. -/
def label (v : ℕ →₀ ℕ) : ℕ := v.prod fun p k => p ^ k

/-- Composition adds counts (the labels multiply). -/
theorem counts_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    counts (a * b) = counts a + counts b :=
  Nat.factorization_mul ha hb

/-- Reading the counts back as a label returns the number. -/
theorem label_counts {n : ℕ} (hn : n ≠ 0) : label (counts n) = n :=
  Nat.factorization_prod_pow_eq_self hn

/-- Divisibility is the countwise order: `d ∣ n` iff every count of `d` is at most that of `n`.
This order is native: it compares counts only. -/
theorem dvd_iff_counts_le {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) :
    d ∣ n ↔ counts d ≤ counts n :=
  (Nat.factorization_le_iff_dvd hd hn).symm

/-- The size order of labels, read in counts: `a ≤ b` iff `∑ v_p(a) log p ≤ ∑ v_p(b) log p`.
This is the only place a logarithm enters if one insists on staying in count coordinates. -/
theorem le_iff_weighted_counts {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ ((counts a).sum fun p t => (t : ℝ) * Real.log p) ≤
      ((counts b).sum fun p t => (t : ℝ) * Real.log p) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  rw [counts, counts, ← Real.log_nat_eq_sum_factorization, ← Real.log_nat_eq_sum_factorization,
    Real.log_le_log_iff ha' hb', Nat.cast_le]

/-! ## 2. Moves, Liouville's sign, Möbius -/

/-- Total number of moves: the sum of all counts (Ω). -/
noncomputable def moves (n : ℕ) : ℕ := (counts n).sum fun _ k => k

theorem moves_eq_cardFactors (n : ℕ) : moves n = Ω n :=
  cardFactors_eq_sum_factorization.symm

/-- Moves add under composition. -/
theorem moves_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : moves (a * b) = moves a + moves b := by
  simp only [moves_eq_cardFactors]
  exact cardFactors_mul ha hb

/-- On the branch of a prime `p`, the number of moves is the count itself. -/
theorem moves_branch {p : ℕ} (hp : p.Prime) (a : ℕ) : moves (p ^ a) = a := by
  rw [moves_eq_cardFactors, cardFactors_apply_prime_pow hp]

/-- Liouville's sign: every move flips the sign. -/
noncomputable def lam (n : ℕ) : ℤ := (-1) ^ moves n

/-- Composition multiplies signs (because it adds moves). -/
theorem lam_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : lam (a * b) = lam a * lam b := by
  simp only [lam, moves_mul ha hb, pow_add]

/-- On every prime branch, `lam` is the alternating sign of the count line. -/
theorem lam_branch {p : ℕ} (hp : p.Prime) (a : ℕ) : lam (p ^ a) = (-1) ^ a := by
  rw [lam, moves_branch hp]

/-- Every axiom (prime) gets the sign `-1`. -/
theorem lam_prime {p : ℕ} (hp : p.Prime) : lam p = -1 := by
  simpa using lam_branch hp 1

/-- Pedro's "it's exactly the same structure": `lam` restricted to a branch does not depend
on which prime generates the branch. -/
theorem lam_branch_indep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : ℕ) :
    lam (p ^ a) = lam (q ^ a) := by
  rw [lam_branch hp, lam_branch hq]

/-- On every prime branch, Möbius is `1, -1, 0, 0, …` along the count line. -/
theorem moebius_branch {p : ℕ} (hp : p.Prime) (a : ℕ) :
    μ (p ^ a) = if a = 0 then 1 else if a = 1 then -1 else 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [moebius_apply_prime_pow hp ha.ne', if_neg ha.ne']

theorem moebius_branch_indep {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (a : ℕ) :
    μ (p ^ a) = μ (q ^ a) := by
  rw [moebius_branch hp, moebius_branch hq]

/-- The divisor sum is NOT branch-independent: it reads the labels along the branch. -/
theorem sigma_branch_depends : σ 1 (2 ^ 1) ≠ σ 1 (3 ^ 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, sigma_one_apply_prime_pow Nat.prime_three]
  decide

/-! ## 3. Running sums along the label line -/

/-- `L x = ∑_{n ≤ x} lam n`. -/
noncomputable def L (x : ℕ) : ℤ := ∑ n ∈ Icc 1 x, lam n

/-- Mertens: `M x = ∑_{n ≤ x} μ n`. -/
def M (x : ℕ) : ℤ := ∑ n ∈ Icc 1 x, μ n

theorem L_zero : L 0 = 0 := by simp [L]

theorem M_zero : M 0 = 0 := by simp [M]

/-- `L x` = (number of labels `≤ x` built from an even number of moves)
           − (number of labels `≤ x` built from an odd number of moves). -/
theorem L_eq_even_sub_odd (x : ℕ) :
    L x = (((Icc 1 x).filter fun n => Even (moves n)).card : ℤ) -
      (((Icc 1 x).filter fun n => ¬Even (moves n)).card : ℤ) := by
  have h : ∀ n, lam n = if Even (moves n) then (1 : ℤ) else -1 := by
    intro n
    by_cases he : Even (moves n)
    · rw [if_pos he, lam, he.neg_one_pow]
    · rw [if_neg he, lam, (Nat.not_even_iff_odd.mp he).neg_one_pow]
  simp only [L, h, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  ring

/-! ## 4. The native (all-integer) form of "O(x^(1/2+ε)) for every ε > 0" -/

/-- Native form: for every `k ≥ 1` there is a natural `C` with `F(x)^(2k) ≤ C·x^(k+2)` for all `x`.
Only integers, powers and comparison. (`ε = 1/k`, raised to the power `2k`.) -/
def NativeBound (F : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ C : ℕ, ∀ x : ℕ, F x ^ (2 * k) ≤ (C : ℤ) * (x : ℤ) ^ (k + 2)

/-- Standard form: `F(x) = O(x^(1/2+ε))` for every `ε > 0` (over `x ≥ 1`). -/
def RealBound (F : ℕ → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x → |(F x : ℝ)| ≤ C * (x : ℝ) ^ ((1 : ℝ) / 2 + ε)

theorem native_iff_real (F : ℕ → ℤ) (h0 : F 0 = 0) : NativeBound F ↔ RealBound F := by
  constructor
  · intro hN ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk0 : 0 < k := by
      have : (0 : ℝ) < k := lt_trans (by positivity) hk
      exact_mod_cast this
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hinvk : (1 : ℝ) / k ≤ ε := by
      rw [div_le_iff₀ hkR]
      rw [div_lt_iff₀ hε] at hk
      linarith
    obtain ⟨C, hC⟩ := hN k hk0
    refine ⟨(C : ℝ) ^ ((((2 * k : ℕ) : ℝ))⁻¹), fun x hx => ?_⟩
    have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have h2k : (2 * k : ℕ) ≠ 0 := by omega
    have habs : (0 : ℝ) ≤ |(F x : ℝ)| := abs_nonneg _
    -- |F x|^(2k) ≤ C x^(k+2) in ℝ
    have hpow : |(F x : ℝ)| ^ (2 * k) ≤ (C : ℝ) * (x : ℝ) ^ (k + 2) := by
      have h1 : ((F x ^ (2 * k) : ℤ) : ℝ) ≤ (((C : ℤ) * (x : ℤ) ^ (k + 2) : ℤ) : ℝ) := by
        exact_mod_cast hC x
      have h2 : |(F x : ℝ)| ^ (2 * k) = (F x : ℝ) ^ (2 * k) := by
        rw [pow_mul, pow_mul, sq_abs]
      rw [h2]
      push_cast at h1
      exact h1
    have hroot : |(F x : ℝ)| = (|(F x : ℝ)| ^ (2 * k)) ^ ((((2 * k : ℕ) : ℝ))⁻¹) :=
      (Real.pow_rpow_inv_natCast habs h2k).symm
    have hCx0 : (0 : ℝ) ≤ (x : ℝ) ^ (k + 2) := by positivity
    have hexp : ((x : ℝ) ^ (k + 2)) ^ ((((2 * k : ℕ) : ℝ))⁻¹) =
        (x : ℝ) ^ ((1 : ℝ) / 2 + 1 / k) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
      congr 1
      push_cast
      field_simp
    calc |(F x : ℝ)| = (|(F x : ℝ)| ^ (2 * k)) ^ ((((2 * k : ℕ) : ℝ))⁻¹) := hroot
      _ ≤ ((C : ℝ) * (x : ℝ) ^ (k + 2)) ^ ((((2 * k : ℕ) : ℝ))⁻¹) :=
          Real.rpow_le_rpow (by positivity) hpow (by positivity)
      _ = (C : ℝ) ^ ((((2 * k : ℕ) : ℝ))⁻¹) * ((x : ℝ) ^ (k + 2)) ^ ((((2 * k : ℕ) : ℝ))⁻¹) :=
          Real.mul_rpow (by positivity) hCx0
      _ = (C : ℝ) ^ ((((2 * k : ℕ) : ℝ))⁻¹) * (x : ℝ) ^ ((1 : ℝ) / 2 + 1 / k) := by rw [hexp]
      _ ≤ (C : ℝ) ^ ((((2 * k : ℕ) : ℝ))⁻¹) * (x : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
          gcongr
  · intro hR k hk
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    obtain ⟨C, hC⟩ := hR (1 / k) (by positivity)
    have hC0 : 0 ≤ C := by
      have := hC 1 le_rfl
      simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
      exact le_trans (abs_nonneg _) this
    refine ⟨⌈C ^ (2 * k)⌉₊, fun x => ?_⟩
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rw [h0]
      have : (2 * k) ≠ 0 := by omega
      simp [zero_pow this]
    have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hb := hC x hx
    have hstep : (F x : ℝ) ^ (2 * k) ≤ C ^ (2 * k) * (x : ℝ) ^ (k + 2) := by
      have e1 : (F x : ℝ) ^ (2 * k) = |(F x : ℝ)| ^ (2 * k) := by
        rw [pow_mul, pow_mul, sq_abs]
      have e2 : (C * (x : ℝ) ^ ((1 : ℝ) / 2 + 1 / k)) ^ (2 * k) =
          C ^ (2 * k) * (x : ℝ) ^ (k + 2) := by
        rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ ((1 : ℝ) / 2 + 1 / k)),
          ← Real.rpow_mul hx0, ← Real.rpow_natCast (x : ℝ) (k + 2)]
        congr 2
        push_cast
        field_simp
      rw [e1, ← e2]
      exact pow_le_pow_left₀ (abs_nonneg _) hb _
    have hceil : C ^ (2 * k) * (x : ℝ) ^ (k + 2) ≤ (⌈C ^ (2 * k)⌉₊ : ℝ) * (x : ℝ) ^ (k + 2) :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    have : ((F x ^ (2 * k) : ℤ) : ℝ) ≤ (((⌈C ^ (2 * k)⌉₊ : ℤ) * (x : ℤ) ^ (k + 2) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

/-- RH in Liouville form, native: for every `k ≥ 1` there is `C` with `L(x)^(2k) ≤ C·x^(k+2)`. -/
def LiouvilleNative : Prop := NativeBound L

/-- RH in Mertens form, native. -/
def MertensNative : Prop := NativeBound M

theorem liouvilleNative_iff_real : LiouvilleNative ↔ RealBound L := native_iff_real L L_zero

theorem mertensNative_iff_real : MertensNative ↔ RealBound M := native_iff_real M M_zero

/-! ## 5. Divisor-sum statements -/

/-- `σ n` as a product over prime directions of each branch's own geometric sum. -/
theorem sigma_native {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ p ∈ n.primeFactors, (p ^ (counts n p + 1) - 1) / (p - 1) := by
  rw [sigma_one_apply, Nat.sum_divisors hn]
  exact Finset.prod_congr rfl fun p hp =>
    Nat.geomSum_eq (Nat.prime_of_mem_primeFactors hp).two_le _

/-- Lagarias (2002): `σ(n) ≤ H_n + exp(H_n) log(H_n)` for all `n ≥ 1`. -/
def LagariasProp : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    ((σ 1 n : ℕ) : ℝ) ≤ (harmonic n : ℝ) + Real.exp (harmonic n) * Real.log (harmonic n)

/-- Robin (1984): `σ(n) < e^γ n log log n` for all `n > 5040`. -/
def RobinProp : Prop :=
  ∀ n : ℕ, 5040 < n →
    ((σ 1 n : ℕ) : ℝ) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)

/-- At `n = 1` Lagarias's inequality is an equality. -/
theorem lagarias_at_one :
    ((σ 1 1 : ℕ) : ℝ) = (harmonic 1 : ℝ) + Real.exp (harmonic 1) * Real.log (harmonic 1) := by
  simp [harmonic]

/-! ## 6. Literature criteria, recorded as propositions only (NOT proved here) -/

/-- Littlewood 1912 (Mertens form). LITERATURE; not proved here. -/
def MertensCriterion : Prop := RiemannHypothesis ↔ RealBound M

/-- Liouville form (Littlewood 1912 + the elementary identity `L(x) = ∑_{d²≤x} M(x/d²)`).
LITERATURE + PROVED-INFORMAL in the notes; not proved here. -/
def LiouvilleCriterion : Prop := RiemannHypothesis ↔ RealBound L

/-- Lagarias 2002, Theorem 1.1. LITERATURE; not proved here. -/
def LagariasCriterion : Prop := RiemannHypothesis ↔ LagariasProp

/-- Robin 1984. LITERATURE; not proved here. -/
def RobinCriterion : Prop := RiemannHypothesis ↔ RobinProp

/-- Conditional on the literature criterion, RH is equivalent to the native integer statement. -/
theorem rh_iff_liouvilleNative_of_criterion (h : LiouvilleCriterion) :
    RiemannHypothesis ↔ LiouvilleNative :=
  h.trans liouvilleNative_iff_real.symm

theorem rh_iff_mertensNative_of_criterion (h : MertensCriterion) :
    RiemannHypothesis ↔ MertensNative :=
  h.trans mertensNative_iff_real.symm

/-! ## 7. Halving every count: `L` is `M` summed over square shells

Every count vector splits uniquely as `v = 2·w + u` with every `u_p ∈ {0,1}`
(division by 2 with remainder on each branch's count line). In labels: `n = d²·m` with `m`
squarefree. `lam n` only sees the remainder: `lam (d² m) = μ m`. -/

/-- The split `n = d² m` (`m` squarefree) is unique. -/
theorem sq_mul_sqfree_unique {d m d' m' : ℕ} (hd : d ≠ 0) (hd' : d' ≠ 0)
    (hm : Squarefree m) (hm' : Squarefree m') (h : d * d * m = d' * d' * m') :
    d = d' ∧ m = m' := by
  have hm0 := hm.ne_zero
  have hm0' := hm'.ne_zero
  have key : ∀ p, d.factorization p = d'.factorization p ∧
      m.factorization p = m'.factorization p := by
    intro p
    have e := congrArg (fun n => n.factorization p) h
    simp only [Nat.factorization_mul (mul_ne_zero hd hd) hm0, Nat.factorization_mul hd hd,
      Nat.factorization_mul (mul_ne_zero hd' hd') hm0', Nat.factorization_mul hd' hd',
      Finsupp.add_apply] at e
    have h1 := hm.natFactorization_le_one p
    have h2 := hm'.natFactorization_le_one p
    omega
  exact ⟨Nat.eq_of_factorization_eq hd hd' fun p => (key p).1,
    Nat.eq_of_factorization_eq hm0 hm0' fun p => (key p).2⟩

theorem lam_mul_self {d : ℕ} : lam d * lam d = 1 := by
  rw [lam, ← pow_add]
  exact Even.neg_one_pow ⟨_, rfl⟩

/-- `lam (d² m) = μ m` for squarefree `m`. -/
theorem lam_sq_mul_sqfree {d m : ℕ} (hd : d ≠ 0) (hm : Squarefree m) :
    lam (d * d * m) = μ m := by
  rw [lam_mul (mul_ne_zero hd hd) hm.ne_zero, lam_mul hd hd, lam_mul_self, one_mul,
    moebius_apply_of_squarefree hm, lam, moves_eq_cardFactors]

/-- `L(x) = ∑_{d ≥ 1} M(⌊x/d²⌋)`. -/
theorem L_eq_sum_M (x : ℕ) : L x = ∑ d ∈ Icc 1 x, M (x / (d * d)) := by
  classical
  set T := (Icc 1 x ×ˢ Icc 1 x).filter
    (fun q : ℕ × ℕ => q.1 * q.1 * q.2 ≤ x ∧ Squarefree q.2) with hT
  have inner : ∀ d ∈ Icc 1 x, M (x / (d * d)) =
      ∑ m ∈ Icc 1 x, if d * d * m ≤ x ∧ Squarefree m then μ m else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdd : 0 < d * d := Nat.mul_pos hd1 hd1
    rw [M, ← Finset.sum_filter,
      ← Finset.sum_filter_of_ne (p := Squarefree) (fun m _ hm => moebius_ne_zero_iff_squarefree.mp hm)]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_div_iff_mul_le hdd]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right m hdd) h2⟩, by linarith [mul_comm m (d * d)], h3⟩
    · rintro ⟨⟨h1, _⟩, h2, h3⟩
      exact ⟨⟨h1, by linarith [mul_comm m (d * d)]⟩, h3⟩
  have step1 : ∑ d ∈ Icc 1 x, M (x / (d * d)) = ∑ q ∈ T, μ q.2 := by
    rw [Finset.sum_congr rfl inner, hT, Finset.sum_filter, Finset.sum_product]
  have step2 : ∑ q ∈ T, μ q.2 = ∑ n ∈ Icc 1 x, lam n := by
    refine Finset.sum_bij (fun q _ => q.1 * q.1 * q.2) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      obtain ⟨⟨⟨h1, _⟩, h3, _⟩, h5, _⟩ := hq
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos h1 h1) h3, h5⟩
    · intro q hq q' hq' he
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq hq'
      obtain ⟨h1, h2⟩ := sq_mul_sqfree_unique (by omega) (by omega) hq.2.2 hq'.2.2 he
      exact Prod.ext h1 h2
    · intro n hn
      have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
      obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn1
      have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
      have hbb : b * b * a = n := by rw [← hab]; ring
      refine ⟨(b, a), ?_, hbb⟩
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hb_le : b ≤ n := by
        rw [← hbb]
        calc b ≤ b * b := Nat.le_mul_of_pos_right b hb
          _ ≤ b * b * a := Nat.le_mul_of_pos_right _ ha
      have ha_le : a ≤ n := by
        rw [← hbb]
        exact Nat.le_mul_of_pos_left a (Nat.mul_pos hb hb)
      exact ⟨⟨⟨hb, by omega⟩, ha, by omega⟩, by omega, hsq⟩
    · intro q hq
      simp only [hT, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      exact (lam_sq_mul_sqfree (by omega) hq.2.2).symm
  rw [step1, step2, L]

/-- The Mertens bound implies the Liouville bound (elementary, via `L_eq_sum_M`). -/
theorem realBound_L_of_realBound_M (h : RealBound M) : RealBound L := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
    exact le_trans (abs_nonneg _) this
  set a : ℝ := 1 / 2 + ε with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  set f : ℕ → ℝ := fun d => ((d : ℝ) ^ (1 + 2 * ε))⁻¹ with hfdef
  have hf : Summable f := Real.summable_nat_rpow_inv.mpr (by linarith)
  have hf0 : ∀ d, 0 ≤ f d := fun d => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  refine ⟨C * ∑' d, f d, fun x hx => ?_⟩
  have hxR : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have per : ∀ d ∈ Icc 1 x, |(M (x / (d * d)) : ℝ)| ≤ C * (x : ℝ) ^ a * f d := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hfd : ((x : ℝ) / ((d : ℝ) * d)) ^ a = (x : ℝ) ^ a * f d := by
      rw [Real.div_rpow hxR (by positivity), div_eq_mul_inv, hfdef]
      congr 2
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hdR.le, ha]
      norm_num
      ring_nf
    rcases Nat.eq_zero_or_pos (x / (d * d)) with hq | hq
    · rw [hq, M_zero]
      simp only [Int.cast_zero, abs_zero]
      have := hf0 d
      positivity
    · have hqR : (((x / (d * d) : ℕ)) : ℝ) ≤ (x : ℝ) / ((d : ℝ) * d) := by
        have := Nat.cast_div_le (α := ℝ) (m := x) (n := d * d)
        simpa [Nat.cast_mul] using this
      calc |(M (x / (d * d)) : ℝ)| ≤ C * (((x / (d * d) : ℕ)) : ℝ) ^ a := hC _ hq
        _ ≤ C * ((x : ℝ) / ((d : ℝ) * d)) ^ a := by
            gcongr
        _ = C * (x : ℝ) ^ a * f d := by rw [hfd]; ring
  calc |(L x : ℝ)| = |∑ d ∈ Icc 1 x, (M (x / (d * d)) : ℝ)| := by
        rw [L_eq_sum_M]; push_cast; rfl
    _ ≤ ∑ d ∈ Icc 1 x, |(M (x / (d * d)) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 x, C * (x : ℝ) ^ a * f d := Finset.sum_le_sum per
    _ = C * (x : ℝ) ^ a * ∑ d ∈ Icc 1 x, f d := by rw [Finset.mul_sum]
    _ ≤ C * (x : ℝ) ^ a * ∑' d, f d := by
        gcongr
        exact hf.sum_le_tsum _ (fun i _ => hf0 i)
    _ = C * (∑' d, f d) * (x : ℝ) ^ a := by ring

/-- Conditional on Littlewood's Mertens criterion (hypothesis, not axiom):
RH implies the native Liouville statement. -/
theorem liouvilleNative_of_rh_of_mertensCriterion (h : MertensCriterion)
    (hRH : RiemannHypothesis) : LiouvilleNative :=
  liouvilleNative_iff_real.mpr (realBound_L_of_realBound_M (h.mp hRH))

/-! ## 8. The reverse rewriting: `M` is `L` summed over square shells with Möbius weights -/

/-- With `s` squarefree, `d² ∣ e² s` iff `d ∣ e` (countwise: `2a ≤ 2b + c`, `c ≤ 1` iff `a ≤ b`). -/
theorem sq_dvd_iff_dvd {d e s : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hs : Squarefree s) :
    d * d ∣ e * e * s ↔ d ∣ e := by
  have hs0 := hs.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hd hd) (mul_ne_zero (mul_ne_zero he he) hs0),
    ← Nat.factorization_le_iff_dvd hd he, Finsupp.le_def, Finsupp.le_def]
  simp only [Nat.factorization_mul (mul_ne_zero he he) hs0, Nat.factorization_mul he he,
    Nat.factorization_mul hd hd, Finsupp.add_apply]
  constructor
  · intro h p
    have h1 := h p
    have h2 := hs.natFactorization_le_one p
    omega
  · intro h p
    have h1 := h p
    omega

/-- Pointwise: `∑_{d² ∣ n} μ(d) lam(n/d²) = μ(n)` for `n ≥ 1`. -/
theorem sum_sq_moebius_lam (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ (Icc 1 n).filter (fun d => d * d ∣ n), μ d * lam (n / (d * d)) = μ n := by
  classical
  obtain ⟨s, e, hs0, he0, hes, hs⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hn' : n = e * e * s := by rw [← hes]; ring
  have he : e ≠ 0 := he0.ne'
  have hset : (Icc 1 n).filter (fun d => d * d ∣ n) = e.divisors := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd1, _⟩, hdd⟩
      rw [hn'] at hdd
      exact ⟨(sq_dvd_iff_dvd (by omega) he hs).mp hdd, he⟩
    · rintro ⟨hde, _⟩
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact he (zero_dvd_iff.mp hde)
      refine ⟨⟨Nat.one_le_iff_ne_zero.mpr hd0, ?_⟩, ?_⟩
      · calc d ≤ e := Nat.le_of_dvd he0 hde
          _ ≤ e * e * s := by
              calc e ≤ e * e := Nat.le_mul_of_pos_right e he0
                _ ≤ e * e * s := Nat.le_mul_of_pos_right _ hs0
          _ = n := hn'.symm
      · rw [hn']
        exact (sq_dvd_iff_dvd hd0 he hs).mpr hde
  rw [hset]
  have hterm : ∀ d ∈ e.divisors, μ d * lam (n / (d * d)) = μ d * μ s := by
    intro d hd
    obtain ⟨c, hc⟩ := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact he (by simpa using hc)
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact he (by simpa using hc)
    have hq : n / (d * d) = c * c * s := by
      rw [hn', hc, show d * c * (d * c) * s = (d * d) * (c * c * s) by ring]
      exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.pos_of_ne_zero hd0))
    rw [hq, lam_sq_mul_sqfree hc0 hs]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : ∑ d ∈ e.divisors, μ d = if e = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  rw [hsum]
  split_ifs with h1
  · subst h1
    rw [hn']
    simp
  · have hns : ¬ Squarefree n := by
      intro hsq
      have hu := hsq e (by rw [hn']; exact Dvd.intro s rfl)
      exact h1 (Nat.isUnit_iff.mp hu)
    rw [moebius_eq_zero_of_not_squarefree hns, zero_mul]

/-- `M(x) = ∑_{d ≥ 1} μ(d) L(⌊x/d²⌋)`. -/
theorem M_eq_sum_mu_L (x : ℕ) : M x = ∑ d ∈ Icc 1 x, μ d * L (x / (d * d)) := by
  classical
  set P := (Icc 1 x ×ˢ Icc 1 x).filter (fun q : ℕ × ℕ => q.1 * q.1 * q.2 ≤ x) with hP
  have inner : ∀ d ∈ Icc 1 x, μ d * L (x / (d * d)) =
      ∑ m ∈ Icc 1 x, if d * d * m ≤ x then μ d * lam m else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdd : 0 < d * d := Nat.mul_pos hd1 hd1
    rw [L, Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_div_iff_mul_le hdd]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, le_trans (Nat.le_mul_of_pos_right m hdd) h2⟩, by linarith [mul_comm m (d * d)]⟩
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, by linarith [mul_comm m (d * d)]⟩
  have step1 : ∑ d ∈ Icc 1 x, μ d * L (x / (d * d)) = ∑ q ∈ P, μ q.1 * lam q.2 := by
    rw [Finset.sum_congr rfl inner, hP, Finset.sum_filter, Finset.sum_product]
  have hmaps : ∀ q ∈ P, q.1 * q.1 * q.2 ∈ Icc 1 x := by
    intro q hq
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    obtain ⟨⟨⟨h1, _⟩, h3, _⟩, h5⟩ := hq
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos h1 h1) h3, h5⟩
  rw [step1, ← Finset.sum_fiberwise_of_maps_to hmaps, M]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 0 < n := (Finset.mem_Icc.mp hn).1
  have hnx : n ≤ x := (Finset.mem_Icc.mp hn).2
  rw [← sum_sq_moebius_lam n hn1]
  have fib : ∀ q ∈ P.filter (fun q : ℕ × ℕ => q.1 * q.1 * q.2 = n),
      1 ≤ q.1 ∧ 1 ≤ q.2 ∧ q.1 * q.1 * q.2 = n := by
    intro q hq
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    exact ⟨hq.1.1.1.1, hq.1.1.2.1, hq.2⟩
  refine Finset.sum_nbij' (fun d => (d, n / (d * d))) (fun q => q.1) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdn⟩, hdvd⟩ := hd
    have hdd : 0 < d * d := Nat.mul_pos hd1 hd1
    have hq1 : 0 < n / (d * d) := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) hdd
    have hqn : n / (d * d) ≤ n := Nat.div_le_self _ _
    have hmul : d * d * (n / (d * d)) = n := Nat.mul_div_cancel' hdvd
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨⟨hd1, by omega⟩, hq1, by omega⟩, by omega⟩, hmul⟩
  · intro q hq
    obtain ⟨h1, h3, h6⟩ := fib q hq
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨h1, ?_⟩, ⟨q.2, h6.symm⟩⟩
    rw [← h6]
    calc q.1 ≤ q.1 * q.1 := Nat.le_mul_of_pos_right _ h1
      _ ≤ q.1 * q.1 * q.2 := Nat.le_mul_of_pos_right _ h3
  · intro d _
    rfl
  · intro q hq
    obtain ⟨h1, _, h6⟩ := fib q hq
    have : n / (q.1 * q.1) = q.2 := by
      rw [← h6]
      exact Nat.mul_div_cancel_left _ (Nat.mul_pos h1 h1)
    simp [this]
  · intro d _
    rfl

/-- The Liouville bound implies the Mertens bound (elementary, via `M_eq_sum_mu_L`). -/
theorem realBound_M_of_realBound_L (h : RealBound L) : RealBound M := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  have hC0 : 0 ≤ C := by
    have := hC 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at this
    exact le_trans (abs_nonneg _) this
  set a : ℝ := 1 / 2 + ε with ha
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  set f : ℕ → ℝ := fun d => ((d : ℝ) ^ (1 + 2 * ε))⁻¹ with hfdef
  have hf : Summable f := Real.summable_nat_rpow_inv.mpr (by linarith)
  have hf0 : ∀ d, 0 ≤ f d := fun d => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  refine ⟨C * ∑' d, f d, fun x hx => ?_⟩
  have hxR : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have per : ∀ d ∈ Icc 1 x, |((μ d * L (x / (d * d)) : ℤ) : ℝ)| ≤ C * (x : ℝ) ^ a * f d := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
    have hfd : ((x : ℝ) / ((d : ℝ) * d)) ^ a = (x : ℝ) ^ a * f d := by
      rw [Real.div_rpow hxR (by positivity), div_eq_mul_inv, hfdef]
      congr 2
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hdR.le, ha]
      norm_num
      ring_nf
    have hL : |(L (x / (d * d)) : ℝ)| ≤ C * (x : ℝ) ^ a * f d := by
      rcases Nat.eq_zero_or_pos (x / (d * d)) with hq | hq
      · rw [hq, L_zero]
        simp only [Int.cast_zero, abs_zero]
        have := hf0 d
        positivity
      · have hqR : (((x / (d * d) : ℕ)) : ℝ) ≤ (x : ℝ) / ((d : ℝ) * d) := by
          have := Nat.cast_div_le (α := ℝ) (m := x) (n := d * d)
          simpa [Nat.cast_mul] using this
        calc |(L (x / (d * d)) : ℝ)| ≤ C * (((x / (d * d) : ℕ)) : ℝ) ^ a := hC _ hq
          _ ≤ C * ((x : ℝ) / ((d : ℝ) * d)) ^ a := by gcongr
          _ = C * (x : ℝ) ^ a * f d := by rw [hfd]; ring
    rw [Int.cast_mul, abs_mul]
    calc |((μ d : ℤ) : ℝ)| * |(L (x / (d * d)) : ℝ)| ≤ 1 * |(L (x / (d * d)) : ℝ)| := by
          gcongr
      _ ≤ C * (x : ℝ) ^ a * f d := by rw [one_mul]; exact hL
  calc |(M x : ℝ)| = |∑ d ∈ Icc 1 x, ((μ d * L (x / (d * d)) : ℤ) : ℝ)| := by
        rw [M_eq_sum_mu_L]; push_cast; rfl
    _ ≤ ∑ d ∈ Icc 1 x, |((μ d * L (x / (d * d)) : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Icc 1 x, C * (x : ℝ) ^ a * f d := Finset.sum_le_sum per
    _ = C * (x : ℝ) ^ a * ∑ d ∈ Icc 1 x, f d := by rw [Finset.mul_sum]
    _ ≤ C * (x : ℝ) ^ a * ∑' d, f d := by
        gcongr
        exact hf.sum_le_tsum _ (fun i _ => hf0 i)
    _ = C * (∑' d, f d) * (x : ℝ) ^ a := by ring

/-- The Liouville and Mertens bounds are equivalent (both directions elementary). -/
theorem realBound_L_iff_M : RealBound L ↔ RealBound M :=
  ⟨realBound_M_of_realBound_L, realBound_L_of_realBound_M⟩

/-- The two native integer statements are equivalent. -/
theorem liouvilleNative_iff_mertensNative : LiouvilleNative ↔ MertensNative := by
  rw [liouvilleNative_iff_real, mertensNative_iff_real]
  exact realBound_L_iff_M

/-- Littlewood's Mertens criterion implies the Liouville criterion. -/
theorem liouvilleCriterion_of_mertensCriterion (h : MertensCriterion) : LiouvilleCriterion :=
  h.trans realBound_L_iff_M.symm

/-- MAIN (conditional): if Littlewood's criterion `RH ↔ M(x) = O(x^(1/2+ε))` holds, then RH is
equivalent to the native statement about labels and parities of moves:
for every `k ≥ 1` there is `C` with `(E(x) - O(x))^(2k) ≤ C·x^(k+2)` for all `x`. -/
theorem rh_iff_liouvilleNative_of_mertensCriterion (h : MertensCriterion) :
    RiemannHypothesis ↔ LiouvilleNative :=
  rh_iff_liouvilleNative_of_criterion (liouvilleCriterion_of_mertensCriterion h)

end RH.F001Bwd

/-! ## Axiom audit (output saved in `RH/F001BwdNative.axioms.txt`) -/

#print axioms RH.F001Bwd.counts_mul
#print axioms RH.F001Bwd.dvd_iff_counts_le
#print axioms RH.F001Bwd.le_iff_weighted_counts
#print axioms RH.F001Bwd.moves_mul
#print axioms RH.F001Bwd.lam_mul
#print axioms RH.F001Bwd.lam_branch_indep
#print axioms RH.F001Bwd.moebius_branch_indep
#print axioms RH.F001Bwd.sigma_branch_depends
#print axioms RH.F001Bwd.L_eq_even_sub_odd
#print axioms RH.F001Bwd.native_iff_real
#print axioms RH.F001Bwd.sigma_native
#print axioms RH.F001Bwd.lagarias_at_one
#print axioms RH.F001Bwd.sq_mul_sqfree_unique
#print axioms RH.F001Bwd.L_eq_sum_M
#print axioms RH.F001Bwd.sum_sq_moebius_lam
#print axioms RH.F001Bwd.M_eq_sum_mu_L
#print axioms RH.F001Bwd.realBound_L_iff_M
#print axioms RH.F001Bwd.liouvilleNative_iff_mertensNative
#print axioms RH.F001Bwd.liouvilleCriterion_of_mertensCriterion
#print axioms RH.F001Bwd.rh_iff_liouvilleNative_of_mertensCriterion
