import Stacking

/-! # 050 / inventor: new exact identities for the glyph walk

* `split_fold`: turn the directions glyph by glyph (any completely multiplicative ±1
  pattern `w`); then `w` composed with `w·λ` is still the see-through indicator.
  The fold `λ * 1 = squares` (041) is the case `w = 1`. With `w = λ_A`, the direction
  counted only on a set `A` of glyphs, it reads `λ_A * λ_{Aᶜ} = squares`.
* `liouville_mul_classWord`: the inverse of λ is the class indicator |μ|.
* `class_dilation`: Σ_{d ≤ N, d squarefree} L(N/d) = 1.
* `dilation_iff`: every exact dilation identity for the walk has the form c = |μ| * e.
* `prime_dilation`: Σ_{n ≤ N} ω(n) λ(n) = − Σ_{p ≤ N} L(N/p).
-/

open ArithmeticFunction Finset

namespace Inventor

/-- Twisting by a completely multiplicative `w` distributes over composition. -/
theorem twist_mul (w : ArithmeticFunction ℤ) (hw : ∀ m n, w (m * n) = w m * w n)
    (f g : ArithmeticFunction ℤ) :
    (pmul w f) * (pmul w g) = pmul w (f * g) := by
  ext n
  rw [pmul_apply, mul_apply, mul_apply, mul_sum]
  refine sum_congr rfl fun x hx => ?_
  rw [pmul_apply, pmul_apply, ← (Nat.mem_divisorsAntidiagonal.mp hx).1, hw]
  ring

/-- **Split fold.** For any completely multiplicative `w` with `w n = ±1` on nonzero `n`
(a glyph-by-glyph choice of direction), `w * (w·λ)` is the see-through indicator. -/
theorem split_fold (w : ArithmeticFunction ℤ) (hw : ∀ m n, w (m * n) = w m * w n)
    (hu : ∀ n, n ≠ 0 → w n * w n = 1) :
    w * (pmul w liouville) = seeThrough := by
  have hw1 : pmul w (zeta : ArithmeticFunction ℤ) = w := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp
  calc w * pmul w liouville = pmul w (zeta : ArithmeticFunction ℤ) * pmul w liouville := by rw [hw1]
    _ = pmul w ((zeta : ArithmeticFunction ℤ) * liouville) := twist_mul w hw _ _
    _ = pmul w seeThrough := by rw [mul_comm, fold_eq_seeThrough]
    _ = seeThrough := by
      ext n
      rw [pmul_apply, seeThrough_apply]
      split_ifs with h
      · obtain ⟨hn, r, rfl⟩ := h
        have hr : r ≠ 0 := by rintro rfl; simp at hn
        rw [hw, hu r hr, one_mul]
      · simp

/-- Summed split fold: Σ_{d ≤ N} w(d) · W(N/d) = ⌊√N⌋, where W is the walk of `w·λ`. -/
theorem split_fold_walk (w : ArithmeticFunction ℤ) (hw : ∀ m n, w (m * n) = w m * w n)
    (hu : ∀ n, n ≠ 0 → w n * w n = 1) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, w d * ∑ m ∈ Ioc 0 (N / d), w m * liouville m = Nat.sqrt N := by
  have h := sum_Ioc_mul_eq_sum_sum w (pmul w liouville) N
  rw [split_fold w hw hu] at h
  simp only [pmul_apply] at h
  rw [← h]
  simp_rw [seeThrough_apply]
  rw [← sum_filter, squares_Ioc, sum_image (fun a _ b _ hab => Nat.mul_self_inj.mp hab)]
  simp

/-! ## The class indicator inverts the direction -/

/-- Class-only (squarefree) words: |μ|. -/
def classWord : ArithmeticFunction ℤ :=
  ⟨fun n => if Squarefree n then 1 else 0, by simp⟩

theorem classWord_apply (n : ℕ) : classWord n = if Squarefree n then 1 else 0 := rfl

/-- |μ| = λ · μ pointwise. -/
theorem classWord_eq_pmul : classWord = pmul liouville moebius := by
  ext n
  rw [pmul_apply, classWord_apply]
  by_cases h : Squarefree n
  · rw [ite_eq_left_iff.mpr (fun h' => absurd h h'), liouville_apply h.ne_zero, moebius_apply_of_squarefree h, ← pow_add,
      ← two_mul, pow_mul]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h), moebius_eq_zero_of_not_squarefree h, mul_zero]

/-- **λ⁻¹ = |μ|.** Composing the directions with the class words leaves only the blank. -/
theorem liouville_mul_classWord : liouville * classWord = 1 := by
  have hw : ∀ m n, liouville (m * n) = liouville m * liouville n := liouville_apply_mul
  have hl : pmul liouville (zeta : ArithmeticFunction ℤ) = liouville := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp
  rw [classWord_eq_pmul]
  calc liouville * pmul liouville moebius
      = pmul liouville (zeta : ArithmeticFunction ℤ) * pmul liouville moebius := by rw [hl]
    _ = pmul liouville ((zeta : ArithmeticFunction ℤ) * moebius) := twist_mul _ hw _ _
    _ = 1 := by
      rw [coe_zeta_mul_moebius]
      ext n
      rw [pmul_apply]
      by_cases h : n = 1
      · subst h; simp [liouville_apply_one]
      · rw [one_apply_ne h, mul_zero]

/-- **Class dilation.** Σ_{d ≤ N, d squarefree} L(N / d) = 1 for N ≥ 1. -/
theorem class_dilation (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ (Ioc 0 N).filter Squarefree, ∑ m ∈ Ioc 0 (N / d), liouville m = 1 := by
  have h := sum_Ioc_mul_eq_sum_sum classWord liouville N
  rw [mul_comm classWord liouville, liouville_mul_classWord] at h
  simp_rw [classWord_apply, ite_mul, one_mul, zero_mul] at h
  rw [← sum_filter] at h
  rw [← h, sum_eq_single 1]
  · simp
  · intro b _ hb; rw [one_apply_ne hb]
  · intro h1; exact absurd (by simp; omega) h1

/-- **Every exact dilation identity is a class stacking.** Σ_d c(d) L(N/d) has
increments `e = λ * c`, and `λ * c = e` holds exactly when `c = |μ| * e`. -/
theorem dilation_iff (c e : ArithmeticFunction ℤ) :
    liouville * c = e ↔ c = classWord * e := by
  constructor
  · rintro rfl
    rw [← mul_assoc, mul_comm classWord, liouville_mul_classWord, one_mul]
  · rintro rfl
    rw [← mul_assoc, liouville_mul_classWord, one_mul]

theorem dilation_walk (c : ArithmeticFunction ℤ) (N : ℕ) :
    ∑ d ∈ Ioc 0 N, c d * ∑ m ∈ Ioc 0 (N / d), liouville m =
      ∑ n ∈ Ioc 0 N, (liouville * c) n := by
  rw [mul_comm, sum_Ioc_mul_eq_sum_sum]

/-! ## The walk at the prime dilations -/

/-- The glyph indicator: 1 on primes. -/
def glyphWord : ArithmeticFunction ℤ :=
  ⟨fun n => if n.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩

theorem glyphWord_apply (n : ℕ) : glyphWord n = if n.Prime then 1 else 0 := rfl

theorem omega_eq_card (n : ℕ) : cardDistinctFactors n = n.primeFactors.card := by
  rw [cardDistinctFactors_apply, ← List.card_toFinset, Nat.toFinset_factors]

theorem glyphWord_mul_liouville (n : ℕ) :
    (glyphWord * liouville) n = -((cardDistinctFactors n : ℤ) * liouville n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => glyphWord a * liouville b)]
  simp_rw [glyphWord_apply, ite_mul, one_mul, zero_mul]
  rw [← sum_filter]
  have hf : n.divisors.filter Nat.Prime = n.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_divisors, Nat.mem_primeFactors]
    tauto
  have hterm : ∀ p ∈ n.primeFactors, liouville (n / p) = -liouville n := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    conv_rhs => rw [← Nat.mul_div_cancel' hdvd]
    rw [liouville_apply_mul, liouville_apply hpp.ne_zero, cardFactors_apply_prime hpp]
    ring
  rw [hf, sum_congr rfl hterm, sum_const, omega_eq_card]
  simp

/-- **Prime dilation.** Σ_{n ≤ N} ω(n)·λ(n) = − Σ_{p ≤ N} L(N/p). -/
theorem prime_dilation (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (cardDistinctFactors n : ℤ) * liouville n =
      -∑ p ∈ (Ioc 0 N).filter Nat.Prime, ∑ m ∈ Ioc 0 (N / p), liouville m := by
  have h := sum_Ioc_mul_eq_sum_sum glyphWord liouville N
  simp_rw [glyphWord_mul_liouville, glyphWord_apply, ite_mul, one_mul, zero_mul] at h
  rw [← sum_filter, sum_neg_distrib] at h
  rw [← h, neg_neg]

/-! ## Directions counted on a set of glyphs -/

/-- The number of glyphs of `n` lying in `A` (with repetition). -/
def countOn (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) : ℕ :=
  n.factorization.sum fun p k => if p ∈ A then k else 0

/-- `λ_A`: the direction of a word counted only on the glyphs in `A`. -/
def dirOn (A : Set ℕ) [DecidablePred (· ∈ A)] : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (-1) ^ countOn A n, by simp⟩

theorem countOn_mul (A : Set ℕ) [DecidablePred (· ∈ A)] {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    countOn A (m * n) = countOn A m + countOn A n := by
  unfold countOn
  rw [Nat.factorization_mul hm hn, Finsupp.sum_add_index']
  · intro p; simp
  · intro p a b; split_ifs <;> simp

theorem dirOn_mul (A : Set ℕ) [DecidablePred (· ∈ A)] (m n : ℕ) :
    dirOn A (m * n) = dirOn A m * dirOn A n := by
  show (if m * n = 0 then 0 else (-1 : ℤ) ^ countOn A (m * n)) =
    (if m = 0 then 0 else (-1) ^ countOn A m) * (if n = 0 then 0 else (-1) ^ countOn A n)
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn, countOn_mul A hm hn, pow_add]

theorem dirOn_sq (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) (hn : n ≠ 0) :
    dirOn A n * dirOn A n = 1 := by
  show (if n = 0 then 0 else (-1 : ℤ) ^ countOn A n) * (if n = 0 then 0 else (-1) ^ countOn A n) = 1
  rw [if_neg hn, ← pow_add, ← two_mul, pow_mul]; norm_num

/-- Turning λ by `λ_A` gives the direction on the other glyphs: `λ_A · λ = λ_{Aᶜ}`. -/
theorem dirOn_pmul_liouville (A : Set ℕ) [DecidablePred (· ∈ A)] :
    pmul (dirOn A) liouville = dirOn Aᶜ := by
  ext n
  rw [pmul_apply]
  show (if n = 0 then 0 else (-1 : ℤ) ^ countOn A n) * liouville n =
    if n = 0 then 0 else (-1) ^ countOn Aᶜ n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [if_neg hn, if_neg hn, liouville_apply hn, ← pow_add]
  have : countOn A n + cardFactors n = countOn Aᶜ n + 2 * countOn A n := by
    unfold countOn
    rw [cardFactors_eq_sum_factorization]
    simp only [Finsupp.sum]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p ∈ A <;> simp [hp] <;> ring
  rw [this, pow_add, pow_mul]; norm_num

/-- **Split fold for a set of glyphs.** For every set `A` of glyphs,
`λ_A * λ_{Aᶜ}` is the see-through indicator: Σ_{d | n} λ_A(d) λ_{Aᶜ}(n/d) = [n = UU]. -/
theorem split_fold_set (A : Set ℕ) [DecidablePred (· ∈ A)] :
    dirOn A * dirOn Aᶜ = seeThrough := by
  rw [← dirOn_pmul_liouville]
  exact split_fold _ (dirOn_mul A) (dirOn_sq A)

/-- Summed: Σ_{d ≤ N} λ_A(d) · W_{Aᶜ}(N/d) = ⌊√N⌋. -/
theorem split_fold_set_walk (A : Set ℕ) [DecidablePred (· ∈ A)] (N : ℕ) :
    ∑ d ∈ Ioc 0 N, dirOn A d * ∑ m ∈ Ioc 0 (N / d), dirOn Aᶜ m = Nat.sqrt N := by
  rw [← sum_Ioc_mul_eq_sum_sum, split_fold_set]
  simp_rw [seeThrough_apply]
  rw [← sum_filter, squares_Ioc, sum_image (fun a _ b _ hab => Nat.mul_self_inj.mp hab)]
  simp

end Inventor

#print axioms Inventor.split_fold
#print axioms Inventor.split_fold_walk
#print axioms Inventor.liouville_mul_classWord
#print axioms Inventor.class_dilation
#print axioms Inventor.dilation_iff
#print axioms Inventor.dilation_walk
#print axioms Inventor.prime_dilation
#print axioms Inventor.dirOn_pmul_liouville
#print axioms Inventor.split_fold_set
#print axioms Inventor.split_fold_set_walk
