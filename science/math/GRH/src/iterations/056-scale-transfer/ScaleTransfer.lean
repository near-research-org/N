import NoPriors

open Finset ArithmeticFunction

namespace ScaleTransfer

theorem liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  norm_num

theorem liouville_two_mul (n : ℕ) : liouville (2 * n) = -liouville n := by
  rw [liouville_apply_mul, liouville_prime Nat.prime_two]
  ring

theorem walk_succ (N : ℕ) : NoPriors.L (N + 1) = NoPriors.L N + liouville (N + 1) := by
  unfold NoPriors.L
  rw [sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

theorem dyadic_split (N : ℕ) :
    NoPriors.L (2 * N) + NoPriors.L N =
      ∑ i ∈ range N, liouville (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      walk_succ, walk_succ, walk_succ, sum_range_succ]
    rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega, liouville_two_mul]
    linarith

theorem fourfold_transfer (N : ℕ) :
    NoPriors.L (4 * N) = NoPriors.L N +
      ∑ i ∈ Ico N (2 * N), liouville (2 * i + 1) := by
  rw [sum_Ico_eq_sub _ (by omega : N ≤ 2 * N)]
  have h₁ := dyadic_split N
  have h₂ := dyadic_split (2 * N)
  rw [show 2 * (2 * N) = 4 * N by omega] at h₂
  linarith

theorem negative_divisor_of_two_primes {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hx : x ∣ p * q)
    (hneg : liouville x = -1) : x = p ∨ x = q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  rcases hp.eq_one_or_self_of_dvd a ha with rfl | rfl <;>
    rcases hq.eq_one_or_self_of_dvd b hb with rfl | rfl
  · norm_num [liouville_apply_one] at hneg
  · exact Or.inr (one_mul _)
  · exact Or.inl (mul_one _)
  · rw [liouville_apply_mul, liouville_prime hp, liouville_prime hq] at hneg
    norm_num at hneg

theorem top_semiprime_neighbor {N p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlarge : N < 2 * (p * q))
    (hx : x ∈ Icc 1 N) (hneg : liouville x = -1)
    (hmove : x ∣ p * q ∨ p * q ∣ x) : x = p ∨ x = q := by
  rcases hmove with h | ⟨c, rfl⟩
  · exact negative_divisor_of_two_primes hp hq h hneg
  · have hc0 : c ≠ 0 := by
      intro h
      simp [h] at hx
    have hc1 : c ≠ 1 := by
      intro h
      rw [h, mul_one, liouville_apply_mul, liouville_prime hp,
        liouville_prime hq] at hneg
      norm_num at hneg
    have hc : 2 ≤ c := by omega
    have hh := Nat.mul_le_mul_left (p * q) hc
    have hxN := (mem_Icc.mp hx).2
    omega

theorem prime_products_injective (A B : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime)
    (hdis : Disjoint A B) :
    Set.InjOn (fun t : ℕ × ℕ => t.1 * t.2) ↑(A ×ˢ B) := by
  intro t ht u hu heq
  change t.1 * t.2 = u.1 * u.2 at heq
  obtain ⟨hpA, hqB⟩ := mem_product.mp ht
  obtain ⟨hrA, hsB⟩ := mem_product.mp hu
  have hdiv : t.1 ∣ u.1 * u.2 := heq ▸ dvd_mul_right t.1 t.2
  have hfirst : t.1 = u.1 := by
    rcases (hA t.1 hpA).dvd_mul.mp hdiv with h | h
    · rcases (hA u.1 hrA).eq_one_or_self_of_dvd t.1 h with h | h
      · exact False.elim ((hA t.1 hpA).ne_one h)
      · exact h
    · rcases (hB u.2 hsB).eq_one_or_self_of_dvd t.1 h with h | h
      · exact False.elim ((hA t.1 hpA).ne_one h)
      · exact False.elim ((disjoint_left.mp hdis) hpA (h ▸ hsB))
  have hsecond : t.2 = u.2 := by
    rw [← hfirst] at heq
    exact Nat.eq_of_mul_eq_mul_left (hA t.1 hpA).pos heq
  exact Prod.ext hfirst hsecond

theorem positive_divisibility_obstruction (N : ℕ) (A B : Finset ℕ)
    (hA : ∀ p ∈ A, p.Prime) (hB : ∀ q ∈ B, q.Prime)
    (hdis : Disjoint A B)
    (hsize : ∀ p ∈ A, ∀ q ∈ B, p * q ≤ N ∧ N < 2 * (p * q))
    (σ : ℕ → ℕ)
    (hmaps : ∀ n ∈ Icc 1 N, σ n ∈ Icc 1 N)
    (hinv : ∀ n ∈ Icc 1 N, σ (σ n) = n)
    (hsign : ∀ n ∈ Icc 1 N, σ n ≠ n → liouville (σ n) = -liouville n)
    (hmove : ∀ n ∈ Icc 1 N, σ n ≠ n → σ n ∣ n ∨ n ∣ σ n) :
    A.card * B.card ≤
      ((Icc 1 N).filter (fun n => liouville n = 1 ∧ σ n = n)).card + A.card + B.card := by
  classical
  let X := (A ×ˢ B).image (fun t => t.1 * t.2)
  have hX : ∀ n ∈ X, n ∈ Icc 1 N ∧ liouville n = 1 := by
    intro n hn
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hn
    obtain ⟨hpA, hqB⟩ := mem_product.mp hpq
    refine ⟨mem_Icc.mpr ⟨Nat.mul_pos (hA p hpA).pos (hB q hqB).pos,
      (hsize p hpA q hqB).1⟩, ?_⟩
    rw [liouville_apply_mul, liouville_prime (hA p hpA), liouville_prime (hB q hqB)]
    norm_num
  have hland : ∀ n ∈ X.filter (fun n => σ n ≠ n), σ n ∈ A ∪ B := by
    intro n hn
    obtain ⟨hnX, hne⟩ := mem_filter.mp hn
    have hnI := (hX n hnX).1
    have hneg : liouville (σ n) = -1 := by rw [hsign n hnI hne, (hX n hnX).2]
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.mp hnX
    obtain ⟨hpA, hqB⟩ := mem_product.mp hpq
    rcases top_semiprime_neighbor (hA p hpA) (hB q hqB)
      (hsize p hpA q hqB).2 (hmaps _ hnI) hneg (hmove _ hnI hne) with h | h
    · rw [h]
      exact mem_union_left _ hpA
    · rw [h]
      exact mem_union_right _ hqB
  have hinj : Set.InjOn σ ↑(X.filter (fun n => σ n ≠ n)) := by
    intro n hn m hm heq
    calc
      n = σ (σ n) := (hinv n (hX n (mem_filter.mp hn).1).1).symm
      _ = σ (σ m) := congrArg σ heq
      _ = m := hinv m (hX m (mem_filter.mp hm).1).1
  have hmoved : (X.filter (fun n => σ n ≠ n)).card ≤ A.card + B.card :=
    (card_le_card_of_injOn σ hland hinj).trans (card_union_le A B)
  have hfixed : (X.filter (fun n => σ n = n)).card ≤
      ((Icc 1 N).filter (fun n => liouville n = 1 ∧ σ n = n)).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hnX, heq⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(hX n hnX).1, (hX n hnX).2, heq⟩
  have hcard : X.card = A.card * B.card := by
    rw [show X = (A ×ˢ B).image (fun t => t.1 * t.2) from rfl,
      card_image_of_injOn (prime_products_injective A B hA hB hdis), card_product]
  have hsplit := card_filter_add_card_filter_not (s := X) (fun n => σ n = n)
  simp only [ne_eq] at hmoved
  omega

theorem upper_quarter_products {X p q : ℕ}
    (hp : 3 * X < 4 * p) (hpX : p ≤ X)
    (hq : 3 * X < 4 * q) (hqX : q ≤ X) :
    p * q ≤ X ^ 2 ∧ X ^ 2 < 2 * (p * q) := by
  constructor
  · simpa [pow_two] using Nat.mul_le_mul hpX hqX
  · have hprod := mul_lt_mul hp (le_of_lt hq) (by omega : 0 < 3 * X)
      (by omega : 0 ≤ 4 * p)
    nlinarith

theorem scale_budget_iterate (B : ℕ → ℝ) (C : ℝ)
    (hstep : ∀ j : ℕ, B (4 ^ (j + 1)) ≤ 2 * B (4 ^ j) + C * 2 ^ j) :
    ∀ j : ℕ, B (4 ^ j) ≤ (2 : ℝ) ^ j * (B 1 + j * C / 2) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      B (4 ^ (j + 1)) ≤ 2 * B (4 ^ j) + C * 2 ^ j := hstep j
      _ ≤ 2 * ((2 : ℝ) ^ j * (B 1 + j * C / 2)) + C * 2 ^ j := by linarith
      _ = (2 : ℝ) ^ (j + 1) * (B 1 + (↑(j + 1) : ℝ) * C / 2) := by
        rw [pow_succ]
        push_cast
        ring

theorem scale_budget_iterate_slack (B : ℕ → ℝ) {q C : ℝ}
    (hq : 2 < q) (hC : 0 ≤ C)
    (hstep : ∀ j : ℕ, B (4 ^ (j + 1)) ≤ q * B (4 ^ j) + C * 2 ^ j) :
    ∀ j : ℕ, B (4 ^ j) ≤ (B 1 + C / (q - 2)) * q ^ j := by
  let E := C / (q - 2)
  have hE : (q - 2) * E = C := by
    dsimp [E]
    field_simp [ne_of_gt (sub_pos.mpr hq)]
  have hE0 : 0 ≤ E := div_nonneg hC (by linarith)
  have hsharp : ∀ j : ℕ,
      B (4 ^ j) ≤ (B 1 + E) * q ^ j - E * (2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        B (4 ^ (j + 1)) ≤ q * B (4 ^ j) + C * 2 ^ j := hstep j
        _ ≤ q * ((B 1 + E) * q ^ j - E * (2 : ℝ) ^ j) + C * 2 ^ j := by
          gcongr
        _ = (B 1 + E) * q ^ (j + 1) - E * (2 : ℝ) ^ (j + 1) := by
          rw [pow_succ, pow_succ, ← hE]
          ring
  intro j
  exact (hsharp j).trans (sub_le_self _ (mul_nonneg hE0 (by positivity)))

#print axioms fourfold_transfer
#print axioms positive_divisibility_obstruction
#print axioms upper_quarter_products
#print axioms scale_budget_iterate
#print axioms scale_budget_iterate_slack

end ScaleTransfer
