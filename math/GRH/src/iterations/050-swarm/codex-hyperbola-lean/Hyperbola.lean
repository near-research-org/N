import ClassBound

open ArithmeticFunction Finset NoPriors

namespace GlyphHyperbola

variable {R : Type*} [CommRing R]

theorem one_factor_small {N a b : ℕ} (h : a * b ≤ N) :
    a ≤ Nat.sqrt N ∨ b ≤ Nat.sqrt N := by
  rcases le_total a b with hab | hba
  · exact Or.inl (Nat.le_sqrt.mpr ((Nat.mul_le_mul_left a hab).trans h))
  · exact Or.inr (Nat.le_sqrt.mpr ((Nat.mul_le_mul_right b hba).trans h))

theorem left_strip_sum (f g : ℕ → R) (K N : ℕ) :
    (∑ x ∈ (Ioc 0 K ×ˢ Ioc 0 N).filter (fun x => x.1 * x.2 ≤ N), f x.1 * g x.2) =
      ∑ a ∈ Ioc 0 K, f a * ∑ b ∈ Ioc 0 (N / a), g b := by
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := (mem_Ioc.mp ha).1
  have hf : (Ioc 0 N).filter (fun b => a * b ≤ N) = Ioc 0 (N / a) := by
    ext b
    simp only [mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨hb0, _⟩, hmul⟩
      exact ⟨hb0, (Nat.le_div_iff_mul_le ha0).mpr (by simpa [mul_comm] using hmul)⟩
    · rintro ⟨hb0, hb⟩
      exact ⟨⟨hb0, hb.trans (Nat.div_le_self N a)⟩,
        by simpa [mul_comm] using (Nat.le_div_iff_mul_le ha0).mp hb⟩
  rw [← hf, mul_sum, sum_filter]

theorem right_strip_sum (f g : ℕ → R) (K N : ℕ) :
    (∑ x ∈ (Ioc 0 N ×ˢ Ioc 0 K).filter (fun x => x.1 * x.2 ≤ N), f x.1 * g x.2) =
      ∑ b ∈ Ioc 0 K, g b * ∑ a ∈ Ioc 0 (N / b), f a := by
  rw [sum_filter, sum_product, sum_comm]
  have h := left_strip_sum g f K N
  rw [sum_filter, sum_product] at h
  simpa only [mul_comm] using h

theorem convolution_hyperbola (f g : ArithmeticFunction R) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (f * g) n) =
      (∑ a ∈ Ioc 0 (Nat.sqrt N), f a * ∑ b ∈ Ioc 0 (N / a), g b) +
      (∑ b ∈ Ioc 0 (Nat.sqrt N), g b * ∑ a ∈ Ioc 0 (N / b), f a) -
      (∑ a ∈ Ioc 0 (Nat.sqrt N), f a) * (∑ b ∈ Ioc 0 (Nat.sqrt N), g b) := by
  let S := Nat.sqrt N
  let H := (Ioc 0 N ×ˢ Ioc 0 N).filter (fun x => x.1 * x.2 ≤ N)
  let A := (Ioc 0 S ×ˢ Ioc 0 N).filter (fun x => x.1 * x.2 ≤ N)
  let B := (Ioc 0 N ×ˢ Ioc 0 S).filter (fun x => x.1 * x.2 ≤ N)
  have hs : S ≤ N := Nat.sqrt_le_self N
  have hu : A ∪ B = H := by
    ext x
    simp only [A, B, H, mem_union, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro (⟨⟨ha, hb⟩, hh⟩ | ⟨⟨ha, hb⟩, hh⟩)
      · exact ⟨⟨⟨ha.1, ha.2.trans hs⟩, hb⟩, hh⟩
      · exact ⟨⟨ha, ⟨hb.1, hb.2.trans hs⟩⟩, hh⟩
    · rintro ⟨⟨ha, hb⟩, hh⟩
      rcases one_factor_small hh with hsa | hsb
      · exact Or.inl ⟨⟨⟨ha.1, hsa⟩, hb⟩, hh⟩
      · exact Or.inr ⟨⟨ha, ⟨hb.1, hsb⟩⟩, hh⟩
  have hi : A ∩ B = Ioc 0 S ×ˢ Ioc 0 S := by
    ext x
    simp only [A, B, mem_inter, mem_filter, mem_product, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨ha, _⟩, _⟩, ⟨⟨_, hb⟩, _⟩⟩
      exact ⟨ha, hb⟩
    · rintro ⟨ha, hb⟩
      have hm : x.1 * x.2 ≤ N := (Nat.mul_le_mul ha.2 hb.2).trans (Nat.sqrt_le N)
      exact ⟨⟨⟨ha, ⟨hb.1, hb.2.trans hs⟩⟩, hm⟩,
        ⟨⟨⟨ha.1, ha.2.trans hs⟩, hb⟩, hm⟩⟩
  have hsum := sum_union_inter (s₁ := A) (s₂ := B) (f := fun x => f x.1 * g x.2)
  rw [hu, hi, sum_product] at hsum
  have hc : (∑ a ∈ Ioc 0 S, ∑ b ∈ Ioc 0 S, f a * g b) =
      (∑ a ∈ Ioc 0 S, f a) * (∑ b ∈ Ioc 0 S, g b) := by
    rw [sum_mul]
    simp_rw [mul_sum]
  rw [hc] at hsum
  have hA := left_strip_sum (fun n => f n) (fun n => g n) S N
  have hB := right_strip_sum (fun n => f n) (fun n => g n) S N
  rw [hA, hB] at hsum
  rw [sum_Ioc_mul_eq_sum_prod_filter]
  change (∑ x ∈ H, f x.1 * g x.2) = _
  exact eq_sub_of_add_eq hsum

theorem moebius_floor_sum (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Ioc 0 N, (moebius d : ℤ) * (N / d : ℕ)) = 1 := by
  rw [← sum_Ioc_mul_zeta_eq_sum, moebius_mul_coe_zeta]
  simp [one_apply, hN]

theorem sum_zeta_int (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (zeta : ArithmeticFunction ℤ) n) = N := by
  simp_rw [natCoe_apply]
  exact_mod_cast sum_Ioc_zeta N

theorem sum_seeThrough (N : ℕ) :
    (∑ n ∈ Ioc 0 N, seeThrough n) = Nat.sqrt N := by
  rw [← fold_eq_seeThrough]
  simp_rw [coe_mul_zeta_apply]
  rw [← Icc_one_eq_Ioc]
  exact folded_walk_eq_sqrt N

theorem sum_liouville (N : ℕ) : (∑ n ∈ Ioc 0 N, liouville n) = L N := by
  rw [L, Icc_one_eq_Ioc]

theorem sum_moebius (N : ℕ) : (∑ n ∈ Ioc 0 N, moebius n) = M N := by
  rw [M, Icc_one_eq_Ioc]

theorem sum_zeta_mul (F : ℕ → ℤ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, (zeta : ArithmeticFunction ℤ) n * F n) = ∑ n ∈ Ioc 0 N, F n := by
  refine sum_congr rfl fun n hn => ?_
  have hn0 : n ≠ 0 := (mem_Ioc.mp hn).1.ne'
  simp [natCoe_apply, zeta_apply, hn0]

theorem sum_seeThrough_mul (F : ℕ → ℤ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, seeThrough n * F n) = ∑ u ∈ Ioc 0 (Nat.sqrt N), F (u * u) := by
  simp_rw [seeThrough_apply, ite_mul, one_mul, zero_mul]
  rw [← sum_filter, squares_Ioc, sum_image (fun a _ b _ hab => Nat.mul_self_inj.mp hab)]

theorem folded_walk_hyperbola (N : ℕ) :
    (Nat.sqrt N : ℤ) =
      (∑ d ∈ Ioc 0 (Nat.sqrt N), liouville d * (N / d : ℕ)) +
      (∑ m ∈ Ioc 0 (Nat.sqrt N), L (N / m)) -
      (Nat.sqrt N : ℤ) * L (Nat.sqrt N) := by
  have h := convolution_hyperbola liouville (zeta : ArithmeticFunction ℤ) N
  rw [fold_eq_seeThrough] at h
  simp_rw [sum_seeThrough, sum_zeta_int, sum_liouville] at h
  rw [sum_zeta_mul] at h
  simpa [mul_comm] using h

theorem class_walk_hyperbola (N : ℕ) (hN : 1 ≤ N) :
    (1 : ℤ) =
      (∑ d ∈ Ioc 0 (Nat.sqrt N), moebius d * (N / d : ℕ)) +
      (∑ m ∈ Ioc 0 (Nat.sqrt N), M (N / m)) -
      (Nat.sqrt N : ℤ) * M (Nat.sqrt N) := by
  have h := convolution_hyperbola moebius (zeta : ArithmeticFunction ℤ) N
  rw [moebius_mul_coe_zeta] at h
  simp only [one_apply, sum_ite_eq', mem_Ioc, zero_lt_one, true_and, hN, ite_true] at h
  simp_rw [sum_zeta_int, sum_moebius] at h
  rw [sum_zeta_mul] at h
  simpa [mul_comm] using h

theorem walk_stacking_hyperbola (N : ℕ) :
    L N =
      (∑ u ∈ Ioc 0 (Nat.sqrt (Nat.sqrt N)), M (N / (u * u))) +
      (∑ d ∈ Ioc 0 (Nat.sqrt N), moebius d * (Nat.sqrt (N / d) : ℕ)) -
      (Nat.sqrt (Nat.sqrt N) : ℤ) * M (Nat.sqrt N) := by
  have h := convolution_hyperbola seeThrough moebius N
  rw [unfold_eq_liouville] at h
  simp_rw [sum_liouville, sum_moebius, sum_seeThrough] at h
  rw [sum_seeThrough_mul] at h
  exact h

end GlyphHyperbola

#print axioms GlyphHyperbola.convolution_hyperbola
#print axioms GlyphHyperbola.moebius_floor_sum

#print axioms GlyphHyperbola.folded_walk_hyperbola
#print axioms GlyphHyperbola.class_walk_hyperbola
#print axioms GlyphHyperbola.walk_stacking_hyperbola
