import GeneralModel
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Interval.Finset.Nat

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace PrimeSquare.General

theorem assemble {p q : ℕ}
    (A0 A1 B0 : Finset ℕ)
    (hA0 : A0 ⊆ Finset.Icc 1 (size p q))
    (hA1 : A1 ⊆ Finset.Icc 1 (size p q))
    (hB0 : B0 ⊆ Finset.Icc 1 (size p q))
    (cA0 : A0.card = q * (q - 1)) (cA1 : A1.card = q - 1) (cB0 : B0.card = p - 1)
    (d01 : Disjoint A0 A1) (d02 : Disjoint A0 B0) (d12 : Disjoint A1 B0)
    (h02 : ∀ x ∈ A0, ∀ y ∈ B0, Nat.Coprime x y)
    (h1 : ∀ x ∈ A1, ∀ y ∈ Finset.Icc 1 (size p q),
      y ∉ A0 → x ≠ y → Nat.Coprime x y) : HasLabeling p q := by
  classical
  let U := A0 ∪ A1 ∪ B0
  let R := Finset.Icc 1 (size p q) \ U
  have hU : U ⊆ Finset.Icc 1 (size p q) := by
    simp only [U, Finset.union_subset_iff]
    exact ⟨⟨hA0, hA1⟩, hB0⟩
  have cU : U.card = q * (q - 1) + (q - 1) + (p - 1) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d02, d12⟩),
      Finset.card_union_of_disjoint d01, cA0, cA1, cB0]
  have cR : R.card = (p - 1) * (q - 1) := by
    rw [Finset.card_sdiff_of_subset hU, Nat.card_Icc, cU]
    unfold size
    omega
  have d0R : Disjoint A0 R := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    exact (Finset.mem_sdiff.mp hr).2 (by simp [U, hx])
  have d1R : Disjoint A1 R := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    exact (Finset.mem_sdiff.mp hr).2 (by simp [U, hx])
  have d2R : Disjoint B0 R := by
    apply Finset.disjoint_left.mpr
    intro x hx hr
    exact (Finset.mem_sdiff.mp hr).2 (by simp [U, hx])
  let e0 : Fin (q * (q - 1)) ≃ A0 := Fintype.equivOfCardEq (by simp [cA0])
  let e1 : Fin (q - 1) ≃ A1 := Fintype.equivOfCardEq (by simp [cA1])
  let e2 : Fin (p - 1) ≃ B0 := Fintype.equivOfCardEq (by simp [cB0])
  let e3 : (Fin (p - 1) × Fin (q - 1)) ≃ R := Fintype.equivOfCardEq (by simp [cR])
  let g : Block p q → ℕ
    | .a0 i => e0 i
    | .a1 i => e1 i
    | .b0 i => e2 i
    | .b1 i j => e3 (i, j)
  have gmem (a : Block p q) : g a ∈ Finset.Icc 1 (size p q) := by
    cases a with
    | a0 i => exact hA0 (e0 i).property
    | a1 i => exact hA1 (e1 i).property
    | b0 i => exact hB0 (e2 i).property
    | b1 i j => exact (Finset.mem_sdiff.mp (e3 (i, j)).property).1
  have cross {S T : Finset ℕ} (hST : Disjoint S T) (x : S) (y : T) :
      (x : ℕ) ≠ y := by
    intro h
    exact Finset.disjoint_left.mp hST x.property (h.symm ▸ y.property)
  have ginj : Function.Injective g := by
    intro a b h
    cases a <;> cases b <;> simp only [g] at h
    · exact congrArg Block.a0 (e0.injective (Subtype.ext h))
    · exact False.elim (cross d01 _ _ h)
    · exact False.elim (cross d02 _ _ h)
    · exact False.elim (cross d0R _ _ h)
    · exact False.elim (cross d01.symm _ _ h)
    · exact congrArg Block.a1 (e1.injective (Subtype.ext h))
    · exact False.elim (cross d12 _ _ h)
    · exact False.elim (cross d1R _ _ h)
    · exact False.elim (cross d02.symm _ _ h)
    · exact False.elim (cross d12.symm _ _ h)
    · exact congrArg Block.b0 (e2.injective (Subtype.ext h))
    · exact False.elim (cross d2R _ _ h)
    · exact False.elim (cross d0R.symm _ _ h)
    · exact False.elim (cross d1R.symm _ _ h)
    · exact False.elim (cross d2R.symm _ _ h)
    · have h' := e3.injective (Subtype.ext h)
      exact congrArg (fun z => Block.b1 z.1 z.2) h'
  let f : Block p q → Fin (size p q) := fun a =>
    ⟨g a - 1, by have hm := Finset.mem_Icc.mp (gmem a); omega⟩
  have fval (a : Block p q) : (f a).val + 1 = g a := by
    have hm := Finset.mem_Icc.mp (gmem a)
    simp only [f]
    omega
  have finj : Function.Injective f := by
    intro a b h
    apply ginj
    simpa only [← fval] using congrArg (fun z : Fin (size p q) => z.val + 1) h
  refine ⟨f, ⟨(Fintype.bijective_iff_injective_and_card f).mpr
    ⟨finj, by simp [card_block]⟩, ?_⟩⟩
  intro a b hab
  simp only [fval]
  have hnot0 {x : ℕ} (hx : x ∈ A1 ∨ x ∈ B0 ∨ x ∈ R) : x ∉ A0 := by
    intro h0
    rcases hx with h | h | h
    · exact Finset.disjoint_left.mp d01 h0 h
    · exact Finset.disjoint_left.mp d02 h0 h
    · exact Finset.disjoint_left.mp d0R h0 h
  have hneq : g a ≠ g b := by
    intro h
    have heq := ginj h
    subst b
    cases a <;> simp [Adj] at hab
  cases a <;> cases b <;> simp only [Adj] at hab
  · exact h02 _ (e0 _).property _ (e2 _).property
  · rename_i i j
    exact h1 _ (e1 i).property _ (hA1 (e1 j).property) (hnot0 (.inl (e1 j).property)) hneq
  · rename_i i j
    exact h1 _ (e1 i).property _ (hB0 (e2 j).property) (hnot0 (.inr (.inl (e2 j).property))) hneq
  · rename_i i j k
    exact h1 _ (e1 i).property _ (Finset.mem_sdiff.mp (e3 (j, k)).property).1
      (hnot0 (.inr (.inr (e3 (j, k)).property))) hneq
  · exact (h02 _ (e0 _).property _ (e2 _).property).symm
  · rename_i i j
    exact (h1 _ (e1 j).property _ (hB0 (e2 i).property)
      (hnot0 (.inr (.inl (e2 i).property))) hneq.symm).symm
  · rename_i i j k
    exact (h1 _ (e1 k).property _ (Finset.mem_sdiff.mp (e3 (i, j)).property).1
      (hnot0 (.inr (.inr (e3 (i, j)).property))) hneq.symm).symm

#print axioms assemble

def allACover (p q : ℕ) : Finset (Block p q) :=
  (Finset.univ.image Block.a0) ∪ (Finset.univ.image Block.a1)

def centralCover (p q : ℕ) : Finset (Block p q) :=
  (Finset.univ.image Block.a1) ∪ (Finset.univ.image Block.b0)

theorem card_allACover (p q : ℕ) :
    (allACover p q).card = q * (q - 1) + (q - 1) := by
  classical
  have hd : Disjoint (Finset.univ.image (Block.a0 : Fin (q * (q - 1)) → Block p q))
      (Finset.univ.image Block.a1) := by
    simp [Finset.disjoint_left]
  have h0 : Function.Injective (@Block.a0 p q) := fun _ _ h => Block.a0.inj h
  have h1 : Function.Injective (@Block.a1 p q) := fun _ _ h => Block.a1.inj h
  rw [allACover, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ h0,
    Finset.card_image_of_injective _ h1]
  simp

theorem card_centralCover (p q : ℕ) :
    (centralCover p q).card = (q - 1) + (p - 1) := by
  classical
  have hd : Disjoint (Finset.univ.image (Block.a1 : Fin (q - 1) → Block p q))
      (Finset.univ.image Block.b0) := by
    simp [Finset.disjoint_left]
  have h1 : Function.Injective (@Block.a1 p q) := fun _ _ h => Block.a1.inj h
  have h2 : Function.Injective (@Block.b0 p q) := fun _ _ h => Block.b0.inj h
  rw [centralCover, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ h1,
    Finset.card_image_of_injective _ h2]
  simp

theorem allACover_covers {p q : ℕ} (a b : Block p q) (h : Adj a b) :
    a ∈ allACover p q ∨ b ∈ allACover p q := by
  cases a <;> cases b <;> simp_all [Adj, allACover]

theorem centralCover_covers {p q : ℕ} (a b : Block p q) (h : Adj a b) :
    a ∈ centralCover p q ∨ b ∈ centralCover p q := by
  cases a <;> cases b <;> simp_all [Adj, centralCover]

def upperPrimes (M : ℕ) : Finset ℕ := (Nat.primesLE M).filter (M / 2 < ·)

theorem high_coprime {M r b : ℕ} (hr : r.Prime) (hh : M < 2 * r)
    (hb : 1 ≤ b) (hbM : b ≤ M) (hne : r ≠ b) : r.Coprime b := by
  apply hr.coprime_iff_not_dvd.mpr
  rintro ⟨k, rfl⟩
  have hk : 2 ≤ k := by
    by_contra h
    have h' : k = 0 ∨ k = 1 := by omega
    rcases h' with rfl | rfl <;> simp_all
  nlinarith [hr.two_le]

theorem exists_cover_labeling {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} (hM : 1 ≤ M) (hcard : Fintype.card V = M)
    (edge : V → V → Prop) (hirr : ∀ x y, edge x y → x ≠ y)
    (C : Finset V) (hcover : ∀ x y, edge x y → x ∈ C ∨ y ∈ C)
    (P : Finset ℕ) (hP : ∀ r ∈ P, r.Prime ∧ r ≤ M ∧ M < 2 * r)
    (hcount : C.card - 1 ≤ P.card) :
    ∃ g : V ≃ (Finset.Icc 1 M : Finset ℕ),
      ∀ x y, edge x y → Nat.Coprime (g x).val (g y).val := by
  classical
  have hnot : 1 ∉ P := by
    intro h
    exact Nat.not_prime_one (hP 1 h).1
  have hpool : (insert 1 P : Finset ℕ) ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_Icc.mpr ⟨by omega, hM⟩
    · exact Finset.mem_Icc.mpr ⟨(hP x hx).1.one_lt.le, (hP x hx).2.1⟩
  have hpoolcard : C.card ≤ (insert 1 P).card := by
    rw [Finset.card_insert_of_notMem hnot]
    omega
  obtain ⟨T, hT, hcT⟩ := Finset.exists_subset_card_eq hpoolcard
  let e : C ≃ T := Finset.equivOfCardEq hcT.symm
  let f : V → ℕ := fun v => if hv : v ∈ C then (e ⟨v, hv⟩).val else 1
  have hf {v : V} (hv : v ∈ C) : f v = (e ⟨v, hv⟩).val := by
    simp only [f, dite_eq_left hv]
  have hfst : Finset.image f C ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    rw [hf hv]
    exact hpool (hT (e ⟨v, hv⟩).property)
  have hfs : Set.InjOn f C := by
    intro x hx y hy hxy
    rw [hf hx, hf hy] at hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq
    (by simpa using hcard : Fintype.card V = (Finset.Icc 1 M).card) hfst hfs
  have hgood {x : V} (hx : x ∈ C) :
      (g x).val = 1 ∨ ((g x).val.Prime ∧ M < 2 * (g x).val) := by
    have hm := hT (e ⟨x, hx⟩).property
    rw [← hf hx, ← hg x hx] at hm
    rcases Finset.mem_insert.mp hm with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(hP _ h).1, (hP _ h).2.2⟩
  refine ⟨g, ?_⟩
  intro x y hxy
  have hne : (g x).val ≠ (g y).val := by
    intro h
    exact hirr x y hxy (g.injective (Subtype.ext h))
  rcases hcover x y hxy with hx | hy
  · rcases hgood hx with h | ⟨hp, hh⟩
    · simp [h]
    · exact high_coprime hp hh (Finset.mem_Icc.mp (g y).property).1
        (Finset.mem_Icc.mp (g y).property).2 hne
  · rcases hgood hy with h | ⟨hp, hh⟩
    · simp [h]
    · exact (high_coprime hp hh (Finset.mem_Icc.mp (g x).property).1
        (Finset.mem_Icc.mp (g x).property).2 hne.symm).symm

theorem hasLabeling_of_prime_cover {p q : ℕ} (hM : 1 ≤ size p q)
    (C : Finset (Block p q))
    (hcover : ∀ x y, Adj x y → x ∈ C ∨ y ∈ C)
    (P : Finset ℕ)
    (hP : ∀ r ∈ P, r.Prime ∧ r ≤ size p q ∧ size p q < 2 * r)
    (hcount : C.card - 1 ≤ P.card) : HasLabeling p q := by
  classical
  have hirr : ∀ x y : Block p q, Adj x y → x ≠ y := by
    intro x y h he
    subst y
    cases x <;> simp [Adj] at h
  obtain ⟨g, hg⟩ := exists_cover_labeling hM (card_block p q) Adj hirr C hcover P hP hcount
  let f : Block p q → Fin (size p q) := fun a =>
    ⟨(g a).val - 1, by have hm := Finset.mem_Icc.mp (g a).property; omega⟩
  have fval (a : Block p q) : (f a).val + 1 = (g a).val := by
    have hm := Finset.mem_Icc.mp (g a).property
    simp only [f]
    omega
  have hinj : Function.Injective f := by
    intro a b h
    apply g.injective
    apply Subtype.ext
    simpa only [← fval] using congrArg (fun z : Fin (size p q) => z.val + 1) h
  refine ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by simp [card_block]⟩, ?_⟩
  intro a b hab
  simpa only [fval] using hg a b hab

theorem hasLabeling_of_upperPrimes {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcount : min (q ^ 2 - 2) (p + q - 3) ≤ (upperPrimes (size p q)).card) :
    HasLabeling p q := by
  have hM : 1 ≤ size p q := by unfold size; omega
  have hP : ∀ r ∈ upperPrimes (size p q),
      r.Prime ∧ r ≤ size p q ∧ size p q < 2 * r := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hprime, hlarge⟩
    have hprime' := Nat.mem_primesLE.mp hprime
    exact ⟨hprime'.2, hprime'.1, by omega⟩
  by_cases h : q ^ 2 - 2 ≤ p + q - 3
  · apply hasLabeling_of_prime_cover hM (allACover p q) allACover_covers _ hP
    rw [card_allACover]
    have hq1 : q - 1 + 1 = q := by omega
    have heq : q * (q - 1) + (q - 1) + 1 = q ^ 2 := by nlinarith
    rw [min_eq_left h] at hcount
    omega
  · apply hasLabeling_of_prime_cover hM (centralCover p q) centralCover_covers _ hP
    rw [card_centralCover]
    rw [min_eq_right (by omega)] at hcount
    omega

#print axioms hasLabeling_of_upperPrimes

theorem halfInterval_card_le_upperPrimes (M : ℕ) :
    ((Nat.primesLE (2 * (M / 2))).filter (M / 2 < ·)).card ≤ (upperPrimes M).card := by
  apply Finset.card_le_card
  intro r hr
  rcases Finset.mem_filter.mp hr with ⟨hprime, hlarge⟩
  have hp := Nat.mem_primesLE.mp hprime
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp.2⟩, hlarge⟩

theorem hasLabeling_of_halfInterval {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcount : min (q ^ 2 - 2) (p + q - 3) ≤
      ((Nat.primesLE (2 * (size p q / 2))).filter (size p q / 2 < ·)).card) :
    HasLabeling p q :=
  hasLabeling_of_upperPrimes hp hq (hcount.trans (halfInterval_card_le_upperPrimes _))

end PrimeSquare.General
