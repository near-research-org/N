import Mathlib

/-!
# 066 — The agreeing line

A world of flowers: merging at the center is a commutative monoid `M`, and `c` puts a new
center around a flower. Every flower is the merge of exactly one multiset of one-petal flowers
`c y` (`Free c`).

A line is a bijection `pos` from flowers to places 1, 2, 3, … (`M ≃* ℕ+`). As a multiplicative
equivalence it says the place of a merge is the product of the places: counting and
composition agree. `Keeps` says a center around keeps the order.

* `agreeing_line`: on such a line, the place of `c x` is the (place x)-th prime.
* `agreeing_line_unique`: there is at most one such line.
-/

open Multiset

namespace N.Flowers

variable {M : Type*} [CommMonoid M]

/-- Every flower is the merge of exactly one multiset of one-petal flowers. -/
def Free (c : M → M) : Prop := ∀ x : M, ∃! s : Multiset M, (s.map c).prod = x

/-- A center around keeps the order of the line. -/
def Keeps (c : M → M) (pos : M ≃* ℕ+) : Prop := ∀ x y, pos x < pos y → pos (c x) < pos (c y)

/-- Places as natural numbers. -/
def place (pos : M ≃* ℕ+) : M →* ℕ := PNat.coeMonoidHom.comp pos.toMonoidHom

variable {c : M → M}

@[simp] theorem place_apply (pos : M ≃* ℕ+) (x : M) : place pos x = (pos x : ℕ) := rfl

theorem place_injective (pos : M ≃* ℕ+) : Function.Injective (place pos) :=
  fun _ _ h => pos.injective (PNat.coe_injective h)

theorem place_symm (pos : M ≃* ℕ+) (k : ℕ+) : place pos (pos.symm k) = k := by simp

theorem c_ne_one (hfree : Free c) (x : M) : c x ≠ 1 := by
  intro h
  obtain ⟨s, -, hs⟩ := hfree (c x)
  have h1 := hs {x} (by simp)
  have h0 := hs 0 (by simp [h])
  have : ({x} : Multiset M) = 0 := h1.trans h0.symm
  simp at this

theorem place_c_prime (hfree : Free c) (pos : M ≃* ℕ+) (x : M) : (place pos (c x)).Prime := by
  rw [← Nat.irreducible_iff_nat_prime]
  constructor
  · rw [Nat.isUnit_iff]
    intro h
    apply c_ne_one hfree x
    apply place_injective pos
    rw [h, map_one]
  · intro a b hab
    have hpos : 0 < a * b := hab ▸ (pos (c x)).pos
    have ha : 0 < a := Nat.pos_of_mul_pos_right hpos
    have hb : 0 < b := Nat.pos_of_mul_pos_left hpos
    set A := pos.symm ⟨a, ha⟩
    set B := pos.symm ⟨b, hb⟩
    have hA : place pos A = a := place_symm pos _
    have hB : place pos B = b := place_symm pos _
    have hAB : A * B = c x := place_injective pos (by rw [map_mul, hA, hB, hab])
    obtain ⟨sA, hsA, -⟩ := hfree A
    obtain ⟨sB, hsB, -⟩ := hfree B
    obtain ⟨s, -, hs⟩ := hfree (c x)
    have h1 := hs {x} (by simp)
    have h2 := hs (sA + sB) (by
      show ((sA + sB).map c).prod = c x
      rw [Multiset.map_add, Multiset.prod_add, hsA, hsB, hAB])
    have hcard := congrArg Multiset.card (h2.trans h1.symm)
    simp only [Multiset.card_add, Multiset.card_singleton] at hcard
    rcases Nat.add_eq_one_iff.mp hcard with ⟨h0, -⟩ | ⟨-, h0⟩
    · left
      rw [Multiset.card_eq_zero] at h0
      rw [Nat.isUnit_iff, ← hA, ← hsA, h0]
      simp
    · right
      rw [Multiset.card_eq_zero] at h0
      rw [Nat.isUnit_iff, ← hB, ← hsB, h0]
      simp

theorem exists_c_of_prime (hfree : Free c) (pos : M ≃* ℕ+) {q : ℕ} (hq : q.Prime) :
    ∃ x, place pos (c x) = q := by
  set y := pos.symm ⟨q, hq.pos⟩
  have hy : place pos y = q := place_symm pos _
  obtain ⟨s, hs, -⟩ := hfree y
  have hprod : (s.map (fun z => place pos (c z))).prod = q := by
    rw [← hy, ← hs, map_multiset_prod, Multiset.map_map]
    rfl
  induction s using Multiset.induction_on with
  | empty => simp at hprod; exact absurd hprod.symm hq.one_lt.ne'
  | cons a t _ =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hprod
    refine ⟨a, ?_⟩
    have hqa := hprod ▸ hq
    rcases Nat.prime_mul_iff.mp hqa with ⟨-, h1⟩ | ⟨-, h1⟩
    · rw [← hprod, h1, mul_one]
    · exact absurd h1 (place_c_prime hfree pos a).one_lt.ne'

/-- The line read on one-petal flowers: k ↦ the place of the center around the flower at
place k + 1. -/
noncomputable def onPrimes (c : M → M) (pos : M ≃* ℕ+) (k : ℕ) : ℕ :=
  place pos (c (pos.symm k.succPNat))

theorem onPrimes_eq_nth (hfree : Free c) (pos : M ≃* ℕ+) (hkeep : Keeps c pos) :
    onPrimes c pos = Nat.nth Nat.Prime := by
  have hmono : StrictMono (onPrimes c pos) := by
    intro k l hkl
    have h : pos (pos.symm k.succPNat) < pos (pos.symm l.succPNat) := by
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact (PNat.coe_lt_coe _ _).mp (by simp only [Nat.succPNat_coe]; omega)
    exact (PNat.coe_lt_coe _ _).mpr (hkeep _ _ h)
  rw [← (StrictMono.range_inj_of_wellFoundedLT hmono
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime)),
    Nat.range_nth_of_infinite Nat.infinite_setOfPred_prime]
  ext q
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, rfl⟩
    exact place_c_prime hfree pos _
  · intro hq
    obtain ⟨x, hx⟩ := exists_c_of_prime hfree pos hq
    refine ⟨place pos x - 1, ?_⟩
    have : pos.symm (place pos x - 1).succPNat = x := by
      apply pos.injective
      rw [MulEquiv.apply_symm_apply]
      apply PNat.coe_injective
      have := (pos x).pos
      simp only [Nat.succPNat_coe, place_apply]
      omega
    rw [onPrimes, this, hx]

/-- **The agreeing line.** On a line where counting and composition agree and a center
around keeps the order, the center around x sits at the (place x)-th prime. -/
theorem agreeing_line (hfree : Free c) (pos : M ≃* ℕ+) (hkeep : Keeps c pos) (x : M) :
    place pos (c x) = Nat.nth Nat.Prime (place pos x - 1) := by
  rw [← onPrimes_eq_nth hfree pos hkeep, onPrimes]
  have : pos.symm (place pos x - 1).succPNat = x := by
    apply pos.injective
    rw [MulEquiv.apply_symm_apply]
    apply PNat.coe_injective
    have := (pos x).pos
    simp only [Nat.succPNat_coe, place_apply]
    omega
  rw [this]

/-- **There is only one agreeing line.** -/
theorem agreeing_line_unique (hfree : Free c) (pos₁ pos₂ : M ≃* ℕ+)
    (hk₁ : Keeps c pos₁) (hk₂ : Keeps c pos₂) : pos₁ = pos₂ := by
  suffices h : ∀ n, ∀ x, place pos₁ x = n → place pos₁ x = place pos₂ x by
    ext x
    have hx := h _ x rfl
    simp only [place_apply] at hx
    exact PNat.coe_injective hx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    obtain ⟨s, hs, -⟩ := hfree x
    have key : ∀ y ∈ s, place pos₁ y = place pos₂ y := by
      intro y hy
      refine ih (place pos₁ y) ?_ y rfl
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hy
      have hsplit : place pos₁ x = place pos₁ (c y) * place pos₁ (t.map c).prod := by
        rw [← hs, Multiset.map_cons, Multiset.prod_cons, map_mul]
      have hrest : 0 < place pos₁ (t.map c).prod := (pos₁ _).pos
      have hge := Nat.add_two_le_nth_prime (place pos₁ y - 1)
      rw [← agreeing_line hfree pos₁ hk₁ y] at hge
      have hy1 : place pos₁ y - 1 + 2 = place pos₁ y + 1 := by
        have := (pos₁ y).pos; simp only [place_apply] at *; omega
      rw [← hx, hsplit]
      calc place pos₁ y < place pos₁ (c y) := by omega
        _ ≤ place pos₁ (c y) * place pos₁ (t.map c).prod := Nat.le_mul_of_pos_right _ hrest
    have hprod : ∀ pos : M ≃* ℕ+, Keeps c pos →
        place pos x = (s.map (fun y => Nat.nth Nat.Prime (place pos y - 1))).prod := by
      intro pos hk
      rw [← hs, map_multiset_prod, Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun y _ => agreeing_line hfree pos hk y)
    rw [hprod pos₁ hk₁, hprod pos₂ hk₂]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun y hy => by rw [key y hy])

#print axioms agreeing_line
#print axioms agreeing_line_unique

end N.Flowers
