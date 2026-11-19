import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace PrimeSquare.General

local instance (q : ℕ) [Fact q.Prime] : Fact (1 < q ^ 2) :=
  ⟨by have h := (Fact.out : q.Prime).two_le; nlinarith⟩

inductive Block (p q : ℕ) where
  | a0 (i : Fin (q * (q - 1)))
  | a1 (i : Fin (q - 1))
  | b0 (i : Fin (p - 1))
  | b1 (i : Fin (p - 1)) (j : Fin (q - 1))
  deriving DecidableEq, Fintype

def size (p q : ℕ) := q * (q - 1) + (q - 1) + (p - 1) + (p - 1) * (q - 1)

def Adj {p q : ℕ} : Block p q → Block p q → Prop
  | .a0 _, .b0 _ => True
  | .b0 _, .a0 _ => True
  | .a1 _, .b0 _ => True
  | .b0 _, .a1 _ => True
  | .a1 _, .b1 _ _ => True
  | .b1 _ _, .a1 _ => True
  | .a1 i, .a1 j => i ≠ j
  | _, _ => False

instance {p q : ℕ} (a b : Block p q) : Decidable (Adj a b) := by
  cases a <;> cases b <;> simp only [Adj] <;> infer_instance

def IsLabeling {p q : ℕ} (f : Block p q → Fin (size p q)) : Prop :=
  Function.Bijective f ∧ ∀ a b, Adj a b → Nat.Coprime ((f a).val + 1) ((f b).val + 1)

def HasLabeling (p q : ℕ) : Prop := ∃ f : Block p q → Fin (size p q), IsLabeling f

theorem size_eq (p q : ℕ) (hq : 1 ≤ q) : size p q = q ^ 2 + (p - 1) * q - 1 := by
  unfold size
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq
  have hq2 : 1 ≤ q ^ 2 + (p - 1) * q := by nlinarith
  have hs := Nat.sub_add_cancel hq2
  nlinarith

def blockSumEquiv (p q : ℕ) : Block p q ≃
    Fin (q * (q - 1)) ⊕ Fin (q - 1) ⊕ Fin (p - 1) ⊕ (Fin (p - 1) × Fin (q - 1)) :=
  { toFun := fun x => match x with
      | .a0 i => .inl i
      | .a1 i => .inr (.inl i)
      | .b0 i => .inr (.inr (.inl i))
      | .b1 i j => .inr (.inr (.inr (i, j)))
    invFun := fun x => match x with
      | .inl i => .a0 i
      | .inr (.inl i) => .a1 i
      | .inr (.inr (.inl i)) => .b0 i
      | .inr (.inr (.inr (i, j))) => .b1 i j
    left_inv := by intro x; cases x <;> rfl
    right_inv := by intro x; rcases x with x | x | x | ⟨x, y⟩ <;> rfl }

theorem card_block (p q : ℕ) : Fintype.card (Block p q) = size p q := by
  rw [Fintype.card_congr (blockSumEquiv p q)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, size]
  omega

noncomputable def indexEquiv (p q : ℕ) : Block p q ≃ Fin (size p q) :=
  Fintype.equivFinOfCardEq (card_block p q)

theorem unit_sq_iff {q : ℕ} (hq : q.Prime) (b : ZMod (q ^ 2)) :
    IsUnit b ↔ ¬q ∣ b.val := by
  let : Fact q.Prime := ⟨hq⟩
  conv_lhs => rw [← b.natCast_zmod_val]
  exact ZMod.isUnit_natCast_iff_not_dvd_pow hq (by decide)

theorem nonunit_sq_mul {q : ℕ} (hq : q.Prime) (a b : ZMod (q ^ 2))
    (ha : ¬IsUnit a) (hb : ¬IsUnit b) : a * b = 0 := by
  let : Fact q.Prime := ⟨hq⟩
  have hda : q ∣ a.val := by simpa [unit_sq_iff hq] using ha
  have hdb : q ∣ b.val := by simpa [unit_sq_iff hq] using hb
  rw [← a.natCast_zmod_val, ← b.natCast_zmod_val, ← Nat.cast_mul]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  simpa only [pow_two] using Nat.mul_dvd_mul hda hdb

theorem sq_ann_iff {q : ℕ} (hq : q.Prime) (b : ZMod (q ^ 2)) :
    (∃ d : ZMod (q ^ 2), d ≠ 0 ∧ b * d = 0) ↔ ¬IsUnit b := by
  let : Fact q.Prime := ⟨hq⟩
  constructor
  · rintro ⟨d, hd, hbd⟩ hu
    exact hd (hu.mul_right_eq_zero.mp hbd)
  · intro hb
    have hlt : q < q ^ 2 := by have := hq.two_le; nlinarith
    have hnz : (q : ZMod (q ^ 2)) ≠ 0 := by
      intro hz
      have h := (ZMod.natCast_eq_zero_iff q (q ^ 2)).mp hz
      have := Nat.le_of_dvd hq.pos h
      omega
    refine ⟨q, hnz, nonunit_sq_mul hq b q hb ?_⟩
    exact ZMod.prime_natCast_not_isUnit_pow hq (by decide)

theorem prod_ann_iff (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (x : ZMod p × ZMod (q ^ 2)) :
    (x ≠ 0 ∧ ∃ y : ZMod p × ZMod (q ^ 2), y ≠ 0 ∧ x * y = 0) ↔
    x ≠ 0 ∧ (x.1 = 0 ∨ ¬IsUnit x.2) := by
  constructor
  · rintro ⟨hx, y, hy, hxy⟩
    refine ⟨hx, ?_⟩
    by_cases hx1 : x.1 = 0
    · exact Or.inl hx1
    · right
      have h1 : x.1 * y.1 = 0 := congrArg Prod.fst hxy
      have hy1 : y.1 = 0 := (mul_eq_zero.mp h1).resolve_left hx1
      have hy2 : y.2 ≠ 0 := by
        intro he
        exact hy (Prod.ext hy1 he)
      exact (sq_ann_iff (Fact.out : q.Prime) x.2).mp ⟨y.2, hy2, congrArg Prod.snd hxy⟩
  · rintro ⟨hx, hx1 | hx2⟩
    · refine ⟨hx, (1, 0), ?_, ?_⟩
      · intro h
        have h1 : (1 : ZMod p) = 0 := congrArg Prod.fst h
        exact one_ne_zero h1
      · apply Prod.ext <;> simp [hx1]
    · obtain ⟨d, hd, hxd⟩ := (sq_ann_iff (Fact.out : q.Prime) x.2).mpr hx2
      refine ⟨hx, (0, d), ?_, ?_⟩
      · intro h
        exact hd (congrArg Prod.snd h)
      · apply Prod.ext <;> simp [hxd]

abbrev UnitSecond (q : ℕ) := {b : ZMod (q ^ 2) // IsUnit b}
abbrev MultipleSecond (q : ℕ) := {b : ZMod (q ^ 2) // b ≠ 0 ∧ ¬IsUnit b}

theorem card_units_square (q : ℕ) [Fact q.Prime] :
    Fintype.card (UnitSecond q) = q * (q - 1) := by
  let e : (ZMod (q ^ 2))ˣ ≃ {b : ZMod (q ^ 2) // IsUnit b} :=
    (Submonoid.unitsTypeEquivIsUnitSubmonoid (M := ZMod (q ^ 2))).toEquiv
  rw [← Fintype.card_congr e, ZMod.card_units_eq_totient]
  simpa using Nat.totient_prime_pow_succ (Fact.out : q.Prime) 1

theorem card_nonzero_nonunits_square (q : ℕ) [Fact q.Prime] :
    Fintype.card (MultipleSecond q) = q - 1 := by
  classical
  let NU := {b : ZMod (q ^ 2) // ¬IsUnit b}
  let z : NU := ⟨0, by simp⟩
  have he : {b : NU // b ≠ z} ≃ MultipleSecond q :=
    { toFun := fun b => ⟨b.val.val, by
        refine ⟨?_, b.val.property⟩
        intro h
        exact b.property (Subtype.ext h)⟩
      invFun := fun b => ⟨⟨b.val, b.property.2⟩, by
        intro h
        exact b.property.1 (congrArg Subtype.val h)⟩
      left_inv := by intro b; rfl
      right_inv := by intro b; rfl }
  rw [← Fintype.card_congr he]
  rw [Fintype.card_subtype_compl (fun b : NU => b = z), Fintype.card_subtype_eq]
  change Fintype.card {b : ZMod (q ^ 2) // ¬IsUnit b} - 1 = _
  rw [Fintype.card_subtype_compl, ZMod.card, card_units_square]
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  have ht : q * (q - 1) + q = q ^ 2 := by
    calc
      q * (q - 1) + q = q * ((q - 1) + 1) := by ring
      _ = q * q := by rw [Nat.sub_add_cancel hq]
      _ = q ^ 2 := by ring
  omega

noncomputable def unitEquiv (q : ℕ) [Fact q.Prime] :
    Fin (q * (q - 1)) ≃ UnitSecond q :=
  (Fintype.equivFinOfCardEq (card_units_square q)).symm

noncomputable def multipleEquiv (q : ℕ) [Fact q.Prime] :
    Fin (q - 1) ≃ MultipleSecond q :=
  (Fintype.equivFinOfCardEq (card_nonzero_nonunits_square q)).symm

noncomputable def nonzeroEquiv (p : ℕ) [Fact p.Prime] :
    Fin (p - 1) ≃ {a : ZMod p // a ≠ 0} :=
  (Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ZMod.card])).symm

abbrev CoordVertex (p q : ℕ) :=
  {x : ZMod p × ZMod (q ^ 2) // x ≠ 0 ∧ (x.1 = 0 ∨ ¬IsUnit x.2)}

abbrev RingVertex (p q : ℕ) :=
  {x : ZMod p × ZMod (q ^ 2) // x ≠ 0 ∧
    ∃ y : ZMod p × ZMod (q ^ 2), y ≠ 0 ∧ x * y = 0}

noncomputable def blockValue {p q : ℕ} [Fact p.Prime] [Fact q.Prime] :
    Block p q → ZMod p × ZMod (q ^ 2)
  | .a0 i => (0, (unitEquiv q i).val)
  | .a1 i => (0, (multipleEquiv q i).val)
  | .b0 i => ((nonzeroEquiv p i).val, 0)
  | .b1 i j => ((nonzeroEquiv p i).val, (multipleEquiv q j).val)

theorem blockValue_valid {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (x : Block p q) :
    blockValue x ≠ 0 ∧ ((blockValue x).1 = 0 ∨ ¬IsUnit (blockValue x).2) := by
  cases x with
  | a0 i =>
      exact ⟨fun h => (unitEquiv q i).property.ne_zero (congrArg Prod.snd h), Or.inl rfl⟩
  | a1 i =>
      exact ⟨fun h => (multipleEquiv q i).property.1 (congrArg Prod.snd h), Or.inl rfl⟩
  | b0 i =>
      exact ⟨fun h => (nonzeroEquiv p i).property (congrArg Prod.fst h),
        Or.inr (by simp [blockValue])⟩
  | b1 i j =>
      exact ⟨fun h => (nonzeroEquiv p i).property (congrArg Prod.fst h),
        Or.inr (multipleEquiv q j).property.2⟩

noncomputable def toCoord {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Block p q) : CoordVertex p q := ⟨blockValue x, blockValue_valid x⟩

noncomputable def ofCoord {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : CoordVertex p q) : Block p q :=
  if ha : x.val.1 = 0 then
    if hb : IsUnit x.val.2 then .a0 ((unitEquiv q).symm ⟨x.val.2, hb⟩)
    else .a1 ((multipleEquiv q).symm
      ⟨x.val.2, ⟨fun hz => x.property.1 (Prod.ext ha hz), hb⟩⟩)
  else if hb : x.val.2 = 0 then
    .b0 ((nonzeroEquiv p).symm ⟨x.val.1, ha⟩)
  else .b1 ((nonzeroEquiv p).symm ⟨x.val.1, ha⟩)
    ((multipleEquiv q).symm ⟨x.val.2, hb, x.property.2.resolve_left ha⟩)

theorem ofCoord_toCoord {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : Block p q) : ofCoord (toCoord x) = x := by
  cases x with
  | a0 i => simp [ofCoord, toCoord, blockValue, (unitEquiv q i).property]
  | a1 i => simp [ofCoord, toCoord, blockValue, (multipleEquiv q i).property.2]
  | b0 i => simp [ofCoord, toCoord, blockValue, (nonzeroEquiv p i).property]
  | b1 i j =>
      simp [ofCoord, toCoord, blockValue, (nonzeroEquiv p i).property,
        (multipleEquiv q j).property.1]

theorem toCoord_ofCoord {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (x : CoordVertex p q) : toCoord (ofCoord x) = x := by
  apply Subtype.ext
  unfold ofCoord
  split_ifs with ha hb hb
  · simp [toCoord, blockValue, Prod.ext_iff, ha]
  · simp [toCoord, blockValue, Prod.ext_iff, ha]
  · simp [toCoord, blockValue, Prod.ext_iff, hb]
  · simp [toCoord, blockValue]

noncomputable def coordEquiv (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Block p q ≃ CoordVertex p q := ⟨toCoord, ofCoord, ofCoord_toCoord, toCoord_ofCoord⟩

noncomputable def ringEquiv (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Block p q ≃ RingVertex p q :=
  (coordEquiv p q).trans
    { toFun := fun x => ⟨x.val, (prod_ann_iff p q x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (prod_ann_iff p q x.val).mp x.property⟩
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl }

@[simp] theorem unit_unit_mul_ne_zero (q : ℕ) [Fact q.Prime]
    (i j : Fin (q * (q - 1))) : (unitEquiv q i).val * (unitEquiv q j).val ≠ 0 := by
  intro h
  exact (unitEquiv q j).property.ne_zero ((unitEquiv q i).property.mul_right_eq_zero.mp h)

@[simp] theorem unit_multiple_mul_ne_zero (q : ℕ) [Fact q.Prime]
    (i : Fin (q * (q - 1))) (j : Fin (q - 1)) :
    (unitEquiv q i).val * (multipleEquiv q j).val ≠ 0 := by
  intro h
  exact (multipleEquiv q j).property.1 ((unitEquiv q i).property.mul_right_eq_zero.mp h)

@[simp] theorem multiple_unit_mul_ne_zero (q : ℕ) [Fact q.Prime]
    (i : Fin (q - 1)) (j : Fin (q * (q - 1))) :
    (multipleEquiv q i).val * (unitEquiv q j).val ≠ 0 := by
  rw [mul_comm]
  exact unit_multiple_mul_ne_zero q j i

@[simp] theorem multiple_multiple_mul (q : ℕ) [Fact q.Prime] (i j : Fin (q - 1)) :
    (multipleEquiv q i).val * (multipleEquiv q j).val = 0 :=
  nonunit_sq_mul (Fact.out : q.Prime) _ _ (multipleEquiv q i).property.2
    (multipleEquiv q j).property.2

@[simp] theorem nonzeroEquiv_ne_zero (p : ℕ) [Fact p.Prime] (i : Fin (p - 1)) :
    (nonzeroEquiv p i).val ≠ 0 := (nonzeroEquiv p i).property

theorem adj_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (x y : Block p q) :
    Adj x y ↔ x ≠ y ∧ blockValue x * blockValue y = 0 := by
  cases x <;> cases y <;> simp [Adj, blockValue, Prod.ext_iff, mul_eq_zero]

theorem ringEquiv_val {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (x : Block p q) :
    (ringEquiv p q x).val = blockValue x := rfl

theorem card_ringVertex (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    Fintype.card (RingVertex p q) = q ^ 2 + (p - 1) * q - 1 := by
  rw [← Fintype.card_congr (ringEquiv p q), card_block]
  exact size_eq p q (Fact.out : q.Prime).one_lt.le

def RingHasLabeling (p q : ℕ) : Prop :=
  ∃ f : RingVertex p q → Fin (size p q), Function.Bijective f ∧
    ∀ x y, x ≠ y → x.val * y.val = 0 → Nat.Coprime ((f x).val + 1) ((f y).val + 1)

theorem ring_hasLabeling_of_hasLabeling (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (h : HasLabeling p q) : RingHasLabeling p q := by
  obtain ⟨f, hf, hc⟩ := h
  refine ⟨f ∘ (ringEquiv p q).symm, hf.comp (ringEquiv p q).symm.bijective, ?_⟩
  intro x y hne hprod
  apply hc
  apply (adj_iff _ _).mpr
  refine ⟨fun he => hne ((ringEquiv p q).symm.injective he), ?_⟩
  have hx : blockValue ((ringEquiv p q).symm x) = x.val :=
    congrArg Subtype.val ((ringEquiv p q).apply_symm_apply x)
  have hy : blockValue ((ringEquiv p q).symm y) = y.val :=
    congrArg Subtype.val ((ringEquiv p q).apply_symm_apply y)
  rwa [hx, hy]

#print axioms ring_hasLabeling_of_hasLabeling

end PrimeSquare.General
