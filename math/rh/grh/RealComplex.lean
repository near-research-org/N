import grh.Scales

open Kernel.Operators (listSum listSum_append listSum_map listSum_add listSum_scale listSum_zero listSum_perm listSum_hom)
open Kernel.Analysis (prefixSum)

/-! Real and complex analysis over the rational Cauchy completion. -/

set_option autoImplicit false

/-! ## The rational Cauchy completion -/

namespace RH.GRH

open Kernel.Analysis Lean.Grind

abbrev CauchySeq := {a : Nat → Rat // IsCauchy a}

instance cauchySetoid : Setoid CauchySeq where
  r a b := CauchyEq a.val b.val
  iseqv := ⟨fun a => cauchyEq_refl a.val, fun h => cauchyEq_symm h,
    fun h₁ h₂ => cauchyEq_trans h₁ h₂⟩

/-- The completion of the rationals by Cauchy sequences. -/
def Real := Quotient cauchySetoid

namespace CauchySeq

def const (q : Rat) : CauchySeq := ⟨fun _ => q, isCauchy_const q⟩

def add (a b : CauchySeq) : CauchySeq :=
  ⟨fun n => a.val n + b.val n, isCauchy_add a.property b.property⟩

def mul (a b : CauchySeq) : CauchySeq :=
  ⟨fun n => a.val n * b.val n, isCauchy_mul a.property b.property⟩

def neg (a : CauchySeq) : CauchySeq :=
  ⟨fun n => -(a.val n), by simpa only [Rat.neg_mul, Rat.one_mul] using isCauchy_mul_const (-1) a.property⟩

end CauchySeq

namespace Real

def ofSeq (a : CauchySeq) : Real := Quotient.mk cauchySetoid a

def ofRat (q : Rat) : Real := ofSeq (CauchySeq.const q)

theorem ofSeq_eq_iff {a b : CauchySeq} : ofSeq a = ofSeq b ↔ CauchyEq a.val b.val :=
  ⟨fun h => Quotient.exact (s := cauchySetoid) h, fun h => Quotient.sound (s := cauchySetoid) h⟩

theorem ofSeq_congr {a b : CauchySeq} (h : ∀ n, a.val n = b.val n) : ofSeq a = ofSeq b :=
  congrArg ofSeq (Subtype.ext (funext h))

@[simp] theorem ofRat_inj {q r : Rat} : ofRat q = ofRat r ↔ q = r :=
  ⟨fun h => cauchyEq_const_eq (c₁ := q) (c₂ := r) (ofSeq_eq_iff (a := CauchySeq.const q) (b := CauchySeq.const r) |>.mp h), congrArg ofRat⟩

instance : NatCast Real := ⟨fun n => ofRat n⟩
instance : IntCast Real := ⟨fun n => ofRat n⟩
instance (n : Nat) : OfNat Real n := ⟨ofRat n⟩

instance : Add Real where
  add := Quotient.lift₂ (fun a b => ofSeq (CauchySeq.add a b))
    fun _ _ _ _ ha hb => Quotient.sound (cauchyEq_add ha hb)

instance : Mul Real where
  mul := Quotient.lift₂ (fun a b => ofSeq (CauchySeq.mul a b))
    fun a _ _ b ha hb => Quotient.sound (cauchyEq_mul a.property b.property ha hb)

instance : Neg Real where
  neg := Quotient.lift (fun a => ofSeq (CauchySeq.neg a))
    fun _ _ h => Quotient.sound (cauchyEq_neg h)

instance : Sub Real := ⟨fun a b => a + -b⟩
instance : SMul Nat Real := ⟨fun n a => ofRat n * a⟩
instance : SMul Int Real := ⟨fun n a => ofRat n * a⟩

private def natPow (a : Real) : Nat → Real
  | 0 => 1
  | n + 1 => natPow a n * a

instance : HPow Real Nat Real := ⟨natPow⟩

law ofSeq_add (a b : CauchySeq) : ofSeq a + ofSeq b = ofSeq (CauchySeq.add a b)
law ofSeq_mul (a b : CauchySeq) : ofSeq a * ofSeq b = ofSeq (CauchySeq.mul a b)
law ofSeq_neg (a : CauchySeq) : -ofSeq a = ofSeq (CauchySeq.neg a)

law ofRat_add (q r : Rat) : ofRat (q + r) = ofRat q + ofRat r
law ofRat_mul (q r : Rat) : ofRat (q * r) = ofRat q * ofRat r
law ofRat_neg (q : Rat) : ofRat (-q) = -ofRat q
law ofRat_zero : ofRat 0 = 0
law ofRat_one : ofRat 1 = 1

attribute [simp] ofSeq_add ofSeq_mul ofSeq_neg ofRat_add ofRat_mul ofRat_neg ofRat_zero ofRat_one

/-- Every polynomial ring identity descends pointwise from rational sequences. -/
instance instCommRing : CommRing Real where
  add_zero a := by
    induction a using Quotient.inductionOn with | _ a =>
      exact ofSeq_congr fun n => Rat.add_zero (a.val n)
  add_comm a b := by
    induction a,b using Quotient.inductionOn₂ with | _ a b =>
      exact ofSeq_congr fun n => Rat.add_comm (a.val n) (b.val n)
  add_assoc a b c := by
    induction a,b,c using Quotient.inductionOn₃ with | _ a b c =>
      exact ofSeq_congr fun n => Rat.add_assoc (a.val n) (b.val n) (c.val n)
  mul_assoc a b c := by
    induction a,b,c using Quotient.inductionOn₃ with | _ a b c =>
      exact ofSeq_congr fun n => Rat.mul_assoc (a.val n) (b.val n) (c.val n)
  mul_one a := by
    induction a using Quotient.inductionOn with | _ a =>
      exact ofSeq_congr fun n => Rat.mul_one (a.val n)
  zero_mul a := by
    induction a using Quotient.inductionOn with | _ a =>
      exact ofSeq_congr fun n => Rat.zero_mul (a.val n)
  one_mul a := by
    induction a using Quotient.inductionOn with | _ a =>
      exact ofSeq_congr fun n => Rat.one_mul (a.val n)
  mul_zero a := by
    induction a using Quotient.inductionOn with | _ a =>
      exact ofSeq_congr fun n => Rat.mul_zero (a.val n)
  right_distrib a b c := by
    induction a,b,c using Quotient.inductionOn₃ with | _ a b c =>
      exact ofSeq_congr fun n => Rat.add_mul (a.val n) (b.val n) (c.val n)
  mul_comm a b := by
    induction a,b using Quotient.inductionOn₂ with | _ a b =>
      exact ofSeq_congr fun n => Rat.mul_comm (a.val n) (b.val n)
  left_distrib a b c := by
    induction a,b,c using Quotient.inductionOn₃ with | _ a b c =>
      exact ofSeq_congr fun n => Rat.mul_add (a.val n) (b.val n) (c.val n)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := congrArg ofRat (Rat.natCast_add n 1)
  neg_add_cancel a := by
    induction a using Quotient.inductionOn with | _ a =>
      exact ofSeq_congr fun n => Rat.neg_add_cancel (a.val n)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i a := by
    induction a using Quotient.inductionOn with | _ a =>
      apply ofSeq_congr
      intro n
      change ((-i : Int) : Rat) * a.val n = -((i : Rat) * a.val n)
      rw [Rat.intCast_neg, Rat.neg_mul]
  intCast_neg i := congrArg ofRat (Rat.intCast_neg i)

instance instCharZero : IsCharP Real 0 := IsCharP.mk' _ _
  (ofNat_eq_zero_iff := fun n => by
    change ofRat (n : Rat) = ofRat 0 ↔ _
    rw [ofRat_inj]
    simp)

end Real
end RH.GRH

/-! ## Reciprocals -/

namespace RH.GRH

open Lean.Grind

/-- Extend a commutative ring with its proved reciprocal law, using signed integer powers. -/
@[instance_reducible] def fieldOfInverse (A : Type) [CommRing A] [Inv A] (h01 : (0 : A) ≠ 1)
    (hz : (0 : A)⁻¹ = 0) (hi : ∀ {a : A}, a ≠ 0 → a * a⁻¹ = 1) : Field A := by
  have huniq {x y : A} (hy : y ≠ 0) (h : x * y = 1) : x = y⁻¹ := by
    calc
      x = x * (y * y⁻¹) := by rw [hi hy, Semiring.mul_one]
      _ = x * y * y⁻¹ := (Semiring.mul_assoc ..).symm
      _ = y⁻¹ := by rw [h, Semiring.one_mul]
  have hone : (1 : A)⁻¹ = 1 := (huniq (Ne.symm h01) (Semiring.one_mul 1)).symm
  have hdouble (a : A) : a⁻¹⁻¹ = a := by
    by_cases ha : a = 0
    · simp [ha, hz]
    have h := hi ha
    have hne : a⁻¹ ≠ 0 := fun e => h01 (by simpa [e, Semiring.mul_zero] using h)
    exact (huniq hne h).symm
  letI : Div A := ⟨fun a b => a * b⁻¹⟩
  letI : HPow A Int A := ⟨fun a n => match n with
    | .ofNat k => a ^ k
    | .negSucc k => (a ^ (k + 1))⁻¹⟩
  exact {
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one := h01
    inv_zero := hz
    mul_inv_cancel := hi
    zpow_zero := Semiring.pow_zero
    zpow_succ := Semiring.pow_succ
    zpow_neg := fun a n => by
      cases n with
      | ofNat n =>
        cases n with
        | zero => change a ^ (0 : Nat) = (a ^ (0 : Nat))⁻¹; rw [Semiring.pow_zero, hone]
        | succ n => rfl
      | negSucc n => exact (hdouble (a ^ (n + 1))).symm }

end RH.GRH

namespace RH.GRH.Real

open Kernel.Algebra Kernel.Analysis Lean.Grind

/-- A Cauchy sequence that does not converge to zero is eventually separated from zero. -/
theorem eventually_abs_ge_of_not_null {a : Nat → Rat} (ha : IsCauchy a)
    (h : ¬ CauchyEq a (fun _ => 0)) :
    ∃ c : Rat, 0 < c ∧ ∃ N, ∀ n, N ≤ n → c ≤ ratAbs (a n) := by
  classical
  have hbad : ∃ ε : Rat, 0 < ε ∧ ∀ N, ∃ n, N ≤ n ∧ ε < ratAbs (a n) := by
    apply Classical.byContradiction
    intro hgood
    apply h
    intro ε hε
    apply Classical.byContradiction
    intro htail
    apply hgood
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction
    intro hnear
    apply htail
    refine ⟨N, fun n hn => ?_⟩
    have : ¬ ε < ratAbs (a n) := fun hfar => hnear ⟨n, hn, hfar⟩
    change ratAbs (a n - 0) ≤ ε
    rw [show a n - 0 = a n by grind]
    grind
  obtain ⟨ε, hε, hbad⟩ := hbad
  obtain ⟨N, hN⟩ := ha (ε / 2) (by grind)
  obtain ⟨k, hk, hak⟩ := hbad N
  refine ⟨ε / 2, by grind, N, fun n hn => ?_⟩
  have hdist := hN k n hk hn
  have htri := ratAbs_tri (a k - a n) (a n)
  rw [show a k - a n + a n = a k by grind] at htri
  grind

/-- Away from zero, inversion changes distances by the factor 1/|xy|. -/
private theorem reciprocal_dist_le {x y c ε : Rat}
    (hc : 0 < c) (hε : 0 < ε) (hx : c ≤ ratAbs x) (hy : c ≤ ratAbs y)
    (h : ratAbs (x - y) ≤ ε * (c * c)) : ratAbs (x⁻¹ - y⁻¹) ≤ ε := by
  have h_abs_zero : ratAbs 0 = 0 := by decide
  have hx0 : x ≠ 0 := by intro he; rw [he, h_abs_zero] at hx; grind
  have hy0 : y ≠ 0 := by intro he; rw [he, h_abs_zero] at hy; grind
  have hxy : 0 < ratAbs x * ratAbs y := Rat.mul_pos (by grind) (by grind)
  apply Rat.le_of_mul_le_mul_right (c := ratAbs x * ratAbs y) _ hxy
  have heq : (x⁻¹ - y⁻¹) * (x * y) = y - x := by grind
  rw [← ratAbs_mul x y, ← ratAbs_mul, heq, ratAbs_sub_comm y x, ratAbs_mul]
  have hcxy := rat_mul_le_mul (Rat.le_of_lt hc) (Rat.le_of_lt hc) hx hy
  exact Rat.le_trans h (Rat.mul_le_mul_of_nonneg_left hcxy (Rat.le_of_lt hε))

private theorem isCauchy_reciprocal {a : Nat → Rat} (ha : IsCauchy a)
    (h : ¬ CauchyEq a (fun _ => 0)) :
    IsCauchy (fun n => (a n)⁻¹) := by
  obtain ⟨c, hc, N, hN⟩ := eventually_abs_ge_of_not_null ha h
  intro ε hε
  obtain ⟨K, hK⟩ := ha (ε * (c * c)) (Rat.mul_pos hε (Rat.mul_pos hc hc))
  refine ⟨max N K, fun m n hm hn => ?_⟩
  exact reciprocal_dist_le hc hε (hN m (by omega)) (hN n (by omega))
    (hK m n (by omega) (by omega))

/-- The pointwise reciprocals of a nonzero real representative give its inverse. -/
theorem exists_mul_right_inverse (x : Real) (hx : x ≠ 0) : ∃ y : Real, x * y = 1 := by
  induction x using Quotient.inductionOn with
  | _ a =>
    have ha : ¬ CauchyEq a.val (fun _ => 0) := fun h => hx (Quotient.sound h)
    refine ⟨ofSeq ⟨fun n => (a.val n)⁻¹, isCauchy_reciprocal a.property ha⟩, Quotient.sound ?_⟩
    obtain ⟨c, hc, N, hN⟩ := eventually_abs_ge_of_not_null a.property ha
    change CauchyEq (fun n => a.val n * (a.val n)⁻¹) (fun _ => 1)
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hbound := hN n hn
    have hn0 : a.val n ≠ 0 := by
      intro he
      rw [he, show ratAbs 0 = 0 by decide] at hbound
      grind
    change ratAbs (a.val n * (a.val n)⁻¹ - 1) ≤ ε
    rw [Rat.mul_inv_cancel _ hn0, ratAbs_le_iff]
    grind

noncomputable def inv (x : Real) : Real := by
  classical
  exact if hx : x = 0 then 0 else Classical.choose (exists_mul_right_inverse x hx)

noncomputable instance realInv : Inv Real := ⟨inv⟩

@[simp] theorem inv_zero : (0 : Real)⁻¹ = 0 := by
  change inv 0 = 0
  simp [inv]

theorem mul_inv_cancel {x : Real} (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  change x * inv x = 1
  simpa [inv, hx] using Classical.choose_spec (exists_mul_right_inverse x hx)

noncomputable instance realField : Field Real := fieldOfInverse Real
  (fun h => (by decide : (0 : Rat) ≠ 1) (ofRat_inj.mp h))
  inv_zero mul_inv_cancel


end RH.GRH.Real

/-! ## Order and natural rounding -/

namespace RH.GRH.Real

open Kernel.Analysis Kernel.Algebra Std

/-- Representatives are strictly ordered when their tails have a positive rational gap. -/
def seqLT (a b : CauchySeq) : Prop :=
  ∃ d : Rat, 0 < d ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → a.val n + d ≤ b.val n

private theorem seqLT_transfer {a b c e : CauchySeq}
    (hac : CauchyEq a.val c.val) (hbe : CauchyEq b.val e.val)
    (h : seqLT a b) : seqLT c e := by
  obtain ⟨d, hd, N, hN⟩ := h
  obtain ⟨A, hA⟩ := hac (d / 4) (by grind)
  obtain ⟨B, hB⟩ := hbe (d / 4) (by grind)
  refine ⟨d / 2, by grind, max N (max A B), fun n hn => ?_⟩
  have g := hN n (by omega)
  have u := (ratAbs_le_iff _ _).mp (hA n (by omega))
  have v := (ratAbs_le_iff _ _).mp (hB n (by omega))
  grind

instance : LT Real where
  lt := Quotient.lift₂ seqLT fun _ _ _ _ hac hbe => propext
    ⟨seqLT_transfer hac hbe, seqLT_transfer (cauchyEq_symm hac) (cauchyEq_symm hbe)⟩

instance : LE Real where
  le x y := ¬ y < x

law ofSeq_lt_ofSeq (a b : CauchySeq) : ofSeq a < ofSeq b ↔ seqLT a b

law ofRat_lt_ofSeq (p : Rat) (a : CauchySeq) : ofRat p < ofSeq a ↔
    ∃ d : Rat, 0 < d ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → p + d ≤ a.val n

law ofSeq_lt_ofRat (a : CauchySeq) (p : Rat) : ofSeq a < ofRat p ↔
    ∃ d : Rat, 0 < d ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → a.val n + d ≤ p

theorem ofRat_lt_ofRat (p q : Rat) : ofRat p < ofRat q ↔ p < q := by
  constructor
  · rintro ⟨d, hd, N, hN⟩
    have h : p + d ≤ q := hN N (by omega)
    grind
  · intro h
    exact ⟨q - p, by grind, 0, fun _ _ => show p + (q - p) ≤ q by grind⟩

theorem ofRat_le_ofRat (p q : Rat) : ofRat p ≤ ofRat q ↔ p ≤ q := by
  change (¬ ofRat q < ofRat p) ↔ _
  rw [ofRat_lt_ofRat, Rat.not_lt]

theorem lt_irrefl (x : Real) : ¬ x < x := by
  induction x using Quotient.inductionOn with
  | _ a =>
    rintro ⟨d, hd, N, h⟩
    have g : a.val N + d ≤ a.val N := h N (by omega)
    grind

theorem lt_trans {x y z : Real} (hxy : x < y) (hyz : y < z) : x < z := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      induction z using Quotient.inductionOn with
      | _ c =>
        obtain ⟨d, hd, N, hN⟩ := hxy
        obtain ⟨e, he, M, hM⟩ := hyz
        refine ⟨d + e, by grind, max N M, fun n hn => ?_⟩
        have u : a.val n + d ≤ b.val n := hN n (by omega)
        have v : b.val n + e ≤ c.val n := hM n (by omega)
        change a.val n + (d + e) ≤ c.val n
        grind

theorem lt_asymm {x y : Real} (h : x < y) : ¬ y < x :=
  fun g => lt_irrefl x (lt_trans h g)

private theorem gaps_of_ne {a b : CauchySeq} (h : ¬ CauchyEq a.val b.val) :
    seqLT a b ∨ seqLT b a := by
  classical
  unfold CauchyEq at h
  simp only [Classical.not_forall, not_exists] at h
  obtain ⟨d, hd, hdif⟩ := h
  obtain ⟨A, hA⟩ := a.property (d / 4) (by grind)
  obtain ⟨B, hB⟩ := b.property (d / 4) (by grind)
  obtain ⟨m, hm, hmab⟩ := hdif (max A B)
  have ac (n : Nat) (hn : max A B ≤ n) :=
    (ratAbs_le_iff _ _).mp (hA m n (by omega) (by omega))
  have bc (n : Nat) (hn : max A B ≤ n) :=
    (ratAbs_le_iff _ _).mp (hB m n (by omega) (by omega))
  rw [ratAbs_le_iff] at hmab
  by_cases hab : a.val m < b.val m
  · left
    refine ⟨d / 2, by grind, max A B, fun n hn => ?_⟩
    have := ac n hn
    have := bc n hn
    grind
  · right
    refine ⟨d / 2, by grind, max A B, fun n hn => ?_⟩
    have := ac n hn
    have := bc n hn
    grind

theorem lt_trichotomy (x y : Real) : x < y ∨ x = y ∨ y < x := by
  classical
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      by_cases h : CauchyEq a.val b.val
      · exact Or.inr (Or.inl (Quotient.sound h))
      · obtain h | h := gaps_of_ne h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

instance : IsLinearOrder Real where
  le_refl := lt_irrefl
  le_trans x y z hxy hyz hzx := by
    rcases lt_trichotomy y x with h | rfl | h
    · exact hxy h
    · exact hyz hzx
    · exact hyz (lt_trans hzx h)
  le_antisymm x y hxy hyx := by
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (hyx h)
    · exact h
    · exact False.elim (hxy h)
  le_total x y := by
    by_cases h : x < y
    · exact Or.inl (lt_asymm h)
    · exact Or.inr h

instance : LawfulOrderLT Real where
  lt_iff x y := by
    change (x < y) ↔ (¬ y < x) ∧ ¬ ¬ x < y
    exact ⟨fun h => ⟨lt_asymm h, fun g => g h⟩, fun h => Classical.not_not.mp h.2⟩

theorem exists_rat_bounds (x : Real) : ∃ l u : Rat, ofRat l < x ∧ x < ofRat u := by
  induction x using Quotient.inductionOn with
  | _ a =>
    obtain ⟨M, _, hM⟩ := isCauchy_bounded a.property
    refine ⟨-M - 1, M + 1, ⟨1, by decide, 0, fun n _ => ?_⟩,
      ⟨1, by decide, 0, fun n _ => ?_⟩⟩
    · change (-M - 1) + 1 ≤ a.val n
      have := (ratAbs_le_iff _ _).mp (hM n)
      grind
    · change a.val n + 1 ≤ M + 1
      have := (ratAbs_le_iff _ _).mp (hM n)
      grind

theorem exists_rat_between {x y : Real} (h : x < y) : ∃ q : Rat, x < ofRat q ∧ ofRat q < y := by
  induction x using Quotient.inductionOn with
  | _ a =>
    induction y using Quotient.inductionOn with
    | _ b =>
      obtain ⟨d, hd, N, hN⟩ := h
      obtain ⟨A, hA⟩ := a.property (d / 4) (by grind)
      let k := max N A
      refine ⟨a.val k + d / 2, ⟨d / 4, by grind, k, fun n hn => ?_⟩,
        ⟨d / 4, by grind, k, fun n hn => ?_⟩⟩
      · change a.val n + d / 4 ≤ a.val k + d / 2
        have := (ratAbs_le_iff _ _).mp (hA n k (by dsimp [k] at *; omega) (by dsimp [k]; omega))
        grind
      · change (a.val k + d / 2) + d / 4 ≤ b.val n
        have g : a.val n + d ≤ b.val n := hN n (by dsimp [k] at *; omega)
        have := (ratAbs_le_iff _ _).mp (hA n k (by dsimp [k] at *; omega) (by dsimp [k]; omega))
        grind

theorem exists_nat_gt (x : Real) : ∃ n : Nat, x < ofRat (n : Rat) := by
  obtain ⟨_, u, _, hu⟩ := exists_rat_bounds x
  let n := u.ceil.toNat + 1
  refine ⟨n, lt_trans hu ((ofRat_lt_ofRat u (n : Rat)).mpr ?_)⟩
  have h : u.ceil < (n : Int) := by dsimp [n]; omega
  have h' := Rat.intCast_lt_intCast.mpr h
  have := Rat.le_ceil (x := u)
  change u < ((n : Int) : Rat)
  grind


private theorem add_lt_add_right_iff {x y : Real} (t : Real) :
    x + t < y + t ↔ x < y := by
  induction x, y, t using Quotient.inductionOn₃ with
  | _ a b c =>
    constructor
    · rintro ⟨d, hd, N, h⟩
      refine ⟨d, hd, N, fun n hn => ?_⟩
      have g : (a.val n + c.val n) + d ≤ b.val n + c.val n := h n hn
      change a.val n + d ≤ b.val n
      grind
    · rintro ⟨d, hd, N, h⟩
      refine ⟨d, hd, N, fun n hn => ?_⟩
      have g : a.val n + d ≤ b.val n := h n hn
      change (a.val n + c.val n) + d ≤ b.val n + c.val n
      grind

private theorem mul_lt_mul_pos_left {x y z : Real} (h : x < y) (hz : 0 < z) :
    z * x < z * y := by
  induction x, y, z using Quotient.inductionOn₃ with
  | _ a b c =>
    obtain ⟨d, hd, A, hA⟩ := h
    obtain ⟨e, he, B, hB⟩ := hz
    refine ⟨e * d, Rat.mul_pos he hd, max A B, fun n hn => ?_⟩
    have g : a.val n + d ≤ b.val n := hA n (by omega)
    have k : (0 : Rat) + e ≤ c.val n := hB n (by omega)
    have h₁ := Rat.mul_le_mul_of_nonneg_left g (by grind : 0 ≤ c.val n)
    have h₂ := Rat.mul_le_mul_of_nonneg_right (show e ≤ c.val n by grind) (Rat.le_of_lt hd)
    change c.val n * a.val n + e * d ≤ c.val n * b.val n
    grind

instance instOrderedRing : Lean.Grind.OrderedRing Real where
  add_le_left_iff c := not_congr (add_lt_add_right_iff c).symm
  zero_lt_one := (ofRat_lt_ofRat 0 1).mpr (by decide)
  mul_lt_mul_of_pos_left := mul_lt_mul_pos_left
  mul_lt_mul_of_pos_right {a b c} h hz := by
    rw [Lean.Grind.CommSemiring.mul_comm a c, Lean.Grind.CommSemiring.mul_comm b c]
    exact mul_lt_mul_pos_left h hz

noncomputable instance : DecidableLE Real := fun x y => Classical.propDecidable (x ≤ y)

noncomputable def abs (x : Real) : Real := if 0 ≤ x then x else -x

theorem least_nat {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k : Nat, P k → n ≤ k := by
  classical
  obtain ⟨m, hm⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases smaller : ∃ k, k < m ∧ P k
    · obtain ⟨k, hk, hp⟩ := smaller
      exact ih k hk hp
    · exact ⟨m, hm, fun k hp => Nat.le_of_not_lt (fun hk => smaller ⟨k, hk, hp⟩)⟩

private theorem exists_ceil (x : Real) :
    ∃ n : Nat, x ≤ ofRat (n : Rat) ∧ ∀ k : Nat, x ≤ ofRat (k : Rat) → n ≤ k := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact least_nat (P := fun k : Nat => x ≤ ofRat k) ⟨n, lt_asymm hn⟩

/-- The least natural number at least as large as the input. -/
noncomputable def ceil (x : Real) : Nat := (exists_ceil x).choose

theorem ceil_spec (x : Real) :
    x ≤ ofRat (ceil x : Rat) ∧ ∀ k : Nat, x ≤ ofRat (k : Rat) → ceil x ≤ k :=
  (exists_ceil x).choose_spec

/-- The natural floor, truncated at zero for negative inputs. -/
noncomputable def floor (x : Real) : Nat := (least_nat (exists_nat_gt x)).choose - 1

theorem floor_spec (x : Real) (hx : 0 ≤ x) :
    ofRat (floor x : Rat) ≤ x ∧ x < ofRat ((floor x + 1 : Nat) : Rat) := by
  let k := (least_nat (exists_nat_gt x)).choose
  have h := (least_nat (exists_nat_gt x)).choose_spec
  change x < ofRat (k : Rat) ∧ (∀ n : Nat, x < ofRat (n : Rat) → k ≤ n) at h
  have hk : k ≠ 0 := by
    intro e
    rw [e] at h
    exact hx h.1
  have succ : k - 1 + 1 = k := by omega
  change (¬ x < ofRat ((k - 1 : Nat) : Rat)) ∧ x < ofRat ((k - 1 + 1 : Nat) : Rat)
  rw [succ]
  exact ⟨fun g => by have := h.2 (k - 1) g; omega, h.1⟩

section
attribute [local ton_unfold] abs

law abs_of_nonneg {x : Real} (hx : 0 ≤ x) : abs x = x
law abs_of_neg {x : Real} (hx : x < 0) : abs x = -x

end

end RH.GRH.Real

/-! ## Dedekind completeness and square roots -/

namespace RH.GRH.Real
open Lean.Grind Std

noncomputable instance instScalar : Scalar Real where
  toField := inferInstance
  toLE := inferInstance
  toLT := inferInstance
  toIsLinearOrder := inferInstance
  toLawfulOrderLT := inferInstance
  toOrderedRing := inferInstance
  toIsCharP := inferInstance
  decideLE := fun _ _ => Classical.propDecidable _

end RH.GRH.Real


namespace RH.GRH.Real
open Kernel.Analysis Kernel.Algebra

private noncomputable def bisect (above : Rat → Prop) (lo hi : Rat) : Nat → Rat × Rat
  | 0 => (lo, hi)
  | n+1 => by
    classical
    let (a, b) := bisect above lo hi n
    let mid := (a + b) / 2
    exact if above mid then (a, mid) else (mid, b)

private theorem bisect_step (above : Rat → Prop) (lo hi : Rat) (n : Nat) :
    let I := bisect above lo hi n
    let J := bisect above lo hi (n+1)
    (J = (I.1, (I.1 + I.2) / 2) ∧ above ((I.1 + I.2) / 2)) ∨
    (J = ((I.1 + I.2) / 2, I.2) ∧ ¬above ((I.1 + I.2) / 2)) := by
  classical
  simp only [bisect]
  split <;> simp_all

private theorem bisect_brackets {above : Rat → Prop} {lo hi : Rat}
    (left : ¬above lo) (right : above hi) (n : Nat) :
    ¬above (bisect above lo hi n).1 ∧ above (bisect above lo hi n).2 := by
  induction n with
  | zero => exact ⟨left, right⟩
  | succ n ih =>
    rcases bisect_step above lo hi n with ⟨h, hm⟩ | ⟨h, hm⟩ <;> rw [h]
    · exact ⟨ih.1, hm⟩
    · exact ⟨hm, ih.2⟩

private theorem bisect_width (above : Rat → Prop) (lo hi : Rat) (n : Nat) :
    (bisect above lo hi n).2 - (bisect above lo hi n).1 = (hi-lo)*pow2Inv n := by
  induction n with
  | zero => simp [bisect, pow2Inv_zero]
  | succ n ih =>
    rw [pow2Inv_succ]
    rcases bisect_step above lo hi n with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> dsimp <;> grind

private theorem bisect_order (above : Rat → Prop) {lo hi : Rat} (h : lo < hi) (n : Nat) :
    (bisect above lo hi n).1 ≤ (bisect above lo hi n).2 := by
  have hw := bisect_width above lo hi n
  have hp := Rat.mul_pos (show 0 < hi-lo by grind) (pow2Inv_pos n)
  grind

private theorem bisect_nested (above : Rat → Prop) {lo hi : Rat} (h : lo < hi)
    {m n : Nat} (hmn : m ≤ n) :
    (bisect above lo hi m).1 ≤ (bisect above lo hi n).1 ∧
    (bisect above lo hi n).2 ≤ (bisect above lo hi m).2 := by
  induction hmn with
  | refl => exact ⟨Rat.le_refl, Rat.le_refl⟩
  | @step k hmn ih =>
    have ho := bisect_order above h k
    rcases bisect_step above lo hi k with ⟨hs, _⟩ | ⟨hs, _⟩ <;> rw [hs] <;> dsimp <;> grind

private theorem exists_small_width (above : Rat → Prop) {lo hi ε : Rat}
    (h : lo < hi) (he : 0 < ε) :
    ∃ n, (bisect above lo hi n).2 - (bisect above lo hi n).1 ≤ ε := by
  have hd : 0 < hi-lo := by grind
  obtain ⟨n, hn⟩ := exists_pow2Inv_le (ε / (hi-lo)) (Rat.mul_pos he (Rat.inv_pos.mpr hd))
  exact ⟨n, by rw [bisect_width, Rat.mul_comm]; exact (rat_le_div_iff hd).mp hn⟩

private theorem bisect_isCauchy (above : Rat → Prop) {lo hi : Rat} (h : lo < hi) :
    IsCauchy (fun n => (bisect above lo hi n).1) := by
  intro ε he
  obtain ⟨N, hN⟩ := exists_small_width above h he
  refine ⟨N, fun m n hm hn => ?_⟩
  have hm' := bisect_nested above h hm
  have hn' := bisect_nested above h hn
  have := bisect_order above h m
  have := bisect_order above h n
  rw [ratAbs_le_iff]
  grind

end RH.GRH.Real
namespace RH.GRH.Real
open Kernel.Analysis Kernel.Algebra

def IsUpperBound (S : Real → Prop) (x : Real) : Prop :=
  ∀ y, S y → y ≤ x

def IsLUB (S : Real → Prop) (x : Real) : Prop :=
  IsUpperBound S x ∧ ∀ z, IsUpperBound S z → x ≤ z

/-- Bisect a rational interval with a lower endpoint below a member of the
set and an upper endpoint bounding it. Its lower endpoints give a Cauchy
representative for the supremum. -/
theorem exists_isLUB (S : Real → Prop) (hne : ∃ x, S x)
    (hbdd : ∃ y, IsUpperBound S y) : ∃ x, IsLUB S x := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨z, hz⟩ := hbdd
  obtain ⟨lo, _, hlo, _⟩ := exists_rat_bounds x
  obtain ⟨_, hi, _, hhi⟩ := exists_rat_bounds z
  have hxz := hz x hx
  have h : lo < hi := (ofRat_lt_ofRat lo hi).mp (by grind)
  let above := fun q : Rat => IsUpperBound S (ofRat q)
  have left : ¬above lo := fun hc => by have := hc x hx; grind
  have right : above hi := fun y hy => by have := hz y hy; grind
  let I := bisect above lo hi
  let a : CauchySeq := ⟨fun n => (I n).1, bisect_isCauchy above h⟩
  refine ⟨ofSeq a, ?_, ?_⟩
  · intro y hy
    apply Classical.byContradiction
    intro hn
    obtain ⟨q, hgap, hqy⟩ := exists_rat_between (show ofSeq a < y by grind)
    obtain ⟨ε, he, N, hN⟩ := (ofSeq_lt_ofRat a q).mp hgap
    obtain ⟨m, hm⟩ := exists_small_width above h he
    let k := max N m
    have hkm : m ≤ k := Nat.le_max_right _ _
    have hkN : N ≤ k := Nat.le_max_left _ _
    have htail : (I k).1 + ε ≤ q := hN k hkN
    have nested := bisect_nested above h hkm
    have hend : (I k).2 ≤ q := by
      change (I m).2 - (I m).1 ≤ ε at hm
      change (I m).1 ≤ (I k).1 ∧ (I k).2 ≤ (I m).2 at nested
      grind
    have hle : ofRat (I k).2 ≤ ofRat q := by
      have hh := ofRat_lt_ofRat q (I k).2
      grind
    have := (bisect_brackets left right k).2 y hy
    change y ≤ ofRat (I k).2 at this
    grind
  · intro u hu
    apply Classical.byContradiction
    intro hn
    obtain ⟨q, huq, hgap⟩ := exists_rat_between (show u < ofSeq a by grind)
    obtain ⟨ε, he, N, hN⟩ := (ofRat_lt_ofSeq q a).mp hgap
    have ht : q + ε ≤ (I N).1 := hN N (Nat.le_refl _)
    have hq := (ofRat_lt_ofRat q (I N).1).mpr (by grind)
    apply (bisect_brackets left right N).1
    intro y hy
    change y ≤ ofRat (I N).1
    have := hu y hy
    grind

end RH.GRH.Real
namespace RH.GRH.Real
open Lean.Grind Std

private theorem improve_lower {F : Type} [Scalar F] {a x : F} (ha : 0 ≤ a) (h : a*a < x) :
    ∃ b, a < b ∧ b*b ≤ x := by
  let g := x - a*a
  let c := 2*a + g + 2
  have hg : 0 < g := by dsimp [g]; grind only
  have hc : 0 < c := by dsimp [c]; grind only
  let d := g*c⁻¹
  have hd : 0 < d := OrderedRing.mul_pos hg (Field.IsOrdered.inv_pos_iff.mpr hc)
  have hdc : d*c = g := by
    have := Field.inv_mul_cancel (show c ≠ 0 by grind only)
    dsimp [d]
    grind only
  have hd1 : d ≤ 1 := (Field.IsOrdered.mul_le_mul_iff_of_pos_right hc).mp (by
    rw [hdc]
    dsimp [c]
    grind only)
  have hsum : 2*a + d ≤ c := by dsimp [c]; grind only
  have := OrderedRing.mul_le_mul_of_nonneg_right hsum (show 0 ≤ d by grind only)
  exact ⟨a+d, by grind only, by dsimp [g] at hdc; grind only⟩

private theorem improve_upper {F : Type} [Scalar F] {a x : F} (ha : 0 ≤ a) (hx : 0 ≤ x)
    (h : x < a*a) : ∃ b, 0 ≤ b ∧ b < a ∧ x ≤ b*b := by
  have hap : 0 < a := by
    by_cases h0 : a = 0
    · subst a; grind only
    · grind only
  let c := 2*a
  have hc : 0 < c := by dsimp [c]; grind only
  let b := (a*a+x)*c⁻¹
  have hc' := Field.inv_mul_cancel (show c ≠ 0 by grind only)
  have he : b*c = a*a + x := by dsimp [b]; grind only
  have hb := OrderedRing.mul_nonneg (show 0 ≤ a*a+x by grind only)
    (show 0 ≤ c⁻¹ by have := Field.IsOrdered.inv_pos_iff.mpr hc; grind only)
  have hba : b < a := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hc).mp (by
    rw [he]
    dsimp [c]
    grind only)
  have hsq := OrderedRing.sq_nonneg (a := a-b)
  exact ⟨b, hb, hba, by dsimp [c] at he; grind only⟩

private theorem exists_sqrt {x : Real} (hx : 0 ≤ x) : ∃ a, 0 ≤ a ∧ a*a = x := by
  let S := fun r : Real => 0 ≤ r ∧ r*r ≤ x
  have h0 : S 0 := ⟨by grind only, by grind only⟩
  have hbd : IsUpperBound S (x+1) := by
    intro r hr
    obtain ⟨_, hr⟩ := hr
    by_cases h : 1 ≤ r
    · have := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ r by grind only)
      grind only
    · grind only
  obtain ⟨a, hub, hleast⟩ := exists_isLUB S ⟨0, h0⟩ ⟨x+1, hbd⟩
  have ha := hub 0 h0
  refine ⟨a, ha, ?_⟩
  by_cases hsmall : a*a < x
  · obtain ⟨b, hab, hbx⟩ := improve_lower ha hsmall
    have := hub b ⟨by grind only, hbx⟩
    grind only
  by_cases hlarge : x < a*a
  · obtain ⟨b, hb, hba, hxb⟩ := improve_upper ha hx hlarge
    have := hleast b (by
      intro r hr
      obtain ⟨_, hr⟩ := hr
      by_cases h : b < r
      · have : b*b < r*r := by ton_nonneg using [hb, h]
        grind only
      · grind only)
    grind only
  grind only

/-- The nonnegative square root, extended by zero on negative inputs. -/
noncomputable def sqrt (x : Real) : Real := if h : 0 ≤ x then (exists_sqrt h).choose else 0

theorem sqrt_nonneg (x : Real) : 0 ≤ sqrt x := by
  unfold sqrt
  split
  · exact (exists_sqrt (by assumption)).choose_spec.1
  · grind only

theorem sqrt_sq {x : Real} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  rw [sqrt, dite_eq_left hx]
  exact (exists_sqrt hx).choose_spec.2

theorem sqrt_mono {x y : Real} (h : x ≤ y) : sqrt x ≤ sqrt y := by
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := by grind only
    by_cases hlt : sqrt y < sqrt x
    · have hs : sqrt y * sqrt y < sqrt x * sqrt x := by ton_nonneg using [sqrt_nonneg y, hlt]
      rw [sqrt_sq hy, sqrt_sq hx] at hs
      grind only
    · grind only
  · rw [sqrt, dite_eq_right hx]
    exact sqrt_nonneg y

end RH.GRH.Real

/-! ## The real exponential series -/

namespace RH.GRH.Real

open Kernel.Analysis Kernel.Algebra

def expTerm (x : Rat) (k : Nat) : Rat := ratPow x k / (fact k : Rat)

theorem expTerm_nonneg {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k := by
  have hp := ratPow_nonneg hx k
  have hf := Rat.natCast_pos.mpr (fact_pos k)
  exact rat_div_nonneg hp hf

theorem expTerm_abs_le {x M : Rat} (hx : ratAbs x ≤ M) (k : Nat) :
    ratAbs (expTerm x k) ≤ expTerm M k := by
  have hf := Rat.natCast_pos.mpr (fact_pos k)
  rw [expTerm, ratAbs_div_pos hf, ratAbs_pow, expTerm]
  exact rat_div_le_div_of_le_left (ratPow_mono (ratAbs_nonneg x) hx k) hf

theorem expTerm_step (x : Rat) (k : Nat) :
    expTerm x (k+1) * ((k : Rat) + 1) = expTerm x k * x := by
  have hf : (fact k : Rat) ≠ 0 := by have := Rat.natCast_pos.mpr (fact_pos k); grind
  have hk : (k : Rat) + 1 ≠ 0 := by have := Rat.natCast_nonneg (a := k); grind
  simp only [expTerm, ratPow_succ, fact, Rat.natCast_mul, Rat.natCast_add]
  grind

private theorem expTerm_contract {M : Rat} (hM : 0 ≤ M) {k : Nat} (hk : 2*M ≤ (k : Rat)) :
    2 * expTerm M (k+1) ≤ expTerm M k := by
  have h := expTerm_step M k
  have hn := expTerm_nonneg hM k
  have hkpos : 0 < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind
  apply Rat.le_of_mul_le_mul_right (hc := hkpos)
  have := Rat.mul_le_mul_of_nonneg_left (show 2 * M ≤ (k : Rat) + 1 by grind) hn
  grind

private theorem expTerm_decay {M : Rat} (hM : 0 ≤ M) {K : Nat} (hK : 2*M ≤ (K : Rat)) (j : Nat) :
    expTerm M (K+j) * ((j : Rat)+1) ≤ expTerm M K := by
  induction j with
  | zero => simp only [Nat.add_zero]; grind
  | succ j ih =>
    have hk : 2*M ≤ ((K+j : Nat) : Rat) := by
      have := Rat.natCast_le_natCast.mpr (Nat.le_add_right K j)
      grind
    have hc := expTerm_contract hM hk
    have hn := expTerm_nonneg hM (K+j+1)
    have hj : 0 ≤ (j : Rat) + 1 := by have := Rat.natCast_nonneg (a := j); grind
    have left := Rat.mul_le_mul_of_nonneg_right hc hj
    have extra := Rat.mul_nonneg hn (Rat.natCast_nonneg (a := j))
    rw [show K + j.succ = K + j + 1 by omega, show ((j.succ : Nat) : Rat) = (j : Rat) + 1 from Rat.natCast_add j 1]
    grind

private theorem expTerm_small {M ε : Rat} (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ L : Nat, 2*M ≤ (L : Rat) ∧ 2*expTerm M L ≤ ε := by
  obtain ⟨K,hK⟩ := archimedean_nat (2*M)
  obtain ⟨j,hj⟩ := archimedean_nat (2*expTerm M K / ε)
  have h := expTerm_decay hM (Rat.le_of_lt hK) j
  refine ⟨K+j, ?_, ?_⟩
  · have := Rat.natCast_le_natCast.mpr (Nat.le_add_right K j)
    grind
  · have s := (rat_div_lt_iff he).mp hj
    have hn : 0 < (j : Rat) + 1 := by have := Rat.natCast_nonneg (a := j); grind
    apply Rat.le_of_mul_le_mul_right (hc := hn)
    have hh := Rat.mul_le_mul_of_nonneg_left h (show (0 : Rat) ≤ 2 by decide)
    grind

private theorem exp_tail {x M : Rat} {L : Nat} (hx : ratAbs x ≤ M)
    (hL : 2*M ≤ (L : Rat)) (j : Nat) :
    ratAbs (sumFirst (expTerm x) (L+j) - sumFirst (expTerm x) L) ≤
      2*expTerm M L - 2*expTerm M (L+j) := by
  have hM : 0 ≤ M := Rat.le_trans (ratAbs_nonneg x) hx
  induction j with
  | zero => rw [Nat.add_zero, ratAbs_le_iff]; grind
  | succ j ih =>
    have hc := expTerm_contract hM (k := L+j) (by
      have := Rat.natCast_le_natCast.mpr (Nat.le_add_right L j)
      grind)
    have ha := expTerm_abs_le hx (L+j)
    have tri := ratAbs_tri (sumFirst (expTerm x) (L+j) - sumFirst (expTerm x) L) (expTerm x (L+j))
    rw [show L+j.succ = (L+j)+1 by omega, sumFirst,
       show sumFirst (expTerm x) (L+j) + expTerm x (L+j) - sumFirst (expTerm x) L =
         (sumFirst (expTerm x) (L+j) - sumFirst (expTerm x) L) + expTerm x (L+j) by grind]
    grind

private theorem exp_uniform_tail {M ε : Rat} (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ L : Nat, ∀ x : Rat, ratAbs x ≤ M → ∀ n : Nat, L ≤ n →
      ratAbs (expSeries x n - sumFirst (expTerm x) L) ≤ ε := by
  obtain ⟨L, hL, hsmall⟩ := expTerm_small hM he
  refine ⟨L, fun x hx n hn => ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show L ≤ n + 1 by omega)
  have ht := exp_tail hx hL j
  have hnn := expTerm_nonneg hM (L+j)
  change ratAbs (sumFirst (expTerm x) (n+1) - _) ≤ _
  rw [hj]
  grind

private theorem expPow_cauchy {a : Nat → Rat} (ha : IsCauchy a) (k : Nat) :
    IsCauchy (fun n => ratPow (a n) k) := by
  induction k with
  | zero => exact isCauchy_const 1
  | succ k ih => exact isCauchy_mul ih ha

private theorem expPow_equiv {a b : CauchySeq} (hab : CauchyEq a.val b.val) (k : Nat) :
    CauchyEq (fun n => ratPow (a.val n) k) (fun n => ratPow (b.val n) k) := by
  induction k with
  | zero => exact cauchyEq_refl (fun _ => 1)
  | succ k ih => exact cauchyEq_mul (expPow_cauchy a.property k) b.property ih hab

private theorem expPartial_cauchy (a : CauchySeq) (L : Nat) :
    IsCauchy (fun n => sumFirst (expTerm (a.val n)) L) := by
  induction L with
  | zero => exact isCauchy_const 0
  | succ k ih =>
    apply isCauchy_add ih
    have h := isCauchy_mul (expPow_cauchy a.property k) (isCauchy_const (fact k : Rat)⁻¹)
    simpa only [expTerm, Rat.div_def] using h

private theorem expPartial_equiv {a b : CauchySeq} (hab : CauchyEq a.val b.val) (L : Nat) :
    CauchyEq (fun n => sumFirst (expTerm (a.val n)) L)
      (fun n => sumFirst (expTerm (b.val n)) L) := by
  induction L with
  | zero => exact cauchyEq_refl (fun _ => 0)
  | succ k ih =>
    apply cauchyEq_add ih
    have h := cauchyEq_mul (expPow_cauchy a.property k) (isCauchy_const (fact k : Rat)⁻¹)
        (expPow_equiv hab k) (cauchyEq_refl (fun _ => (fact k : Rat)⁻¹))
    simpa only [expTerm, Rat.div_def] using h

/-- The exponential series remains Cauchy when the argument and truncation both vary. -/
theorem expSeries_isCauchy (a : CauchySeq) : IsCauchy (fun n => expSeries (a.val n) n) := by
  intro ε he
  obtain ⟨M, hM, hb⟩ := isCauchy_bounded a.property
  obtain ⟨L, hL⟩ := exp_uniform_tail (Rat.le_of_lt hM) (show 0 < ε / 3 by grind)
  obtain ⟨N, hN⟩ := expPartial_cauchy a L (ε/3) (by grind)
  refine ⟨max L N, fun m n hm hn => ?_⟩
  have left := (ratAbs_le_iff _ _).mp (hL (a.val m) (hb m) m (by omega))
  have right := (ratAbs_le_iff _ _).mp (hL (a.val n) (hb n) n (by omega))
  have middle := (ratAbs_le_iff _ _).mp (hN m n (by omega) (by omega))
  rw [ratAbs_le_iff]
  grind

theorem expSeries_cauchyEq {a b : CauchySeq} (hab : CauchyEq a.val b.val) :
    CauchyEq (fun n => expSeries (a.val n) n) (fun n => expSeries (b.val n) n) := by
  intro ε he
  obtain ⟨A, hA, ha⟩ := isCauchy_bounded a.property
  obtain ⟨B, hB, hb⟩ := isCauchy_bounded b.property
  obtain ⟨L, hL⟩ := exp_uniform_tail (show 0 ≤ A+B by grind) (show 0 < ε/3 by grind)
  obtain ⟨N, hN⟩ := expPartial_equiv hab L (ε/3) (by grind)
  refine ⟨max L N, fun n hn => ?_⟩
  have left := (ratAbs_le_iff _ _).mp (hL (a.val n) (by have := ha n; grind) n (by omega))
  have right := (ratAbs_le_iff _ _).mp (hL (b.val n) (by have := hb n; grind) n (by omega))
  have middle := (ratAbs_le_iff _ _).mp (hN n (by omega))
  rw [ratAbs_le_iff]
  grind

/-- The diagonal of the exponential power series descends to the real completion. -/
def exp : Real → Real := Quotient.lift
  (fun a : CauchySeq => ofSeq ⟨fun n => expSeries (a.val n) n, expSeries_isCauchy a⟩)
  (fun _ _ h => ofSeq_eq_iff.mpr (expSeries_cauchyEq h))

private theorem expSeries_at_zero (n : Nat) : expSeries 0 n = 1 := by
  induction n with
  | zero => change (0 : Rat) + 1 / 1 = 1; grind
  | succ n ih =>
    change expSeries 0 n + ratPow 0 (n+1) / _ = 1
    rw [ih, ratPow_zero_left (Nat.succ_pos n)]
    grind

@[simp] theorem exp_zero : exp 0 = 1 := ofSeq_congr expSeries_at_zero

private theorem expSeries_ge_linear {q : Rat} (hq : 0 ≤ q) {n : Nat} (hn : 1 ≤ n) :
    1 + q ≤ expSeries q n := by
  cases n with
  | zero => omega
  | succ j =>
    induction j with
    | zero =>
      change 1 + q ≤ (0 + 1 / 1) + ratPow q 1 / (fact 1 : Rat)
      rw [ratPow_one, show fact 1 = 1 by rfl]
      grind
    | succ j ih =>
      have h := expTerm_nonneg hq (j+2)
      change 1 + q ≤ expSeries q (j+1) + expTerm q (j+2)
      have hprev := ih (by omega)
      grind

theorem add_one_le_exp_of_nonneg {x : Real} (hx : 0 ≤ x) : 1 + x ≤ exp x := by
  by_cases hz : x = 0
  · subst x
    rw [exp_zero, Lean.Grind.Semiring.add_zero]
    exact Std.IsPreorder.le_refl _
  have hpos : 0 < x := by grind
  induction x using Quotient.inductionOn with | _ a =>
    obtain ⟨d, hd, A, hA⟩ := (ofRat_lt_ofSeq 0 a).mp hpos
    rintro ⟨e, he, B, hB⟩
    let n := max A (max B 1)
    have ha := hA n (show A ≤ n from Nat.le_max_left _ _)
    have hgap : expSeries (a.val n) n + e ≤ 1 + a.val n := hB n (by dsimp [n]; omega)
    have hlin := expSeries_ge_linear (show 0 ≤ a.val n by grind) (show 1 ≤ n by dsimp [n]; omega)
    grind

theorem exp_unbounded (y : Real) : ∃ x : Real, y < exp x := by
  obtain ⟨n, hy⟩ := exists_nat_gt y
  have hq := (ofRat_le_ofRat 0 (n : Rat)).mpr Rat.natCast_nonneg
  have he := add_one_le_exp_of_nonneg hq
  exact ⟨ofRat n, by grind⟩

theorem exp_one_lt_three : exp 1 < 3 := by
  refine ⟨1/6, by exact rat_div_pos (by decide) (by decide), 3, fun n hn => ?_⟩
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n+1 by omega)
  have ht := exp_tail (x := 1) (M := 1) (L := 3) (by decide) (show (2 : Rat)*1 ≤ 3 by grind) j
  have hnn := expTerm_nonneg (x := 1) (by decide) (3+j)
  have hs : sumFirst (expTerm 1) 3 = 5/2 := by decide +kernel
  have hc : expTerm 1 3 = 1/6 := by
    change ratPow 1 3 / (fact 3 : Rat) = 1/6
    rw [ratPow_one_left, show fact 3 = 6 by rfl]
    rfl
  have hl := (ratAbs_le_iff _ _).mp ht
  change expSeries 1 n + 1/6 ≤ 3
  change sumFirst (expTerm 1) (n+1) + 1/6 ≤ 3
  rw [hj]
  rw [hs, hc] at hl
  have hnum : (5 : Rat)/2 + 2*(1/6) + 1/6 = 3 := by decide +kernel
  grind only

/-- A rational argument between zero and one half has a geometric majorant for its tail. -/
theorem exp_ofRat_le {q : Rat} (hq : 0 ≤ q) (hsmall : 2*q ≤ 1) :
    exp (ofRat q) ≤ ofRat (1+2*q) := by
  rintro ⟨d, hd, N, hN⟩
  have hgap : 1 + 2*q + d ≤ expSeries q N := hN N (Nat.le_refl _)
  have hx : ratAbs q ≤ q := (ratAbs_le_iff q q).mpr (by grind)
  have ht := exp_tail (L := 1) hx hsmall N
  have hl := (ratAbs_le_iff _ _).mp ht
  have hnn := expTerm_nonneg hq (1+N)
  have hc : expTerm q 1 = q := by
    rw [expTerm, ratPow_one, show fact 1 = 1 by rfl]; grind
  have hs : sumFirst (expTerm q) 1 = 1 := by
    change (0 : Rat) + 1 / 1 = 1; grind
  change 1 + 2*q + d ≤ sumFirst (expTerm q) (N+1) at hgap
  rw [Nat.add_comm 1 N, hc, hs] at hl
  rw [Nat.add_comm 1 N] at hnn
  grind

end RH.GRH.Real

namespace RH.GRH.Real

open Kernel.Analysis Kernel.Algebra

private def expDiagonal (x y : Rat) (k i : Nat) : Rat :=
  expTerm x i * expTerm y (k - i)

/-- Multiplying the next diagonal by its index splits its weight into the two indices. -/
private theorem expDiagonal_step (x y : Rat) (k : Nat) :
    sumFirst (expDiagonal x y (k+1)) (k+2) * ((k : Rat)+1) =
    sumFirst (expDiagonal x y k) (k+1) * (x+y) := by
  let previous := expDiagonal x y k
  let next := expDiagonal x y (k+1)
  let left := fun i : Nat => next i * (i : Rat)
  let right := fun i : Nat => next i * ((k+1-i : Nat) : Rat)
  have split : sumFirst next (k+2) * ((k : Rat)+1) =
      sumFirst left (k+2) + sumFirst right (k+2) := by
    rw [← sumFirst_mul_right, ← sumFirst_add_fn]
    apply sumFirst_congr
    intro i hi
    have hsum : i + (k+1-i) = k+1 := by omega
    have eq := congrArg (fun n : Nat => (n : Rat)) hsum
    simp only [Rat.natCast_add] at eq
    dsimp [left, right]
    grind only
  have hl : sumFirst left (k+2) = sumFirst previous (k+1) * x := by
    rw [sumFirst_shift left (k+1), ← sumFirst_mul_right]
    have hz : left 0 = 0 := by dsimp [left]; grind only
    rw [hz, Rat.zero_add]
    apply sumFirst_congr
    intro i _
    have hrest : k + 1 - (i + 1) = k - i := by omega
    dsimp [left, next, previous, expDiagonal]
    rw [hrest, Rat.natCast_add]
    have h := congrArg (fun t : Rat => t * expTerm y (k-i)) (expTerm_step x i)
    change expTerm x (i+1) * ((i : Rat)+1) * expTerm y (k-i) =
      expTerm x i * x * expTerm y (k-i) at h
    grind only
  have hr : sumFirst right (k+2) = sumFirst previous (k+1) * y := by
    change sumFirst right (k+1) + right (k+1) = _
    have hz : right (k+1) = 0 := by dsimp [right]; simp only [Nat.sub_self]; grind only
    rw [hz, Rat.add_zero, ← sumFirst_mul_right]
    apply sumFirst_congr
    intro i hi
    dsimp [right, next, previous, expDiagonal]
    rw [show k+1-i = (k-i)+1 by omega, Rat.natCast_add]
    have h := congrArg (fun t : Rat => expTerm x i * t) (expTerm_step y (k-i))
    change expTerm x i * (expTerm y ((k-i)+1) * (((k-i : Nat) : Rat)+1)) =
      expTerm x i * (expTerm y (k-i) * y) at h
    grind only
  change sumFirst next (k+2) * ((k : Rat)+1) = sumFirst previous (k+1) * (x+y)
  rw [split, hl, hr]
  grind only

theorem expTerm_convolution (x y : Rat) (k : Nat) :
    sumFirst (fun i => expTerm x i * expTerm y (k-i)) (k+1) = expTerm (x+y) k := by
  change sumFirst (expDiagonal x y k) (k+1) = _
  induction k with
  | zero =>
    simp only [sumFirst, expDiagonal, Nat.sub_self, expTerm, ratPow_zero, fact]
    grind only
  | succ k ih =>
    have h := expDiagonal_step x y k
    rw [ih, ← expTerm_step (x+y) k] at h
    have hpos : 0 < (k : Rat) + 1 := by have := Rat.natCast_nonneg (a := k); grind only
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right (hc := hpos)
      rw [h]
      grind only
    · apply Rat.le_of_mul_le_mul_right (hc := hpos)
      rw [h]
      grind only

theorem expTerm_add_convolution (x y : Rat) (k : Nat) :
    expTerm (x+y) k = sumFirst (fun i => expTerm x i * expTerm y (k-i)) (k+1) :=
  (expTerm_convolution x y k).symm

theorem expSeries_add_convolution (x y : Rat) (n : Nat) :
    expSeries (x+y) n =
      sumFirst (fun k => sumFirst (fun i => expTerm x i * expTerm y (k-i)) (k+1)) (n+1) :=
  sumFirst_congr fun k _ => expTerm_add_convolution x y k

end RH.GRH.Real

namespace RH.GRH.Real
open Kernel.Analysis Kernel.Algebra

/-- Finite reindexing of a triangular Cauchy product by its first coordinate. -/
theorem conv_rows (f g : Nat → Rat) (L : Nat) :
    sumFirst (fun k => sumFirst (fun i => f i * g (k-i)) (k+1)) L =
      sumFirst (fun i => f i * sumFirst g (L-i)) L :=
  by simpa only [sumFirst_eq_prefixSum] using Kernel.Analysis.prefixSum_convolution_rows f g L

private theorem exp_clip_bound {x M : Rat} (hx : ratAbs x ≤ M) (K i : Nat) :
    ratAbs (truncate (expTerm x) K i) ≤ expTerm M i := by
  by_cases hi : i < K
  · simpa only [truncate, ite_eq_left hi] using expTerm_abs_le hx i
  · simp only [truncate, ite_eq_right hi]
    have h := expTerm_nonneg (Rat.le_trans (ratAbs_nonneg x) hx) i
    rw [ratAbs_le_iff]
    grind

private theorem clippedCoeff_bound {x y M : Rat} (hx : ratAbs x ≤ M) (hy : ratAbs y ≤ M)
    (K k : Nat) : ratAbs (truncatedConvolution (expTerm x) (expTerm y) K k) ≤ expTerm (M+M) k := by
  rw [← expTerm_convolution M M k]
  unfold truncatedConvolution
  rw [← sumFirst_eq_prefixSum]
  apply sumFirst_abs_le_sumFirst
  intro i _
  rw [ratAbs_mul]
  exact rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) (exp_clip_bound hx K i)
    (exp_clip_bound hy K (k-i))

private theorem rectangle_error {x y M : Rat} (hx : ratAbs x ≤ M) (hy : ratAbs y ≤ M) (K : Nat) :
    ratAbs (sumFirst (expTerm x) K * sumFirst (expTerm y) K - sumFirst (expTerm (x+y)) K) ≤
      sumFirst (expTerm (M+M)) (K+K) - sumFirst (expTerm (M+M)) K := by
  let c := truncatedConvolution (expTerm x) (expTerm y) K
  have rect : sumFirst (expTerm x) K * sumFirst (expTerm y) K = sumFirst c (K+K) :=
    by simpa only [sumFirst_eq_prefixSum] using prefixSum_mul_convolution (expTerm x) (expTerm y) K
  have head : sumFirst c K = sumFirst (expTerm (x+y)) K := by
    apply sumFirst_congr
    intro k hk
    dsimp only [c]
    rw [truncatedConvolution_of_lt hk, ← sumFirst_eq_prefixSum]
    exact expTerm_convolution x y k
  rw [rect, sumFirst_add, head, sumFirst_add]
  have h := sumFirst_abs_le_sumFirst (f := fun j => c (K+j))
    (bound := fun j => expTerm (M+M) (K+j)) (n := K) (fun j _ => clippedCoeff_bound hx hy K (K+j))
  rw [show sumFirst (expTerm (x+y)) K + sumFirst (fun j => c (K+j)) K -
      sumFirst (expTerm (x+y)) K = sumFirst (fun j => c (K+j)) K by grind]
  grind

theorem exp_add (x y : Real) : exp (x+y) = exp x * exp y := by
  induction x,y using Quotient.inductionOn₂ with | _ a b =>
    apply ofSeq_eq_iff.mpr
    intro ε he
    obtain ⟨A, hA, ha⟩ := isCauchy_bounded a.property
    obtain ⟨B, hB, hb⟩ := isCauchy_bounded b.property
    let M := A+B
    obtain ⟨N, hN⟩ := expSeries_isCauchy (CauchySeq.const (M+M)) ε he
    refine ⟨N, fun n hn => ?_⟩
    have he₁ := rectangle_error (x := a.val n) (y := b.val n) (M := M)
      (by have := ha n; dsimp [M]; grind) (by have := hb n; dsimp [M]; grind) (n+1)
    have he₂ := (ratAbs_le_iff _ _).mp (hN (n+n+1) n (by omega) hn)
    change ratAbs (expSeries (a.val n+b.val n) n - expSeries (a.val n) n * expSeries (b.val n) n) ≤ ε
    rw [ratAbs_sub_comm]
    apply Rat.le_trans he₁
    rw [show n+1+(n+1) = (n+n+1)+1 by omega]
    exact he₂.2

private theorem exp_neg_prod (x : Real) : exp x * exp (-x) = 1 := by
  rw [← exp_add, show x + -x = 0 by grind, exp_zero]

theorem exp_ne_zero (x : Real) : exp x ≠ 0 := by
  intro h
  have e := exp_neg_prod x
  rw [h, Lean.Grind.Semiring.zero_mul] at e
  exact Lean.Grind.Field.zero_ne_one e

theorem exp_neg (x : Real) : exp (-x) = (exp x)⁻¹ := by
  have e := exp_neg_prod x
  have hn := exp_ne_zero x
  calc
    exp (-x) = ((exp x)⁻¹ * exp x) * exp (-x) := by rw [Lean.Grind.CommSemiring.mul_comm (exp x)⁻¹ (exp x), mul_inv_cancel hn, Lean.Grind.Semiring.one_mul]
    _ = (exp x)⁻¹ := by rw [Lean.Grind.Semiring.mul_assoc, e, Lean.Grind.Semiring.mul_one]

theorem exp_pos (x : Real) : 0 < exp x := by
  have hh : x = x/2 + x/2 := by grind
  let u := exp (x/2)
  have hu : u ≠ 0 := exp_ne_zero _
  have e : exp x = u*u := congrArg exp hh |>.trans (exp_add _ _)
  rw [e]
  by_cases hp : 0 < u
  · exact Lean.Grind.OrderedRing.mul_pos hp hp
  · have hn : 0 < -u := by grind
    have h := Lean.Grind.OrderedRing.mul_pos hn hn
    grind

theorem exp_strictMono {x y : Real} (hxy : x < y) : exp x < exp y := by
  have hd : 0 ≤ y-x := by grind
  have h₁ := add_one_le_exp_of_nonneg hd
  have h₂ : 1 < exp (y-x) := by grind
  have h := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_left h₂ (exp_pos x)
  have e : y = x + (y-x) := by grind
  rw [e, exp_add]
  simpa only [Lean.Grind.Semiring.mul_one] using h

/-- Every interval just above one contains an exponential with positive argument. -/
theorem exists_pos_exp_lt {y : Real} (hy : 1 < y) : ∃ t : Real, 0 < t ∧ exp t < y := by
  classical
  let u : Real := if (y-1)/2 ≤ 1/2 then (y-1)/2 else 1/2
  have hu : 0 < u ∧ u ≤ (y-1)/2 ∧ u ≤ 1/2 := by dsimp [u]; split <;> grind
  obtain ⟨q, hq, hqu⟩ := exists_rat_between hu.1
  have hq0 : 0 < q := (ofRat_lt_ofRat 0 q).mp hq
  have hs : ofRat (2*q) ≤ ofRat 1 := by change (2 : Real)*ofRat q ≤ 1; grind
  have he := exp_ofRat_le (Rat.le_of_lt hq0) ((ofRat_le_ofRat (2*q) 1).mp hs)
  change exp (ofRat q) ≤ 1+2*ofRat q at he
  exact ⟨ofRat q, hq, by grind⟩

private theorem expTerm_even_nonneg (q : Rat) (j : Nat) : 0 ≤ expTerm q (2*j) := by
  rw [expTerm, show 2*j = j+j by omega, ratPow_add]
  exact rat_div_nonneg (rat_sq_nonneg (ratPow q j)) (Rat.natCast_pos.mpr (fact_pos _))

private theorem expTerm_pair_nonneg {q : Rat} (hq : -1 ≤ q) (j : Nat) :
    0 ≤ expTerm q (2*j) + expTerm q (2*j+1) := by
  let k := 2*j
  have h := expTerm_step q k
  have he : 0 ≤ expTerm q k := expTerm_even_nonneg q j
  have hd : 0 < (k : Rat)+1 := by have := Rat.natCast_nonneg (a := k); grind
  have hp := Rat.mul_nonneg he (show 0 ≤ (k : Rat)+1+q by have := Rat.natCast_nonneg (a := k); grind)
  change 0 ≤ expTerm q k + expTerm q (k+1)
  apply Rat.le_of_mul_le_mul_right (hc := hd)
  grind

private theorem expPartial_ge_tangent {q : Rat} (hq : -1 ≤ q) {n : Nat} (hn : 1 ≤ n) :
    1+q ≤ expSeries q n := by
  have odd : ∀ j, 1+q ≤ expSeries q (2*j+1) := by
    intro j
    induction j with
    | zero =>
      change 1 + q ≤ (0 + 1 / 1) + ratPow q 1 / (fact 1 : Rat)
      rw [ratPow_one, show fact 1 = 1 by rfl]
      grind
    | succ j ih =>
      have pair := expTerm_pair_nonneg hq (j+1)
      rw [show 2*j.succ+1 = (2*j+1)+1+1 by omega]
      change 1+q ≤ expSeries q (2*j+1) + expTerm q (2*j+1+1) + expTerm q (2*j+1+1+1)
      rw [show 2*(j+1) = 2*j+1+1 by omega] at pair
      grind
  let j := (n-1)/2
  have cases : n = 2*j+1 ∨ n = 2*j+2 := by dsimp [j]; omega
  rcases cases with h | h
  · rw [h]; exact odd j
  · rw [h]
    change 1+q ≤ expSeries q (2*j+1) + expTerm q (2*j+2)
    have h₁ := odd j
    have h₂ := expTerm_even_nonneg q (j+1)
    rw [show 2*(j+1) = 2*j+2 by omega] at h₂
    grind

theorem add_one_le_exp (x : Real) : x + 1 ≤ exp x := by
  by_cases hs : x ≤ -1
  · have := exp_pos x; grind
  have hp : ofRat (-1) < x := by change -1 < x; grind
  induction x using Quotient.inductionOn with | _ a =>
    obtain ⟨d, hd, A, hA⟩ := (ofRat_lt_ofSeq (-1) a).mp hp
    rintro ⟨e, he, B, hB⟩
    let n := max A (max B 1)
    have ha := hA n (show A ≤ n from Nat.le_max_left _ _)
    have hgap : expSeries (a.val n) n + e ≤ a.val n + 1 := hB n (by dsimp [n]; omega)
    have hlin := expPartial_ge_tangent (show -1 ≤ a.val n by grind) (show 1 ≤ n by dsimp [n]; omega)
    grind

end RH.GRH.Real

/-! ## The real logarithm -/

namespace RH.GRH.Real

open Lean.Grind Std

private theorem exp_le_iff_le {x y : Real} : exp x ≤ exp y ↔ x ≤ y := by
  constructor
  · intro h
    by_cases hlt : y < x
    · have := exp_strictMono hlt; grind only
    · grind only
  · intro h
    by_cases hlt : x < y
    · have := exp_strictMono hlt; grind only
    · have e : x = y := by grind only
      rw [e]
      grind only

theorem exp_injective {x y : Real} (h : exp x = exp y) : x = y := by
  have hxy := (@exp_le_iff_le x y).mp (by rw [h]; grind only)
  have hyx := (@exp_le_iff_le y x).mp (by rw [h]; grind only)
  grind only

private theorem small_exp_factor {a b : Real} (ha : 0 < a) (hab : a < b) :
    ∃ d, 0 < d ∧ exp d * a < b := by
  have ratio : 1 < b * a⁻¹ := (Field.IsOrdered.lt_mul_inv_iff_mul_lt 1 b ha).mpr
    (by rw [Semiring.one_mul]; exact hab)
  obtain ⟨d, hd, hr⟩ := exists_pos_exp_lt ratio
  exact ⟨d, hd, (Field.IsOrdered.lt_mul_inv_iff_mul_lt _ _ ha).mp hr⟩

private theorem exp_step_right {x b : Real} (hb : exp x < b) :
    ∃ d, 0 < d ∧ exp (x+d) < b := by
  obtain ⟨d, hd, hg⟩ := small_exp_factor (exp_pos x) hb
  exact ⟨d, hd, by rw [exp_add, CommSemiring.mul_comm]; exact hg⟩

private theorem exp_step_left {x a : Real} (h : a < exp x) :
    ∃ d, 0 < d ∧ a < exp (x-d) := by
  by_cases ha : 0 < a
  · obtain ⟨d, hd, hprod⟩ := small_exp_factor ha h
    refine ⟨d, hd, (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (exp_pos d)).mp ?_⟩
    rw [← exp_add, show d + (x-d) = x by grind only]
    exact hprod
  · exact ⟨1, by grind only, by have := exp_pos (x-1); grind only⟩

/-- Continuity in the distance induced by the order on the Cauchy completion. -/
theorem exp_continuous (x : Real) {ε : Real} (he : 0 < ε) :
    ∃ δ : Real, 0 < δ ∧ ∀ y : Real, abs (y-x) < δ → abs (exp y-exp x) < ε := by
  obtain ⟨a, ha, hlow⟩ := exp_step_left (show exp x-ε < exp x by grind only)
  obtain ⟨b, hb, hhigh⟩ := exp_step_right (show exp x < exp x+ε by grind only)
  have hδ : ∃ d : Real, 0 < d ∧ d ≤ a ∧ d ≤ b := by
    by_cases h : a ≤ b
    · exact ⟨a, ha, by grind only, h⟩
    · exact ⟨b, hb, by grind only, by grind only⟩
  obtain ⟨d, hd, hda, hdb⟩ := hδ
  refine ⟨d, hd, fun y hy => ?_⟩
  have hgap : -d < y-x ∧ y-x < d := by
    unfold abs at hy
    split at hy <;> grind only
  have h₁ := exp_strictMono (show x-a < y by grind only)
  have h₂ := exp_strictMono (show y < x+b by grind only)
  unfold abs
  split <;> grind only

/-- Cut at the largest argument for which the exponential is at most the target. -/
theorem exp_surjective_pos {y : Real} (hy : 0 < y) : ∃ x : Real, exp x = y := by
  let S := fun x => exp x ≤ y
  obtain ⟨t, ht⟩ := exp_unbounded y⁻¹
  have hpos := exp_pos t
  have hmul := OrderedRing.mul_lt_mul_of_pos_right ht hy
  have hcancel := Field.inv_mul_cancel (show y ≠ 0 by grind only)
  have hones : 1 < y * exp t := by grind only
  have hsub : exp (-t) < y := by
    rw [exp_neg]
    have hh := (Field.IsOrdered.mul_inv_lt_iff_lt_mul 1 y hpos).mpr hones
    simpa only [Semiring.one_mul] using hh
  obtain ⟨u, hu⟩ := exp_unbounded y
  obtain ⟨z, hub, hleast⟩ := exists_isLUB S ⟨-t, by change exp (-t) ≤ y; grind only⟩
    ⟨u, fun x hx => exp_le_iff_le.mp (by change exp x ≤ y at hx; grind only)⟩
  refine ⟨z, ?_⟩
  by_cases lesser : exp z < y
  · obtain ⟨d, hd, hlo⟩ := exp_step_right lesser
    have hh := hub (z+d) (show exp (z+d) ≤ y by grind only)
    grind only
  by_cases greater : y < exp z
  · obtain ⟨d, hd, hhi⟩ := exp_step_left greater
    have hh := hleast (z-d) (fun x hx => exp_le_iff_le.mp (by
      change exp x ≤ y at hx
      grind only))
    grind only
  grind only

/-- On positive inputs take the unique inverse image under the exponential. -/
noncomputable def log (x : Real) : Real := by
  classical
  exact if h : 0 < x then (exp_surjective_pos h).choose else 0

theorem exp_log {x : Real} (hx : 0 < x) : exp (log x) = x := by
  rw [log, dite_eq_left hx]
  exact (exp_surjective_pos hx).choose_spec

theorem log_exp (x : Real) : log (exp x) = x := exp_injective (exp_log (exp_pos x))

theorem log_one : log 1 = 0 := by rw [← exp_zero, log_exp]

theorem log_mul {x y : Real} (hx : 0 < x) (hy : 0 < y) : log (x*y) = log x + log y := by
  apply exp_injective
  rw [exp_add, exp_log (OrderedRing.mul_pos hx hy), exp_log hx, exp_log hy]

theorem log_div {x y : Real} (hx : 0 < x) (hy : 0 < y) : log (x/y) = log x - log y := by
  apply exp_injective
  rw [Ring.sub_eq_add_neg, exp_add, exp_neg, exp_log hx, exp_log hy, Field.div_eq_mul_inv,
    exp_log (OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr hy))]

law pow_pos_of_pos {x : Real} (hx : 0 < x) (n : Nat) : 0 < x^n

theorem log_pow {x : Real} (hx : 0 < x) (n : Nat) : log (x^n) = (n : Real) * log x := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero, log_one]
    change 0 = (0 : Real) * log x
    grind only
  | succ n ih =>
    have hp := pow_pos_of_pos hx n
    rw [Semiring.pow_succ, log_mul hp hx, ih, Semiring.natCast_succ]
    grind only

theorem log_le_self {x : Real} (hx : 0 < x) : log x ≤ x := by
  by_cases h : 0 ≤ log x
  · have hh := add_one_le_exp_of_nonneg h
    rw [exp_log hx] at hh
    grind only
  · grind only

theorem log_strictMono {x y : Real} (hx : 0 < x) (hxy : x < y) : log x < log y := by
  have hy : 0 < y := by grind only
  by_cases h : log y ≤ log x
  · have hh := exp_le_iff_le.mpr h
    rw [exp_log hx, exp_log hy] at hh
    grind only
  · grind only

end RH.GRH.Real

/-! ## Real powers -/

namespace RH.GRH.Real

open Lean.Grind Std

/-- Real powers on positive bases; a nonpositive base is truncated to zero,
with the convention that its zeroth power is one. -/
noncomputable def rpow (x y : Real) : Real := by
  classical
  exact if 0 < x then exp (y * log x) else if y = 0 then 1 else 0

noncomputable instance : HPow Real Real Real := ⟨rpow⟩

theorem rpow_of_pos {x : Real} (hx : 0 < x) (y : Real) : x ^ y = exp (y * log x) := by
  change rpow x y = _
  rw [rpow, ite_eq_left hx]

theorem rpow_pos {x : Real} (hx : 0 < x) (y : Real) : 0 < x ^ y := by
  rw [rpow_of_pos hx]
  exact exp_pos _

theorem rpow_add {x : Real} (hx : 0 < x) (y z : Real) :
    x ^ (y+z) = x^y * x^z := by
  rw [rpow_of_pos hx, rpow_of_pos hx, rpow_of_pos hx, ← exp_add]
  congr 1
  grind only

theorem rpow_mul {x : Real} (hx : 0 < x) (y z : Real) :
    x ^ (y*z) = (x^y)^z := by
  rw [rpow_of_pos (rpow_pos hx y), rpow_of_pos hx, rpow_of_pos hx, log_exp]
  congr 1
  grind only

theorem rpow_natCast {x : Real} (hx : 0 < x) (n : Nat) :
    x ^ (n : Real) = x ^ n := by
  induction n with
  | zero =>
    change x ^ (0 : Real) = x ^ (0 : Nat)
    rw [rpow_of_pos hx, Semiring.zero_mul, exp_zero, Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.natCast_succ, rpow_add hx, ih, rpow_of_pos hx, Semiring.one_mul,
      exp_log hx, Semiring.pow_succ]

/-- Monotonicity in a positive base for nonnegative exponents. -/
theorem rpow_mono_base {a b s : Real} (ha : 0 < a) (h : a ≤ b) (hs : 0 ≤ s) :
    a ^ s ≤ b ^ s := by
  by_cases eq : a = b
  · rw [eq]
    grind only
  · have hab : a < b := by grind only
    have hl := log_strictMono ha hab
    have hb : 0 < b := by grind only
    rw [rpow_of_pos ha, rpow_of_pos hb]
    have hh := OrderedRing.mul_le_mul_of_nonneg_left (show log a ≤ log b by grind only) hs
    by_cases he : s * log a = s * log b
    · rw [he]; grind only
    · have := exp_strictMono (show s * log a < s * log b by grind only)
      grind only

/-- Monotonicity in the exponent for bases at least one. -/
theorem rpow_mono_exponent {a s t : Real} (ha : 1 ≤ a) (h : s ≤ t) : a^s ≤ a^t := by
  have apos : 0 < a := by grind only
  have hl : 0 ≤ log a := by
    by_cases h' : 1 < a
    · have tmp := log_strictMono (show (0 : Real) < 1 by grind only) h'
      rw [log_one] at tmp
      grind only
    · rw [show a = 1 by grind only, log_one]; grind only
  rw [rpow_of_pos apos, rpow_of_pos apos]
  have hh := OrderedRing.mul_le_mul_of_nonneg_right h hl
  by_cases he : s * log a = t * log a
  · rw [he]; grind only
  · have := exp_strictMono (show s * log a < t * log a by grind only)
    grind only

end RH.GRH.Real

/-! ## Harmonic and Stirling bounds -/

namespace RH.GRH.Real

open Kernel.Algebra Kernel.Analysis Lean.Grind Std

/-- For nonnegative t, each exponential Taylor polynomial satisfies the
upper bound obtained by comparing every term after the first with a geometric series. -/
private theorem expSeries_linear_fraction {t : Rat} (ht : 0 ≤ t) (n : Nat) :
    expSeries t n * (2-t) ≤ 2+t := by
  have stronger (j : Nat) :
      expSeries t (j+1) * (2-t) + t * expTerm t (j+1) ≤ 2+t := by
    induction j with
    | zero =>
      change ((0 + 1 / 1) + ratPow t 1 / (fact 1 : Rat)) * (2-t) +
        t*(ratPow t 1 / (fact 1 : Rat)) ≤ 2+t
      rw [ratPow_one, show fact 1 = 1 by rfl]
      grind only
    | succ j ih =>
      have hstep := expTerm_step t (j+1)
      rw [Rat.natCast_add] at hstep
      have hextra := Rat.mul_nonneg (Rat.natCast_nonneg (a := j)) (expTerm_nonneg ht (j+2))
      change (expSeries t (j+1) + expTerm t (j+2)) * (2-t) + t * expTerm t (j+2) ≤ _
      grind only
  cases n with
  | zero => change (0 + 1 / 1) * (2-t) ≤ 2+t; grind only
  | succ j =>
    have h := stronger j
    have hp := Rat.mul_nonneg ht (expTerm_nonneg ht (j+1))
    grind only

/-- The logarithmic midpoint estimate for successive positive integers. -/
theorem log_succ_gap (k : Nat) (hk : 1 ≤ k) :
    2 ≤ (2*(k : Real)+1) * (log ((k : Real)+1) - log (k : Real)) := by
  let t : Rat := 2 / (2*(k : Rat)+1)
  have kp : (0 : Rat) < k := Rat.natCast_pos.mpr (by omega)
  have dp : (0 : Rat) < 2*(k : Rat)+1 := by grind only
  have tp : 0 ≤ t := rat_div_nonneg (by decide) dp
  have hmult : t * (2*(k : Rat)+1) = 2 := by
    dsimp [t]
    have hne : 2*(k : Rat)+1 ≠ 0 := by grind only
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
  have coeff (n : Nat) : expSeries t n * (k : Rat) ≤ (k : Rat) + 1 := by
    have hh := expSeries_linear_fraction tp n
    have hm := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt dp)
    have e₁ : (2-t)*(2*(k : Rat)+1) = 4*(k : Rat) := by grind only
    have e₂ : (2+t)*(2*(k : Rat)+1) = 4*(k : Rat)+4 := by grind only
    rw [Rat.mul_assoc, e₁, e₂] at hm
    grind only
  have he : exp (ofRat t) * (k : Real) ≤ (k : Real) + 1 := by
    rintro ⟨d, hd, N, hN⟩
    have hgap : (k : Rat) + 1 + d ≤ expSeries t N * (k : Rat) := hN N (Nat.le_refl N)
    have := coeff N
    grind only
  have kr : 0 < (k : Real) := (ofRat_lt_ofRat 0 (k : Rat)).mpr kp
  have hb : exp (ofRat t + log (k : Real)) ≤ exp (log ((k : Real)+1)) := by
    rw [exp_add, exp_log kr, exp_log (show 0 < (k : Real)+1 by grind only)]
    exact he
  have hlog : ofRat t ≤ log ((k : Real)+1) - log (k : Real) := by
    by_cases greater : log ((k : Real)+1) < ofRat t + log (k : Real)
    · have := exp_strictMono greater; grind only
    · grind only
  have hc : ofRat t * (2*(k : Real)+1) = 2 := congrArg ofRat hmult
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hlog (show 0 ≤ 2*(k : Real)+1 by grind only)
  rw [hc] at hh
  grind only

/-- The reciprocal sum from 1 through n. -/
noncomputable def harmonic : Nat → Real
  | 0 => 0
  | n+1 => harmonic n + 1 / ((n : Real) + 1)

theorem harmonic_le_one_add_log (n : Nat) (hn : 1 ≤ n) :
    harmonic n ≤ 1 + log (n : Real) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero =>
    change 0 + 1 / ((0 : Real)+1) ≤ 1+log 1
    rw [log_one]
    grind only
  | succ j ih =>
    let k := 1+j
    have hk : 1 ≤ k := by dsimp [k]; omega
    have kr : 0 < (k : Real) := (ofRat_lt_ofRat 0 (k : Rat)).mpr (Rat.natCast_pos.mpr (by omega))
    have hpos : 0 < (k : Real)+1 := by grind only
    have gap := log_succ_gap k hk
    have hm := log_strictMono kr (show (k : Real) < (k : Real)+1 by grind only)
    have hadd : 1 / ((k : Real)+1) ≤ log ((k : Real)+1) - log (k : Real) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp
      rw [Field.div_eq_mul_inv, Semiring.one_mul, Field.inv_mul_cancel (show (k : Real)+1 ≠ 0 by grind only)]
      grind only
    change harmonic k ≤ 1 + log (k : Real) at ih
    change harmonic (k+1) ≤ 1 + log ((k+1 : Nat) : Real)
    rw [harmonic, Semiring.natCast_succ]
    grind only

private theorem factorial_eq_fact (n : Nat) : factorial n = fact n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((List.range (n+1)).map (· + 1)).prod = (n+1)*fact n
    rw [List.range_succ, List.map_append, List.prod_append_nat]
    change factorial n * ((n+1)*1) = (n+1)*fact n
    rw [ih, Nat.mul_one, Nat.mul_comm]

/-- The logarithmic factorial upper bound used by the scale ledger. -/
theorem stirling_upper (n : Nat) (hn : 1 ≤ n) :
    log (factorial n : Real) ≤ (n : Real) * log (n : Real) - (n : Real) +
      (1 + log (n : Real)/2) := by
  rw [factorial_eq_fact]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction j with
  | zero =>
    change log 1 ≤ 1*log 1 - 1 + (1 + log 1 / 2)
    rw [log_one]; grind only
  | succ j ih =>
    let k := 1+j
    have hk : 1 ≤ k := by dsimp [k]; omega
    have kr : 0 < (k : Real) := (ofRat_lt_ofRat 0 (k : Rat)).mpr (Rat.natCast_pos.mpr (by omega))
    have hp : 0 < (fact k : Real) :=
      (ofRat_lt_ofRat 0 (fact k : Rat)).mpr (Rat.natCast_pos.mpr (fact_pos k))
    have gap := log_succ_gap k hk
    change log (fact k : Real) ≤ (k : Real)*log (k : Real) - (k : Real) + (1 + log (k : Real)/2) at ih
    change log (fact (k+1) : Real) ≤ ((k+1 : Nat) : Real) * log ((k+1 : Nat) : Real) -
      ((k+1 : Nat) : Real) + (1 + log ((k+1 : Nat) : Real)/2)
    rw [fact, Semiring.natCast_mul, Semiring.natCast_succ, log_mul (show 0 < (k : Real)+1 by grind only) hp]
    grind only

end RH.GRH.Real

/-! ## The complex field -/

namespace RH.GRH

@[ext] structure Complex where
  re : Real
  im : Real

namespace Complex

open Lean.Grind

def ofReal (x : Real) : Complex := ⟨x, 0⟩
instance : Coe Real Complex := ⟨ofReal⟩
instance : NatCast Complex := ⟨fun n => ofReal n⟩
instance : IntCast Complex := ⟨fun n => ofReal n⟩
instance (n : Nat) : OfNat Complex n := ⟨ofReal n⟩
instance : Add Complex := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg Complex := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub Complex := ⟨fun z w => z + -w⟩
instance : Mul Complex := ⟨fun z w =>
  ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : SMul Nat Complex := ⟨fun n z => (n : Complex) * z⟩
instance : SMul Int Complex := ⟨fun n z => (n : Complex) * z⟩

private def natPow (z : Complex) : Nat → Complex
  | 0 => 1
  | n+1 => natPow z n * z
instance : HPow Complex Nat Complex := ⟨natPow⟩

@[simp] law ofReal_re (a : Real) : (ofReal a).re = a
@[simp] law ofReal_im (a : Real) : (ofReal a).im = 0
@[simp] law zero_re : (0 : Complex).re = 0
@[simp] law zero_im : (0 : Complex).im = 0
@[simp] law one_re : (1 : Complex).re = 1
@[simp] law one_im : (1 : Complex).im = 0
@[simp] law add_re (z w : Complex) : (z+w).re = z.re+w.re
@[simp] law add_im (z w : Complex) : (z+w).im = z.im+w.im
@[simp] law neg_re (z : Complex) : (-z).re = -z.re
@[simp] law neg_im (z : Complex) : (-z).im = -z.im
@[simp] law mul_re (z w : Complex) : (z*w).re = z.re*w.re-z.im*w.im
@[simp] law mul_im (z w : Complex) : (z*w).im = z.re*w.im+z.im*w.re

attribute [ton_fold] ofReal_re ofReal_im zero_re zero_im one_re one_im add_re add_im neg_re neg_im mul_re mul_im

instance instCommRing : CommRing Complex where
  add_zero z := by ext <;> simp only [add_re, add_im, zero_re, zero_im] <;> grind
  add_comm z w := by ext <;> simp only [add_re, add_im] <;> grind
  add_assoc z w t := by ext <;> simp only [add_re, add_im] <;> grind
  mul_assoc z w t := by ext <;> simp only [mul_re, mul_im] <;> grind
  mul_one z := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> grind
  zero_mul z := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> grind
  mul_comm z w := by ext <;> simp only [mul_re, mul_im] <;> grind
  left_distrib z w t := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> grind
  one_mul z := by ext <;> simp only [mul_re, mul_im, one_re, one_im] <;> grind
  mul_zero z := by ext <;> simp only [mul_re, mul_im, zero_re, zero_im] <;> grind
  right_distrib z w t := by ext <;> simp only [mul_re, mul_im, add_re, add_im] <;> grind
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply Complex.ext
    · exact Semiring.natCast_succ (α := Real) n
    · exact (Semiring.add_zero (0 : Real)).symm
  neg_add_cancel z := by ext <;> simp only [add_re, add_im, neg_re, neg_im, zero_re, zero_im] <;> grind
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i z := by
    apply Complex.ext
    · change ((-i : Int) : Real) * z.re - 0 * z.im = -((i : Real) * z.re - 0 * z.im)
      rw [Ring.intCast_neg]; grind
    · change ((-i : Int) : Real) * z.im + 0 * z.re = -((i : Real) * z.im + 0 * z.re)
      rw [Ring.intCast_neg]; grind
  intCast_neg i := by
    apply Complex.ext
    · exact Ring.intCast_neg (α := Real) i
    · exact AddCommGroup.neg_zero.symm

instance instCharZero : IsCharP Complex 0 := IsCharP.mk' _ _
  (ofNat_eq_zero_iff := fun n => by
    constructor
    · intro h
      have hr : OfNat.ofNat (α := Real) n = 0 := congrArg Complex.re h
      exact (IsCharP.ofNat_eq_zero_iff (p := 0) n).mp hr
    · intro h
      have hr := (IsCharP.ofNat_eq_zero_iff (α := Real) (p := 0) n).mpr h
      exact congrArg ofReal hr)

@[ton_unfold] def conj (z : Complex) : Complex := ⟨z.re, -z.im⟩

@[ton_fold] def normSq (z : Complex) : Real := z.re ^ 2 + z.im ^ 2

law conj_conj (z : Complex) : conj (conj z) = z

attribute [simp] conj_conj

law conj_mul (z w : Complex) : conj (z*w) = conj z * conj w

law normSq_mul (z w : Complex) : normSq (z*w) = normSq z * normSq w

law normSq_nonneg (z : Complex) : 0 ≤ normSq z

theorem normSq_eq_zero_iff (z : Complex) : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    unfold normSq at hz
    have hr := OrderedRing.sq_nonneg (a := z.re)
    have hi := OrderedRing.sq_nonneg (a := z.im)
    apply Complex.ext
    · change z.re = 0
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.sq_pos hn
      grind
    · change z.im = 0
      apply Classical.byContradiction
      intro hn
      have := OrderedRing.sq_pos hn
      grind
  · rintro rfl
    simp [normSq]
    grind

/-- Conjugation divided by the squared modulus, with the field's zero convention. -/
noncomputable def inv (z : Complex) : Complex :=
  ⟨z.re / normSq z, -z.im / normSq z⟩
noncomputable instance : Inv Complex := ⟨inv⟩

private theorem inv_zero : (0 : Complex)⁻¹ = 0 := by
  change inv 0 = 0
  ext <;> simp [inv] <;> grind

private theorem mul_inv_cancel {z : Complex} (hz : z ≠ 0) : z*z⁻¹ = 1 := by
  have hn : normSq z ≠ 0 := fun h => hz ((normSq_eq_zero_iff z).mp h)
  have hc := Field.mul_inv_cancel hn
  have he : normSq z = z.re ^ 2 + z.im ^ 2 := rfl
  change z * inv z = 1
  ext <;> simp only [mul_re, mul_im, inv, one_re, one_im, Field.div_eq_mul_inv] <;> grind

noncomputable instance instField : Field Complex := fieldOfInverse Complex
  (fun h => Field.zero_ne_one (α := Real) (congrArg Complex.re h))
  inv_zero mul_inv_cancel


end Complex
end RH.GRH

/-! ## The Euclidean norm -/

namespace RH.GRH.Complex

open Lean.Grind

noncomputable def cNorm (z : Complex) : Real := Real.sqrt (normSq z)

theorem cNorm_nonneg (z : Complex) : 0 ≤ cNorm z := Real.sqrt_nonneg _

theorem cNorm_sq (z : Complex) : cNorm z * cNorm z = normSq z :=
  Real.sqrt_sq (normSq_nonneg z)

attribute [ton_law] cNorm_sq cNorm_nonneg

@[simp] law cNorm_zero : cNorm 0 = 0

@[simp] theorem cNorm_eq_zero_iff (z : Complex) : cNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact (normSq_eq_zero_iff z).mp (by have := cNorm_sq z; rw [h] at this; grind only)
  · rintro rfl
    exact cNorm_zero

@[simp] law cNorm_neg (z : Complex) : cNorm (-z) = cNorm z

law cNorm_mul (z w : Complex) : cNorm (z*w) = cNorm z * cNorm w

law cNorm_add_le (z w : Complex) : cNorm (z+w) ≤ cNorm z+cNorm w

end RH.GRH.Complex

/-! ## Unconditional sums -/

namespace RH.GRH
open Lean.Grind Std Complex
universe v
variable {ι : Type v}

/-- The subsum over a finite list of indices. -/
@[ton_fold] abbrev sumOver (f : ι → Complex) : List ι → Complex := listSum f

/-- Unconditional convergence over an index type, including ℕ and ℤ. -/
def HasSum (f : ι → Complex) (z : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ K : List ι,
    ∀ J : List ι, J.Nodup → K ⊆ J → cNorm (sumOver f J - z) < ε

def Summable (f : ι → Complex) : Prop := ∃ z, HasSum f z

noncomputable def tsum (f : ι → Complex) : Complex := by
  classical
  exact if h : Summable f then h.choose else 0

theorem exists_nodup_cover (xs : List ι) : ∃ ys : List ι, ys.Nodup ∧ xs ⊆ ys := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp, fun _ h => h⟩
  | cons a xs ih =>
    obtain ⟨ys, hys, hsub⟩ := ih
    by_cases h : a ∈ ys
    · exact ⟨ys, hys, fun _ hm => (List.mem_cons.mp hm).elim (fun e => e ▸ h) (fun h => hsub h)⟩
    · exact ⟨a::ys, List.nodup_cons.mpr ⟨h, hys⟩, fun _ hm =>
        (List.mem_cons.mp hm).elim (fun e => List.mem_cons.mpr (.inl e))
          (fun hp => List.mem_cons.mpr (.inr (hsub hp)))⟩

theorem HasSum.unique {f : ι → Complex} {x y : Complex} (hx : HasSum f x)
    (hy : HasSum f y) : x = y := by
  by_cases hxy : x = y
  · exact hxy
  have hz : cNorm (y-x) ≠ 0 := by
    intro h
    have := (cNorm_eq_zero_iff _).mp h
    grind only
  let ε := cNorm (y-x)/2
  have he : 0 < ε := by
    dsimp [ε]
    have := cNorm_nonneg (y-x)
    grind only
  obtain ⟨A, hA⟩ := hx ε he
  obtain ⟨B, hB⟩ := hy ε he
  obtain ⟨J, hJ, hc⟩ := exists_nodup_cover (A++B)
  have hxJ := hA J hJ (fun _ hk => hc (List.mem_append.mpr (.inl hk)))
  have hyJ := hB J hJ (fun _ hk => hc (List.mem_append.mpr (.inr hk)))
  have ht := cNorm_add_le (sumOver f J-x) (-(sumOver f J-y))
  rw [show sumOver f J-x + -(sumOver f J-y) = y-x by grind only, cNorm_neg] at ht
  dsimp [ε] at hxJ hyJ
  grind only

theorem HasSum.tsum_eq {f : ι → Complex} {z : Complex} (hz : HasSum f z) : tsum f = z := by
  have h : Summable f := ⟨z, hz⟩
  rw [tsum, dite_eq_left h]
  exact h.choose_spec.unique hz

theorem hasSum_zero : HasSum (fun _ : ι => 0) 0 := by
  intro ε he
  refine ⟨[], fun J _ _ => ?_⟩
  simp only [sumOver, listSum_zero]
  rw [show (0 : Complex)-0 = 0 by grind only, cNorm_zero]
  exact he

theorem HasSum.add {f g : ι → Complex} {x y : Complex} (hx : HasSum f x) (hy : HasSum g y) :
    HasSum (fun i => f i + g i) (x+y) := by
  intro ε he
  have he' : 0 < ε/2 := by grind only
  obtain ⟨A, hA⟩ := hx _ he'
  obtain ⟨B, hB⟩ := hy _ he'
  refine ⟨A++B, fun J hJ hc => ?_⟩
  have hxJ := hA J hJ (fun _ hk => hc (List.mem_append.mpr (.inl hk)))
  have hyJ := hB J hJ (fun _ hk => hc (List.mem_append.mpr (.inr hk)))
  simp only [sumOver, listSum_add]
  rw [show sumOver f J+sumOver g J-(x+y) =
    (sumOver f J-x)+(sumOver g J-y) by grind only]
  have := cNorm_add_le (sumOver f J-x) (sumOver g J-y)
  grind only

theorem HasSum.mul_left {f : ι → Complex} {z : Complex} (hz : HasSum f z) (a : Complex) :
    HasSum (fun i => a*f i) (a*z) := by
  intro ε he
  let c := cNorm a + 1
  have hna := cNorm_nonneg a
  have hpos : 0 < c := by dsimp [c]; grind only
  have hnz : c ≠ 0 := by grind only
  have he' := OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hpos)
  obtain ⟨A, hA⟩ := hz _ he'
  refine ⟨A, fun J hJ hc => ?_⟩
  have hs := hA J hJ hc
  simp only [sumOver, listSum_scale]
  rw [show a*sumOver f J-a*z = a*(sumOver f J-z) by grind only, cNorm_mul]
  have h₁ := OrderedRing.mul_lt_mul_of_pos_right hs hpos
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm a ≤ c by dsimp [c]; grind only)
    (cNorm_nonneg (sumOver f J-z))
  rw [Semiring.mul_assoc ε, Field.inv_mul_cancel hnz, Semiring.mul_one,
    CommSemiring.mul_comm _ c] at h₁
  exact Preorder.lt_of_le_of_lt h₂ h₁

end RH.GRH

/-! ## Absolute convergence -/

namespace RH.GRH

open Complex Lean.Grind Std

universe w
variable {ι : Type w}

/-- Real finite subsums used to bound the coordinates of a complex family. -/
@[ton_fold] abbrev sumRealOver (f : ι → Real) : List ι → Real := listSum f

theorem sumRealOver_le_of_subset {f : ι → Real} (hf : ∀ i, 0 ≤ f i)
    {J K : List ι} (hJ : J.Nodup) (h : J ⊆ K) : sumRealOver f J ≤ sumRealOver f K := by
  have sumRealOver_nonneg {f : ι → Real} (hf : ∀ i, 0 ≤ f i) (J : List ι) :
      0 ≤ sumRealOver f J := by
    induction J with
    | nil => change (0 : Real) ≤ 0; grind only
    | cons i J ih => simp only [sumRealOver, listSum]; have := hf i; grind only
  classical
  induction J generalizing K with
  | nil => exact sumRealOver_nonneg hf K
  | cons i J ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hJ
    have hm : i ∈ K := h (List.mem_cons_self ..)
    have sub : J ⊆ K.erase i := by
      intro j hj
      have hjne : j ≠ i := fun e => hnot (e ▸ hj)
      exact (List.mem_erase_of_ne hjne).mpr (h (List.mem_cons_of_mem i hj))
    have hperm := listSum_perm f (List.perm_cons_erase hm)
    dsimp only [sumRealOver]
    rw [hperm]
    simp only [listSum]
    have := ih htail sub
    grind only

private theorem sums_ofReal (b : ι → Real) (J : List ι) :
    sumOver (fun i => ofReal (b i)) J = ofReal (sumRealOver b J) :=
  listSum_hom ofReal rfl (fun _ _ => Complex.ext rfl (Semiring.add_zero (0 : Real)).symm) b J

law Complex.coordinates_le_cNorm (z : Complex) :
    (-cNorm z ≤ z.re ∧ z.re ≤ cNorm z) ∧ (-cNorm z ≤ z.im ∧ z.im ≤ cNorm z)

law Complex.cNorm_ofReal_nonneg {t : Real} (ht : 0 ≤ t) : cNorm (ofReal t) = t

/-- Nonnegative finite subsums converge to their least upper bound. -/
theorem summable_of_nonneg_subsums_bounded {b : ι → Real} (hb : ∀ i, 0 ≤ b i)
    (hbd : ∃ B : Real, ∀ J : List ι, J.Nodup → sumRealOver b J ≤ B) :
    Summable (fun i => ofReal (b i)) := by
  let S := fun x : Real => ∃ J : List ι, J.Nodup ∧ sumRealOver b J = x
  obtain ⟨B, hB⟩ := hbd
  have hS : Real.IsUpperBound S B := by
    rintro x ⟨J, hJ, rfl⟩
    exact hB J hJ
  obtain ⟨z, hub, hleast⟩ := Real.exists_isLUB S ⟨0, [], by simp, rfl⟩ ⟨B, hS⟩
  refine ⟨ofReal z, fun ε he => ?_⟩
  have hnear : ∃ K : List ι, K.Nodup ∧ z - ε < sumRealOver b K := by
    apply Classical.byContradiction
    intro hn
    have hc := hleast (z-ε) (by
      rintro x ⟨K, hK, rfl⟩
      have hh : ¬ z-ε < sumRealOver b K := fun h => hn ⟨K, hK, h⟩
      grind only)
    grind only
  obtain ⟨K, hK, hnear⟩ := hnear
  refine ⟨K, fun J hJ hsub => ?_⟩
  have hlo := sumRealOver_le_of_subset hb hK hsub
  have hhi := hub (sumRealOver b J) ⟨J, hJ, rfl⟩
  rw [sums_ofReal]
  have hnorm : cNorm (ofReal (sumRealOver b J) - ofReal z) = z - sumRealOver b J := by
    have e : ofReal (sumRealOver b J) - ofReal z = -(ofReal (z - sumRealOver b J)) := by
      apply Complex.ext <;> change _ = _ <;> simp only [Ring.sub_eq_add_neg, add_re, add_im,
        neg_re, neg_im, ofReal_re, ofReal_im] <;> grind only
    rw [e, cNorm_neg]
    exact Complex.cNorm_ofReal_nonneg (by grind only)
  rw [hnorm]
  grind only

theorem subsums_bdd_of_summable {b : ι → Real} (hb : ∀ i, 0 ≤ b i)
    (hs : Summable (fun i => ofReal (b i))) :
    ∃ B : Real, ∀ J : List ι, J.Nodup → sumRealOver b J ≤ B := by
  obtain ⟨z, hz⟩ := hs
  obtain ⟨K, hK⟩ := hz 1 (by grind only)
  refine ⟨z.re + 1, fun J hJ => ?_⟩
  obtain ⟨L, hL, hc⟩ := exists_nodup_cover (K ++ J)
  have hJL := sumRealOver_le_of_subset hb hJ (fun _ h => hc (List.mem_append.mpr (.inr h)))
  have hlim := hK L hL (fun _ h => hc (List.mem_append.mpr (.inl h)))
  rw [sums_ofReal] at hlim
  have hrs := (coordinates_le_cNorm (ofReal (sumRealOver b L)-z)).1.2
  change sumRealOver b L + -z.re ≤ _ at hrs
  grind only

private theorem dominated_coordinate {b u : ι → Real}
    (hu : ∀ i, -b i ≤ u i ∧ u i ≤ b i)
    (hbd : ∃ B : Real, ∀ J : List ι, J.Nodup → sumRealOver b J ≤ B)
    (hb : Summable (fun i => ofReal (b i))) : Summable (fun i => ofReal (u i)) := by
  obtain ⟨B, hB⟩ := hbd
  have hbound (J : List ι) : sumRealOver (fun i => u i + b i) J ≤ 2 * sumRealOver b J := by
    induction J with
    | nil => change (0 : Real) ≤ 2*0; grind only
    | cons i J ih => simp only [sumRealOver, listSum]; have := (hu i).2; grind only
  obtain ⟨v, hv⟩ := summable_of_nonneg_subsums_bounded
    (b := fun i => u i + b i) (fun i => by have := (hu i).1; grind only)
    ⟨2*B, fun J hJ => by have := hB J hJ; have := hbound J; grind only⟩
  obtain ⟨w, hw⟩ := hb
  have h := hv.add (hw.mul_left (-1))
  have eq : (fun i => ofReal (u i + b i) + (-1 : Complex) * ofReal (b i)) =
      (fun i => ofReal (u i)) := by
    funext i
    ext <;> simp only [add_re, add_im, mul_re, mul_im, neg_re, neg_im, one_re, one_im,
      ofReal_re, ofReal_im] <;> grind only
  rw [eq] at h
  exact ⟨_, h⟩

/-- The comparison test for absolute convergence, over any index type. -/
theorem summable_of_norm_le {f : ι → Complex} {b : ι → Real}
    (bound : ∀ i, cNorm (f i) ≤ b i) (hb : Summable (fun i => ofReal (b i))) :
    Summable f := by
  have hn (i : ι) : 0 ≤ b i := by have := cNorm_nonneg (f i); have := bound i; grind only
  have hbd := subsums_bdd_of_summable hn hb
  obtain ⟨r, hr⟩ := dominated_coordinate (u := fun i => (f i).re)
    (fun i => by have := (coordinates_le_cNorm (f i)).1; have := bound i; grind only) hbd hb
  obtain ⟨s, hs⟩ := dominated_coordinate (u := fun i => (f i).im)
    (fun i => by have := (coordinates_le_cNorm (f i)).2; have := bound i; grind only) hbd hb
  let I : Complex := ⟨0,1⟩
  have h := hr.add (hs.mul_left I)
  have eq : (fun i => ofReal (f i).re + I * ofReal (f i).im) = f := by
    funext i
    apply Complex.ext
    · change (f i).re + (0 * (f i).im - 1 * 0) = _
      grind only
    · change 0 + (0 * 0 + 1 * (f i).im) = _
      grind only
  rw [eq] at h
  exact ⟨_, h⟩

theorem summable_of_summable_norm {f : ι → Complex}
    (h : Summable (fun i => ofReal (cNorm (f i)))) : Summable f :=
  summable_of_norm_le (fun _ => IsPreorder.le_refl _) h

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

universe u v
variable {ι : Type u} {κ : Type v}

private theorem fubini_map_nodup {f : ι → κ} (hinj : ∀ i j, f i = f j → i = j)
    {J : List ι} (hJ : J.Nodup) : (J.map f).Nodup :=
  List.Pairwise.map f (fun i j h he => h (hinj i j he)) hJ

/-- Absolute convergence on the product implies convergence of each individual row. -/
theorem summable_prod_row {f : ι × κ → Complex}
    (habs : Summable (fun p => ofReal (cNorm (f p)))) (i : ι) :
    Summable (fun j => f (i,j)) := by
  obtain ⟨B, hB⟩ := subsums_bdd_of_summable (fun p => cNorm_nonneg (f p)) habs
  apply summable_of_summable_norm
  apply summable_of_nonneg_subsums_bounded (fun j => cNorm_nonneg (f (i,j)))
  refine ⟨B, fun J hJ => ?_⟩
  have hnd : (J.map (Prod.mk i)).Nodup := fubini_map_nodup (fun _ _ h => congrArg Prod.snd h) hJ
  have h := hB _ hnd
  simpa only [sumRealOver, listSum_map] using h

theorem hasSum_tsum_of_summable {f : ι → Complex} (hs : Summable f) : HasSum f (tsum f) := by
  obtain ⟨s,h⟩ := hs
  rwa [h.tsum_eq]

private law finite_row_limits {f : ι × κ → Complex}
    (hs : ∀ i, HasSum (fun j => f (i,j)) (tsum (fun j => f (i,j)))) (I : List ι) :
    HasSum (fun j => sumOver (fun i => f (i,j)) I) (sumOver (fun i => tsum (fun j => f (i,j))) I)

private def productIndices (I : List ι) (J : List κ) : List (ι × κ) :=
  J.flatMap fun j => I.map (fun i => (i,j))

private theorem mem_product_indices (I : List ι) (J : List κ) (p : ι × κ) :
    p ∈ productIndices I J ↔ p.1 ∈ I ∧ p.2 ∈ J := by
  rcases p with ⟨i,j⟩
  constructor
  · intro h
    obtain ⟨y, hy, hrest⟩ := List.mem_flatMap.mp h
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hrest
    cases he
    exact ⟨hx,hy⟩
  · rintro ⟨hi,hj⟩
    exact List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr ⟨i,hi,rfl⟩⟩

private theorem product_indices_nodup {I : List ι} {J : List κ} (hI : I.Nodup) (hJ : J.Nodup) :
    (productIndices I J).Nodup := by
  induction J with
  | nil => exact List.nodup_nil
  | cons j J ih =>
    obtain ⟨hne,hJ⟩ := List.nodup_cons.mp hJ
    apply List.nodup_append.mpr
    refine ⟨fubini_map_nodup (fun _ _ h => congrArg Prod.fst h) hI, ih hJ, ?_⟩
    intro p hp q hq he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    have hj := ((mem_product_indices I J q).mp hq).2
    cases he
    exact hne hj

private theorem sum_product_indices (f : ι × κ → Complex) (I : List ι) (J : List κ) :
    sumOver f (productIndices I J) = sumOver (fun j => sumOver (fun i => f (i,j)) I) J := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    change sumOver f (I.map (fun i => (i,j)) ++ productIndices I J) = _
    simpa only [sumOver, listSum_append, listSum_map, listSum] using congrArg
      (listSum (fun i => f (i,j)) I + ·) ih

/-- A large finite rectangle approximates both the total and the sum of its full rows. -/
theorem hasSum_prod_rows {f : ι × κ → Complex} {s : Complex} (h : HasSum f s)
    (rows : ∀ i, Summable (fun j => f (i,j))) :
    HasSum (fun i => tsum (fun j => f (i,j))) s := by
  intro ε he
  have he' : 0 < ε/2 := by grind only
  obtain ⟨K,hK⟩ := h _ he'
  refine ⟨K.map Prod.fst, fun I hI hcover => ?_⟩
  obtain ⟨J₀,hJ₀⟩ := finite_row_limits (fun i => hasSum_tsum_of_summable (rows i)) I _ he'
  obtain ⟨J,hJ,hcov⟩ := exists_nodup_cover (J₀ ++ K.map Prod.snd)
  have hinner := hJ₀ J hJ (fun _ hj => hcov (List.mem_append.mpr (.inl hj)))
  have houter := hK (productIndices I J) (product_indices_nodup hI hJ) (fun p hp =>
    (mem_product_indices I J p).mpr ⟨hcover (List.mem_map.mpr ⟨p,hp,rfl⟩),
      hcov (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨p,hp,rfl⟩)))⟩)
  rw [← sum_product_indices] at hinner
  let u := sumOver (fun i => tsum (fun j => f (i,j))) I
  let r := sumOver f (productIndices I J)
  change cNorm (r-u) < ε/2 at hinner
  change cNorm (r-s) < ε/2 at houter
  have ht := cNorm_add_le (-(r-u)) (r-s)
  rw [cNorm_neg, show -(r-u)+(r-s) = u-s by grind only] at ht
  change cNorm (u-s) < ε
  grind only

private theorem hasSum_prod_swap {f : ι × κ → Complex} {s : Complex} (h : HasSum f s) :
    HasSum (fun p : κ × ι => f p.swap) s := by
  intro ε he
  obtain ⟨K,hK⟩ := h ε he
  refine ⟨K.map Prod.swap, fun J hJ hsub => ?_⟩
  have hn := fubini_map_nodup (f := Prod.swap) (fun i j h => by
    have ht := congrArg Prod.swap h
    exact ht) hJ
  have hs := hK (J.map Prod.swap) hn (fun p hp =>
    List.mem_map.mpr ⟨p.swap, hsub (List.mem_map.mpr ⟨p,hp,rfl⟩), rfl⟩)
  simpa only [sumOver, listSum_map] using hs

/-- Fubini for absolutely convergent complex series over a product of arbitrary index types. -/
theorem tsum_prod_fubini {f : ι × κ → Complex} (habs : Summable (fun p => ofReal (cNorm (f p)))) :
    tsum (fun i => tsum (fun j => f (i,j))) = tsum f ∧
      tsum (fun j => tsum (fun i => f (i,j))) = tsum f := by
  have h : HasSum f (tsum f) := hasSum_tsum_of_summable (f := f) (summable_of_summable_norm (f := f) habs)
  let g : κ × ι → Complex := fun p => f p.swap
  have hswap : HasSum g (tsum f) := hasSum_prod_swap (f := f) h
  obtain ⟨s, hs⟩ := habs
  have habs' : Summable (fun p => ofReal (cNorm (g p))) :=
    ⟨s, hasSum_prod_swap (f := fun p => ofReal (cNorm (f p))) hs⟩
  constructor
  · exact (hasSum_prod_rows (f := f) h (summable_prod_row (f := f) ⟨s,hs⟩)).tsum_eq
  · exact (hasSum_prod_rows (f := g) hswap (summable_prod_row (f := g) habs')).tsum_eq

end RH.GRH

/-! ## The geometric series -/

namespace RH.GRH
open Lean.Grind Std Complex

theorem exists_range_cover (K : List Nat) : ∃ n, K ⊆ List.range n := by
  induction K with
  | nil => exact ⟨0, List.Subset.refl _⟩
  | cons i K ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨max (i+1) n, fun j hj => List.mem_range.mpr ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · omega
    · have := List.mem_range.mp (hn hj)
      omega

theorem HasSum.partial_sums {f : Nat → Complex} {s : Complex} (h : HasSum f s)
    {ε : Real} (he : 0 < ε) : ∃ N, ∀ n ≥ N, cNorm (sumOver f (List.range n)-s) < ε := by
  obtain ⟨K, hK⟩ := h ε he
  obtain ⟨N, hN⟩ := exists_range_cover K
  exact ⟨N, fun n hn => hK _ List.nodup_range (fun _ hi => List.range_subset.mpr hn (hN hi))⟩

law Complex.cNorm_one : cNorm 1 = 1

theorem Complex.cNorm_pow (z : Complex) (n : Nat) : cNorm (z^n) = (cNorm z)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, cNorm_one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, cNorm_mul, ih]

private theorem geo_identity_real (r : Real) (n : Nat) :
    sumRealOver (fun k => r^k) (List.range n) * (1-r) = 1-r^n := by
  induction n with
  | zero => simp only [List.range_zero, sumRealOver, listSum, Semiring.pow_zero]; grind only
  | succ n ih =>
    simp only [List.range_succ, sumRealOver, listSum_append, listSum, Semiring.pow_succ]
    grind only

theorem summable_geometric {z : Complex} (hz : cNorm z < 1) : Summable (fun n : Nat => z^n) := by
  let r := cNorm z
  have hr : 0 ≤ r := cNorm_nonneg z
  have hp (k : Nat) : 0 ≤ r^k := by
    induction k with
    | zero => rw [Semiring.pow_zero]; grind only
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hr
  apply summable_of_norm_le (b := fun k => r^k) (fun i => by rw [cNorm_pow]; exact IsPreorder.le_refl _)
  apply summable_of_nonneg_subsums_bounded hp
  have hd : 0 < 1-r := by dsimp [r]; grind only
  refine ⟨(1-r)⁻¹, fun J hJ => ?_⟩
  obtain ⟨n, hs⟩ := exists_range_cover J
  apply IsPreorder.le_trans _ _ _ (sumRealOver_le_of_subset hp hJ hs)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hd).mp
  rw [geo_identity_real, Field.inv_mul_cancel (show 1-r ≠ 0 by grind only)]
  have := hp n
  grind only

/-- The geometric series in the open complex unit disc. -/
theorem hasSum_geometric {z : Complex} (hz : cNorm z < 1) :
    HasSum (fun n : Nat => z^n) (1-z)⁻¹ := by
  obtain ⟨s, hs⟩ := summable_geometric hz
  have hfix : 1 + z*s = s := by
    apply Classical.byContradiction
    intro hn
    let d := 1+z*s-s
    have hd : 0 < cNorm d := by
      have hne : d ≠ 0 := by dsimp [d]; grind only
      have h0 := cNorm_eq_zero_iff d
      have hp := cNorm_nonneg d
      grind only
    obtain ⟨N, hN⟩ := hs.partial_sums (show 0 < cNorm d / 3 by grind only)
    let t := sumOver (fun n => z^n) (List.range N)
    have h₀ : cNorm (t-s) < cNorm d / 3 := hN N (by omega)
    have h₁ := hN (N+1) (by omega)
    simp only [List.range_succ_eq_map, sumOver, listSum, listSum_map, Semiring.pow_zero,
      Semiring.pow_succ, CommSemiring.mul_comm (z ^ _) z, listSum_scale] at h₁
    change cNorm (1+z*t-s) < cNorm d / 3 at h₁
    have hₜ := cNorm_add_le (1+z*t-s) (-(z*(t-s)))
    rw [show (1+z*t-s) + -(z*(t-s)) = d by dsimp [d]; grind only, cNorm_neg, cNorm_mul] at hₜ
    have hm := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm z ≤ 1 by grind only) (cNorm_nonneg (t-s))
    grind only
  have hne : 1-z ≠ 0 := by
    intro he
    have e : z = 1 := by grind only
    rw [e, cNorm_one] at hz
    grind only
  have he : (1-z)*s = 1 := by grind only
  have eq : s = (1-z)⁻¹ := by
    calc
      s = ((1-z)⁻¹*(1-z))*s := by rw [Field.inv_mul_cancel hne]; grind only
      _ = (1-z)⁻¹ := by rw [Semiring.mul_assoc, he, Semiring.mul_one]
  exact eq ▸ hs

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex

def SeqLimit (f : Nat → Complex) (a : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ N, ∀ n ≥ N, cNorm (f n - a) < ε

theorem HasSum.seqLimit {f : Nat → Complex} {a : Complex} (h : HasSum f a) :
    SeqLimit (fun n => sumOver f (List.range n)) a := fun _ he => h.partial_sums he

theorem SeqLimit.unique {f : Nat → Complex} {x y : Complex} (hx : SeqLimit f x)
    (hy : SeqLimit f y) : x = y := by
  by_cases h : x = y
  · exact h
  have hn : cNorm (y-x) ≠ 0 := by intro hg; have := (cNorm_eq_zero_iff _).mp hg; grind only
  have hp : 0 < cNorm (y-x)/2 := by have := cNorm_nonneg (y-x); grind only
  obtain ⟨A,hA⟩ := hx _ hp
  obtain ⟨B,hB⟩ := hy _ hp
  let n := max A B
  have h₁ := hA n (Nat.le_max_left ..)
  have h₂ := hB n (Nat.le_max_right ..)
  have ht := cNorm_add_le (f n-x) (-(f n-y))
  rw [show f n-x + -(f n-y) = y-x by grind only, cNorm_neg] at ht
  grind only

theorem SeqLimit.add {f g : Nat → Complex} {a b : Complex} (hf : SeqLimit f a)
    (hg : SeqLimit g b) : SeqLimit (fun n => f n + g n) (a+b) := by
  intro ε he
  have he' : 0 < ε/2 := by grind only
  obtain ⟨A,hA⟩ := hf _ he'
  obtain ⟨B,hB⟩ := hg _ he'
  refine ⟨max A B, fun n hn => ?_⟩
  have := hA n (by omega)
  have := hB n (by omega)
  have ht := cNorm_add_le (f n-a) (g n-b)
  rw [show f n-a+(g n-b) = f n+g n-(a+b) by grind only] at ht
  grind only

theorem SeqLimit.neg {f : Nat → Complex} {a : Complex} (hf : SeqLimit f a) :
    SeqLimit (fun n => -f n) (-a) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf ε he
  refine ⟨N, fun n hn => ?_⟩
  change cNorm (-f n - -a) < ε
  rw [show -f n - -a = -(f n-a) by grind only, cNorm_neg]
  exact hN n hn

theorem SeqLimit.sub {f g : Nat → Complex} {a b : Complex} (hf : SeqLimit f a)
    (hg : SeqLimit g b) : SeqLimit (fun n => f n - g n) (a-b) := hf.add hg.neg

theorem SeqLimit.mul {f g : Nat → Complex} {a b : Complex} (hf : SeqLimit f a)
    (hg : SeqLimit g b) : SeqLimit (fun n => f n * g n) (a*b) := by
  intro ε he
  let c := cNorm a + cNorm b + 2
  have ha := cNorm_nonneg a
  have hb := cNorm_nonneg b
  have hc : 0 < c := by dsimp [c]; grind only
  let η := ε * c⁻¹
  have hη : 0 < η := OrderedRing.mul_pos he (Field.IsOrdered.inv_pos_iff.mpr hc)
  obtain ⟨A,hA⟩ := hf η hη
  obtain ⟨B,hB⟩ := hg η hη
  obtain ⟨C,hC⟩ := hg 1 (by grind only)
  refine ⟨max A (max B C), fun n hn => ?_⟩
  have h₁ := hA n (by omega)
  have h₂ := hB n (by omega)
  have h₃ := hC n (by omega)
  have hnB := cNorm_add_le (g n-b) b
  rw [show g n-b+b = g n by grind only] at hnB
  have bound₁ := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm (f n-a) ≤ η by grind only) (cNorm_nonneg (g n))
  have bound₂ := OrderedRing.mul_le_mul_of_nonneg_left (show cNorm (g n-b) ≤ η by grind only) ha
  have scale := OrderedRing.mul_lt_mul_of_pos_left (show cNorm (g n) + cNorm a < c by dsimp [c]; grind only) hη
  have heq : η*c = ε := by
    dsimp [η]
    rw [Semiring.mul_assoc, Field.inv_mul_cancel (show c ≠ 0 by grind only), Semiring.mul_one]
  rw [heq] at scale
  have ht := cNorm_add_le ((f n-a)*g n) (a*(g n-b))
  rw [show (f n-a)*g n+a*(g n-b) = f n*g n-a*b by grind only, cNorm_mul, cNorm_mul] at ht
  rw [Semiring.left_distrib] at scale
  rw [CommSemiring.mul_comm η (cNorm a)] at scale
  exact Preorder.lt_of_le_of_lt (by grind only) scale

theorem SeqLimit.eq_of_sub {f g : Nat → Complex} {a b : Complex} (hf : SeqLimit f a)
    (hg : SeqLimit g b) (hd : SeqLimit (fun n => f n - g n) 0) : a = b := by
  have := (hf.sub hg).unique hd
  grind only

end RH.GRH

/-! ## Sine and cosine on the imaginary axis -/

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis Kernel.Algebra

private theorem ofRat_ratPow (x : Rat) (k : Nat) : Real.ofRat (ratPow x k) = (Real.ofRat x)^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ k ih => rw [ratPow_succ, Real.ofRat_mul, ih, Semiring.pow_succ]

private theorem sumRealOver_rat_range (f : Nat → Rat) (n : Nat) :
    sumRealOver (fun k => Real.ofRat (f k)) (List.range n) = Real.ofRat (sumFirst f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, sumRealOver, listSum_append, listSum, ih, sumFirst, Real.ofRat_add]
    grind only

/-- A rational exponential majorant bounds every finite subsum. -/
private theorem summable_exp_majorant {M : Rat} (hM : 0 ≤ M) :
    Summable (fun k => ofReal (Real.ofRat (Real.expTerm M k))) := by
  have hn (k : Nat) : 0 ≤ Real.ofRat (Real.expTerm M k) :=
    (Real.ofRat_le_ofRat 0 _).mpr (Real.expTerm_nonneg hM k)
  apply summable_of_nonneg_subsums_bounded hn
  obtain ⟨B, hB, hb⟩ := isCauchy_bounded (Real.expSeries_isCauchy (CauchySeq.const M))
  refine ⟨Real.ofRat B, fun J hJ => ?_⟩
  obtain ⟨n, hs⟩ := exists_range_cover J
  apply IsPreorder.le_trans _ _ _ (sumRealOver_le_of_subset hn hJ hs)
  rw [sumRealOver_rat_range, Real.ofRat_le_ofRat]
  cases n with
  | zero => exact Rat.le_of_lt hB
  | succ n => exact ((ratAbs_le_iff _ _).mp (hb n)).2

namespace Complex

/-- Complex Taylor monomials for the exponential. -/
def expTerm (z : Complex) (k : Nat) : Complex :=
  ofReal (Real.ofRat ((fact k : Rat)⁻¹)) * z^k

theorem expTerm_norm_le {z : Complex} {M : Rat} (hM : cNorm z ≤ Real.ofRat M) (k : Nat) :
    cNorm (expTerm z k) ≤ Real.ofRat (Real.expTerm M k) := by
  have hn := cNorm_nonneg z
  have hM0 : 0 ≤ M := (Real.ofRat_le_ofRat 0 M).mp (by grind only [Real.ofRat_zero])
  have hi : 0 ≤ Real.ofRat ((fact k : Rat)⁻¹) := (Real.ofRat_le_ofRat 0 _).mpr
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (fact_pos k))))
  have powbound (k : Nat) : (cNorm z)^k ≤ (Real.ofRat M)^k := by
    induction k with
    | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; exact IsPreorder.le_refl _
    | succ k ih =>
      rw [Semiring.pow_succ, Semiring.pow_succ]
      have hb : 0 ≤ (Real.ofRat M)^k := by
        rw [← ofRat_ratPow]
        exact (Real.ofRat_le_ofRat 0 _).mpr (ratPow_nonneg hM0 k)
      exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right ih hn)
        (OrderedRing.mul_le_mul_of_nonneg_left (show cNorm z ≤ Real.ofRat M by grind only) hb)
  rw [expTerm, cNorm_mul, cNorm_ofReal_nonneg hi, cNorm_pow, Real.expTerm, Rat.div_def,
    Real.ofRat_mul, ofRat_ratPow, CommSemiring.mul_comm (Real.ofRat _)]
  exact OrderedRing.mul_le_mul_of_nonneg_right (powbound k) hi

theorem expTerm_summable (z : Complex) : Summable (expTerm z) := by
  obtain ⟨_, M, _, hM⟩ := Real.exists_rat_bounds (cNorm z)
  have hn := cNorm_nonneg z
  have hM0 : 0 ≤ M := (Real.ofRat_le_ofRat 0 M).mp (by grind only [Real.ofRat_zero])
  apply summable_of_norm_le (b := fun k => Real.ofRat (Real.expTerm M k)) (expTerm_norm_le (show cNorm z ≤ Real.ofRat M by grind only)) (summable_exp_majorant hM0)

noncomputable def expSeriesSum (z : Complex) : Complex := tsum (expTerm z)

theorem expSeriesSum_hasSum (z : Complex) : HasSum (expTerm z) (expSeriesSum z) := by
  obtain ⟨s, h⟩ := expTerm_summable z
  rw [expSeriesSum, h.tsum_eq]
  exact h

private theorem zero_terms (k : Nat) : expTerm 0 k = if k = 0 then 1 else 0 := by
  cases k with
  | zero =>
    change ofReal (Real.ofRat ((1 : Rat)⁻¹)) * ((0 : Complex)^0) = 1
    rw [show (1 : Rat)⁻¹ = 1 from Field.inv_one, Semiring.pow_zero, Semiring.mul_one]
    rfl
  | succ n =>
    simp only [expTerm, Semiring.pow_succ, Semiring.mul_zero, Nat.succ_ne_zero, ite_false]

@[simp] theorem expSeriesSum_zero : expSeriesSum 0 = 1 := by
  apply HasSum.tsum_eq
  intro ε he
  refine ⟨[0], fun J hJ hsub => ?_⟩
  have hz : 0 ∈ J := hsub (by simp)
  have ind (L : List Nat) (hL : L.Nodup) :
      sumOver (expTerm 0) L = if 0 ∈ L then 1 else 0 := by
    induction L with
    | nil => simp only [sumOver, listSum, List.not_mem_nil, ite_false]
    | cons i L ih =>
      obtain ⟨hne, ht⟩ := List.nodup_cons.mp hL
      simp only [sumOver, listSum, ih ht, zero_terms]
      by_cases hii : i = 0
      · subst i; simp [hne, Semiring.add_zero]
      · by_cases hm : 0 ∈ L <;> simp [hii, Ne.symm hii, hm] <;> grind only
  rw [ind J hJ, ite_eq_left hz, show (1 : Complex)-1 = 0 by grind only, cNorm_zero]
  exact he

end Complex

namespace Real

/-- The real and imaginary Taylor series on the imaginary axis. -/
noncomputable def cos (x : Real) := (Complex.expSeriesSum ⟨0, x⟩).re
noncomputable def sin (x : Real) := (Complex.expSeriesSum ⟨0, x⟩).im

@[simp] theorem cos_zero : cos 0 = 1 := by
  change (Complex.expSeriesSum 0).re = 1
  rw [Complex.expSeriesSum_zero]; rfl

@[simp] theorem sin_zero : sin 0 = 0 := by
  change (Complex.expSeriesSum 0).im = 0
  rw [Complex.expSeriesSum_zero]; rfl

end Real
namespace Complex

noncomputable def exp (z : Complex) : Complex :=
  ⟨Real.exp z.re * Real.cos z.im, Real.exp z.re * Real.sin z.im⟩

@[simp] theorem exp_zero : exp 0 = 1 := by
  ext <;> simp [exp, Real.exp_zero, Real.cos_zero, Real.sin_zero, Semiring.mul_zero, Semiring.mul_one]

end Complex
end RH.GRH

namespace RH.GRH.Complex
open Lean.Grind Kernel.Analysis Kernel.Algebra

namespace Taylor
private def embed (q : Rat) : Complex := ofReal (Real.ofRat q)

private theorem coefficient_step (x : Complex) (k : Nat) :
    expTerm x (k+1) * ((k : Complex)+1) = expTerm x k * x := by
  have h := Real.expTerm_step (1 : Rat) k
  simp only [Real.expTerm, ratPow_one_left, Rat.div_def, Rat.one_mul, Rat.mul_one] at h
  have hr := congrArg Real.ofRat h
  rw [Real.ofRat_mul, Real.ofRat_add] at hr
  have h' : embed (fact (k+1) : Rat)⁻¹ * ((k : Complex)+1) = embed (fact k : Rat)⁻¹ := by
    ext
    · change Real.ofRat _ * (Real.ofRat (k : Rat)+1) - 0*(0+0) = Real.ofRat _
      rw [Real.ofRat_one] at hr
      ton_prove
    · change Real.ofRat _ * ((0:Real)+0) + 0*(_+1) = 0
      grind only
  change embed (fact (k+1) : Rat)⁻¹ * x^(k+1) * ((k : Complex)+1) = (embed (fact k : Rat)⁻¹ * x^k)*x
  rw [Semiring.pow_succ, ← h']
  grind only

private def expDiagonal (x y : Complex) (k i : Nat) : Complex :=
  expTerm x i * expTerm y (k - i)

/-- Multiplying the next diagonal by its index splits its weight into the two indices. -/
private theorem expDiagonal_step (x y : Complex) (k : Nat) :
    prefixSum (expDiagonal x y (k+1)) (k+2) * ((k : Complex)+1) =
    prefixSum (expDiagonal x y k) (k+1) * (x+y) := by
  let previous := expDiagonal x y k
  let next := expDiagonal x y (k+1)
  let left := fun i : Nat => next i * (i : Complex)
  let right := fun i : Nat => next i * ((k+1-i : Nat) : Complex)
  have split : prefixSum next (k+2) * ((k : Complex)+1) =
      prefixSum left (k+2) + prefixSum right (k+2) := by
    rw [← prefixSum_mul_right, ← prefixSum_add_fn]
    apply prefixSum_congr
    intro i hi
    have hsum : i + (k+1-i) = k+1 := by omega
    have eq := congrArg (fun n : Nat => (n : Complex)) hsum
    simp only [Semiring.natCast_add] at eq
    dsimp [left, right]
    grind only
  have hl : prefixSum left (k+2) = prefixSum previous (k+1) * x := by
    rw [prefixSum_shift left (k+1), ← prefixSum_mul_right]
    have hz : left 0 = 0 := by dsimp [left]; grind only
    rw [hz, AddCommMonoid.zero_add]
    apply prefixSum_congr
    intro i _
    have hrest : k + 1 - (i + 1) = k - i := by omega
    dsimp [left, next, previous, expDiagonal]
    rw [hrest, Semiring.natCast_add]
    have h := congrArg (fun t : Complex => t * expTerm y (k-i)) (coefficient_step x i)
    change expTerm x (i+1) * ((i : Complex)+1) * expTerm y (k-i) =
      expTerm x i * x * expTerm y (k-i) at h
    grind only
  have hr : prefixSum right (k+2) = prefixSum previous (k+1) * y := by
    change prefixSum right (k+1) + right (k+1) = _
    have hz : right (k+1) = 0 := by dsimp [right]; simp only [Nat.sub_self]; grind only
    rw [hz, Semiring.add_zero, ← prefixSum_mul_right]
    apply prefixSum_congr
    intro i hi
    dsimp [right, next, previous, expDiagonal]
    rw [show k+1-i = (k-i)+1 by omega, Semiring.natCast_add]
    have h := congrArg (fun t : Complex => expTerm x i * t) (coefficient_step y (k-i))
    change expTerm x i * (expTerm y ((k-i)+1) * (((k-i : Nat) : Complex)+1)) =
      expTerm x i * (expTerm y (k-i) * y) at h
    grind only
  change prefixSum next (k+2) * ((k : Complex)+1) = prefixSum previous (k+1) * (x+y)
  rw [split, hl, hr]
  grind only

theorem expTerm_convolution (x y : Complex) (k : Nat) :
    prefixSum (fun i => expTerm x i * expTerm y (k-i)) (k+1) = expTerm (x+y) k := by
  change prefixSum (expDiagonal x y k) (k+1) = _
  induction k with
  | zero =>
    have ez (z : Complex) : expTerm z 0 = 1 := by
      change embed ((1 : Rat)⁻¹) * z^0 = 1
      rw [Field.inv_one, Semiring.pow_zero, Semiring.mul_one]
      rfl
    simp only [prefixSum, expDiagonal, Nat.sub_self, ez, Semiring.mul_one, AddCommMonoid.zero_add]
  | succ k ih =>
    have h := expDiagonal_step x y k
    rw [ih, ← coefficient_step (x+y) k] at h
    have hn : (k : Complex)+1 ≠ 0 := by
      intro e
      have er := congrArg Complex.re e
      change Real.ofRat (k : Rat) + 1 = 0 at er
      have hc : Real.ofRat ((k : Rat)+1) = Real.ofRat 0 := er
      have hq := Real.ofRat_inj.mp hc
      have := Rat.natCast_nonneg (a := k)
      grind only
    have he := congrArg (fun w : Complex => w*((k : Complex)+1)⁻¹) h
    simp only [Semiring.mul_assoc, Field.mul_inv_cancel hn, Semiring.mul_one] at he
    exact he

/-- Finite reindexing of a triangular Cauchy product by its first coordinate. -/
theorem conv_rows (f g : Nat → Complex) (L : Nat) :
    prefixSum (fun k => prefixSum (fun i => f i * g (k-i)) (k+1)) L =
      prefixSum (fun i => f i * prefixSum g (L-i)) L :=
  Kernel.Analysis.prefixSum_convolution_rows f g L

private theorem norm_sum_le {f : Nat → Complex} {b : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → cNorm (f i) ≤ Real.ofRat (b i)) :
    cNorm (prefixSum f n) ≤ Real.ofRat (sumFirst b n) := by
  induction n with
  | zero => rw [prefixSum, sumFirst, cNorm_zero, Real.ofRat_zero]; exact Std.IsPreorder.le_refl _
  | succ n ih =>
    rw [prefixSum, sumFirst, Real.ofRat_add]
    have ht := cNorm_add_le (prefixSum f n) (f n)
    have hup := ih (fun i hi => h i (by omega))
    have hi := h n (by omega)
    grind only

private theorem exp_clip_bound {z : Complex} {M : Rat} (hz : cNorm z ≤ Real.ofRat M) (K i : Nat) :
    cNorm (truncate (expTerm z) K i) ≤ Real.ofRat (Real.expTerm M i) := by
  by_cases hi : i < K
  · simpa only [truncate, ite_eq_left hi] using expTerm_norm_le hz i
  · simp only [truncate, ite_eq_right hi, cNorm_zero]
    have hM : 0 ≤ M := (Real.ofRat_le_ofRat 0 _).mp (by have := cNorm_nonneg z; grind only [Real.ofRat_zero])
    exact (Real.ofRat_le_ofRat 0 _).mpr (Real.expTerm_nonneg hM i)

private theorem clippedCoeff_bound {z w : Complex} {M : Rat}
    (hz : cNorm z ≤ Real.ofRat M) (hw : cNorm w ≤ Real.ofRat M)
    (K k : Nat) : cNorm (truncatedConvolution (expTerm z) (expTerm w) K k) ≤
      Real.ofRat (Real.expTerm (M+M) k) := by
  rw [← Real.expTerm_convolution M M k]
  apply norm_sum_le
  intro i _
  rw [cNorm_mul, Real.ofRat_mul]
  have hl := exp_clip_bound hz K i
  have hr := exp_clip_bound hw K (k-i)
  have hl0 := cNorm_nonneg (truncate (expTerm z) K i)
  have hr0 := cNorm_nonneg (truncate (expTerm w) K (k-i))
  exact Std.IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right hl hr0)
    (OrderedRing.mul_le_mul_of_nonneg_left hr (by grind only))

private theorem rect_error {z w : Complex} {M : Rat} (hz : cNorm z ≤ Real.ofRat M)
    (hw : cNorm w ≤ Real.ofRat M) (K : Nat) :
    cNorm (prefixSum (expTerm z) K * prefixSum (expTerm w) K - prefixSum (expTerm (z+w)) K) ≤
      Real.ofRat (sumFirst (Real.expTerm (M+M)) (K+K) - sumFirst (Real.expTerm (M+M)) K) := by
  let c := truncatedConvolution (expTerm z) (expTerm w) K
  have rect : prefixSum (expTerm z) K * prefixSum (expTerm w) K = prefixSum c (K+K) := prefixSum_mul_convolution _ _ K
  have head : prefixSum c K = prefixSum (expTerm (z+w)) K :=
    prefixSum_congr fun k hk => (truncatedConvolution_of_lt hk).trans (expTerm_convolution z w k)
  rw [rect, prefixSum_add, head]
  rw [show prefixSum (expTerm (z+w)) K + prefixSum (fun j => c (K+j)) K -
      prefixSum (expTerm (z+w)) K = prefixSum (fun j => c (K+j)) K by grind only]
  have h := norm_sum_le (f := fun j => c (K+j)) (b := fun j => Real.expTerm (M+M) (K+j)) (n := K)
    (fun j _ => clippedCoeff_bound hz hw K (K+j))
  have he : sumFirst (Real.expTerm (M+M)) (K+K) - sumFirst (Real.expTerm (M+M)) K =
      sumFirst (fun j => Real.expTerm (M+M) (K+j)) K := by rw [sumFirst_add]; grind only
  rwa [he]

private theorem range_eq_sumN (f : Nat → Complex) (n : Nat) : sumOver f (List.range n) = prefixSum f n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.range_succ, sumOver, listSum_append, listSum, Semiring.add_zero, ih, prefixSum]

end Taylor
open Taylor

theorem expSeriesSum_add (z w : Complex) : expSeriesSum (z+w) = expSeriesSum z * expSeriesSum w := by
  have a := (expSeriesSum_hasSum z).seqLimit
  have b := (expSeriesSum_hasSum w).seqLimit
  have c := (expSeriesSum_hasSum (z+w)).seqLimit
  symm
  apply SeqLimit.eq_of_sub (SeqLimit.mul a b) c
  obtain ⟨_, A, _, ha⟩ := Real.exists_rat_bounds (cNorm z)
  obtain ⟨_, B, _, hb⟩ := Real.exists_rat_bounds (cNorm w)
  have hA := cNorm_nonneg z
  have hB := cNorm_nonneg w
  let M := A+B
  have hz : cNorm z ≤ Real.ofRat M := by rw [Real.ofRat_add]; grind only
  have hw : cNorm w ≤ Real.ofRat M := by rw [Real.ofRat_add]; grind only
  intro ε he
  obtain ⟨δ, hδ, hδε⟩ := Real.exists_rat_between he
  have hd : 0 < δ := (Real.ofRat_lt_ofRat 0 δ).mp hδ
  obtain ⟨N, hN⟩ := Real.expSeries_isCauchy (CauchySeq.const (M+M)) δ hd
  refine ⟨N+1, fun n hn => ?_⟩
  change cNorm ((sumOver (expTerm z) (List.range n) * sumOver (expTerm w) (List.range n) -
      sumOver (expTerm (z+w)) (List.range n))-0) < ε
  simp only [range_eq_sumN]
  rw [show ∀ x : Complex, x - 0 = x by intro x; grind only]
  have left := rect_error hz hw n
  apply Preorder.lt_of_le_of_lt left
  apply Preorder.lt_of_le_of_lt _ hδε
  apply (Real.ofRat_le_ofRat _ _).mpr
  cases n with
  | zero => omega
  | succ j =>
    have ht := (ratAbs_le_iff _ _).mp (hN (j+j+1) j (by omega) (by omega))
    rw [show j.succ + j.succ = (j+j+1)+1 by omega]
    exact ht.2

end RH.GRH.Complex

namespace RH.GRH
open Complex Lean.Grind Std

law Complex.conj_add (z w : Complex) : conj (z+w) = conj z + conj w

law Complex.conj_sub (z w : Complex) : conj (z-w) = conj z - conj w

law Complex.cNorm_conj (z : Complex) : cNorm (conj z) = cNorm z

theorem HasSum.conj {ι : Type} {f : ι → Complex} {z : Complex} (h : HasSum f z) :
    HasSum (fun i => Complex.conj (f i)) (Complex.conj z) := by
  intro ε he
  obtain ⟨K,hK⟩ := h ε he
  refine ⟨K,fun J hJ hc => ?_⟩
  dsimp only [sumOver]
  rw [listSum_hom Complex.conj (by ton_prove) conj_add f J, ← conj_sub, cNorm_conj]
  exact hK J hJ hc

theorem Complex.expSeriesSum_conj (z : Complex) : expSeriesSum (conj z) = conj (expSeriesSum z) := by
  have he (k : Nat) : conj (z^k) = (conj z)^k := by
    induction k with
    | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; ext <;> simp only [Complex.conj, one_re, one_im] <;> grind only
    | succ k ih => rw [Semiring.pow_succ, Semiring.pow_succ, conj_mul, ih]
  have eq : (fun k => conj (expTerm z k)) = expTerm (conj z) := by
    funext k
    rw [expTerm, expTerm, conj_mul, he]
    have h (t : Real) : conj (ofReal t) = ofReal t := by
      ext <;> simp only [Complex.conj, ofReal_im, ofReal_re] <;> grind only
    rw [h]
  have hs := (expSeriesSum_hasSum z).conj
  rw [eq] at hs
  exact (expSeriesSum_hasSum (conj z)).unique hs

namespace Real

private law imaginary_add (x y : Real) :
    (Complex.mk 0 (x+y)) = (Complex.mk 0 x) + (Complex.mk 0 y)

theorem cos_add (x y : Real) : cos (x+y) = cos x * cos y - sin x * sin y := by
  unfold cos sin
  rw [imaginary_add, expSeriesSum_add, mul_re]

theorem sin_add (x y : Real) : sin (x+y) = sin x * cos y + cos x * sin y := by
  unfold sin cos
  rw [imaginary_add, expSeriesSum_add, mul_im]
  grind only

theorem sin_two_mul (x : Real) : sin (2*x) = 2*sin x*cos x := by
  rw [show 2*x = x+x by grind only, sin_add]
  grind only

theorem cos_neg (x : Real) : cos (-x) = cos x := by
  have h := congrArg Complex.re (expSeriesSum_conj (Complex.mk 0 x))
  exact h

theorem sin_neg (x : Real) : sin (-x) = -sin x :=
  congrArg Complex.im (expSeriesSum_conj (Complex.mk 0 x))

theorem cos_sq_add_sin_sq (x : Real) : cos x ^ 2 + sin x ^ 2 = 1 := by
  have h := cos_add x (-x)
  rw [show x + -x = 0 by grind only, cos_zero, cos_neg, sin_neg] at h
  grind only

end Real
namespace Complex

theorem exp_add (z w : Complex) : exp (z+w) = exp z * exp w := by
  ext <;> simp only [exp, add_re, add_im, mul_re, mul_im, Real.exp_add, Real.cos_add, Real.sin_add] <;> grind only

theorem cNorm_exp (z : Complex) : cNorm (exp z) = Real.exp z.re := by
  let θ : Complex := ⟨Real.cos z.im, Real.sin z.im⟩
  have e : exp z = ofReal (Real.exp z.re)*θ := by
    ext <;> simp only [exp, θ, mul_re, mul_im, ofReal_re, ofReal_im] <;> grind only
  have hs : normSq θ = normSq 1 := by
    have hi := Real.cos_sq_add_sin_sq z.im
    simp only [normSq, θ, one_re, one_im]
    grind only
  have hθ : cNorm θ = 1 := (congrArg Real.sqrt hs).trans cNorm_one
  rw [e, cNorm_mul, hθ, Semiring.mul_one]
  have h := cNorm_sq (ofReal (Real.exp z.re))
  simp only [normSq, ofReal_re, ofReal_im] at h
  have hp := Real.exp_pos z.re
  have hn := cNorm_nonneg (ofReal (Real.exp z.re))
  have hx : (cNorm (ofReal (Real.exp z.re))-Real.exp z.re)*(cNorm (ofReal (Real.exp z.re))+Real.exp z.re) = 0 := by grind only
  have hne : cNorm (ofReal (Real.exp z.re))+Real.exp z.re ≠ 0 := by grind only
  have hzero := Field.mul_inv_cancel hne
  have hh := congrArg (fun t => t*(cNorm (ofReal (Real.exp z.re))+Real.exp z.re)⁻¹) hx
  rw [Semiring.mul_assoc, hzero, Semiring.mul_one, Semiring.zero_mul] at hh
  grind only

/-- Complex powers of a positive real base use its real logarithm. -/
noncomputable def cpow (x : Real) (s : Complex) := exp (s * ofReal (Real.log x))

theorem cpow_add (x : Real) (s t : Complex) : cpow x (s+t) = cpow x s * cpow x t := by
  unfold cpow
  rw [Semiring.right_distrib, exp_add]

end Complex
end RH.GRH

namespace RH.GRH.Real
open Lean.Grind Std

theorem abs_lt_iff (x δ : Real) : abs x < δ ↔ -δ < x ∧ x < δ := by
  unfold abs
  split <;> constructor <;> intro h <;> grind only

/-- A continuous function with opposite endpoint signs has a zero in the interval. -/
theorem exists_zero_of_sign_change {f : Real → Real} {a b : Real} (hab : a ≤ b)
    (hfa : 0 ≤ f a) (hfb : f b ≤ 0)
    (hc : ∀ c, a ≤ c → c ≤ b → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ x, a ≤ x → x ≤ b →
      abs (x-c) < δ → abs (f x-f c) < ε) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ f c = 0 := by
  let S := fun x => a ≤ x ∧ x ≤ b ∧ 0 ≤ f x
  have ha : S a := ⟨by grind only, hab, hfa⟩
  have hb : IsUpperBound S b := fun t ht => ht.2.1
  obtain ⟨c,hu,hl⟩ := exists_isLUB S ⟨a,ha⟩ ⟨b,hb⟩
  have hac := hu a ha
  have hcb := hl b hb
  refine ⟨c,hac,hcb,?_⟩
  by_cases hpos : 0 < f c
  · have hlt : c < b := by
      by_cases e : c = b
      · rw [e] at hpos; grind only
      · grind only
    obtain ⟨δ,hd,cont⟩ := hc c hac hcb (f c) hpos
    let d := if δ ≤ b-c then δ/2 else (b-c)/2
    have bounds : 0 < d ∧ d < δ ∧ c+d ≤ b := by dsimp [d]; split <;> grind only
    have hv : a ≤ c+d := by grind only
    have hh := cont (c+d) hv bounds.2.2 ((abs_lt_iff _ _).mpr (by grind only))
    have hs := (abs_lt_iff _ _).mp hh
    have := hu (c+d) ⟨hv,bounds.2.2,by grind only⟩
    grind only
  by_cases hneg : f c < 0
  · obtain ⟨δ,hd,cont⟩ := hc c hac hcb (-f c) (by grind only)
    have hub : IsUpperBound S (c-δ/2) := by
      intro t ht
      have ht' := hu t ht
      obtain ⟨hat,htb,hft⟩ := ht
      by_cases htfar : t ≤ c-δ/2
      · exact htfar
      have hdist : abs (t-c) < δ := (abs_lt_iff _ _).mpr (by grind only)
      have hs := (abs_lt_iff _ _).mp (cont t hat htb hdist)
      grind only
    have := hl (c-δ/2) hub
    grind only
  grind only

end RH.GRH.Real

/-! ## The first cosine zero and pi -/

namespace RH.GRH.Real
open Complex Lean.Grind Std Kernel.Analysis

private abbrev subtotal (z : Complex) := prefixSum (Complex.expTerm z)

private theorem coeffNorm (z : Complex) (n : Nat) :
    cNorm (Complex.expTerm z n) = ofRat ((fact n : Rat)⁻¹) * (cNorm z)^n := by
  have h : 0 ≤ ofRat ((fact n : Rat)⁻¹) := (ofRat_le_ofRat 0 _).mpr <|
    Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (fact_pos n)))
  rw [Complex.expTerm, cNorm_mul, cNorm_pow, Complex.cNorm_ofReal_nonneg h]

private theorem coeffContract {z : Complex} (hz : cNorm z ≤ 1) {k : Nat} (hk : 1 ≤ k) :
    2*cNorm (Complex.expTerm z (k+1)) ≤ cNorm (Complex.expTerm z k) := by
  have hs := expTerm_step (1 : Rat) k
  simp only [expTerm, Kernel.Algebra.ratPow_one_left, Rat.div_def, Rat.one_mul, Rat.mul_one] at hs
  have hs' := congrArg ofRat hs
  change ofRat ((fact (k+1) : Rat)⁻¹) * ((k : Real)+1) = ofRat ((fact k : Rat)⁻¹) at hs'
  have hcoeff : cNorm (Complex.expTerm z (k+1)) * ((k : Real)+1) =
      cNorm (Complex.expTerm z k) * cNorm z := by
    rw [coeffNorm, coeffNorm, Semiring.pow_succ, ← hs']
    grind only
  have hkR := (ofRat_le_ofRat 1 (k : Rat)).mpr (Rat.natCast_le_natCast.mpr hk)
  change (1 : Real) ≤ (k : Real) at hkR
  have hleft := OrderedRing.mul_le_mul_of_nonneg_right (show (2 : Real) ≤ (k : Real)+1 by grind only)
    (cNorm_nonneg (Complex.expTerm z (k+1)))
  have hright := OrderedRing.mul_le_mul_of_nonneg_left hz (cNorm_nonneg (Complex.expTerm z k))
  grind only

private theorem tail_bound {z : Complex} (hz : cNorm z ≤ 1) {m : Nat} (hm : 1 ≤ m) :
    cNorm (expSeriesSum z - subtotal z m) ≤ 2*cNorm (Complex.expTerm z m) := by
  have finite (j : Nat) : cNorm (subtotal z (m+j) - subtotal z m) ≤
      2*cNorm (Complex.expTerm z m) - 2*cNorm (Complex.expTerm z (m+j)) := by
    induction j with
    | zero => rw [Nat.add_zero, show subtotal z m - subtotal z m = 0 by grind only, cNorm_zero]; grind only
    | succ j ih =>
      have hc := coeffContract hz (k := m+j) (by omega)
      have htri := cNorm_add_le (subtotal z (m+j)-subtotal z m) (Complex.expTerm z (m+j))
      change cNorm ((subtotal z (m+j)+Complex.expTerm z (m+j)) - subtotal z m) ≤ _
      rw [show (subtotal z (m+j) + Complex.expTerm z (m+j))-subtotal z m =
        subtotal z (m+j)-subtotal z m + Complex.expTerm z (m+j) by grind only]
      grind only
  by_cases h : 2*cNorm (Complex.expTerm z m) < cNorm (expSeriesSum z - subtotal z m)
  · let e := cNorm (expSeriesSum z-subtotal z m) - 2*cNorm (Complex.expTerm z m)
    have he : 0 < e := by dsimp [e]; grind only
    obtain ⟨N,hN⟩ := (expSeriesSum_hasSum z).partial_sums he
    have hnear := hN (m+N) (by omega)
    rw [Complex.Taylor.range_eq_sumN] at hnear
    have ht := cNorm_add_le (-(subtotal z (m+N)-expSeriesSum z)) (subtotal z (m+N)-subtotal z m)
    rw [show -(subtotal z (m+N)-expSeriesSum z)+(subtotal z (m+N)-subtotal z m) =
      expSeriesSum z-subtotal z m by grind only, cNorm_neg] at ht
    have := finite N
    have := cNorm_nonneg (Complex.expTerm z (m+N))
    dsimp [e] at hnear
    grind only
  · grind only

private theorem small_trig_bounds {x : Real} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (-(x^4/12) ≤ cos x-(1-x^2/2) ∧ cos x-(1-x^2/2) ≤ x^4/12) ∧
    (-(x^4/12) ≤ sin x-(x-x^3/6) ∧ sin x-(x-x^3/6) ≤ x^4/12) := by
  let z : Complex := ⟨0,x⟩
  have hz : cNorm z = x := by dsimp [z]; ton_prove
  have hb := tail_bound (z := z) (show cNorm z ≤ 1 by rw [hz]; exact hx1) (m := 4) (by decide)
  have hcoord := coordinates_le_cNorm (expSeriesSum z-subtotal z 4)
  rw [coeffNorm, hz] at hb
  have c0 : ofRat ((fact 0 : Rat)⁻¹) = 1 := congrArg ofRat (by decide +kernel)
  have c1 : ofRat ((fact 1 : Rat)⁻¹) = 1 := congrArg ofRat (by decide +kernel)
  have c2 : ofRat ((fact 2 : Rat)⁻¹) * 2 = 1 := congrArg ofRat (show (fact 2 : Rat)⁻¹*2=1 by decide +kernel)
  have c3 : ofRat ((fact 3 : Rat)⁻¹) * 6 = 1 := congrArg ofRat (show (fact 3 : Rat)⁻¹*6=1 by decide +kernel)
  have c4 : ofRat ((fact 4 : Rat)⁻¹) * 24 = 1 := congrArg ofRat (show (fact 4 : Rat)⁻¹*24=1 by decide +kernel)
  have h2 : ofRat ((fact 2 : Rat)⁻¹) = 1/2 := by grind only
  have h3 : ofRat ((fact 3 : Rat)⁻¹) = 1/6 := by grind only
  have h4 : ofRat ((fact 4 : Rat)⁻¹) = 1/24 := by grind only
  have re : (subtotal z 4).re = 1 - x^2/2 := by
    simp only [subtotal, prefixSum, Complex.expTerm, Semiring.pow_succ, Semiring.pow_zero,
      add_re, zero_re, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, c0, c1, h2, h3]
    dsimp [z]; grind only
  have im : (subtotal z 4).im = x-x^3/6 := by
    simp only [subtotal, prefixSum, Complex.expTerm, Semiring.pow_succ, Semiring.pow_zero,
      add_im, zero_im, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, c0, c1, h2, h3]
    dsimp [z]; grind only
  change (-_ ≤ cos x + -(subtotal z 4).re ∧ cos x + -(subtotal z 4).re ≤ _) ∧
    (-_ ≤ sin x + -(subtotal z 4).im ∧ sin x + -(subtotal z 4).im ≤ _) at hcoord
  rw [re, im] at hcoord
  rw [h4] at hb
  grind only


private theorem small_pos_bounds {x : Real} (hx : 0 < x) (h1 : x ≤ 1) :
    0 < sin x ∧ sin x ≤ 2*x ∧ 0 < cos x := by
  have hn : 0 ≤ x := by grind only
  have p2 := OrderedRing.mul_le_mul_of_nonneg_left h1 hn
  have p3 := OrderedRing.mul_le_mul_of_nonneg_left (show x*x ≤ x by grind only) hn
  have p4 := OrderedRing.mul_le_mul_of_nonneg_left (show x*(x*x) ≤ x by grind only) hn
  have s2 := OrderedRing.sq_nonneg (a := x)
  have s3 := OrderedRing.mul_nonneg (show 0 ≤ x*x by grind only) hn
  have s4 := OrderedRing.sq_nonneg (a := x*x)
  have hb := small_trig_bounds hn h1
  grind only

theorem sin_pos_of_pos_of_le_two {x : Real} (hx : 0 < x) (h2 : x ≤ 2) : 0 < sin x := by
  have h := small_pos_bounds (show 0 < x/2 by grind only) (show x/2 ≤ 1 by grind only)
  have hs := sin_two_mul (x/2)
  rw [show 2*(x/2) = x by grind only] at hs
  have hp := OrderedRing.mul_pos h.1 h.2.2
  grind only

private theorem cos_difference (x y : Real) :
    cos x-cos y = -2*sin ((x+y)/2)*sin ((x-y)/2) := by
  let a := (x+y)/2
  let b := (x-y)/2
  have h₁ := cos_add a b
  have h₂ := cos_add a (-b)
  rw [show a+b=x by dsimp [a,b]; grind only] at h₁
  rw [show a+ -b=y by dsimp [a,b]; grind only, cos_neg, sin_neg] at h₂
  change cos x-cos y = -2*sin a*sin b
  grind only

theorem cos_strictAnti_of_mem {a b : Real} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    cos b < cos a := by
  have h₁ := sin_pos_of_pos_of_le_two (show 0 < (b+a)/2 by grind only) (show (b+a)/2 ≤ 2 by grind only)
  have h₂ := sin_pos_of_pos_of_le_two (show 0 < (b-a)/2 by grind only) (show (b-a)/2 ≤ 2 by grind only)
  have hp := OrderedRing.mul_pos h₁ h₂
  have hc := cos_difference b a
  grind only

private theorem sin_bounds (x : Real) : -1 ≤ sin x ∧ sin x ≤ 1 := by
  have h := cos_sq_add_sin_sq x
  have hc := OrderedRing.sq_nonneg (a := cos x)
  by_cases low : sin x < -1
  · have := OrderedRing.mul_pos (show 0 < -sin x-1 by grind only) (show 0 < -sin x+1 by grind only)
    grind only
  by_cases high : 1 < sin x
  · have := OrderedRing.mul_pos (show 0 < sin x-1 by grind only) (show 0 < sin x+1 by grind only)
    grind only
  grind only

private theorem sin_small {x d : Real} (hd : 0 < d) (h1 : d ≤ 1) (hx : -d < x ∧ x < d) :
    -2*d < sin x ∧ sin x < 2*d := by
  by_cases hp : 0 < x
  · have := small_pos_bounds hp (show x ≤ 1 by grind only); grind only
  by_cases hn : x < 0
  · have h := small_pos_bounds (show 0 < -x by grind only) (show -x ≤ 1 by grind only)
    rw [sin_neg] at h; grind only
  · rw [show x=0 by grind only, sin_zero]; grind only

private theorem bounded_product {a b e : Real} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -e < b ∧ b < e) :
    -e < a*b ∧ a*b < e := by
  by_cases h : 0 ≤ b
  · have h₁ := OrderedRing.mul_le_mul_of_nonneg_right ha.1 h
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right ha.2 h
    grind only
  · have hn : b ≤ 0 := by grind only
    have h₁ := OrderedRing.mul_le_mul_of_nonpos_right ha.1 hn
    have h₂ := OrderedRing.mul_le_mul_of_nonpos_right ha.2 hn
    grind only

theorem cos_continuous (c : Real) {ε : Real} (he : 0 < ε) :
    ∃ δ : Real, 0 < δ ∧ ∀ x, abs (x-c) < δ → abs (cos x-cos c) < ε := by
  have hedge : ∃ δ : Real, 0 < δ ∧ δ ≤ 1 ∧ 2*δ ≤ ε := by
    by_cases h : ε ≤ 2
    · exact ⟨ε/2, by grind only, by grind only, by grind only⟩
    · exact ⟨1, by grind only, by grind only, by grind only⟩
  obtain ⟨δ, hd, h1, hε⟩ := hedge
  refine ⟨δ, hd, fun x hx => ?_⟩
  have hg := (abs_lt_iff _ _).mp hx
  have hs := sin_small (show 0 < δ/2 by grind only) (show δ/2 ≤ 1 by grind only)
    (show -(δ/2) < (x-c)/2 ∧ (x-c)/2 < δ/2 by grind only)
  have hprod := bounded_product (sin_bounds ((x+c)/2)) (show -δ < sin ((x-c)/2) ∧ sin ((x-c)/2) < δ by grind only)
  have hc := cos_difference x c
  apply (abs_lt_iff _ _).mpr
  grind only

private theorem cos_three_halves_pos : 0 < cos (3/2) := by
  have h := small_trig_bounds (x := 3/4) (by grind only) (by grind only)
  have hs := (small_pos_bounds (x := 3/4) (by grind only) (by grind only)).1
  have hu : sin (3/4) ≤ 723/1024 := by grind only
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0 ≤ sin (3/4) by grind only)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hu (show (0 : Real) ≤ 723/1024 by grind only)
  have hd := cos_add (3/4) (3/4)
  rw [show (3/4:Real) + 3/4 = 3/2 by grind only] at hd
  have hi := cos_sq_add_sin_sq (3/4)
  grind only

private theorem cos_two_neg : cos 2 < 0 := by
  have h := small_trig_bounds (x := 1) (by grind only) (by grind only)
  have hs : 3/4 ≤ sin 1 := by grind only
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hs (show (0 : Real) ≤ 3/4 by grind only)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hs (show 0 ≤ sin 1 by grind only)
  have hd := cos_add 1 1
  rw [show (1:Real)+1 = 2 by grind only] at hd
  have hi := cos_sq_add_sin_sq 1
  grind only

private theorem exists_cos_root : ∃ c : Real, 3/2 < c ∧ c < 2 ∧ cos c = 0 ∧
    ∀ x : Real, 1 ≤ x → x ≤ 2 → cos x = 0 → x = c := by
  obtain ⟨c, hlo, hhi, hroot⟩ := exists_zero_of_sign_change (f := cos) (a := 3/2) (b := 2)
    (by grind only) (by have := cos_three_halves_pos; grind only) (by have := cos_two_neg; grind only)
    (fun t _ _ ε he => by
      obtain ⟨δ, hd, h⟩ := cos_continuous t he
      exact ⟨δ, hd, fun x _ _ hx => h x hx⟩)
  have hneq₁ : c ≠ 3/2 := by intro h; rw [h] at hroot; have := cos_three_halves_pos; grind only
  have hneq₂ : c ≠ 2 := by intro h; rw [h] at hroot; have := cos_two_neg; grind only
  refine ⟨c, by grind only, by grind only, hroot, fun x hx1 hx2 hx => ?_⟩
  by_cases h : x < c
  · have := cos_strictAnti_of_mem (show 0 ≤ x by grind only) h hhi; grind only
  by_cases h' : c < x
  · have := cos_strictAnti_of_mem (show 0 ≤ c by grind only) h' hx2; grind only
  grind only

/-- Twice the unique zero of cosine in the interval from one to two. -/
noncomputable def pi : Real := 2 * exists_cos_root.choose

theorem pi_gt_three : 3 < pi := by
  have h := exists_cos_root.choose_spec.1
  unfold pi
  grind only

theorem pi_lt_four : pi < 4 := by
  have h := exists_cos_root.choose_spec.2.1
  unfold pi
  grind only

theorem cos_pi_div_two : cos (pi/2) = 0 := by
  rw [pi, show 2*exists_cos_root.choose/2 = exists_cos_root.choose by grind only]
  exact exists_cos_root.choose_spec.2.2.1

theorem eq_pi_div_two_of_cos_eq_zero {x : Real} (ha : 1 ≤ x) (hb : x ≤ 2) (h : cos x = 0) :
    x = pi/2 := by
  rw [pi, show 2*exists_cos_root.choose/2 = exists_cos_root.choose by grind only]
  exact exists_cos_root.choose_spec.2.2.2 x ha hb h

theorem sin_pi_div_two : sin (pi/2) = 1 := by
  have h := cos_sq_add_sin_sq (pi/2)
  rw [cos_pi_div_two] at h
  have hp := sin_pos_of_pos_of_le_two (show 0 < pi/2 by have := pi_gt_three; grind only)
    (show pi/2 ≤ 2 by have := pi_lt_four; grind only)
  by_cases low : sin (pi/2) < 1
  · have := OrderedRing.mul_pos (show 0 < 1-sin (pi/2) by grind only)
      (show 0 < 1+sin (pi/2) by grind only)
    grind only
  by_cases high : 1 < sin (pi/2)
  · have := OrderedRing.mul_pos (show 0 < sin (pi/2)-1 by grind only)
      (show 0 < sin (pi/2)+1 by grind only)
    grind only
  grind only

end RH.GRH.Real

/-! ## Jordan’s inequality -/

namespace RH.GRH.Real
open Lean.Grind Std

/-- A bounded midpoint-concave function on a closed interval lies above its endpoint chord.
A positive deficit would double at one of the two reflected points in the interval. -/
theorem le_chord_of_midpoint {f : Real → Real} {L : Real} (hL : 0 < L)
    (h0 : f 0 = 0) (h1 : f L = 1)
    (hn : ∀ x, 0 ≤ x → x ≤ L → 0 ≤ f x)
    (hm : ∀ a b x, 0 ≤ a → b ≤ L → a ≤ b → a+b = 2*x → f a + f b ≤ 2*f x)
    {x : Real} (hx : 0 ≤ x) (hxL : x ≤ L) : x ≤ L*f x := by
  let S := fun d : Real => ∃ y : Real, 0 ≤ y ∧ y ≤ L ∧ d = y-L*f y
  have hne : ∃ d, S d := ⟨0, 0, IsPreorder.le_refl _, by grind only, by rw [h0]; grind only⟩
  have hbound : IsUpperBound S L := by
    rintro _ ⟨y, hy, hyL, rfl⟩
    have hprod := OrderedRing.mul_nonneg (show 0 ≤ L by grind only) (hn y hy hyL)
    grind only
  obtain ⟨M, hub, hleast⟩ := exists_isLUB S hne ⟨L,hbound⟩
  have hhalf : IsUpperBound S (M/2) := by
    rintro _ ⟨y, hy, hyL, rfl⟩
    by_cases h : 2*y ≤ L
    · have hm' := hm 0 (2*y) y (IsPreorder.le_refl _) h (by grind only) (by grind only)
      rw [h0] at hm'
      have hprod := OrderedRing.mul_le_mul_of_nonneg_left hm' (show 0 ≤ L by grind only)
      have hi := hub (2*y-L*f (2*y)) ⟨2*y, by grind only, h, rfl⟩
      grind only
    · have hm' := hm (2*y-L) L y (by grind only) (IsPreorder.le_refl _) (by grind only) (by grind only)
      rw [h1] at hm'
      have hprod := OrderedRing.mul_le_mul_of_nonneg_left hm' (show 0 ≤ L by grind only)
      have hi := hub ((2*y-L)-L*f (2*y-L)) ⟨2*y-L, by grind only, by grind only, rfl⟩
      grind only
  have hM := hleast (M/2) hhalf
  have hz := hub (x-L*f x) ⟨x,hx,hxL,rfl⟩
  grind only

private theorem cos_le_one_jordan (x : Real) : cos x ≤ 1 := by
  have h := cos_sq_add_sin_sq x
  have hn := OrderedRing.sq_nonneg (a := sin x)
  by_cases he : cos x ≤ 1
  · exact he
  · have hp := OrderedRing.mul_pos (show 0 < cos x - 1 by grind only) (show 0 < cos x + 1 by grind only)
    grind only

theorem sine_chord {L : Real} (hL : 0 < L) (h1 : sin L = 1)
    (hs : ∀ y, 0 ≤ y → y ≤ L → 0 ≤ sin y) {x : Real} (hx : 0 ≤ x) (hxL : x ≤ L) :
    x ≤ L*sin x := by
  apply le_chord_of_midpoint hL sin_zero h1 hs _ hx hxL
  intro a b m ha hb hab he
  let d := b-m
  have hm : 0 ≤ sin m := hs m (by grind only) (by grind only)
  have hcos := cos_le_one_jordan d
  have hprod := OrderedRing.mul_le_mul_of_nonneg_left hcos hm
  have hleft := sin_add m (-d)
  have hright := sin_add m d
  rw [cos_neg, sin_neg, show m + -d = a by dsimp [d]; grind only] at hleft
  rw [show m+d = b by dsimp [d]; grind only] at hright
  grind only

/-- Jordan's inequality for the sine function on its first quarter period. -/
theorem le_sin_mul {x : Real} (hx : 0 ≤ x) (hxπ : x ≤ pi/2) : (2/pi)*x ≤ sin x := by
  have hπ : 0 < pi := by have := pi_gt_three; grind only
  have h2 : pi/2 ≤ 2 := by have := pi_lt_four; grind only
  have hn (y : Real) (hy : 0 ≤ y) (hyπ : y ≤ pi/2) : 0 ≤ sin y := by
    by_cases he : y = 0
    · rw [he, sin_zero]; exact IsPreorder.le_refl _
    · have := sin_pos_of_pos_of_le_two (show 0 < y by grind only) (show y ≤ 2 by grind only)
      grind only
  have h := sine_chord (show 0 < pi/2 by grind only) sin_pi_div_two hn hx hxπ
  have h' : 2*x ≤ pi * sin x := by
    rw [show (pi/2)*sin x = (pi*sin x)/2 by grind only] at h
    grind only
  have hne : pi ≠ 0 := by grind only
  have hpos := Field.IsOrdered.inv_pos_iff.mpr hπ
  calc
    (2/pi)*x = pi⁻¹*(2*x) := by grind only
    _ ≤ pi⁻¹*(pi*sin x) := OrderedRing.mul_le_mul_of_nonneg_left h' (by grind only)
    _ = sin x := by rw [← Semiring.mul_assoc, Field.inv_mul_cancel hne, Semiring.one_mul]

end RH.GRH.Real

/-! ## The p-series -/

namespace RH.GRH
open Lean.Grind Std Complex

private theorem pSeries_step {a p : Real} (ha : 0 < a) (hp : 0 < p) :
    p * (a+1)^(-p-1) ≤ a^(-p) - (a+1)^(-p) := by
  let b := a+1
  have hb : 0 < b := by dsimp [b]; grind only
  let g := Real.log b - Real.log a
  have ratio : Real.exp (-g) = a * b⁻¹ := by
    dsimp [g]
    rw [show -(Real.log b-Real.log a) = Real.log a + -Real.log b by grind only,
      Real.exp_add, Real.exp_neg, Real.exp_log ha, Real.exp_log hb]
  have hg₁ := Real.add_one_le_exp (-g)
  rw [ratio] at hg₁
  have hbne : b ≠ 0 := by grind only
  have hbcan := Field.mul_inv_cancel hbne
  have hg : b⁻¹ ≤ g := by
    have h' : (a+1)*b⁻¹ = 1 := hbcan
    grind only
  have hpg := OrderedRing.mul_le_mul_of_nonneg_left hg (show 0 ≤ p by grind only)
  have ht := Real.add_one_le_exp (p*g)
  have powb := Real.rpow_pos hb (-p)
  have hproduct := OrderedRing.mul_le_mul_of_nonneg_right (show 1+p*b⁻¹ ≤ Real.exp (p*g) by grind only)
    (show 0 ≤ b^(-p) by grind only)
  have reconstruct : Real.exp (p*g) * b^(-p) = a^(-p) := by
    rw [Real.rpow_of_pos hb, ← Real.exp_add, Real.rpow_of_pos ha]
    congr 1
    dsimp [g]
    grind only
  have inv : b^(-(1 : Real)) = b⁻¹ := by rw [Real.rpow_of_pos hb]; rw [show -(1 : Real)*Real.log b = -Real.log b by grind only, Real.exp_neg, Real.exp_log hb]
  change p * b^(-p-1) ≤ a^(-p) - b^(-p)
  rw [show -p-1 = -p + -(1 : Real) by grind only, Real.rpow_add hb, inv]
  rw [reconstruct] at hproduct
  grind only

/-- The p-series indexed from 1 converges absolutely for every real σ > 1. -/
theorem summable_pSeries {σ : Real} (hσ : 1 < σ) :
    Summable (fun k : Nat => ofReal (((k : Real)+1)^(-σ))) := by
  let p := σ-1
  have hp : 0 < p := by dsimp [p]; grind only
  let f := fun k : Nat => ((k : Real)+1)^(-σ)
  have ha (k : Nat) : 0 < (k : Real)+1 := by have := OrderedRing.natCast_nonneg (R := Real) (a := k); grind only
  have hnn (k : Nat) : 0 ≤ f k := by have := Real.rpow_pos (ha k) (-σ); dsimp [f]; grind only
  have hbound (n : Nat) :
      p * sumRealOver f (List.range (n+1)) ≤ p + 1 - ((n : Real)+1)^(-p) := by
    induction n with
    | zero =>
      have onePow (x : Real) : (1 : Real)^x = 1 := by rw [Real.rpow_of_pos (by grind only), Real.log_one, Semiring.mul_zero, Real.exp_zero]
      change p * ((0+1 : Real)^(-σ) + 0) ≤ p+1-(0+1 : Real)^(-p)
      rw [show (0+1 : Real) = 1 by grind only, onePow, onePow]
      grind only
    | succ n ih =>
      rw [List.range_succ (n := n+1)]
      simp only [sumRealOver, listSum_append, listSum, Semiring.add_zero]
      have hs := pSeries_step (ha n) hp
      rw [show -p-1 = -σ by dsimp [p]; grind only] at hs
      dsimp [f]
      rw [Semiring.natCast_succ]
      grind only
  change Summable (fun k => ofReal (f k))
  apply summable_of_nonneg_subsums_bounded hnn
  refine ⟨(p+1)*p⁻¹, fun J hJ => ?_⟩
  obtain ⟨n,hs⟩ := exists_range_cover J
  have hs' : J ⊆ List.range (n+1) := fun _ hi => List.range_subset.mpr (Nat.le_succ n) (hs hi)
  apply IsPreorder.le_trans _ _ _ (sumRealOver_le_of_subset hnn hJ hs')
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
  rw [Semiring.mul_assoc, Field.inv_mul_cancel (show p ≠ 0 by grind only), Semiring.mul_one]
  have := hbound n
  have := Real.rpow_pos (ha n) (-p)
  grind only

end RH.GRH

/-! ## Analytic functions and differentiation -/

namespace RH.GRH
open Lean.Grind Std Complex

def AnalyticAt (f : Complex → Complex) (z : Complex) : Prop :=
  ∃ r : Real, 0 < r ∧ ∃ a : Nat → Complex,
    ∀ w : Complex, cNorm (w-z) < r → HasSum (fun k => a k*(w-z)^k) (f w)

def AnalyticOn (f : Complex → Complex) (D : Complex → Prop) : Prop :=
  ∀ z, D z → AnalyticAt f z

/-- The punctured-disc limit of the difference quotient. -/
def HasDerivAt (f : Complex → Complex) (v z : Complex) : Prop :=
  ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ h : Complex, h ≠ 0 → cNorm h < δ →
    cNorm ((f (z+h) - f z)/h - v) < ε

private theorem exists_small_nonzero {δ : Real} (hd : 0 < δ) : ∃ h : Complex, h ≠ 0 ∧ cNorm h < δ := by
  let x := δ/2
  let h := ofReal x
  have hp : 0 < x := by dsimp [x]; grind only
  have h₀ : h ≠ 0 := fun he => by have he' := congrArg Complex.re he; change x = 0 at he'; grind only
  have hs := cNorm_sq h
  change cNorm h*cNorm h = x^2+(0 : Real)^2 at hs
  have hlt : cNorm h < δ := by
    by_cases hbad : δ ≤ cNorm h
    · have hu : x < cNorm h := by dsimp [x]; grind only
      have := OrderedRing.mul_pos (show 0 < cNorm h-x by grind only) (show 0 < cNorm h+x by grind only)
      grind only
    · grind only
  exact ⟨h,h₀,hlt⟩

theorem HasDerivAt.unique {f : Complex → Complex} {v w z : Complex}
    (hv : HasDerivAt f v z) (hw : HasDerivAt f w z) : v = w := by
  by_cases he : v = w
  · exact he
  have hn : cNorm (v-w) ≠ 0 := by intro h; have := (cNorm_eq_zero_iff _).mp h; grind only
  have hp : 0 < cNorm (v-w)/2 := by have := cNorm_nonneg (v-w); grind only
  obtain ⟨a,ha,hA⟩ := hv _ hp
  obtain ⟨b,hb,hB⟩ := hw _ hp
  let δ := if a ≤ b then a else b
  have hs : 0 < δ ∧ δ ≤ a ∧ δ ≤ b := by dsimp [δ]; split <;> grind only
  obtain ⟨h,h₀,hh⟩ := exists_small_nonzero hs.1
  have h₁ := hA h h₀ (by grind only)
  have h₂ := hB h h₀ (by grind only)
  let q := (f (z+h)-f z)/h
  have htri := cNorm_add_le (-(q-v)) (q-w)
  rw [show -(q-v)+(q-w) = v-w by grind only, cNorm_neg] at htri
  change cNorm (q-v) < _ at h₁
  change cNorm (q-w) < _ at h₂
  grind only

noncomputable def deriv (f : Complex → Complex) (z : Complex) := by
  classical
  exact if h : ∃ v, HasDerivAt f v z then h.choose else (0 : Complex)

theorem HasDerivAt.deriv_eq {f : Complex → Complex} {v z : Complex} (h : HasDerivAt f v z) :
    deriv f z = v := by
  have hx : ∃ w, HasDerivAt f w z := ⟨v,h⟩
  rw [deriv, dite_eq_left hx]
  exact hx.choose_spec.unique h

noncomputable def iteratedDeriv : Nat → (Complex → Complex) → Complex → Complex
  | 0, f => f
  | n+1, f => deriv (iteratedDeriv n f)

noncomputable def logDeriv (f : Complex → Complex) (z : Complex) := deriv f z / f z

theorem hasDerivAt_const (c z : Complex) : HasDerivAt (fun _ => c) 0 z := by
  intro ε he
  refine ⟨1, by grind only, fun h hn _ => ?_⟩
  change cNorm ((c-c)/h-0) < ε
  rw [show (c-c)/h-0 = 0 by grind only [Field.div_eq_mul_inv], cNorm_zero]
  exact he

theorem hasDerivAt_id (z : Complex) : HasDerivAt id 1 z := by
  intro ε he
  refine ⟨1, by grind only, fun h hn _ => ?_⟩
  change cNorm (((z+h)-z)/h-1) < ε
  rw [show z+h-z = h by grind only, Field.div_eq_mul_inv, Field.mul_inv_cancel hn,
    show (1 : Complex)-1 = 0 by grind only, cNorm_zero]
  exact he

/-- The translated exponential Taylor series converges at every complex argument. -/
theorem expSeriesSum_taylor (z w : Complex) :
    HasSum (fun k : Nat => (expSeriesSum z * ofReal (Real.ofRat ((Kernel.Analysis.fact k : Rat)⁻¹))) * (w-z)^k)
      (expSeriesSum w) := by
  have h := (expSeriesSum_hasSum (w-z)).mul_left (expSeriesSum z)
  rw [← expSeriesSum_add, show z+(w-z) = w by grind only] at h
  simpa only [Complex.expTerm, Semiring.mul_assoc] using h

theorem analyticAt_expSeriesSum (z : Complex) : AnalyticAt expSeriesSum z :=
  ⟨1, by grind only, _, fun w _ => expSeriesSum_taylor z w⟩

theorem analyticOn_expSeriesSum (D : Complex → Prop) : AnalyticOn expSeriesSum D :=
  fun z _ => analyticAt_expSeriesSum z

end RH.GRH

/-! ## Tagged Riemann integrals and improper integrals on the positive half-line -/

namespace RH.GRH

open Lean.Grind Std Complex

/-- Each tag lies in its subinterval; the endpoints run from a to b. -/
structure TaggedPartition (a b : Real) where
  size : Nat
  point : Nat → Real
  tag : Nat → Real
  first : point 0 = a
  last : point size = b
  tag_mem : ∀ i, i < size → point i ≤ tag i ∧ tag i ≤ point (i+1)

namespace TaggedPartition

def Fine {a b : Real} (P : TaggedPartition a b) (δ : Real) : Prop :=
  ∀ i, i < P.size → P.point (i+1) - P.point i < δ

theorem exists_fine {a b δ : Real} (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ P : TaggedPartition a b, P.Fine δ := by
  obtain ⟨n, hn⟩ := Real.exists_nat_gt ((b-a)/δ)
  change (b-a)/δ < (n : Real) at hn
  have hδi := Field.IsOrdered.inv_pos_iff.mpr hδ
  have hwidth := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind only)
    (show 0 ≤ δ⁻¹ by grind only)
  have hnpos : 0 < (n : Real) := by rw [Field.div_eq_mul_inv] at hn; grind only
  let step := (b-a)/(n : Real)
  have hni := Field.IsOrdered.inv_pos_iff.mpr hnpos
  have hs : 0 ≤ step := by
    exact OrderedRing.mul_nonneg (show 0 ≤ b-a by grind only) (show 0 ≤ (n : Real)⁻¹ by grind only)
  have he : (n : Real)*step = b-a := by
    have := Field.mul_inv_cancel (show (n : Real) ≠ 0 by grind only)
    dsimp [step]
    grind only
  have hdist : step < δ := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hnpos).mp
    rw [he]
    have h := OrderedRing.mul_lt_mul_of_pos_right hn hδ
    rwa [Field.div_mul_cancel (show δ ≠ 0 by grind only)] at h
  let point := fun i : Nat => a+(i : Real)*step
  have gap (i : Nat) : point (i+1)-point i = step := by
    dsimp [point]
    rw [Semiring.natCast_succ]; grind only
  refine ⟨⟨n, point, point, ?_, ?_, ?_⟩, ?_⟩
  · dsimp [point]; grind only
  · dsimp [point]; rw [he]; grind only
  · intro i _
    have := gap i
    exact ⟨by grind only, by grind only⟩
  · intro i _
    change point (i+1)-point i < δ
    rw [gap]
    exact hdist

abbrev sumCells (f : Nat → Complex) : Nat → Complex := prefixSum f

def riemannSum {a b : Real} (P : TaggedPartition a b) (f : Real → Complex) : Complex :=
  sumCells (fun i => ofReal (P.point (i+1)-P.point i) * f (P.tag i)) P.size

section
attribute [local ton_fold] riemannSum sumCells Kernel.Analysis.prefixSum_zero
  Kernel.Analysis.prefixSum_add_fn Kernel.Analysis.prefixSum_mul_left
  Semiring.mul_zero Semiring.left_distrib CommSemiring.mul_left_comm

@[simp] law sum_zero {a b : Real} (P : TaggedPartition a b) :
    P.riemannSum (fun _ => 0) = 0

law sum_add {a b : Real} (P : TaggedPartition a b) (f g : Real → Complex) :
    P.riemannSum (fun x => f x + g x) = P.riemannSum f + P.riemannSum g

law sum_mul_left {a b : Real} (P : TaggedPartition a b) (c : Complex) (f : Real → Complex) :
    P.riemannSum (fun x => c * f x) = c * P.riemannSum f

end

theorem sum_const {a b : Real} (P : TaggedPartition a b) (w : Complex) :
    P.riemannSum (fun _ => w) = ofReal (b-a)*w := by
  have hadd (x y : Real) : ofReal x + ofReal y = ofReal (x+y) := by
    ext <;> simp only [add_re, add_im, ofReal_re, ofReal_im] <;> grind only
  have sums (n : Nat) :
      prefixSum (fun i => ofReal (P.point (i+1)-P.point i)*w) n =
        ofReal (P.point n-P.point 0)*w := by
    induction n with
    | zero => rw [show P.point 0-P.point 0 = 0 by grind only]
              exact (Semiring.zero_mul w).symm
    | succ n ih =>
      rw [prefixSum, ih, ← Semiring.right_distrib, hadd,
        show P.point n-P.point 0 + (P.point (n+1)-P.point n) = P.point (n+1)-P.point 0 by grind only]
  unfold riemannSum
  simpa only [P.first, P.last] using sums P.size

end TaggedPartition

/-- Riemann sums for all sufficiently fine tagged partitions converge to z. -/
def HasIntegralOn (f : Real → Complex) (a b : Real) (z : Complex) : Prop :=
  a ≤ b ∧ ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧
    ∀ P : TaggedPartition a b, P.Fine δ → cNorm (P.riemannSum f - z) < ε

law common_radius {u v : Real} (hu : 0 < u) (hv : 0 < v) :
    ∃ r : Real, 0 < r ∧ r ≤ u ∧ r ≤ v

private theorem close_pair {x y z : Complex} {ε : Real}
    (hx : cNorm (z-x) < ε/2) (hy : cNorm (z-y) < ε/2) : cNorm (x-y) < ε := by
  have ht := cNorm_add_le (-(z-x)) (z-y)
  rw [show -(z-x)+(z-y) = x-y by grind only, cNorm_neg] at ht
  grind only

private theorem eq_of_arbitrarily_close {x y : Complex} (h : ∀ ε : Real, 0 < ε → cNorm (x-y) < ε) :
    x = y := by
  have hnorm := cNorm_nonneg (x-y)
  by_cases hz : cNorm (x-y) = 0
  · have := (cNorm_eq_zero_iff _).mp hz
    grind only
  · have := h _ (show 0 < cNorm (x-y) by grind only)
    grind only

theorem HasIntegralOn.unique {f : Real → Complex} {a b : Real} {x y : Complex}
    (hx : HasIntegralOn f a b x) (hy : HasIntegralOn f a b y) : x = y := by
  apply eq_of_arbitrarily_close
  intro ε hε
  have hε' : 0 < ε/2 := by grind only
  obtain ⟨d, hd, hdx⟩ := hx.2 _ hε'
  obtain ⟨e, he, hey⟩ := hy.2 _ hε'
  obtain ⟨r, hr, hrd, hre⟩ := common_radius hd he
  obtain ⟨P, hP⟩ := TaggedPartition.exists_fine hx.1 hr
  exact close_pair (hdx P (fun i hi => by have := hP i hi; grind only))
    (hey P (fun i hi => by have := hP i hi; grind only))

theorem hasIntegralOn_zero {a b : Real} (h : a ≤ b) : HasIntegralOn (fun _ => 0) a b 0 := by
  refine ⟨h, fun ε hε => ⟨1, by grind only, fun P _ => ?_⟩⟩
  rw [TaggedPartition.sum_zero, show (0 : Complex)-0=0 by grind only, cNorm_zero]
  exact hε

theorem hasIntegralOn_const {a b : Real} (hab : a ≤ b) (c : Complex) :
    HasIntegralOn (fun _ => c) a b (ofReal (b-a)*c) := by
  refine ⟨hab, fun ε hε => ⟨1, by grind only, fun P _ => ?_⟩⟩
  rw [P.sum_const, show ofReal (b-a)*c - ofReal (b-a)*c = 0 by grind only, cNorm_zero]
  exact hε

theorem HasIntegralOn.add {f g : Real → Complex} {a b : Real} {x y : Complex}
    (hx : HasIntegralOn f a b x) (hy : HasIntegralOn g a b y) :
    HasIntegralOn (fun t => f t+g t) a b (x+y) := by
  refine ⟨hx.1, fun ε hε => ?_⟩
  have hε' : 0 < ε/2 := by grind only
  obtain ⟨d, hd, hd'⟩ := hx.2 _ hε'
  obtain ⟨e, he, he'⟩ := hy.2 _ hε'
  obtain ⟨r, hr, hrd, hre⟩ := common_radius hd he
  refine ⟨r, hr, fun P hP => ?_⟩
  have h₁ := hd' P (fun i hi => by have := hP i hi; grind only)
  have h₂ := he' P (fun i hi => by have := hP i hi; grind only)
  rw [TaggedPartition.sum_add, show P.riemannSum f + P.riemannSum g - (x+y) =
    (P.riemannSum f-x)+(P.riemannSum g-y) by grind only]
  have := cNorm_add_le (P.riemannSum f-x) (P.riemannSum g-y)
  grind only

/-- A tolerance that controls multiplication by any nonnegative scalar. -/
law scale_tolerance_choice {F : Type _} [Scalar F] {b ε : F} (hb : 0 ≤ b) (hε : 0 < ε) :
    0 < ε/(b+1) ∧ ε/(b+1)*b < ε

private theorem scale_tolerance (c : Complex) {ε : Real} (hε : 0 < ε) :
    ∃ η : Real, 0 < η ∧ ∀ {z : Complex}, cNorm z < η → cNorm (c*z) < ε := by
  have hn := cNorm_nonneg c
  obtain ⟨hη, hbound⟩ := scale_tolerance_choice hn hε
  refine ⟨_, hη, fun {z} hz => ?_⟩
  rw [cNorm_mul]
  have := OrderedRing.mul_le_mul_of_nonneg_left (show cNorm z ≤ ε/(cNorm c+1) by grind only) hn
  grind only

theorem HasIntegralOn.mul_left {f : Real → Complex} {a b : Real} {x : Complex}
    (hx : HasIntegralOn f a b x) (c : Complex) : HasIntegralOn (fun t => c*f t) a b (c*x) := by
  refine ⟨hx.1, fun ε hε => ?_⟩
  obtain ⟨η, hη, hh⟩ := scale_tolerance c hε
  obtain ⟨d, hd, hd'⟩ := hx.2 η hη
  refine ⟨d, hd, fun P hP => ?_⟩
  rw [TaggedPartition.sum_mul_left, show c*P.riemannSum f-c*x=c*(P.riemannSum f-x) by grind only]
  exact hh (hd' P hP)

/-- The lower endpoint tends down to zero and the upper endpoint tends to infinity independently. -/
def NearEndpoints (P : Real → Real → Prop) : Prop :=
  ∃ r R : Real, 0 < r ∧ r ≤ R ∧ ∀ a b : Real, 0 < a → a ≤ r → R ≤ b → P a b

theorem NearEndpoints.inter {P Q : Real → Real → Prop}
    (hp : NearEndpoints P) (hq : NearEndpoints Q) : NearEndpoints (fun a b => P a b ∧ Q a b) := by
  obtain ⟨l, L, hl, hlL, hP⟩ := hp
  obtain ⟨k, K, hk, hkK, hQ⟩ := hq
  obtain ⟨r, hr, hrl, hrk⟩ := common_radius hl hk
  refine ⟨r, L+K, hr, by grind only, fun a b ha har hRb => ?_⟩
  exact ⟨hP a b ha (by grind only) (by grind only), hQ a b ha (by grind only) (by grind only)⟩

private theorem NearEndpoints.mono {P Q : Real → Real → Prop}
    (hp : NearEndpoints P) (imp : ∀ a b, 0 < a → a ≤ b → P a b → Q a b) : NearEndpoints Q := by
  obtain ⟨r, R, hr, hrR, h⟩ := hp
  exact ⟨r, R, hr, hrR, fun a b ha har hRb => imp a b ha (by grind only) (h a b ha har hRb)⟩

/-- All positive proper truncations exist, and their values converge as both endpoints recede. -/
def HasIntegralIoi (f : Real → Complex) (z : Complex) : Prop :=
  (∀ a b : Real, 0 < a → a ≤ b → ∃ I, HasIntegralOn f a b I) ∧
  ∀ ε : Real, 0 < ε → NearEndpoints (fun a b =>
    ∀ I, HasIntegralOn f a b I → cNorm (I-z) < ε)

def IntegrableIoi (f : Real → Complex) : Prop := ∃ z, HasIntegralIoi f z

noncomputable def intIoi (f : Real → Complex) : Complex := by
  classical
  exact if h : IntegrableIoi f then h.choose else 0

theorem HasIntegralIoi.unique {f : Real → Complex} {x y : Complex}
    (hx : HasIntegralIoi f x) (hy : HasIntegralIoi f y) : x = y := by
  apply eq_of_arbitrarily_close
  intro ε hε
  have hη : 0 < ε/2 := by grind only
  obtain ⟨r, R, hr, hrR, hh⟩ := (hx.2 _ hη).inter (hy.2 _ hη)
  obtain ⟨I, hI⟩ := hx.1 r R hr hrR
  have h := hh r R hr (by grind only) (by grind only)
  exact close_pair (h.1 I hI) (h.2 I hI)

theorem HasIntegralIoi.intIoi_eq {f : Real → Complex} {x : Complex}
    (hx : HasIntegralIoi f x) : intIoi f = x := by
  have h : IntegrableIoi f := ⟨x, hx⟩
  unfold intIoi
  exact (dite_eq_left h).trans (h.choose_spec.unique hx)

theorem hasIntegralIoi_zero : HasIntegralIoi (fun _ => 0) 0 := by
  refine ⟨fun a b _ hab => ⟨0, hasIntegralOn_zero hab⟩, fun ε hε => ?_⟩
  refine ⟨1, 1, by grind only, by grind only, fun a b _ har hRb I hI => ?_⟩
  have hz := hI.unique (hasIntegralOn_zero (by grind only))
  rw [hz, show (0 : Complex)-0 = 0 by grind only, cNorm_zero]
  exact hε

@[simp] theorem intIoi_zero : intIoi (fun _ => 0) = 0 := hasIntegralIoi_zero.intIoi_eq

theorem HasIntegralIoi.add {f g : Real → Complex} {x y : Complex}
    (hx : HasIntegralIoi f x) (hy : HasIntegralIoi g y) :
    HasIntegralIoi (fun t => f t+g t) (x+y) := by
  constructor
  · intro a b ha hab
    obtain ⟨I, hI⟩ := hx.1 a b ha hab
    obtain ⟨J, hJ⟩ := hy.1 a b ha hab
    exact ⟨I+J, hI.add hJ⟩
  · intro ε hε
    have hη : 0 < ε/2 := by grind only
    apply ((hx.2 _ hη).inter (hy.2 _ hη)).mono
    intro a b ha hab hh K hK
    obtain ⟨I, hI⟩ := hx.1 a b ha hab
    obtain ⟨J, hJ⟩ := hy.1 a b ha hab
    have h₁ := hh.1 I hI
    have h₂ := hh.2 J hJ
    rw [hK.unique (hI.add hJ), show I+J-(x+y)=(I-x)+(J-y) by grind only]
    have := cNorm_add_le (I-x) (J-y)
    grind only

theorem HasIntegralIoi.mul_left {f : Real → Complex} {x : Complex}
    (hx : HasIntegralIoi f x) (c : Complex) : HasIntegralIoi (fun t => c*f t) (c*x) := by
  constructor
  · intro a b ha hab
    obtain ⟨I, hI⟩ := hx.1 a b ha hab
    exact ⟨c*I, hI.mul_left c⟩
  · intro ε hε
    obtain ⟨η, hη, hh⟩ := scale_tolerance c hε
    apply (hx.2 η hη).mono
    intro a b ha hab h K hK
    obtain ⟨I, hI⟩ := hx.1 a b ha hab
    rw [hK.unique (hI.mul_left c), show c*I-c*x=c*(I-x) by grind only]
    exact hh (h I hI)

theorem intIoi_add {f g : Real → Complex} (hf : IntegrableIoi f) (hg : IntegrableIoi g) :
    intIoi (fun t => f t+g t) = intIoi f+intIoi g := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  rw [hx.intIoi_eq, hy.intIoi_eq]
  exact (hx.add hy).intIoi_eq

theorem intIoi_mul_left {f : Real → Complex} (hf : IntegrableIoi f) (c : Complex) :
    intIoi (fun t => c*f t) = c*intIoi f := by
  obtain ⟨x, hx⟩ := hf
  rw [hx.intIoi_eq]
  exact (hx.mul_left c).intIoi_eq


end RH.GRH

namespace RH.GRH

open Lean.Grind Std Complex

/-- The first-order remainder is uniformly small relative to the increment,
with both endpoints in the interval. -/
def HasUniformDerivOn (F f : Real → Complex) (a b : Real) : Prop :=
  ∀ η : Real, 0 < η → ∃ δ : Real, 0 < δ ∧ ∀ x y : Real,
    a ≤ x → x ≤ b → a ≤ y → y ≤ b → Real.abs (y-x) < δ →
    cNorm (F y-F x-ofReal (y-x)*f x) ≤ η*Real.abs (y-x)

theorem TaggedPartition.point_mono {a b : Real} (P : TaggedPartition a b) {j k : Nat}
    (hjk : j ≤ k) (hks : k ≤ P.size) : P.point j ≤ P.point k := by
  induction k with
  | zero => have h : j = 0 := by omega
            rw [h]
            grind only
  | succ k ih =>
    by_cases h : j = k+1
    · rw [h]; grind only
    · have hprev := ih (by omega) (by omega)
      have htag := P.tag_mem k (by omega)
      grind only

private theorem tagged_cell_error {F f : Real → Complex} {a b δ η : Real}
    (hd : ∀ x y : Real, a ≤ x → x ≤ b → a ≤ y → y ≤ b → Real.abs (y-x) < δ →
      cNorm (F y-F x-ofReal (y-x)*f x) ≤ η*Real.abs (y-x))
    {u v t : Real} (hau : a ≤ u) (hut : u ≤ t) (htv : t ≤ v) (hvb : v ≤ b) (hm : v-u < δ) :
    cNorm (ofReal (v-u)*f t - (F v-F u)) ≤ η*(v-u) := by
  have hv : Real.abs (v-t) = v-t := Real.abs_of_nonneg (by grind only)
  have hu : Real.abs (u-t) = t-u := by
    unfold Real.abs
    split <;> ton_prove
  have h₁ := hd t v (by grind only) (by grind only) (by grind only) hvb (by rw [hv]; grind only)
  have h₂ := hd t u (by grind only) (by grind only) hau (by grind only) (by rw [hu]; grind only)
  rw [hv] at h₁
  rw [hu] at h₂
  have hscalar : ofReal (v-u) = ofReal (v-t)-ofReal (u-t) := by
    ext <;> simp only [Ring.sub_eq_add_neg, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im] <;> grind only
  have htri := cNorm_add_le (-(F v-F t-ofReal (v-t)*f t)) (F u-F t-ofReal (u-t)*f t)
  rw [show -(F v-F t-ofReal (v-t)*f t)+(F u-F t-ofReal (u-t)*f t) =
    ofReal (v-u)*f t-(F v-F u) by rw [hscalar]; grind only, cNorm_neg] at htri
  have hle : cNorm (ofReal (v-u)*f t-(F v-F u)) ≤ η*(v-t)+η*(t-u) := by grind only
  rw [show η*(v-t)+η*(t-u)=η*(v-u) by grind only] at hle
  exact hle

/-- The fundamental theorem of calculus on a compact interval, obtained by
telescoping the first-order remainders over arbitrary fine tagged partitions. -/
theorem ftc_of_uniform_deriv {F f : Real → Complex} {a b : Real}
    (hab : a ≤ b) (hF : HasUniformDerivOn F f a b) :
    HasIntegralOn f a b (F b-F a) := by
  refine ⟨hab, fun ε hε => ?_⟩
  let η := ε/(b-a+1)
  obtain ⟨hη, he⟩ := scale_tolerance_choice (show 0 ≤ b-a by grind only) hε
  obtain ⟨δ, hδ, hd'⟩ := hF η hη
  refine ⟨δ, hδ, fun P hP => ?_⟩
  let w := fun i : Nat => ofReal (P.point (i+1)-P.point i)*f (P.tag i)
  have bound (n : Nat) (hn : n ≤ P.size) :
      cNorm (prefixSum w n - (F (P.point n)-F (P.point 0))) ≤
      η*(P.point n-P.point 0) := by
    induction n with
    | zero =>
      rw [show F (P.point 0)-F (P.point 0) = 0 by grind only, show P.point 0-P.point 0=0 by grind only]
      change cNorm (0-0) ≤ η*0
      rw [show (0 : Complex)-0 = 0 by grind only, cNorm_zero]
      grind only
    | succ n ih =>
      have hin : n < P.size := by omega
      have hprev := ih (by omega)
      have hstart := P.point_mono (j := 0) (k := n) (by omega) (by omega)
      rw [P.first] at hstart
      have hend := P.point_mono (j := n+1) (k := P.size) (by omega) (Nat.le_refl _)
      rw [P.last] at hend
      have ht := P.tag_mem n hin
      have hcell := tagged_cell_error hd' hstart ht.1 ht.2 hend (hP n hin)
      change cNorm (w n-(F (P.point (n+1))-F (P.point n))) ≤ η*(P.point (n+1)-P.point n) at hcell
      have htri := cNorm_add_le (prefixSum w n-(F (P.point n)-F (P.point 0)))
        (w n-(F (P.point (n+1))-F (P.point n)))
      rw [show (prefixSum w n-(F (P.point n)-F (P.point 0)))+
        (w n-(F (P.point (n+1))-F (P.point n))) =
        prefixSum w (n+1)-(F (P.point (n+1))-F (P.point 0)) by rw [prefixSum]; grind only] at htri
      have heq : η*(P.point n-P.point 0)+η*(P.point (n+1)-P.point n) = η*(P.point (n+1)-P.point 0) := by grind only
      grind only
  have h := bound P.size (Nat.le_refl _)
  rw [P.first, P.last] at h
  exact Preorder.lt_of_le_of_lt h he


end RH.GRH

namespace RH.GRH

open Lean.Grind Std Complex

law Complex.re_le_cNorm (z : Complex) : z.re ≤ cNorm z

namespace TaggedPartition

private law cell_width_nonneg {a b : Real} (P : TaggedPartition a b) {i : Nat} (hi : i < P.size) :
    0 ≤ P.point (i+1)-P.point i

theorem sum_nonneg {a b : Real} (P : TaggedPartition a b) (f : Real → Real)
    (hf : ∀ t, a ≤ t → 0 ≤ f t) : 0 ≤ (P.riemannSum (fun t => ofReal (f t))).re := by
  let g := fun i : Nat => ofReal (P.point (i+1)-P.point i)*ofReal (f (P.tag i))
  have h (n : Nat) (hn : n ≤ P.size) : 0 ≤ (prefixSum g n).re := by
    induction n with
    | zero => change (0 : Real) ≤ 0; grind only
    | succ n ih =>
      have hp := ih (by omega)
      have htag := P.tag_mem n (by omega)
      have hpoint : a ≤ P.point n := by
        simpa only [P.first] using P.point_mono (Nat.zero_le n) (by omega)
      have hweight := OrderedRing.mul_nonneg (cell_width_nonneg P (i := n) (by omega))
        (hf (P.tag n) (by grind only))
      simp only [prefixSum, add_re, g, mul_re, ofReal_re, ofReal_im] at *
      grind only
  exact h P.size (Nat.le_refl _)

theorem norm_sum_le {a b : Real} (P : TaggedPartition a b) (f : Real → Complex) :
    cNorm (P.riemannSum f) ≤ (P.riemannSum (fun t => ofReal (cNorm (f t)))).re := by
  let w := fun i : Nat => P.point (i+1)-P.point i
  let g := fun i : Nat => ofReal (w i)*f (P.tag i)
  let h := fun i : Nat => ofReal (w i)*ofReal (cNorm (f (P.tag i)))
  have bound (n : Nat) (hn : n ≤ P.size) : cNorm (prefixSum g n) ≤ (prefixSum h n).re := by
    induction n with
    | zero => change cNorm 0 ≤ 0; rw [cNorm_zero]; grind only
    | succ n ih =>
      have hprev := ih (by omega)
      have hscale := cNorm_ofReal_nonneg (show 0 ≤ w n from cell_width_nonneg P (by omega))
      have htri := cNorm_add_le (prefixSum g n) (g n)
      have hg : cNorm (g n) = w n * cNorm (f (P.tag n)) := (cNorm_mul _ _).trans (by rw [hscale])
      have hh : (h n).re = w n * cNorm (f (P.tag n)) := by
        simp only [h, mul_re, ofReal_re, ofReal_im]; grind only
      rw [prefixSum, prefixSum, add_re]
      grind only
  exact bound P.size (Nat.le_refl _)

end TaggedPartition

private theorem nonneg_of_limits {x : Complex}
    (h : ∀ ε : Real, 0 < ε → ∃ z, 0 ≤ z.re ∧ cNorm (z-x) < ε) : 0 ≤ x.re := by
  by_cases hn : x.re < 0
  · obtain ⟨z, hz, hd⟩ := h (-x.re) (by grind only)
    have hr := re_le_cNorm (z-x)
    change z.re+(-x.re) ≤ _ at hr
    grind only
  · grind only

theorem norm_bound_of_limits {x y : Complex}
    (h : ∀ ε : Real, 0 < ε → ∃ u v, cNorm u ≤ v.re ∧ cNorm (u-x) < ε/2 ∧ cNorm (v-y) < ε/2) :
    cNorm x ≤ y.re := by
  by_cases hn : y.re < cNorm x
  · obtain ⟨u, v, hnorm, hu, hv⟩ := h (cNorm x-y.re) (by grind only)
    have htri := cNorm_add_le (-(u-x)) u
    rw [show -(u-x)+u=x by grind only, cNorm_neg] at htri
    have hr := re_le_cNorm (v-y)
    change v.re+(-y.re) ≤ _ at hr
    grind only
  · grind only

theorem HasIntegralOn.nonneg {f : Real → Real} {a b : Real} {x : Complex}
    (hx : HasIntegralOn (fun t => ofReal (f t)) a b x)
    (hf : ∀ t, a ≤ t → 0 ≤ f t) : 0 ≤ x.re := by
  apply nonneg_of_limits
  intro ε hε
  obtain ⟨d, hd, hP⟩ := hx.2 _ hε
  obtain ⟨P, hPd⟩ := TaggedPartition.exists_fine hx.1 hd
  exact ⟨_, P.sum_nonneg f hf, hP P hPd⟩

theorem intIoi_nonneg {f : Real → Real} (hf : IntegrableIoi (fun t => ofReal (f t)))
    (hp : ∀ t, 0 < t → 0 ≤ f t) : 0 ≤ (intIoi (fun t => ofReal (f t))).re := by
  obtain ⟨x, hx⟩ := hf
  rw [hx.intIoi_eq]
  apply nonneg_of_limits
  intro ε hε
  obtain ⟨r, R, hr, hrR, h⟩ := hx.2 _ hε
  obtain ⟨I, hI⟩ := hx.1 r R hr hrR
  exact ⟨I, hI.nonneg (fun t ht => hp t (by grind only)),
    h r R hr (by grind only) (by grind only) I hI⟩

end RH.GRH

namespace RH.GRH

open Lean.Grind Std Complex

theorem TaggedPartition.norm_sum_le_of_bound {a b : Real} (P : TaggedPartition a b)
    {f : Real → Complex} {g : Real → Real} (hb : ∀ t, a ≤ t → cNorm (f t) ≤ g t) :
    cNorm (P.riemannSum f) ≤ (P.riemannSum (fun t => ofReal (g t))).re := by
  let F := fun t => ofReal (cNorm (f t))
  let D := fun t => ofReal (g t - cNorm (f t))
  have he : (fun t => F t + D t) = (fun t => ofReal (g t)) := by
    funext t
    ext <;> simp only [F, D, add_re, add_im, ofReal_re, ofReal_im] <;> grind only
  have hsum := congrArg Complex.re (P.sum_add F D)
  rw [he, add_re] at hsum
  have hd : 0 ≤ (P.riemannSum D).re :=
    P.sum_nonneg (fun t => g t-cNorm (f t)) (fun t ht => by have := hb t ht; grind only)
  have hf : cNorm (P.riemannSum f) ≤ (P.riemannSum F).re := P.norm_sum_le f
  grind only

theorem HasIntegralOn.norm_le_of_bound {f : Real → Complex} {g : Real → Real} {a b : Real} {x y : Complex}
    (hx : HasIntegralOn f a b x) (hy : HasIntegralOn (fun t => ofReal (g t)) a b y)
    (hb : ∀ t, a ≤ t → cNorm (f t) ≤ g t) : cNorm x ≤ y.re := by
  apply norm_bound_of_limits
  intro ε hε
  have hη : 0 < ε/2 := by grind only
  obtain ⟨d, hd, hPf⟩ := hx.2 _ hη
  obtain ⟨e, he, hPg⟩ := hy.2 _ hη
  obtain ⟨r, hr, hrd, hre⟩ := common_radius hd he
  obtain ⟨P, hPr⟩ := TaggedPartition.exists_fine hx.1 hr
  refine ⟨_, _, P.norm_sum_le_of_bound hb, hPf P ?_, hPg P ?_⟩
  · intro i hi; have := hPr i hi; grind only
  · intro i hi; have := hPr i hi; grind only

theorem HasIntegralIoi.norm_le_of_bound {f : Real → Complex} {g : Real → Real} {x y : Complex}
    (hx : HasIntegralIoi f x) (hy : HasIntegralIoi (fun t => ofReal (g t)) y)
    (hb : ∀ t, 0 < t → cNorm (f t) ≤ g t) : cNorm x ≤ y.re := by
  apply norm_bound_of_limits
  intro ε hε
  have hη : 0 < ε/2 := by grind only
  obtain ⟨r, R, hr, hrR, hh⟩ := (hx.2 _ hη).inter (hy.2 _ hη)
  have h := hh r R hr (by grind only) (by grind only)
  obtain ⟨I, hI⟩ := hx.1 r R hr hrR
  obtain ⟨J, hJ⟩ := hy.1 r R hr hrR
  exact ⟨I, J, hI.norm_le_of_bound hJ (fun t ht => hb t (by grind only)), h.1 I hI, h.2 J hJ⟩

theorem HasIntegralOn.norm_le {f : Real → Complex} {a b : Real} {x y : Complex}
    (hx : HasIntegralOn f a b x) (hy : HasIntegralOn (fun t => ofReal (cNorm (f t))) a b y) :
    cNorm x ≤ y.re := by
  exact hx.norm_le_of_bound hy (fun _ _ => IsPreorder.le_refl _)

theorem cNorm_intIoi_le {f : Real → Complex} (hf : IntegrableIoi f)
    (hg : IntegrableIoi (fun t => ofReal (cNorm (f t)))) :
    cNorm (intIoi f) ≤ (intIoi (fun t => ofReal (cNorm (f t)))).re := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  rw [hx.intIoi_eq, hy.intIoi_eq]
  exact hx.norm_le_of_bound hy (fun _ _ => IsPreorder.le_refl _)

theorem HasIntegralIoi.sub {f g : Real → Complex} {x y : Complex}
    (hx : HasIntegralIoi f x) (hy : HasIntegralIoi g y) : HasIntegralIoi (fun t => f t - g t) (x-y) := by
  have he : (fun t => f t + (-1)*g t) = (fun t => f t-g t) := by funext t; grind only
  have h := hx.add (hy.mul_left (-1))
  rw [he, show x + (-1)*y = x-y by grind only] at h
  exact h

private theorem HasIntegralIoi.real_mul {g : Real → Real} {y : Complex}
    (hy : HasIntegralIoi (fun t => ofReal (g t)) y) (a : Real) :
    HasIntegralIoi (fun t => ofReal (a*g t)) (ofReal a*y) := by
  have he : (fun t => ofReal a * ofReal (g t)) = (fun t => ofReal (a * g t)) := by
    funext t
    ext <;> simp only [ofReal_re, ofReal_im, mul_re, mul_im] <;> grind only
  exact he ▸ hy.mul_left (ofReal a)

/-- Weighted uniform convergence: an integrable envelope bounds the approximation
error with a coefficient tending to zero. All integrals are improper Riemann integrals. -/
theorem tendsto_intIoi_of_weighted_uniform {f : Nat → Real → Complex} {F : Real → Complex}
    {g : Real → Real} (hf : ∀ n, IntegrableIoi (f n)) (hF : IntegrableIoi F)
    (hg : IntegrableIoi (fun t => ofReal (g t))) (hgn : ∀ t, 0 < t → 0 ≤ g t)
    (h : ∀ η : Real, 0 < η → ∃ N : Nat, ∀ n, N ≤ n → ∀ t, 0 < t → cNorm (f n t-F t) ≤ η*g t) :
    ∀ ε : Real, 0 < ε → ∃ N : Nat, ∀ n, N ≤ n → cNorm (intIoi (f n)-intIoi F) < ε := by
  obtain ⟨y, hy⟩ := hg
  obtain ⟨x, hx⟩ := hF
  have hn : 0 ≤ y.re := by
    have hnon := intIoi_nonneg (show IntegrableIoi (fun t => ofReal (g t)) from ⟨y, hy⟩) hgn
    rwa [hy.intIoi_eq] at hnon
  intro ε hε
  let η := ε/(y.re+1)
  obtain ⟨hη, hlim⟩ := scale_tolerance_choice hn hε
  obtain ⟨N, hN⟩ := h η hη
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨v, hv⟩ := hf n
  have hmajor := (hv.sub hx).norm_le_of_bound (hy.real_mul η) (hN n hn)
  rw [hv.intIoi_eq, hx.intIoi_eq]
  simp only [mul_re, ofReal_re, ofReal_im, Semiring.zero_mul] at hmajor
  grind only


end RH.GRH

namespace RH.GRH

open Lean.Grind Std Complex

universe w
variable {ι : Type w}

private theorem bounded_subsum_difference {f : ι → Complex} {b : ι → Real} {g : Real}
    (h : ∀ i, cNorm (f i) ≤ b i*g) {J L : List ι} (hJ : J.Nodup) (hsub : J ⊆ L) :
    cNorm (sumOver f L - sumOver f J) ≤
      ((sumOver (fun i => ofReal (b i)) L).re - (sumOver (fun i => ofReal (b i)) J).re)*g := by
  classical
  induction J generalizing L with
  | nil =>
    change cNorm (sumOver f L - 0) ≤ ((sumOver _ L).re-0)*g
    rw [show sumOver f L - 0 = sumOver f L by grind only, show (sumOver (fun i => ofReal (b i)) L).re-0 =
      (sumOver (fun i => ofReal (b i)) L).re by grind only]
    induction L with
    | nil => change cNorm 0 ≤ 0*g; rw [cNorm_zero]; grind only
    | cons j L ih =>
      have ht := cNorm_add_le (f j) (sumOver f L)
      have hk := h j
      have hm := ih (fun _ he => nomatch he)
      simp only [sumOver, listSum, add_re, ofReal_re]
      grind only
  | cons j J ih =>
    obtain ⟨hj, hJn⟩ := List.nodup_cons.mp hJ
    have hmem := hsub (show j ∈ j :: J from List.mem_cons_self)
    have htail : J ⊆ L.erase j := by
      intro k hk
      have hne : k ≠ j := fun e => hj (e ▸ hk)
      exact (List.mem_erase_of_ne hne).mpr (hsub (List.mem_cons_of_mem j hk))
    have hh := ih hJn htail
    dsimp only [sumOver]
    rw [listSum_perm f (List.perm_cons_erase hmem), listSum_perm (fun i => ofReal (b i)) (List.perm_cons_erase hmem)]
    simp only [listSum, add_re, ofReal_re]
    rw [show f j + listSum f (L.erase j) - (f j + listSum f J) = listSum f (L.erase j) - listSum f J by grind only]
    grind only

/-- A summable scalar majorant gives a single finite cutoff across all admissible parameters. -/
theorem weighted_subsum_bounds_on {α : Type _} {D : α → Prop} {f : ι → α → Complex} {b : ι → Real} {g : α → Real}
    (hb : Summable (fun i => ofReal (b i))) (hgn : ∀ t, D t → 0 ≤ g t)
    (hf : ∀ i t, D t → cNorm (f i t) ≤ b i*g t) :
    ∀ η : Real, 0 < η → ∃ K : List ι, ∀ J : List ι, J.Nodup → K ⊆ J →
    ∀ t, D t → cNorm (sumOver (fun i => f i t) J - tsum (fun i => f i t)) ≤ η*g t := by
  obtain ⟨B, hB⟩ := hb
  intro η hη
  have hη' : 0 < η/2 := by grind only
  obtain ⟨K, hK⟩ := hB _ hη'
  refine ⟨K, fun J hJ hKJ t ht => ?_⟩
  let F := fun i => f i t
  let β := fun i => ofReal (b i)
  have hs : Summable F := by
    apply summable_of_norm_le (b := fun i => b i*g t) (fun i => hf i t ht)
    have hfun : (fun i => ofReal (g t)*ofReal (b i)) = (fun i => ofReal (b i*g t)) := by
      funext i
      ext <;> simp only [mul_re, mul_im, ofReal_re, ofReal_im] <;> grind only
    exact ⟨_, hfun ▸ hB.mul_left (ofReal (g t))⟩
  obtain ⟨z, hz⟩ := hs
  change cNorm (sumOver F J-tsum F) ≤ η*g t
  rw [hz.tsum_eq]
  by_cases hfail : η*g t < cNorm (sumOver F J-z)
  · let gap := cNorm (sumOver F J-z)-η*g t
    have hg : 0 < gap := by dsimp [gap]; grind only
    obtain ⟨A, hA⟩ := hz gap hg
    obtain ⟨L, hL, hcover⟩ := exists_nodup_cover (A++J)
    have hAL : A ⊆ L := fun _ hm => hcover (List.mem_append.mpr (.inl hm))
    have hJL : J ⊆ L := fun _ hm => hcover (List.mem_append.mpr (.inr hm))
    have hKL : K ⊆ L := fun _ hm => hJL (hKJ hm)
    have hsL : cNorm (sumOver β L - B) < η/2 := hK L hL hKL
    have hsJ : cNorm (sumOver β J - B) < η/2 := hK J hJ hKJ
    have coordsJ := (Complex.coordinates_le_cNorm (sumOver β J-B)).1.1
    have coordsL := (Complex.coordinates_le_cNorm (sumOver β L-B)).1.2
    change _ ≤ (sumOver β J).re + -B.re at coordsJ
    change (sumOver β L).re + -B.re ≤ _ at coordsL
    have hd : (sumOver β L).re - (sumOver β J).re ≤ η := by grind only
    have hscaled := OrderedRing.mul_le_mul_of_nonneg_right hd (hgn t ht)
    have hdiff := bounded_subsum_difference (f := F) (b := b) (g := g t) (fun i => hf i t ht) hJ hJL
    change cNorm (sumOver F L - sumOver F J) ≤ ((sumOver β L).re - (sumOver β J).re)*g t at hdiff
    have hnear := hA L hL hAL
    have htri := cNorm_add_le (-(sumOver F L - sumOver F J)) (sumOver F L - z)
    rw [show -(sumOver F L - sumOver F J)+(sumOver F L-z)=sumOver F J-z by grind only, cNorm_neg] at htri
    dsimp [gap] at hnear
    grind only
  · grind only

theorem weighted_subsum_bounds {f : ι → Real → Complex} {b : ι → Real} {g : Real → Real}
    (hb : Summable (fun i => ofReal (b i))) (hgn : ∀ t, 0 < t → 0 ≤ g t)
    (hf : ∀ i t, 0 < t → cNorm (f i t) ≤ b i*g t) :
    ∀ η : Real, 0 < η → ∃ K : List ι, ∀ J : List ι, J.Nodup → K ⊆ J →
    ∀ t, 0 < t → cNorm (sumOver (fun i => f i t) J - tsum (fun i => f i t)) ≤ η*g t :=
  weighted_subsum_bounds_on (D:=fun t => 0<t) hb hgn hf

private theorem hasIntegralIoi_sumOver {f : ι → Real → Complex}
    (hf : ∀ i, IntegrableIoi (f i)) (J : List ι) :
    HasIntegralIoi (fun t => sumOver (fun i => f i t) J) (sumOver (fun i => intIoi (f i)) J) := by
  induction J with
  | nil => exact hasIntegralIoi_zero
  | cons i J ih =>
    obtain ⟨z, hz⟩ := hf i
    change HasIntegralIoi (fun t => f i t + sumOver (fun i => f i t) J) (intIoi (f i) + sumOver (fun i => intIoi (f i)) J)
    rw [hz.intIoi_eq]
    exact hz.add ih

/-- Integrate an absolutely dominated series term by term when its pointwise sum is
improper Riemann integrable. One summable scalar sequence controls all positive inputs. -/
theorem hasSum_intIoi_of_summable_majorant {f : ι → Real → Complex} {b : ι → Real} {g : Real → Real}
    (hf : ∀ i, IntegrableIoi (f i)) (hF : IntegrableIoi (fun t => tsum (fun i => f i t)))
    (hg : IntegrableIoi (fun t => ofReal (g t))) (hgn : ∀ t, 0 < t → 0 ≤ g t)
    (hb : Summable (fun i => ofReal (b i)))
    (hdom : ∀ i t, 0 < t → cNorm (f i t) ≤ b i*g t) :
    HasSum (fun i => intIoi (f i)) (intIoi (fun t => tsum (fun i => f i t))) := by
  obtain ⟨y, hy⟩ := hg
  obtain ⟨x, hx⟩ := hF
  have hnon : 0 ≤ y.re := by
    have h := intIoi_nonneg (show IntegrableIoi (fun t => ofReal (g t)) from ⟨y, hy⟩) hgn
    rwa [hy.intIoi_eq] at h
  rw [hx.intIoi_eq]
  intro ε hε
  let η := ε/(y.re+1)
  obtain ⟨hη, hlim⟩ := scale_tolerance_choice hnon hε
  obtain ⟨K, hK⟩ := weighted_subsum_bounds hb hgn hdom η hη
  refine ⟨K, fun J hJ hsub => ?_⟩
  have hY := hy.real_mul η
  have hbound := ((hasIntegralIoi_sumOver hf J).sub hx).norm_le_of_bound hY (hK J hJ hsub)
  simp only [mul_re, ofReal_re, ofReal_im, Semiring.zero_mul] at hbound
  grind only


end RH.GRH

/-! ## Analytic inference rules for scale computations -/

namespace RH.GRH.Real

theorem exp_mono {x y : Real} (h : x ≤ y) : exp x ≤ exp y := exp_le_iff_le.mpr h

theorem le_of_log_le {x y : Real} (hx : 0 < x) (hy : 0 < y) (h : log x ≤ log y) : x ≤ y := by
  simpa only [exp_log hx, exp_log hy] using exp_mono h

theorem lt_of_log_lt {x y : Real} (hx : 0 < x) (hy : 0 < y) (h : log x < log y) : x < y := by
  simpa only [exp_log hx, exp_log hy] using exp_strictMono h

theorem log_rpow {x : Real} (hx : 0 < x) (y : Real) : log (x^y) = y * log x := by
  rw [rpow_of_pos hx, log_exp]

theorem abs_nonneg (x : Real) : 0 ≤ abs x := by
  unfold abs
  split <;> grind only

attribute [ton_law] exp_zero exp_add exp_neg exp_pos exp_mono exp_strictMono
  log_one log_mul log_div log_pow log_rpow exp_log log_exp add_one_le_exp log_le_self
  le_of_log_le lt_of_log_lt sqrt_sq sqrt_nonneg sqrt_mono
  pow_pos_of_pos rpow_of_pos rpow_pos rpow_add rpow_mul rpow_natCast rpow_mono_base rpow_mono_exponent
  abs_of_nonneg abs_of_neg abs_nonneg

attribute [ton_fold] exp_zero exp_add exp_neg log_one log_mul log_div log_pow log_rpow
  exp_log log_exp sqrt_sq abs_of_nonneg abs_of_neg

end RH.GRH.Real

namespace RH.GRH.Complex

attribute [ton_law] exp_zero exp_add cNorm_exp cNorm_zero cNorm_one cNorm_neg cNorm_mul
  cNorm_pow cNorm_add_le cNorm_nonneg cNorm_sq cNorm_ofReal_nonneg normSq_mul normSq_nonneg

attribute [ton_fold] exp_zero exp_add cNorm_exp cNorm_zero cNorm_one cNorm_neg cNorm_mul
  cNorm_pow cNorm_sq cNorm_ofReal_nonneg cNorm_conj normSq_mul
  conj_conj conj_add conj_sub conj_mul

end RH.GRH.Complex

#print axioms RH.GRH.Real.exp_mono
#print axioms RH.GRH.Real.le_of_log_le
#print axioms RH.GRH.Real.lt_of_log_lt
#print axioms RH.GRH.Real.log_rpow
#print axioms RH.GRH.Real.abs_nonneg
#print axioms RH.GRH.Real.exists_zero_of_sign_change
#print axioms RH.GRH.Real.pi_gt_three
#print axioms RH.GRH.Real.pi_lt_four
#print axioms RH.GRH.Real.eq_pi_div_two_of_cos_eq_zero
#print axioms RH.GRH.Real.le_sin_mul
#print axioms RH.GRH.Real.harmonic_le_one_add_log
#print axioms RH.GRH.Real.stirling_upper
#print axioms RH.GRH.Complex.expSeriesSum_add
#print axioms RH.GRH.Real.cos_add
#print axioms RH.GRH.Real.sin_add
#print axioms RH.GRH.Real.sin_two_mul
#print axioms RH.GRH.Real.cos_sq_add_sin_sq
#print axioms RH.GRH.Complex.exp_add
#print axioms RH.GRH.Complex.cNorm_exp
#print axioms RH.GRH.Complex.cpow_add
#print axioms RH.GRH.summable_pSeries
#print axioms RH.GRH.HasDerivAt.unique
#print axioms RH.GRH.HasDerivAt.deriv_eq
#print axioms RH.GRH.analyticAt_expSeriesSum
#print axioms RH.GRH.tsum_prod_fubini
#print axioms RH.GRH.ftc_of_uniform_deriv
#print axioms RH.GRH.hasSum_intIoi_of_summable_majorant
#print axioms RH.GRH.Real.exp_add
#print axioms RH.GRH.Real.exp_neg
#print axioms RH.GRH.Real.exp_pos
#print axioms RH.GRH.Real.add_one_le_exp
#print axioms RH.GRH.Real.exp_strictMono
#print axioms RH.GRH.Real.exp_surjective_pos
#print axioms RH.GRH.Real.log_exp
#print axioms RH.GRH.Real.exp_log
#print axioms RH.GRH.Real.log_one
#print axioms RH.GRH.Real.log_mul
#print axioms RH.GRH.Real.log_div
#print axioms RH.GRH.Real.log_pow
#print axioms RH.GRH.Real.log_le_self
#print axioms RH.GRH.Real.log_strictMono
#print axioms RH.GRH.Real.rpow_add
#print axioms RH.GRH.Real.rpow_mul
#print axioms RH.GRH.Real.rpow_natCast
#print axioms RH.GRH.Real.rpow_mono_base
#print axioms RH.GRH.Real.rpow_mono_exponent
#print axioms RH.GRH.Complex.expTerm_summable
#print axioms RH.GRH.Complex.expSeriesSum_zero
#print axioms RH.GRH.Real.cos_zero
#print axioms RH.GRH.Real.sin_zero
#print axioms RH.GRH.Complex.exp_zero
#print axioms RH.GRH.SeqLimit.eq_of_sub
#print axioms RH.GRH.TaggedPartition.exists_fine
#print axioms RH.GRH.hasIntegralOn_const
#print axioms RH.GRH.HasIntegralOn.unique
#print axioms RH.GRH.HasIntegralIoi.unique
#print axioms RH.GRH.intIoi_zero
#print axioms RH.GRH.intIoi_add
#print axioms RH.GRH.intIoi_mul_left
#print axioms RH.GRH.intIoi_nonneg
#print axioms RH.GRH.cNorm_intIoi_le
#print axioms RH.GRH.HasIntegralIoi.norm_le_of_bound
#print axioms RH.GRH.tendsto_intIoi_of_weighted_uniform
#print axioms RH.GRH.Real.ofRat_inj
#print axioms RH.GRH.Real.instCommRing
#print axioms RH.GRH.Real.instCharZero
#print axioms RH.GRH.Real.realField
#print axioms RH.GRH.Real.instOrderedRing
#print axioms RH.GRH.Real.instScalar
#print axioms RH.GRH.Real.exists_nat_gt
#print axioms RH.GRH.Real.exists_rat_between
#print axioms RH.GRH.Real.floor_spec
#print axioms RH.GRH.Real.ceil_spec
#print axioms RH.GRH.Real.exists_isLUB
#print axioms RH.GRH.Real.sqrt_nonneg
#print axioms RH.GRH.Real.sqrt_sq
#print axioms RH.GRH.Real.sqrt_mono
#print axioms RH.GRH.Real.expSeries_isCauchy
#print axioms RH.GRH.Real.expSeries_cauchyEq
#print axioms RH.GRH.Real.exp_zero
#print axioms RH.GRH.Real.add_one_le_exp_of_nonneg
#print axioms RH.GRH.Real.exp_unbounded
#print axioms RH.GRH.Real.exp_one_lt_three
#print axioms RH.GRH.Complex.instField
#print axioms RH.GRH.Complex.normSq_eq_zero_iff
#print axioms RH.GRH.Complex.normSq_mul
#print axioms RH.GRH.Complex.cNorm_add_le
#print axioms RH.GRH.Complex.cNorm_mul
#print axioms RH.GRH.HasSum.unique
#print axioms RH.GRH.HasSum.tsum_eq
#print axioms RH.GRH.HasSum.add
#print axioms RH.GRH.HasSum.mul_left
#print axioms RH.GRH.summable_of_norm_le
#print axioms RH.GRH.summable_of_summable_norm
#print axioms RH.GRH.hasSum_geometric

/-! ## Analytic germs, local Taylor series, and identity on connected domains -/

namespace RH.GRH
open Complex
@[ton_fold] law Complex.sub_re (z w : Complex) : (z-w).re = z.re-w.re
@[ton_fold] law Complex.sub_im (z w : Complex) : (z-w).im = z.im-w.im

end RH.GRH


namespace RH.GRH
open Complex Lean.Grind Std

/-- A pole of finite order becomes analytic after multiplication by a power of
the local coordinate. Values at the center play no role in a meromorphic germ. -/
def MeromorphicAt (f : Complex → Complex) (z : Complex) : Prop :=
  ∃ n : Nat, ∃ g : Complex → Complex, AnalyticAt g z ∧
    ∃ r : Real, 0 < r ∧ ∀ w : Complex, w ≠ z → cNorm (w-z) < r →
      (w-z)^n * f w = g w

def MeromorphicOn (f : Complex → Complex) (D : Complex → Prop) : Prop :=
  ∀ z, D z → MeromorphicAt f z

/-- A zero of order n has an analytic unit after its local coordinate factor is removed. -/
def HasAnalyticOrderAt (f : Complex → Complex) (z : Complex) (n : Nat) : Prop :=
  ∃ u : Complex → Complex, AnalyticAt u z ∧ u z ≠ 0 ∧
    ∃ r : Real, 0 < r ∧ ∀ w : Complex, cNorm (w-z) < r → f w = (w-z)^n * u w

/-- Natural-valued order, taking zero when the germ has no finite order. -/
noncomputable def analyticOrderNatAt (f : Complex → Complex) (z : Complex) : Nat := by
  classical
  exact if h : ∃ n, HasAnalyticOrderAt f z n then h.choose else 0

theorem AnalyticAt.meromorphicAt {f : Complex → Complex} {z : Complex} (h : AnalyticAt f z) :
    MeromorphicAt f z := by
  exact ⟨0, f, h, 1, by grind only, fun _ _ _ => by rw [Semiring.pow_zero, Semiring.one_mul]⟩

theorem AnalyticOn.meromorphicOn {f : Complex → Complex} {D : Complex → Prop} (h : AnalyticOn f D) :
    MeromorphicOn f D := fun z hz => (h z hz).meromorphicAt

theorem HasAnalyticOrderAt.zero_iff {f : Complex → Complex} {z : Complex} {n : Nat}
    (h : HasAnalyticOrderAt f z n) : n = 0 ↔ f z ≠ 0 := by
  obtain ⟨u, _, hu, r, hr, he⟩ := h
  have hz : z-z = 0 := by grind only
  have eval := he z (by rw [hz, cNorm_zero]; exact hr)
  rw [hz] at eval
  cases n with
  | zero =>
    rw [Semiring.pow_zero, Semiring.one_mul] at eval
    exact ⟨fun _ => eval ▸ hu, fun _ => rfl⟩
  | succ n =>
    rw [Semiring.pow_succ, Semiring.mul_zero, Semiring.zero_mul] at eval
    simp [eval]

theorem analyticOrderNatAt_zero_iff {f : Complex → Complex} {z : Complex}
    (h : ∃ n, HasAnalyticOrderAt f z n) : analyticOrderNatAt f z = 0 ↔ f z ≠ 0 := by
  rw [analyticOrderNatAt, dite_eq_left h]
  exact h.choose_spec.zero_iff

theorem HasSum.single {I : Type} [DecidableEq I] (j : I) (c : Complex) :
    HasSum (fun i => if i = j then c else 0) c := by
  intro ε hε
  refine ⟨[j], fun J hJ includes => ?_⟩
  have mem : j ∈ J := includes (List.mem_singleton.mpr rfl)
  have subtotal (L : List I) (hL : L.Nodup) :
      sumOver (fun i => if i = j then c else 0) L = if j ∈ L then c else 0 := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hL
      by_cases h : i = j
      · subst i
        simp only [sumOver, Kernel.Operators.listSum, ih ht, ite_eq_right hi,
          Semiring.add_zero, List.mem_cons_self, ite_true]
      · simp only [sumOver, Kernel.Operators.listSum, ite_eq_right h, ih ht, AddCommMonoid.zero_add,
          List.mem_cons, Ne.symm h, false_or]
  rw [subtotal _ hJ, ite_eq_left mem, show c-c=0 by grind only, cNorm_zero]
  exact hε

theorem analyticAt_centeredPow (z : Complex) (n : Nat) :
    AnalyticAt (fun w => (w-z)^n) z := by
  refine ⟨1, by grind only, fun i => if i=n then 1 else 0, fun w _ => ?_⟩
  have he : (fun i : Nat => (if i=n then (1 : Complex) else 0)*(w-z)^i) =
      fun i => if i=n then (w-z)^n else 0 := by
    funext i
    by_cases h : i=n
    · simp only [h, ite_true, Semiring.one_mul]
    · simp only [ite_eq_right h, Semiring.zero_mul]
  rw [he]
  exact HasSum.single n _

theorem AnalyticAt.mul_left {f : Complex → Complex} {z : Complex}
    (hf : AnalyticAt f z) (c : Complex) : AnalyticAt (fun w => c*f w) z := by
  obtain ⟨r, hr, a, ha⟩ := hf
  refine ⟨r, hr, fun n => c*a n, fun w hw => ?_⟩
  simpa only [Semiring.mul_assoc] using (ha w hw).mul_left c

theorem analyticAt_const (c z : Complex) : AnalyticAt (fun _ => c) z := by
  simpa only [Semiring.pow_zero, Semiring.mul_one] using (analyticAt_centeredPow z 0).mul_left c

theorem AnalyticAt.add {f g : Complex → Complex} {z : Complex}
    (hf : AnalyticAt f z) (hg : AnalyticAt g z) : AnalyticAt (fun w => f w + g w) z := by
  obtain ⟨r, hr, a, ha⟩ := hf
  obtain ⟨s, hs, b, hb⟩ := hg
  obtain ⟨δ, hd, hdr, hds⟩ := common_radius hr hs
  refine ⟨δ, hd, fun n => a n+b n, fun w hw => ?_⟩
  simpa only [Semiring.right_distrib] using
    (ha w (Preorder.lt_of_lt_of_le hw hdr)).add (hb w (Preorder.lt_of_lt_of_le hw hds))

theorem analyticAt_id (z : Complex) : AnalyticAt id z := by
  have h := (analyticAt_const z z).add (analyticAt_centeredPow z 1)
  have e : (fun w : Complex => z+(w-z)^1) = id := by funext w; change z+(w-z)^1=w; grind only
  rwa [e] at h

end RH.GRH

namespace RH.GRH

open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Every unconditionally convergent family in the complex plane is bounded. -/
theorem HasSum.bounded_terms {I : Type _} {f : I → Complex} {s : Complex} (h : HasSum f s) :
    ∃ C : Real, 0 < C ∧ ∀ i, cNorm (f i) ≤ C := by
  classical
  obtain ⟨K, hK⟩ := h 1 (by grind only)
  obtain ⟨L, hL, hKL⟩ := exists_nodup_cover K
  let total := sumRealOver (fun i => cNorm (f i)) L
  have nonneg : 0 ≤ total := sumRealOver_le_of_subset (fun i => cNorm_nonneg (f i))
    (J := []) List.nodup_nil (by simp)
  refine ⟨total+2, by grind only, fun i => ?_⟩
  by_cases hi : i ∈ L
  · have hb := sumRealOver_le_of_subset (fun j => cNorm_nonneg (f j))
        (J := [i]) (K := L) (by simp) (fun j hj => (List.mem_singleton.mp hj).symm ▸ hi)
    change cNorm (f i)+0 ≤ total at hb
    grind only
  · have h₁ := hK L hL hKL
    have h₂ := hK (i::L) (List.nodup_cons.mpr ⟨hi,hL⟩) (fun j hj => List.mem_cons_of_mem i (hKL hj))
    change cNorm ((f i+sumOver f L)-s) < 1 at h₂
    have ht := cNorm_add_le ((f i+sumOver f L)-s) (-(sumOver f L-s))
    rw [show ((f i+sumOver f L)-s) + -(sumOver f L-s) = f i by grind only, cNorm_neg] at ht
    grind only

/-- A geometric coefficient bound controls every Taylor remainder in the half-radius disc. -/
theorem powerSeries_tail_bound {a : Nat → Complex} {h s : Complex} {C q : Real}
    (hC : 0 ≤ C) (hq : 0 ≤ q) (hh : 2*q ≤ 1)
    (bound : ∀ k, cNorm (a k * h^k) ≤ C*q^k)
    (hs : HasSum (fun k => a k*h^k) s) (m : Nat) :
    cNorm (s - prefixSum (fun k => a k*h^k) m) ≤ 2*C*q^m := by
  let f := fun k : Nat => a k*h^k
  have pos (k : Nat) : 0 ≤ q^k := by
    induction k with
    | zero => rw [Semiring.pow_zero]; grind only
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hq
  have tail (n j : Nat) : cNorm (prefixSum (fun i => f (j+i)) n) ≤ 2*C*q^j := by
    induction n generalizing j with
    | zero => rw [prefixSum, cNorm_zero]; exact OrderedRing.mul_nonneg (by grind only) (pos j)
    | succ n ih =>
      rw [prefixSum_shift]
      change cNorm (f j + prefixSum (fun k => f (j+(k+1))) n) ≤ _
      have e : (fun k : Nat => f (j+(k+1))) = fun k => f ((j+1)+k) := by
        funext k; rw [show j+(k+1)=(j+1)+k by omega]
      rw [e]
      have ht := cNorm_add_le (f j) (prefixSum (fun k => f ((j+1)+k)) n)
      have hprev := ih (j+1)
      rw [Semiring.pow_succ] at hprev
      have hj : cNorm (f j) ≤ C*q^j := bound j
      have he := OrderedRing.mul_le_mul_of_nonneg_right hh (OrderedRing.mul_nonneg hC (pos j))
      grind only
  by_cases ok : cNorm (s-prefixSum f m) ≤ 2*C*q^m
  · exact ok
  let ε := cNorm (s-prefixSum f m) - 2*C*q^m
  have he : 0 < ε := by dsimp [ε]; grind only
  obtain ⟨N, hN⟩ := hs.partial_sums he
  have point := hN (m+N) (by omega)
  change cNorm (sumOver f (List.range (m+N)) - s) < ε at point
  rw [Complex.Taylor.range_eq_sumN, prefixSum_add] at point
  have ht := cNorm_add_le (-(prefixSum f m+prefixSum (fun k => f (m+k)) N-s))
    (prefixSum (fun k => f (m+k)) N)
  rw [show -(prefixSum f m+prefixSum (fun k => f (m+k)) N-s) + prefixSum (fun k => f (m+k)) N =
      s - prefixSum f m by grind only, cNorm_neg] at ht
  have := tail N m
  dsimp [ε] at point
  change cNorm (s-prefixSum f m) ≤ _
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

/-- A power-series representation on an open disc of specified radius. -/
def HasPowerSeriesOnBall (f : Complex → Complex) (a : Nat → Complex) (z : Complex) (r : Real) : Prop :=
  0 < r ∧ ∀ w, cNorm (w-z) < r → HasSum (fun k => a k*(w-z)^k) (f w)

/-- Inside a smaller disc, the error after m terms is bounded by a geometric tail. -/
theorem HasPowerSeriesOnBall.remainder {f a z r} (H : HasPowerSeriesOnBall f a z r) :
    ∃ R C : Real, 0 < R ∧ 0 < C ∧ ∀ h : Complex, 2*cNorm h ≤ R → ∀ m : Nat,
      cNorm (f (z+h) - prefixSum (fun k => a k*h^k) m) ≤ 2*C*(cNorm h/R)^m := by
  let R := r/2
  have hR : 0 < R := by have := H.1; dsimp [R]; grind only
  have hr : R < r := by have := H.1; dsimp [R]; grind only
  have hrn := cNorm_ofReal_nonneg (Preorder.le_of_lt hR)
  have haxis : z+ofReal R-z = ofReal R := by grind only
  have hs := H.2 (z+ofReal R) (by rw [haxis, hrn]; exact hr)
  rw [haxis] at hs
  obtain ⟨C, hC, hc⟩ := hs.bounded_terms
  refine ⟨R,C,hR,hC,fun h hh m => ?_⟩
  let q := cNorm h / R
  have hn := cNorm_nonneg h
  have hprod : R*q = cNorm h := by dsimp [q]; rw [CommSemiring.mul_comm, Field.div_mul_cancel (by grind only)]
  have hq : 0 ≤ q := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hR).mp (by rw [hprod, Semiring.mul_zero]; exact hn)
  have hhalf : 2*q ≤ 1 := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hR).mp (by
    rw [show R*(2*q)=2*(R*q) by grind only, hprod, Semiring.mul_one]; exact hh)
  have hb (k : Nat) : cNorm (a k*h^k) ≤ C*q^k := by
    have hpow : 0 ≤ q^k := by
      induction k with
      | zero => rw [Semiring.pow_zero]; grind only
      | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hq
    have ha := hc k
    rw [cNorm_mul, cNorm_pow, hrn] at ha
    rw [cNorm_mul, cNorm_pow, ← hprod, CommSemiring.mul_pow, ← Semiring.mul_assoc]
    exact OrderedRing.mul_le_mul_of_nonneg_right ha hpow
  have hz : z+h-z = h := by grind only
  have hseries := H.2 (z+h) (by rw [hz]; grind only)
  rw [hz] at hseries
  exact powerSeries_tail_bound (Preorder.le_of_lt hC) hq hhalf hb hseries m

theorem HasPowerSeriesOnBall.center {f a z r} (H : HasPowerSeriesOnBall f a z r) : f z = a 0 := by
  obtain ⟨R,C,hR,_,bound⟩ := H.remainder
  have h := bound 0 (by rw [cNorm_zero]; grind only) 1
  simp only [Semiring.add_zero, prefixSum, Semiring.pow_zero, Semiring.mul_one, AddCommMonoid.zero_add,
    cNorm_zero, Field.div_eq_mul_inv, Semiring.zero_mul, Semiring.pow_succ, Semiring.mul_zero] at h
  have hn := cNorm_nonneg (f z-a 0)
  have hz := (cNorm_eq_zero_iff _).mp (show cNorm (f z-a 0)=0 by grind only)
  grind only

theorem HasPowerSeriesOnBall.hasDerivAt {f a z r} (H : HasPowerSeriesOnBall f a z r) :
    HasDerivAt f (a 1) z := by
  obtain ⟨R,C,hR,hC,bound⟩ := H.remainder
  have center := H.center
  intro ε he
  let B := (2*C)/(R*R)
  have hB : 0 < B := by dsimp [B]; ton_prove
  have hd : 0 < ε/B := by ton_prove
  obtain ⟨δ,hδ,hsmall,hscale⟩ := common_radius (show 0 < R/2 by grind only) hd
  refine ⟨δ,hδ,fun h hh hnear => ?_⟩
  have hx := cNorm_nonneg h
  have hp : 0 < cNorm h := by have := cNorm_eq_zero_iff h; grind only
  have error := bound h (by grind only) 2
  have heq : prefixSum (fun k => a k*h^k) 2 = a 0 + a 1*h := by
    change 0 + a 0*h^0 + a 1*h^1 = _
    grind only
  rw [heq, ← center] at error
  let v := (f (z+h)-f z)/h-a 1
  have hve : v*h = f (z+h)-(f z+a 1*h) := by
    have := Field.div_mul_cancel (x := f (z+h)-f z) hh; dsimp [v]; grind only
  have av := congrArg cNorm hve
  rw [cNorm_mul] at av
  have numer : 2*C*(cNorm h/R)^2 = B*cNorm h*cNorm h := by dsimp [B]; ton_prove
  rw [← av, numer] at error
  have slope := (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp error
  have lt : B*cNorm h < ε := by
    have t := OrderedRing.mul_lt_mul_of_pos_right (Preorder.lt_of_lt_of_le hnear hscale) hB
    rw [Field.div_mul_cancel (show B ≠ 0 by grind only), CommSemiring.mul_comm] at t
    exact t
  exact Preorder.lt_of_le_of_lt slope lt

theorem AnalyticAt.exists_deriv {f : Complex → Complex} {z : Complex} (h : AnalyticAt f z) :
    ∃ v, HasDerivAt f v z := by
  obtain ⟨r, hr, a, ha⟩ := h
  exact ⟨a 1, HasPowerSeriesOnBall.hasDerivAt (show HasPowerSeriesOnBall f a z r from ⟨hr, ha⟩)⟩

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

/-- The function vanishes throughout some open disc about z. -/
def LocallyZeroAt (f : Complex → Complex) (z : Complex) : Prop :=
  ∃ r : Real, 0 < r ∧ ∀ w, cNorm (w-z) < r → f w = 0

/-- A cluster of distinct zeros forces all the coefficients of a power series to vanish. -/
theorem HasPowerSeriesOnBall.coeff_zero_of_accumulation {f a z r} (H : HasPowerSeriesOnBall f a z r)
    (hz : ∀ δ : Real, 0 < δ → ∃ h : Complex, h ≠ 0 ∧ cNorm h < δ ∧ f (z+h) = 0) :
    ∀ n, a n = 0 := by
  obtain ⟨R,C,hR,hC,remainder⟩ := H.remainder
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases zero : a n = 0
    · exact zero
    have ha : 0 < cNorm (a n) := by have := cNorm_nonneg (a n); have := cNorm_eq_zero_iff (a n); grind only
    let B := 2*C*(R⁻¹)^(n+1)
    have hinv := Field.IsOrdered.inv_pos_iff.mpr hR
    have hb : 0 < B := OrderedRing.mul_pos (show 0 < 2*C by grind only) (Real.pow_pos_of_pos hinv _)
    have hd : 0 < cNorm (a n)/B := by
      rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos ha (Field.IsOrdered.inv_pos_iff.mpr hb)
    obtain ⟨δ,hδ,hr,hs⟩ := common_radius (show 0 < R/2 by grind only) hd
    obtain ⟨h,hne,hh,hf⟩ := hz δ hδ
    have hp : 0 < cNorm h := by have := cNorm_nonneg h; have := cNorm_eq_zero_iff h; grind only
    have hsum : prefixSum (fun k => a k*h^k) n = 0 := by
      rw [← prefixSum_zero (A := Complex) n]
      exact prefixSum_congr fun j hj => by rw [ih j hj, Semiring.zero_mul]
    have bound := remainder h (by grind only) (n+1)
    rw [hf, prefixSum, hsum, AddCommMonoid.zero_add, show (0 : Complex)-a n*h^n = -(a n*h^n) by grind only,
      cNorm_neg, cNorm_mul, cNorm_pow] at bound
    have rhs : 2*C*(cNorm h/R)^(n+1) = B*cNorm h*(cNorm h)^n := by
      rw [Field.div_eq_mul_inv, CommSemiring.mul_pow, Semiring.pow_succ (cNorm h)]; dsimp [B]; grind only
    rw [rhs] at bound
    have b := (Field.IsOrdered.mul_le_mul_iff_of_pos_right (Real.pow_pos_of_pos hp n)).mp bound
    have strict := OrderedRing.mul_lt_mul_of_pos_right (Preorder.lt_of_lt_of_le hh hs) hb
    rw [Field.div_mul_cancel (show B ≠ 0 by grind only)] at strict
    grind only

theorem AnalyticAt.locallyZero_of_accumulation {f : Complex → Complex} {z : Complex}
    (h : AnalyticAt f z) (hz : ∀ δ : Real, 0 < δ →
      ∃ k : Complex, k ≠ 0 ∧ cNorm k < δ ∧ f (z+k) = 0) : LocallyZeroAt f z := by
  obtain ⟨r,hr,a,ha⟩ := h
  have H : HasPowerSeriesOnBall f a z r := ⟨hr,ha⟩
  have vanish := H.coeff_zero_of_accumulation hz
  refine ⟨r,hr,fun w hw => ?_⟩
  have hs := ha w hw
  have e : (fun k => a k*(w-z)^k) = fun _ : Nat => (0 : Complex) := by
    funext k; rw [vanish, Semiring.zero_mul]
  rw [e] at hs
  exact hs.unique hasSum_zero

theorem AnalyticAt.isolated_or_locallyZero {f : Complex → Complex} {z : Complex}
    (h : AnalyticAt f z) : LocallyZeroAt f z ∨
      ∃ r : Real, 0 < r ∧ ∀ w, w ≠ z → cNorm (w-z) < r → f w ≠ 0 := by
  apply Classical.or_iff_not_imp_right.mpr
  intro hn
  apply h.locallyZero_of_accumulation
  intro δ hd
  apply Classical.byContradiction
  intro no
  apply hn
  refine ⟨δ, hd, fun w hw hnear hf => no ⟨w-z, ?_, hnear, ?_⟩⟩
  · intro eq; apply hw; grind only
  · rwa [show z+(w-z)=w by grind only]

end RH.GRH


namespace RH.GRH
open Complex Lean.Grind Std

@[ton_fold] theorem Complex.cNorm_ofReal (x : Real) : cNorm (ofReal x) = Real.abs x := by
  by_cases h : x < 0
  · rw [Real.abs_of_neg h, show ofReal x = -(ofReal (-x)) by ton_prove, cNorm_neg,
      cNorm_ofReal_nonneg (by grind only)]
  · have hx : 0 ≤ x := by grind only
    rw [cNorm_ofReal_nonneg hx, Real.abs_of_nonneg hx]

theorem LocallyZeroAt.value {f : Complex → Complex} {z : Complex} (h : LocallyZeroAt f z) :
    f z = 0 := by
  obtain ⟨r,hr,hf⟩ := h
  exact hf z (by rw [show z-z=0 by grind only,cNorm_zero]; exact hr)

/-- For an analytic germ, local vanishing is constant throughout a neighborhood. -/
theorem AnalyticAt.localVanishing {f : Complex → Complex} {z : Complex} (h : AnalyticAt f z) :
    ∃ r : Real, 0 < r ∧ ∀ w, cNorm (w-z) < r → (LocallyZeroAt f w ↔ LocallyZeroAt f z) := by
  by_cases zero : LocallyZeroAt f z
  · obtain ⟨r,hr,hf⟩ := zero
    refine ⟨r/2,by grind only,fun w hw => ⟨fun _ => ⟨r,hr,hf⟩,fun _ => ?_⟩⟩
    refine ⟨r/2,by grind only,fun u hu => hf u ?_⟩
    have ht := cNorm_add_le (u-w) (w-z)
    rw [show (u-w)+(w-z)=u-z by grind only] at ht
    grind only
  · rcases h.isolated_or_locallyZero with hz | ⟨r,hr,isolated⟩
    · exact False.elim (zero hz)
    · refine ⟨r,hr,fun w hw => ⟨fun hv => ?_,fun hv => False.elim (zero hv)⟩⟩
      by_cases eq : w = z
      · exact eq ▸ hv
      · exact False.elim (isolated w eq hw hv.value)

/-- Vanishing near one endpoint propagates along a segment of analytic points. -/
theorem identity_on_segment {f : Complex → Complex} {z w : Complex}
    (ha : ∀ t : Real, 0 ≤ t → t ≤ 1 → AnalyticAt f (z + ofReal t*(w-z)))
    (hz : LocallyZeroAt f z) : LocallyZeroAt f w := by
  classical
  let p := fun t : Real => z+ofReal t*(w-z)
  have p0 : p 0 = z := by dsimp [p]; ton_prove
  have p1 : p 1 = w := by dsimp [p]; ton_prove
  have dist (t u : Real) : cNorm (p t-p u) = Real.abs (t-u)*cNorm (w-z) := by
    rw [show p t-p u=ofReal (t-u)*(w-z) by dsimp [p]; ton_prove, cNorm_mul, cNorm_ofReal]
  by_cases hw : LocallyZeroAt f w
  · exact hw
  let sign := fun t : Real => if LocallyZeroAt f (p t) then (1 : Real) else -1
  have hc (c : Real) (hc : 0 ≤ c) (hc' : c ≤ 1) (ε : Real) (he : 0 < ε) :
      ∃ δ : Real, 0 < δ ∧ ∀ t : Real, 0 ≤ t → t ≤ 1 → Real.abs (t-c) < δ →
        Real.abs (sign t-sign c) < ε := by
    obtain ⟨r,hr,agree⟩ := (ha c hc hc').localVanishing
    have hb := cNorm_nonneg (w-z)
    obtain ⟨hd,hm⟩ := scale_tolerance_choice hb hr
    refine ⟨r/(cNorm (w-z)+1),hd,fun t _ _ hnear => ?_⟩
    have bound := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt hnear) hb
    have eq := agree (p t) (by rw [dist]; exact Preorder.lt_of_le_of_lt bound hm)
    have same : sign t=sign c := by dsimp [sign]; rw [eq]
    rw [same, show sign c-sign c=0 by grind only, Real.abs_of_nonneg (by grind only)]
    exact he
  have left : 0 ≤ sign 0 := by dsimp [sign]; rw [p0, ite_eq_left hz]; grind only
  have right : sign 1 ≤ 0 := by dsimp [sign]; rw [p1, ite_eq_right hw]; grind only
  obtain ⟨c,_,_,eq⟩ := Real.exists_zero_of_sign_change (by grind only) left right hc
  dsimp [sign] at eq
  split at eq <;> grind only

/-- Identity principle on an open right half-plane. -/
theorem identity_on_halfPlane {f : Complex → Complex} {a : Real} {z : Complex}
    (h : AnalyticOn f (fun w => a < w.re)) (hz : a < z.re) (hzero : LocallyZeroAt f z) :
    ∀ w : Complex, a < w.re → f w = 0 := by
  intro w hw
  apply LocallyZeroAt.value
  apply identity_on_segment (z := z) (w := w) _ hzero
  intro t ht ht'
  apply h
  simp only [add_re, mul_re, ofReal_re, ofReal_im]
  change a < z.re+(t*(w.re + -z.re)-0*_)
  by_cases zero : t = 0
  · rw [zero]; grind only
  have hpos := OrderedRing.mul_pos (show 0 < t by grind only) (show 0 < w.re-a by grind only)
  have h₀ := OrderedRing.mul_nonneg (show 0 ≤ 1-t by grind only) (show 0 ≤ z.re-a by grind only)
  grind only

/-- Identity principle on an open Euclidean disc. -/
theorem identity_on_disc {f : Complex → Complex} {c z : Complex} {r : Real}
    (h : AnalyticOn f (fun w => cNorm (w-c) < r)) (hz : cNorm (z-c) < r)
    (hzero : LocallyZeroAt f z) : ∀ w : Complex, cNorm (w-c) < r → f w = 0 := by
  intro w hw
  apply LocallyZeroAt.value
  apply identity_on_segment (z := z) (w := w) _ hzero
  intro t ht ht'
  apply h
  have e : z + ofReal t*(w-z)-c = ofReal (1-t)*(z-c)+ofReal t*(w-c) := by ton_prove
  rw [e]
  have ht₁ : 0 ≤ 1-t := by grind only
  have tri := cNorm_add_le (ofReal (1-t)*(z-c)) (ofReal t*(w-c))
  rw [cNorm_mul, cNorm_mul, cNorm_ofReal_nonneg ht₁,cNorm_ofReal_nonneg ht] at tri
  apply Preorder.lt_of_le_of_lt tri
  by_cases e : t=0
  · subst t; grind only
  have p := OrderedRing.mul_pos (show 0<t by grind only) (show 0 < r-cNorm (w-c) by grind only)
  have q := OrderedRing.mul_nonneg ht₁ (show 0 ≤ r-cNorm (z-c) by grind only)
  grind only

end RH.GRH

namespace RH.GRH

open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

/-- Dropping the first m terms subtracts their finite sum from an unconditional sum. -/
theorem HasSum.drop {f : Nat → Complex} {s : Complex} (hs : HasSum f s) (m : Nat) :
    HasSum (fun j => f (m+j)) (s-sumOver f (List.range m)) := by
  intro ε he
  obtain ⟨K,hK⟩ := hs ε he
  refine ⟨K.map (fun k => k-m), fun J hJ contains => ?_⟩
  let L := (List.range m) ++ J.map (m+·)
  have hm : (J.map (m+·)).Nodup := List.Pairwise.map _ (fun _ _ h eq => h (Nat.add_left_cancel eq)) hJ
  have distinct : L.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range, hm, fun i hi j hj eq => ?_⟩
    obtain ⟨k,_,hk⟩ := List.mem_map.mp hj
    have hlt := List.mem_range.mp hi
    omega
  have covers : K ⊆ L := by
    intro k hk
    apply List.mem_append.mpr
    by_cases lt : k < m
    · exact .inl (List.mem_range.mpr lt)
    · exact .inr (List.mem_map.mpr ⟨k-m,contains (List.mem_map.mpr ⟨k,hk,rfl⟩), by omega⟩)
  have bound := hK L distinct covers
  have repr : sumOver f L = sumOver f (List.range m) + sumOver (fun k => f (m+k)) J := by
    exact (listSum_append f _ _).trans (congrArg (fun t => sumOver f (List.range m)+t) (listSum_map ..))
  rw [repr, show sumOver f (List.range m) + sumOver (fun k => f (m+k)) J - s =
    sumOver (fun k => f (m+k)) J - (s-sumOver f (List.range m)) by grind only] at bound
  exact bound

theorem AnalyticAt.continuousAt {f : Complex → Complex} {z : Complex} (h : AnalyticAt f z) :
    ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧ ∀ w : Complex,
      cNorm (w-z) < δ → cNorm (f w-f z) < ε := by
  obtain ⟨r,hr,a,repr⟩ := h
  have H : HasPowerSeriesOnBall f a z r := ⟨hr,repr⟩
  obtain ⟨R,C,hR,hC,bound⟩ := H.remainder
  intro ε he
  let B := 2*C/R
  have hB : 0<B := by dsimp [B]; ton_prove
  have hδ : 0<ε/B := by ton_prove
  obtain ⟨δ,hd,hm,hs⟩ := common_radius (show 0<R/2 by grind only) hδ
  refine ⟨δ,hd,fun w hw => ?_⟩
  have ht := bound (w-z) (by grind only) 1
  rw [show z+(w-z)=w by grind only, show prefixSum (fun k => a k*(w-z)^k) 1=a 0 by
    change 0+a 0*(w-z)^0=a 0; grind only, ← H.center] at ht
  have scale := OrderedRing.mul_lt_mul_of_pos_right (Preorder.lt_of_lt_of_le hw hs) hB
  rw [Field.div_mul_cancel (show B≠0 by grind only)] at scale
  have numer : 2*C*(cNorm (w-z)/R)^1 = cNorm (w-z)*B := by dsimp [B]; grind only [Field.div_eq_mul_inv]
  rw [numer] at ht
  exact Preorder.lt_of_le_of_lt ht scale

/-- Two factorizations by analytic units give the same multiplicity. -/
theorem HasAnalyticOrderAt.unique {f : Complex → Complex} {z : Complex} {m n : Nat}
    (hm : HasAnalyticOrderAt f z m) (hn : HasAnalyticOrderAt f z n) : m=n := by
  have compare {j k : Nat} (h₁ : HasAnalyticOrderAt f z j) (h₂ : HasAnalyticOrderAt f z k)
      (lt : j < k) : False := by
    obtain ⟨u,hu,huz,r,hr,hf⟩ := h₁
    obtain ⟨v,hv,_,s,hs,hg⟩ := h₂
    have A := cNorm_nonneg (u z)
    have B := cNorm_nonneg (v z)
    have apos : 0 < cNorm (u z) := by have := cNorm_eq_zero_iff (u z); grind only
    obtain ⟨δu,du,nearU⟩ := hu.continuousAt (cNorm (u z)/2) (by grind only)
    obtain ⟨δv,dv,nearV⟩ := hv.continuousAt 1 (by grind only)
    let η := (cNorm (u z)/2)/(cNorm (v z)+1+1)
    have ⟨dη,hη⟩ : 0<η ∧ η*(cNorm (v z)+1)<cNorm (u z)/2 := scale_tolerance_choice (show 0 ≤ cNorm (v z)+1 by grind only)
      (show 0 < cNorm (u z)/2 by grind only)
    obtain ⟨r₁,h₁,hr₁,hs₁⟩ := common_radius hr hs
    obtain ⟨r₂,h₂,hu₂,hv₂⟩ := common_radius du dv
    obtain ⟨r₃,h₃,h₁₃,h₂₃⟩ := common_radius h₁ h₂
    obtain ⟨r₄,h₄,h₃₄,hη₄⟩ := common_radius h₃ dη
    obtain ⟨d,hd,h₄d,h1d⟩ := common_radius h₄ (show (0 : Real)<1 by grind only)
    let x := d/2
    have hx : 0<x := by dsimp [x]; grind only
    let w := z+ofReal x
    have wx : w-z = ofReal x := by dsimp [w]; grind only
    have dist : cNorm (w-z)=x := by rw [wx, cNorm_ofReal_nonneg (Preorder.le_of_lt hx)]
    have uv := (hf w (by rw [dist]; dsimp [x]; grind only)).symm.trans (hg w (by rw [dist]; dsimp [x]; grind only))
    have eq := congrArg cNorm uv
    simp only [cNorm_mul, cNorm_pow, dist] at eq
    have uNear := nearU w (by rw [dist]; dsimp [x]; grind only)
    have vNear := nearV w (by rw [dist]; dsimp [x]; grind only)
    have ut := cNorm_add_le (-(u w-u z)) (u w)
    rw [show -(u w-u z)+u w=u z by grind only, cNorm_neg] at ut
    have vt := cNorm_add_le (v w-v z) (v z)
    rw [show (v w-v z)+v z=v w by grind only] at vt
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k by omega)
    have hk : k=j+(l+1) := by omega
    rw [hk, Semiring.pow_add, Semiring.mul_assoc] at eq
    have hp := Real.pow_pos_of_pos hx j
    have cancel := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp (show x^j*cNorm (u w) ≤ x^j*(x^(l+1)*cNorm (v w)) by rw [eq]; grind only)
    have small (n : Nat) : x^n ≤ 1 := by
      induction n with
      | zero => rw [Semiring.pow_zero]; grind only
      | succ n ih =>
        rw [Semiring.pow_succ]
        have t := OrderedRing.mul_le_mul_of_nonneg_right ih (Preorder.le_of_lt hx)
        dsimp [x] at *; grind only
    have hx1 : x^(l+1) ≤ x := by
      rw [Semiring.pow_succ]
      have := OrderedRing.mul_le_mul_of_nonneg_right (small l) (Preorder.le_of_lt hx); grind only
    have e₁ := OrderedRing.mul_le_mul_of_nonneg_right hx1 (cNorm_nonneg (v w))
    have e₂ := OrderedRing.mul_le_mul_of_nonneg_left (show cNorm (v w) ≤ cNorm (v z)+1 by grind only) (Preorder.le_of_lt hx)
    have e₃ := OrderedRing.mul_le_mul_of_nonneg_right (show x≤η by dsimp [x]; grind only) (show 0≤cNorm (v z)+1 by grind only)
    grind only
  by_cases eq : m=n
  · exact eq
  by_cases hlt : m<n
  · exact False.elim (compare hm hn hlt)
  · exact False.elim (compare hn hm (by omega))

theorem HasAnalyticOrderAt.order_eq {f : Complex → Complex} {z : Complex} {n : Nat}
    (h : HasAnalyticOrderAt f z n) : analyticOrderNatAt f z = n := by
  have hx : ∃ k, HasAnalyticOrderAt f z k := ⟨n,h⟩
  rw [analyticOrderNatAt, dite_eq_left hx]
  exact hx.choose_spec.unique h

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis Kernel.Algebra

@[ton_fold] law Complex.ofReal_add (x y : Real) : ofReal (x+y) = ofReal x + ofReal y
@[ton_fold] law Complex.ofReal_mul (x y : Real) : ofReal (x*y) = ofReal x * ofReal y
@[ton_fold] law Complex.ofReal_sub (x y : Real) : ofReal (x-y) = ofReal x - ofReal y

theorem Complex.ofReal_pow (x : Real) (k : Nat) : ofReal (x^k) = (ofReal x)^k := by
  induction k with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero]; rfl
  | succ k ih => rw [Semiring.pow_succ, Semiring.pow_succ, ofReal_mul, ih]

private theorem Real.ofSeq_pow (a : CauchySeq) (k : Nat) :
    (Real.ofSeq a)^k = Real.ofSeq ⟨fun i => ratPow (a.val i) k, Real.expPow_cauchy a.property k⟩ := by
  induction k with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ k ih => rw [Semiring.pow_succ, ih]; rfl

private theorem axis_partial (a : CauchySeq) (k : Nat) :
    prefixSum (Complex.expTerm (ofReal (Real.ofSeq a))) k =
    ofReal (Real.ofSeq ⟨fun i => sumFirst (Real.expTerm (a.val i)) k, Real.expPartial_cauchy a k⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixSum, ih, Complex.expTerm, ← ofReal_pow, ← ofReal_mul, ← ofReal_add, Real.ofSeq_pow]
    apply congrArg ofReal
    apply Real.ofSeq_congr
    intro i
    change sumFirst (Real.expTerm (a.val i)) k + (fact k : Rat)⁻¹ * ratPow (a.val i) k =
      sumFirst (Real.expTerm (a.val i)) k + ratPow (a.val i) k / (fact k : Rat)
    rw [Rat.div_def, Rat.mul_comm]

private theorem Real.ofSeq_le_of_eventually {a b : CauchySeq} {N : Nat}
    (h : ∀ n ≥ N, a.val n ≤ b.val n) : Real.ofSeq a ≤ Real.ofSeq b := by
  rintro ⟨d, hd, K, hK⟩
  have h₁ := h (N+K) (by omega)
  have h₂ := hK (N+K) (by omega)
  grind only

/-- The complex Taylor sum agrees with the diagonal rational exponential on the real axis. -/
theorem Complex.expSeriesSum_ofReal (x : Real) : expSeriesSum (ofReal x) = ofReal (Real.exp x) := by
  induction x using Quotient.inductionOn with | _ a =>
  apply (expSeriesSum_hasSum (ofReal (Real.ofSeq a))).seqLimit.unique
  intro ε he
  obtain ⟨q, hq, hqε⟩ := Real.exists_rat_between he
  have hqp : 0 < q := (Real.ofRat_lt_ofRat 0 q).mp hq
  obtain ⟨M, hM, hb⟩ := isCauchy_bounded a.property
  obtain ⟨L, hL⟩ := Real.exp_uniform_tail (Rat.le_of_lt hM) (show 0 < q/2 by grind only)
  refine ⟨L+1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ j =>
    have htail (i : Nat) (hi : L ≤ i) :
        -q ≤ expSeries (a.val i) j - expSeries (a.val i) i ∧
        expSeries (a.val i) j - expSeries (a.val i) i ≤ q := by
      have h₁ := (ratAbs_le_iff _ _).mp (hL _ (hb i) j (by omega))
      have h₂ := (ratAbs_le_iff _ _).mp (hL _ (hb i) i hi)
      grind only
    let d := Real.ofSeq ⟨fun i => sumFirst (Real.expTerm (a.val i)) (j+1), Real.expPartial_cauchy a (j+1)⟩ -
      Real.exp (Real.ofSeq a)
    have upper : d ≤ Real.ofRat q := Real.ofSeq_le_of_eventually (N := L) (fun i hi => by
      change expSeries (a.val i) j + -expSeries (a.val i) i ≤ q
      rw [← Rat.sub_eq_add_neg]; exact (htail i hi).2)
    have lower : -Real.ofRat q ≤ d := Real.ofSeq_le_of_eventually (N := L) (fun i hi => by
      change -q ≤ expSeries (a.val i) j + -expSeries (a.val i) i
      rw [← Rat.sub_eq_add_neg]; exact (htail i hi).1)
    change cNorm (sumOver _ (List.range (j+1)) - ofReal (Real.exp (Real.ofSeq a))) < ε
    rw [Complex.Taylor.range_eq_sumN, axis_partial, ← ofReal_sub]
    change cNorm (ofReal d) < ε
    by_cases hd : 0 ≤ d
    · rw [cNorm_ofReal_nonneg hd]
      grind only
    · have hn : ofReal d = -ofReal (-d) := by ton_prove
      rw [hn, cNorm_neg, cNorm_ofReal_nonneg (by grind only)]
      grind only

/-- The Taylor and Cartesian definitions of the complex exponential coincide. -/
theorem Complex.expSeriesSum_eq_exp (z : Complex) : expSeriesSum z = exp z := by
  have hz : z = ofReal z.re + ⟨0, z.im⟩ := by ton_prove
  rw [hz, expSeriesSum_add, expSeriesSum_ofReal, ← hz]
  ext <;> simp only [Complex.exp, Real.cos, Real.sin, mul_re, mul_im, ofReal_re, ofReal_im] <;> grind only

/-- The exponential has a quadratic first-order Taylor remainder throughout the unit disk. -/
theorem Complex.exp_sub_linear_le_sq {z : Complex} (hz : cNorm z ≤ 1) :
    cNorm (exp z - (1+z)) ≤ (cNorm z)^2 := by
  have h := Real.tail_bound hz (m := 2) (by decide)
  have c0 : Real.ofRat ((fact 0 : Rat)⁻¹) = 1 := congrArg Real.ofRat (by decide +kernel)
  have c1 : Real.ofRat ((fact 1 : Rat)⁻¹) = 1 := congrArg Real.ofRat (by decide +kernel)
  have c2 : Real.ofRat ((fact 2 : Rat)⁻¹) * 2 = 1 :=
    congrArg Real.ofRat (show (fact 2 : Rat)⁻¹*2 = 1 by decide +kernel)
  have s : Real.subtotal z 2 = 1+z := by
    simp only [Real.subtotal, prefixSum, Complex.expTerm, Semiring.pow_zero, Semiring.pow_succ, c0, c1]
    change 0 + 1 * 1 + 1 * (1 * z) = 1 + z
    grind only
  rw [expSeriesSum_eq_exp, s, Real.coeffNorm] at h
  rwa [← Semiring.mul_assoc, CommSemiring.mul_comm (2 : Real), c2, Semiring.one_mul] at h

end RH.GRH


namespace RH.GRH
open Complex Lean.Grind Kernel.Analysis

theorem analyticAt_exp (z : Complex) : AnalyticAt Complex.exp z := by
  rw [← funext Complex.expSeriesSum_eq_exp]
  exact analyticAt_expSeriesSum z

/-- At every complex argument the exponential is its own derivative. -/
theorem hasDerivAt_exp (z : Complex) : HasDerivAt Complex.exp (exp z) z := by
  rw [← funext Complex.expSeriesSum_eq_exp]
  let a := fun k : Nat => expSeriesSum z * ofReal (Real.ofRat ((fact k : Rat)⁻¹))
  have H : HasPowerSeriesOnBall expSeriesSum a z 1 := ⟨by grind only, fun w _ => expSeriesSum_taylor z w⟩
  have c1 : Real.ofRat ((fact 1 : Rat)⁻¹) = 1 := congrArg Real.ofRat (by decide +kernel)
  have h1 : a 1 = expSeriesSum z := by dsimp only [a]; rw [c1]; exact Semiring.mul_one _
  exact h1 ▸ H.hasDerivAt

end RH.GRH

namespace RH.GRH.Real
open Lean.Grind Std Kernel.Analysis Kernel.Algebra

/-- Each nonnegative Taylor monomial bounds an exponential from below. -/
theorem pow_le_exp_mul_fact {x : Real} (hx : 0 < x) (k : Nat) :
    x^k ≤ exp x * (fact k : Real) := by
  induction x using Quotient.inductionOn with | _ a =>
  obtain ⟨d, hd, A, hA⟩ := (ofRat_lt_ofSeq 0 a).mp hx
  change (ofSeq a)^k ≤ exp (ofSeq a) * (fact k : Real)
  rw [ofSeq_pow]
  apply ofSeq_le_of_eventually (N := A+k)
  intro n hn
  have hq : 0 ≤ a.val n := by have := hA n (by omega); grind only
  have hterm : expTerm (a.val n) k ≤ expSeries (a.val n) n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    simp only [expSeries]
    change expTerm (a.val (k+j)) k ≤ sumFirst (expTerm (a.val (k+j))) (k+j+1)
    rw [show k+j+1 = (k+1)+j by omega, sumFirst_add, sumFirst]
    have h₁ : 0 ≤ sumFirst (expTerm (a.val (k+j))) k := sumFirst_nonneg (fun i _ => expTerm_nonneg hq i)
    have h₂ : 0 ≤ sumFirst (fun i => expTerm (a.val (k+j)) (k+1+i)) j :=
      sumFirst_nonneg (fun i _ => expTerm_nonneg hq _)
    grind only
  have hf : 0 < (fact k : Rat) := Rat.natCast_pos.mpr (fact_pos k)
  have h := OrderedRing.mul_le_mul_of_nonneg_right hterm (Rat.le_of_lt hf)
  rw [expTerm, Field.div_mul_cancel (show (fact k : Rat) ≠ 0 by grind only)] at h
  exact h

/-- A polynomial times a decaying exponential tends to zero on the positive real axis. -/
theorem pow_mul_exp_neg_eventually_lt {c ε : Real} (hc : 0 < c) (hε : 0 < ε) (k : Nat) :
    ∃ R : Real, 0 < R ∧ ∀ t : Real, R ≤ t → t^k * exp (-(c*t)) < ε := by
  let f := (fact (k+1) : Real)
  let p := c^(k+1)
  have hf : 0 < f := (ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (fact_pos _))
  have hp : 0 < p := pow_pos_of_pos hc _
  have hpe := OrderedRing.mul_pos hp hε
  let R := f/(p*ε)+1
  have hfdiv : 0 < f/(p*ε) := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos hf (Field.IsOrdered.inv_pos_iff.mpr hpe)
  refine ⟨R, by dsimp [R]; grind only, fun t ht => ?_⟩
  have htpos : 0 < t := by dsimp [R] at ht; grind only
  have hf_lt : f < p*ε*t := by
    have h := (Field.IsOrdered.mul_lt_mul_iff_of_pos_right hpe).mpr
      (show f/(p*ε) < t by dsimp [R] at ht; grind only)
    rwa [Field.div_mul_cancel (show p*ε ≠ 0 by grind only), CommSemiring.mul_comm t] at h
  have bound := pow_le_exp_mul_fact (OrderedRing.mul_pos hc htpos) (k+1)
  rw [CommSemiring.mul_pow, Semiring.pow_succ t] at bound
  change p*(t^k*t) ≤ exp (c*t)*f at bound
  have scaled := OrderedRing.mul_lt_mul_of_pos_left hf_lt (exp_pos (c*t))
  have mid : p*t*(t^k) < p*t*(ε*exp (c*t)) := by
    apply Preorder.lt_of_le_of_lt _ (show exp (c*t)*f < p*t*(ε*exp (c*t)) by
      rw [show p*t*(ε*exp (c*t)) = exp (c*t)*(p*ε*t) by grind only]; exact scaled)
    rw [show p*t*(t^k) = p*(t^k*t) by grind only]; exact bound
  have htbound := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left (OrderedRing.mul_pos hp htpos)).mp mid
  rw [exp_neg]
  apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (exp_pos (c*t))).mp
  rwa [Semiring.mul_assoc, Field.inv_mul_cancel (show exp (c*t) ≠ 0 by have := exp_pos (c*t); grind only),
    Semiring.mul_one]

end RH.GRH.Real

namespace RH.GRH.Complex
open Lean.Grind Std

theorem pow_mul_exp_neg_eventually_lt {s : Complex} (hs : 0 < s.re) {ε : Real}
    (hε : 0 < ε) (k : Nat) :
    ∃ R : Real, 0 < R ∧ ∀ t : Real, R ≤ t → cNorm ((ofReal t)^k * exp (-(s*ofReal t))) < ε := by
  obtain ⟨R, hR, h⟩ := Real.pow_mul_exp_neg_eventually_lt hs hε k
  refine ⟨R, hR, fun t ht => ?_⟩
  rw [cNorm_mul, cNorm_pow, cNorm_ofReal_nonneg (show 0 ≤ t by grind only), cNorm_exp]
  rw [show (-(s*ofReal t)).re = -(s.re*t) by ton_prove]
  exact h t ht

end RH.GRH.Complex

namespace RH.GRH
open Lean.Grind Std Complex

/-- A compactly uniform primitive with a vanishing upper boundary evaluates the improper integral. -/
theorem ftc_Ioi_of_decay {F f : Real → Complex}
    (derivative : ∀ a b : Real, 0 ≤ a → a ≤ b → HasUniformDerivOn F f a b)
    (decay : ∀ ε : Real, 0 < ε → ∃ R : Real, 0 < R ∧ ∀ t ≥ R, cNorm (F t) < ε) :
    HasIntegralIoi f (-F 0) := by
  constructor
  · intro a b ha hab
    exact ⟨_, ftc_of_uniform_deriv hab (derivative a b (by grind only) hab)⟩
  · intro ε he
    have hhalf : 0 < ε/2 := by grind only
    obtain ⟨D, hD, hlin⟩ := derivative 0 1 (by grind only) (by grind only) 1 (by grind only)
    obtain ⟨R, hR, htail⟩ := decay _ hhalf
    let C := cNorm (f 0)+1
    have hC : 0 ≤ C := by dsimp [C]; have := cNorm_nonneg (f 0); grind only
    obtain ⟨hη, hscale⟩ := scale_tolerance_choice hC hhalf
    obtain ⟨d, hd, hdD, hd1⟩ := common_radius (show 0 < D/2 by grind only) (show (0 : Real) < 1 by grind only)
    obtain ⟨r, hr, hrd, hηr⟩ := common_radius hd hη
    refine ⟨r, R+r, hr, by grind only, fun a b ha har hRb I hI => ?_⟩
    have hab : a ≤ b := by grind only
    rw [hI.unique (ftc_of_uniform_deriv hab (derivative a b (by grind only) hab))]
    have ha0 : 0 ≤ a := by grind only
    have ha1 : a ≤ 1 := by grind only
    have hlin' := hlin 0 a (by grind only) (by grind only) ha0 ha1
    rw [show a-0 = a by grind only, Real.abs_of_nonneg ha0, Semiring.one_mul] at hlin'
    have hstep := hlin' (by grind only)
    have htri := cNorm_add_le (F a - F 0 - ofReal a*f 0) (ofReal a*f 0)
    rw [show F a-F 0-ofReal a*f 0+ofReal a*f 0=F a-F 0 by grind only,
      cNorm_mul, cNorm_ofReal_nonneg ha0] at htri
    have hs := OrderedRing.mul_le_mul_of_nonneg_right (show a ≤ (ε/2)/(C+1) by grind only) hC
    have small : cNorm (F a-F 0) < ε/2 := by
      have h : cNorm (F a-F 0) ≤ a*C := by dsimp [C]; grind only
      grind only
    have ht := htail b (by grind only)
    have residual := cNorm_add_le (F b) (-(F a-F 0))
    rw [show F b+ -(F a-F 0) = F b-F a- -F 0 by grind only, cNorm_neg] at residual
    grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex

private law norm_laplace_exp_le_one {s : Complex} (hs : 0 < s.re) {x : Real} (hx : 0 ≤ x) :
    cNorm (exp (-(s*ofReal x))) ≤ 1

theorem uniformDerivOn_exp_neg_mul {s : Complex} (hs : 0 < s.re) {a b : Real} (ha : 0 ≤ a) :
    HasUniformDerivOn (fun t => exp (-(s*ofReal t))) (fun t => -s*exp (-(s*ofReal t))) a b := by
  intro η hη
  let S := cNorm s
  have hS : 0 ≤ S := cNorm_nonneg s
  have hS2 : 0 ≤ S*S := OrderedRing.mul_nonneg hS hS
  obtain ⟨hd1, h1⟩ := scale_tolerance_choice hS (show (0 : Real) < 1 by grind only)
  obtain ⟨hd2, h2⟩ := scale_tolerance_choice hS2 hη
  obtain ⟨δ, hd, hd1', hd2'⟩ := common_radius hd1 hd2
  refine ⟨δ, hd, fun x y hx _ _ _ hdist => ?_⟩
  let d := y-x
  let r := Real.abs d
  let v := -(s*ofReal d)
  let e := exp (-(s*ofReal x))
  have hr : 0 ≤ r := Real.abs_nonneg d
  have normV : cNorm v = S*r := by dsimp [v,S,r]; rw [cNorm_neg, cNorm_mul, cNorm_ofReal]
  have small : cNorm v ≤ 1 := by
    rw [normV]
    have := OrderedRing.mul_le_mul_of_nonneg_right (show r ≤ 1/(S+1) by change Real.abs (y-x) ≤ _; grind only) hS
    grind only
  have remainder := exp_sub_linear_le_sq small
  have ne : cNorm e ≤ 1 := norm_laplace_exp_le_one hs (show 0 ≤ x by grind only)
  have split : exp (-(s*ofReal y)) = e*exp v := by
    rw [← exp_add, show -(s*ofReal x)+v = -(s*ofReal y) by dsimp [v,d]; rw [ofReal_sub]; grind only]
  change cNorm (exp (-(s*ofReal y))-e-ofReal d*(-s*e)) ≤ η*r
  rw [split, show e*exp v-e-ofReal d*(-s*e)=e*(exp v-(1+v)) by dsimp [v]; grind only, cNorm_mul]
  have contraction := OrderedRing.mul_le_mul_of_nonneg_right ne (cNorm_nonneg (exp v-(1+v)))
  rw [Semiring.one_mul] at contraction
  have hslope : S*S*r ≤ η := by
    have := OrderedRing.mul_le_mul_of_nonneg_right (show r ≤ η/(S*S+1) by change Real.abs (y-x) ≤ _; grind only) hS2
    grind only
  have hrr := OrderedRing.mul_le_mul_of_nonneg_right hslope hr
  rw [normV, show (S*r)^2 = (S*S*r)*r by grind only] at remainder
  exact IsPreorder.le_trans _ _ _ contraction (IsPreorder.le_trans _ _ _ remainder hrr)

/-- Multiplication by the real coordinate preserves compact uniform differentiability
    when the derivative is bounded on the interval. -/
theorem HasUniformDerivOn.mul_coord {F f : Real → Complex} {a b B : Real}
    (hF : HasUniformDerivOn F f a b) (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (hbound : ∀ x, a ≤ x → x ≤ b → cNorm (f x) ≤ B) :
    HasUniformDerivOn (fun t => ofReal t*F t) (fun t => F t+ofReal t*f t) a b := by
  intro η hη
  have half : 0 < η/2 := by grind only
  obtain ⟨he, heb⟩ := scale_tolerance_choice hb half
  obtain ⟨D, hD, hdiff⟩ := hF _ he
  obtain ⟨hδ, hBδ⟩ := scale_tolerance_choice hB half
  obtain ⟨δ, hd, hδD, hδB⟩ := common_radius hD hδ
  refine ⟨δ, hd, fun x y hax hxb hay hyb hdist => ?_⟩
  let d := y-x
  let r := Real.abs d
  let w := F y-F x-ofReal d*f x
  have hd' : r < D := by change Real.abs (y-x) < D; grind only
  have hr : 0 ≤ r := Real.abs_nonneg d
  have hw : cNorm w ≤ ((η/2)/(b+1))*r := hdiff x y hax hxb hay hyb hd'
  have nwy : cNorm (ofReal y*w) ≤ (η/2)*r := by
    rw [cNorm_mul, cNorm_ofReal_nonneg (show 0 ≤ y by grind only)]
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hyb (cNorm_nonneg w)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hw hb
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (show (η/2)/(b+1)*b ≤ η/2 by grind only) hr
    rw [show b*((η/2)/(b+1)*r) = ((η/2)/(b+1)*b)*r by grind only] at h₂
    grind only
  have nwf : cNorm (ofReal d*(ofReal d*f x)) ≤ (η/2)*r := by
    rw [cNorm_mul, cNorm_mul, cNorm_ofReal]
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (hbound x hax hxb) hr
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show r ≤ (η/2)/(B+1) by change Real.abs (y-x) ≤ _; grind only) hB
    have h₃ : r*cNorm (f x) ≤ η/2 := by grind only
    have h₄ := OrderedRing.mul_le_mul_of_nonneg_left h₃ hr
    change r*(r*cNorm (f x)) ≤ (η/2)*r
    rwa [CommSemiring.mul_comm r (η/2)] at h₄
  have tri := cNorm_add_le (ofReal y*w) (ofReal d*(ofReal d*f x))
  change cNorm (ofReal y*F y-ofReal x*F x-ofReal d*(F x+ofReal x*f x)) ≤ η*r
  rw [show ofReal y*F y-ofReal x*F x-ofReal d*(F x+ofReal x*f x)=
    ofReal y*w + ofReal d*(ofReal d*f x) by dsimp [w,d]; rw [ofReal_sub]; grind only]
  grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

/-- Uniform first-order control of all Laplace monomials on a compact positive interval. -/
theorem bounded_uniformDerivOn_laplace_pow {s : Complex} (hs : 0 < s.re) (a b : Real)
    (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
  let P (n : Nat) (t : Real) := (ofReal t)^n * exp (-(s*ofReal t))
  let V (n : Nat) (t : Real) := (n : Complex)*P (n-1) t - s*P n t
  (∃ B : Real, 0 ≤ B ∧ ∀ t, a ≤ t → t ≤ b → cNorm (P n t) ≤ B ∧ cNorm (V n t) ≤ B) ∧
  HasUniformDerivOn (P n) (V n) a b := by
  let P (n : Nat) (t : Real) := (ofReal t)^n * exp (-(s*ofReal t))
  let V (n : Nat) (t : Real) := (n : Complex)*P (n-1) t - s*P n t
  have pzero (t : Real) : P 0 t = exp (-(s*ofReal t)) := by dsimp [P]; rw [Semiring.pow_zero, Semiring.one_mul]
  have vzero (t : Real) : V 0 t = -s*exp (-(s*ofReal t)) := by dsimp [V]; rw [pzero]; grind only
  have psucc (n : Nat) (t : Real) : P (n+1) t = ofReal t*P n t := by
    dsimp [P]; rw [Semiring.pow_succ]; grind only
  have vsucc (n : Nat) (t : Real) : V (n+1) t = P n t + ofReal t*V n t := by
    cases n with
    | zero =>
      dsimp [V]; simp only [psucc, Semiring.natCast_zero, Semiring.natCast_succ]
      grind only
    | succ n =>
      dsimp [V]; simp only [psucc, Semiring.natCast_succ]
      grind only
  change (∃ B : Real, 0 ≤ B ∧ ∀ t, a ≤ t → t ≤ b → cNorm (P n t) ≤ B ∧ cNorm (V n t) ≤ B) ∧
      HasUniformDerivOn (P n) (V n) a b
  induction n with
  | zero =>
    constructor
    · refine ⟨cNorm s+1, by have := cNorm_nonneg s; grind only, fun t ht _ => ?_⟩
      rw [pzero, vzero, cNorm_mul, cNorm_neg]
      have h := norm_laplace_exp_le_one hs (show 0 ≤ t by grind only)
      have hs0 := cNorm_nonneg s
      have := OrderedRing.mul_le_mul_of_nonneg_left h hs0
      grind only
    · rw [funext pzero, funext vzero]
      exact uniformDerivOn_exp_neg_mul hs ha
  | succ n ih =>
    obtain ⟨⟨B,hB, bounds⟩, hder⟩ := ih
    have hb : 0 ≤ b := by grind only
    have hpos := OrderedRing.mul_nonneg hb hB
    rw [funext (psucc n), funext (vsucc n)]
    constructor
    · refine ⟨B+b*B, by grind only, fun t hat htb => ?_⟩
      obtain ⟨hP,hV⟩ := bounds t hat htb
      have ht : 0 ≤ t := by grind only
      have h₁ := OrderedRing.mul_le_mul_of_nonneg_left hP ht
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hV ht
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right htb hB
      have htri := cNorm_add_le (P n t) (ofReal t*V n t)
      rw [cNorm_mul (ofReal t) (V n t), cNorm_ofReal_nonneg ht] at htri
      rw [cNorm_mul (ofReal t) (P n t), cNorm_ofReal_nonneg ht]
      grind only
    · exact hder.mul_coord ha hb hB (fun t ht htb => (bounds t ht htb).2)

/-- The complex Laplace moments exist on the full right half-plane. -/
theorem hasIntegralIoi_laplace_pow {s : Complex} (hs : 0 < s.re) (k : Nat) :
    HasIntegralIoi (fun t => (ofReal t)^k * exp (-(s*ofReal t))) ((fact k : Complex)/s^(k+1)) := by
  let P (n : Nat) (t : Real) := (ofReal t)^n * exp (-(s*ofReal t))
  let V (n : Nat) (t : Real) := (n : Complex)*P (n-1) t - s*P n t
  have pzero (t : Real) : P 0 t = exp (-(s*ofReal t)) := by dsimp [P]; rw [Semiring.pow_zero, Semiring.one_mul]
  have vzero (t : Real) : V 0 t = -s*exp (-(s*ofReal t)) := by dsimp [V]; rw [pzero]; grind only
  have psucc (n : Nat) (t : Real) : P (n+1) t = ofReal t*P n t := by
    dsimp [P]; rw [Semiring.pow_succ]; grind only
  have integral (n : Nat) : HasIntegralIoi (V n) (-P n 0) :=
    ftc_Ioi_of_decay (fun a b ha hab => (bounded_uniformDerivOn_laplace_pow hs a b ha hab n).2) (fun ε hε => Complex.pow_mul_exp_neg_eventually_lt hs hε n)
  have sn : s ≠ 0 := by intro h; rw [h, zero_re] at hs; grind only
  have si := Field.inv_mul_cancel sn
  have e0 : exp (-(s*ofReal 0)) = 1 := by
    change exp (-(s*0)) = 1
    rw [Semiring.mul_zero, AddCommGroup.neg_zero, exp_zero]
  change HasIntegralIoi (P k) _
  induction k with
  | zero =>
    have h := (integral 0).mul_left (-s⁻¹)
    rw [pzero, e0] at h
    have fn : (fun t => -s⁻¹*V 0 t) = P 0 := by
      funext t; rw [pzero, vzero]; grind only
    rw [fn] at h
    change HasIntegralIoi (P 0) ((1 : Complex)/s^(0+1))
    rw [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, Field.div_eq_mul_inv, Semiring.one_mul]
    rwa [show -s⁻¹ * (-1 : Complex) = s⁻¹ by grind only] at h
  | succ k ih =>
    have h := ((ih.mul_left ((k+1 : Nat) : Complex)).add ((integral (k+1)).mul_left (-1))).mul_left s⁻¹
    have p0 : P (k+1) 0 = 0 := by rw [psucc]; exact Semiring.zero_mul _
    rw [p0, AddCommGroup.neg_zero, Semiring.mul_zero, Semiring.add_zero] at h
    have fn : (fun t => s⁻¹*(((k+1 : Nat) : Complex)*P k t+(-1)*V (k+1) t)) = P (k+1) := by
      funext t
      dsimp only [V]
      rw [Nat.add_sub_cancel]
      grind only
    rw [fn] at h
    have div : s⁻¹ * (((k+1 : Nat) : Complex) * ((fact k : Complex)/s^(k+1))) =
        (fact (k+1) : Complex)/s^((k+1)+1) := by
      rw [fact, Semiring.natCast_mul, Semiring.pow_succ s (k+1), Field.div_eq_mul_inv, Field.div_eq_mul_inv,
        Field.inv_mul]
      grind only
    rwa [← div]

/-- For positive real part, the improper Laplace integral is the factorial moment. -/
theorem laplace_pow {s : Complex} (hs : 0 < s.re) (k : Nat) :
    intIoi (fun t => (ofReal t)^k * exp (-(s*ofReal t))) = (fact k : Complex)/s^(k+1) :=
  (hasIntegralIoi_laplace_pow hs k).intIoi_eq

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators Kernel.Analysis

/-- Dividing out an initial string of zero Taylor coefficients removes the apparent pole. -/
theorem HasPowerSeriesOnBall.removeFactor {f a z r} (H : HasPowerSeriesOnBall f a z r)
    (n : Nat) (lower : ∀ k, k<n → a k=0) :
    ∃ u : Complex → Complex, HasPowerSeriesOnBall u (fun k => a (n+k)) z r ∧ u z=a n ∧
      ∀ w, cNorm (w-z)<r → f w=(w-z)^n*u w := by
  classical
  let u := fun w : Complex => if w=z then a n else f w/(w-z)^n
  have uz : u z = a n := by dsimp [u]; rw [ite_eq_left rfl]
  have repr (w : Complex) (hw : cNorm (w-z)<r) :
      HasSum (fun k => a (n+k)*(w-z)^k) (u w) := by
    by_cases e : w=z
    · subst w
      rw [uz, show z-z=0 by grind only]
      have support : (fun k : Nat => a (n+k)*(0 : Complex)^k) = fun k => if k=0 then a n else 0 := by
        funext k
        cases k with
        | zero => rw [Semiring.pow_zero, Semiring.mul_one, ite_eq_left rfl, Nat.add_zero]
        | succ k =>
          rw [Semiring.pow_succ, Semiring.mul_zero, Semiring.mul_zero, ite_eq_right (by omega)]
      rw [support]
      exact HasSum.single 0 _
    · let d := w-z
      have dne : d ≠ 0 := by dsimp [d]; intro hz; apply e; grind only
      have dn : d^n ≠ 0 := fun h => dne (Field.of_pow_eq_zero d n h)
      have head : sumOver (fun k => a k*d^k) (List.range n) = 0 := by
        have congr (L : List Nat) (hL : ∀ k ∈ L, k<n) :
            sumOver (fun k => a k*d^k) L = 0 := by
          induction L with
          | nil => rfl
          | cons k L ih =>
            have hx := hL k (List.mem_cons_self ..)
            have htail := ih fun i hi => hL i (List.mem_cons_of_mem k hi)
            change a k*d^k + sumOver (fun j => a j*d^j) L = 0
            rw [lower k hx, Semiring.zero_mul, htail, Semiring.add_zero]
        exact congr _ fun _ hk => List.mem_range.mp hk
      have shifted := (H.2 w hw).drop n
      change HasSum (fun k => a (n+k)*d^(n+k)) (f w-sumOver (fun k => a k*d^k) (List.range n)) at shifted
      rw [head, show f w-0=f w by grind only] at shifted
      have scaled := shifted.mul_left (d^n)⁻¹
      have product (k : Nat) : (d^n)⁻¹*(a (n+k)*d^(n+k)) = a (n+k)*d^k := by
        rw [Semiring.pow_add]
        have := Field.inv_mul_cancel dn
        grind only
      have eq : (fun k => (d^n)⁻¹*(a (n+k)*d^(n+k))) = fun k => a (n+k)*d^k := funext product
      rw [eq] at scaled
      change HasSum _ (if w=z then a n else f w/d^n)
      rw [ite_eq_right e, Field.div_eq_mul_inv, CommSemiring.mul_comm]
      exact scaled
  refine ⟨u, ⟨H.1,repr⟩, uz, fun w hw => ?_⟩
  by_cases e : w=z
  · subst w
    rw [uz, H.center, show z-z=0 by grind only]
    cases n with
    | zero => rw [Semiring.pow_zero, Semiring.one_mul]
    | succ k => rw [lower 0 (by omega), Semiring.pow_succ, Semiring.mul_zero, Semiring.zero_mul]
  · have d : w-z≠0 := by intro he; apply e; grind only
    have dn : (w-z)^n≠0 := fun he => d (Field.of_pow_eq_zero (w-z) n he)
    dsimp only [u]
    rw [ite_eq_right e, CommSemiring.mul_comm, Field.div_mul_cancel dn]

theorem HasPowerSeriesOnBall.order_of_first {f a z r} {n : Nat} (H : HasPowerSeriesOnBall f a z r)
    (first : a n ≠ 0) (lower : ∀ k, k<n → a k=0) : HasAnalyticOrderAt f z n := by
  obtain ⟨u,repr,hu,eq⟩ := H.removeFactor n lower
  exact ⟨u, ⟨r,repr.1,_,repr.2⟩, hu ▸ first,r,H.1,eq⟩

/-- An analytic multiple (w-z)f(w) gives an analytic extension of f across z. -/
theorem analytic_removable_linear {f : Complex → Complex} {z : Complex}
    (H : AnalyticAt (fun w => (w-z)*f w) z) :
    ∃ g : Complex → Complex, AnalyticAt g z ∧ ∃ r : Real, 0<r ∧
      ∀ w : Complex, w≠z → cNorm (w-z)<r → g w=f w := by
  obtain ⟨r,hr,a,ha⟩ := H
  have repr : HasPowerSeriesOnBall (fun w => (w-z)*f w) a z r := ⟨hr,ha⟩
  have first : a 0 = 0 := by have hc := repr.center; change (z-z)*f z=a 0 at hc; grind only
  have lower (k : Nat) (hk : k<1) : a k=0 := by
    have e : k=0 := by omega
    simpa only [e] using first
  obtain ⟨g,series,_,eq⟩ := repr.removeFactor 1 lower
  refine ⟨g,⟨r,hr,_,series.2⟩,r,hr,fun w hw hnear => ?_⟩
  have h := eq w hnear
  change (w-z)*f w=(w-z)^1*g w at h
  have hn : w-z≠0 := by intro he; apply hw; grind only
  have hc := Field.inv_mul_cancel hn
  grind only

/-- An analytic germ with no identically zero neighborhood has a finite zero order. -/
theorem AnalyticAt.exists_order_of_not_locallyZero {f : Complex → Complex} {z : Complex}
    (H : AnalyticAt f z) (hn : ¬ LocallyZeroAt f z) : ∃ n, HasAnalyticOrderAt f z n := by
  obtain ⟨r,hr,a,hf⟩ := H
  have ha : ∃ n, a n ≠ 0 := by
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨r,hr,fun w hw => ?_⟩
    have eq : (fun k => a k*(w-z)^k) = fun _ : Nat => (0 : Complex) := by
      funext k; have z : a k=0 := Classical.byContradiction (fun nz => h ⟨k,nz⟩)
      rw [z, Semiring.zero_mul]
    have hs := hf w hw
    rw [eq] at hs
    exact hs.unique hasSum_zero
  obtain ⟨n,first,minimal⟩ := Real.least_nat ha
  have below (k : Nat) (hk : k<n) : a k=0 := Classical.byContradiction
    (fun h => Nat.not_le_of_gt hk (minimal k h))
  exact ⟨n, HasPowerSeriesOnBall.order_of_first (show HasPowerSeriesOnBall f a z r from ⟨hr,hf⟩) first below⟩

end RH.GRH


namespace RH.GRH.Complex
open Lean.Grind Std

/-- The positive imaginary unit. -/
def I : Complex := ⟨0,1⟩

theorem exp_nat_scale (z : Complex) (n : Nat) :
    exp (ofReal (n : Real)*z) = (exp z)^n := by
  induction n with
  | zero =>
    rw [show ofReal ((0 : Nat) : Real)*z = 0 by ton_prove, exp_zero, Semiring.pow_zero]
  | succ n ih =>
    rw [Semiring.natCast_succ, show ofReal ((n : Real)+1)*z = ofReal (n : Real)*z+z by ton_prove,
      exp_add, ih, Semiring.pow_succ]

/-- A unit direction whose (n+1)-st power is i. -/
theorem exists_root_I (n : Nat) : ∃ u : Complex, cNorm u=1 ∧ u^(n+1)=I := by
  let N : Real := (n : Real)+1
  have hn : 0 < N := by have := OrderedRing.natCast_nonneg (R := Real) (a := n); dsimp [N]; grind only
  let w : Complex := ⟨0,(Real.pi/2)/N⟩
  refine ⟨exp w, ?_, ?_⟩
  · rw [cNorm_exp]; exact Real.exp_zero
  · rw [← exp_nat_scale]
    have e : ofReal ((n+1 : Nat) : Real)*w = ⟨0,Real.pi/2⟩ := by
      rw [Semiring.natCast_succ]
      have h := Field.div_mul_cancel (x := Real.pi/2) (show N≠0 by grind only)
      apply Complex.ext
      · change N*0-0*_ = 0; grind only
      · change N*((Real.pi/2)/N)+0*0=Real.pi/2; grind only
    rw [e]
    apply Complex.ext
    · change Real.exp 0*Real.cos (Real.pi/2)=0
      rw [Real.cos_pi_div_two, Semiring.mul_zero]
    · change Real.exp 0*Real.sin (Real.pi/2)=1
      rw [Real.exp_zero, Real.sin_pi_div_two, Semiring.mul_one]

/-- For a nonzero coefficient one of four unit directions makes its real part positive. -/
theorem exists_direction_re_pos {v : Complex} (hv : v≠0) (n : Nat) :
    ∃ u : Complex, cNorm u=1 ∧ 0 < (u^(n+1)*v).re := by
  obtain ⟨ω,unit,root⟩ := exists_root_I n
  have quadrant : ∃ k : Nat, 0 < ((I^k)*v).re := by
    by_cases hr : 0 < v.re
    · exact ⟨0, by rw [Semiring.pow_zero, Semiring.one_mul]; exact hr⟩
    by_cases hi : v.im < 0
    · refine ⟨1, ?_⟩
      rw [show I^1=I by grind only]
      change 0 < 0*v.re-1*v.im
      grind only
    by_cases hrn : v.re < 0
    · refine ⟨2, ?_⟩
      have e : I^2 = -1 := by apply Complex.ext <;> simp only [I, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, mul_re, mul_im, neg_re, neg_im, one_re, one_im] <;> grind only
      rw [e, mul_re, neg_re, neg_im, one_re, one_im]; grind only
    · have vp : 0 < v.im := by
        by_cases hp : 0<v.im
        · exact hp
        apply False.elim
        apply hv
        apply Complex.ext <;> simp only [zero_re,zero_im] <;> grind only
      refine ⟨3, ?_⟩
      have e : I^3 = -I := by apply Complex.ext <;> simp only [I, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, mul_re, mul_im, neg_re, neg_im] <;> grind only
      rw [e, mul_re, neg_re, neg_im]
      change 0 < (-0)*v.re-(-1)*v.im
      grind only
  obtain ⟨k,hk⟩ := quadrant
  have powers (j : Nat) : (ω^j)^(n+1)=(ω^(n+1))^j := by
    induction j with
    | zero => rw [Semiring.pow_zero, Semiring.pow_zero, Semiring.one_pow]
    | succ j ih => rw [Semiring.pow_succ (a := ω) j, CommSemiring.mul_pow, ih, Semiring.pow_succ (a := ω^(n+1)) j]
  refine ⟨ω^k, ?_, ?_⟩
  · rw [cNorm_pow,unit,Semiring.one_pow]
  · rw [powers,root]; exact hk

end RH.GRH.Complex


namespace RH.GRH
open Complex Lean.Grind Std

/-- An analytic function whose real part has a local maximum is locally constant. -/
theorem AnalyticAt.locallyConstant_of_re_max {f : Complex → Complex} {z : Complex}
    (ha : AnalyticAt f z) (hm : ∃ r : Real, 0 < r ∧ ∀ w, cNorm (w-z)<r → (f w).re ≤ (f z).re) :
    LocallyZeroAt (fun w => f w-f z) z := by
  let g := fun w => f w-f z
  have hg : AnalyticAt g z := ha.add (analyticAt_const (-(f z)) z)
  have gz : g z=0 := by dsimp [g]; grind only
  by_cases vanish : LocallyZeroAt g z
  · exact vanish
  obtain ⟨n,order⟩ := hg.exists_order_of_not_locallyZero vanish
  have hn : n ≠ 0 := fun e => order.zero_iff.mp e gz
  obtain ⟨v,hv,hvz,r,hr,factor⟩ := order
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    obtain ⟨ω,unit,dir⟩ := exists_direction_re_pos hvz n
    have ones : cNorm (ω^(n+1))=1 := by rw [cNorm_pow,unit,Semiring.one_pow]
    obtain ⟨s,hs,hbound⟩ := hm
    obtain ⟨δ,hδ,near⟩ := hv.continuousAt _ dir
    obtain ⟨k,hk,kr,ks⟩ := common_radius hr hs
    obtain ⟨η,hη,ηk,ηδ⟩ := common_radius hk hδ
    let t := η/2
    have ht : 0<t := by dsimp [t]; grind only
    let w := z+ofReal t*ω
    have wdist : w-z=ofReal t*ω := by dsimp [w]; grind only
    have wx : cNorm (w-z)=t := by
      rw [wdist,cNorm_mul,unit,Semiring.mul_one,cNorm_ofReal_nonneg (Preorder.le_of_lt ht)]
    have close := near w (by rw [wx]; dsimp [t]; grind only)
    have dist : cNorm (ω^(n+1)*v z - ω^(n+1)*v w)=cNorm (v w-v z) := by
      rw [show ω^(n+1)*v z - ω^(n+1)*v w=ω^(n+1)*(-(v w-v z)) by grind only,
        cNorm_mul,ones,Semiring.one_mul,cNorm_neg]
    have reBound := re_le_cNorm (ω^(n+1)*v z - ω^(n+1)*v w)
    rw [sub_re,dist] at reBound
    have positive : 0 < (ω^(n+1)*v w).re := by grind only
    have localEq := factor w (by rw [wx]; dsimp [t]; grind only)
    rw [wdist,CommSemiring.mul_pow,Semiring.mul_assoc] at localEq
    rw [← ofReal_pow] at localEq
    have projection := congrArg Complex.re localEq
    change (f w-f z).re=(ofReal (t^(n+1))*(ω^(n+1)*v w)).re at projection
    rw [sub_re,mul_re,ofReal_re,ofReal_im,Semiring.zero_mul] at projection
    have hslope := OrderedRing.mul_pos (Real.pow_pos_of_pos ht (n+1)) positive
    have upper := hbound w (by rw [wx]; dsimp [t]; grind only)
    exfalso
    grind only

/-- The local maximum-modulus principle for complex analytic germs. -/
theorem AnalyticAt.locallyConstant_of_norm_max {f : Complex → Complex} {z : Complex}
    (ha : AnalyticAt f z) (hm : ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → cNorm (f w) ≤ cNorm (f z)) :
    LocallyZeroAt (fun w => f w-f z) z := by
  obtain ⟨r,hr,hM⟩ := hm
  by_cases zero : f z=0
  · refine ⟨r,hr,fun w hw => ?_⟩
    have bound := hM w hw
    rw [zero,cNorm_zero] at bound
    have nonneg := cNorm_nonneg (f w)
    have hv := (cNorm_eq_zero_iff (f w)).mp (show cNorm (f w)=0 by grind only)
    change f w-f z=0
    rw [hv,zero]; grind only
  · let b := conj (f z)
    have hb : b ≠ 0 := by
      intro e; apply zero
      have h := congrArg conj e
      rw [show conj b=f z by exact conj_conj _,show conj 0=0 by ton_prove] at h
      exact h
    have center : (b*f z).re = cNorm (f z)*cNorm (f z) := by
      rw [cNorm_sq]; change (f z).re*(f z).re-(-(f z).im)*(f z).im=(f z).re^2+(f z).im^2; grind only
    have maximum : ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → (b*f w).re ≤ (b*f z).re := by
      refine ⟨r,hr,fun w hw => ?_⟩
      have hbnd := re_le_cNorm (b*f w)
      rw [cNorm_mul,show cNorm b=cNorm (f z) from cNorm_conj _] at hbnd
      rw [center]
      exact IsPreorder.le_trans _ _ _ hbnd (OrderedRing.mul_le_mul_of_nonneg_left (hM w hw) (cNorm_nonneg _))
    obtain ⟨s,hs,localEq⟩ := (ha.mul_left b).locallyConstant_of_re_max maximum
    refine ⟨s,hs,fun w hw => ?_⟩
    have h := localEq w hw
    change b*f w-b*f z=0 at h
    have hc := Field.inv_mul_cancel hb
    grind only

end RH.GRH

/-! ## Exponentially weighted Laplace differentiation -/

namespace RH.GRH
open Lean.Grind Std Complex

/-- A family indexed by a directed, inhabited basis converges when its tails are Cauchy. -/
theorem cauchy_family_limit {I B : Type _} (F : I → Complex) (mem : B → I → Prop)
    (point : ∀ b, ∃ i, mem b i)
    (meet : ∀ b c, ∃ d, ∀ i, mem d i → mem b i ∧ mem c i)
    (cauchy : ∀ ε : Real, 0 < ε → ∃ b, ∀ i j, mem b i → mem b j → cNorm (F i-F j) < ε) :
    ∃ z : Complex, ∀ ε : Real, 0 < ε → ∃ b, ∀ i, mem b i → cNorm (F i-z) < ε := by
  have component (f : I → Real)
      (bound : ∀ i j, -cNorm (F i-F j) ≤ f i-f j ∧ f i-f j ≤ cNorm (F i-F j)) :
      ∃ z : Real, ∀ ε : Real, 0 < ε → ∃ b, ∀ i, mem b i → -ε < f i-z ∧ f i-z < ε := by
    let S := fun x : Real => ∃ b, ∀ i, mem b i → x ≤ f i
    have band (b : B) (ε : Real) (h : ∀ i j, mem b i → mem b j → cNorm (F i-F j) < ε)
        (i : I) (hi : mem b i) : S (f i-ε) ∧ Real.IsUpperBound S (f i+ε) := by
      constructor
      · exact ⟨b, fun j hj => by have := h i j hi hj; have := (bound i j).2; grind only⟩
      · rintro x ⟨c,hc⟩
        obtain ⟨d,hd⟩ := meet b c
        obtain ⟨j,hj⟩ := point d
        obtain ⟨hbj,hcj⟩ := hd j hj
        have := hc j hcj
        have := h j i hbj hi
        have := (bound j i).2
        grind only
    obtain ⟨b,hb⟩ := cauchy 1 (by grind only)
    obtain ⟨i,hi⟩ := point b
    obtain ⟨lo,up⟩ := band b 1 hb i hi
    obtain ⟨z,hz,least⟩ := Real.exists_isLUB S ⟨_,lo⟩ ⟨_,up⟩
    refine ⟨z, fun ε he => ?_⟩
    obtain ⟨b',hb'⟩ := cauchy (ε/2) (by grind only)
    refine ⟨b', fun j hj => ?_⟩
    obtain ⟨h₁,h₂⟩ := band b' _ hb' j hj
    have := hz _ h₁
    have := least _ h₂
    grind only
  obtain ⟨x,hx⟩ := component (fun i => (F i).re) (fun i j => (coordinates_le_cNorm (F i-F j)).1)
  obtain ⟨y,hy⟩ := component (fun i => (F i).im) (fun i j => (coordinates_le_cNorm (F i-F j)).2)
  refine ⟨⟨x,y⟩, fun ε he => ?_⟩
  obtain ⟨b,hb⟩ := hx (ε/3) (by grind only)
  obtain ⟨c,hc⟩ := hy (ε/3) (by grind only)
  obtain ⟨d,hd⟩ := meet b c
  refine ⟨d, fun i hi => ?_⟩
  obtain ⟨hbi,hci⟩ := hd i hi
  obtain ⟨hxl,hxu⟩ := hb i hbi
  obtain ⟨hyl,hyu⟩ := hc i hci
  let z := F i - (⟨x,y⟩ : Complex)
  have rr : z.re = (F i).re-x := rfl
  have ii : z.im = (F i).im-y := rfl
  have hsq := cNorm_sq z
  change cNorm z * cNorm z = z.re^2+z.im^2 at hsq
  rw [rr,ii] at hsq
  have bound_sq (u : Real) (hl : -ε/3 < u) (hu : u < ε/3) : u*u < (ε/3)*(ε/3) := by
    have := OrderedRing.mul_pos (show 0 < ε/3-u by grind only) (show 0 < ε/3+u by grind only)
    grind only
  have h₁ := bound_sq ((F i).re-x) (by grind only) hxu
  have h₂ := bound_sq ((F i).im-y) (by grind only) hyu
  change cNorm z < ε
  by_cases bad : ε ≤ cNorm z
  · have h := OrderedRing.mul_le_mul_of_nonneg_right bad (Preorder.le_of_lt he)
    have h' := OrderedRing.mul_le_mul_of_nonneg_left bad (cNorm_nonneg z)
    have := OrderedRing.mul_pos he he
    grind only
  · grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis
namespace TaggedPartition

/-- Join adjacent tagged partitions without changing any cell or tag. -/
def append {a b c : Real} (P : TaggedPartition a b) (Q : TaggedPartition b c) : TaggedPartition a c := by
  let point := fun n => if n < P.size then P.point n else Q.point (n-P.size)
  let tag := fun n => if n < P.size then P.tag n else Q.tag (n-P.size)
  have left (n : Nat) (hn : n ≤ P.size) : point n = P.point n := by
    dsimp [point]; split
    · rfl
    · have he : n = P.size := by omega
      subst n; rw [Nat.sub_self, Q.first, P.last]
  refine ⟨P.size+Q.size, point, tag, (left 0 (by omega)).trans P.first, ?_, ?_⟩
  · change (if P.size+Q.size < P.size then _ else Q.point (P.size+Q.size-P.size)) = c
    rw [ite_eq_right (by omega), show P.size+Q.size-P.size=Q.size by omega, Q.last]
  · intro i hi
    by_cases h : i < P.size
    · rw [left i (by omega), left (i+1) (by omega)]
      simpa only [tag, ite_eq_left h] using P.tag_mem i h
    · have hj := Q.tag_mem (i-P.size) (by omega)
      simpa only [tag, point, ite_eq_right h, ite_eq_right (show ¬ i+1 < P.size by omega),
        show i+1-P.size=(i-P.size)+1 by omega] using hj

private theorem append_point_left {a b c} (P : TaggedPartition a b) (Q : TaggedPartition b c)
    {n : Nat} (hn : n ≤ P.size) : (P.append Q).point n = P.point n := by
  change (if n < P.size then _ else _) = _
  split
  · rfl
  · have he : n=P.size := by omega
    subst n; rw [Nat.sub_self, Q.first, P.last]

private theorem append_point_right {a b c} (P : TaggedPartition a b) (Q : TaggedPartition b c)
    (i : Nat) : (P.append Q).point (P.size+i) = Q.point i := by
  change (if P.size+i < P.size then _ else Q.point (P.size+i-P.size)) = _
  rw [ite_eq_right (by omega), show P.size+i-P.size=i by omega]

theorem Fine.append {a b c d} {P : TaggedPartition a b} {Q : TaggedPartition b c}
    (hP : P.Fine d) (hQ : Q.Fine d) : (P.append Q).Fine d := by
  intro i hi
  change i < P.size+Q.size at hi
  by_cases h : i < P.size
  · rw [append_point_left P Q (by omega), append_point_left P Q (by omega)]
    exact hP i h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show P.size ≤ i by omega)
    rw [show P.size+j+1=P.size+(j+1) by omega, append_point_right, append_point_right]
    exact hQ j (by omega)

theorem sum_append {a b c} (P : TaggedPartition a b) (Q : TaggedPartition b c) (f : Real → Complex) :
    (P.append Q).riemannSum f = P.riemannSum f + Q.riemannSum f := by
  have append_tag_right {a b c} (P : TaggedPartition a b) (Q : TaggedPartition b c)
      (i : Nat) : (P.append Q).tag (P.size+i) = Q.tag i := by
    change (if P.size+i < P.size then _ else Q.tag (P.size+i-P.size)) = _
    rw [ite_eq_right (by omega), show P.size+i-P.size=i by omega]
  let cell := fun {u v : Real} (S : TaggedPartition u v) (n : Nat) =>
    ofReal (S.point (n+1)-S.point n)*f (S.tag n)
  have left (n : Nat) (hn : n ≤ P.size) : prefixSum (cell (P.append Q)) n = prefixSum (cell P) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [prefixSum, prefixSum, ih (by omega)]
      dsimp [cell]
      rw [append_point_left P Q (by omega), append_point_left P Q (by omega)]
      change _+ofReal _*f (if n < P.size then P.tag n else _) = _
      rw [ite_eq_left (by omega)]
  have right (n : Nat) : prefixSum (cell (P.append Q)) (P.size+n) =
      prefixSum (cell P) P.size+prefixSum (cell Q) n := by
    induction n with
    | zero => rw [Nat.add_zero, left _ (by omega), prefixSum, Semiring.add_zero]
    | succ n ih =>
      rw [show P.size+n.succ=(P.size+n)+1 by omega, prefixSum, ih, show prefixSum (cell Q) (n+1)=prefixSum (cell Q) n+cell Q n by rfl, Semiring.add_assoc]
      dsimp [cell]
      rw [show P.size+n+1=P.size+(n+1) by omega, append_point_right, append_point_right, append_tag_right]
  exact right Q.size

end TaggedPartition

/-- Values of existing proper integrals add across an interior endpoint. -/
theorem HasIntegralOn.endpoint_add {f : Real → Complex} {a b c : Real} {I J K : Complex}
    (hI : HasIntegralOn f a b I) (hJ : HasIntegralOn f b c J) (hK : HasIntegralOn f a c K) :
    I+J = K := by
  apply eq_of_arbitrarily_close
  intro ε he
  have he3 : 0 < ε/3 := by grind only
  obtain ⟨d,hd,hP⟩ := hI.2 _ he3
  obtain ⟨e,he',hQ⟩ := hJ.2 _ he3
  obtain ⟨l,hl,hS⟩ := hK.2 _ he3
  obtain ⟨p,hp,hpd,hpl⟩ := common_radius hd hl
  obtain ⟨q,hq,hqe,hql⟩ := common_radius he' hl
  obtain ⟨P,hPf⟩ := TaggedPartition.exists_fine hI.1 hp
  obtain ⟨Q,hQf⟩ := TaggedPartition.exists_fine hJ.1 hq
  have ip := hP P (fun i hi => by have := hPf i hi; grind only)
  have jq := hQ Q (fun i hi => by have := hQf i hi; grind only)
  have ks := hS (P.append Q) (TaggedPartition.Fine.append
    (fun i hi => by have := hPf i hi; grind only) (fun i hi => by have := hQf i hi; grind only))
  rw [TaggedPartition.sum_append] at ks
  have h₁ := cNorm_add_le (-(P.riemannSum f-I)) (-(Q.riemannSum f-J))
  rw [cNorm_neg, cNorm_neg] at h₁
  have h₂ := cNorm_add_le (-(P.riemannSum f-I)+ -(Q.riemannSum f-J)) (P.riemannSum f+Q.riemannSum f-K)
  rw [show -(P.riemannSum f-I)+ -(Q.riemannSum f-J)+(P.riemannSum f+Q.riemannSum f-K)=I+J-K by grind only] at h₂
  grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex

/-- The proper Riemann integral, extended by zero when it does not exist. -/
noncomputable def intOn (f : Real → Complex) (a b : Real) : Complex := by
  classical
  exact if h : ∃ z, HasIntegralOn f a b z then h.choose else 0

theorem HasIntegralOn.intOn_eq {f : Real → Complex} {a b : Real} {z : Complex}
    (h : HasIntegralOn f a b z) : intOn f a b = z := by
  have hex : ∃ z, HasIntegralOn f a b z := ⟨_,h⟩
  rw [intOn, dite_eq_left hex]
  exact hex.choose_spec.unique h

/-- Absolute comparison for an improper Riemann integral with locally integrable integrand. -/
theorem integrableIoi_of_dominated {f : Real → Complex} {g : Real → Real}
    (localInt : ∀ a b : Real, 0 < a → a ≤ b → ∃ z, HasIntegralOn f a b z)
    (hg : IntegrableIoi (fun t => ofReal (g t)))
    (bound : ∀ t : Real, 0 < t → cNorm (f t) ≤ g t) : IntegrableIoi f := by
  obtain ⟨G, hG⟩ := hg
  let F := intOn f
  let M := intOn (fun t => ofReal (g t))
  have hF (a b : Real) (ha : 0 < a) (hab : a ≤ b) : HasIntegralOn f a b (F a b) := by
    obtain ⟨z,hz⟩ := localInt a b ha hab
    dsimp only [F]; rwa [hz.intOn_eq]
  have hM (a b : Real) (ha : 0 < a) (hab : a ≤ b) : HasIntegralOn (fun t => ofReal (g t)) a b (M a b) := by
    obtain ⟨z,hz⟩ := hG.1 a b ha hab
    dsimp only [M]; rwa [hz.intOn_eq]
  have nest {a b c d : Real} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
      cNorm (F a d-F b c) ≤ (M a d).re-(M b c).re := by
    have hb : 0 < b := by grind only
    have hc : 0 < c := by grind only
    have f₁ := (hF a b ha hab).endpoint_add (hF b c hb hbc) (hF a c ha (by grind only))
    have f₂ := (hF a c ha (by grind only)).endpoint_add (hF c d hc hcd) (hF a d ha (by grind only))
    have g₁ := congrArg Complex.re ((hM a b ha hab).endpoint_add (hM b c hb hbc) (hM a c ha (by grind only)))
    have g₂ := congrArg Complex.re ((hM a c ha (by grind only)).endpoint_add (hM c d hc hcd) (hM a d ha (by grind only)))
    rw [add_re] at g₁ g₂
    have h₁ := (hF a b ha hab).norm_le_of_bound (hM a b ha hab) (fun t ht => bound t (by grind only))
    have h₂ := (hF c d hc hcd).norm_le_of_bound (hM c d hc hcd) (fun t ht => bound t (by grind only))
    rw [show F a d-F b c=F a b+F c d by grind only]
    have := cNorm_add_le (F a b) (F c d)
    grind only
  let J := {p : Real×Real // 0 < p.1 ∧ p.1 ≤ p.2}
  let mem := fun (b p : J) => p.val.1 ≤ b.val.1 ∧ b.val.2 ≤ p.val.2
  have point (b : J) : ∃ p, mem b p := ⟨b, IsPreorder.le_refl _, IsPreorder.le_refl _⟩
  have intersect (p q : J) : ∃ r : J, mem p r ∧ mem q r := by
    obtain ⟨l, hl, hlp, hlq⟩ := common_radius p.property.1 q.property.1
    have p₁ := p.property
    have q₁ := q.property
    refine ⟨⟨(l, p.val.2+q.val.2),hl,by grind only⟩, ⟨hlp,by grind only⟩, ⟨hlq,by grind only⟩⟩
  have meet (p q : J) : ∃ r : J, ∀ t, mem r t → mem p t ∧ mem q t := by
    obtain ⟨r,hrp,hrq⟩ := intersect p q
    exact ⟨r, fun t ht => by dsimp [mem] at *; grind only⟩
  have oc (a p : J) (h : mem a p) : cNorm (F p.val.1 p.val.2-F a.val.1 a.val.2) ≤
      (M p.val.1 p.val.2).re-(M a.val.1 a.val.2).re := nest p.property.1 h.1 a.property.2 h.2
  obtain ⟨z, hz⟩ := cauchy_family_limit (fun p : J => F p.val.1 p.val.2) mem point meet (by
    intro ε he
    obtain ⟨r,R,hr,hrR,hclose⟩ := hG.2 (ε/5) (by grind only)
    let b : J := ⟨(r,R),hr,hrR⟩
    have near (p : J) (hh : mem b p) :
        -ε/5 < (M p.val.1 p.val.2).re-G.re ∧ (M p.val.1 p.val.2).re-G.re < ε/5 := by
      have hh' := hclose _ _ p.property.1 hh.1 hh.2 _ (hM _ _ p.property.1 p.property.2)
      have hcoord := (coordinates_le_cNorm (M p.val.1 p.val.2-G)).1
      change -_ ≤ (M p.val.1 p.val.2).re-G.re ∧ (M p.val.1 p.val.2).re-G.re ≤ _ at hcoord
      grind only
    refine ⟨b, fun p q hp hq => ?_⟩
    obtain ⟨t,htp,htq⟩ := intersect p q
    have htb : mem b t := ⟨IsPreorder.le_trans _ _ _ htp.1 hp.1, IsPreorder.le_trans _ _ _ hp.2 htp.2⟩
    have np := near p hp
    have nq := near q hq
    have nt := near t htb
    have pbound := oc p t htp
    have qbound := oc q t htq
    have htri := cNorm_add_le (-(F t.val.1 t.val.2-F p.val.1 p.val.2)) (F t.val.1 t.val.2-F q.val.1 q.val.2)
    rw [show -(F t.val.1 t.val.2-F p.val.1 p.val.2)+(F t.val.1 t.val.2-F q.val.1 q.val.2)=
      F p.val.1 p.val.2-F q.val.1 q.val.2 by grind only, cNorm_neg] at htri
    grind only)
  refine ⟨z,localInt,fun ε he => ?_⟩
  obtain ⟨p,hp⟩ := hz ε he
  refine ⟨p.val.1,p.val.2,p.property.1,p.property.2,fun a b ha hap hpb I hI => ?_⟩
  have hab : a ≤ b := by have := p.property.2; grind only
  rw [← hI.intOn_eq]
  exact hp ⟨(a,b),ha,hab⟩ ⟨hap,hpb⟩

end RH.GRH

namespace RH.GRH.TaggedPartition
open Lean.Grind Std Complex Kernel.Analysis

theorem tag_range {a c : Real} (P : TaggedPartition a c) {i : Nat} (hi : i < P.size) :
    a ≤ P.tag i ∧ P.tag i ≤ c := by
  have h₁ := P.point_mono (j := 0) (k := i) (by omega) (by omega)
  have h₂ := P.point_mono (j := i+1) (k := P.size) (by omega) (by omega)
  have h₃ := P.tag_mem i hi
  rw [P.first] at h₁
  rw [P.last] at h₂
  grind only

private noncomputable def lower (b x : Real) := if x ≤ b then x else b
private noncomputable def upper (b x : Real) := if x ≤ b then b else x

private theorem clip_order {x y : Real} (hxy : x ≤ y) (b : Real) :
    lower b x ≤ lower b y ∧ upper b x ≤ upper b y ∧
      lower b y-lower b x ≤ y-x ∧ upper b y-upper b x ≤ y-x := by
  dsimp only [lower,upper]; split <;> split <;> grind only

/-- Clip every point and tag at an interior cut. Cells on the far side then have zero width. -/
noncomputable def cutLeft {a b c : Real} (P : TaggedPartition a c) (hab : a ≤ b) (hbc : b ≤ c) : TaggedPartition a b :=
  ⟨P.size, fun n => lower b (P.point n), fun n => lower b (P.tag n),
    by rw [P.first,lower,ite_eq_left hab], by rw [P.last,lower]; split <;> grind only,
    fun i hi => ⟨(clip_order (P.tag_mem i hi).1 b).1,(clip_order (P.tag_mem i hi).2 b).1⟩⟩

noncomputable def cutRight {a b c : Real} (P : TaggedPartition a c) (hab : a ≤ b) (hbc : b ≤ c) : TaggedPartition b c :=
  ⟨P.size, fun n => upper b (P.point n), fun n => upper b (P.tag n),
    by rw [P.first,upper,ite_eq_left hab], by rw [P.last,upper]; split <;> grind only,
    fun i hi => ⟨(clip_order (P.tag_mem i hi).1 b).2.1,(clip_order (P.tag_mem i hi).2 b).2.1⟩⟩

theorem Fine.cut {a b c δ : Real} {P : TaggedPartition a c} (hP : P.Fine δ) (hab : a ≤ b) (hbc : b ≤ c) :
    (P.cutLeft hab hbc).Fine δ ∧ (P.cutRight hab hbc).Fine δ := by
  have widths (i : Nat) (hi : i < P.size) := (clip_order (IsPreorder.le_trans _ _ _
    (P.tag_mem i hi).1 (P.tag_mem i hi).2) b).2.2
  exact ⟨fun i hi => Preorder.lt_of_le_of_lt (widths i hi).1 (hP i hi),
    fun i hi => Preorder.lt_of_le_of_lt (widths i hi).2 (hP i hi)⟩

theorem norm_sum_le_constOn {a c : Real} (P : TaggedPartition a c) {f : Real → Complex} {B : Real}
    (bound : ∀ t, a ≤ t → t ≤ c → cNorm (f t) ≤ B) : cNorm (P.riemannSum f) ≤ (c-a)*B := by
  let cell := fun i => ofReal (P.point (i+1)-P.point i)*f (P.tag i)
  have prefixNorm (n : Nat) (hn : n ≤ P.size) : cNorm (prefixSum cell n) ≤ (P.point n-P.point 0)*B := by
    induction n with
    | zero => change cNorm 0 ≤ _; rw [cNorm_zero]; grind only
    | succ n ih =>
      have h₀ := ih (by omega)
      have ht := P.tag_mem n (by omega)
      have hw : 0 ≤ P.point (n+1)-P.point n := by grind only
      have hnorm := bound _ (P.tag_range (i := n) (by omega)).1 (P.tag_range (i := n) (by omega)).2
      have hh := OrderedRing.mul_le_mul_of_nonneg_left hnorm hw
      have htri := cNorm_add_le (prefixSum cell n) (cell n)
      dsimp [cell] at htri
      rw [cNorm_mul, cNorm_ofReal_nonneg hw] at htri
      rw [prefixSum]
      change cNorm (prefixSum cell n+cell n) ≤ _
      have he : (P.point n-P.point 0)*B+(P.point (n+1)-P.point n)*B = (P.point (n+1)-P.point 0)*B := by grind only
      exact IsPreorder.le_trans _ _ _ htri (he ▸ OrderedAdd.add_le_add h₀ hh)
  change cNorm (prefixSum cell P.size) ≤ _
  simpa only [P.first,P.last] using prefixNorm P.size (Nat.le_refl _)

theorem sum_cut_error {a b c δ B : Real} (P : TaggedPartition a c) (hab : a ≤ b) (hbc : b ≤ c)
    (hδ : 0 ≤ δ) (hP : P.Fine δ) (hB : 0 ≤ B) {f : Real → Complex}
    (bound : ∀ t, a ≤ t → t ≤ c → cNorm (f t) ≤ B) :
    cNorm (P.riemannSum f-(P.cutLeft hab hbc).riemannSum f-(P.cutRight hab hbc).riemannSum f) ≤ 2*B*δ := by
  let cell := fun (x t y : Real) => ofReal (y-x)*f t
  let A := fun i => cell (P.point i) (P.tag i) (P.point (i+1))
  let L := fun i => cell (lower b (P.point i)) (lower b (P.tag i)) (lower b (P.point (i+1)))
  let U := fun i => cell (upper b (P.point i)) (upper b (P.tag i)) (upper b (P.point (i+1)))
  let e := fun n => prefixSum A n-prefixSum L n-prefixSum U n
  have zcell (t : Real) : cell b t b = 0 := by
    dsimp [cell]; rw [show b-b=0 by grind only]; exact Semiring.zero_mul _
  have step (n : Nat) : e (n+1) = e n + (A n-L n-U n) := by dsimp [e,prefixSum]; grind only
  have hbase : e 0 = 0 := by change (0 : Complex)-0-0 = 0; grind only
  have hpos : 0 ≤ 2*B*δ := OrderedRing.mul_nonneg (by grind only) hδ
  have est (n : Nat) (hn : n ≤ P.size) : cNorm (e n) ≤ 2*B*δ ∧ (P.point n ≤ b → e n=0) := by
    induction n with
    | zero => rw [hbase,cNorm_zero]; exact ⟨hpos,fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨hbnd, hz⟩ := ih (by omega)
      have ht := P.tag_mem n (by omega)
      have htR := P.tag_range (i := n) (by omega)
      rw [step]
      by_cases hleft : P.point (n+1) ≤ b
      · have hl : A n-L n-U n=0 := by
          dsimp only [A,L,U,lower,upper]
          simp only [ite_eq_left hleft, ite_eq_left (show P.tag n ≤ b by grind only),
            ite_eq_left (show P.point n ≤ b by grind only), zcell]
          grind only
        rw [hl, Semiring.add_zero, hz (by grind only), cNorm_zero]
        exact ⟨hpos,fun _ => rfl⟩
      by_cases hright : b ≤ P.point n
      · have right (x : Real) (hx : b ≤ x) : lower b x=b ∧ upper b x=x := by
          dsimp [lower,upper]; split <;> grind only
        have rx := right _ hright
        have rt := right (P.tag n) (by grind only)
        have ry := right (P.point (n+1)) (by grind only)
        have hr : A n-L n-U n=0 := by
          dsimp only [A,L,U]; rw [rx.1,rt.1,ry.1,zcell,rx.2,rt.2,ry.2]; grind only
        rw [hr, Semiring.add_zero]; exact ⟨hbnd,fun hh => False.elim (hleft hh)⟩
      · have hw : 0 ≤ P.point (n+1)-P.point n := by grind only
        have hx : P.point n ≤ b := by grind only
        have htbound := bound _ htR.1 htR.2
        have hbnd' := bound b hab hbc
        have wl : 0 ≤ b-P.point n := by grind only
        have wu : 0 ≤ P.point (n+1)-b := by grind only
        have htip : a ≤ lower b (P.tag n) ∧ lower b (P.tag n) ≤ c ∧
            a ≤ upper b (P.tag n) ∧ upper b (P.tag n) ≤ c := by dsimp [lower,upper]; split <;> grind only
        have hA := OrderedRing.mul_le_mul_of_nonneg_left htbound hw
        have hL := OrderedRing.mul_le_mul_of_nonneg_left (bound _ htip.1 htip.2.1) wl
        have hU := OrderedRing.mul_le_mul_of_nonneg_left (bound _ htip.2.2.1 htip.2.2.2) wu
        have tri₁ := cNorm_add_le (A n) (-(L n))
        have tri₂ := cNorm_add_le (A n-L n) (-(U n))
        rw [← Ring.sub_eq_add_neg, cNorm_neg] at tri₁ tri₂
        have nA : cNorm (A n) = (P.point (n+1)-P.point n)*cNorm (f (P.tag n)) := by
          dsimp [A,cell]; rw [cNorm_mul,cNorm_ofReal_nonneg hw]
        have nL : cNorm (L n) = (b-P.point n)*cNorm (f (lower b (P.tag n))) := by
          dsimp only [L,cell,lower]; rw [ite_eq_left hx, ite_eq_right hleft,cNorm_mul,cNorm_ofReal_nonneg wl]
        have nU : cNorm (U n) = (P.point (n+1)-b)*cNorm (f (upper b (P.tag n))) := by
          dsimp only [U,cell,upper]; rw [ite_eq_left hx, ite_eq_right hleft,cNorm_mul,cNorm_ofReal_nonneg wu]
        rw [nA,nL] at tri₁
        rw [nU] at tri₂
        have hd := OrderedRing.mul_le_mul_of_nonneg_right (show P.point (n+1)-P.point n ≤ δ by
          have := hP n (by omega); grind only) hB
        rw [hz hx,AddCommMonoid.zero_add]
        exact ⟨by grind only,fun hh => False.elim (hleft hh)⟩
  exact (est P.size (Nat.le_refl _)).1

end RH.GRH.TaggedPartition

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

/-- Change a single tag while retaining all points and widths. -/
def TaggedPartition.retag {a b : Real} (P : TaggedPartition a b) (j : Nat) (x : Real)
    (hl : P.point j ≤ x) (hr : x ≤ P.point (j+1)) : TaggedPartition a b :=
  { P with
    tag := fun i => if i=j then x else P.tag i
    tag_mem := fun i hi => by
      split
      next eq => subst i; exact ⟨hl,hr⟩
      next _ => exact P.tag_mem i hi }

theorem TaggedPartition.sum_retag {a b : Real} (P : TaggedPartition a b) {j : Nat} (hj : j < P.size)
    {x : Real} (hl : P.point j ≤ x) (hr : x ≤ P.point (j+1)) (f : Real → Complex) :
    (P.retag j x hl hr).riemannSum f-P.riemannSum f =
      ofReal (P.point (j+1)-P.point j)*(f x-f (P.tag j)) := by
  let w := fun i => ofReal (P.point (i+1)-P.point i)
  let delta := w j*(f x-f (P.tag j))
  have sums (n : Nat) :
      prefixSum (fun i => w i*f (if i=j then x else P.tag i)) n-prefixSum (fun i => w i*f (P.tag i)) n =
      if j<n then delta else 0 := by
    induction n with
    | zero => change (0 : Complex)-0=ite _ _ _; rw [ite_eq_right (by omega)]; grind only
    | succ n ih =>
      rw [prefixSum, show
        prefixSum (fun i => w i*f (P.tag i)) (n+1)=prefixSum (fun i => w i*f (P.tag i)) n+w n*f (P.tag n) by rfl]
      by_cases eq : n=j
      · subst n; simp only [ite_eq_left (show j<j+1 by omega),ite_eq_right (show ¬j<j by omega)] at *
        dsimp only [delta]; grind only
      · rw [ite_eq_right eq]
        by_cases lt : j<n
        · rw [ite_eq_left lt] at ih
          rw [ite_eq_left (show j<n+1 by omega)]
          grind only
        · rw [ite_eq_right lt] at ih
          rw [ite_eq_right (show ¬j<n+1 by omega)]
          grind only
  have h := sums P.size
  rw [ite_eq_left hj] at h
  exact h

/-- A properly Riemann-integrable function is bounded on the closed interval,
    including its values at the endpoints. -/
theorem HasIntegralOn.bounded {f : Real → Complex} {a b : Real} {I : Complex} (hI : HasIntegralOn f a b I) :
    ∃ B : Real, 0 ≤ B ∧ ∀ x : Real, a ≤ x → x ≤ b → cNorm (f x) ≤ B := by
  obtain ⟨δ,hδ,hclose⟩ := hI.2 1 (by grind only)
  obtain ⟨P,hP⟩ := TaggedPartition.exists_fine hI.1 hδ
  let u := fun i => cNorm (f (P.tag i))+2/(P.point (i+1)-P.point i)
  have finite (n : Nat) : ∃ B : Real, 0 ≤ B ∧ ∀ i, i<n → u i ≤ B := by
    induction n with
    | zero => exact ⟨0,by grind only,fun _ hi => by omega⟩
    | succ n ih =>
      obtain ⟨B,hB,h⟩ := ih
      by_cases le : u n ≤ B
      · exact ⟨B,hB,fun i hi => by by_cases e : i=n; subst i; exact le; exact h i (by omega)⟩
      · exact ⟨u n,by grind only,fun i hi => by by_cases e : i=n; subst i; grind only; have := h i (by omega); grind only⟩
  obtain ⟨B,hB,hu⟩ := finite P.size
  have fa := cNorm_nonneg (f a)
  refine ⟨B+cNorm (f a),by grind only,fun x hax hxb => ?_⟩
  by_cases e : x=a
  · subst x; grind only
  have cross (n : Nat) (hn : x ≤ P.point n) : ∃ j, j<n ∧ P.point j < x ∧ x ≤ P.point (j+1) := by
    induction n with
    | zero => rw [P.first] at hn; exact False.elim (e (by grind only))
    | succ n ih =>
      by_cases before : x ≤ P.point n
      · obtain ⟨j,hj,hl,hr⟩ := ih before; exact ⟨j,by omega,hl,hr⟩
      · exact ⟨n,by omega,by grind only,hn⟩
  obtain ⟨j,hj,hl,hr⟩ := cross P.size (by rwa [P.last])
  let Q := P.retag j x (Preorder.le_of_lt hl) hr
  have hnP := hclose P hP
  have hnQ := hclose Q hP
  have htri := cNorm_add_le (Q.riemannSum f-I) (-(P.riemannSum f-I))
  rw [show Q.riemannSum f-I+ -(P.riemannSum f-I) = Q.riemannSum f-P.riemannSum f by grind only,cNorm_neg] at htri
  have sub := P.sum_retag hj (Preorder.le_of_lt hl) hr f
  change Q.riemannSum f-P.riemannSum f=_ at sub
  let w := P.point (j+1)-P.point j
  have wp : 0 < w := by dsimp [w]; grind only
  rw [sub,cNorm_mul,cNorm_ofReal_nonneg (Preorder.le_of_lt wp)] at htri
  have hd : cNorm (f x-f (P.tag j)) ≤ 2/w := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right wp).mp
    rw [Field.div_mul_cancel (show w ≠ 0 by grind only)]
    change w*cNorm (f x-f (P.tag j)) ≤ _ at htri
    grind only
  have norm := cNorm_add_le (f x-f (P.tag j)) (f (P.tag j))
  rw [show f x-f (P.tag j)+f (P.tag j)=f x by grind only] at norm
  have h := hu j hj
  change cNorm (f (P.tag j))+2/w ≤ B at h
  grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex

private def integralApprox (f : Real → Complex) (a b : Real) (I : Complex) (err : Real) : Prop :=
  ∀ η : Real, 0 < η → ∃ δ : Real, 0 < δ ∧ ∀ P : TaggedPartition a b,
    P.Fine δ → cNorm (P.riemannSum f-I) ≤ err+η

private theorem integralApprox.join {f : Real → Complex} {a b c B e₁ e₂ : Real} {I J : Complex}
    (hab : a ≤ b) (hbc : b ≤ c) (hB : 0 ≤ B)
    (bound : ∀ t, a ≤ t → t ≤ c → cNorm (f t) ≤ B)
    (left : integralApprox f a b I e₁) (right : integralApprox f b c J e₂) :
    integralApprox f a c (I+J) (e₁+e₂) := by
  intro η hη
  have η₃ : 0 < η/3 := by grind only
  obtain ⟨l,hl,hL⟩ := left _ η₃
  obtain ⟨r,hr,hR⟩ := right _ η₃
  obtain ⟨d,hd,hdl,hdr⟩ := common_radius hl hr
  obtain ⟨hη',hscale⟩ := scale_tolerance_choice (show 0 ≤ 2*B by grind only) η₃
  obtain ⟨δ,hδ,hδd,hδb⟩ := common_radius hd hη'
  refine ⟨δ,hδ,fun P hP => ?_⟩
  let L := P.cutLeft hab hbc
  let R := P.cutRight hab hbc
  have fine := hP.cut hab hbc
  have lerr := hL L (fun i hi => by have := fine.1 i hi; grind only)
  have rerr := hR R (fun i hi => by have := fine.2 i hi; grind only)
  have cerr := P.sum_cut_error hab hbc (Preorder.le_of_lt hδ) hP hB bound
  have boundScale := OrderedRing.mul_le_mul_of_nonneg_right hδb (show 0 ≤ 2*B by grind only)
  have h₁ := cNorm_add_le (L.riemannSum f-I) (R.riemannSum f-J)
  have h₂ := cNorm_add_le (P.riemannSum f-L.riemannSum f-R.riemannSum f)
    ((L.riemannSum f-I)+(R.riemannSum f-J))
  rw [show (P.riemannSum f-L.riemannSum f-R.riemannSum f)+((L.riemannSum f-I)+(R.riemannSum f-J)) =
    P.riemannSum f-(I+J) by grind only] at h₂
  change cNorm (P.riemannSum f-L.riemannSum f-R.riemannSum f) ≤ 2*B*δ at cerr
  grind only

private theorem integralApprox.exists_of_arbitrarily_small {a b : Real} (hab : a ≤ b) {f : Real → Complex}
    (approx : ∀ ε : Real, 0 < ε → ∃ I, integralApprox f a b I ε) :
    ∃ z, HasIntegralOn f a b z := by
  let B := {d : Real // 0 < d}
  let mem := fun (d : B) (p : TaggedPartition a b) => p.Fine d.val
  have point (d : B) : ∃ p, mem d p := TaggedPartition.exists_fine hab d.property
  have meet (x y : B) : ∃ z : B, ∀ p, mem z p → mem x p ∧ mem y p := by
    obtain ⟨z,hz,hzx,hzy⟩ := common_radius x.property y.property
    exact ⟨⟨z,hz⟩,fun p h => ⟨fun i hi => by have := h i hi; grind only,
      fun i hi => by have := h i hi; grind only⟩⟩
  obtain ⟨z,hz⟩ := cauchy_family_limit (fun p : TaggedPartition a b => p.riemannSum f) mem point meet
    (fun ε he => by
      have hp : 0 < ε/5 := by grind only
      obtain ⟨I,hI⟩ := approx _ hp
      obtain ⟨d,hd,h⟩ := hI _ hp
      refine ⟨⟨d,hd⟩,fun P Q hP hQ => ?_⟩
      have p := h P hP
      have q := h Q hQ
      have htri := cNorm_add_le (P.riemannSum f-I) (-(Q.riemannSum f-I))
      rw [show P.riemannSum f-I+ -(Q.riemannSum f-I)=P.riemannSum f-Q.riemannSum f by grind only,cNorm_neg] at htri
      grind only)
  exact ⟨z,hab,fun ε he => by obtain ⟨d,hd⟩ := hz ε he; exact ⟨d.val,d.property,hd⟩⟩

/-- A bounded locally Riemann-integrable function remains integrable under a
    bounded uniformly continuous weight on a compact interval. -/
theorem integrableOn_mul_of_uniformlyContinuous {a b A B : Real} (hab : a ≤ b) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {F H : Real → Complex}
    (localInt : ∀ u v, a ≤ u → u ≤ v → v ≤ b → ∃ I, HasIntegralOn F u v I)
    (boundF : ∀ t, a ≤ t → t ≤ b → cNorm (F t) ≤ A)
    (boundH : ∀ t, a ≤ t → t ≤ b → cNorm (H t) ≤ B)
    (cont : ∀ η : Real, 0 < η → ∃ δ : Real, 0 < δ ∧ ∀ u v : Real,
      a ≤ u → u ≤ v → v ≤ b → v-u < δ → cNorm (H v-H u) ≤ η) :
    ∃ I, HasIntegralOn (fun t => H t*F t) a b I := by
  let f := fun t => H t*F t
  have hBA := OrderedRing.mul_nonneg hB hA
  have hbound (t : Real) (ht : a ≤ t) (ht' : t ≤ b) : cNorm (f t) ≤ B*A := by
    rw [show f t=H t*F t by rfl, cNorm_mul]
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (boundH t ht ht') (cNorm_nonneg (F t))
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left (boundF t ht ht') hB
    grind only
  apply integralApprox.exists_of_arbitrarily_small hab
  intro ε he
  obtain ⟨hα,hwidth⟩ := scale_tolerance_choice (show 0 ≤ b-a by grind only) he
  let α := ε/(b-a+1)
  obtain ⟨hη,hcoef⟩ := scale_tolerance_choice hA hα
  obtain ⟨d,hd,hvar⟩ := cont _ hη
  obtain ⟨Q,hQ⟩ := TaggedPartition.exists_fine hab hd
  have approxCell (n : Nat) (hn : n < Q.size) : ∃ I,
      integralApprox f (Q.point n) (Q.point (n+1)) I ((Q.point (n+1)-Q.point n)*α) := by
    let u := Q.point n
    let v := Q.point (n+1)
    have hu : a ≤ u := by have h := Q.point_mono (j := 0) (k := n) (by omega) (by omega); rwa [Q.first] at h
    have hv : v ≤ b := by have h := Q.point_mono (j := n+1) (k := Q.size) (by omega) (by omega); rwa [Q.last] at h
    have huv : u ≤ v := Q.point_mono (j := n) (k := n+1) (by omega) (by omega)
    obtain ⟨J,hJ⟩ := localInt u v hu huv hv
    let ref := fun t => H u*F t
    let diff := fun t => f t - ref t
    have hRef : HasIntegralOn ref u v (H u*J) := hJ.mul_left _
    have error (t : Real) (hut : u ≤ t) (htv : t ≤ v) : cNorm (diff t) ≤ α := by
      have hdiff := hvar u t hu hut (by grind only) (by have h := hQ n hn; change v-u < d at h; grind only)
      rw [show diff t=(H t-H u)*F t by dsimp [diff,f,ref]; grind only,cNorm_mul]
      have hh := OrderedRing.mul_le_mul_of_nonneg_right hdiff (cNorm_nonneg (F t))
      have hF := boundF t (by grind only) (by grind only)
      have h' := OrderedRing.mul_le_mul_of_nonneg_left hF (Preorder.le_of_lt hη)
      grind only
    refine ⟨H u*J, fun τ hτ => ?_⟩
    obtain ⟨δ,hδ,hnear⟩ := hRef.2 _ hτ
    refine ⟨δ,hδ,fun P hP => ?_⟩
    have herr := P.norm_sum_le_constOn error
    have hr := hnear P hP
    have heq : (fun t => diff t + ref t) = f := by funext t; dsimp only [diff]; grind only
    have sum := P.sum_add diff ref
    rw [heq] at sum
    have tri := cNorm_add_le (P.riemannSum diff) (P.riemannSum ref-H u*J)
    rw [sum,show P.riemannSum diff+P.riemannSum ref-H u*J = P.riemannSum diff+(P.riemannSum ref-H u*J) by grind only]
    grind only
  have accum (n : Nat) (hn : n ≤ Q.size) : ∃ I, integralApprox f a (Q.point n) I ((Q.point n-a)*α) := by
    induction n with
    | zero =>
      rw [Q.first]
      refine ⟨0,fun τ hτ => ⟨1,by grind only,fun P _ => ?_⟩⟩
      have h := P.norm_sum_le_constOn (fun t ht ht' => hbound t ht (by grind only))
      rw [show P.riemannSum f-0=P.riemannSum f by grind only]
      grind only
    | succ n ih =>
      obtain ⟨I,hI⟩ := ih (by omega)
      obtain ⟨J,hJ⟩ := approxCell n (by omega)
      have hx : a ≤ Q.point n := by have h := Q.point_mono (j := 0) (k := n) (by omega) (by omega); rwa [Q.first] at h
      have hy : Q.point n ≤ Q.point (n+1) := Q.point_mono (by omega) (by omega)
      have hv : Q.point (n+1) ≤ b := by have h := Q.point_mono (j := n+1) (k := Q.size) (by omega) (by omega); rwa [Q.last] at h
      have h := integralApprox.join hx hy hBA (fun t ht ht' => hbound t ht (by grind only)) hI hJ
      rw [show (Q.point n-a)*α+(Q.point (n+1)-Q.point n)*α=(Q.point (n+1)-a)*α by grind only] at h
      exact ⟨I+J,h⟩
  obtain ⟨I,hI⟩ := accum Q.size (Nat.le_refl _)
  rw [Q.last] at hI
  refine ⟨I,fun η hη' => ?_⟩
  obtain ⟨δ,hδ,hd'⟩ := hI η hη'
  refine ⟨δ,hδ,fun P hP => ?_⟩
  have h := hd' P hP
  change α*(b-a)<ε at hwidth
  grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

/-- A global quadratic remainder, exponentially weighted in the increment. -/
theorem Complex.exp_sub_linear_le {z : Complex} :
    cNorm (exp z-(1+z)) ≤ 3*(cNorm z)^2*Real.exp (cNorm z) := by
  let r := cNorm z
  let e := Real.exp r
  have hr : 0 ≤ r := cNorm_nonneg z
  have he : 1+r ≤ e := Real.add_one_le_exp_of_nonneg hr
  have hr2 : 0 ≤ r^2 := OrderedRing.sq_nonneg
  change cNorm (exp z-(1+z)) ≤ 3*r^2*e
  by_cases hsmall : r ≤ 1
  · have h := exp_sub_linear_le_sq hsmall
    have hh := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ 3*e by grind only) hr2
    change cNorm (exp z-(1+z)) ≤ r^2 at h
    rw [Semiring.one_mul, show 3*e*r^2 = 3*r^2*e by grind only] at hh
    exact IsPreorder.le_trans _ _ _ h hh
  · have hnorm : cNorm (exp z) ≤ e := by
      rw [cNorm_exp]; exact Real.exp_mono (coordinates_le_cNorm z).1.2
    have hsum := cNorm_add_le (1 : Complex) z
    rw [cNorm_one] at hsum
    have htri := cNorm_add_le (exp z) (-(1+z))
    rw [← Ring.sub_eq_add_neg, cNorm_neg] at htri
    have hrone : 1 ≤ r^2 := by
      have h := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ r by grind only) hr
      grind only
    have hh := OrderedRing.mul_le_mul_of_nonneg_right hrone (show 0 ≤ e by grind only)
    change cNorm (1+z) ≤ 1+r at hsum
    grind only

/-- The sign and translation agree with Landau's transform E(v) exp((1−s)v). -/
noncomputable def laplaceMomentKernel (E : Real → Real) (k : Nat) (s : Complex) (v : Real) : Complex :=
  (-ofReal v)^k * ofReal (E v) * exp ((1-s)*ofReal v)

private theorem laplace_kernel_remainder {E : Real → Real} {C : Real} (hC : 0 ≤ C)
    (growth : ∀ v, 0 ≤ v → Real.abs (E v) ≤ C*Real.exp v)
    {s h : Complex} (small : cNorm h ≤ (s.re-2)/2)
    (k : Nat) {v : Real} (hv : 0 ≤ v) :
    cNorm (laplaceMomentKernel E k (s+h) v - laplaceMomentKernel E k s v -
      h * laplaceMomentKernel E (k+1) s v) ≤
      (3*C*(cNorm h)^2) * (v^(k+2) * Real.exp (-((s.re-2)/2*v))) := by
  let x := ofReal v
  let w := -(h*x)
  let b := exp ((1-s)*x)
  have shift : exp ((1-(s+h))*x) = b*exp w := by
    dsimp [b,w]; rw [← exp_add, show (1-s)*x+ -(h*x)=(1-(s+h))*x by grind only]
  have eq : laplaceMomentKernel E k (s+h) v - laplaceMomentKernel E k s v -
      h * laplaceMomentKernel E (k+1) s v =
      ((-x)^k * ofReal (E v) * b) * (exp w-(1+w)) := by
    dsimp only [laplaceMomentKernel]
    change (-x)^k*ofReal (E v)*exp ((1-(s+h))*x)-(-x)^k*ofReal (E v)*b-
      h*((-x)^(k+1)*ofReal (E v)*b)=_
    rw [shift, Semiring.pow_succ]
    dsimp only [w]
    grind only
  have normB : cNorm b = Real.exp ((1-s.re)*v) := by
    dsimp [b,x]; rw [cNorm_exp, show ((1-s)*ofReal v).re=(1-s.re)*v by ton_prove]
  have normW : cNorm w = cNorm h*v := by
    dsimp [w,x]; rw [cNorm_neg, cNorm_mul, cNorm_ofReal_nonneg hv]
  have normX : cNorm (-x) = v := by rw [cNorm_neg]; exact cNorm_ofReal_nonneg hv
  have wbound := Complex.exp_sub_linear_le (z := w)
  rw [normW] at wbound
  rw [eq, cNorm_mul, cNorm_mul, cNorm_mul, cNorm_pow, normX, cNorm_ofReal, normB]
  have vp : 0 ≤ v^k := by
    clear eq
    induction k with
    | zero => rw [Semiring.pow_zero]; grind only
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hv
  have ht := OrderedRing.mul_le_mul_of_nonneg_left (growth v hv) vp
  have hlin := OrderedRing.mul_le_mul_of_nonneg_right ht (show 0 ≤ Real.exp ((1-s.re)*v) by
    have := Real.exp_pos ((1-s.re)*v); grind only)
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hlin (cNorm_nonneg (exp w-(1+w)))
  have bound0 := OrderedRing.mul_nonneg vp (OrderedRing.mul_nonneg hC (Preorder.le_of_lt (Real.exp_pos v)))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left wbound
    (OrderedRing.mul_nonneg bound0 (Preorder.le_of_lt (Real.exp_pos ((1-s.re)*v))))
  have rewriteExp : Real.exp v*Real.exp ((1-s.re)*v)*Real.exp (cNorm h*v) =
      Real.exp ((2-s.re+cNorm h)*v) := by
    rw [← Real.exp_add, ← Real.exp_add, show v+(1-s.re)*v+cNorm h*v=(2-s.re+cNorm h)*v by grind only]
  have compare := OrderedRing.mul_le_mul_of_nonneg_right
    (show 2-s.re+cNorm h ≤ -(s.re-2)/2 by grind only) hv
  have expLe := Real.exp_mono compare
  rw [show (-(s.re-2)/2)*v = -((s.re-2)/2*v) by grind only] at expLe
  have coefN := OrderedRing.mul_nonneg (show 0 ≤ 3*C by grind only) (OrderedRing.sq_nonneg (a := cNorm h))
  have v2 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg vp hv) hv
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left expLe (OrderedRing.mul_nonneg coefN v2)
  rw [show v^(k+2) = v^k*v*v by rw [Semiring.pow_succ, Semiring.pow_succ]]
  apply IsPreorder.le_trans _ _ _ h₁
  apply IsPreorder.le_trans _ _ _ h₂
  rw [show v^k*(C*Real.exp v)*Real.exp ((1-s.re)*v)*(3*(cNorm h*v)^2*Real.exp (cNorm h*v)) =
    (3*C*(cNorm h)^2 * (v^k*v*v)) * (Real.exp v*Real.exp ((1-s.re)*v)*Real.exp (cNorm h*v)) by grind only,
    rewriteExp]
  simpa only [Semiring.mul_assoc] using h₃

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

/-- Riemann integrability on every compact subinterval of the positive half-line. -/
def LocallyIntegrableIoi (f : Real → Complex) : Prop :=
  ∀ a b : Real, 0 < a → a ≤ b → ∃ I, HasIntegralOn f a b I

theorem Complex.exp_ofReal (x : Real) : exp (ofReal x) = ofReal (Real.exp x) := by
  rw [← expSeriesSum_eq_exp, expSeriesSum_ofReal]

private theorem integrable_real_laplace {c : Real} (hc : 0 < c) (k : Nat) :
    IntegrableIoi (fun v => ofReal (v^k*Real.exp (-(c*v)))) := by
  have h := hasIntegralIoi_laplace_pow (s := ofReal c) hc k
  have eq : (fun v : Real => (ofReal v)^k * exp (-(ofReal c*ofReal v))) =
      (fun v => ofReal (v^k*Real.exp (-(c*v)))) := by
    funext v
    rw [show -(ofReal c*ofReal v)=ofReal (-(c*v)) by ton_prove, exp_ofReal, ofReal_mul, ofReal_pow]
  rw [eq] at h
  exact ⟨_,h⟩

/-- On Re(s)>2 the exponential growth bound makes every signed Laplace moment integrable. -/
theorem integrable_laplaceMomentKernel {E : Real → Real} {C : Real} (hC : 0 ≤ C)
    (regular : LocallyIntegrableIoi (fun v => ofReal (E v)))
    (growth : ∀ v, 0 ≤ v → Real.abs (E v) ≤ C*Real.exp v)
    {s : Complex} (hs : 2 < s.re) (k : Nat) : IntegrableIoi (laplaceMomentKernel E k s) := by
  let S := s-1
  have hS : 0 < S.re := by rw [show S.re=s.re-1 by dsimp [S]; ton_prove]; grind only
  let P := fun v : Real => (ofReal v)^k*exp (-(S*ofReal v))
  have sign (v : Real) : laplaceMomentKernel E k s v = ((-1 : Complex)^k)*(P v*ofReal (E v)) := by
    dsimp only [laplaceMomentKernel,P,S]
    rw [show -ofReal v=(-1)*ofReal v by grind only, CommSemiring.mul_pow,
      show (1-s)*ofReal v= -((s-1)*ofReal v) by grind only]
    grind only
  have proper (a b : Real) (ha : 0 < a) (hab : a ≤ b) : ∃ I, HasIntegralOn (laplaceMomentKernel E k s) a b I := by
    obtain ⟨⟨B,hB,hbounds⟩,hder⟩ := bounded_uniformDerivOn_laplace_pow hS a b (Preorder.le_of_lt ha) hab k
    let A := C*Real.exp b
    have hA : 0 ≤ A := OrderedRing.mul_nonneg hC (Preorder.le_of_lt (Real.exp_pos b))
    obtain ⟨I,hI⟩ := integrableOn_mul_of_uniformlyContinuous (H := P) hab hA hB
      (fun u v hau huv _ => regular u v (by grind only) huv)
      (fun t hat htb => by
        rw [cNorm_ofReal]
        have h := growth t (by grind only)
        have h' := OrderedRing.mul_le_mul_of_nonneg_left (Real.exp_mono htb) hC
        exact IsPreorder.le_trans _ _ _ h h')
      (fun t hat htb => (hbounds t hat htb).1) (by
        intro η hη
        have hb1 : 0 ≤ B+1 := by grind only
        obtain ⟨hδ,hscale⟩ := scale_tolerance_choice hb1 hη
        obtain ⟨D,hD,h⟩ := hder 1 (by grind only)
        obtain ⟨δ,hd,hδD,hδs⟩ := common_radius hD hδ
        refine ⟨δ,hd,fun u v hau huv hvb hdist => ?_⟩
        let d := v-u
        let q := (k : Complex)*(ofReal u)^(k-1)*exp (-(S*ofReal u))-S*P u
        have hd0 : 0 ≤ d := by dsimp [d]; grind only
        have hq : cNorm q ≤ B := by
          have hq := (hbounds u hau (by grind only)).2
          simpa only [q,P,Semiring.mul_assoc] using hq
        have hdiff := h u v hau (by grind only) (by grind only) hvb
          (by rw [Real.abs_of_nonneg hd0]; grind only)
        have hdiff' : cNorm (P v-P u-ofReal d*q) ≤ d := by
          simpa only [Real.abs_of_nonneg hd0,Semiring.one_mul,q,P,d,Semiring.mul_assoc] using hdiff
        have htri := cNorm_add_le (P v-P u-ofReal d*q) (ofReal d*q)
        rw [show P v-P u-ofReal d*q+ofReal d*q=P v-P u by grind only,cNorm_mul,cNorm_ofReal_nonneg hd0] at htri
        have hh := OrderedRing.mul_le_mul_of_nonneg_left hq hd0
        have hds := OrderedRing.mul_le_mul_of_nonneg_right (show d ≤ η/(B+1+1) by dsimp [d]; grind only) hb1
        have step : cNorm (P v-P u) ≤ d*(B+1) := by grind only
        grind only)
    have scaled := hI.mul_left ((-1 : Complex)^k)
    have eq := funext sign
    rw [← eq] at scaled
    exact ⟨_,scaled⟩
  let c := s.re-2
  have hc : 0 < c := by dsimp [c]; grind only
  obtain ⟨G,hG⟩ := integrable_real_laplace hc k
  have scaledG := hG.mul_left (ofReal C)
  have eq : (fun t => ofReal C * ofReal (t^k*Real.exp (-(c*t)))) =
      (fun t => ofReal (C*(t^k*Real.exp (-(c*t))))) := by funext t; exact (ofReal_mul C _).symm
  rw [eq] at scaledG
  apply integrableIoi_of_dominated proper ⟨_,scaledG⟩
  intro v hv
  have hv0 := Preorder.le_of_lt hv
  have vp := Preorder.le_of_lt (Real.pow_pos_of_pos hv k)
  rw [laplaceMomentKernel,cNorm_mul,cNorm_mul,cNorm_pow,cNorm_neg,cNorm_ofReal_nonneg hv0,cNorm_ofReal,cNorm_exp,
    show ((1-s)*ofReal v).re=(1-s.re)*v by ton_prove]
  have hbound := OrderedRing.mul_le_mul_of_nonneg_left (growth v hv0) vp
  have h := OrderedRing.mul_le_mul_of_nonneg_right hbound (Preorder.le_of_lt (Real.exp_pos ((1-s.re)*v)))
  have hE : Real.exp v*Real.exp ((1-s.re)*v)=Real.exp (-(c*v)) := by
    rw [← Real.exp_add,show v+(1-s.re)*v= -(c*v) by dsimp [c]; grind only]
  rw [show v^k*(C*Real.exp v)*Real.exp ((1-s.re)*v)=C*(v^k*(Real.exp v*Real.exp ((1-s.re)*v))) by grind only,hE] at h
  exact h

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

/-- Differentiating one signed Laplace moment inserts one further factor of −v. -/
theorem hasDerivAt_laplaceMoment {E : Real → Real} {C : Real} (hC : 0 ≤ C)
    (regular : LocallyIntegrableIoi (fun v => ofReal (E v)))
    (growth : ∀ v, 0 ≤ v → Real.abs (E v) ≤ C*Real.exp v)
    {s : Complex} (hs : 2 < s.re) (k : Nat) :
    HasDerivAt (fun z => intIoi (laplaceMomentKernel E k z)) (intIoi (laplaceMomentKernel E (k+1) s)) s := by
  let d := (s.re-2)/2
  have hd : 0 < d := by dsimp [d]; grind only
  let g := fun t : Real => t^(k+2)*Real.exp (-(d*t))
  obtain ⟨G,hG⟩ := integrable_real_laplace hd (k+2)
  have gnn (t : Real) (ht : 0 < t) : 0 ≤ g t :=
    Preorder.le_of_lt (OrderedRing.mul_pos (Real.pow_pos_of_pos ht _) (Real.exp_pos _))
  have hG0 : 0 ≤ G.re := by
    have h := intIoi_nonneg (show IntegrableIoi (fun t => ofReal (g t)) from ⟨G,hG⟩) gnn
    rwa [hG.intIoi_eq] at h
  let A := 3*C*G.re
  have hA : 0 ≤ A := OrderedRing.mul_nonneg (show 0 ≤ 3*C by grind only) hG0
  have moment (z : Complex) (hz : 2 < z.re) (n : Nat) :
      HasIntegralIoi (laplaceMomentKernel E n z) (intIoi (laplaceMomentKernel E n z)) := by
    obtain ⟨I,hI⟩ := integrable_laplaceMomentKernel hC regular growth hz n
    rwa [hI.intIoi_eq]
  intro ε he
  obtain ⟨hη,hηA⟩ := scale_tolerance_choice hA he
  obtain ⟨δ,hδ,hδd,hδη⟩ := common_radius hd hη
  refine ⟨δ,hδ,fun h hn hsmall => ?_⟩
  have hr : 0 < cNorm h := by
    have := cNorm_nonneg h; have := (cNorm_eq_zero_iff h).mp; grind only
  have shifted : 2 < (s+h).re := by
    rw [add_re]; have := (coordinates_le_cNorm h).1.1; dsimp [d] at hδd; grind only
  let F := fun (n : Nat) (z : Complex) => intIoi (laplaceMomentKernel E n z)
  let residual := F k (s+h)-F k s-h*F (k+1) s
  let q := (F k (s+h)-F k s)/h-F (k+1) s
  let β := 3*C*(cNorm h)^2
  have hsum := ((moment (s+h) shifted k).sub (moment s hs k)).sub ((moment s hs (k+1)).mul_left h)
  have major := hG.mul_left (ofReal β)
  have eq : (fun t => ofReal β*ofReal (g t)) = (fun t => ofReal (β*g t)) :=
    funext (fun t => (ofReal_mul β (g t)).symm)
  change HasIntegralIoi (fun t => ofReal β*ofReal (g t)) _ at major
  rw [eq] at major
  have integrated := hsum.norm_le_of_bound major (fun t ht =>
    laplace_kernel_remainder hC growth (s := s) (h := h) (by dsimp [d] at hδd; grind only) k (Preorder.le_of_lt ht))
  change cNorm residual ≤ (ofReal β*G).re at integrated
  rw [mul_re,ofReal_re,ofReal_im,Semiring.zero_mul,show β*G.re-0=β*G.re by grind only] at integrated
  have hq : q*h=residual := by
    dsimp only [q,residual]; rw [Ring.sub_eq_add_neg,Semiring.right_distrib,Field.div_mul_cancel hn]; grind only
  have prod := congrArg cNorm hq
  rw [cNorm_mul] at prod
  have hbound : cNorm q ≤ A*cNorm h := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hr).mp
    rw [prod,show A*cNorm h*cNorm h=β*G.re by dsimp only [A,β]; grind only]
    exact integrated
  have hscale := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm h ≤ ε/(A+1) by grind only) hA
  change cNorm q < ε
  grind only

/-- The kth complex derivative of Landau's Laplace transform on Re(s)>2
    equals the integral of E(v)(−v)^k exp((1−s)v). -/
theorem iteratedDeriv_laplace {E : Real → Real} {C : Real}
    (regular : LocallyIntegrableIoi (fun v => ofReal (E v)))
    (growth : ∀ v, 0 ≤ v → Real.abs (E v) ≤ C*Real.exp v)
    {s : Complex} (hs : 2 < s.re) (k : Nat) :
    iteratedDeriv k (fun z => intIoi (fun v => ofReal (E v)*exp ((1-z)*ofReal v))) s =
      intIoi (laplaceMomentKernel E k s) := by
  have hC : 0 ≤ C := by
    have h := growth 0 (by grind only)
    rw [Real.exp_zero, Semiring.mul_one] at h
    exact IsPreorder.le_trans _ _ _ (Real.abs_nonneg (E 0)) h
  let T := fun z => intIoi (fun v => ofReal (E v)*exp ((1-z)*ofReal v))
  change iteratedDeriv k T s = _
  induction k generalizing s with
  | zero =>
    change T s=intIoi _
    apply congrArg intIoi
    funext v
    dsimp only [laplaceMomentKernel]
    simp only [Semiring.pow_zero,Semiring.one_mul]
  | succ k ih =>
    apply HasDerivAt.deriv_eq
    intro ε he
    obtain ⟨r,hr,hquot⟩ := hasDerivAt_laplaceMoment hC regular growth hs k ε he
    obtain ⟨δ,hδ,hδr,hδs⟩ := common_radius hr (show 0 < s.re-2 by grind only)
    refine ⟨δ,hδ,fun h hn hsmall => ?_⟩
    have shifted : 2 < (s+h).re := by rw [add_re]; have := (coordinates_le_cNorm h).1.1; grind only
    rw [ih shifted, ih hs]
    exact hquot h hn (by grind only)

end RH.GRH
#print axioms RH.GRH.laplace_pow
#print axioms RH.GRH.HasIntegralOn.bounded
#print axioms RH.GRH.integrableIoi_of_dominated
#print axioms RH.GRH.integrableOn_mul_of_uniformlyContinuous
#print axioms RH.GRH.integrable_laplaceMomentKernel
#print axioms RH.GRH.hasDerivAt_laplaceMoment
#print axioms RH.GRH.iteratedDeriv_laplace


/-! ## Change of variables for Riemann integrals -/

namespace RH.GRH
open Kernel.Analysis Lean.Grind Std Complex

namespace TaggedPartition

theorem cell_subset {a b : Real} (P : TaggedPartition a b) {i : Nat} (hi : i < P.size) :
    a ≤ P.point i ∧ P.point i ≤ P.tag i ∧ P.tag i ≤ P.point (i+1) ∧ P.point (i+1) ≤ b := by
  have left := P.point_mono (j := 0) (k := i) (by omega) (by omega)
  have right := P.point_mono (j := i+1) (k := P.size) (by omega) (by omega)
  rw [P.first] at left
  rw [P.last] at right
  exact ⟨left, (P.tag_mem i hi).1, (P.tag_mem i hi).2, right⟩

def mapMonotone {a b : Real} (P : TaggedPartition a b) (φ : Real → Real)
    (hφ : ∀ x y, a ≤ x → x ≤ y → y ≤ b → φ x ≤ φ y) : TaggedPartition (φ a) (φ b) where
  size := P.size
  point i := φ (P.point i)
  tag i := φ (P.tag i)
  first := congrArg φ P.first
  last := congrArg φ P.last
  tag_mem i hi := by
    obtain ⟨ha, hu, hv, hb⟩ := P.cell_subset hi
    exact ⟨hφ _ _ ha hu (by grind only), hφ _ _ (by grind only) hv hb⟩

theorem error_sum_le {a b E : Real} (P : TaggedPartition a b) {f g : Nat → Complex}
    (h : ∀ i, i < P.size → cNorm (f i - g i) ≤ E * (P.point (i+1) - P.point i)) :
    cNorm (prefixSum f P.size - prefixSum g P.size) ≤ E*(b-a) := by
  have bound (n : Nat) (hn : n ≤ P.size) :
      cNorm (prefixSum f n - prefixSum g n) ≤ E*(P.point n-P.point 0) := by
    induction n with
    | zero => change cNorm ((0 : Complex)-0) ≤ E*(P.point 0 - P.point 0); rw [show (0 : Complex)-0=0 by grind only, cNorm_zero]; grind only
    | succ n ih =>
      have hp := ih (by omega)
      have hc := h n (by omega)
      have ht := cNorm_add_le (prefixSum f n-prefixSum g n) (f n-g n)
      rw [prefixSum, prefixSum, show prefixSum f n + f n - (prefixSum g n + g n) =
        (prefixSum f n-prefixSum g n) + (f n-g n) by grind only]
      grind only
  simpa only [P.first, P.last] using bound P.size (Nat.le_refl _)

end TaggedPartition

/-- A compact increasing substitution, proved by transporting every tagged partition. -/
theorem HasIntegralOn.comp_monotone {φ d : Real → Real} {f : Real → Complex} {a b L : Real}
    {I : Complex} (hab : a ≤ b) (hL : 0 ≤ L)
    (mono : ∀ x y, a ≤ x → x ≤ y → y ≤ b → φ x ≤ φ y)
    (lip : ∀ x y, a ≤ x → x ≤ y → y ≤ b → φ y - φ x ≤ L*(y-x))
    (diff : HasUniformDerivOn (fun t => ofReal (φ t)) (fun t => ofReal (d t)) a b)
    (integral : HasIntegralOn f (φ a) (φ b) I) :
    HasIntegralOn (fun t => ofReal (d t)*f (φ t)) a b I := by
  obtain ⟨B,hB,hfB⟩ := integral.bounded
  have bounded (t : Real) (hat : a ≤ t) (htb : t ≤ b) : cNorm (f (φ t)) ≤ B :=
    hfB _ (mono _ _ (by grind only) hat htb) (mono _ _ hat htb (by grind only))
  refine ⟨hab, fun ε hε => ?_⟩
  have he : 0 < ε/2 := by grind only
  obtain ⟨r, hr, image⟩ := integral.2 (ε/2) he
  obtain ⟨hρ, hρL⟩ := scale_tolerance_choice hL hr
  obtain ⟨hκ, hκw⟩ := scale_tolerance_choice (show 0 ≤ b-a by grind only) he
  obtain ⟨hη, hηB⟩ := scale_tolerance_choice hB hκ
  obtain ⟨δ, hδ, remainder⟩ := diff _ hη
  obtain ⟨s, hs, hsδ, hsρ⟩ := common_radius hδ hρ
  refine ⟨s, hs, fun P fine => ?_⟩
  let Q := P.mapMonotone φ mono
  have fineQ : Q.Fine r := by
    intro i hi
    change φ (P.point (i+1)) - φ (P.point i) < r
    obtain ⟨ha, hu, hv, hb⟩ := P.cell_subset hi
    have step := lip (P.point i) (P.point (i+1)) ha (by grind only) hb
    have narrow := fine i hi
    have le := OrderedRing.mul_le_mul_of_nonneg_left (show P.point (i+1)-P.point i ≤ r/(L+1) by grind only) hL
    grind only
  let eta := (ε/2/(b-a+1))/(B+1)
  let u := fun i => ofReal (P.point (i+1)-P.point i) * (ofReal (d (P.tag i)) * f (φ (P.tag i)))
  let v := fun i => ofReal (φ (P.point (i+1))-φ (P.point i)) * f (φ (P.tag i))
  have cell (i : Nat) (hi : i < P.size) : cNorm (u i-v i) ≤ (eta*B)*(P.point (i+1)-P.point i) := by
    obtain ⟨ha, hu, hv, hb⟩ := P.cell_subset hi
    have wpos : 0 ≤ P.point (i+1)-P.point i := by grind only
    have err := tagged_cell_error remainder ha hu hv hb (show P.point (i+1)-P.point i < δ by have := fine i hi; grind only)
    let e := ofReal (P.point (i+1)-P.point i) * ofReal (d (P.tag i)) -
      (ofReal (φ (P.point (i+1))) - ofReal (φ (P.point i)))
    have eq : u i-v i = e*f (φ (P.tag i)) := by
      dsimp [e, u, v]
      rw [ofReal_sub (φ (P.point (i+1))) (φ (P.point i))]
      grind only
    rw [eq, cNorm_mul]
    have a₁ := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm e ≤ eta*(P.point (i+1)-P.point i) from err) (cNorm_nonneg (f (φ (P.tag i))))
    have a₂ := OrderedRing.mul_le_mul_of_nonneg_left (bounded (P.tag i) (by grind only) (by grind only))
      (OrderedRing.mul_nonneg (show 0 ≤ eta from by dsimp [eta]; grind only) wpos)
    grind only
  have total := P.error_sum_le cell
  have triangle := cNorm_add_le (prefixSum u P.size-prefixSum v P.size) (prefixSum v P.size-I)
  have im : cNorm (prefixSum v P.size-I) < ε/2 := image Q fineQ
  change cNorm (prefixSum u P.size-I) < ε
  rw [show prefixSum u P.size-prefixSum v P.size + (prefixSum v P.size-I) = prefixSum u P.size-I by grind only] at triangle
  have est := OrderedRing.mul_le_mul_of_nonneg_right (show eta*B ≤ ε/2/(b-a+1) by dsimp [eta]; grind only) (show 0 ≤ b-a by grind only)
  grind only

theorem Real.exp_secant_le {u v b : Real} (huv : u ≤ v) (hvb : v ≤ b) :
    Real.exp v-Real.exp u ≤ Real.exp b*(v-u) := by
  have hu := Real.add_one_le_exp (u-v)
  have ht := OrderedRing.mul_le_mul_of_nonneg_left hu (show 0 ≤ Real.exp v by have := Real.exp_pos v; grind only)
  rw [← Real.exp_add, show v+(u-v)=u by grind only] at ht
  have hm := OrderedRing.mul_le_mul_of_nonneg_right (Real.exp_mono hvb) (show 0 ≤ v-u by grind only)
  grind only

theorem Real.exp_uniform_deriv (a b : Real) :
    HasUniformDerivOn (fun t => ofReal (Real.exp t)) (fun t => ofReal (Real.exp t)) a b := by
  intro η hη
  have hb : 0 ≤ Real.exp b := by have := Real.exp_pos b; grind only
  obtain ⟨hρ, hbound⟩ := scale_tolerance_choice hb hη
  obtain ⟨δ, hδ, hd1, hdρ⟩ := common_radius (show (0 : Real)<1 by grind only) hρ
  refine ⟨δ, hδ, fun x y _ hxb _ _ small => ?_⟩
  let d := y-x
  let r := Real.abs d
  have hr : 0 ≤ r := Real.abs_nonneg d
  have he (v : Real) : Complex.exp (ofReal v) = ofReal (Real.exp v) := by
    rw [← Complex.expSeriesSum_eq_exp, Complex.expSeriesSum_ofReal]
  have normd : cNorm (ofReal d) = r := cNorm_ofReal d
  have hrem := Complex.exp_sub_linear_le_sq (z := ofReal d) (by rw [normd]; change Real.abs (y-x) ≤ 1; grind only)
  rw [he, normd] at hrem
  have prod : ofReal (Real.exp y) = ofReal (Real.exp x) * ofReal (Real.exp d) := by
    rw [← ofReal_mul, ← Real.exp_add, show x+d=y by dsimp [d]; grind only]
  change cNorm (ofReal (Real.exp y)-ofReal (Real.exp x)-ofReal d*ofReal (Real.exp x)) ≤ η*r
  rw [prod, show ofReal (Real.exp x)*ofReal (Real.exp d)-ofReal (Real.exp x)-ofReal d*ofReal (Real.exp x) =
      ofReal (Real.exp x)*(ofReal (Real.exp d)-(1+ofReal d)) by grind only, cNorm_mul,
      cNorm_ofReal_nonneg (by have := Real.exp_pos x; grind only)]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (Real.exp_mono hxb) (cNorm_nonneg (ofReal (Real.exp d)-(1+ofReal d)))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hrem hb
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (show r ≤ η/(Real.exp b+1) by change Real.abs (y-x) ≤ _; grind only) hb
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_right (show Real.exp b*r ≤ η by grind only) hr
  grind only

theorem HasIntegralOn.comp_exp {a b : Real} {f : Real → Complex} {I : Complex}
    (hab : a ≤ b)
    (integral : HasIntegralOn f (Real.exp a) (Real.exp b) I) :
    HasIntegralOn (fun t => ofReal (Real.exp t)*f (Real.exp t)) a b I :=
  integral.comp_monotone hab (by have := Real.exp_pos b; grind only)
    (fun _ _ _ h _ => Real.exp_mono h)
    (fun _ _ _ h k => Real.exp_secant_le h k) (Real.exp_uniform_deriv a b)

def TaggedPartition.negReverse {a b : Real} (P : TaggedPartition a b) : TaggedPartition (-b) (-a) where
  size := P.size
  point i := -P.point (P.size-i)
  tag i := -P.tag (P.size-1-i)
  first := by simp only [Nat.sub_zero, P.last]
  last := by simp only [Nat.sub_self, P.first]
  tag_mem i hi := by
    have ht := P.tag_mem (P.size-1-i) (by omega)
    have h₁ : P.size-i = P.size-1-i+1 := by omega
    have h₂ : P.size-(i+1) = P.size-1-i := by omega
    rw [h₁, h₂]
    grind only

theorem TaggedPartition.Fine.negReverse {a b δ : Real} {P : TaggedPartition a b} (h : P.Fine δ) :
    P.negReverse.Fine δ := by
  intro i hi
  change -P.point (P.size-(i+1)) - -P.point (P.size-i) < δ
  have h₁ : P.size-i = P.size-1-i+1 := by change i<P.size at hi; omega
  have h₂ : P.size-(i+1) = P.size-1-i := by omega
  rw [h₁,h₂]
  have := h (P.size-1-i) (by change i<P.size at hi; omega)
  grind only

theorem TaggedPartition.riemannSum_negReverse {a b : Real} (P : TaggedPartition a b) (f : Real → Complex) :
    P.negReverse.riemannSum f = P.riemannSum (fun t => f (-t)) := by
  let g := fun i : Nat => ofReal (P.point (i+1)-P.point i) * f (-P.tag i)
  change prefixSum (fun i => ofReal (-P.point (P.size-(i+1)) - -P.point (P.size-i)) * f (-P.tag (P.size-1-i))) P.size =
    prefixSum g P.size
  rw [← prefixSum_reverse g P.size]
  apply prefixSum_congr
  intro i hi
  dsimp [g]
  rw [show P.size-i=P.size-1-i+1 by omega, show P.size-(i+1)=P.size-1-i by omega]
  congr 2
  grind only

theorem HasIntegralOn.reflect {a b : Real} {f : Real → Complex} {I : Complex}
    (h : HasIntegralOn f (-b) (-a) I) : HasIntegralOn (fun x => f (-x)) a b I := by
  have hab : a ≤ b := by have := h.1; grind only
  refine ⟨hab, fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hP⟩ := h.2 ε hε
  exact ⟨δ,hδ,fun P fine => by simpa only [P.riemannSum_negReverse] using hP P.negReverse fine.negReverse⟩

law Real.inv_antitone_pos {x y : Real} (hx : 0 < x) (hxy : x ≤ y) : y⁻¹ ≤ x⁻¹

law Real.negative_inv_secant {q x y : Real} (hx : 0 < x) (hy : 0 < y) :
    -(q⁻¹*y⁻¹) - -(q⁻¹*x⁻¹) = (q⁻¹*x⁻¹*y⁻¹)*(y-x)

law Real.negative_inv_remainder {q x y : Real} (hx : 0 < x) (hy : 0 < y) :
    -(q⁻¹*y⁻¹) - -(q⁻¹*x⁻¹) - (y-x)*(q⁻¹*x⁻¹*x⁻¹) =
      -((q⁻¹*x⁻¹*x⁻¹*y⁻¹)*(y-x)^2)

private law mul_mono_positive {x y u v : Real}
    (hx : 0 ≤ x) (hv : 0 ≤ v) (hxy : x ≤ y) (huv : u ≤ v) : x*u ≤ y*v

theorem Real.negative_inv_uniform_deriv {q a : Real} (hq : 0 < q) (ha : 0 < a) (b : Real) :
    HasUniformDerivOn (fun t => ofReal (-(q⁻¹*t⁻¹))) (fun t => ofReal (q⁻¹*t⁻¹*t⁻¹)) a b := by
  intro η hη
  have hqi : 0 ≤ q⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr hq; grind only
  have hai : 0 ≤ a⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr ha; grind only
  let C := q⁻¹*a⁻¹*a⁻¹*a⁻¹
  have hc : 0 ≤ C := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hqi hai) hai) hai
  obtain ⟨hδ,hbound⟩ := scale_tolerance_choice hc hη
  refine ⟨_,hδ,fun x y hax _ hay _ near => ?_⟩
  let r := Real.abs (y-x)
  have hx : 0 < x := by grind only
  have hy : 0 < y := by grind only
  have hxi : 0 ≤ x⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr hx; grind only
  have hyi : 0 ≤ y⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr hy; grind only
  let A := q⁻¹*x⁻¹*x⁻¹*y⁻¹
  have hA : 0 ≤ A := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hqi hxi) hxi) hyi
  have xle := Real.inv_antitone_pos ha hax
  have yle := Real.inv_antitone_pos ha hay
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left xle hqi
  have h₂ := mul_mono_positive (OrderedRing.mul_nonneg hqi hxi) hai h₁ xle
  have hAC : A ≤ C := mul_mono_positive (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hqi hxi) hxi) hai h₂ yle
  have hr : 0 ≤ r := Real.abs_nonneg _
  have hr2 : (y-x)^2 = r*r := by dsimp [r, Real.abs]; split <;> grind only
  have prod := OrderedRing.mul_nonneg hA (OrderedRing.mul_nonneg hr hr)
  have normIdentity : cNorm (ofReal (-(q⁻¹*y⁻¹)) - ofReal (-(q⁻¹*x⁻¹)) - ofReal (y-x)*ofReal (q⁻¹*x⁻¹*x⁻¹)) = A*(r*r) := by
    rw [← ofReal_mul, ← ofReal_sub, ← ofReal_sub, Real.negative_inv_remainder hx hy, hr2, cNorm_ofReal]
    change Real.abs (-(A*(r*r))) = A*(r*r)
    dsimp [Real.abs]; split <;> grind only
  rw [normIdentity]
  have upper := OrderedRing.mul_le_mul_of_nonneg_right hAC (OrderedRing.mul_nonneg hr hr)
  have slope := OrderedRing.mul_le_mul_of_nonneg_left (show r ≤ η/(C+1) by change Real.abs (y-x) ≤ _; grind only) hc
  have final := OrderedRing.mul_le_mul_of_nonneg_right (show C*r ≤ η by grind only) hr
  change A*(r*r) ≤ η*r
  grind only

theorem HasIntegralOn.inv_mul {q a b : Real} {f : Real → Complex} {I : Complex}
    (hq : 0 < q) (ha : 0 < a) (hab : a ≤ b)
    (integral : HasIntegralOn f (q⁻¹*b⁻¹) (q⁻¹*a⁻¹) I) :
    HasIntegralOn (fun t => ofReal (q⁻¹*t⁻¹*t⁻¹)*f (q⁻¹*t⁻¹)) a b I := by
  have hqi : 0 ≤ q⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr hq; grind only
  have hai : 0 ≤ a⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr ha; grind only
  let φ := fun t : Real => -(q⁻¹*t⁻¹)
  let L := q⁻¹*a⁻¹*a⁻¹
  have mono (x y : Real) (hax : a ≤ x) (hxy : x ≤ y) (_ : y ≤ b) : φ x ≤ φ y := by
    have hi := Real.inv_antitone_pos (by grind only : 0 < x) hxy
    have := OrderedRing.mul_le_mul_of_nonneg_left hi hqi
    dsimp [φ]; grind only
  have lip (x y : Real) (hax : a ≤ x) (hxy : x ≤ y) (_ : y ≤ b) : φ y - φ x ≤ L*(y-x) := by
    have hx : 0 < x := by grind only
    have hy : 0 < y := by grind only
    have hxi : 0 ≤ x⁻¹ := by have := Field.IsOrdered.inv_pos_iff.mpr hx; grind only
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left (Real.inv_antitone_pos ha hax) hqi
    have h₂ := mul_mono_positive (OrderedRing.mul_nonneg hqi hxi) hai h₁ (Real.inv_antitone_pos ha (by grind only : a ≤ y))
    change -(q⁻¹*y⁻¹) - -(q⁻¹*x⁻¹) ≤ _
    rw [Real.negative_inv_secant hx hy]
    exact OrderedRing.mul_le_mul_of_nonneg_right h₂ (by grind only)
  have reflected : HasIntegralOn (fun t => f (-t)) (φ a) (φ b) I := by
    apply HasIntegralOn.reflect
    simpa only [φ, AddCommGroup.neg_neg] using integral
  have result := HasIntegralOn.comp_monotone (φ := φ) (d := fun t => q⁻¹*t⁻¹*t⁻¹) (f := fun t => f (-t)) hab (show 0 ≤ L from OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hqi hai) hai)
    mono lip (Real.negative_inv_uniform_deriv hq ha b)
    reflected
  simpa only [φ, AddCommGroup.neg_neg] using result

/-- Convergence of all finite interval integrals as their endpoints tend independently to opposite infinities. -/
def HasIntegralLine (f : Real → Complex) (z : Complex) : Prop :=
  (∀ a b : Real, a ≤ b → ∃ I, HasIntegralOn f a b I) ∧
  ∀ ε : Real, 0 < ε → ∃ l r : Real, l ≤ r ∧ ∀ a b : Real, a ≤ l → r ≤ b →
    ∀ I, HasIntegralOn f a b I → cNorm (I-z) < ε

noncomputable def intLine (f : Real → Complex) : Complex := by
  classical
  exact if h : ∃ z, HasIntegralLine f z then h.choose else 0

theorem HasIntegralLine.unique {f : Real → Complex} {x y : Complex}
    (hx : HasIntegralLine f x) (hy : HasIntegralLine f y) : x = y := by
  by_cases eq : x=y
  · exact eq
  have strict : 0 < cNorm (x-y) := by
    have := cNorm_nonneg (x-y)
    have nz : cNorm (x-y) ≠ 0 := fun h => eq (by have := (cNorm_eq_zero_iff _).mp h; grind only)
    grind only
  let e := cNorm (x-y)/2
  have he : 0 < e := by dsimp [e]; grind only
  obtain ⟨l,r,hl,hx'⟩ := hx.2 e he
  obtain ⟨m,s,hm,hy'⟩ := hy.2 e he
  let a := if l ≤ m then l else m
  let b := if r ≤ s then s else r
  have hal : a ≤ l ∧ a ≤ m := by dsimp [a]; split <;> grind only
  have hrb : r ≤ b ∧ s ≤ b := by dsimp [b]; split <;> grind only
  obtain ⟨I, hI⟩ := hx.1 a b (by grind only)
  have h₁ := hx' a b hal.1 hrb.1 I hI
  have h₂ := hy' a b hal.2 hrb.2 I hI
  have ht := cNorm_add_le (-(I-x)) (I-y)
  rw [show -(I-x)+(I-y)=x-y by grind only, cNorm_neg] at ht
  dsimp [e] at *
  grind only

theorem HasIntegralLine.intLine_eq {f : Real → Complex} {z : Complex}
    (hz : HasIntegralLine f z) : intLine f = z := by
  have h : ∃ z, HasIntegralLine f z := ⟨z,hz⟩
  rw [intLine, dite_eq_left h]
  exact h.choose_spec.unique hz

theorem HasIntegralIoi.comp_exp {f : Real → Complex} {z : Complex} (h : HasIntegralIoi f z) :
    HasIntegralLine (fun t => ofReal (Real.exp t)*f (Real.exp t)) z := by
  have proper (a b : Real) (hab : a≤b) : ∃ I, HasIntegralOn f (Real.exp a) (Real.exp b) I ∧
      HasIntegralOn (fun t => ofReal (Real.exp t)*f (Real.exp t)) a b I := by
    obtain ⟨I,hI⟩ := h.1 _ _ (Real.exp_pos a) (Real.exp_mono hab)
    exact ⟨I,hI,hI.comp_exp hab⟩
  refine ⟨fun a b hab => by obtain ⟨I,_,val⟩ := proper a b hab; exact ⟨I,val⟩, ?_⟩
  intro ε hε
  obtain ⟨r,R,hr,hrR,tail⟩ := h.2 ε hε
  have hR : 0 < R := by grind only
  have logle : Real.log r ≤ Real.log R := by
    by_cases bad : Real.log R < Real.log r
    · have := Real.lt_of_log_lt hR hr bad; grind only
    · grind only
  refine ⟨Real.log r, Real.log R, logle, fun a b ha hb J hJ => ?_⟩
  have hsmall := Real.exp_mono ha
  have hlarge := Real.exp_mono hb
  rw [Real.exp_log hr] at hsmall
  rw [Real.exp_log hR] at hlarge
  obtain ⟨I,hI,transformed⟩ := proper a b (by grind only)
  rw [hJ.unique transformed]
  exact tail _ _ (Real.exp_pos a) hsmall hlarge I hI

/-- Substitution t = exp v sends the full real line onto the positive half-line. -/
theorem integral_comp_exp {f : Real → Complex} (hf : IntegrableIoi f) :
    intLine (fun v => ofReal (Real.exp v) * f (Real.exp v)) = intIoi f := by
  obtain ⟨z,hz⟩ := hf
  exact hz.comp_exp.intLine_eq.trans hz.intIoi_eq.symm

/-- The exponential change of variables on a shifted half-line uses the lower endpoint exp c. -/
theorem HasIntegralIoi.comp_exp_from {f : Real → Complex} {z : Complex} (c : Real)
    (h : HasIntegralIoi (fun t => f (Real.exp c+t)) z) :
    HasIntegralIoi (fun v => ofReal (Real.exp (c+v))*f (Real.exp (c+v))) z := by
  let E := Real.exp c
  let φ := fun v : Real => Real.exp (c+v)-E
  let d := fun v : Real => Real.exp (c+v)
  let F := fun t : Real => f (E+t)
  have pos (v : Real) (hv : 0<v) : 0 < φ v := by
    have := Real.exp_strictMono (show c<c+v by grind only); dsimp [φ,E]; grind only
  have mono {u v : Real} (h : u≤v) : φ u≤φ v := by
    have := Real.exp_mono (show c+u ≤ c+v by grind only); dsimp [φ]; grind only
  have diff (a b : Real) : HasUniformDerivOn (fun t => ofReal (φ t)) (fun t => ofReal (d t)) a b := by
    intro η hη
    obtain ⟨δ,hδ,hD⟩ := Real.exp_uniform_deriv (c+a) (c+b) η hη
    refine ⟨δ,hδ,fun x y hax hxb hay hyb dist => ?_⟩
    have eq : (c+y)-(c+x)=y-x := by grind only
    have hxy := hD (c+x) (c+y) (by grind only) (by grind only) (by grind only) (by grind only) (by rwa [eq])
    rw [eq] at hxy
    dsimp [φ,d]
    rw [ofReal_sub (Real.exp (c+y)) E, ofReal_sub (Real.exp (c+x)) E,
      show ofReal (Real.exp (c+y))-ofReal E - (ofReal (Real.exp (c+x))-ofReal E) =
        ofReal (Real.exp (c+y))-ofReal (Real.exp (c+x)) by grind only]
    exact hxy
  have proper (a b : Real) (ha : 0<a) (hab : a≤b) : ∃ I, HasIntegralOn F (φ a) (φ b) I ∧
      HasIntegralOn (fun v => ofReal (Real.exp (c+v))*f (Real.exp (c+v))) a b I := by
    obtain ⟨I,hI⟩ := h.1 _ _ (pos a ha) (mono hab)
    have change := HasIntegralOn.comp_monotone (φ:=φ) (d:=d) (f:=F) hab
      (show 0≤Real.exp (c+b) by have := Real.exp_pos (c+b); grind only)
      (fun _ _ _ h _ => mono h)
      (fun x y _ hxy hyb => by
        have := Real.exp_secant_le (show c+x≤c+y by grind only) (show c+y≤c+b by grind only)
        dsimp [φ]; grind only)
      (diff a b) hI
    have eq (t : Real) : E+(Real.exp (c+t)-E) = Real.exp (c+t) := by grind only
    exact ⟨I,hI,by simpa only [F,φ,d,eq] using change⟩
  refine ⟨fun a b ha hab => by obtain ⟨I,_,result⟩ := proper a b ha hab; exact ⟨I,result⟩, ?_⟩
  intro ε hε
  obtain ⟨r,R,hr,hrR,tail⟩ := h.2 ε hε
  let ψ := fun y : Real => Real.log (E+y)-c
  have hE : 0 < E := Real.exp_pos c
  have inverse (y : Real) (hy : 0<y) : φ (ψ y) = y := by
    dsimp [φ,ψ]
    rw [show c+(Real.log (E+y)-c)=Real.log (E+y) by grind only, Real.exp_log (show 0<E+y by grind only)]
    grind only
  have hr' : 0 < ψ r := by
    by_cases neg : ψ r ≤ 0
    · have hh := mono neg
      rw [inverse r hr, show φ 0 = 0 by dsimp [φ,E]; rw [Semiring.add_zero]; grind only] at hh
      grind only
    · grind only
  have hR : 0<R := by grind only
  have horder : ψ r ≤ ψ R := by
    by_cases bad : ψ R < ψ r
    · have hh := Real.exp_strictMono (show c+ψ R<c+ψ r by grind only)
      have rev : φ (ψ R)<φ (ψ r) := by dsimp [φ]; grind only
      rw [inverse R hR, inverse r hr] at rev
      grind only
    · grind only
  refine ⟨ψ r,ψ R,hr',horder,fun a b ha har hRb J hJ => ?_⟩
  have small := mono har
  have large := mono hRb
  rw [inverse r hr] at small
  rw [inverse R hR] at large
  obtain ⟨I,hI,transformed⟩ := proper a b ha (by grind only)
  rw [hJ.unique transformed]
  exact tail _ _ (pos a ha) small large I hI

theorem integral_comp_exp_Ioi {f : Real → Complex} (c : Real)
    (hf : IntegrableIoi (fun t => f (Real.exp c+t))) :
    intIoi (fun v => ofReal (Real.exp (c+v))*f (Real.exp (c+v))) =
      intIoi (fun t => f (Real.exp c+t)) := by
  obtain ⟨z,hz⟩ := hf
  exact (hz.comp_exp_from c).intIoi_eq.trans hz.intIoi_eq.symm

theorem HasIntegralIoi.inv_mul {q : Real} {f : Real → Complex} {z : Complex}
    (hq : 0 < q) (hf : HasIntegralIoi f z) :
    HasIntegralIoi (fun t => ofReal (q⁻¹*t⁻¹*t⁻¹) * f (q⁻¹*t⁻¹)) z := by
  let T := fun t : Real => q⁻¹*t⁻¹
  have hqi : 0 < q⁻¹ := Field.IsOrdered.inv_pos_iff.mpr hq
  have pos (t : Real) (ht : 0 < t) : 0 < T t := OrderedRing.mul_pos hqi (Field.IsOrdered.inv_pos_iff.mpr ht)
  have anti {x y : Real} (hx : 0<x) (hxy : x≤y) : T y ≤ T x :=
    OrderedRing.mul_le_mul_of_nonneg_left (Real.inv_antitone_pos hx hxy) (by grind only)
  have reparam (x : Real) : T (T x) = x := by
    dsimp [T]; rw [Field.inv_mul, Field.inv_inv, Field.inv_inv]
    have := Field.mul_inv_cancel (show q ≠ 0 by grind only); grind only
  have proper (a b : Real) (ha : 0<a) (hab : a≤b) : ∃ I, HasIntegralOn f (T b) (T a) I ∧
      HasIntegralOn (fun t => ofReal (q⁻¹*t⁻¹*t⁻¹)*f (q⁻¹*t⁻¹)) a b I := by
    obtain ⟨I,hI⟩ := hf.1 _ _ (pos b (by grind only)) (anti ha hab)
    exact ⟨I,hI,hI.inv_mul hq ha hab⟩
  refine ⟨fun a b ha hab => by obtain ⟨I,_,val⟩ := proper a b ha hab; exact ⟨I,val⟩, ?_⟩
  intro ε hε
  obtain ⟨r,R,hr,hrR,tail⟩ := hf.2 ε hε
  have hR : 0 < R := by grind only
  refine ⟨T R, T r, pos R hR, anti hr hrR, fun a b ha har hRb J hJ => ?_⟩
  have hT₁ := anti (pos r hr) hRb
  have hT₂ := anti ha har
  rw [reparam] at hT₁ hT₂
  have hab : a ≤ b := by have := anti hr hrR; grind only
  obtain ⟨I,hI,transformed⟩ := proper a b ha hab
  rw [hJ.unique transformed]
  exact tail _ _ (pos b (by grind only)) hT₁ hT₂ I hI

/-- The decreasing involution t ↦ 1/(q t) preserves the positive half-line with Jacobian 1/(q t²). -/
theorem integral_inv_mul {q : Real} {f : Real → Complex} (hq : 0 < q) (hf : IntegrableIoi f) :
    intIoi (fun t => ofReal ((q*t^2)⁻¹) * f ((q*t)⁻¹)) = intIoi f := by
  obtain ⟨z,hz⟩ := hf
  simpa only [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, Field.inv_mul, Semiring.mul_assoc]
    using (hz.inv_mul hq).intIoi_eq.trans hz.intIoi_eq.symm

/-- The multiplicative density dt/t is invariant under t ↦ 1/(q t). -/
theorem integral_inv_mul_dlog {q : Real} {f : Real → Complex} (hq : 0 < q)
    (hf : IntegrableIoi (fun t => ofReal t⁻¹ * f t)) :
    intIoi (fun t => ofReal t⁻¹ * f ((q*t)⁻¹)) = intIoi (fun t => ofReal t⁻¹ * f t) := by
  have h := integral_inv_mul hq hf
  have weight (t : Real) : (q*t^2)⁻¹ * ((q*t)⁻¹)⁻¹ = t⁻¹ := by
    rw [Field.inv_inv, Field.inv_mul, Semiring.pow_succ, Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul, Field.inv_mul]
    by_cases ht : t = 0
    · simp only [ht, Field.inv_zero, Semiring.mul_zero]
    · have := Field.mul_inv_cancel (show q ≠ 0 by grind only)
      have := Field.mul_inv_cancel ht
      grind only
  simpa only [← Semiring.mul_assoc, ← ofReal_mul, weight] using h

end RH.GRH

#print axioms RH.GRH.HasIntegralOn.comp_monotone
#print axioms RH.GRH.HasIntegralOn.comp_exp
#print axioms RH.GRH.HasIntegralOn.inv_mul
#print axioms RH.GRH.HasIntegralIoi.comp_exp
#print axioms RH.GRH.HasIntegralIoi.comp_exp_from
#print axioms RH.GRH.HasIntegralIoi.inv_mul
#print axioms RH.GRH.integral_comp_exp
#print axioms RH.GRH.integral_comp_exp_Ioi
#print axioms RH.GRH.integral_inv_mul
#print axioms RH.GRH.integral_inv_mul_dlog

namespace RH.GRH.Real
open Lean.Grind Std

/-- A family of open neighborhoods covering a closed real interval has a finite subcover. -/
theorem finite_subcover_interval {I : Type _} {a b : Real} (hab : a≤b) (U : I → Real → Prop)
    (cover : ∀ t, a≤t → t≤b → ∃ i : I, ∃ d : Real, 0<d ∧ ∀ x, a≤x → x≤b → abs (x-t)<d → U i x) :
    ∃ L : List I, ∀ t, a≤t → t≤b → ∃ i∈L, U i t := by
  let S := fun y : Real => a≤y ∧ y≤b ∧ ∃ L : List I, ∀ t, a≤t → t≤y → ∃ i∈L, U i t
  obtain ⟨i,d,hd,atA⟩ := cover a (IsPreorder.le_refl _) hab
  have sa : S a := by
    refine ⟨IsPreorder.le_refl _,hab,[i],fun t ht ha => ⟨i,List.mem_cons_self ..,atA t ht ?_ ?_⟩⟩
    · grind only
    · apply (abs_lt_iff _ _).mpr; grind only
  obtain ⟨c,upper,least⟩ := exists_isLUB S ⟨a,sa⟩ ⟨b,fun y hy => hy.2.1⟩
  have ac := upper a sa
  have cb := least b (fun y hy => hy.2.1)
  obtain ⟨j,δ,hδ,hj⟩ := cover c ac cb
  have near : ∃ y, S y ∧ c-δ/2<y := by
    apply Classical.byContradiction
    intro no
    have bound : IsUpperBound S (c-δ/2) := by
      intro y hy
      by_cases h : c-δ/2<y
      · exact False.elim (no ⟨y,hy,h⟩)
      · grind only
    have := least _ bound
    grind only
  obtain ⟨y,sy,nearY⟩ := near
  let right := if c+δ/2≤b then c+δ/2 else b
  have ends : c≤right ∧ right≤b ∧ right≤c+δ/2 := by dsimp [right]; split <;> grind only
  obtain ⟨ay,_,L,old⟩ := sy
  have sr : S right := by
    refine ⟨by grind only,ends.2.1,j::L,fun t ht ht' => ?_⟩
    by_cases before : t≤y
    · obtain ⟨i,hi,good⟩ := old t ht before
      exact ⟨i,List.mem_cons_of_mem j hi,good⟩
    · exact ⟨j,List.mem_cons_self ..,hj t ht (by grind only) ((abs_lt_iff _ _).mpr (by grind only))⟩
  have cr := upper right sr
  have eq : right=b := by dsimp [right] at *; split at cr <;> grind only
  exact eq ▸ sr.2.2

/-- A finite family of positive radii admits one common positive radius. -/
theorem common_finite_radius {I : Type _} (R : I → Real) (hR : ∀ i, 0<R i) (L : List I) :
    ∃ d : Real, 0<d ∧ ∀ i∈L, d≤R i := by
  induction L with
  | nil => exact ⟨1,by grind only,by simp⟩
  | cons i L ih =>
    obtain ⟨s,hs,hb⟩ := ih
    obtain ⟨t,ht,ts,ti⟩ := common_radius hs (hR i)
    exact ⟨t,ht,fun k h => (List.mem_cons.mp h).elim (fun eq => eq ▸ ti)
      (fun hk => IsPreorder.le_trans _ _ _ ts (hb k hk))⟩

/-- Compactness of a closed coordinate rectangle, using open rectangles as the neighborhood basis. -/
theorem finite_subcover_rectangle {I : Type _} {a b c d : Real} (hab : a≤b) (hcd : c≤d)
    (U : I → Real → Real → Prop)
    (cover : ∀ x y, a≤x → x≤b → c≤y → y≤d → ∃ i : I, ∃ r : Real, 0<r ∧
      ∀ u v, a≤u → u≤b → c≤v → v≤d → abs (u-x)<r → abs (v-y)<r → U i u v) :
    ∃ L : List I, ∀ x y, a≤x → x≤b → c≤y → y≤d → ∃ i∈L, U i x y := by
  classical
  let V := fun (L : List I) (x : Real) => ∀ y, c≤y → y≤d → ∃ i∈L, U i x y
  have tube (x : Real) (hx : a≤x) (hx' : x≤b) : ∃ L : List I, ∃ r : Real, 0<r ∧
      ∀ u, a≤u → u≤b → abs (u-x)<r → V L u := by
    let Index := {pr : I × Real // 0 < pr.2}
    let W := fun (p : Index) (v : Real) => ∀ u, a≤u → u≤b → abs (u-x)<p.val.2 → U p.val.1 u v
    have localCover (y : Real) (hc : c≤y) (hd : y≤d) :
        ∃ p : Index, ∃ r : Real, 0<r ∧ ∀ v, c≤v → v≤d → abs (v-y)<r → W p v := by
      obtain ⟨i,r,hr,h⟩ := cover x y hx hx' hc hd
      exact ⟨⟨(i,r),hr⟩,r,hr,fun v hv hv' hnear u hu hu' hclose => h u v hu hu' hv hv' hclose hnear⟩
    obtain ⟨Y,hY⟩ := finite_subcover_interval hcd W localCover
    obtain ⟨r,hr,hR⟩ := common_finite_radius (fun p : Index => p.val.2) (fun p => p.property) Y
    refine ⟨Y.map (fun p => p.val.1),r,hr,fun u hu hu' hnear y hy hy' => ?_⟩
    obtain ⟨p,mem,good⟩ := hY y hy hy'
    exact ⟨p.val.1,List.mem_map.mpr ⟨p,mem,rfl⟩,good u hu hu' (Preorder.lt_of_lt_of_le hnear (hR p mem))⟩
  obtain ⟨strips,hS⟩ := finite_subcover_interval hab V tube
  refine ⟨strips.flatten,fun x y hx hx' hy hy' => ?_⟩
  obtain ⟨L,mem,good⟩ := hS x hx hx'
  obtain ⟨i,hi,hU⟩ := good y hy hy'
  exact ⟨i,List.mem_flatten.mpr ⟨L,mem,hi⟩,hU⟩

end RH.GRH.Real

namespace RH.GRH
open Complex Lean.Grind Std

/-- Continuity relative to a complex domain. -/
def ContinuousOn (f : Complex → Complex) (K : Complex → Prop) : Prop :=
  ∀ z, K z → ∀ ε : Real, 0<ε → ∃ r : Real, 0<r ∧ ∀ w, K w → cNorm (w-z)<r → cNorm (f w-f z)<ε

theorem AnalyticOn.continuousOn {f K} (h : AnalyticOn f K) : ContinuousOn f K := by
  intro z hz ε he
  obtain ⟨r,hr,near⟩ := (h z hz).continuousAt ε he
  exact ⟨r,hr,fun w _ => near w⟩

theorem Complex.cNorm_le_abs_coordinates (z : Complex) :
    cNorm z ≤ Real.abs z.re + Real.abs z.im := by
  have h := cNorm_add_le (ofReal z.re) (I*ofReal z.im)
  have repr : ofReal z.re + I*ofReal z.im=z := by
    apply Complex.ext <;> simp only [I,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im] <;> grind only
  have unit : cNorm I=1 := by
    have eq : normSq I=normSq 1 := by
      change (0 : Real)^2+1^2=1^2+0^2; grind only
    rw [cNorm,eq]; exact cNorm_one
  rw [repr,cNorm_ofReal,cNorm_mul,unit,Semiring.one_mul,cNorm_ofReal] at h
  exact h

/-- Every relative open cover of a closed, bounded plane set has a finite subcover. -/
theorem finite_subcover_closed_bounded {J : Type _} {K : Complex → Prop}
    (hne : ∃ z, K z)
    (hb : ∃ B : Real, ∀ z, K z → -B≤z.re ∧ z.re≤B ∧ -B≤z.im ∧ z.im≤B)
    (hclosed : ∀ z, ¬K z → ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → ¬K w)
    (U : J → Complex → Prop)
    (localCover : ∀ z, K z → ∃ j : J, ∃ r : Real, 0<r ∧ ∀ w, K w → cNorm (w-z)<r → U j w) :
    ∃ L : List J, ∀ z, K z → ∃ j∈L, U j z := by
  classical
  obtain ⟨B,bound⟩ := hb
  obtain ⟨p,hp⟩ := hne
  have interval : -B≤B := IsPreorder.le_trans _ _ _ (bound p hp).1 (bound p hp).2.1
  let V : Option J → Real → Real → Prop := fun j x y =>
    match j with
    | none => ¬K ⟨x,y⟩
    | some i => K ⟨x,y⟩ → U i ⟨x,y⟩
  have cover (x y : Real) :
      ∃ i : Option J, ∃ d : Real, 0<d ∧ ∀ u v, -B≤u → u≤B → -B≤v → v≤B →
        Real.abs (u-x)<d → Real.abs (v-y)<d → V i u v := by
    have dist {u v d : Real} (hx : Real.abs (u-x)<d/2) (hy : Real.abs (v-y)<d/2) :
        cNorm (Complex.mk u v - Complex.mk x y)<d := by
      have h := cNorm_le_abs_coordinates (Complex.mk u v - Complex.mk x y)
      change cNorm (Complex.mk u v - Complex.mk x y) ≤ Real.abs (u-x)+Real.abs (v-y) at h
      grind only
    by_cases h : K ⟨x,y⟩
    · obtain ⟨i,r,hr,near⟩ := localCover _ h
      exact ⟨some i,r/2,by grind only,fun u v _ _ _ _ hu hv hw => near ⟨u,v⟩ hw (dist hu hv)⟩
    · obtain ⟨r,hr,outside⟩ := hclosed _ h
      exact ⟨none,r/2,by grind only,fun u v _ _ _ _ hu hv => outside ⟨u,v⟩ (dist hu hv)⟩
  obtain ⟨L,hL⟩ := Real.finite_subcover_rectangle interval interval V (fun x y _ _ _ _ => cover x y)
  refine ⟨L.filterMap id,fun z hz => ?_⟩
  obtain ⟨x,y⟩ := z
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bound ⟨x,y⟩ hz
  obtain ⟨i,hi,good⟩ := hL x y h₁ h₂ h₃ h₄
  cases i with
  | none => exact False.elim (good hz)
  | some j => exact ⟨j,List.mem_filterMap.mpr ⟨some j,hi,rfl⟩,good hz⟩

/-- The modulus of a continuous function attains a maximum on a nonempty closed bounded plane set. -/
theorem exists_norm_max_on_closed_bounded {K : Complex → Prop} {f : Complex → Complex}
    (hne : ∃ z, K z)
    (hb : ∃ B : Real, ∀ z, K z → -B≤z.re ∧ z.re≤B ∧ -B≤z.im ∧ z.im≤B)
    (hclosed : ∀ z, ¬K z → ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → ¬K w)
    (hf : ContinuousOn f K) : ∃ z, K z ∧ ∀ w, K w → cNorm (f w) ≤ cNorm (f z) := by
  have rise (z w : Complex) : cNorm (f w) ≤ cNorm (f w-f z)+cNorm (f z) := by
    have h := cNorm_add_le (f w-f z) (f z)
    rwa [show (f w-f z)+f z=f w by grind only] at h
  let S := fun t : Real => ∃ z, K z ∧ cNorm (f z)=t
  obtain ⟨p,hp⟩ := hne
  have nonempty : ∃ t, S t := ⟨_,p,hp,rfl⟩
  have bounds (z : Complex) (hz : K z) : ∃ T : Real, ∃ r : Real, 0<r ∧
      ∀ w, K w → cNorm (w-z)<r → cNorm (f w) ≤ T := by
    obtain ⟨r,hr,near⟩ := hf z hz 1 (by grind only)
    exact ⟨cNorm (f z)+1,r,hr,fun w hw hd => by have := near w hw hd; have := rise z w; grind only⟩
  obtain ⟨L,hL⟩ := finite_subcover_closed_bounded ⟨p,hp⟩ hb hclosed (fun t w => cNorm (f w)≤t) bounds
  have finiteBound (xs : List Real) : ∃ B : Real, ∀ t∈xs, t≤B := by
    induction xs with
    | nil => exact ⟨0,by simp⟩
    | cons t xs ih =>
      obtain ⟨B,hB⟩ := ih
      by_cases order : t≤B
      · exact ⟨B,fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq ▸ order) (hB s)⟩
      · exact ⟨t,fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq ▸ IsPreorder.le_refl _)
            (fun mem => IsPreorder.le_trans _ _ _ (hB s mem) (by grind only))⟩
  obtain ⟨B,hB⟩ := finiteBound L
  have bound : Real.IsUpperBound S B := by
    intro t h
    obtain ⟨z,hz,rfl⟩ := h
    obtain ⟨T,mem,good⟩ := hL z hz
    exact IsPreorder.le_trans _ _ _ good (hB T mem)
  obtain ⟨M,upper,least⟩ := Real.exists_isLUB S nonempty ⟨B,bound⟩
  by_cases maximum : S M
  · obtain ⟨z,hz,eq⟩ := maximum
    exact ⟨z,hz,fun w hw => eq ▸ upper _ ⟨w,hw,rfl⟩⟩
  let Margin := {t : Real // 0<t}
  have gap (z : Complex) (hz : K z) : ∃ T : Margin, ∃ r : Real, 0<r ∧
      ∀ w, K w → cNorm (w-z)<r → cNorm (f w)≤M-T.val := by
    have atz := upper _ (show S (cNorm (f z)) from ⟨z,hz,rfl⟩)
    have neg : cNorm (f z)≠M := fun eq => maximum ⟨z,hz,eq⟩
    let d := (M-cNorm (f z))/2
    have hd : 0<d := by dsimp [d]; grind only
    obtain ⟨r,hr,near⟩ := hf z hz d hd
    exact ⟨⟨d,hd⟩,r,hr,fun w hw hs => by have := near w hw hs; have := rise z w; dsimp [d] at *; grind only⟩
  obtain ⟨L,cover⟩ := finite_subcover_closed_bounded ⟨p,hp⟩ hb hclosed
    (fun (T : Margin) w => cNorm (f w) ≤ M-T.val) gap
  obtain ⟨d,hd,small⟩ := Real.common_finite_radius (fun T : Margin => T.val) (fun T => T.property) L
  have smaller : Real.IsUpperBound S (M-d) := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := ht
    obtain ⟨T,mem,good⟩ := cover z hz
    have := small T mem
    grind only
  have := least _ smaller
  exfalso
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Operators

/-- Two absolutely convergent families have an absolutely convergent product on the Cartesian index set. -/
theorem HasSum.product_family {I J : Type _} {f : I → Complex} {g : J → Complex} {x y : Complex}
    (hf : HasSum f x) (hg : HasSum g y)
    (af : Summable (fun i => ofReal (cNorm (f i)))) (ag : Summable (fun j => ofReal (cNorm (g j)))) :
    HasSum (fun p : I × J => f p.1*g p.2) (x*y) := by
  let F := fun p : I × J => f p.1*g p.2
  obtain ⟨A,hA⟩ := subsums_bdd_of_summable (fun i => cNorm_nonneg (f i)) af
  obtain ⟨B,hB⟩ := subsums_bdd_of_summable (fun j => cNorm_nonneg (g j)) ag
  have absF : Summable (fun p => ofReal (cNorm (F p))) := by
    apply summable_of_nonneg_subsums_bounded (fun p => cNorm_nonneg (F p))
    refine ⟨A*B, fun S hS => ?_⟩
    obtain ⟨U,hu,coverU⟩ := exists_nodup_cover (S.map Prod.fst)
    obtain ⟨V,hv,coverV⟩ := exists_nodup_cover (S.map Prod.snd)
    let pairs := U.flatMap (fun i => V.map (fun j => (i,j)))
    have subset : S ⊆ pairs := by
      rintro ⟨i,j⟩ mem
      have mi : i∈U := coverU (List.mem_map.mpr ⟨(i,j),mem,rfl⟩)
      have mj : j∈V := coverV (List.mem_map.mpr ⟨(i,j),mem,rfl⟩)
      exact List.mem_flatMap.mpr ⟨i,mi,List.mem_map.mpr ⟨j,mj,rfl⟩⟩
    have order := sumRealOver_le_of_subset (f := fun p => cNorm (F p)) (fun _ => cNorm_nonneg _) hS subset
    apply IsPreorder.le_trans _ _ _ order
    have equality : sumRealOver (fun p => cNorm (F p)) pairs =
        sumRealOver (fun i => cNorm (f i)) U * sumRealOver (fun j => cNorm (g j)) V := by
      simp only [sumRealOver, pairs, listSum_flatMap, listSum_map, F, cNorm_mul, listSum_scale]
      rw [show (fun i => cNorm (f i)*listSum (fun j => cNorm (g j)) V) =
        fun i => listSum (fun j => cNorm (g j)) V*cNorm (f i) from funext (fun _ => CommSemiring.mul_comm ..),
        listSum_scale, CommSemiring.mul_comm]
    have nv : 0≤sumRealOver (fun j => cNorm (g j)) V :=
      sumRealOver_le_of_subset (J := []) (fun _ => cNorm_nonneg _) List.nodup_nil (by simp)
    have nA : 0≤A := hA [] List.nodup_nil
    rw [equality]
    exact IsPreorder.le_trans _ _ _
      (OrderedRing.mul_le_mul_of_nonneg_right (hA U hu) nv)
      (OrderedRing.mul_le_mul_of_nonneg_left (hB V hv) nA)
  obtain ⟨s,hs⟩ := summable_of_summable_norm absF
  have rows := hasSum_prod_rows hs (fun i => ⟨_, hg.mul_left (f i)⟩)
  have eq : (fun i => tsum (fun j => F (i,j))) = fun i => y*f i :=
    funext fun i => ((hg.mul_left (f i)).tsum_eq).trans (CommSemiring.mul_comm ..)
  rw [eq] at rows
  have target := (hf.mul_left y).unique rows
  rwa [← target, CommSemiring.mul_comm y x] at hs

/-- Regroup a convergent family on the natural-number square along its finite diagonals. -/
theorem HasSum.diagonals {f : Nat × Nat → Complex} {v : Complex} (h : HasSum f v) :
    HasSum (fun n => sumOver (fun i => f (i,n-i)) (List.range (n+1))) v := by
  let diag := fun n => (List.range (n+1)).map (fun i => (i,n-i))
  have onDiagonal {n : Nat} {p : Nat × Nat} (mem : p∈diag n) : p.1+p.2=n := by
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp mem
    subst p; have := List.mem_range.mp hi; change i+(n-i)=n; omega
  intro ε he
  obtain ⟨K,cover⟩ := h ε he
  refine ⟨K.map (fun p => p.1+p.2),fun J hJ subset => ?_⟩
  have large : K ⊆ J.flatMap diag := by
    rintro ⟨i,j⟩ mem
    have row : i+j∈J := subset (List.mem_map.mpr ⟨(i,j),mem,rfl⟩)
    refine List.mem_flatMap.mpr ⟨i+j,row,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩⟩
    simp only [Nat.add_sub_cancel_left]
  have distinct : (J.flatMap diag).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro n _
      exact List.Pairwise.map _ (fun _ _ h eq => h (congrArg Prod.fst eq)) List.nodup_range
    · exact hJ.imp (fun hn p hp q hq eq => hn ((onDiagonal hp).symm.trans (eq ▸ onDiagonal hq)))
  have close := cover (J.flatMap diag) distinct large
  simpa only [sumOver, listSum_flatMap, diag, listSum_map] using close

theorem HasPowerSeriesOnBall.absolute {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {w : Complex} (hw : cNorm (w-z)<r) : Summable (fun i => ofReal (cNorm (a i*(w-z)^i))) := by
  let h := w-z
  let R := (r+cNorm h)/2
  have hn := cNorm_nonneg h
  have hr : 0<R ∧ R<r ∧ cNorm h<R := by change cNorm h<r at hw; dsimp [R]; grind only
  have hz : z+ofReal R-z=ofReal R := by grind only
  have norm := cNorm_ofReal_nonneg (Preorder.le_of_lt hr.1)
  have H' := H.2 (z+ofReal R) (by rw [hz,norm]; exact hr.2.1)
  rw [hz] at H'
  obtain ⟨C,hC,coef⟩ := H'.bounded_terms
  let q := cNorm h/R
  have prod : R*q=cNorm h := by dsimp [q]; rw [CommSemiring.mul_comm,Field.div_mul_cancel (by grind only)]
  have hq : 0≤q := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hr.1).mp (by rw [prod,Semiring.mul_zero]; exact hn)
  have lt : q<1 := (Field.IsOrdered.mul_lt_mul_iff_of_pos_left hr.1).mp (by rw [prod,Semiring.mul_one]; exact hr.2.2)
  have bound (k : Nat) : cNorm (a k*h^k) ≤ C*q^k := by
    have hp : 0≤q^k := by
      induction k with
      | zero => rw [Semiring.pow_zero]; grind only
      | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hq
    have hb := coef k
    rw [cNorm_mul,cNorm_pow,norm] at hb
    rw [cNorm_mul,cNorm_pow,← prod,CommSemiring.mul_pow,← Semiring.mul_assoc]
    exact OrderedRing.mul_le_mul_of_nonneg_right hb hp
  have major := (hasSum_geometric (z := ofReal q) (by rw [cNorm_ofReal_nonneg hq]; exact lt)).mul_left (ofReal C)
  have e : (fun k : Nat => ofReal C*(ofReal q)^k) = fun k => ofReal (C*q^k) :=
    funext fun k => by rw [← ofReal_pow,ofReal_mul]
  rw [e] at major
  exact summable_of_norm_le (f := fun k => ofReal (cNorm (a k*h^k)))
    (b := fun k => C*q^k) (fun k => by rw [cNorm_ofReal_nonneg (cNorm_nonneg _)]; exact bound k) ⟨_,major⟩

/-- Multiply local power series using finite Cauchy convolutions of their coefficients. -/
theorem HasPowerSeriesOnBall.mul {f g a b z r s} (A : HasPowerSeriesOnBall f a z r)
    (B : HasPowerSeriesOnBall g b z s) :
    ∃ δ, HasPowerSeriesOnBall (fun w => f w*g w)
      (fun n => sumOver (fun i => a i*b (n-i)) (List.range (n+1))) z δ := by
  obtain ⟨δ,hd,dr,ds⟩ := common_radius A.1 B.1
  let c := fun n => sumOver (fun i => a i*b (n-i)) (List.range (n+1))
  refine ⟨δ,hd,fun w hw => ?_⟩
  have hrw := Preorder.lt_of_lt_of_le hw dr
  have hsw := Preorder.lt_of_lt_of_le hw ds
  have diagonal := ((A.2 w hrw).product_family (B.2 w hsw) (A.absolute hrw) (B.absolute hsw)).diagonals
  let h := w-z
  have coeff (n : Nat) : sumOver (fun i => (a i*h^i)*(b (n-i)*h^(n-i))) (List.range (n+1)) = c n*h^n := by
    have move (L : List Nat) (hl : ∀ i∈L, i≤n) :
        sumOver (fun i => (a i*h^i)*(b (n-i)*h^(n-i))) L = h^n*sumOver (fun i => a i*b (n-i)) L := by
      induction L with
      | nil => change (0 : Complex)=h^n*0; rw [Semiring.mul_zero]
      | cons i L ih =>
        have hi := hl i (List.mem_cons_self ..)
        have p : h^i*h^(n-i)=h^n := by rw [← Semiring.pow_add, Nat.add_sub_of_le hi]
        have t := ih (fun k hk => hl k (List.mem_cons_of_mem i hk))
        change (a i*h^i)*(b (n-i)*h^(n-i)) + _ = h^n*(a i*b (n-i) + _)
        change listSum (fun i => (a i*h^i)*(b (n-i)*h^(n-i))) L = h^n*listSum (fun i => a i*b (n-i)) L at t
        rw [t]; grind only
    exact (move _ (fun i hi => by have := List.mem_range.mp hi; omega)).trans (CommSemiring.mul_comm ..)
  change HasSum (fun n => sumOver (fun i => (a i*h^i)*(b (n-i)*h^(n-i))) (List.range (n+1))) (f w*g w) at diagonal
  rwa [funext coeff] at diagonal

theorem AnalyticAt.mul {f g : Complex → Complex} {z : Complex} (hf : AnalyticAt f z) (hg : AnalyticAt g z) :
    AnalyticAt (fun w => f w*g w) z := by
  obtain ⟨r,hr,a,ha⟩ := hf
  obtain ⟨s,hs,b,hb⟩ := hg
  obtain ⟨δ,h⟩ := (show HasPowerSeriesOnBall f a z r from ⟨hr,ha⟩).mul
    (show HasPowerSeriesOnBall g b z s from ⟨hs,hb⟩)
  exact ⟨δ,h.1,_,h.2⟩

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

def closedRectangle (a b c d : Real) (z : Complex) : Prop :=
  a≤z.re ∧ z.re≤b ∧ c≤z.im ∧ z.im≤d

def openRectangle (a b c d : Real) (z : Complex) : Prop :=
  a<z.re ∧ z.re<b ∧ c<z.im ∧ z.im<d

private theorem rect_neighborhood {a b c d : Real} {z : Complex} (hz : openRectangle a b c d z) :
    ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → openRectangle a b c d w := by
  obtain ⟨ha,hb,hc,hd⟩ := hz
  obtain ⟨u,hu,ux,uy⟩ := common_radius (show 0<z.re-a by grind only) (show 0<b-z.re by grind only)
  obtain ⟨v,hv,vx,vy⟩ := common_radius (show 0<z.im-c by grind only) (show 0<d-z.im by grind only)
  obtain ⟨r,hr,ru,rv⟩ := common_radius hu hv
  refine ⟨r,hr,fun w hw => ?_⟩
  have h := coordinates_le_cNorm (w-z)
  rw [sub_re,sub_im] at h
  unfold openRectangle
  grind only

/-- Maximum modulus on a rectangle, with relative continuity on its four sides. -/
theorem norm_le_on_rectangle {f : Complex → Complex} {a b c d M : Real}
    (cont : ContinuousOn f (closedRectangle a b c d)) (analytic : AnalyticOn f (openRectangle a b c d))
    (edge : ∀ w, closedRectangle a b c d w → (w.re=a ∨ w.re=b ∨ w.im=c ∨ w.im=d) → cNorm (f w)≤M)
    {z : Complex} (hz : closedRectangle a b c d z) : cNorm (f z)≤M := by
  let K := closedRectangle a b c d
  have bounded : ∃ B : Real, ∀ w, K w → -B≤w.re ∧ w.re≤B ∧ -B≤w.im ∧ w.im≤B := by
    let B := Real.abs a+Real.abs b+Real.abs c+Real.abs d
    have ab (x : Real) : -Real.abs x≤x ∧ x≤Real.abs x ∧ 0≤Real.abs x := by
      unfold Real.abs; split <;> grind only
    have := ab a; have := ab b; have := ab c; have := ab d
    exact ⟨B,fun w hw => by obtain ⟨h₁,h₂,h₃,h₄⟩ := hw; dsimp [B]; grind only⟩
  have exterior (w : Complex) (hw : ¬K w) :
      ∃ r : Real, 0<r ∧ ∀ u, cNorm (u-w)<r → ¬K u := by
    have bad : w.re<a ∨ b<w.re ∨ w.im<c ∨ d<w.im := by
      dsimp [K,closedRectangle] at hw; grind only
    rcases bad with ha | hb | hc | hd
    · exact ⟨a-w.re,by grind only,fun u near inside => by have h := (coordinates_le_cNorm (u-w)).1.2; rw [sub_re] at h; have := inside.1; grind only⟩
    · exact ⟨w.re-b,by grind only,fun u near inside => by have h := (coordinates_le_cNorm (u-w)).1.1; rw [sub_re] at h; have := inside.2.1; grind only⟩
    · exact ⟨c-w.im,by grind only,fun u near inside => by have h := (coordinates_le_cNorm (u-w)).2.2; rw [sub_im] at h; have := inside.2.2.1; grind only⟩
    · exact ⟨w.im-d,by grind only,fun u near inside => by have h := (coordinates_le_cNorm (u-w)).2.1; rw [sub_im] at h; have := inside.2.2.2; grind only⟩
  obtain ⟨p,inside,maximal⟩ := exists_norm_max_on_closed_bounded (K := K) ⟨z,hz⟩ bounded exterior cont
  apply IsPreorder.le_trans _ _ _ (maximal z hz)
  by_cases side : p.re=a ∨ p.re=b ∨ p.im=c ∨ p.im=d
  · exact edge p inside side
  obtain ⟨pa,pb,pc,pd⟩ := inside
  have interior : openRectangle a b c d p := by unfold openRectangle; grind only
  obtain ⟨r,hr,nearby⟩ := rect_neighborhood interior
  have flat := (analytic p interior).locallyConstant_of_norm_max
    ⟨r,hr,fun u hu => maximal u (by obtain ⟨h₁,h₂,h₃,h₄⟩ := nearby u hu; unfold K closedRectangle; grind only)⟩
  by_cases done : cNorm (f p)≤M
  · exact done
  let e := Complex.mk a p.im
  have edgePt : K e := ⟨IsPreorder.le_refl _,by grind only,pc,pd⟩
  have em := edge e edgePt (.inl rfl)
  have gap : 0<cNorm (f p)-M := by grind only
  obtain ⟨s,hs,close⟩ := cont e edgePt _ gap
  obtain ⟨η,hη,ηs,ηa⟩ := common_radius hs (show 0<p.re-a by grind only)
  let x := a+η/2
  let w := Complex.mk x p.im
  have ax : a<x := by dsimp [x]; grind only
  have xp : x<p.re := by dsimp [x]; grind only
  have wk : K w := ⟨Preorder.le_of_lt ax,by change x≤b; grind only,pc,pd⟩
  have dist : cNorm (w-e)<s := by
    rw [show w-e=ofReal (η/2) by dsimp [w,e,x]; apply Complex.ext <;> simp only [sub_re,sub_im,ofReal_re,ofReal_im] <;> grind only,
        cNorm_ofReal_nonneg (by grind only)]; grind only
  have equal := identity_on_segment (f := fun u => f u-f p) (z := p) (w := w) (fun t ht ht' => by
    have hi : openRectangle a b c d (p+ofReal t*(w-p)) := by
      change a<p.re+(t*(x-p.re)-0*(p.im-p.im)) ∧ p.re+(t*(x-p.re)-0*(p.im-p.im))<b ∧
        c<p.im+(t*(p.im-p.im)+0*(x-p.re)) ∧ p.im+(t*(p.im-p.im)+0*(x-p.re))<d
      have nonpos := OrderedRing.mul_nonneg ht (show 0≤p.re-x by grind only)
      have lo := OrderedRing.mul_nonneg (show 0≤1-t by grind only) (show 0≤p.re-x by grind only)
      grind only
    exact (analytic _ hi).add (analyticAt_const (-(f p)) _)) flat
  have ze := equal.value
  change f w-f p=0 at ze
  have same : f w=f p := by grind only
  have near := close w wk dist
  rw [same] at near
  have tri := cNorm_add_le (f p-f e) (f e)
  rw [show f p-f e+f e=f p by grind only] at tri
  grind only

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

theorem Complex.cNorm_inv (z : Complex) : cNorm z⁻¹ = (cNorm z)⁻¹ := by
  by_cases hz : z=0
  · subst z; rw [Field.inv_zero,cNorm_zero,Field.inv_zero]
  · have hn : cNorm z ≠ 0 := by intro he; exact hz ((cNorm_eq_zero_iff _).mp he)
    have h := congrArg cNorm (Field.inv_mul_cancel hz)
    rw [cNorm_mul,cNorm_one] at h
    have := Field.mul_inv_cancel hn
    grind only

theorem Complex.exists_unit_root_negOne {m : Nat} (hm : 0<m) :
    ∃ u : Complex, cNorm u=1 ∧ u^m = -1 := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨v,hv,root⟩ := exists_root_I n
    refine ⟨v*v,by rw [cNorm_mul,hv,Semiring.mul_one],?_⟩
    rw [CommSemiring.mul_pow,root]
    apply Complex.ext <;> simp only [I,mul_re,mul_im,neg_re,neg_im,one_re,one_im] <;> grind only

theorem HasPowerSeriesOnBall.mul_left {f a z r} (H : HasPowerSeriesOnBall f a z r) (c : Complex) :
    HasPowerSeriesOnBall (fun w => c*f w) (fun k => c*a k) z r :=
  ⟨H.1,fun w hw => by simpa only [Semiring.mul_assoc] using (H.2 w hw).mul_left c⟩

theorem HasPowerSeriesOnBall.add {f g a b z r} (H : HasPowerSeriesOnBall f a z r)
    (J : HasPowerSeriesOnBall g b z r) :
    HasPowerSeriesOnBall (fun w => f w+g w) (fun k => a k+b k) z r :=
  ⟨H.1,fun w hw => by simpa only [Semiring.right_distrib] using (H.2 w hw).add (J.2 w hw)⟩

/-- Rotate a germ about any center. Its kth coefficient rotates by the kth power. -/
theorem HasPowerSeriesOnBall.rotate {f : Complex → Complex} {a z r u c} (hu : cNorm u=1)
    (H : HasPowerSeriesOnBall f a (c+u*(z-c)) r) :
    HasPowerSeriesOnBall (fun w => f (c+u*(w-c))) (fun k => a k*u^k) z r := by
  refine ⟨H.1,fun w hw => ?_⟩
  have gap : (c+u*(w-c))-(c+u*(z-c))=u*(w-z) := by grind only
  have h := H.2 (c+u*(w-c)) (by rw [gap,cNorm_mul,hu,Semiring.one_mul]; exact hw)
  rw [gap] at h
  simpa only [CommSemiring.mul_pow,Semiring.mul_assoc] using h

theorem AnalyticAt.rotate {f : Complex → Complex} {z c u} (hu : cNorm u=1)
    (h : AnalyticAt f (c+u*(z-c))) : AnalyticAt (fun w => f (c+u*(w-c))) z := by
  obtain ⟨r,hr,a,rep⟩ := h
  have rotated := HasPowerSeriesOnBall.rotate hu (show HasPowerSeriesOnBall f a (c+u*(z-c)) r from ⟨hr,rep⟩)
  exact ⟨r,hr,_,rotated.2⟩

/-- A finite succession of two-point averages preserves the selected Taylor
    coefficient and the uniform norm bound while killing every lower coefficient. -/
theorem HasPowerSeriesOnBall.isolateCoefficient {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {R M : Real} (an : AnalyticOn f (fun w => cNorm (w-z) ≤ R))
    (bound : ∀ w, cNorm (w-z)=R → cNorm (f w) ≤ M) (n : Nat) :
    ∃ g b, HasPowerSeriesOnBall g b z r ∧ AnalyticOn g (fun w => cNorm (w-z) ≤ R) ∧
      (∀ w, cNorm (w-z)=R → cNorm (g w) ≤ M) ∧ b n=a n ∧ ∀ k<n, b k=0 := by
  have stages (j : Nat) (hj : j ≤ n) :
      ∃ g b, HasPowerSeriesOnBall g b z r ∧ AnalyticOn g (fun w => cNorm (w-z) ≤ R) ∧
        (∀ w, cNorm (w-z)=R → cNorm (g w) ≤ M) ∧ b n=a n ∧ ∀ k<j, b k=0 := by
    induction j with
    | zero => exact ⟨f,a,H,an,bound,rfl,fun _ h => by omega⟩
    | succ j ih =>
      obtain ⟨g,b,G,ga,gb,keep,low⟩ := ih (by omega)
      obtain ⟨u,unit,root⟩ := Complex.exists_unit_root_negOne (m := n-j) (by omega)
      let v := -(u^j)⁻¹
      let half := ofReal (1/2)
      have un : u ≠ 0 := by intro e; rw [e,cNorm_zero] at unit; exact (show (0 : Real) ≠ 1 by grind only) unit
      have uj : u^j≠0 := fun h => un (Field.of_pow_eq_zero u j h)
      have inv := Field.inv_mul_cancel uj
      have vu : cNorm v = 1 := by dsimp [v]; rw [cNorm_neg,cNorm_inv,cNorm_pow,unit,Semiring.one_pow,Field.inv_one]
      have hhalf : half+half=1 := by dsimp [half]; ton_prove
      have localRep : HasPowerSeriesOnBall g b (z+u*(z-z)) r := by
        rwa [show z+u*(z-z)=z by grind only]
      have B := (G.add ((localRep.rotate unit).mul_left v)).mul_left half
      refine ⟨_,_,B,?_,?_,?_,?_⟩
      · intro w hw
        have dist : cNorm (z+u*(w-z)-z)=cNorm (w-z) := by
          rw [show z+u*(w-z)-z=u*(w-z) by grind only,cNorm_mul,unit,Semiring.one_mul]
        exact ((ga w hw).add (((ga _ (show cNorm (z+u*(w-z)-z) ≤ R by rwa [dist])).rotate unit).mul_left v)).mul_left half
      · intro w hw
        have hrot : cNorm (z+u*(w-z)-z)=R := by
          rw [show z+u*(w-z)-z=u*(w-z) by grind only,cNorm_mul,unit,Semiring.one_mul,hw]
        have htri := cNorm_add_le (g w) (v*g (z+u*(w-z)))
        rw [cNorm_mul,vu,Semiring.one_mul] at htri
        have hle : cNorm (g w+v*g (z+u*(w-z))) ≤ M+M := by have := gb w hw; have := gb _ hrot; grind only
        rw [cNorm_mul,show cNorm half=(1/2 : Real) by dsimp [half]; exact cNorm_ofReal_nonneg (by grind only)]
        have := OrderedRing.mul_le_mul_of_nonneg_left hle (show (0 : Real) ≤ 1/2 by grind only)
        grind only
      · change half*(b n+v*(b n*u^n))=a n
        have split : u^n=u^j*(-1) := by
          rw [← root,← Semiring.pow_add,show j+(n-j)=n by omega]
        rw [split,← keep]; dsimp only [v]; grind only
      · intro k hk
        change half*(b k+v*(b k*u^k))=0
        by_cases eq : k=j
        · subst k; dsimp only [v]; grind only
        · rw [low k (by omega)]; grind only
  exact stages n (Nat.le_refl _)

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

/-- Value of the formal derivative of the kth monomial at x. -/
def monomialDerivative (k : Nat) (x : Complex) : Complex := (k : Complex)*x^(k-1)

theorem monomialDerivative_zero (x : Complex) : monomialDerivative 0 x=0 := by
  dsimp [monomialDerivative]; exact Semiring.zero_mul _

theorem monomialDerivative_succ (k : Nat) (x : Complex) :
    monomialDerivative (k+1) x=x*monomialDerivative k x+x^k := by
  cases k with
  | zero => dsimp [monomialDerivative]; simp only [Semiring.pow_zero]; grind only
  | succ k =>
    dsimp [monomialDerivative]
    simp only [Semiring.natCast_succ]
    rw [Semiring.pow_succ x k]
    grind only

/-- Uniform geometric bounds for monomials, their derivatives, and their
    first-order remainders on a closed disk. -/
theorem monomial_bounds {x y : Complex} {r : Real} (hr : 0<r) (hx : cNorm x≤r) (hy : cNorm y≤r)
    (k : Nat) :
    cNorm (x^k) ≤ (2*r)^k ∧
    cNorm (monomialDerivative k x) ≤ r⁻¹*(2*r)^k ∧
    cNorm (y^k-x^k) ≤ (r⁻¹*(2*r)^k)*cNorm (y-x) ∧
    cNorm (y^k-x^k-monomialDerivative k x*(y-x)) ≤ (r⁻¹*r⁻¹*(2*r)^k)*(cNorm (y-x))^2 := by
  let g := y-x
  let L := r⁻¹
  have lp : 0 ≤ L := Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr hr)
  have cancel : r*L = 1 := Field.mul_inv_cancel (show r≠0 by grind only)
  have gn : 0 ≤ cNorm g := cNorm_nonneg _
  have gn2 := OrderedRing.sq_nonneg (a := cNorm g)
  induction k with
  | zero =>
    simp only [Semiring.pow_zero,cNorm_one,monomialDerivative_zero,Semiring.zero_mul,
      show (1 : Complex)-1=0 by grind only,show (0 : Complex)-0=0 by grind only,cNorm_zero,Semiring.mul_one]
    exact ⟨IsPreorder.le_refl _,lp,OrderedRing.mul_nonneg lp gn,OrderedRing.mul_nonneg (OrderedRing.mul_nonneg lp lp) gn2⟩
  | succ k ih =>
    obtain ⟨hxk,hd,ha,hrem⟩ := ih
    let q := (2*r)^k
    have qp : 0 ≤ q := Preorder.le_of_lt (Real.pow_pos_of_pos (show 0<2*r by grind only) k)
    change cNorm (x^k) ≤ q at hxk
    change cNorm (monomialDerivative k x) ≤ L*q at hd
    change cNorm (y^k-x^k) ≤ L*q*cNorm g at ha
    change cNorm (y^k-x^k-monomialDerivative k x*g) ≤ L*L*q*(cNorm g)^2 at hrem
    rw [Semiring.pow_succ (2*r),monomialDerivative_succ]
    change cNorm (x^(k+1)) ≤ q*(2*r) ∧ cNorm (x*monomialDerivative k x+x^k) ≤ L*(q*(2*r)) ∧
      cNorm (y^(k+1)-x^(k+1)) ≤ L*(q*(2*r))*cNorm g ∧
      cNorm (y^(k+1)-x^(k+1)-(x*monomialDerivative k x+x^k)*g) ≤ L*L*(q*(2*r))*(cNorm g)^2
    have scale {u v : Complex} {A B : Real} (hu : cNorm u≤A) (hv : cNorm v≤B) :
        cNorm (u*v)≤A*B := by
      rw [cNorm_mul]
      have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hu (cNorm_nonneg v)
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hv (IsPreorder.le_trans _ _ _ (cNorm_nonneg u) hu)
      grind only
    have combine {u v : Complex} {A B : Real} (hu : cNorm u≤A) (hv : cNorm v≤B) : cNorm (u+v)≤A+B := by
      have := cNorm_add_le u v; grind only
    have px := scale hxk hx
    have pd := combine (scale hx hd) hxk
    have pa := combine (scale hy ha) (scale (IsPreorder.le_refl (cNorm g)) hxk)
    have pr := combine (scale hx hrem) (scale (IsPreorder.le_refl (cNorm g)) ha)
    rw [← Semiring.pow_succ] at px
    rw [show y*(y^k-x^k)+g*x^k=y^(k+1)-x^(k+1) by dsimp [g]; rw [Semiring.pow_succ,Semiring.pow_succ]; grind only] at pa
    rw [show x*(y^k-x^k-monomialDerivative k x*g)+g*(y^k-x^k)=y^(k+1)-x^(k+1)-(x*monomialDerivative k x+x^k)*g by
      dsimp [g]; rw [Semiring.pow_succ,Semiring.pow_succ]; grind only] at pr
    have qn := OrderedRing.mul_nonneg qp (Preorder.le_of_lt hr)
    have e₁ : r*(L*q)+q=L*(q*(2*r)) := by grind only
    have e₂ : r*(L*q*cNorm g)+cNorm g*q=L*(q*(2*r))*cNorm g := by grind only
    have e₃ : r*(L*L*q*(cNorm g)^2)+cNorm g*(L*q*cNorm g)=L*L*(q*(2*r))*(cNorm g)^2 := by grind only
    rw [e₁] at pd; rw [e₂] at pa; rw [e₃] at pr
    exact ⟨by grind only,pd,pa,pr⟩

/-- Geometric comparison and a two-term bound on the sum. -/
theorem summable_of_half_bound {u : Nat → Complex} {C : Real}
    (h : ∀ k, cNorm (u k) ≤ C*(1/2 : Real)^k) : Summable u := by
  have hh : cNorm (ofReal (1/2)) < 1 := by rw [cNorm_ofReal_nonneg (by grind only)]; grind only
  obtain ⟨b,hb⟩ := summable_geometric hh
  have major := hb.mul_left (ofReal C)
  have eq : (fun k : Nat => ofReal C*(ofReal (1/2))^k) = fun k => ofReal (C*(1/2 : Real)^k) :=
    funext fun k => by rw [ofReal_mul,ofReal_pow]
  change HasSum (fun k : Nat => ofReal C*(ofReal (1/2))^k) _ at major
  rw [eq] at major
  exact summable_of_norm_le h ⟨_,major⟩

theorem HasSum.norm_le_of_half_bound {u : Nat → Complex} {v : Complex} (hu : HasSum u v) {C : Real}
    (hC : 0≤C) (h : ∀ k, cNorm (u k) ≤ C*(1/2 : Real)^k) : cNorm v ≤ 2*C := by
  have he : (fun k : Nat => u k*(1 : Complex)^k)=u := funext fun k => by rw [Semiring.one_pow,Semiring.mul_one]
  have hb := powerSeries_tail_bound (a := u) (h := (1 : Complex)) (q:=1/2) hC (by grind only) (by grind only)
    (fun k => by rw [Semiring.one_pow,Semiring.mul_one]; exact h k) (he ▸ hu) 0
  change cNorm (v-0)≤2*C*(1/2 : Real)^0 at hb
  rwa [show v-0=v by grind only,Semiring.pow_zero,Semiring.mul_one] at hb

end RH.GRH

namespace RH.GRH
open Lean.Grind Std Complex Kernel.Analysis

theorem HasDerivAt.of_quadratic_remainder {f : Complex → Complex} {z v : Complex} {R C : Real}
    (hR : 0<R) (hC : 0≤C) (h : ∀ u, cNorm u<R → cNorm (f (z+u)-f z-v*u) ≤ C*(cNorm u)^2) :
    HasDerivAt f v z := by
  intro ε he
  obtain ⟨hη,hbound⟩ := scale_tolerance_choice hC he
  obtain ⟨δ,hδ,hδR,hδη⟩ := common_radius hR hη
  refine ⟨δ,hδ,fun u un usmall => ?_⟩
  have up : 0<cNorm u := by have := cNorm_nonneg u; have := (cNorm_eq_zero_iff u).mp; grind only
  let q := (f (z+u)-f z)/u-v
  have eq : q*u=f (z+u)-f z-v*u := by dsimp [q]; rw [Ring.sub_eq_add_neg,Semiring.right_distrib,Field.div_mul_cancel un]; grind only
  have prod := congrArg cNorm eq
  rw [cNorm_mul] at prod
  have hb : cNorm q ≤ C*cNorm u := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right up).mp
    rw [prod,show C*cNorm u*cNorm u=C*(cNorm u)^2 by grind only]; exact h u (by grind only)
  have small := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm u ≤ ε/(C+1) by grind only) hC
  change cNorm q < ε
  grind only

/-- Every inside radius bounds the Taylor coefficients after geometric scaling. -/
theorem HasPowerSeriesOnBall.coefficient_bound {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {R : Real} (hR : 0<R) (hr : R<r) :
    ∃ C : Real, 0<C ∧ ∀ k, cNorm (a k)*R^k≤C := by
  have gap : z+ofReal R-z=ofReal R := by grind only
  have h := H.2 (z+ofReal R) (by rw [gap,cNorm_ofReal_nonneg (Preorder.le_of_lt hR)]; exact hr)
  rw [gap] at h
  obtain ⟨C,hC,hcoeff⟩ := h.bounded_terms
  refine ⟨C,hC,fun k => ?_⟩
  have hk := hcoeff k
  rwa [cNorm_mul,cNorm_pow,cNorm_ofReal_nonneg (Preorder.le_of_lt hR)] at hk

/-- Termwise differentiation on a smaller disk, proved by uniform quadratic
    estimates on all the monomials. -/
theorem HasPowerSeriesOnBall.derivative {f a z r} (H : HasPowerSeriesOnBall f a z r) :
    ∃ t : Real, HasPowerSeriesOnBall (deriv f) (fun k => ((k+1 : Nat) : Complex)*a (k+1)) z t := by
  let R := r/2
  let S := R/4
  have rr := H.1
  have rp : 0<R := by dsimp [R]; grind only
  have sp : 0<S := by dsimp [S]; grind only
  obtain ⟨C,cp,coeff⟩ := H.coefficient_bound rp (show R<r by dsimp [R]; grind only)
  have halfpow (k : Nat) : 0 ≤ (1/2 : Real)^k := Preorder.le_of_lt (Real.pow_pos_of_pos (by grind only) k)
  have smaller (k : Nat) : cNorm (a k)*(2*S)^k ≤ C*(1/2 : Real)^k := by
    have h := OrderedRing.mul_le_mul_of_nonneg_right (coeff k) (halfpow k)
    rw [show 2*S=R*(1/2) by dsimp [S]; grind only, CommSemiring.mul_pow,← Semiring.mul_assoc]
    exact h
  let L := S⁻¹
  have lp : 0<L := Field.IsOrdered.inv_pos_iff.mpr sp
  have cpos : 0≤ C*L*L := Preorder.le_of_lt (OrderedRing.mul_pos (OrderedRing.mul_pos cp lp) lp)
  refine ⟨S/2,by grind only,fun w hw => ?_⟩
  let x := w-z
  have xs : cNorm x ≤ S := by change cNorm (w-z) ≤ S; grind only
  let du := fun k => a k*monomialDerivative k x
  have hb (k : Nat) : cNorm (du k) ≤ (C*L)*(1/2 : Real)^k := by
    have h := (monomial_bounds sp xs xs k).2.1
    have prod := OrderedRing.mul_le_mul_of_nonneg_left h (cNorm_nonneg (a k))
    have bound := OrderedRing.mul_le_mul_of_nonneg_left (smaller k) (Preorder.le_of_lt lp)
    change cNorm (a k*monomialDerivative k x) ≤ _
    rw [cNorm_mul]
    rw [show cNorm (a k)*(S⁻¹*(2*S)^k)=L*(cNorm (a k)*(2*S)^k) by dsimp [L]; grind only] at prod
    exact IsPreorder.le_trans _ _ _ prod (by simpa only [← Semiring.mul_assoc,CommSemiring.mul_comm L C] using bound)
  obtain ⟨v,hs⟩ := summable_of_half_bound hb
  have derivative : HasDerivAt f v w := by
    apply HasDerivAt.of_quadratic_remainder (R := S/2) (C := 2*(C*L*L)) (by grind only) (by grind only)
    intro g hg
    let y := (w+g)-z
    have yg : y-x=g := by dsimp [y,x]; grind only
    have ys : cNorm y ≤ S := by
      have h := cNorm_add_le x g
      rw [show x+g=y by dsimp [x,y]; grind only] at h
      change cNorm x<S/2 at hw
      grind only
    have yh := H.2 (w+g) (show cNorm y<r by dsimp [R,S] at ys; grind only)
    have xh := H.2 w (show cNorm x<r by dsimp [R,S] at xs; grind only)
    let rem := fun k => a k*(y^k-x^k-monomialDerivative k x*g)
    have sum := (yh.add (xh.mul_left (-1))).add (hs.mul_left (-g))
    have eq : (fun k : Nat => (a k*y^k+(-1)*(a k*x^k))+(-g)*du k)=rem := by
      funext k; dsimp [rem,du]; grind only
    change HasSum (fun k => (a k*y^k+(-1)*(a k*x^k))+(-g)*du k) _ at sum
    rw [eq,show (f (w+g)+(-1)*f w)+(-g)*v=f (w+g)-f w-v*g by grind only] at sum
    have gg := OrderedRing.sq_nonneg (a := cNorm g)
    have cl := OrderedRing.mul_nonneg cpos gg
    have rb (k : Nat) : cNorm (rem k) ≤ (C*L*L*(cNorm g)^2)*(1/2 : Real)^k := by
      have h := (monomial_bounds (x := x) (y := y) sp xs ys k).2.2.2
      rw [yg] at h
      have h₁ := OrderedRing.mul_le_mul_of_nonneg_left h (cNorm_nonneg (a k))
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (smaller k)
        (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt lp) (Preorder.le_of_lt lp)) gg)
      have ea : cNorm (a k)*(S⁻¹*S⁻¹*(2*S)^k*(cNorm g)^2) =
        cNorm (a k)*(2*S)^k*(L*L*(cNorm g)^2) := by dsimp [L]; grind only
      rw [ea] at h₁
      have eb : (C*(1/2 : Real)^k)*(L*L*(cNorm g)^2) = (C*L*L*(cNorm g)^2)*(1/2 : Real)^k := by grind only
      rw [eb] at h₂
      change cNorm (a k*_) ≤ _
      rw [cNorm_mul]
      exact IsPreorder.le_trans _ _ _ h₁ h₂
    have h := sum.norm_le_of_half_bound cl rb
    simpa only [Semiring.mul_assoc] using h
  have shifted := hs.drop 1
  have zero : sumOver du (List.range 1)=0 := by
    change a 0*monomialDerivative 0 x+0=0
    rw [monomialDerivative_zero,Semiring.mul_zero,Semiring.add_zero]
  rw [zero,show v-0=v by grind only] at shifted
  rw [derivative.deriv_eq]
  have eq : (fun j : Nat => du (1+j)) = fun k => (((k+1 : Nat) : Complex)*a (k+1))*(w-z)^k := by
    funext k
    rw [show 1+k=k+1 by omega]
    dsimp [du,monomialDerivative,x]
    grind only
  rwa [← eq]

/-- The nth Taylor coefficient times n! is the nth complex derivative at the center. -/
theorem HasPowerSeriesOnBall.iteratedDeriv_eq {f a z r} (H : HasPowerSeriesOnBall f a z r) (n : Nat) :
    iteratedDeriv n f z = (fact n : Complex)*a n := by
  have commute (n : Nat) (g : Complex → Complex) : iteratedDeriv (n+1) g = iteratedDeriv n (deriv g) := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg deriv ih
  induction n generalizing f a r with
  | zero => change f z=(1 : Complex)*a 0; rw [Semiring.one_mul,H.center]
  | succ n ih =>
    obtain ⟨t,J⟩ := H.derivative
    rw [commute, ih J, fact,Semiring.natCast_mul]
    grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem HasPowerSeriesOnBall.affine {f a z r} (u v : Complex) (hne : u≠0)
    (H : HasPowerSeriesOnBall f a (u*z+v) r) :
    HasPowerSeriesOnBall (fun w => f (u*w+v)) (fun k => a k*u^k) z (r/cNorm u) := by
  have up : 0<cNorm u := by have := cNorm_nonneg u; have := (cNorm_eq_zero_iff u).mp; grind only
  have rp := H.1
  refine ⟨by ton_prove,fun w hw => ?_⟩
  have eq : u*w+v-(u*z+v)=u*(w-z) := by grind only
  have h := OrderedRing.mul_lt_mul_of_pos_right hw up
  rw [Field.div_mul_cancel (show cNorm u≠0 by grind only),CommSemiring.mul_comm] at h
  have hs := H.2 (u*w+v) (by rwa [eq,cNorm_mul])
  rw [eq] at hs
  simpa only [CommSemiring.mul_pow,Semiring.mul_assoc] using hs

theorem AnalyticAt.comp_affine {f : Complex → Complex} {z : Complex} (u v : Complex)
    (H : AnalyticAt f (u*z+v)) : AnalyticAt (fun w => f (u*w+v)) z := by
  by_cases un : u=0
  · subst u
    simpa only [Semiring.zero_mul,AddCommMonoid.zero_add] using (analyticAt_const (f v) z)
  obtain ⟨r,hr,a,rep⟩ := H
  have J := HasPowerSeriesOnBall.affine u v un (show HasPowerSeriesOnBall f a (u*z+v) r from ⟨hr,rep⟩)
  exact ⟨_,J.1,_,J.2⟩

/-- The geometric expansion of the reciprocal at any point distinct from its pole. -/
theorem hasPowerSeriesOnBall_inv_linear {p z : Complex} (hp : z≠p) :
    HasPowerSeriesOnBall (fun w => (w-p)⁻¹)
      (fun k => (z-p)⁻¹*(-(z-p)⁻¹)^k) z (cNorm (z-p)) := by
  let c := z-p
  have cn : c≠0 := by dsimp [c]; intro eq; apply hp; grind only
  have cp : 0<cNorm c := by have := cNorm_nonneg c; have := (cNorm_eq_zero_iff c).mp; grind only
  refine ⟨cp,fun w hw => ?_⟩
  let d := w-z
  let q := (-c⁻¹)*d
  have qsmall : cNorm q<1 := by
    dsimp only [q]
    rw [cNorm_mul,cNorm_neg,cNorm_inv]
    have h := OrderedRing.mul_lt_mul_of_pos_left (show cNorm d<cNorm c from hw) (Field.IsOrdered.inv_pos_iff.mpr cp)
    rw [Field.inv_mul_cancel (show cNorm c≠0 by grind only)] at h
    exact h
  have h := (hasSum_geometric qsmall).mul_left c⁻¹
  have eq : c*(1-q)=w-p := by
    dsimp only [q]
    have := Field.mul_inv_cancel cn
    change c*(1-(-c⁻¹)*d)=_
    rw [show w-p=c+d by dsimp [c,d]; grind only]
    grind only
  have value : c⁻¹*(1-q)⁻¹=(w-p)⁻¹ := by rw [← eq,Field.inv_mul]
  rw [value] at h
  change HasSum (fun k => c⁻¹*(-c⁻¹)^k*d^k) _
  change HasSum (fun k => c⁻¹*((-c⁻¹)*d)^k) _ at h
  simpa only [CommSemiring.mul_pow,Semiring.mul_assoc] using h

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem AnalyticAt.congrNear {f g : Complex → Complex} {z : Complex} (H : AnalyticAt f z)
    {R : Real} (hR : 0<R) (h : ∀ w, cNorm (w-z)<R → f w=g w) : AnalyticAt g z := by
  obtain ⟨r,hr,a,rep⟩ := H
  obtain ⟨t,ht,htr,htR⟩ := common_radius hr hR
  exact ⟨t,ht,a,fun w hw => h w (Preorder.lt_of_lt_of_le hw htR) ▸ rep w (Preorder.lt_of_lt_of_le hw htr)⟩

/-- A nonzero linear factor can be divided out by its geometric reciprocal germ. -/
theorem AnalyticAt.div_linear {f : Complex → Complex} {z p : Complex} (H : AnalyticAt f z)
    (hne : z≠p) : AnalyticAt (fun w => f w/(w-p)) z := by
  have J := hasPowerSeriesOnBall_inv_linear hne
  have inv : AnalyticAt (fun w => (w-p)⁻¹) z := ⟨_,J.1,_,J.2⟩
  simpa only [Field.div_eq_mul_inv] using H.mul inv

theorem AnalyticAt.div_linear_pow {f : Complex → Complex} {z p : Complex} (H : AnalyticAt f z)
    (hn : z≠p) (n : Nat) : AnalyticAt (fun w => f w/(w-p)^n) z := by
  induction n with
  | zero => simpa only [Semiring.pow_zero,Field.div_eq_mul_inv,Field.inv_one,Semiring.mul_one] using H
  | succ n ih =>
    have h := ih.div_linear hn
    have eq : (fun w => f w/(w-p)^n/(w-p))=fun w => f w/(w-p)^(n+1) := by
      funext w
      simp only [Semiring.pow_succ,Field.div_eq_mul_inv,Field.inv_mul,Semiring.mul_assoc]
    rwa [← eq]

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem radius_avoiding {z p : Complex} (h : z≠p) :
    ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-z)<r → w≠p := by
  have n : p-z≠0 := by intro e; apply h; grind only
  have pz : 0<cNorm (p-z) := by have := cNorm_nonneg (p-z); have := (cNorm_eq_zero_iff (p-z)).mp; grind only
  exact ⟨_,pz,fun w hw e => by subst w; grind only⟩

/-- Remove zero coefficients using the quotient on the whole punctured plane. -/
theorem HasPowerSeriesOnBall.removeGlobalFactor {f a z r} (H : HasPowerSeriesOnBall f a z r)
    (n : Nat) (low : ∀ k<n, a k=0) :
    ∃ g : Complex → Complex, HasPowerSeriesOnBall g (fun k => a (n+k)) z r ∧ g z=a n ∧
      (∀ w, w≠z → g w=f w/(w-z)^n) ∧
      (∀ w, AnalyticAt f w → AnalyticAt g w) := by
  classical
  let g := fun w : Complex => if w=z then a n else f w/(w-z)^n
  have center : g z=a n := by dsimp [g]; rw [ite_eq_left rfl]
  have away (w : Complex) (ne : w≠z) : g w=f w/(w-z)^n := by dsimp [g]; rw [ite_eq_right ne]
  obtain ⟨u,J,uz,eq⟩ := H.removeFactor n low
  have rep : HasPowerSeriesOnBall g (fun k => a (n+k)) z r := by
    refine ⟨H.1,fun w hw => ?_⟩
    by_cases same : w=z
    · subst w; rw [center,← uz]; exact J.2 _ hw
    · have dn : w-z≠0 := by intro e; apply same; grind only
      have pn : (w-z)^n≠0 := fun e => dn (Field.of_pow_eq_zero _ _ e)
      rw [away w same,eq w hw,CommSemiring.mul_comm,Field.div_eq_mul_inv,Semiring.mul_assoc,
        Field.mul_inv_cancel pn,Semiring.mul_one]
      exact J.2 w hw
  refine ⟨g,rep,center,away,fun w an => ?_⟩
  by_cases same : w=z
  · subst w; exact ⟨r,H.1,_,rep.2⟩
  obtain ⟨s,sp,ne⟩ := radius_avoiding same
  exact (an.div_linear_pow same n).congrNear sp (fun t ht => (away t (ne t ht)).symm)

theorem HasPowerSeriesOnBall.const {r : Real} (hr : 0<r) (z c : Complex) :
    HasPowerSeriesOnBall (fun _ => c) (fun k => if k=0 then c else 0) z r := by
  refine ⟨hr,fun w _ => ?_⟩
  have eq : (fun k : Nat => (if k=0 then c else 0)*(w-z)^k) = fun k => if k=0 then c else 0 := by
    funext k
    by_cases e : k=0
    · subst k; rw [ite_eq_left rfl,Semiring.pow_zero,Semiring.mul_one]
    · rw [ite_eq_right e,Semiring.zero_mul]
  rw [eq]; exact HasSum.single 0 _

/-- The first Taylor remainder extends analytically after dividing by the centered coordinate. -/
theorem HasPowerSeriesOnBall.firstRemainder {f a z r} (H : HasPowerSeriesOnBall f a z r) :
    ∃ g : Complex → Complex, HasPowerSeriesOnBall g (fun k => a (1+k)) z r ∧
      (∀ w, f w=a 0+(w-z)*g w) ∧ (∀ w, AnalyticAt f w → AnalyticAt g w) := by
  have C := HasPowerSeriesOnBall.const H.1 z (-(a 0))
  have J := H.add C
  have low (k : Nat) (hk : k<1) : a k+(if k=0 then -a 0 else 0)=0 := by
    have eq : k=0 := by omega
    subst k; rw [ite_eq_left rfl]; grind only
  obtain ⟨g,G,_,away,an⟩ := J.removeGlobalFactor 1 low
  have drop : (fun k : Nat => a (1+k)+(if 1+k=0 then -a 0 else 0)) = fun k => a (1+k) := by
    funext k; rw [ite_eq_right (by omega),Semiring.add_zero]
  refine ⟨g,?_,fun w => ?_,fun w ah => an w (ah.add (analyticAt_const _ _))⟩
  · change HasPowerSeriesOnBall g (fun k => a (1+k)+(if 1+k=0 then -a 0 else 0)) z r at G
    rwa [drop] at G
  · by_cases same : w=z
    · subst w; rw [H.center]; grind only
    have dn : w-z≠0 := by intro e; apply same; grind only
    have eq := away w same
    change g w=(f w+ -(a 0))/(w-z)^1 at eq
    rw [Semiring.pow_one] at eq
    rw [eq,CommSemiring.mul_comm (w-z),Field.div_mul_cancel dn]; grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem exists_norm_max_on_disc {f : Complex → Complex} {z : Complex} {R : Real}
    (hR : 0≤R) (hf : ContinuousOn f (fun w => cNorm (w-z)≤R)) :
    ∃ p, cNorm (p-z)≤R ∧ ∀ w, cNorm (w-z)≤R → cNorm (f w) ≤ cNorm (f p) := by
  apply exists_norm_max_on_closed_bounded (K := fun w => cNorm (w-z)≤R) _ _ _ hf
  · exact ⟨z,by rw [show z-z=0 by grind only,cNorm_zero]; exact hR⟩
  · refine ⟨cNorm z+R,fun w hw => ?_⟩
    have h := cNorm_add_le (w-z) z
    rw [show w-z+z=w by grind only] at h
    have ⟨⟨a,b⟩,c,d⟩ := coordinates_le_cNorm w
    grind only
  · intro p outside
    change ¬ cNorm (p-z)≤R at outside
    refine ⟨cNorm (p-z)-R,by grind only,fun w near inside => ?_⟩
    have tri := cNorm_add_le (-(w-p)) (w-z)
    rw [show -(w-p)+(w-z)=p-z by grind only,cNorm_neg] at tri
    change cNorm (w-z)≤R at inside
    grind only

/-- Maximum modulus on a disc, including relative continuity at the boundary. -/
theorem norm_le_on_disc_of_sphere {f : Complex → Complex} {z : Complex} {R M : Real}
    (hR : 0<R) (ha : AnalyticOn f (fun w => cNorm (w-z)<R))
    (hc : ContinuousOn f (fun w => cNorm (w-z)≤R))
    (hs : ∀ w, cNorm (w-z)=R → cNorm (f w)≤M) :
    ∀ w, cNorm (w-z)≤R → cNorm (f w)≤M := by
  obtain ⟨p,hp,maxp⟩ := exists_norm_max_on_disc (Preorder.le_of_lt hR) hc
  suffices small : cNorm (f p)≤M from fun w hw => IsPreorder.le_trans _ _ _ (maxp w hw) small
  by_cases boundary : cNorm (p-z)=R
  · exact hs p boundary
  have pin : cNorm (p-z)<R := by grind only
  have localMax : ∃ r : Real, 0<r ∧ ∀ w, cNorm (w-p)<r → cNorm (f w)≤cNorm (f p) := by
    refine ⟨R-cNorm (p-z),by grind only,fun w hw => maxp w ?_⟩
    have tri := cNorm_add_le (w-p) (p-z)
    rw [show w-p+(p-z)=w-z by grind only] at tri
    grind only
  have van := (ha p pin).locallyConstant_of_norm_max localMax
  have an : AnalyticOn (fun w => f w-f p) (fun w => cNorm (w-z)<R) := by
    intro q hq
    simpa only [Ring.sub_eq_add_neg] using (ha q hq).add (analyticAt_const (-f p) q)
  have everywhere := identity_on_disc an pin van
  let b := z+ofReal R
  have bdist : cNorm (b-z)=R := by
    rw [show b-z=ofReal R by dsimp [b]; grind only,cNorm_ofReal_nonneg (Preorder.le_of_lt hR)]
  have bb := hs b bdist
  apply Classical.byContradiction
  intro no
  have ep : 0<cNorm (f p)-M := by grind only
  obtain ⟨δ,dp,near⟩ := hc b (by grind only) _ ep
  obtain ⟨t,tp,tR,tδ⟩ := common_radius hR dp
  let q := z+ofReal (R-t/2)
  have qdist : cNorm (q-z)=R-t/2 := by
    rw [show q-z=ofReal (R-t/2) by dsimp [q]; grind only,cNorm_ofReal_nonneg (by grind only)]
  have qnear : cNorm (q-b)=t/2 := by
    rw [show q-b= -(ofReal (t/2)) by dsimp [q,b]; ton_prove,cNorm_neg,cNorm_ofReal_nonneg (by grind only)]
  have v := everywhere q (by grind only)
  have same : f q=f p := by change f q-f p=0 at v; grind only
  have diff := near q (by grind only) (by grind only)
  have tri := cNorm_add_le (f q-f b) (f b)
  rw [show f q-f b+f b=f q by grind only,same] at tri
  grind only

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

/-- Cauchy's coefficient estimate by two-point rotational filtering and
    removal of the lower-order zero on the disc. -/
theorem HasPowerSeriesOnBall.cauchyCoefficientClosed {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {R M : Real} (hR : 0<R) (an : AnalyticOn f (fun w => cNorm (w-z)≤R))
    (bound : ∀ w, cNorm (w-z)=R → cNorm (f w)≤M) (n : Nat) :
    cNorm (a n)*R^n ≤ M := by
  obtain ⟨g,b,G,ga,gb,keep,low⟩ := H.isolateCoefficient an bound n
  obtain ⟨q,_,qz,qaway,qa⟩ := G.removeGlobalFactor n low
  have rp := Real.pow_pos_of_pos hR n
  have rn : R^n≠0 := by grind only
  have scaled : M/R^n*R^n=M := Field.div_mul_cancel rn
  have anq : AnalyticOn q (fun w => cNorm (w-z)≤R) := fun w hw => qa w (ga w hw)
  have circle (w : Complex) (hw : cNorm (w-z)=R) : cNorm (q w)≤M/R^n := by
    have wn : w≠z := by intro e; subst w; rw [show z-z=0 by grind only,cNorm_zero] at hw; grind only
    have dn : w-z≠0 := by intro e; apply wn; grind only
    have pn : (w-z)^n≠0 := fun e => dn (Field.of_pow_eq_zero _ _ e)
    have eq : q w*(w-z)^n=g w := by rw [qaway w wn,Field.div_mul_cancel pn]
    have absEq := congrArg cNorm eq
    rw [cNorm_mul,cNorm_pow,hw] at absEq
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right rp).mp
    rw [absEq,scaled]; exact gb _ hw
  have h := norm_le_on_disc_of_sphere hR (fun w hw => anq w (Preorder.le_of_lt hw)) anq.continuousOn circle z
    (by rw [show z-z=0 by grind only,cNorm_zero]; exact Preorder.le_of_lt hR)
  rw [qz,keep] at h
  have res := OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt rp)
  rwa [scaled] at res

theorem real_power_bound_at_radius {u M R : Real} (hu : 0≤u) (hr : 0<R) (n : Nat)
    (inside : ∀ t, 0<t → t<R → u*t^n≤M) : u*R^n≤M := by
  apply Classical.byContradiction
  intro no
  let E := u*R^n-M
  have ep : 0<E := by dsimp [E]; grind only
  let K := R⁻¹*(2*R)^n
  have kp : 0<K := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hr) (Real.pow_pos_of_pos (by grind only) n)
  have uk := OrderedRing.mul_nonneg hu (Preorder.le_of_lt kp)
  obtain ⟨hη,scale⟩ := scale_tolerance_choice uk ep
  obtain ⟨δ,dp,dr,de⟩ := common_radius hr hη
  let t := R-δ/2
  have tp : 0<t := by dsimp [t]; grind only
  have tr : t<R := by dsimp [t]; grind only
  have a := inside t tp tr
  have diff := (monomial_bounds (x := ofReal t) (y := ofReal R) hr
    (by rw [cNorm_ofReal_nonneg (Preorder.le_of_lt tp)]; grind only)
    (by rw [cNorm_ofReal_nonneg (Preorder.le_of_lt hr)]; exact IsPreorder.le_refl _) n).2.2.1
  rw [← ofReal_pow,← ofReal_pow,← ofReal_sub,cNorm_ofReal,← ofReal_sub,
    cNorm_ofReal_nonneg (show 0≤R-t by grind only)] at diff
  have ab : R^n-t^n ≤ Real.abs (R^n-t^n) := by
    by_cases h : 0≤R^n-t^n
    · rw [Real.abs_of_nonneg h]; exact IsPreorder.le_refl _
    · rw [Real.abs_of_neg (by grind only)]; grind only
  have eb := OrderedRing.mul_le_mul_of_nonneg_left (IsPreorder.le_trans _ _ _ ab diff) hu
  have le := OrderedRing.mul_le_mul_of_nonneg_right (show R-t≤E/(u*K+1) by dsimp [t]; grind only) uk
  have small := Preorder.lt_of_le_of_lt le scale
  change u*(R^n-t^n)≤u*(K*(R-t)) at eb
  dsimp [E] at small; grind only

/-- Cauchy's sharp Taylor coefficient estimate on a ball with continuous boundary values. -/
theorem HasPowerSeriesOnBall.cauchyCoefficient {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {R M : Real} (hR : 0<R) (an : AnalyticOn f (fun w => cNorm (w-z)<R))
    (hc : ContinuousOn f (fun w => cNorm (w-z)≤R))
    (bound : ∀ w, cNorm (w-z)=R → cNorm (f w)≤M) (n : Nat) : cNorm (a n)*R^n≤M := by
  have all := norm_le_on_disc_of_sphere hR an hc bound
  apply real_power_bound_at_radius (cNorm_nonneg _) hR n
  intro t ht htr
  exact H.cauchyCoefficientClosed ht (fun w hw => an w (by grind only))
    (fun w hw => all w (by grind only)) n

theorem Complex.cNorm_natCast (n : Nat) : cNorm (n : Complex)=(n : Real) := by
  have eq : (n : Complex)=ofReal (n : Real) := by
    induction n with
    | zero => rw [Semiring.natCast_zero,Semiring.natCast_zero]; rfl
    | succ k ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,ofReal_add,show ofReal 1=1 from rfl,ih]
  rw [eq,cNorm_ofReal_nonneg (OrderedRing.natCast_nonneg (R:=Real) (a:=n))]

/-- The nth derivative is bounded by n! times the sphere bound divided by the nth power of the radius. -/
theorem norm_deriv_le_of_sphere {f : Complex → Complex} {z : Complex} {R M : Real} (hR : 0<R)
    (an : AnalyticOn f (fun w => cNorm (w-z)<R)) (hc : ContinuousOn f (fun w => cNorm (w-z)≤R))
    (bound : ∀ w, cNorm (w-z)=R → cNorm (f w)≤M) (n : Nat) :
    cNorm (iteratedDeriv n f z) ≤ (fact n : Real)*M/R^n := by
  obtain ⟨r,hr,a,rep⟩ := an z (by change cNorm (z-z)<R; rw [show z-z=0 by grind only,cNorm_zero]; exact hR)
  have H : HasPowerSeriesOnBall f a z r := ⟨hr,rep⟩
  have h := H.cauchyCoefficient hR an hc bound n
  have b := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.natCast_nonneg (R:=Real) (a:=fact n))
  have rp := Real.pow_pos_of_pos hR n
  rw [H.iteratedDeriv_eq,cNorm_mul,cNorm_natCast]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right rp).mp
  rwa [Field.div_mul_cancel (show R^n≠0 by grind only),Semiring.mul_assoc]

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

/-- At every point of the analytic disc the center coefficients have an absolutely summable geometric majorant. -/
theorem HasPowerSeriesOnBall.summable_on_analytic_disc {f a z r R}
    (H : HasPowerSeriesOnBall f a z r) (an : AnalyticOn f (fun w => cNorm (w-z)<R)) {w : Complex}
    (hw : cNorm (w-z)<R) : Summable (fun k => a k*(w-z)^k) := by
  let x := cNorm (w-z)
  let S := (x+R)/2
  have xp : 0≤x := cNorm_nonneg _
  have xs : x<S := by dsimp [S,x]; grind only
  have sr : S<R := by dsimp [S,x]; grind only
  have sp : 0<S := by grind only
  have closed : AnalyticOn f (fun w => cNorm (w-z)≤S) := fun v hv => an v (Preorder.lt_of_le_of_lt hv sr)
  obtain ⟨b,_,bound⟩ := exists_norm_max_on_disc (Preorder.le_of_lt sp) closed.continuousOn
  let M := cNorm (f b)
  let q := x/S
  have qeq : q*S=x := Field.div_mul_cancel (by grind only)
  have qpos : 0≤q := by dsimp [q]; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg xp (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr sp))
  have qsmall : q<1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right sp).mp; rw [qeq,Semiring.one_mul]; exact xs
  obtain ⟨v,geo⟩ := summable_geometric (show cNorm (ofReal q)<1 by rw [cNorm_ofReal_nonneg qpos]; exact qsmall)
  have sum := geo.mul_left (ofReal M)
  have eq : (fun k : Nat => ofReal M*(ofReal q)^k) = fun k => ofReal (M*q^k) :=
    funext fun k => by rw [ofReal_mul,ofReal_pow]
  change HasSum (fun k : Nat => ofReal M*(ofReal q)^k) _ at sum
  rw [eq] at sum
  apply summable_of_norm_le (b := fun k => M*q^k) _ ⟨_,sum⟩
  intro k
  have coeff := H.cauchyCoefficientClosed sp closed (fun w hw => bound w (by grind only)) k
  have qn : 0≤q^k := by
    clear coeff
    induction k with
    | zero => rw [Semiring.pow_zero]; grind only
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih qpos
  have le := OrderedRing.mul_le_mul_of_nonneg_right coeff qn
  rw [cNorm_mul,cNorm_pow]
  change cNorm (a k)*x^k≤_
  rw [← qeq,CommSemiring.mul_comm q S,CommSemiring.mul_pow,← Semiring.mul_assoc]
  exact le

theorem Complex.factCast_ne_zero (n : Nat) : (fact n : Complex)≠0 := by
  have pos : 0<(fact n : Real) := (Real.ofRat_lt_ofRat 0 _).mpr (Rat.natCast_pos.mpr (fact_pos n))
  intro eq
  have e := congrArg cNorm eq
  rw [cNorm_natCast,cNorm_zero] at e; grind only

/-- An analytic linear multiple with its forced zero at the apparent pole
    gives a Taylor series at every other center summable throughout the disc. -/
theorem summable_taylor_of_removable {Ψ : Complex → Complex} {ε : Real} {a z : Complex} (σ : Complex)
    (D : AnalyticOn (fun w => (w-a)*Ψ w) (fun w => cNorm (w-z)<ε))
    (u : z≠a ∧ cNorm (a-z)<ε ∧ cNorm (σ-z)<ε) :
    Summable (fun k : Nat => (fact k : Complex)⁻¹*(σ-z)^k*iteratedDeriv k Ψ z) := by
  classical
  obtain ⟨v,va,t,tp,near⟩ := analytic_removable_linear (D a u.2.1)
  let g := fun w : Complex => if w=a then v a else Ψ w
  have away (w : Complex) (hw : w≠a) : g w=Ψ w := by dsimp [g]; rw [ite_eq_right hw]
  have ga : AnalyticOn g (fun w => cNorm (w-z)<ε) := by
    intro w hw
    by_cases eq : w=a
    · subst w
      apply va.congrNear tp
      intro s hs
      by_cases se : s=a
      · subst s; dsimp [g]; rw [ite_eq_left rfl]
      · rw [away s se]; exact near s se hs
    · obtain ⟨d,dp,exclude⟩ := radius_avoiding eq
      apply ((D w hw).div_linear eq).congrNear dp
      intro s hs
      have sn : s-a≠0 := by intro e; apply exclude s hs; grind only
      rw [away s (exclude s hs)]
      change ((s-a)*Ψ s)/(s-a)=Ψ s
      rw [CommSemiring.mul_comm,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel sn,Semiring.mul_one]
  have εp := Preorder.lt_of_le_of_lt (cNorm_nonneg _) u.2.2
  obtain ⟨r,rp,c,rep⟩ := ga z (show cNorm (z-z)<ε by rw [show z-z=0 by grind only,cNorm_zero]; exact εp)
  have H : HasPowerSeriesOnBall g c z r := ⟨rp,rep⟩
  obtain ⟨d,dp,ex⟩ := radius_avoiding u.1
  obtain ⟨v,vp,vr,vd⟩ := common_radius rp dp
  have J : HasPowerSeriesOnBall Ψ c z v := by
    refine ⟨vp,fun w hw => ?_⟩
    rw [← away w (ex w (Preorder.lt_of_lt_of_le hw vd))]
    exact rep w (Preorder.lt_of_lt_of_le hw vr)
  have eq : (fun k : Nat => (fact k : Complex)⁻¹*(σ-z)^k*iteratedDeriv k Ψ z)=fun k => c k*(σ-z)^k := by
    funext k
    rw [J.iteratedDeriv_eq]
    have := Field.inv_mul_cancel (Complex.factCast_ne_zero k)
    grind only
  rw [eq]; exact H.summable_on_analytic_disc ga u.2.2

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

theorem polynomial_geometric_decay {q M ε : Real} (hq : 0≤q) (hq1 : q<1) (hm : 0≤M) (he : 0<ε) :
    ∃ N : Nat, ∀ n≥N, ((n : Real)+1)*M*q^n<ε := by
  by_cases zero : q=0
  · subst q
    exact ⟨1,fun n hn => by cases n with
      | zero => omega
      | succ n => rw [Semiring.pow_succ,Semiring.mul_zero,Semiring.mul_zero]; exact he⟩
  have qp : 0<q := by grind only
  have neg := Real.log_strictMono qp hq1
  rw [Real.log_one] at neg
  have mp : 0≤2*M := by grind only
  obtain ⟨ηp,lim⟩ := scale_tolerance_choice mp he
  obtain ⟨T,tp,decay⟩ := Real.pow_mul_exp_neg_eventually_lt (c := -(Real.log q)) (by grind only) ηp 1
  obtain ⟨k,hk⟩ := Real.exists_nat_gt T
  refine ⟨k+1,fun n hn => ?_⟩
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le hn
  have hcast : (k : Real)+1 ≤ (n : Real) := by
    rw [e,Semiring.natCast_add,Semiring.natCast_succ]
    have := OrderedRing.natCast_nonneg (R:=Real) (a:=j); grind only
  have tn : T≤(n : Real) := by change T<(k : Real) at hk; grind only
  have one : 1≤(n : Real) := by have := OrderedRing.natCast_nonneg (R:=Real) (a:=k); grind only
  have d := decay (n : Real) tn
  rw [Semiring.pow_one,show -(-Real.log q*(n : Real))=(n : Real)*Real.log q by grind only,
    ← Real.rpow_of_pos qp,Real.rpow_natCast qp] at d
  have qpn := Preorder.le_of_lt (Real.pow_pos_of_pos qp n)
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right (show (n : Real)+1≤2*(n : Real) by grind only) hm
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 qpn
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt d) mp
  grind only

/-- The analytic remainder divided by the nth coordinate power has a circle
    bound growing at most linearly with n. -/
theorem HasPowerSeriesOnBall.discTaylorRemainder {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {R M : Real} (rp : 0<R) (an : AnalyticOn f (fun w => cNorm (w-z)≤R))
    (bound : ∀ w, cNorm (w-z)=R → cNorm (f w)≤M) (n : Nat) :
    ∃ g : Complex → Complex, HasPowerSeriesOnBall g (fun k => a (n+k)) z r ∧
      AnalyticOn g (fun w => cNorm (w-z)≤R) ∧
      (∀ w, f w=prefixSum (fun k => a k*(w-z)^k) n+(w-z)^n*g w) ∧
      (∀ w, cNorm (w-z)=R → cNorm (g w)*R^n ≤ ((n : Real)+1)*M) := by
  induction n with
  | zero =>
    refine ⟨f,by simpa only [Nat.zero_add] using H,an,?_,?_⟩
    · intro w; rw [prefixSum,Semiring.pow_zero,Semiring.one_mul,AddCommMonoid.zero_add]
    · intro w hw; simpa only [Semiring.pow_zero,Semiring.mul_one,Semiring.natCast_zero,AddCommMonoid.zero_add,Semiring.one_mul] using bound w hw
  | succ n ih =>
    obtain ⟨g,G,ga,eq,gb⟩ := ih
    obtain ⟨v,V,split,va⟩ := G.firstRemainder
    have rep : HasPowerSeriesOnBall v (fun k => a ((n+1)+k)) z r := by
      have e : (fun k : Nat => a (n+(1+k)))=fun k => a ((n+1)+k) := funext fun k => congrArg a (by omega)
      rwa [← e]
    refine ⟨v,rep,fun w hw => va w (ga w hw),fun w => ?_,fun w hw => ?_⟩
    · have e := split w
      change g w=a (n+0)+(w-z)*v w at e
      rw [Nat.add_zero] at e
      rw [eq w,e,prefixSum,Semiring.pow_succ]; grind only
    · have e := split w
      change g w=a (n+0)+(w-z)*v w at e
      rw [Nat.add_zero] at e
      have t := cNorm_add_le (g w) (-(a n))
      rw [show g w+ -(a n)=(w-z)*v w by grind only,cNorm_mul,hw,cNorm_neg] at t
      have h := OrderedRing.mul_le_mul_of_nonneg_right t (Preorder.le_of_lt (Real.pow_pos_of_pos rp n))
      rw [Semiring.right_distrib] at h
      have b := gb _ hw
      have c := H.cauchyCoefficientClosed rp an bound n
      rw [Semiring.pow_succ,Semiring.natCast_succ]
      grind only

/-- A germ analytic throughout an open disc has its original Taylor expansion
    on that entire disc. -/
theorem HasPowerSeriesOnBall.extend_to_analytic_disc {f a z r R}
    (H : HasPowerSeriesOnBall f a z r) (hR : 0<R) (an : AnalyticOn f (fun w => cNorm (w-z)<R)) :
    HasPowerSeriesOnBall f a z R := by
  refine ⟨hR,fun w hw => ?_⟩
  let x := cNorm (w-z)
  let S := (x+R)/2
  have xp : 0≤x := cNorm_nonneg _
  have xs : x<S := by dsimp [S,x]; grind only
  have sr : S<R := by dsimp [S,x]; grind only
  have sp : 0<S := by grind only
  have closed : AnalyticOn f (fun w => cNorm (w-z)≤S) := fun v hv => an v (Preorder.lt_of_le_of_lt hv sr)
  obtain ⟨p,_,maxp⟩ := exists_norm_max_on_disc (Preorder.le_of_lt sp) closed.continuousOn
  let M := cNorm (f p)
  let q := x/S
  have qe : q*S=x := Field.div_mul_cancel (by grind only)
  have qp : 0≤q := by dsimp [q]; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_nonneg xp (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr sp))
  have qq : q<1 := by apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right sp).mp; rw [qe,Semiring.one_mul]; exact xs
  obtain ⟨s,sum⟩ := H.summable_on_analytic_disc an hw
  suffices eq : s=f w by rwa [← eq]
  apply sum.seqLimit.unique
  intro ε he
  obtain ⟨N,decay⟩ := polynomial_geometric_decay qp qq (show 0≤M from cNorm_nonneg _) he
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨g,_,ga,repr,gb⟩ := H.discTaylorRemainder sp closed (fun v hv => maxp v (by grind only)) n
  let B := ((n : Real)+1)*M
  have np := Real.pow_pos_of_pos sp n
  have sn : S^n≠0 := by grind only
  have circle (t : Complex) (ht : cNorm (t-z)=S) : cNorm (g t)≤B/S^n := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right np).mp
    rw [Field.div_mul_cancel sn]; exact gb t ht
  have upper := norm_le_on_disc_of_sphere sp (fun v hv => ga v (Preorder.le_of_lt hv)) ga.continuousOn circle w
    (show cNorm (w-z)≤S from Preorder.le_of_lt xs)
  have sc := OrderedRing.mul_le_mul_of_nonneg_right upper (Preorder.le_of_lt np)
  rw [Field.div_mul_cancel sn] at sc
  have qn (j : Nat) : 0≤q^j := by
    induction j with
    | zero => rw [Semiring.pow_zero]; grind only
    | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih qp
  have mul := OrderedRing.mul_le_mul_of_nonneg_right sc (qn n)
  have tail : cNorm ((w-z)^n*g w) ≤ B*q^n := by
    rw [cNorm_mul,cNorm_pow]
    change x^n*cNorm (g w)≤_
    rw [← qe,CommSemiring.mul_pow]
    have eq : q^n*S^n*cNorm (g w)=cNorm (g w)*S^n*q^n := by grind only
    rwa [eq]
  have leading (u : Nat → Complex) (k : Nat) : sumOver u (List.range k)=prefixSum u k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.range_succ,sumOver,listSum_append,listSum,Semiring.add_zero,ih,prefixSum]
  change cNorm (sumOver (fun k => a k*(w-z)^k) (List.range n)-f w)<ε
  rw [leading,show prefixSum (fun k => a k*(w-z)^k) n-f w= -((w-z)^n*g w) by rw [repr w]; grind only,cNorm_neg]
  exact Preorder.lt_of_le_of_lt tail (decay _ hn)

theorem hasSum_taylorSeries_on_ball {f : Complex → Complex} {z w : Complex} {r : Real}
    (an : AnalyticOn f (fun v => cNorm (v-z)<r)) (hw : cNorm (w-z)<r) :
    HasSum (fun k : Nat => (fact k : Complex)⁻¹*(w-z)^k*iteratedDeriv k f z) (f w) := by
  have rp := Preorder.lt_of_le_of_lt (cNorm_nonneg _) hw
  obtain ⟨s,sp,a,rep⟩ := an z (show cNorm (z-z)<r by rw [show z-z=0 by grind only,cNorm_zero]; exact rp)
  have H : HasPowerSeriesOnBall f a z s := ⟨sp,rep⟩
  have eq : (fun k : Nat => (fact k : Complex)⁻¹*(w-z)^k*iteratedDeriv k f z)=fun k => a k*(w-z)^k := by
    funext k
    rw [H.iteratedDeriv_eq]
    have := Field.inv_mul_cancel (Complex.factCast_ne_zero k)
    grind only
  rw [eq]; exact (H.extend_to_analytic_disc rp an).2 w hw

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std

theorem ContinuousOn.mul {f g : Complex → Complex} {K : Complex → Prop}
    (hf : ContinuousOn f K) (hg : ContinuousOn g K) : ContinuousOn (fun w => f w*g w) K := by
  intro z hz ε he
  let B := cNorm (g z)+1+cNorm (f z)
  have hB : 0≤B := by have := cNorm_nonneg (f z); have := cNorm_nonneg (g z); dsimp [B]; grind only
  let η := ε/(B+1)
  obtain ⟨hp,hm⟩ := scale_tolerance_choice hB he
  obtain ⟨ρ,hρ,ρe,ρ1⟩ := common_radius hp (show (0 : Real)<1 by grind only)
  obtain ⟨r,hr,ar⟩ := hf z hz ρ hρ
  obtain ⟨s,hs,bs⟩ := hg z hz ρ hρ
  obtain ⟨d,hd,dr,ds⟩ := common_radius hr hs
  refine ⟨d,hd,fun w hw near => ?_⟩
  have x := ar w hw (Preorder.lt_of_lt_of_le near dr)
  have y := bs w hw (Preorder.lt_of_lt_of_le near ds)
  have gy := cNorm_add_le (g w-g z) (g z)
  rw [show g w-g z+g z=g w by grind only] at gy
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm (f w-f z)≤η by dsimp [η]; grind only) (cNorm_nonneg (g w))
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (show cNorm (g w)≤cNorm (g z)+1 by grind only) (Preorder.le_of_lt (show 0<η from hp))
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left (show cNorm (g w-g z)≤η by dsimp [η]; grind only) (cNorm_nonneg (f z))
  have tri := cNorm_add_le ((f w-f z)*g w) (f z*(g w-g z))
  rw [show (f w-f z)*g w+f z*(g w-g z)=f w*g w-f z*g z by grind only,cNorm_mul,cNorm_mul] at tri
  change η*B<ε at hm
  dsimp only [B] at hm
  change cNorm (f w*g w-f z*g z)<ε
  grind only

def closedStrip (a b : Real) (z : Complex) : Prop := a≤z.re ∧ z.re≤b

def openStrip (a b : Real) (z : Complex) : Prop := a<z.re ∧ z.re<b

/-- Maximum modulus on an unbounded vertical strip, via a rational damping factor. -/
theorem norm_le_one_on_strip {f : Complex → Complex} {a b M : Real}
    (cont : ContinuousOn f (closedStrip a b)) (analytic : AnalyticOn f (openStrip a b))
    (bounded : ∀ w, closedStrip a b w → cNorm (f w)≤M)
    (side : ∀ w, w.re=a ∨ w.re=b → cNorm (f w)≤1)
    {z : Complex} (hz : closedStrip a b z) : cNorm (f z)≤1 := by
  by_cases h : cNorm (f z)≤1
  · exact h
  let gap := cNorm (f z)-1
  let L := (cNorm (z-ofReal a)+1)/gap
  have hg : 0<gap := by dsimp [gap]; grind only
  have hn := cNorm_nonneg (z-ofReal a)
  have hL : 0<L := by dsimp [L]; ton_prove
  have scale : L*gap=cNorm (z-ofReal a)+1 := Field.div_mul_cancel (by grind only)
  let p := ofReal (a-L)
  have far (w : Complex) (hw : closedStrip a b w) : w≠p := by
    intro eq
    have ax := hw.1
    rw [eq] at ax
    change a≤a-L at ax
    grind only
  let v := fun w : Complex => ofReal L/(w-p)
  let g := fun w : Complex => f w*v w
  have av : AnalyticOn v (closedStrip a b) := fun w hw => (analyticAt_const (ofReal L) w).div_linear (far w hw)
  have cg : ContinuousOn g (closedStrip a b) := cont.mul av.continuousOn
  have denom (w : Complex) (hw : closedStrip a b w) : L≤cNorm (w-p) := by
    have hh := re_le_cNorm (w-p)
    change w.re-(a-L)≤_ at hh
    have := hw.1
    grind only
  have product (w : Complex) (hw : closedStrip a b w) : cNorm (g w)*cNorm (w-p)=cNorm (f w)*L := by
    have nne : w-p≠0 := by intro eq; apply far w hw; grind only
    have eq : g w*(w-p)=f w*ofReal L := by dsimp [g,v]; rw [Semiring.mul_assoc,Field.div_mul_cancel nne]
    have nv := congrArg cNorm eq
    simpa only [cNorm_mul,cNorm_ofReal_nonneg (Preorder.le_of_lt hL)] using nv
  let H := M*L+Real.abs z.im+1
  have mb := bounded z hz
  have mn : 0≤M := by have := cNorm_nonneg (f z); grind only
  have wl := OrderedRing.mul_nonneg mn (Preorder.le_of_lt hL)
  have ab : -Real.abs z.im≤z.im ∧ z.im≤Real.abs z.im ∧ 0≤Real.abs z.im := by unfold Real.abs; split <;> grind only
  have hb : M*L≤H := by dsimp [H]; grind only
  have rz : closedRectangle a b (-H) H z := ⟨hz.1,hz.2,by dsimp [H]; grind only,by dsimp [H]; grind only⟩
  have rect : cNorm (g z)≤1 := by
    apply norm_le_on_rectangle (a:=a) (b:=b) (c:=-H) (d:=H) (f:=g) (z:=z) _ _ _ rz
    · intro w hw ε he
      obtain ⟨r,hr,near⟩ := cg w ⟨hw.1,hw.2.1⟩ ε he
      exact ⟨r,hr,fun u hu => near u ⟨hu.1,hu.2.1⟩⟩
    · intro w hw
      obtain ⟨h₁,h₂,_,_⟩ := hw
      exact (analytic w ⟨h₁,h₂⟩).mul (av w ⟨Preorder.le_of_lt h₁,Preorder.le_of_lt h₂⟩)
    · intro w hw edge
      have inside : closedStrip a b w := ⟨hw.1,hw.2.1⟩
      have den := denom w inside
      have eq := product w inside
      have enough : cNorm (f w)*L≤cNorm (w-p) := by
        by_cases vertical : w.re=a ∨ w.re=b
        · have hh := OrderedRing.mul_le_mul_of_nonneg_right (side w vertical) (Preorder.le_of_lt hL)
          grind only
        have hh := OrderedRing.mul_le_mul_of_nonneg_right (bounded w inside) (Preorder.le_of_lt hL)
        have hh' := (coordinates_le_cNorm (w-p)).2
        change -cNorm (w-p)≤w.im-0 ∧ w.im-0≤cNorm (w-p) at hh'
        grind only
      by_cases yes : cNorm (g w)≤1
      · exact yes
      have := OrderedRing.mul_lt_mul_of_pos_right (show 1<cNorm (g w) by grind only) (show 0<cNorm (w-p) by grind only)
      grind only
  have lhs := OrderedRing.mul_le_mul_of_nonneg_right rect (cNorm_nonneg (z-p))
  have pr := product z hz
  have tri := cNorm_add_le (z-ofReal a) (ofReal L)
  have restore : z-ofReal a+ofReal L=z-p := by
    apply Complex.ext <;> simp only [p,sub_re,add_re,ofReal_re,sub_im,add_im,ofReal_im] <;> grind only
  rw [restore,cNorm_ofReal_nonneg (Preorder.le_of_lt hL)] at tri
  dsimp only [gap] at scale
  grind only

/-- Three-lines interpolation in logarithmic coordinates. -/
theorem hadamard_three_lines_exp {f : Complex → Complex} {a b x y M : Real} (hab : a<b)
    (cont : ContinuousOn f (closedStrip a b)) (analytic : AnalyticOn f (openStrip a b))
    (bounded : ∀ w, closedStrip a b w → cNorm (f w)≤M)
    (left : ∀ w : Complex, w.re=a → cNorm (f w)≤Real.exp x)
    (right : ∀ w : Complex, w.re=b → cNorm (f w)≤Real.exp y)
    {z : Complex} (hz : closedStrip a b z) :
    cNorm (f z)≤Real.exp ((1-(z.re-a)/(b-a))*x+((z.re-a)/(b-a))*y) := by
  let k := (y-x)/(b-a)
  have slope : k*(b-a)=y-x := Field.div_mul_cancel (show b-a≠0 by grind only)
  let W := fun w : Complex => exp (ofReal (-k)*w+ofReal (k*a-x))
  have anW (w : Complex) : AnalyticAt W w := (analyticAt_exp _).comp_affine _ _
  have normW (w : Complex) : cNorm (W w)=Real.exp (-(k*(w.re-a)+x)) := by
    dsimp only [W]; rw [cNorm_exp]; congr 1
    simp only [add_re,mul_re,ofReal_re,ofReal_im]; grind only
  let G := fun w : Complex => f w*W w
  have normG (w : Complex) : cNorm (G w)=cNorm (f w)*Real.exp (-(k*(w.re-a)+x)) := by
    dsimp only [G]; rw [cNorm_mul,normW]
  let upper := Real.exp (Real.abs k*(b-a)-x)
  have bG (w : Complex) (hw : closedStrip a b w) : cNorm (G w)≤M*upper := by
    have c := bounded w hw
    have mn : 0≤M := by have := cNorm_nonneg (f w); grind only
    have aw : a≤w.re := hw.1
    have wb : w.re≤b := hw.2
    have ak : -k≤Real.abs k := by unfold Real.abs; split <;> grind only
    have p := OrderedRing.mul_le_mul_of_nonneg_right ak (show 0≤w.re-a by grind only)
    have q := OrderedRing.mul_le_mul_of_nonneg_left (show w.re-a≤b-a by grind only) (Real.abs_nonneg k)
    have le := Real.exp_mono (show -(k*(w.re-a)+x)≤Real.abs k*(b-a)-x by grind only)
    rw [normG]
    exact IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right c (Preorder.le_of_lt (Real.exp_pos _)))
      (OrderedRing.mul_le_mul_of_nonneg_left le mn)
  have edge (w : Complex) (e : w.re=a ∨ w.re=b) : cNorm (G w)≤1 := by
    have inv (u : Real) (h : cNorm (f w)≤Real.exp u) (eq : k*(w.re-a)+x=u) : cNorm (G w)≤1 := by
      rw [normG,eq]
      have hh := OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt (Real.exp_pos (-u)))
      simpa only [← Real.exp_add,AddCommGroup.add_neg_cancel,Real.exp_zero] using hh
    rcases e with l | r
    · exact inv x (left w l) (by rw [l]; grind only)
    · exact inv y (right w r) (by rw [r]; grind only)
  have strip := norm_le_one_on_strip (f:=G) (cont.mul (AnalyticOn.continuousOn (fun w _ => anW w)))
    (fun w hw => (analytic w hw).mul (anW w)) bG edge hz
  rw [normG] at strip
  let value := k*(z.re-a)+x
  have le := OrderedRing.mul_le_mul_of_nonneg_right strip (Preorder.le_of_lt (Real.exp_pos value))
  change cNorm (f z)*Real.exp (-value)*Real.exp value≤1*Real.exp value at le
  rw [Semiring.mul_assoc,← Real.exp_add,show -value+value=0 by grind only,Real.exp_zero,Semiring.mul_one,Semiring.one_mul] at le
  have eq : value=(1-(z.re-a)/(b-a))*x+((z.re-a)/(b-a))*y := by dsimp [value,k]; ton_prove
  rwa [← eq]

/-- Hadamard's three-lines theorem, with nonnegative bounds on both boundary lines. -/
theorem hadamard_three_lines {f : Complex → Complex} {a b A B M : Real} (hab : a<b)
    (cont : ContinuousOn f (closedStrip a b)) (analytic : AnalyticOn f (openStrip a b))
    (bounded : ∀ w, closedStrip a b w → cNorm (f w)≤M)
    (hA : 0≤A) (hB : 0≤B)
    (left : ∀ w : Complex, w.re=a → cNorm (f w)≤A)
    (right : ∀ w : Complex, w.re=b → cNorm (f w)≤B)
    {z : Complex} (hz : closedStrip a b z) :
    cNorm (f z)≤A^(1-(z.re-a)/(b-a))*B^((z.re-a)/(b-a)) := by
  let t := (z.re-a)/(b-a)
  have alg : t*(b-a)=z.re-a := Field.div_mul_cancel (by grind only)
  have nt : 0≤t := by dsimp [t]; have := hz.1; ton_prove
  have upper : t≤1 := by have := hz.2; ton_prove
  have power_zero (q : Real) : q^(0 : Real)=1 := by
    change Real.rpow q 0=1; unfold Real.rpow; split <;> simp only [Semiring.zero_mul,Real.exp_zero,ite_true]
  have power_one (q : Real) (hq : 0≤q) : q^(1 : Real)=q := by
    by_cases pos : 0<q
    · rw [Real.rpow_of_pos pos,Semiring.one_mul,Real.exp_log pos]
    have eq : q=0 := by grind only
    change Real.rpow q 1=q; rw [eq]; unfold Real.rpow; grind only
  change cNorm (f z)≤A^(1-t)*B^t
  by_cases l : t=0
  · rw [l,show (1 : Real)-0=1 by grind only,power_one A hA,power_zero B,Semiring.mul_one]
    exact left z (by rw [l] at alg; grind only)
  by_cases r : t=1
  · rw [r,show (1 : Real)-1=0 by grind only,power_zero A,power_one B hB,Semiring.one_mul]
    exact right z (by rw [r] at alg; grind only)
  have all (x y : Real) (hx : A≤Real.exp x) (hy : B≤Real.exp y) :
      cNorm (f z)≤Real.exp ((1-t)*x+t*y) :=
    hadamard_three_lines_exp hab cont analytic bounded
      (fun w hw => IsPreorder.le_trans _ _ _ (left w hw) hx)
      (fun w hw => IsPreorder.le_trans _ _ _ (right w hw) hy) hz
  by_cases pos : 0<A ∧ 0<B
  · rw [Real.rpow_of_pos pos.1,Real.rpow_of_pos pos.2,←Real.exp_add]
    exact all _ _ (by rw [Real.exp_log pos.1]; exact IsPreorder.le_refl _) (by rw [Real.exp_log pos.2]; exact IsPreorder.le_refl _)
  have zero : cNorm (f z)=0 := by
    by_cases h : 0<cNorm (f z)
    · let s := Real.log (cNorm (f z))-1
      have bad : Real.exp s<cNorm (f z) := by
        have ord := Real.exp_strictMono (show s<Real.log (cNorm (f z)) by dsimp [s]; grind only)
        rwa [Real.exp_log h] at ord
      by_cases ha : A=0
      · let y := Real.log (B+1)
        let x := (s-t*y)/(1-t)
        have eq : (1-t)*x+t*y=s := by dsimp [x]; ton_prove
        have hh := all x y (by rw [ha]; exact Preorder.le_of_lt (Real.exp_pos _))
          (by dsimp [y]; rw [Real.exp_log (show 0<B+1 by grind only)]; grind only)
        rw [eq] at hh; grind only
      have hb : B=0 := by grind only
      let x := Real.log (A+1)
      let y := (s-(1-t)*x)/t
      have eq : (1-t)*x+t*y=s := by dsimp [y]; ton_prove
      have hh := all x y (by dsimp [x]; rw [Real.exp_log (show 0<A+1 by grind only)]; grind only)
          (by rw [hb]; exact Preorder.le_of_lt (Real.exp_pos _))
      rw [eq] at hh; grind only
    have := cNorm_nonneg (f z); grind only
  have nn (q u : Real) : 0≤q^u := by
    change 0≤Real.rpow q u; unfold Real.rpow; split
    · exact Preorder.le_of_lt (Real.exp_pos _)
    · split <;> grind only
  rw [zero]
  exact OrderedRing.mul_nonneg (nn _ _) (nn _ _)

end RH.GRH

/-! ## Compact Lipschitz bounds and improper Laplace integrals -/

namespace RH.GRH
open Kernel.Analysis Lean.Grind Std Complex

/-- A real function is Lipschitz on each compact interval, with an interval-dependent constant. -/
def Real.LocallyLipschitz (f : Real → Real) : Prop :=
  ∀ a b, a ≤ b → ∃ L : Real, 0 ≤ L ∧ ∀ x y, a ≤ x → x ≤ y → y ≤ b →
    -(L*(y-x)) ≤ f y-f x ∧ f y-f x ≤ L*(y-x)

theorem Real.abs_le_iff (x r : Real) : Real.abs x ≤ r ↔ -r ≤ x ∧ x ≤ r := by
  unfold Real.abs
  split <;> constructor <;> intro h <;> grind only

theorem Real.LocallyLipschitz.id : Real.LocallyLipschitz id :=
  fun _ _ _ => ⟨1,by grind only,fun x y _ h _ => by change -(1*(y-x)) ≤ y-x ∧ y-x ≤ 1*(y-x); grind only⟩

theorem Real.LocallyLipschitz.const (c : Real) : Real.LocallyLipschitz (fun _ => c) :=
  fun _ _ _ => ⟨0,by grind only,fun _ _ _ _ _ => by grind only⟩

theorem Real.LocallyLipschitz.add {f g : Real → Real}
    (hf : Real.LocallyLipschitz f) (hg : Real.LocallyLipschitz g) :
    Real.LocallyLipschitz (fun x => f x + g x) := by
  intro a b hab
  obtain ⟨A,hA,F⟩ := hf a b hab
  obtain ⟨B,hB,G⟩ := hg a b hab
  exact ⟨A+B,by grind only,fun x y hx hxy hy => by
    have := F x y hx hxy hy; have := G x y hx hxy hy; grind only⟩

theorem Real.LocallyLipschitz.scale {f : Real → Real} (hf : Real.LocallyLipschitz f) (c : Real) :
    Real.LocallyLipschitz (fun x => c*f x) := by
  intro a b hab
  obtain ⟨L,hL,slope⟩ := hf a b hab
  refine ⟨Real.abs c*L, OrderedRing.mul_nonneg (Real.abs_nonneg c) hL,fun x y hx hxy hy => ?_⟩
  obtain ⟨lo,hi⟩ := slope x y hx hxy hy
  by_cases hc : 0 ≤ c
  · rw [Real.abs_of_nonneg hc]
    have := OrderedRing.mul_le_mul_of_nonneg_left lo hc
    have := OrderedRing.mul_le_mul_of_nonneg_left hi hc
    grind only
  · rw [Real.abs_of_neg (by grind only : c<0)]
    have hn : 0 ≤ -c := by grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left lo hn
    have := OrderedRing.mul_le_mul_of_nonneg_left hi hn
    grind only

theorem Real.LocallyLipschitz.exp {f : Real → Real} (hf : Real.LocallyLipschitz f) :
    Real.LocallyLipschitz (fun x => Real.exp (f x)) := by
  intro a b hab
  obtain ⟨L,hL,slope⟩ := hf a b hab
  let M := f a + L*(b-a)
  have upper (x : Real) (hax : a≤x) (hxb : x≤b) : f x ≤ M := by
    have h := slope a x (by grind only) hax hxb
    have := OrderedRing.mul_le_mul_of_nonneg_left (show x-a≤b-a by grind only) hL
    dsimp [M]; grind only
  have hE : 0 ≤ Real.exp M := by have := Real.exp_pos M; grind only
  refine ⟨Real.exp M*L, OrderedRing.mul_nonneg hE hL,fun x y hx hxy hy => ?_⟩
  have hstep := slope x y hx hxy hy
  have hwidth : 0≤(Real.exp M*L)*(y-x) := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hE hL) (by grind only)
  by_cases inc : f x ≤ f y
  · have hsec := Real.exp_secant_le inc (upper y (by grind only) hy)
    have := OrderedRing.mul_le_mul_of_nonneg_left hstep.2 hE
    have := Real.exp_mono inc; grind only
  · have dec : f y ≤ f x := by grind only
    have hsec := Real.exp_secant_le dec (upper x hx (by grind only))
    have := OrderedRing.mul_le_mul_of_nonneg_left (show f x-f y ≤ L*(y-x) by grind only) hE
    have := Real.exp_mono dec; grind only

theorem Real.LocallyLipschitz.integrableOn {f : Real → Real} (hf : Real.LocallyLipschitz f)
    {a b : Real} (hab : a≤b) : ∃ I, HasIntegralOn (fun t => ofReal (f t)) a b I := by
  obtain ⟨L,hL,slope⟩ := hf a b hab
  let B := Real.abs (f a) + L*(b-a)
  have hwidth := OrderedRing.mul_nonneg hL (show 0≤b-a by grind only)
  have hB : 0 ≤ B := by have := Real.abs_nonneg (f a); dsimp [B]; grind only
  have bound (t : Real) (hat : a≤t) (htb : t≤b) : cNorm (ofReal (f t)) ≤ B := by
    have hfa := (Real.abs_le_iff (f a) (Real.abs (f a))).mp (IsPreorder.le_refl _)
    have hs := slope a t (by grind only) hat htb
    have := OrderedRing.mul_le_mul_of_nonneg_left (show t-a≤b-a by grind only) hL
    rw [cNorm_ofReal,Real.abs_le_iff]; dsimp [B]; grind only
  have r := integrableOn_mul_of_uniformlyContinuous (H := fun t => ofReal (f t)) (F := fun _ => 1) hab
    (show (0 : Real) ≤ 1 by grind only) hB
    (fun _ _ _ uv _ => ⟨_,hasIntegralOn_const uv 1⟩) (fun _ _ _ => by rw [cNorm_one]; grind only) bound
    (fun η hη => by
      obtain ⟨hδ,hscale⟩ := scale_tolerance_choice hL hη
      refine ⟨_,hδ,fun x y hx hxy hy dist => ?_⟩
      have hs := slope x y hx hxy hy
      have := OrderedRing.mul_le_mul_of_nonneg_left (show y-x ≤ η/(L+1) by grind only) hL
      rw [← ofReal_sub,cNorm_ofReal,Real.abs_le_iff]
      grind only)
  simpa only [Semiring.mul_one] using r

theorem Real.LocallyLipschitz.bounded {f : Real → Real} (hf : Real.LocallyLipschitz f)
    {a b : Real} (hab : a≤b) : ∃ B : Real, 0≤B ∧ ∀t, a≤t → t≤b → Real.abs (f t)≤B := by
  obtain ⟨_,h⟩ := hf.integrableOn hab
  obtain ⟨B,hB,hbound⟩ := h.bounded
  exact ⟨B,hB,fun t ha hb => by simpa only [cNorm_ofReal] using hbound t ha hb⟩

theorem Real.LocallyLipschitz.mul {f g : Real → Real} (hf : Real.LocallyLipschitz f) (hg : Real.LocallyLipschitz g) :
    Real.LocallyLipschitz (fun x => f x*g x) := by
  intro a b hab
  obtain ⟨A,hA,FA⟩ := hf.bounded hab
  obtain ⟨B,hB,GB⟩ := hg.bounded hab
  obtain ⟨L,hL,FL⟩ := hf a b hab
  obtain ⟨K,hK,GK⟩ := hg a b hab
  have hC : 0 ≤ A*K+B*L := by have := OrderedRing.mul_nonneg hA hK; have := OrderedRing.mul_nonneg hB hL; grind only
  refine ⟨_,hC,fun u v hu huv hv => ?_⟩
  let x := ofReal (f v)*(ofReal (g v)-ofReal (g u))
  let y := ofReal (g u)*(ofReal (f v)-ofReal (f u))
  have htri := cNorm_add_le x y
  have he : x+y=ofReal (f v*g v-f u*g u) := by
    dsimp [x,y]; rw [ofReal_sub,ofReal_mul,ofReal_mul]; grind only
  rw [he,cNorm_ofReal] at htri
  have hx : cNorm x ≤ A*(K*(v-u)) := by
    dsimp [x]; rw [cNorm_mul,← ofReal_sub,cNorm_ofReal,cNorm_ofReal]
    have hgu := (Real.abs_le_iff _ _).mpr (GK u v hu huv hv)
    have hfv := FA v (by grind only) hv
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hgu (Real.abs_nonneg (f v))
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hfv (OrderedRing.mul_nonneg hK (show 0≤v-u by grind only))
    grind only
  have hy : cNorm y ≤ B*(L*(v-u)) := by
    dsimp [y]; rw [cNorm_mul,← ofReal_sub,cNorm_ofReal,cNorm_ofReal]
    have hfu := (Real.abs_le_iff _ _).mpr (FL u v hu huv hv)
    have hgu := GB u hu (by grind only)
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hfu (Real.abs_nonneg (g u))
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_right hgu (OrderedRing.mul_nonneg hL (show 0≤v-u by grind only))
    grind only
  apply (Real.abs_le_iff _ _).mp
  grind only

theorem Real.log_mono_positive {x y : Real} (hx : 0<x) (hxy : x≤y) : Real.log x ≤ Real.log y := by
  by_cases h : Real.log y < Real.log x
  · have := Real.lt_of_log_lt (show 0<y by grind only) hx h; grind only
  · grind only

theorem Real.log_secant_le {a x y : Real} (ha : 0<a) (hax : a≤x) (hxy : x≤y) :
    Real.log y-Real.log x ≤ a⁻¹*(y-x) := by
  have hx : 0<x := by grind only
  have hy : 0<y := by grind only
  have h := Real.add_one_le_exp (Real.log y-Real.log x)
  rw [Ring.sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hx, Real.exp_log hy] at h
  have := Field.mul_inv_cancel (show x ≠ 0 by grind only)
  have hi := Real.inv_antitone_pos ha hax
  have := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0≤y-x by grind only)
  grind only

/-- An exponential of a complex multiple of a bounded Lipschitz real argument is uniformly continuous on a compact interval. -/
theorem complexExp_weight_bounds {G : Real → Real} {a b A L : Real} (s : Complex) (hL : 0≤L)
    (bd : ∀ x, a≤x → x≤b → Real.abs (G x) ≤ A)
    (slope : ∀ u v, a≤u → u≤v → v≤b → Real.abs (G v-G u) ≤ L*(v-u)) :
    ∃ B : Real, 0≤B ∧ (∀x, a≤x → x≤b → cNorm (exp (s*ofReal (G x))) ≤ B) ∧
      ∀ η : Real, 0<η → ∃ δ : Real, 0<δ ∧ ∀u v, a≤u → u≤v → v≤b → v-u<δ →
        cNorm (exp (s*ofReal (G v))-exp (s*ofReal (G u)))≤η := by
  let S := cNorm s
  let B := Real.exp (S*A)
  have hS : 0 ≤ S := cNorm_nonneg s
  have hB : 0 ≤ B := by have := Real.exp_pos (S*A); dsimp [B]; grind only
  have bounds (x : Real) (ha : a≤x) (hb : x≤b) : cNorm (exp (s*ofReal (G x)))≤B := by
    rw [cNorm_exp]
    apply Real.exp_mono
    have h := (coordinates_le_cNorm (s*ofReal (G x))).1.2
    rw [cNorm_mul,cNorm_ofReal] at h
    have := OrderedRing.mul_le_mul_of_nonneg_left (bd x ha hb) hS
    dsimp [S] at *; grind only
  refine ⟨B,hB,bounds,fun η hη => ?_⟩
  have sl : 0≤S*L := OrderedRing.mul_nonneg hS hL
  have all : 0≤(2*B)*(S*L) := OrderedRing.mul_nonneg (by grind only) sl
  obtain ⟨δ₁,small⟩ := scale_tolerance_choice sl (show (0:Real)<1 by grind only)
  obtain ⟨δ₂,tol⟩ := scale_tolerance_choice all hη
  obtain ⟨δ,hδ,d₁,d₂⟩ := common_radius δ₁ δ₂
  refine ⟨δ,hδ,fun u v hu huv hv width => ?_⟩
  let w := s*ofReal (G v-G u)
  have hw : cNorm w ≤ (S*L)*(v-u) := by
    dsimp [w]; rw [cNorm_mul,cNorm_ofReal]
    have := OrderedRing.mul_le_mul_of_nonneg_left (slope u v hu huv hv) hS
    dsimp [S] at *; grind only
  have hw1 : cNorm w≤1 := by
    have := OrderedRing.mul_le_mul_of_nonneg_left (show v-u≤1/(S*L+1) by grind only) sl
    grind only
  have rem := exp_sub_linear_le_sq hw1
  have tri := cNorm_add_le (exp w-(1+w)) w
  rw [show exp w-(1+w)+w=exp w-1 by grind only] at tri
  have sq := OrderedRing.mul_le_mul_of_nonneg_right hw1 (cNorm_nonneg w)
  have hdiff : cNorm (exp w-1)≤2*cNorm w := by grind only
  have hfactor : exp (s*ofReal (G v))-exp (s*ofReal (G u))=exp (s*ofReal (G u))*(exp w-1) := by
    rw [show s*ofReal (G v) = s*ofReal (G u)+w by dsimp [w]; rw [ofReal_sub]; grind only, exp_add]
    grind only
  rw [hfactor,cNorm_mul]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (bounds u hu (by grind only)) (cNorm_nonneg (exp w-1))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hdiff hB
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left hw (show 0≤2*B by grind only)
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left (show v-u≤η/((2*B)*(S*L)+1) by grind only) all
  grind only

theorem HasIntegralOn.norm_le_constOn {f : Real → Complex} {a b B : Real} {I : Complex}
    (h : HasIntegralOn f a b I) (bd : ∀ t, a≤t → t≤b → cNorm (f t)≤B) :
    cNorm I ≤ (b-a)*B := by
  by_cases good : cNorm I ≤ (b-a)*B
  · exact good
  let e := cNorm I-(b-a)*B
  have he : 0<e := by dsimp [e]; grind only
  obtain ⟨δ,hδ,small⟩ := h.2 e he
  obtain ⟨P,hP⟩ := TaggedPartition.exists_fine h.1 hδ
  have step := small P hP
  have norm := P.norm_sum_le_constOn bd
  have tri := cNorm_add_le (P.riemannSum f) (-(P.riemannSum f-I))
  rw [show P.riemannSum f + -(P.riemannSum f-I)=I by grind only,cNorm_neg] at tri
  dsimp [e] at step; grind only

/-- For a function integrable up to zero, the usual cutoffs [0,R] have the same improper limit. -/
theorem HasIntegralIoi.fromZero {f : Real → Complex} {z : Complex} (h : HasIntegralIoi f z)
    (proper : ∀ b, 0≤b → ∃I, HasIntegralOn f 0 b I) {ε : Real} (he : 0<ε) :
    ∃R : Real, 0<R ∧ ∀ b, R≤b → ∀ J, HasIntegralOn f 0 b J → cNorm (J-z)<ε := by
  have half : 0<ε/2 := by grind only
  obtain ⟨r,R,hr,hrR,tail⟩ := h.2 (ε/2) half
  obtain ⟨U,hU⟩ := proper 1 (by grind only)
  obtain ⟨B,hB,bd⟩ := hU.bounded
  obtain ⟨hδ,hscale⟩ := scale_tolerance_choice hB half
  obtain ⟨r₁,hr₁,hrr,hδr⟩ := common_radius hr hδ
  obtain ⟨a,ha,ha₁,ha₂⟩ := common_radius hr₁ (show (0:Real)<1 by grind only)
  obtain ⟨A,hA⟩ := proper a (by grind only)
  have bound := hA.norm_le_constOn (fun t ht hta => bd t ht (by grind only))
  have small := OrderedRing.mul_le_mul_of_nonneg_right (show a≤ε/2/(B+1) by grind only) hB
  refine ⟨R,by grind only,fun b hb J hJ => ?_⟩
  obtain ⟨C,hC⟩ := h.1 a b ha (by grind only)
  have close := tail a b ha (by grind only) hb C hC
  have eq := HasIntegralOn.endpoint_add hA hC hJ
  have tri := cNorm_add_le A (C-z)
  rw [show A+(C-z)=J-z by grind only] at tri
  grind only

theorem HasIntegralLine.of_halves {f : Real → Complex} {x y : Complex}
    (proper : ∀ a b, a≤b → ∃ I, HasIntegralOn f a b I)
    (left : HasIntegralIoi (fun t => f (-t)) x) (right : HasIntegralIoi f y) :
    HasIntegralLine f (x+y) := by
  refine ⟨proper,fun ε he => ?_⟩
  have half : 0<ε/2 := by grind only
  obtain ⟨R,hR,tailR⟩ := right.fromZero (fun b hb => proper 0 b hb) half
  have properL (b : Real) (hb : 0≤b) : ∃I, HasIntegralOn (fun t => f (-t)) 0 b I := by
    obtain ⟨I,hI⟩ := proper (-b) 0 (by grind only)
    refine ⟨I, HasIntegralOn.reflect ?_⟩
    simpa only [show -(0 : Real) = 0 by grind only] using hI
  obtain ⟨L,hL,tailL⟩ := left.fromZero properL half
  refine ⟨-L,R,by grind only,fun a b ha hb I hI => ?_⟩
  obtain ⟨A,hA⟩ := proper a 0 (by grind only)
  obtain ⟨B,hB⟩ := proper 0 b (by grind only)
  have mirror : HasIntegralOn (fun t => f (-t)) 0 (-a) A := HasIntegralOn.reflect (by
    simpa only [AddCommGroup.neg_neg,show -(0 : Real) = 0 by grind only] using hA)
  have h₁ := tailL (-a) (by grind only) A mirror
  have h₂ := tailR b hb B hB
  have eq := HasIntegralOn.endpoint_add hA hB hI
  have tri := cNorm_add_le (A-x) (B-y)
  rw [show (A-x)+(B-y)=I-(x+y) by grind only] at tri
  grind only

theorem HasIntegralIoi.of_comp_exp {f : Real → Complex} {z : Complex} (proper : LocallyIntegrableIoi f)
    (h : HasIntegralLine (fun v => ofReal (Real.exp v)*f (Real.exp v)) z) :
    HasIntegralIoi f z := by
  refine ⟨proper,fun ε he => ?_⟩
  obtain ⟨l,r,hlr,tail⟩ := h.2 ε he
  refine ⟨Real.exp l,Real.exp r,Real.exp_pos l,Real.exp_mono hlr,fun a b ha hal hrb I hI => ?_⟩
  have hb : 0<b := by have := Real.exp_pos r; grind only
  have hab := hI.1
  have low := Real.log_mono_positive ha hal
  have high := Real.log_mono_positive (Real.exp_pos r) hrb
  rw [Real.log_exp] at low high
  have orig : HasIntegralOn f (Real.exp (Real.log a)) (Real.exp (Real.log b)) I := by
    simpa only [Real.exp_log ha,Real.exp_log hb] using hI
  exact tail _ _ low high I (orig.comp_exp (Real.log_mono_positive ha hab))

theorem integrableOn_exp_real_weight {G F : Real → Real} (hF : Real.LocallyLipschitz F)
    {a b A L : Real} (hab : a≤b) (hL : 0≤L)
    (bound : ∀ t, a≤t → t≤b → Real.abs (G t)≤A)
    (slope : ∀ u v, a≤u → u≤v → v≤b → Real.abs (G v-G u)≤L*(v-u)) (s : Complex) :
    ∃ I, HasIntegralOn (fun t => exp (s*ofReal (G t))*ofReal (F t)) a b I := by
  obtain ⟨B,hB,BD,modulus⟩ := complexExp_weight_bounds s hL bound slope
  obtain ⟨K,hK,KD⟩ := hF.bounded hab
  exact integrableOn_mul_of_uniformlyContinuous hab hK hB
    (fun _ _ _ h _ => hF.integrableOn h)
    (fun t ht htb => by rw [cNorm_ofReal]; exact KD t ht htb) BD modulus

theorem HasDerivAt.add {f g : Complex → Complex} {v w z : Complex}
    (hf : HasDerivAt f v z) (hg : HasDerivAt g w z) :
    HasDerivAt (fun x => f x + g x) (v+w) z := by
  intro ε he
  have half : 0<ε/2 := by grind only
  obtain ⟨a,ha,fd⟩ := hf (ε/2) half
  obtain ⟨b,hb,gd⟩ := hg (ε/2) half
  obtain ⟨r,hr,ra,rb⟩ := common_radius ha hb
  refine ⟨r,hr,fun h hn hsmall => ?_⟩
  have F := fd h hn (by grind only)
  have G := gd h hn (by grind only)
  have tri := cNorm_add_le ((f (z+h)-f z)/h-v) ((g (z+h)-g z)/h-w)
  have eq : (f (z+h)+g (z+h)-(f z+g z))/h-(v+w) =
      ((f (z+h)-f z)/h-v)+((g (z+h)-g z)/h-w) := by simp only [Field.div_eq_mul_inv]; grind only
  rw [eq]; grind only

theorem HasDerivAt.translate {f : Complex → Complex} {v z : Complex} (a : Complex)
    (hf : HasDerivAt f v (z+a)) : HasDerivAt (fun x => f (x+a)) v z := by
  intro ε he
  obtain ⟨r,hr,H⟩ := hf ε he
  exact ⟨r,hr,fun h hn hs => by simpa only [show z+h+a=z+a+h by grind only] using H h hn hs⟩

theorem HasDerivAt.reflect {f : Complex → Complex} {v z : Complex} (a : Complex)
    (hf : HasDerivAt f v (a-z)) : HasDerivAt (fun x => f (a-x)) (-v) z := by
  intro ε he
  obtain ⟨r,hr,H⟩ := hf ε he
  refine ⟨r,hr,fun h hn hs => ?_⟩
  have hneg : -h≠0 := by intro eq; apply hn; grind only
  have ok := H (-h) hneg (by simpa only [cNorm_neg] using hs)
  rw [show a-z+(-h)=a-(z+h) by grind only] at ok
  have eq (w : Complex) : w/h-(-v) = -(w/(-h)-v) := by
    simp only [Field.div_eq_mul_inv,Field.inv_neg]; grind only
  rw [eq,cNorm_neg]
  exact ok

theorem HasDerivAt.congr_ball {f g : Complex → Complex} {v z : Complex} {R : Real}
    (hf : HasDerivAt f v z) (hr : 0<R) (equal : ∀ h, cNorm h<R → f (z+h)=g (z+h)) :
    HasDerivAt g v z := by
  have center := equal 0 (by rwa [cNorm_zero])
  rw [Semiring.add_zero] at center
  intro ε he
  obtain ⟨δ,hδ,H⟩ := hf ε he
  obtain ⟨d,hd,h₁,h₂⟩ := common_radius hδ hr
  refine ⟨d,hd,fun h hn hs => ?_⟩
  rw [← equal h (by grind only),←center]
  exact H h hn (by grind only)

theorem Complex.ofReal_inv (x : Real) : ofReal x⁻¹ = (ofReal x)⁻¹ := by
  by_cases hz : x=0
  · rw [hz,Field.inv_zero]; change (0:Complex)=0⁻¹; rw [Field.inv_zero]
  have nz : ofReal x≠0 := by intro h; have := congrArg Complex.re h; exact hz this
  have eq : ofReal x*ofReal x⁻¹=1 := by rw [←ofReal_mul,Field.mul_inv_cancel hz]; rfl
  rw [←Semiring.one_mul (ofReal x⁻¹),← Field.inv_mul_cancel nz,Semiring.mul_assoc,eq,Semiring.mul_one]

theorem hasIntegralIoi_real_exp_neg_mul {c : Real} (hc : 0<c) :
    HasIntegralIoi (fun v => ofReal (Real.exp (-(c*v)))) (ofReal c⁻¹) := by
  have h := hasIntegralIoi_laplace_pow (s:=ofReal c) hc 0
  have cast (v : Real) : -(ofReal c*ofReal v)=ofReal (-(c*v)) := by rw [← ofReal_mul]; ton_prove
  have eq : (fun t : Real => (ofReal t)^0*exp (-(ofReal c*ofReal t))) = (fun t => ofReal (Real.exp (-(c*t)))) := by
    funext t; rw [Semiring.pow_zero,Semiring.one_mul,cast,exp_ofReal]
  rw [eq] at h
  change HasIntegralIoi _ ((1:Complex)/(ofReal c)^1) at h
  simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Field.div_eq_mul_inv,ofReal_inv] using h

theorem norm_laplace_zero_le {E : Real → Real} {s : Complex} {c C : Real} (hc : 0<c) (hC : 0≤C)
    (decay : 2+c≤s.re) (growth : ∀ v, 0≤v → Real.abs (E v) ≤ C*Real.exp v)
    (integrable : IntegrableIoi (laplaceMomentKernel E 0 s)) : cNorm (intIoi (laplaceMomentKernel E 0 s)) ≤ C*c⁻¹ := by
  obtain ⟨x,hx⟩ := integrable
  have major := (hasIntegralIoi_real_exp_neg_mul hc).mul_left (ofReal C)
  have hmajor : HasIntegralIoi (fun v => ofReal (C*Real.exp (-(c*v)))) (ofReal (C*c⁻¹)) := by
    simpa only [ofReal_mul] using major
  rw [hx.intIoi_eq]
  change cNorm x ≤ (ofReal (C*c⁻¹)).re
  apply hx.norm_le_of_bound hmajor
  intro v hv
  unfold laplaceMomentKernel
  rw [Semiring.pow_zero,Semiring.one_mul,cNorm_mul,cNorm_ofReal,cNorm_exp,
    show ((1-s)*ofReal v).re=(1-s.re)*v by ton_prove]
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (growth v (by grind only)) (Preorder.le_of_lt (Real.exp_pos ((1-s.re)*v)))
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right (show 2-s.re≤ -c by grind only) (show 0≤v by grind only)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left (Real.exp_mono (show v+(1-s.re)*v ≤ -(c*v) by grind only)) hC
  rw [Real.exp_add] at h₃
  grind only

end RH.GRH

/-! ## Recentring Taylor series and logarithmic residues -/

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Nonnegative diagonal totals control all finite subsums on the natural-number square. -/
theorem summable_of_summable_diagonal_norm {f : Nat × Nat → Complex}
    (h : Summable (fun n => ofReal (sumRealOver (fun i => cNorm (f (i,n-i))) (List.range (n+1))))) :
    Summable (fun p => ofReal (cNorm (f p))) := by
  let diag := fun n => (List.range (n+1)).map (fun i => (i,n-i))
  have positive n : 0≤sumRealOver (fun i => cNorm (f (i,n-i))) (List.range (n+1)) :=
    sumRealOver_le_of_subset (J:=[]) (fun _ => cNorm_nonneg _) List.nodup_nil (by simp)
  obtain ⟨B,bound⟩ := subsums_bdd_of_summable positive h
  apply summable_of_nonneg_subsums_bounded (fun _ => cNorm_nonneg _)
  refine ⟨B,fun L hL => ?_⟩
  obtain ⟨K,hK,covers⟩ := exists_nodup_cover (L.map (fun (p : Nat × Nat) => p.1+p.2))
  have included : L ⊆ K.flatMap diag := by
    rintro ⟨i,j⟩ hp
    have mem := covers (List.mem_map.mpr ⟨(i,j),hp,rfl⟩)
    exact List.mem_flatMap.mpr ⟨i+j,mem,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),by simp only [Nat.add_sub_cancel_left]⟩⟩
  have upper := sumRealOver_le_of_subset (fun p => cNorm_nonneg (f p)) hL included
  have eq : sumRealOver (fun p => cNorm (f p)) (K.flatMap diag)=
      sumRealOver (fun n => sumRealOver (fun i => cNorm (f (i,n-i))) (List.range (n+1))) K := by
    simp only [diag,sumRealOver,listSum_flatMap,listSum_map]
  rw [eq] at upper; exact IsPreorder.le_trans _ _ _ upper (bound K hK)

/-- Binomial expansion of each old Taylor coefficient at a new center. -/
def binomialTaylorTerm (a : Nat → Complex) (x y : Complex) (p : Nat × Nat) : Complex :=
  a (p.1+p.2) * (fact (p.1+p.2) : Complex) * (expTerm x p.1 * expTerm y p.2)

theorem binomialTaylorTerm_diagonal (a : Nat → Complex) (x y : Complex) (n : Nat) :
    sumOver (fun i => binomialTaylorTerm a x y (i,n-i)) (List.range (n+1)) = a n*(x+y)^n := by
  have e : sumOver (fun i => binomialTaylorTerm a x y (i,n-i)) (List.range (n+1)) =
      sumOver (fun i => (a n*(fact n : Complex))*(expTerm x i * expTerm y (n-i))) (List.range (n+1)) := by
    apply listSum_congr_on
    intro i hi
    have le := List.mem_range.mp hi
    change a (i+(n-i))*(fact (i+(n-i)) : Complex)*_ = _
    rw [show i+(n-i)=n by omega]
  rw [e]
  change listSum _ _=_
  rw [listSum_scale]
  change (a n*(fact n : Complex))*sumOver _ _=_
  rw [Complex.Taylor.range_eq_sumN,Taylor.expTerm_convolution,expTerm]
  have cast : (fact n : Complex)*ofReal (Real.ofRat ((fact n : Rat)⁻¹))=1 := by
    have rat := Rat.mul_inv_cancel (fact n : Rat) (fun h => by have := Rat.natCast_pos.mpr (fact_pos n); grind only)
    change ofReal (Real.ofRat (fact n : Rat))*ofReal (Real.ofRat ((fact n : Rat)⁻¹))=1
    rw [← ofReal_mul,← Real.ofRat_mul,rat]; rfl
  grind only

private theorem binomialTaylorTerm_absolute {f a z r} (H : HasPowerSeriesOnBall f a z r) {x y : Complex}
    (hr : cNorm x+cNorm y<r) : Summable (fun p => ofReal (cNorm (binomialTaylorTerm a x y p))) := by
  let b := fun k => ofReal (cNorm (a k))
  let X := ofReal (cNorm x)
  let Y := ofReal (cNorm y)
  have norm (p : Nat × Nat) : ofReal (cNorm (binomialTaylorTerm a x y p))=binomialTaylorTerm b X Y p := by
    unfold binomialTaylorTerm
    rw [cNorm_mul,cNorm_mul,cNorm_mul,cNorm_natCast,Real.coeffNorm,Real.coeffNorm]
    simp only [ofReal_mul,ofReal_pow,b,X,Y,expTerm]
    rfl
  let R := cNorm x+cNorm y
  have rp : 0≤R := by have := cNorm_nonneg x; have := cNorm_nonneg y; dsimp [R]; grind only
  have cut : z+ofReal R-z=ofReal R := by grind only
  have abs := H.absolute (w:=z+ofReal R) (by rw [cut,cNorm_ofReal_nonneg rp]; exact hr)
  rw [cut] at abs
  apply summable_of_summable_diagonal_norm
  suffices eq : (fun n => ofReal (sumRealOver (fun i => cNorm (binomialTaylorTerm a x y (i,n-i))) (List.range (n+1)))) =
      (fun n => ofReal (cNorm (a n*(ofReal R)^n))) by rwa [eq]
  funext n
  rw [← listSum_hom ofReal (show ofReal 0=0 by rfl) ofReal_add]
  simp only [norm]
  change sumOver (fun i => binomialTaylorTerm b X Y (i,n-i)) _ = _
  rw [binomialTaylorTerm_diagonal,cNorm_mul,cNorm_pow,cNorm_ofReal_nonneg rp,ofReal_mul,ofReal_pow]
  dsimp [b,X,Y,R]; rw [ofReal_add]

/-- The re-centered coefficients are the infinite rows of the binomial expansion.
    The horizontal increment h scales a fixed row by h^i, even outside the original disc. -/
theorem HasPowerSeriesOnBall.recenter {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {w : Complex} (hw : cNorm (w-z)<r) :
    ∃ t b, HasPowerSeriesOnBall f b w t ∧ ∀ h i,
      HasSum (fun j => binomialTaylorTerm a h (w-z) (i,j)) (b i*h^i) := by
  let u := w-z
  let t := (r-cNorm u)/2
  let T := ofReal t
  have tp : 0<t := by dsimp [t,u]; grind only
  have Tnorm : cNorm T=t := cNorm_ofReal_nonneg (Preorder.le_of_lt tp)
  have Tn : T≠0 := by intro eq; rw [eq,cNorm_zero] at Tnorm; grind only
  have budget : cNorm T+cNorm u<r := by rw [Tnorm]; dsimp [t,u]; grind only
  let base := binomialTaylorTerm a T u
  have absB := binomialTaylorTerm_absolute H budget
  let B := fun i => tsum (fun j => base (i,j))
  have ratio (h : Complex) (i : Nat) : HasSum (fun j => binomialTaylorTerm a h u (i,j)) ((B i*(T⁻¹)^i)*h^i) := by
    let F := binomialTaylorTerm a h u
    have row := hasSum_tsum_of_summable (summable_prod_row absB i)
    have scaled := row.mul_left ((h*T⁻¹)^i)
    rw [show (B i*(T⁻¹)^i)*h^i=(h*T⁻¹)^i*B i by rw [CommSemiring.mul_pow]; grind only]
    suffices e : (fun j => (h*T⁻¹)^i*base (i,j))=fun j => F (i,j) by
      change HasSum (fun j => (h*T⁻¹)^i*base (i,j)) _ at scaled
      rwa [e] at scaled
    funext j
    have powers : (h*T⁻¹)^i*T^i=h^i := by
      rw [←CommSemiring.mul_pow,Semiring.mul_assoc,Field.inv_mul_cancel Tn,Semiring.mul_one]
    dsimp only [base,F,binomialTaylorTerm,expTerm]
    grind only
  refine ⟨t,fun i => B i*(T⁻¹)^i,⟨tp,?_⟩,ratio⟩
  intro v hv
  let h := v-w
  have room : cNorm h+cNorm u<r := by change cNorm (v-w)<t at hv; dsimp only [h]; grind only
  have gap : v-z=h+u := by dsimp [h,u]; grind only
  have old := H.2 v (by rw [gap]; exact Preorder.lt_of_le_of_lt (cNorm_add_le _ _) room)
  let F := binomialTaylorTerm a h u
  have absF := binomialTaylorTerm_absolute H room
  obtain ⟨S,hs⟩ := summable_of_summable_norm absF
  have D := hs.diagonals
  simp only [binomialTaylorTerm_diagonal] at D
  rw [gap] at old
  have eq : S=f v := D.unique old
  have rows := hasSum_prod_rows hs (summable_prod_row absF)
  have inner := funext (fun i => (ratio h i).tsum_eq)
  change HasSum (fun i => tsum (fun j => F (i,j))) S at rows
  rwa [inner,eq] at rows

/-- A power series represents an analytic germ at each interior point of its disc. -/
theorem HasPowerSeriesOnBall.analyticAt_inside {f a z r} (H : HasPowerSeriesOnBall f a z r)
    {w : Complex} (hw : cNorm (w-z)<r) : AnalyticAt f w := by
  obtain ⟨t,b,Hb,_⟩ := H.recenter hw
  exact ⟨t,Hb.1,b,Hb.2⟩

/-- Analyticity is an open condition. -/
theorem AnalyticAt.neighborhood {f : Complex → Complex} {z : Complex} (h : AnalyticAt f z) :
    ∃ r : Real, 0<r ∧ AnalyticOn f (fun w => cNorm (w-z)<r) := by
  obtain ⟨r,hr,a,series⟩ := h
  have H : HasPowerSeriesOnBall f a z r := ⟨hr,series⟩
  exact ⟨r,hr,fun _ hw => H.analyticAt_inside hw⟩

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis

theorem AnalyticAt.analytic_deriv {f : Complex → Complex} {z : Complex} (h : AnalyticAt f z) :
    AnalyticAt (RH.GRH.deriv f) z := by
  obtain ⟨r,hr,a,rep⟩ := h
  obtain ⟨s,H⟩ := (show HasPowerSeriesOnBall f a z r from ⟨hr,rep⟩).derivative
  exact ⟨s,H.1,_,H.2⟩

/-- The product rule follows by reading the linear coefficient of the Cauchy product. -/
theorem AnalyticAt.deriv_mul {f g : Complex → Complex} {z : Complex}
    (hf : AnalyticAt f z) (hg : AnalyticAt g z) :
    deriv (fun w => f w*g w) z = deriv f z*g z + f z*deriv g z := by
  obtain ⟨r,hr,a,ra⟩ := hf
  obtain ⟨s,hs,b,rb⟩ := hg
  have A : HasPowerSeriesOnBall f a z r := ⟨hr,ra⟩
  have B : HasPowerSeriesOnBall g b z s := ⟨hs,rb⟩
  obtain ⟨_,H⟩ := A.mul B
  rw [H.hasDerivAt.deriv_eq,A.hasDerivAt.deriv_eq,B.hasDerivAt.deriv_eq,A.center,B.center]
  change a 0*b 1+(a 1*b 0+0) = a 1*b 0 + a 0*b 1
  grind only

theorem AnalyticAt.pow {f : Complex → Complex} {z : Complex} (hf : AnalyticAt f z) (n : Nat) :
    AnalyticAt (fun w => f w^n) z := by
  induction n with
  | zero => simpa only [Semiring.pow_zero] using analyticAt_const 1 z
  | succ n ih => simpa only [Semiring.pow_succ] using ih.mul hf

private theorem centered_power_product_deriv {u : Complex → Complex} {z w : Complex}
    (hu : AnalyticAt u w) (n : Nat) :
    (w-z)*deriv (fun v => (v-z)^n*u v) w =
      (n : Complex)*(w-z)^n*u w + (w-z)^(n+1)*deriv u w := by
  let x := fun v : Complex => v-z
  have ax : AnalyticAt x w := (analyticAt_id w).add (analyticAt_const (-z) w)
  have dx : deriv x w=1 := by
    have h := (hasDerivAt_id w).add (hasDerivAt_const (-z) w)
    exact h.deriv_eq.trans (Semiring.add_zero _)
  have regular (k : Nat) := (ax.pow k).mul hu
  change x w*deriv (fun v => x v^n*u v) w = (n:Complex)*x w^n*u w+x w^(n+1)*deriv u w
  induction n with
  | zero => simp only [Semiring.natCast_zero,Semiring.pow_zero,Semiring.one_mul,Semiring.zero_mul,
      Semiring.pow_one,AddCommMonoid.zero_add]
  | succ k ih =>
    have fn : (fun v => x v^(k+1)*u v) = fun v => (x v^k*u v)*x v := by
      funext v; rw [Semiring.pow_succ]; grind only
    rw [fn,(regular k).deriv_mul ax,dx,Semiring.natCast_succ,Semiring.pow_succ _ (k+1),Semiring.pow_succ _ k]
    change x w*(deriv (fun v => x v^k*u v) w*x w+x w^k*u w*1) = _
    grind only

/-- Multiplying the logarithmic derivative by the local coordinate recovers the
    multiplicity of a finite-order zero as a punctured limit. -/
theorem HasAnalyticOrderAt.tendsto_sub_mul_logDeriv {f : Complex → Complex} {z : Complex} {n : Nat}
    (h : HasAnalyticOrderAt f z n) :
    ∀ ε : Real, 0<ε → ∃ δ : Real, 0<δ ∧ ∀ w : Complex, w≠z → cNorm (w-z)<δ →
      cNorm ((w-z)*logDeriv f w-(n : Complex))<ε := by
  obtain ⟨u,hu,uz,r,hr,repr⟩ := h
  obtain ⟨k,hk,ua⟩ := hu.neighborhood
  have uzpos : 0<cNorm (u z) := by have := cNorm_nonneg (u z); have := cNorm_eq_zero_iff (u z); grind only
  let l := cNorm (u z)/2
  have lp : 0<l := by dsimp [l]; grind only
  obtain ⟨a,ha,unear⟩ := hu.continuousAt l lp
  obtain ⟨b,hb,dnear⟩ := hu.analytic_deriv.continuousAt 1 (by grind only)
  let B := cNorm (deriv u z)+1
  have bp : 0<B := by dsimp [B]; have := cNorm_nonneg (deriv u z); grind only
  intro ε he
  obtain ⟨p,hp,pa,pb⟩ := common_radius ha hb
  obtain ⟨q,hq,qk,qr⟩ := common_radius hk hr
  obtain ⟨t,ht,tp,tq⟩ := common_radius hp hq
  obtain ⟨d,hd,dt,db⟩ := common_radius ht (show 0<ε*l/B by ton_prove)
  refine ⟨d,hd,fun w wz hw => ?_⟩
  have aw := ua w (by change cNorm (w-z)<k; grind only)
  have close := unear w (by grind only)
  have dclose := dnear w (by grind only)
  have triangle := cNorm_add_le (u z-u w) (u w)
  have swap : u z-u w= -(u w-u z) := by grind only
  rw [show u z-u w+u w=u z by grind only,swap,cNorm_neg] at triangle
  have lower : l<cNorm (u w) := by dsimp [l] at *; grind only
  have uw : u w ≠ 0 := by intro eq; rw [eq,cNorm_zero] at lower; grind only
  have triangleD := cNorm_add_le (deriv u w-deriv u z) (deriv u z)
  rw [show deriv u w-deriv u z+deriv u z=deriv u w by grind only] at triangleD
  have upper : cNorm (deriv u w)<B := by dsimp [B]; grind only
  have ww : w-z≠0 := by intro eq; apply wz; grind only
  have power : (w-z)^n≠0 := fun eq => ww (Field.of_pow_eq_zero _ _ eq)
  have root : f w≠0 := by rw [repr w (by grind only)]; grind only
  have nearPower : 0<r-cNorm (w-z) := by grind only
  let fn := fun v : Complex => (v-z)^n*u v
  have ax : AnalyticAt (fun v : Complex => v-z) w := (analyticAt_id w).add (analyticAt_const (-z) w)
  have analyticFn : AnalyticAt fn w := (ax.pow n).mul aw
  obtain ⟨v,dv⟩ := analyticFn.exists_deriv
  have move := dv.congr_ball nearPower (g:=f) (by
    intro i hi
    apply (repr (w+i) _).symm
    have tr := cNorm_add_le (w-z) i
    rw [show w-z+i=w+i-z by grind only] at tr
    grind only)
  have D := centered_power_product_deriv (z:=z) aw n
  change (w-z)*deriv fn w = _ at D
  rw [dv.deriv_eq,←move.deriv_eq] at D
  have main : ((w-z)*logDeriv f w-(n : Complex))*u w=(w-z)*deriv u w := by
    have e : logDeriv f w*f w=deriv f w := Field.div_mul_cancel root
    rw [repr w (by grind only)] at e
    have hi := Field.inv_mul_cancel power
    rw [Semiring.pow_succ] at D
    have scaled : (w-z)^n*((w-z)*logDeriv f w-(n : Complex))*u w=(w-z)^n*((w-z)*deriv u w) := by grind only
    have cancel := congrArg (fun y : Complex => ((w-z)^n)⁻¹*y) scaled
    change ((w-z)^n)⁻¹*(_*_*_)=((w-z)^n)⁻¹*(_*_) at cancel
    grind only
  have bound := congrArg cNorm main
  rw [cNorm_mul,cNorm_mul] at bound
  have u0 := cNorm_nonneg (w-z)
  have b₁ := OrderedRing.mul_le_mul_of_nonneg_left (Preorder.le_of_lt upper) u0
  have b₂ := OrderedRing.mul_lt_mul_of_pos_right (Preorder.lt_of_lt_of_le hw db) bp
  rw [Field.div_mul_cancel (show B≠0 by grind only)] at b₂
  have b₃ := OrderedRing.mul_lt_mul_of_pos_left lower he
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (show 0<cNorm (u w) by grind only)).mp (by grind only)

/-- For a nonzero entire function, the logarithmic derivative detects the
    multiplicity at every point, including regular nonzero points. -/
theorem AnalyticOn.tendsto_sub_mul_logDeriv {f : Complex → Complex}
    (hf : AnalyticOn f (fun _ => True)) {p : Complex} (hp : f p ≠ 0) (z : Complex) :
    (analyticOrderNatAt f z = 0 ↔ f z ≠ 0) ∧
    ∀ ε : Real, 0<ε → ∃ δ : Real, 0<δ ∧ ∀ w : Complex, w≠z → cNorm (w-z)<δ →
      cNorm ((w-z)*logDeriv f w-(analyticOrderNatAt f z : Complex))<ε := by
  have nonflat : ¬ LocallyZeroAt f z := fun flat =>
    hp (identity_on_segment (w:=p) (fun _ _ _ => hf _ trivial) flat).value
  obtain ⟨n,order⟩ := (hf z trivial).exists_order_of_not_locallyZero nonflat
  rw [order.order_eq]
  exact ⟨order.zero_iff,order.tendsto_sub_mul_logDeriv⟩

end RH.GRH

namespace RH.GRH
open Complex Lean.Grind Std Kernel.Analysis Kernel.Operators

/-- Taylor coefficients obtained by recursive inversion of a series with unit constant term. -/
private noncomputable def reciprocalCoeff (a : Nat → Complex) (n : Nat) : Complex :=
  match n with
  | 0 => (a 0)⁻¹
  | k+1 => -(a 0)⁻¹ * prefixSum (fun i => if _hi : i<k+1 then
      reciprocalCoeff a i*a (k+1-i) else 0) (k+1)
termination_by n

private theorem reciprocalCoeff_succ (a : Nat → Complex) (n : Nat) :
    reciprocalCoeff a (n+1) = -(a 0)⁻¹ *
      prefixSum (fun i => reciprocalCoeff a i*a (n+1-i)) (n+1) := by
  rw [reciprocalCoeff]
  congr 1
  apply prefixSum_congr
  intro i hi; rw [dite_eq_left hi]

private theorem reciprocalCoeff_convolution {a : Nat → Complex} (ha : a 0≠0) (n : Nat) :
    sumOver (fun i => reciprocalCoeff a i*a (n-i)) (List.range (n+1)) =
      if n=0 then 1 else 0 := by
  have bridge (u : Nat → Complex) (k : Nat) : sumOver u (List.range k)=prefixSum u k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [List.range_succ,sumOver,listSum_append,listSum,Semiring.add_zero,ih,prefixSum]
  rw [bridge]
  cases n with
  | zero =>
    change 0+reciprocalCoeff a 0*a 0=1
    rw [reciprocalCoeff,Field.inv_mul_cancel ha,AddCommMonoid.zero_add]
  | succ n =>
    rw [prefixSum,reciprocalCoeff_succ,Nat.sub_self,ite_eq_right (by omega)]
    have := Field.inv_mul_cancel ha
    grind only

private theorem prefix_norm_scale_le {f : Nat → Complex} {g : Nat → Real} {S : Real}
    (hS : 0≤S) (N : Nat) (h : ∀ i, i<N → cNorm (f i)*S≤g i) :
    cNorm (prefixSum f N)*S≤prefixSum g N := by
  induction N with
  | zero => simp only [prefixSum,cNorm_zero,Semiring.zero_mul]; grind only
  | succ k ih =>
    rw [prefixSum,prefixSum]
    have bd := OrderedRing.mul_le_mul_of_nonneg_right (cNorm_add_le (prefixSum f k) (f k)) hS
    have prev := ih fun i hi => h i (by omega)
    have last := h k (by omega)
    grind only

private theorem reciprocalCoeff_bound {a : Nat → Complex} {R C : Real} (hR : 0<R) (hC : 0<C)
    (bnd : ∀ n, cNorm (a n)*R^n≤C) :
    let U := cNorm (a 0)⁻¹
    let K := 1+U*C
    ∀ n, cNorm (reciprocalCoeff a n)*R^n ≤ U*K^n := by
  let b := reciprocalCoeff a
  let v := fun n => cNorm (b n)*R^n
  let U := cNorm (a 0)⁻¹
  let K := 1+U*C
  have up : 0≤U := cNorm_nonneg _
  have hstep (n : Nat) : v (n+1)≤(U*C)*prefixSum v (n+1) := by
    have sq := Real.pow_pos_of_pos hR (n+1)
    have h := prefix_norm_scale_le (f:=fun i => b i*a (n+1-i)) (Preorder.le_of_lt sq) (n+1)
      (g:=fun i => C*v i) (fun i hi => by
        have hn : i+(n+1-i)=n+1 := Nat.add_sub_of_le (by omega)
        have non := OrderedRing.mul_nonneg (cNorm_nonneg (b i)) (Preorder.le_of_lt (Real.pow_pos_of_pos hR i))
        have bound := OrderedRing.mul_le_mul_of_nonneg_right (bnd (n+1-i)) non
        rw [cNorm_mul,←hn,Semiring.pow_add]
        change _≤C*(cNorm (b i)*R^i)
        rw [hn]
        grind only)
    rw [prefixSum_mul_left] at h
    have m := OrderedRing.mul_le_mul_of_nonneg_left h up
    dsimp only [v,b]
    rw [reciprocalCoeff_succ,cNorm_mul,cNorm_neg]
    change U*_*_≤_
    grind only
  have v0 : v 0=U := by
    dsimp only [v,b]; rw [reciprocalCoeff,Semiring.pow_zero,Semiring.mul_one]
  have boundPrefix (n : Nat) : prefixSum v (n+1) ≤ U*K^n := by
    induction n with
    | zero => change 0+v 0≤U*K^0; rw [v0,AddCommMonoid.zero_add,Semiring.pow_zero,Semiring.mul_one]; grind only
    | succ n ih =>
      rw [prefixSum,Semiring.pow_succ]
      have hc := OrderedRing.mul_nonneg up (Preorder.le_of_lt hC)
      have hd := OrderedRing.mul_le_mul_of_nonneg_left ih hc
      have step := hstep n
      dsimp only [K] at ih hd ⊢
      grind only
  have pos (n) : 0≤prefixSum v n := by
    induction n with
    | zero => exact IsPreorder.le_refl _
    | succ n ih => rw [prefixSum]; have := OrderedRing.mul_nonneg (cNorm_nonneg (b n)) (Preorder.le_of_lt (Real.pow_pos_of_pos hR n)); dsimp only [v]; grind only
  change ∀ n : Nat, v n≤U*K^n
  intro n
  have sum := boundPrefix n
  change prefixSum v n+v n≤_ at sum
  have p := pos n
  change v n≤U*K^n
  grind only

/-- The reciprocal of an analytic unit is analytic, by inversion of its
    Taylor series and a geometric majorant on a smaller disc. -/
theorem AnalyticAt.inv {f : Complex → Complex} {z : Complex} (hf : AnalyticAt f z) (nz : f z≠0) :
    AnalyticAt (fun w => (f w)⁻¹) z := by
  obtain ⟨r,hr,a,rep⟩ := hf
  have A : HasPowerSeriesOnBall f a z r := ⟨hr,rep⟩
  have a₀ : a 0≠0 := A.center ▸ nz
  let R := r/2
  have Rp : 0<R := by dsimp [R]; grind only
  obtain ⟨C,Cp,coeff⟩ := A.coefficient_bound Rp (show R<r by dsimp [R]; grind only)
  let b := reciprocalCoeff a
  let U := cNorm (a 0)⁻¹
  let K := 1+U*C
  have U0 : 0≤U := cNorm_nonneg _
  have Kp : 0<K := by dsimp [K]; have := OrderedRing.mul_nonneg U0 (Preorder.le_of_lt Cp); grind only
  let t := R/(2*K)
  have two : 0<2*K := by grind only
  have tp : 0<t := by dsimp [t]; rw [Field.div_eq_mul_inv]; exact OrderedRing.mul_pos Rp (Field.IsOrdered.inv_pos_iff.mpr two)
  have Bt (w : Complex) (hw : cNorm (w-z)<t) (n : Nat) : cNorm (b n*(w-z)^n)≤U*(1/2 : Real)^n := by
    let x := cNorm (w-z)
    have x0 : 0≤x := cNorm_nonneg _
    have xm := OrderedRing.mul_lt_mul_of_pos_right hw two
    have eq : t*(2*K)=R := Field.div_mul_cancel (Preorder.ne_of_gt two)
    have lx : K*x≤R*(1/2) := by change x*(2*K)<t*(2*K) at xm; grind only
    have nn : 0≤K*x := OrderedRing.mul_nonneg (Preorder.le_of_lt Kp) x0
    have mono (k : Nat) : 0≤(K*x)^k ∧ (K*x)^k≤(R*(1/2))^k := by
      induction k with
      | zero => simp only [Semiring.pow_zero]; grind only
      | succ k ih =>
        rw [Semiring.pow_succ,Semiring.pow_succ]
        refine ⟨OrderedRing.mul_nonneg ih.1 nn, IsPreorder.le_trans _ _ _
          (OrderedRing.mul_le_mul_of_nonneg_right ih.2 nn)
          (OrderedRing.mul_le_mul_of_nonneg_left lx (IsPreorder.le_trans _ _ _ ih.1 ih.2))⟩
    have powx : 0≤x^n := by
      rw [show x^n=cNorm ((w-z)^n) from (cNorm_pow ..).symm]
      exact cNorm_nonneg _
    have scaled := OrderedRing.mul_le_mul_of_nonneg_right (reciprocalCoeff_bound Rp Cp coeff n) powx
    have cmp := OrderedRing.mul_le_mul_of_nonneg_left (mono n).2 U0
    rw [CommSemiring.mul_pow,CommSemiring.mul_pow] at cmp
    rw [cNorm_mul,cNorm_pow]
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (Real.pow_pos_of_pos Rp n)).mp
    change cNorm (b n)*x^n*R^n≤_
    change cNorm (b n)*R^n*x^n≤U*K^n*x^n at scaled
    grind only
  let g := fun w => tsum (fun n => b n*(w-z)^n)
  have B : HasPowerSeriesOnBall g b z t := ⟨tp,fun w hw => hasSum_tsum_of_summable (summable_of_half_bound (Bt w hw))⟩
  obtain ⟨d,P⟩ := B.mul A
  apply (show AnalyticAt g z from ⟨t,tp,_,B.2⟩).congrNear P.1
  intro w hw
  have single := HasSum.single (I:=Nat) 0 (1 : Complex)
  have repr := P.2 w hw
  have patt (k : Nat) : sumOver (fun i => b i*a (k-i)) (List.range (k+1))*(w-z)^k =
      (if k=0 then 1 else 0) := by
    rw [reciprocalCoeff_convolution a₀]
    by_cases e : k=0
    · simp only [e,ite_true,Semiring.pow_zero,Semiring.mul_one]
    · simp only [ite_eq_right e,Semiring.zero_mul]
  change HasSum (fun k => sumOver (fun i => b i*a (k-i)) (List.range (k+1))*(w-z)^k) (g w*f w) at repr
  rw [funext patt] at repr
  have eq := repr.unique single
  have wn : f w≠0 := by intro e; rw [e,Semiring.mul_zero] at eq; exact Field.zero_ne_one eq
  have inv := Field.mul_inv_cancel wn
  grind only

/-- The logarithmic derivative of an analytic germ is meromorphic, including
    the zero germ under the total field division convention. -/
theorem AnalyticAt.meromorphic_logDeriv {f : Complex → Complex} {z : Complex} (hf : AnalyticAt f z) :
    MeromorphicAt (logDeriv f) z := by
  by_cases flat : LocallyZeroAt f z
  · obtain ⟨r,hr,near⟩ := flat
    refine ⟨0,fun _ => 0,analyticAt_const _ _,r,hr,fun w _ hw => ?_⟩
    rw [logDeriv,near w hw,Field.div_eq_mul_inv,Field.inv_zero,Semiring.mul_zero,Semiring.mul_zero]
  obtain ⟨n,u,hu,uz,r,hr,repr⟩ := hf.exists_order_of_not_locallyZero flat
  have analytic := hf.analytic_deriv.mul (hu.inv uz)
  have pos : 0<cNorm (u z) := by have := cNorm_nonneg (u z); have := cNorm_eq_zero_iff (u z); grind only
  obtain ⟨e,he,near⟩ := hu.continuousAt (cNorm (u z)) pos
  obtain ⟨d,hd,dr,de⟩ := common_radius hr he
  refine ⟨n,fun w => deriv f w*(u w)⁻¹,analytic,d,hd,fun w wz hw => ?_⟩
  have un : u w≠0 := by
    intro eq
    have q := near w (by grind only)
    rw [eq,show 0-u z= -(u z) by grind only,cNorm_neg] at q
    exact (Preorder.lt_irrefl _ q)
  have w₀ : w-z≠0 := by intro eq; apply wz; grind only
  have power : (w-z)^n≠0 := fun eq => w₀ (Field.of_pow_eq_zero _ _ eq)
  have i := Field.mul_inv_cancel power
  rw [logDeriv,repr w (by grind only),Field.div_eq_mul_inv,Field.inv_mul]
  grind only

/-- The punctured residue also holds for the identically zero germ, whose
    total logarithmic derivative and natural order are both zero. -/
theorem AnalyticAt.tendsto_sub_mul_logDeriv {f : Complex → Complex} {z : Complex} (hf : AnalyticAt f z) :
    ∀ ε : Real, 0<ε → ∃ δ : Real, 0<δ ∧ ∀ w : Complex, w≠z → cNorm (w-z)<δ →
      cNorm ((w-z)*logDeriv f w-(analyticOrderNatAt f z : Complex))<ε := by
  by_cases e : ∃ n, HasAnalyticOrderAt f z n
  · obtain ⟨n,h⟩ := e
    rw [h.order_eq]
    exact h.tendsto_sub_mul_logDeriv
  have flat : LocallyZeroAt f z := Classical.byContradiction (fun h => e (hf.exists_order_of_not_locallyZero h))
  obtain ⟨r,hr,h⟩ := flat
  intro ε hε
  refine ⟨r,hr,fun w _ hw => ?_⟩
  rw [analyticOrderNatAt,dite_eq_right e,Semiring.natCast_zero,logDeriv,h w hw,
    Field.div_eq_mul_inv,Field.inv_zero,Semiring.mul_zero,Semiring.mul_zero]
  simpa only [AddCommGroup.sub_self,cNorm_zero] using hε

end RH.GRH

#print axioms RH.GRH.hadamard_three_lines
