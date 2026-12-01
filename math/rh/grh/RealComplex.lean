import grh.Scales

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

@[simp] theorem ofSeq_add (a b : CauchySeq) : ofSeq a + ofSeq b = ofSeq (CauchySeq.add a b) := rfl
@[simp] theorem ofSeq_mul (a b : CauchySeq) : ofSeq a * ofSeq b = ofSeq (CauchySeq.mul a b) := rfl
@[simp] theorem ofSeq_neg (a : CauchySeq) : -ofSeq a = ofSeq (CauchySeq.neg a) := rfl

@[simp] theorem ofRat_add (q r : Rat) : ofRat (q + r) = ofRat q + ofRat r := rfl
@[simp] theorem ofRat_mul (q r : Rat) : ofRat (q * r) = ofRat q * ofRat r := rfl
@[simp] theorem ofRat_neg (q : Rat) : ofRat (-q) = -ofRat q := rfl
@[simp] theorem ofRat_zero : ofRat 0 = 0 := rfl
@[simp] theorem ofRat_one : ofRat 1 = 1 := rfl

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

theorem ofSeq_lt_ofSeq (a b : CauchySeq) : ofSeq a < ofSeq b ↔ seqLT a b := Iff.rfl

theorem ofRat_lt_ofSeq (p : Rat) (a : CauchySeq) : ofRat p < ofSeq a ↔
    ∃ d : Rat, 0 < d ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → p + d ≤ a.val n := Iff.rfl

theorem ofSeq_lt_ofRat (a : CauchySeq) (p : Rat) : ofSeq a < ofRat p ↔
    ∃ d : Rat, 0 < d ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → a.val n + d ≤ p := Iff.rfl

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

private theorem least_nat {P : Nat → Prop} (h : ∃ n, P n) :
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

private theorem exists_floor_bound (x : Real) :
    ∃ n : Nat, x < ofRat (n : Rat) ∧ ∀ k : Nat, x < ofRat (k : Rat) → n ≤ k :=
  least_nat (exists_nat_gt x)

/-- The natural floor, truncated at zero for negative inputs. -/
noncomputable def floor (x : Real) : Nat := (exists_floor_bound x).choose - 1

theorem floor_spec (x : Real) (hx : 0 ≤ x) :
    ofRat (floor x : Rat) ≤ x ∧ x < ofRat ((floor x + 1 : Nat) : Rat) := by
  let k := (exists_floor_bound x).choose
  have h := (exists_floor_bound x).choose_spec
  change x < ofRat (k : Rat) ∧ (∀ n : Nat, x < ofRat (n : Rat) → k ≤ n) at h
  have hk : k ≠ 0 := by
    intro e
    rw [e] at h
    exact hx h.1
  have succ : k - 1 + 1 = k := by omega
  change (¬ x < ofRat ((k - 1 : Nat) : Rat)) ∧ x < ofRat ((k - 1 + 1 : Nat) : Rat)
  rw [succ]
  exact ⟨fun g => by have := h.2 (k - 1) g; omega, h.1⟩

theorem abs_of_nonneg {x : Real} (hx : 0 ≤ x) : abs x = x := ite_eq_left hx

theorem abs_of_neg {x : Real} (hx : x < 0) : abs x = -x :=
  ite_eq_right (fun h => h hx)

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

private theorem sq_lt_sq {F : Type} [Scalar F] {a b : F} (ha : 0 ≤ a) (h : a < b) :
    a*a < b*b := by
  have := OrderedRing.mul_pos (show 0 < b-a by grind only) (show 0 < b+a by grind only)
  grind only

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
      · have := sq_lt_sq hb h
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
    · have hs := sq_lt_sq (sqrt_nonneg y) hlt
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
      sumFirst (fun i => f i * sumFirst g (L-i)) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    let row := fun i => f i * sumFirst g (L-i)
    let edge := fun i => f i * g (L-i)
    have hrow : sumFirst (fun i => f i * sumFirst g (L+1-i)) L =
        sumFirst row L + sumFirst edge L := by
      rw [← sumFirst_add_fn]
      apply sumFirst_congr
      intro i hi
      rw [show L+1-i = (L-i)+1 by omega, sumFirst]
      exact Rat.mul_add _ _ _
    change sumFirst (fun k => sumFirst (fun i => f i * g (k-i)) (k+1)) L +
      (sumFirst edge L + edge L) = sumFirst (fun i => f i * sumFirst g (L+1-i)) L +
        f L * sumFirst g (L+1-L)
    rw [ih, hrow]
    change sumFirst row L + (sumFirst edge L + f L * g (L-L)) =
      sumFirst row L + sumFirst edge L + f L * sumFirst g (L+1-L)
    rw [Nat.sub_self, show L+1-L = 1 by omega]
    change _ = _ + f L * (0 + g 0)
    grind

private def clip (f : Nat → Rat) (K i : Nat) : Rat := if i < K then f i else 0

private theorem sum_clip {K n : Nat} (f : Nat → Rat) (hn : K ≤ n) :
    sumFirst (clip f K) n = sumFirst f K := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj, sumFirst_add]
  have hleft : sumFirst (clip f K) K = sumFirst f K :=
    sumFirst_congr fun i hi => ite_eq_left hi
  have hright : sumFirst (fun t => clip f K (K+t)) j = 0 := by
    rw [show (fun t => clip f K (K+t)) = (fun _ => 0) from funext (fun t => ite_eq_right (by omega))]
    rw [sumFirst_const, Rat.mul_zero]
  rw [hleft, hright, Rat.add_zero]

private def clippedCoeff (f g : Nat → Rat) (K k : Nat) : Rat :=
  sumFirst (fun i => clip f K i * clip g K (k-i)) (k+1)

private theorem rectangle_eq (f g : Nat → Rat) (K : Nat) :
    sumFirst f K * sumFirst g K = sumFirst (clippedCoeff f g K) (K+K) := by
  change _ = sumFirst (fun k => sumFirst (fun i => clip f K i * clip g K (k-i)) (k+1)) (K+K)
  rw [conv_rows]
  have he : sumFirst (fun i => clip f K i * sumFirst (clip g K) (K+K-i)) (K+K) =
      sumFirst (fun i => clip f K i * sumFirst g K) (K+K) := by
    apply sumFirst_congr
    intro i _
    by_cases hi : i < K
    · rw [sum_clip g (show K ≤ K+K-i by omega)]
    · simp only [clip, ite_eq_right hi, Rat.zero_mul]
  rw [he, sumFirst_mul_right, sum_clip f (Nat.le_add_right _ _)]

private theorem coeff_small {f g : Nat → Rat} {K k : Nat} (hk : k < K) :
    clippedCoeff f g K k = sumFirst (fun i => f i * g (k-i)) (k+1) := by
  apply sumFirst_congr
  intro i hi
  simp only [clip, ite_eq_left (show i < K by omega), ite_eq_left (show k-i < K by omega)]

private theorem exp_clip_bound {x M : Rat} (hx : ratAbs x ≤ M) (K i : Nat) :
    ratAbs (clip (expTerm x) K i) ≤ expTerm M i := by
  by_cases hi : i < K
  · simpa only [clip, ite_eq_left hi] using expTerm_abs_le hx i
  · simp only [clip, ite_eq_right hi]
    have h := expTerm_nonneg (Rat.le_trans (ratAbs_nonneg x) hx) i
    rw [ratAbs_le_iff]
    grind

private theorem clippedCoeff_bound {x y M : Rat} (hx : ratAbs x ≤ M) (hy : ratAbs y ≤ M)
    (K k : Nat) : ratAbs (clippedCoeff (expTerm x) (expTerm y) K k) ≤ expTerm (M+M) k := by
  rw [← expTerm_convolution M M k]
  apply sumFirst_abs_le_sumFirst
  intro i _
  rw [ratAbs_mul]
  exact rat_mul_le_mul (ratAbs_nonneg _) (ratAbs_nonneg _) (exp_clip_bound hx K i)
    (exp_clip_bound hy K (k-i))

private theorem rectangle_error {x y M : Rat} (hx : ratAbs x ≤ M) (hy : ratAbs y ≤ M) (K : Nat) :
    ratAbs (sumFirst (expTerm x) K * sumFirst (expTerm y) K - sumFirst (expTerm (x+y)) K) ≤
      sumFirst (expTerm (M+M)) (K+K) - sumFirst (expTerm (M+M)) K := by
  let c := clippedCoeff (expTerm x) (expTerm y) K
  have rect : sumFirst (expTerm x) K * sumFirst (expTerm y) K = sumFirst c (K+K) :=
    rectangle_eq _ _ K
  have head : sumFirst c K = sumFirst (expTerm (x+y)) K := by
    apply sumFirst_congr
    intro k hk
    exact (coeff_small hk).trans (expTerm_convolution x y k)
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

private theorem pow_pos_of_pos {x : Real} (hx : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind only
  | succ n ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih hx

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

@[simp] theorem ofReal_re (a : Real) : (ofReal a).re = a := rfl
@[simp] theorem ofReal_im (a : Real) : (ofReal a).im = 0 := rfl
@[simp] theorem zero_re : (0 : Complex).re = 0 := rfl
@[simp] theorem zero_im : (0 : Complex).im = 0 := rfl
@[simp] theorem one_re : (1 : Complex).re = 1 := rfl
@[simp] theorem one_im : (1 : Complex).im = 0 := rfl
@[simp] theorem add_re (z w : Complex) : (z+w).re = z.re+w.re := rfl
@[simp] theorem add_im (z w : Complex) : (z+w).im = z.im+w.im := rfl
@[simp] theorem neg_re (z : Complex) : (-z).re = -z.re := rfl
@[simp] theorem neg_im (z : Complex) : (-z).im = -z.im := rfl
@[simp] theorem mul_re (z w : Complex) : (z*w).re = z.re*w.re-z.im*w.im := rfl
@[simp] theorem mul_im (z w : Complex) : (z*w).im = z.re*w.im+z.im*w.re := rfl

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

def conj (z : Complex) : Complex := ⟨z.re, -z.im⟩

def normSq (z : Complex) : Real := z.re ^ 2 + z.im ^ 2

@[simp] theorem conj_conj (z : Complex) : conj (conj z) = z := by
  ext <;> simp [conj, AddCommGroup.neg_neg]

theorem conj_mul (z w : Complex) : conj (z*w) = conj z * conj w := by
  ext <;> simp [conj] <;> grind

theorem normSq_mul (z w : Complex) : normSq (z*w) = normSq z * normSq w := by
  simp [normSq]
  grind

theorem normSq_nonneg (z : Complex) : 0 ≤ normSq z := by
  have hr := OrderedRing.sq_nonneg (a := z.re)
  have hi := OrderedRing.sq_nonneg (a := z.im)
  unfold normSq
  grind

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

private theorem le_of_square_le {a b : Real} (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  by_cases hlt : b < a
  · have := OrderedRing.mul_pos (show 0 < a-b by grind only) (show 0 < a+b by grind only)
    grind only
  · grind only

@[simp] theorem cNorm_zero : cNorm 0 = 0 := by
  have hs := cNorm_sq 0
  rw [(normSq_eq_zero_iff 0).mpr rfl] at hs
  grind only

@[simp] theorem cNorm_eq_zero_iff (z : Complex) : cNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    exact (normSq_eq_zero_iff z).mp (by have := cNorm_sq z; rw [h] at this; grind only)
  · rintro rfl
    exact cNorm_zero

@[simp] theorem cNorm_neg (z : Complex) : cNorm (-z) = cNorm z := by
  apply congrArg Real.sqrt
  simp only [normSq, neg_re, neg_im]
  grind only

theorem cNorm_mul (z w : Complex) : cNorm (z*w) = cNorm z * cNorm w := by
  have hsq : (cNorm z*cNorm w)*(cNorm z*cNorm w) = cNorm (z*w)*cNorm (z*w) := by
    calc
      _ = (cNorm z*cNorm z)*(cNorm w*cNorm w) := by grind only
      _ = cNorm (z*w)*cNorm (z*w) := by rw [cNorm_sq, cNorm_sq, cNorm_sq, normSq_mul]
  have h₁ := le_of_square_le (cNorm_nonneg (z*w)) (show (cNorm z*cNorm w)*(cNorm z*cNorm w) ≤ cNorm (z*w)*cNorm (z*w) by rw [hsq]; grind only)
  have h₂ := le_of_square_le (OrderedRing.mul_nonneg (cNorm_nonneg z) (cNorm_nonneg w))
    (show cNorm (z*w)*cNorm (z*w) ≤ (cNorm z*cNorm w)*(cNorm z*cNorm w) by rw [hsq]; grind only)
  grind only

private theorem dot_le_product_norm (z w : Complex) :
    z.re*w.re + z.im*w.im ≤ cNorm z*cNorm w := by
  apply le_of_square_le (OrderedRing.mul_nonneg (cNorm_nonneg z) (cNorm_nonneg w))
  have hsq : (cNorm z*cNorm w)*(cNorm z*cNorm w) = normSq z*normSq w := by
    calc
      _ = (cNorm z*cNorm z)*(cNorm w*cNorm w) := by grind only
      _ = normSq z*normSq w := by rw [cNorm_sq, cNorm_sq]
  have := OrderedRing.sq_nonneg (a := z.re*w.im-z.im*w.re)
  rw [hsq]
  unfold normSq
  grind only

theorem cNorm_add_le (z w : Complex) : cNorm (z+w) ≤ cNorm z+cNorm w := by
  have hn := cNorm_nonneg z
  have hm := cNorm_nonneg w
  apply le_of_square_le (by grind only)
  rw [cNorm_sq]
  have hsum : normSq (z+w) = normSq z + normSq w + 2*(z.re*w.re+z.im*w.im) := by
    simp only [normSq, add_re, add_im]
    grind only
  have hz := cNorm_sq z
  have hw := cNorm_sq w
  have hdot := dot_le_product_norm z w
  rw [hsum]
  grind only


end RH.GRH.Complex

/-! ## Unconditional sums -/

namespace RH.GRH
open Lean.Grind Std Complex
universe v
variable {ι : Type v}

/-- The subsum over a finite list of indices. -/
def sumOver (f : ι → Complex) : List ι → Complex
  | [] => 0
  | i :: is => f i + sumOver f is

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
  have hz (J : List ι) : sumOver (fun _ : ι => 0) J = 0 := by
    induction J with
    | nil => rfl
    | cons _ _ ih => simp only [sumOver, ih]; grind only
  refine ⟨[], fun J _ _ => ?_⟩
  rw [hz, show (0 : Complex)-0 = 0 by grind only, cNorm_zero]
  exact he

private theorem sumOver_add (f g : ι → Complex) (J : List ι) :
    sumOver (fun i => f i + g i) J = sumOver f J + sumOver g J := by
  induction J with
  | nil => simp only [sumOver]; grind only
  | cons i J ih => simp only [sumOver, ih]; grind only

theorem HasSum.add {f g : ι → Complex} {x y : Complex} (hx : HasSum f x) (hy : HasSum g y) :
    HasSum (fun i => f i + g i) (x+y) := by
  intro ε he
  have he' : 0 < ε/2 := by grind only
  obtain ⟨A, hA⟩ := hx _ he'
  obtain ⟨B, hB⟩ := hy _ he'
  refine ⟨A++B, fun J hJ hc => ?_⟩
  have hxJ := hA J hJ (fun _ hk => hc (List.mem_append.mpr (.inl hk)))
  have hyJ := hB J hJ (fun _ hk => hc (List.mem_append.mpr (.inr hk)))
  rw [sumOver_add, show sumOver f J+sumOver g J-(x+y) =
    (sumOver f J-x)+(sumOver g J-y) by grind only]
  have := cNorm_add_le (sumOver f J-x) (sumOver g J-y)
  grind only

private theorem sumOver_mul (a : Complex) (f : ι → Complex) (J : List ι) :
    sumOver (fun i => a*f i) J = a*sumOver f J := by
  induction J with
  | nil => simp only [sumOver, Semiring.mul_zero]
  | cons i J ih => simp only [sumOver, ih]; grind only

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
  rw [sumOver_mul, show a*sumOver f J-a*z = a*(sumOver f J-z) by grind only, cNorm_mul]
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
def sumRealOver (f : ι → Real) : List ι → Real
  | [] => 0
  | i :: J => f i + sumRealOver f J

private theorem sumRealOver_perm (f : ι → Real) {J K : List ι} (h : J.Perm K) :
    sumRealOver f J = sumRealOver f K := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumRealOver, ih]
  | swap => simp only [sumRealOver]; grind only
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem sumRealOver_nonneg {f : ι → Real} (hf : ∀ i, 0 ≤ f i) (J : List ι) :
    0 ≤ sumRealOver f J := by
  induction J with
  | nil => change (0 : Real) ≤ 0; grind only
  | cons i J ih => rw [sumRealOver]; have := hf i; grind only

theorem sumRealOver_le_of_subset {f : ι → Real} (hf : ∀ i, 0 ≤ f i)
    {J K : List ι} (hJ : J.Nodup) (h : J ⊆ K) : sumRealOver f J ≤ sumRealOver f K := by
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
    have hperm := sumRealOver_perm f (List.perm_cons_erase hm)
    rw [hperm, sumRealOver, sumRealOver]
    have := ih htail sub
    grind only

private theorem sums_ofReal (b : ι → Real) (J : List ι) :
    sumOver (fun i => ofReal (b i)) J = ofReal (sumRealOver b J) := by
  induction J with
  | nil => rfl
  | cons i J ih =>
    rw [sumOver, sumRealOver, ih]
    apply Complex.ext
    · rfl
    · change (0 : Real) + 0 = 0
      grind only

private theorem comp_le_of_square {x y : Real} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  by_cases hn : y < x
  · have := OrderedRing.mul_pos (show 0 < x-y by grind only) (show 0 < x+y by grind only)
    grind only
  · grind only

theorem Complex.coordinates_le_cNorm (z : Complex) :
    (-cNorm z ≤ z.re ∧ z.re ≤ cNorm z) ∧ (-cNorm z ≤ z.im ∧ z.im ≤ cNorm z) := by
  have h := cNorm_sq z
  unfold normSq at h
  have hr := OrderedRing.sq_nonneg (a := z.re)
  have hi := OrderedRing.sq_nonneg (a := z.im)
  have hre := comp_le_of_square (x := z.re) (cNorm_nonneg z) (by grind only)
  have hnegRe := comp_le_of_square (x := -z.re) (cNorm_nonneg z) (by grind only)
  have him := comp_le_of_square (x := z.im) (cNorm_nonneg z) (by grind only)
  have hnegIm := comp_le_of_square (x := -z.im) (cNorm_nonneg z) (by grind only)
  grind only

private theorem cNorm_real_nonneg {r : Real} (hr : 0 ≤ r) : cNorm (ofReal r) = r := by
  have h := cNorm_sq (ofReal r)
  simp only [normSq, ofReal_re, ofReal_im] at h
  have h₁ := comp_le_of_square (x := cNorm (ofReal r)) hr (by grind only)
  have h₂ := (coordinates_le_cNorm (ofReal r)).1.2
  change r ≤ cNorm (ofReal r) at h₂
  grind only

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
    exact cNorm_real_nonneg (by grind only)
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
    | cons i J ih => simp only [sumRealOver]; have := (hu i).2; grind only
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

private theorem fubini_sum_map (f : κ → Complex) (g : ι → κ) (J : List ι) :
    sumOver f (J.map g) = sumOver (fun i => f (g i)) J := by
  induction J with
  | nil => rfl
  | cons i J ih => simp only [List.map_cons, sumOver, ih]

private theorem fubini_real_sum_map (f : κ → Real) (g : ι → κ) (J : List ι) :
    sumRealOver f (J.map g) = sumRealOver (fun i => f (g i)) J := by
  induction J with
  | nil => rfl
  | cons i J ih => simp only [List.map_cons, sumRealOver, ih]

private theorem fubini_sum_append (f : ι → Complex) (I J : List ι) :
    sumOver f (I++J) = sumOver f I + sumOver f J := by
  induction I with
  | nil => simp only [List.nil_append, sumOver]; grind only
  | cons i I ih => simp only [List.cons_append, sumOver, ih]; grind only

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
  rwa [fubini_real_sum_map] at h

private theorem hasSum_tsum_of_summable {f : ι → Complex} (hs : Summable f) : HasSum f (tsum f) := by
  obtain ⟨s,h⟩ := hs
  rwa [h.tsum_eq]

private theorem finite_row_limits {f : ι × κ → Complex}
    (hs : ∀ i, HasSum (fun j => f (i,j)) (tsum (fun j => f (i,j)))) (I : List ι) :
    HasSum (fun j => sumOver (fun i => f (i,j)) I) (sumOver (fun i => tsum (fun j => f (i,j))) I) := by
  induction I with
  | nil => exact hasSum_zero
  | cons i I ih => exact (hs i).add ih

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
    rw [fubini_sum_append, fubini_sum_map, ih]
    rfl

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
  rwa [fubini_sum_map] at hs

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

theorem Complex.cNorm_one : cNorm 1 = 1 := by
  have h := cNorm_sq 1
  simp only [normSq, one_re, one_im] at h
  have hn := cNorm_nonneg 1
  have hp : (cNorm 1-1)*(cNorm 1+1) = 0 := by grind only
  have hc := Field.mul_inv_cancel (show cNorm 1 + 1 ≠ 0 by grind only)
  calc
    cNorm 1 = (cNorm 1-1)*((cNorm 1+1)*(cNorm 1+1)⁻¹) + 1 := by rw [hc]; grind only
    _ = 1 := by rw [← Semiring.mul_assoc, hp]; grind only

theorem Complex.cNorm_pow (z : Complex) (n : Nat) : cNorm (z^n) = (cNorm z)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Semiring.pow_zero, cNorm_one]
  | succ n ih => rw [Semiring.pow_succ, Semiring.pow_succ, cNorm_mul, ih]

private theorem sumRealOver_append (f : Nat → Real) (J K : List Nat) :
    sumRealOver f (J++K) = sumRealOver f J + sumRealOver f K := by
  induction J with
  | nil => simp only [List.nil_append, sumRealOver]; grind only
  | cons _ _ ih => simp only [List.cons_append, sumRealOver, ih]; grind only

private theorem geo_identity_real (r : Real) (n : Nat) :
    sumRealOver (fun k => r^k) (List.range n) * (1-r) = 1-r^n := by
  induction n with
  | zero => simp only [List.range_zero, sumRealOver, Semiring.pow_zero]; grind only
  | succ n ih =>
    rw [List.range_succ, sumRealOver_append, sumRealOver, sumRealOver, Semiring.pow_succ]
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

private theorem geometric_shift (z : Complex) (J : List Nat) :
    sumOver (fun k => z^k) (J.map Nat.succ) = z * sumOver (fun k => z^k) J := by
  induction J with
  | nil => simp only [List.map_nil, sumOver]; grind only
  | cons i J ih => simp only [List.map_cons, sumOver, Semiring.pow_succ, ih]; grind only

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
    rw [List.range_succ_eq_map, sumOver, Semiring.pow_zero, geometric_shift] at h₁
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

private theorem cNorm_ofReal_nonneg {x : Real} (hx : 0 ≤ x) : cNorm (ofReal x) = x := by
  have h := cNorm_sq (ofReal x)
  simp only [normSq, ofReal_re, ofReal_im] at h
  have hn := cNorm_nonneg (ofReal x)
  by_cases he : cNorm (ofReal x) = x
  · exact he
  by_cases hp : cNorm (ofReal x) < x
  · have := OrderedRing.mul_pos (show 0 < x-cNorm (ofReal x) by grind only)
      (show 0 < x+cNorm (ofReal x) by grind only)
    grind only
  · have := OrderedRing.mul_pos (show 0 < cNorm (ofReal x)-x by grind only)
      (show 0 < x+cNorm (ofReal x) by grind only)
    grind only

private theorem ofRat_ratPow (x : Rat) (k : Nat) : Real.ofRat (ratPow x k) = (Real.ofRat x)^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; rfl
  | succ k ih => rw [ratPow_succ, Real.ofRat_mul, ih, Semiring.pow_succ]

private theorem sumRealOver_rat_range (f : Nat → Rat) (n : Nat) :
    sumRealOver (fun k => Real.ofRat (f k)) (List.range n) = Real.ofRat (sumFirst f n) := by
  have append (J K : List Nat) :
      sumRealOver (fun k => Real.ofRat (f k)) (J++K) =
      sumRealOver (fun k => Real.ofRat (f k)) J + sumRealOver (fun k => Real.ofRat (f k)) K := by
    induction J with
    | nil => simp only [List.nil_append, sumRealOver]; grind only
    | cons _ _ ih => simp only [List.cons_append, sumRealOver, ih]; grind only
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, append, ih, sumRealOver, sumRealOver, sumFirst, Real.ofRat_add]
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
    | nil => simp only [sumOver, List.not_mem_nil, ite_false]
    | cons i L ih =>
      obtain ⟨hne, ht⟩ := List.nodup_cons.mp hL
      rw [sumOver, ih ht, zero_terms]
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
private def sumN {A : Type} [CommRing A] (f : Nat → A) : Nat → A
  | 0 => 0
  | n+1 => sumN f n + f n

private theorem partial_congr {A : Type} [CommRing A] {f g : Nat → A} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : sumN f n = sumN g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, sumN, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem partial_add {A : Type} [CommRing A] (f : Nat → A) (m n : Nat) :
    sumN f (m+n) = sumN f m + sumN (fun j => f (m+j)) n := by
  induction n with
  | zero => simp only [sumN, Semiring.add_zero]
  | succ n ih =>
    rw [show m+n.succ = (m+n)+1 by omega, sumN, ih, sumN, Semiring.add_assoc]

private theorem partial_add_fn {A : Type} [CommRing A] (f g : Nat → A) (n : Nat) :
    sumN (fun i => f i+g i) n = sumN f n + sumN g n := by
  induction n with
  | zero => change 0 = (0 : A) + 0; exact (Semiring.add_zero _).symm
  | succ n ih => simp only [sumN, ih]; grind only

private theorem partial_mul_right {A : Type} [CommRing A] (f : Nat → A) (b : A) (n : Nat) :
    sumN (fun i => f i*b) n = sumN f n*b := by
  induction n with
  | zero => exact (Semiring.zero_mul _).symm
  | succ n ih => rw [sumN, sumN, ih, Semiring.right_distrib]

private theorem partial_shift {A : Type} [CommRing A] (f : Nat → A) (n : Nat) :
    sumN f (n+1) = f 0 + sumN (fun i => f (i+1)) n := by
  induction n with
  | zero => change 0 + f 0 = f 0 + 0; grind only
  | succ n ih => change sumN f (n+1) + f (n+1) = _; rw [ih, sumN, Semiring.add_assoc]

private theorem partial_zero {A : Type} [CommRing A] (n : Nat) :
    sumN (fun _ => (0 : A)) n = 0 := by
  induction n with | zero => rfl | succ n ih => rw [sumN, ih, Semiring.add_zero]

private def embed (q : Rat) : Complex := ofReal (Real.ofRat q)

private theorem embed_mul (p q : Rat) : embed (p*q) = embed p * embed q := by
  ext <;> simp only [embed, Real.ofRat_mul, ofReal_re, ofReal_im, mul_re, mul_im] <;> grind only

private theorem embed_add (p q : Rat) : embed (p+q) = embed p + embed q := by
  ext <;> simp only [embed, Real.ofRat_add, ofReal_re, ofReal_im, add_re, add_im] <;> grind only

private theorem coefficient_step (x : Complex) (k : Nat) :
    expTerm x (k+1) * ((k : Complex)+1) = expTerm x k * x := by
  have h := Real.expTerm_step (1 : Rat) k
  simp only [Real.expTerm, ratPow_one_left, Rat.div_def, Rat.one_mul, Rat.mul_one] at h
  have h' := congrArg embed h
  rw [embed_mul, embed_add] at h'
  change embed (fact (k+1) : Rat)⁻¹ * ((k : Complex)+1) = embed (fact k : Rat)⁻¹ at h'
  change embed (fact (k+1) : Rat)⁻¹ * x^(k+1) * ((k : Complex)+1) = (embed (fact k : Rat)⁻¹ * x^k)*x
  rw [Semiring.pow_succ, ← h']
  grind only

private def expDiagonal (x y : Complex) (k i : Nat) : Complex :=
  expTerm x i * expTerm y (k - i)

/-- Multiplying the next diagonal by its index splits its weight into the two indices. -/
private theorem expDiagonal_step (x y : Complex) (k : Nat) :
    sumN (expDiagonal x y (k+1)) (k+2) * ((k : Complex)+1) =
    sumN (expDiagonal x y k) (k+1) * (x+y) := by
  let previous := expDiagonal x y k
  let next := expDiagonal x y (k+1)
  let left := fun i : Nat => next i * (i : Complex)
  let right := fun i : Nat => next i * ((k+1-i : Nat) : Complex)
  have split : sumN next (k+2) * ((k : Complex)+1) =
      sumN left (k+2) + sumN right (k+2) := by
    rw [← partial_mul_right, ← partial_add_fn]
    apply partial_congr
    intro i hi
    have hsum : i + (k+1-i) = k+1 := by omega
    have eq := congrArg (fun n : Nat => (n : Complex)) hsum
    simp only [Semiring.natCast_add] at eq
    dsimp [left, right]
    grind only
  have hl : sumN left (k+2) = sumN previous (k+1) * x := by
    rw [partial_shift left (k+1), ← partial_mul_right]
    have hz : left 0 = 0 := by dsimp [left]; grind only
    rw [hz, AddCommMonoid.zero_add]
    apply partial_congr
    intro i _
    have hrest : k + 1 - (i + 1) = k - i := by omega
    dsimp [left, next, previous, expDiagonal]
    rw [hrest, Semiring.natCast_add]
    have h := congrArg (fun t : Complex => t * expTerm y (k-i)) (coefficient_step x i)
    change expTerm x (i+1) * ((i : Complex)+1) * expTerm y (k-i) =
      expTerm x i * x * expTerm y (k-i) at h
    grind only
  have hr : sumN right (k+2) = sumN previous (k+1) * y := by
    change sumN right (k+1) + right (k+1) = _
    have hz : right (k+1) = 0 := by dsimp [right]; simp only [Nat.sub_self]; grind only
    rw [hz, Semiring.add_zero, ← partial_mul_right]
    apply partial_congr
    intro i hi
    dsimp [right, next, previous, expDiagonal]
    rw [show k+1-i = (k-i)+1 by omega, Semiring.natCast_add]
    have h := congrArg (fun t : Complex => expTerm x i * t) (coefficient_step y (k-i))
    change expTerm x i * (expTerm y ((k-i)+1) * (((k-i : Nat) : Complex)+1)) =
      expTerm x i * (expTerm y (k-i) * y) at h
    grind only
  change sumN next (k+2) * ((k : Complex)+1) = sumN previous (k+1) * (x+y)
  rw [split, hl, hr]
  grind only

theorem expTerm_convolution (x y : Complex) (k : Nat) :
    sumN (fun i => expTerm x i * expTerm y (k-i)) (k+1) = expTerm (x+y) k := by
  change sumN (expDiagonal x y k) (k+1) = _
  induction k with
  | zero =>
    have ez (z : Complex) : expTerm z 0 = 1 := by
      change embed ((1 : Rat)⁻¹) * z^0 = 1
      rw [Field.inv_one, Semiring.pow_zero, Semiring.mul_one]
      rfl
    simp only [sumN, expDiagonal, Nat.sub_self, ez, Semiring.mul_one, AddCommMonoid.zero_add]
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
    sumN (fun k => sumN (fun i => f i * g (k-i)) (k+1)) L =
      sumN (fun i => f i * sumN g (L-i)) L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    let row := fun i => f i * sumN g (L-i)
    let edge := fun i => f i * g (L-i)
    have hrow : sumN (fun i => f i * sumN g (L+1-i)) L =
        sumN row L + sumN edge L := by
      rw [← partial_add_fn]
      apply partial_congr
      intro i hi
      rw [show L+1-i = (L-i)+1 by omega, sumN]
      exact Semiring.left_distrib _ _ _
    change sumN (fun k => sumN (fun i => f i * g (k-i)) (k+1)) L +
      (sumN edge L + edge L) = sumN (fun i => f i * sumN g (L+1-i)) L +
        f L * sumN g (L+1-L)
    rw [ih, hrow]
    change sumN row L + (sumN edge L + f L * g (L-L)) =
      sumN row L + sumN edge L + f L * sumN g (L+1-L)
    rw [Nat.sub_self, show L+1-L = 1 by omega]
    change _ = _ + f L * (0 + g 0)
    grind

private def clip (f : Nat → Complex) (K i : Nat) : Complex := if i < K then f i else 0

private theorem sum_clip {K n : Nat} (f : Nat → Complex) (hn : K ≤ n) :
    sumN (clip f K) n = sumN f K := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hn
  rw [hj, partial_add]
  have hleft : sumN (clip f K) K = sumN f K :=
    partial_congr fun i hi => ite_eq_left hi
  have hright : sumN (fun t => clip f K (K+t)) j = 0 := by
    rw [show (fun t => clip f K (K+t)) = (fun _ => 0) from funext (fun t => ite_eq_right (by omega))]
    exact partial_zero j
  rw [hleft, hright, Semiring.add_zero]

private def clippedCoeff (f g : Nat → Complex) (K k : Nat) : Complex :=
  sumN (fun i => clip f K i * clip g K (k-i)) (k+1)

private theorem rectangle_eq (f g : Nat → Complex) (K : Nat) :
    sumN f K * sumN g K = sumN (clippedCoeff f g K) (K+K) := by
  change _ = sumN (fun k => sumN (fun i => clip f K i * clip g K (k-i)) (k+1)) (K+K)
  rw [conv_rows]
  have he : sumN (fun i => clip f K i * sumN (clip g K) (K+K-i)) (K+K) =
      sumN (fun i => clip f K i * sumN g K) (K+K) := by
    apply partial_congr
    intro i _
    by_cases hi : i < K
    · rw [sum_clip g (show K ≤ K+K-i by omega)]
    · simp only [clip, ite_eq_right hi, Semiring.zero_mul]
  rw [he, partial_mul_right, sum_clip f (Nat.le_add_right _ _)]

private theorem coeff_small {f g : Nat → Complex} {K k : Nat} (hk : k < K) :
    clippedCoeff f g K k = sumN (fun i => f i * g (k-i)) (k+1) := by
  apply partial_congr
  intro i hi
  simp only [clip, ite_eq_left (show i < K by omega), ite_eq_left (show k-i < K by omega)]

private theorem norm_sum_le {f : Nat → Complex} {b : Nat → Rat} {n : Nat}
    (h : ∀ i, i < n → cNorm (f i) ≤ Real.ofRat (b i)) :
    cNorm (sumN f n) ≤ Real.ofRat (sumFirst b n) := by
  induction n with
  | zero => rw [sumN, sumFirst, cNorm_zero, Real.ofRat_zero]; exact Std.IsPreorder.le_refl _
  | succ n ih =>
    rw [sumN, sumFirst, Real.ofRat_add]
    have ht := cNorm_add_le (sumN f n) (f n)
    have hup := ih (fun i hi => h i (by omega))
    have hi := h n (by omega)
    grind only

private theorem exp_clip_bound {z : Complex} {M : Rat} (hz : cNorm z ≤ Real.ofRat M) (K i : Nat) :
    cNorm (clip (expTerm z) K i) ≤ Real.ofRat (Real.expTerm M i) := by
  by_cases hi : i < K
  · simpa only [clip, ite_eq_left hi] using expTerm_norm_le hz i
  · simp only [clip, ite_eq_right hi, cNorm_zero]
    have hM : 0 ≤ M := (Real.ofRat_le_ofRat 0 _).mp (by have := cNorm_nonneg z; grind only [Real.ofRat_zero])
    exact (Real.ofRat_le_ofRat 0 _).mpr (Real.expTerm_nonneg hM i)

private theorem clippedCoeff_bound {z w : Complex} {M : Rat}
    (hz : cNorm z ≤ Real.ofRat M) (hw : cNorm w ≤ Real.ofRat M)
    (K k : Nat) : cNorm (clippedCoeff (expTerm z) (expTerm w) K k) ≤
      Real.ofRat (Real.expTerm (M+M) k) := by
  rw [← Real.expTerm_convolution M M k]
  apply norm_sum_le
  intro i _
  rw [cNorm_mul, Real.ofRat_mul]
  have hl := exp_clip_bound hz K i
  have hr := exp_clip_bound hw K (k-i)
  have hl0 := cNorm_nonneg (clip (expTerm z) K i)
  have hr0 := cNorm_nonneg (clip (expTerm w) K (k-i))
  exact Std.IsPreorder.le_trans _ _ _ (OrderedRing.mul_le_mul_of_nonneg_right hl hr0)
    (OrderedRing.mul_le_mul_of_nonneg_left hr (by grind only))

private theorem rect_error {z w : Complex} {M : Rat} (hz : cNorm z ≤ Real.ofRat M)
    (hw : cNorm w ≤ Real.ofRat M) (K : Nat) :
    cNorm (sumN (expTerm z) K * sumN (expTerm w) K - sumN (expTerm (z+w)) K) ≤
      Real.ofRat (sumFirst (Real.expTerm (M+M)) (K+K) - sumFirst (Real.expTerm (M+M)) K) := by
  let c := clippedCoeff (expTerm z) (expTerm w) K
  have rect : sumN (expTerm z) K * sumN (expTerm w) K = sumN c (K+K) := rectangle_eq _ _ K
  have head : sumN c K = sumN (expTerm (z+w)) K :=
    partial_congr fun k hk => (coeff_small hk).trans (expTerm_convolution z w k)
  rw [rect, partial_add, head]
  rw [show sumN (expTerm (z+w)) K + sumN (fun j => c (K+j)) K -
      sumN (expTerm (z+w)) K = sumN (fun j => c (K+j)) K by grind only]
  have h := norm_sum_le (f := fun j => c (K+j)) (b := fun j => Real.expTerm (M+M) (K+j)) (n := K)
    (fun j _ => clippedCoeff_bound hz hw K (K+j))
  have he : sumFirst (Real.expTerm (M+M)) (K+K) - sumFirst (Real.expTerm (M+M)) K =
      sumFirst (fun j => Real.expTerm (M+M) (K+j)) K := by rw [sumFirst_add]; grind only
  rwa [he]

private theorem range_eq_sumN (f : Nat → Complex) (n : Nat) : sumOver f (List.range n) = sumN f n := by
  have app (A B : List Nat) : sumOver f (A++B) = sumOver f A + sumOver f B := by
    induction A with
    | nil => simp only [List.nil_append, sumOver]; grind only
    | cons i A ih => simp only [List.cons_append, sumOver, ih]; grind only
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, app, ih, sumN]; change _ + (f n + 0) = _; rw [Semiring.add_zero]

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
  have hz : cNorm z ≤ Real.ofRat M := by dsimp [M]; grind only
  have hw : cNorm w ≤ Real.ofRat M := by dsimp [M]; grind only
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

theorem Complex.conj_add (z w : Complex) : conj (z+w) = conj z + conj w := by
  ext <;> simp only [conj, add_re, add_im] <;> grind only

theorem Complex.conj_sub (z w : Complex) : conj (z-w) = conj z - conj w := by
  ext <;> simp only [conj, Ring.sub_eq_add_neg, add_re, add_im, neg_re, neg_im] <;> grind only

theorem Complex.cNorm_conj (z : Complex) : cNorm (conj z) = cNorm z := by
  apply congrArg Real.sqrt
  change z.re ^ 2 + (-z.im)^2 = z.re ^ 2 + z.im^2
  grind only

theorem HasSum.conj {ι : Type} {f : ι → Complex} {z : Complex} (h : HasSum f z) :
    HasSum (fun i => Complex.conj (f i)) (Complex.conj z) := by
  intro ε he
  obtain ⟨K,hK⟩ := h ε he
  refine ⟨K,fun J hJ hc => ?_⟩
  have eq (L : List ι) : sumOver (fun i => Complex.conj (f i)) L = Complex.conj (sumOver f L) := by
    induction L with
    | nil => apply Complex.ext <;> simp only [sumOver, Complex.conj, zero_re, zero_im] <;> grind only
    | cons i L ih => rw [sumOver, sumOver, ih, conj_add]
  rw [eq, ← conj_sub, cNorm_conj]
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

private theorem imaginary_add (x y : Real) :
    (Complex.mk 0 (x+y)) = (Complex.mk 0 x) + (Complex.mk 0 y) := by
  apply Complex.ext
  · change (0 : Real) = 0+0; grind only
  · rfl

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

private def subtotal (z : Complex) : Nat → Complex
  | 0 => 0
  | n+1 => subtotal z n + Complex.expTerm z n

private theorem subtotal_eq (z : Complex) (n : Nat) :
    sumOver (Complex.expTerm z) (List.range n) = subtotal z n := by
  have app (A B : List Nat) : sumOver (Complex.expTerm z) (A++B) =
      sumOver (Complex.expTerm z) A + sumOver (Complex.expTerm z) B := by
    induction A with
    | nil => simp only [List.nil_append, sumOver]; grind only
    | cons i A ih => simp only [List.cons_append, sumOver, ih]; grind only
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, app, ih, subtotal]; change _ + (_ + 0) = _; rw [Semiring.add_zero]

private theorem norm_eq_of_sq {z : Complex} {x : Real} (hx : 0 ≤ x) (h : normSq z = x*x) :
    cNorm z = x := by
  have hsq := cNorm_sq z
  rw [h] at hsq
  have hp := cNorm_nonneg z
  by_cases g : x < cNorm z
  · have := OrderedRing.mul_pos (show 0 < cNorm z-x by grind only) (show 0 < cNorm z+x by grind only)
    grind only
  by_cases g' : cNorm z < x
  · have := OrderedRing.mul_pos (show 0 < x-cNorm z by grind only) (show 0 < x+cNorm z by grind only)
    grind only
  grind only

private theorem coeffNorm (z : Complex) (n : Nat) :
    cNorm (Complex.expTerm z n) = ofRat ((fact n : Rat)⁻¹) * (cNorm z)^n := by
  have h : 0 ≤ ofRat ((fact n : Rat)⁻¹) := (ofRat_le_ofRat 0 _).mpr <|
    Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (fact_pos n)))
  rw [Complex.expTerm, cNorm_mul, cNorm_pow, norm_eq_of_sq h (by
    simp only [normSq, ofReal_re, ofReal_im]; grind only)]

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
    rw [subtotal_eq] at hnear
    have ht := cNorm_add_le (-(subtotal z (m+N)-expSeriesSum z)) (subtotal z (m+N)-subtotal z m)
    rw [show -(subtotal z (m+N)-expSeriesSum z)+(subtotal z (m+N)-subtotal z m) =
      expSeriesSum z-subtotal z m by grind only, cNorm_neg] at ht
    have := finite N
    have := cNorm_nonneg (Complex.expTerm z (m+N))
    dsimp [e] at hnear
    grind only
  · grind only

private theorem axis_norm {x : Real} (hx : 0 ≤ x) : cNorm (⟨0,x⟩ : Complex) = x := by
  apply norm_eq_of_sq hx
  change 0^2 + x^2 = x*x
  grind only

private theorem small_trig_bounds {x : Real} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (-(x^4/12) ≤ cos x-(1-x^2/2) ∧ cos x-(1-x^2/2) ≤ x^4/12) ∧
    (-(x^4/12) ≤ sin x-(x-x^3/6) ∧ sin x-(x-x^3/6) ≤ x^4/12) := by
  let z : Complex := ⟨0,x⟩
  have hz : cNorm z = x := axis_norm hx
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
    simp only [subtotal, Complex.expTerm, Semiring.pow_succ, Semiring.pow_zero,
      add_re, zero_re, mul_re, mul_im, ofReal_re, ofReal_im, one_re, one_im, c0, c1, h2, h3]
    dsimp [z]; grind only
  have im : (subtotal z 4).im = x-x^3/6 := by
    simp only [subtotal, Complex.expTerm, Semiring.pow_succ, Semiring.pow_zero,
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
      have addLast (J : List Nat) (i : Nat) : sumRealOver f (J++[i]) = sumRealOver f J+f i := by
        induction J with
        | nil => simp only [List.nil_append, sumRealOver]; grind only
        | cons j J ih => simp only [List.cons_append, sumRealOver, ih]; grind only
      rw [List.range_succ, addLast]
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

theorem analyticAt_expSeriesSum (z : Complex) : AnalyticAt expSeriesSum z := by
  let a := fun k : Nat => expSeriesSum z * ofReal (Real.ofRat ((Kernel.Analysis.fact k : Rat)⁻¹))
  refine ⟨1, by grind only, a, fun w _ => ?_⟩
  have h := (expSeriesSum_hasSum (w-z)).mul_left (expSeriesSum z)
  rw [← expSeriesSum_add, show z+(w-z) = w by grind only] at h
  have eq : (fun k => a k*(w-z)^k) = fun k => expSeriesSum z*Complex.expTerm (w-z) k := by
    funext k
    dsimp [a, Complex.expTerm]
    rw [Semiring.mul_assoc]
  rw [eq]
  exact h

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

def sumCells (f : Nat → Complex) : Nat → Complex
  | 0 => 0
  | n+1 => sumCells f n + f n

def riemannSum {a b : Real} (P : TaggedPartition a b) (f : Real → Complex) : Complex :=
  sumCells (fun i => ofReal (P.point (i+1)-P.point i) * f (P.tag i)) P.size

@[simp] theorem sum_zero {a b : Real} (P : TaggedPartition a b) :
    P.riemannSum (fun _ => 0) = 0 := by
  unfold riemannSum
  induction P.size with
  | zero => rfl
  | succ n ih => rw [sumCells, ih, Semiring.mul_zero, Semiring.add_zero]

theorem sum_add {a b : Real} (P : TaggedPartition a b) (f g : Real → Complex) :
    P.riemannSum (fun x => f x + g x) = P.riemannSum f + P.riemannSum g := by
  unfold riemannSum
  induction P.size with
  | zero => simp only [sumCells, Semiring.add_zero]
  | succ n ih => simp only [sumCells] at *; grind only

theorem sum_mul_left {a b : Real} (P : TaggedPartition a b) (c : Complex) (f : Real → Complex) :
    P.riemannSum (fun x => c * f x) = c * P.riemannSum f := by
  unfold riemannSum
  induction P.size with
  | zero => simp only [sumCells, Semiring.mul_zero]
  | succ n ih => simp only [sumCells, ih]; grind only

theorem sum_const {a b : Real} (P : TaggedPartition a b) (w : Complex) :
    P.riemannSum (fun _ => w) = ofReal (b-a)*w := by
  have hadd (x y : Real) : ofReal x + ofReal y = ofReal (x+y) := by
    ext <;> simp only [add_re, add_im, ofReal_re, ofReal_im] <;> grind only
  have sums (n : Nat) :
      sumCells (fun i => ofReal (P.point (i+1)-P.point i)*w) n =
        ofReal (P.point n-P.point 0)*w := by
    induction n with
    | zero => rw [show P.point 0-P.point 0 = 0 by grind only]
              exact (Semiring.zero_mul w).symm
    | succ n ih =>
      rw [sumCells, ih, ← Semiring.right_distrib, hadd,
        show P.point n-P.point 0 + (P.point (n+1)-P.point n) = P.point (n+1)-P.point 0 by grind only]
  unfold riemannSum
  simpa only [P.first, P.last] using sums P.size

end TaggedPartition

/-- Riemann sums for all sufficiently fine tagged partitions converge to z. -/
def HasIntegralOn (f : Real → Complex) (a b : Real) (z : Complex) : Prop :=
  a ≤ b ∧ ∀ ε : Real, 0 < ε → ∃ δ : Real, 0 < δ ∧
    ∀ P : TaggedPartition a b, P.Fine δ → cNorm (P.riemannSum f - z) < ε

theorem common_radius {u v : Real} (hu : 0 < u) (hv : 0 < v) :
    ∃ r : Real, 0 < r ∧ r ≤ u ∧ r ≤ v := by
  by_cases h : u ≤ v
  · exact ⟨u, hu, by grind only, h⟩
  · exact ⟨v, hv, by grind only, by grind only⟩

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

private theorem scale_tolerance (c : Complex) {ε : Real} (hε : 0 < ε) :
    ∃ η : Real, 0 < η ∧ ∀ {z : Complex}, cNorm z < η → cNorm (c*z) < ε := by
  let d := cNorm c + 1
  have hn := cNorm_nonneg c
  have hd : 0 < d := by dsimp [d]; grind only
  let η := ε/d
  have he : 0 < η := OrderedRing.mul_pos hε (Field.IsOrdered.inv_pos_iff.mpr hd)
  refine ⟨η, he, fun {z} hz => ?_⟩
  have heq : d*η = ε := by
    have := Field.mul_inv_cancel (show d ≠ 0 by grind only)
    dsimp [η]
    grind only
  have h₂ := OrderedRing.mul_lt_mul_of_pos_left hz hd
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (show cNorm c ≤ d by dsimp [d]; grind only) (cNorm_nonneg z)
  rw [cNorm_mul]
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

private theorem abs_of_nonpos_real {x : Real} (hx : x ≤ 0) : Real.abs x = -x := by
  by_cases h : x < 0
  · exact Real.abs_of_neg h
  · have h0 : x = 0 := by grind only
    rw [h0, Real.abs_of_nonneg (by grind only)]
    grind only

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
  have hu : Real.abs (u-t) = t-u := by rw [abs_of_nonpos_real (by grind only)]; grind only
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
  let d := b-a+1
  have hd : 0 < d := by dsimp [d]; grind only
  let η := ε/d
  have hη : 0 < η := OrderedRing.mul_pos hε (Field.IsOrdered.inv_pos_iff.mpr hd)
  have he : η*(b-a) < ε := by
    have hh := OrderedRing.mul_lt_mul_of_pos_left (show b-a < d by dsimp [d]; grind only) hη
    rwa [show η*d = ε from Field.div_mul_cancel (show d ≠ 0 by grind only)] at hh
  obtain ⟨δ, hδ, hd'⟩ := hF η hη
  refine ⟨δ, hδ, fun P hP => ?_⟩
  let w := fun i : Nat => ofReal (P.point (i+1)-P.point i)*f (P.tag i)
  have bound (n : Nat) (hn : n ≤ P.size) :
      cNorm (TaggedPartition.sumCells w n - (F (P.point n)-F (P.point 0))) ≤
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
      have htri := cNorm_add_le (TaggedPartition.sumCells w n-(F (P.point n)-F (P.point 0)))
        (w n-(F (P.point (n+1))-F (P.point n)))
      rw [show (TaggedPartition.sumCells w n-(F (P.point n)-F (P.point 0)))+
        (w n-(F (P.point (n+1))-F (P.point n))) =
        TaggedPartition.sumCells w (n+1)-(F (P.point (n+1))-F (P.point 0)) by rw [TaggedPartition.sumCells]; grind only] at htri
      have heq : η*(P.point n-P.point 0)+η*(P.point (n+1)-P.point n) = η*(P.point (n+1)-P.point 0) := by grind only
      grind only
  have h := bound P.size (Nat.le_refl _)
  rw [P.first, P.last] at h
  exact Preorder.lt_of_le_of_lt h he


end RH.GRH

namespace RH.GRH

open Lean.Grind Std Complex

theorem Complex.re_le_cNorm (z : Complex) : z.re ≤ cNorm z := by
  have hs := cNorm_sq z
  have hn := cNorm_nonneg z
  have hi := OrderedRing.sq_nonneg (a := z.im)
  unfold normSq at hs
  by_cases h : cNorm z < z.re
  · have := OrderedRing.mul_pos (show 0 < z.re-cNorm z by grind only)
      (show 0 < z.re+cNorm z by grind only)
    grind only
  · grind only

theorem Complex.cNorm_ofReal_nonneg {t : Real} (ht : 0 ≤ t) : cNorm (ofReal t) = t := by
  have hs := cNorm_sq (ofReal t)
  have hn := cNorm_nonneg (ofReal t)
  simp only [normSq, ofReal_re, ofReal_im] at hs
  by_cases h : t < cNorm (ofReal t)
  · have := OrderedRing.mul_pos (show 0 < cNorm (ofReal t)-t by grind only)
      (show 0 < cNorm (ofReal t)+t by grind only)
    grind only
  by_cases h : cNorm (ofReal t) < t
  · have := OrderedRing.mul_pos (show 0 < t-cNorm (ofReal t) by grind only)
      (show 0 < t+cNorm (ofReal t) by grind only)
    grind only
  grind only

namespace TaggedPartition

private theorem cell_width_nonneg {a b : Real} (P : TaggedPartition a b) {i : Nat} (hi : i < P.size) :
    0 ≤ P.point (i+1)-P.point i := by have := P.tag_mem i hi; grind only

private theorem first_le_point {a b : Real} (P : TaggedPartition a b) {n : Nat} (hn : n ≤ P.size) :
    a ≤ P.point n := by
  induction n with
  | zero => rw [P.first]; grind only
  | succ n ih =>
    have h := ih (by omega)
    have := P.tag_mem n (by omega)
    grind only

theorem sum_nonneg {a b : Real} (P : TaggedPartition a b) (f : Real → Real)
    (hf : ∀ t, a ≤ t → 0 ≤ f t) : 0 ≤ (P.riemannSum (fun t => ofReal (f t))).re := by
  let g := fun i : Nat => ofReal (P.point (i+1)-P.point i)*ofReal (f (P.tag i))
  have h (n : Nat) (hn : n ≤ P.size) : 0 ≤ (sumCells g n).re := by
    induction n with
    | zero => change (0 : Real) ≤ 0; grind only
    | succ n ih =>
      have hp := ih (by omega)
      have htag := P.tag_mem n (by omega)
      have hpoint := first_le_point P (n := n) (by omega)
      have hweight := OrderedRing.mul_nonneg (cell_width_nonneg P (i := n) (by omega))
        (hf (P.tag n) (by grind only))
      simp only [sumCells, add_re, g, mul_re, ofReal_re, ofReal_im] at *
      grind only
  exact h P.size (Nat.le_refl _)

theorem norm_sum_le {a b : Real} (P : TaggedPartition a b) (f : Real → Complex) :
    cNorm (P.riemannSum f) ≤ (P.riemannSum (fun t => ofReal (cNorm (f t)))).re := by
  let w := fun i : Nat => P.point (i+1)-P.point i
  let g := fun i : Nat => ofReal (w i)*f (P.tag i)
  let h := fun i : Nat => ofReal (w i)*ofReal (cNorm (f (P.tag i)))
  have bound (n : Nat) (hn : n ≤ P.size) : cNorm (sumCells g n) ≤ (sumCells h n).re := by
    induction n with
    | zero => change cNorm 0 ≤ 0; rw [cNorm_zero]; grind only
    | succ n ih =>
      have hprev := ih (by omega)
      have hscale := cNorm_ofReal_nonneg (show 0 ≤ w n from cell_width_nonneg P (by omega))
      have htri := cNorm_add_le (sumCells g n) (g n)
      have hg : cNorm (g n) = w n * cNorm (f (P.tag n)) := (cNorm_mul _ _).trans (by rw [hscale])
      have hh : (h n).re = w n * cNorm (f (P.tag n)) := by
        simp only [h, mul_re, ofReal_re, ofReal_im]; grind only
      rw [sumCells, sumCells, add_re]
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

theorem HasIntegralOn.norm_le {f : Real → Complex} {a b : Real} {x y : Complex}
    (hx : HasIntegralOn f a b x) (hy : HasIntegralOn (fun t => ofReal (cNorm (f t))) a b y) :
    cNorm x ≤ y.re := by
  apply norm_bound_of_limits
  intro ε hε
  have he : 0 < ε/2 := by grind only
  obtain ⟨d, hd, hPf⟩ := hx.2 _ he
  obtain ⟨e, he, hPg⟩ := hy.2 _ he
  obtain ⟨r, hr, hrd, hre⟩ := common_radius hd he
  obtain ⟨P, hPr⟩ := TaggedPartition.exists_fine hx.1 hr
  refine ⟨_, _, P.norm_sum_le f, hPf P ?_, hPg P ?_⟩
  · intro i hi; have := hPr i hi; grind only
  · intro i hi; have := hPr i hi; grind only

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

theorem cNorm_intIoi_le {f : Real → Complex} (hf : IntegrableIoi f)
    (hg : IntegrableIoi (fun t => ofReal (cNorm (f t)))) :
    cNorm (intIoi f) ≤ (intIoi (fun t => ofReal (cNorm (f t)))).re := by
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  rw [hx.intIoi_eq, hy.intIoi_eq]
  apply norm_bound_of_limits
  intro ε hε
  have hη : 0 < ε/2 := by grind only
  obtain ⟨r, R, hr, hrR, hh⟩ := (hx.2 _ hη).inter (hy.2 _ hη)
  have h := hh r R hr (by grind only) (by grind only)
  obtain ⟨I, hI⟩ := hx.1 r R hr hrR
  obtain ⟨J, hJ⟩ := hy.1 r R hr hrR
  exact ⟨I, J, hI.norm_le hJ, h.1 I hI, h.2 J hJ⟩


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
  let d := y.re+1
  have hd : 0 < d := by dsimp [d]; grind only
  let η := ε/d
  have hη : 0 < η := OrderedRing.mul_pos hε (Field.IsOrdered.inv_pos_iff.mpr hd)
  have hlim : η*y.re < ε := by
    have hh := OrderedRing.mul_lt_mul_of_pos_left (show y.re < d by dsimp [d]; grind only) hη
    change ε/d * y.re < ε
    rwa [show η*d = ε from Field.div_mul_cancel (show d ≠ 0 by grind only)] at hh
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

private theorem isum_perm (f : ι → Complex) {A B : List ι} (h : A.Perm B) :
    sumOver f A = sumOver f B := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [sumOver, ih]
  | swap => simp only [sumOver]; grind only
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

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
      simp only [sumOver, add_re, ofReal_re]
      grind only
  | cons j J ih =>
    obtain ⟨hj, hJn⟩ := List.nodup_cons.mp hJ
    have hmem := hsub (show j ∈ j :: J from List.mem_cons_self)
    have htail : J ⊆ L.erase j := by
      intro k hk
      have hne : k ≠ j := fun e => hj (e ▸ hk)
      exact (List.mem_erase_of_ne hne).mpr (hsub (List.mem_cons_of_mem j hk))
    have hh := ih hJn htail
    rw [isum_perm f (List.perm_cons_erase hmem), isum_perm (fun i => ofReal (b i)) (List.perm_cons_erase hmem)]
    simp only [sumOver, add_re, ofReal_re]
    rw [show f j + sumOver f (L.erase j) - (f j + sumOver f J) = sumOver f (L.erase j) - sumOver f J by grind only]
    grind only

private theorem weighted_subsum_bounds {f : ι → Real → Complex} {b : ι → Real} {g : Real → Real}
    (hb : Summable (fun i => ofReal (b i))) (hgn : ∀ t, 0 < t → 0 ≤ g t)
    (hf : ∀ i t, 0 < t → cNorm (f i t) ≤ b i*g t) :
    ∀ η : Real, 0 < η → ∃ K : List ι, ∀ J : List ι, J.Nodup → K ⊆ J →
    ∀ t, 0 < t → cNorm (sumOver (fun i => f i t) J - tsum (fun i => f i t)) ≤ η*g t := by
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
  let d := y.re+1
  have hd : 0 < d := by dsimp [d]; grind only
  let η := ε/d
  have hη : 0 < η := OrderedRing.mul_pos hε (Field.IsOrdered.inv_pos_iff.mpr hd)
  have hlim : η*y.re < ε := by
    have hh := OrderedRing.mul_lt_mul_of_pos_left (show y.re < d by dsimp [d]; grind only) hη
    rwa [show η*d = ε from Field.div_mul_cancel (show d ≠ 0 by grind only)] at hh
  obtain ⟨K, hK⟩ := weighted_subsum_bounds hb hgn hdom η hη
  refine ⟨K, fun J hJ hsub => ?_⟩
  have hY : HasIntegralIoi (fun t => ofReal (η*g t)) (ofReal η*y) := by
    have he : (fun t => ofReal η * ofReal (g t)) = (fun t => ofReal (η*g t)) := by
      funext t
      ext <;> simp only [mul_re, mul_im, ofReal_re, ofReal_im] <;> grind only
    exact he ▸ hy.mul_left (ofReal η)
  have hbound := ((hasIntegralIoi_sumOver hf J).sub hx).norm_le_of_bound hY (hK J hJ hsub)
  simp only [mul_re, ofReal_re, ofReal_im, Semiring.zero_mul] at hbound
  grind only


end RH.GRH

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
