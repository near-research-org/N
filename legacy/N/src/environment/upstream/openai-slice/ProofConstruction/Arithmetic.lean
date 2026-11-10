import RHSerialization.NativeArithmetic

/-!
Finite equality certificates for the existing construction language.

Every certificate is interpreted over the same arbitrary input z and explicit
domain D. Its soundness includes definedness of both sides. Division, root,
and power rules retain their nonzero obligations; roots and powers have only
congruence rules here, so no branch-dependent identity is silently assumed.

There is no constructor accepting an arbitrary semantic equality. Certificate
terms are built from the listed finite rules, and soundness is proved by
induction on those terms. The names below are Lean internals, not new glyphs.
-/
namespace ProofConstruction.Arithmetic
open RHSerialization.Native

noncomputable section

def DefinedOn (D : ℂ → Prop) (e : Expr) : Prop := ∀ z, D z → e.Defined z
def NonzeroOn (D : ℂ → Prop) (e : Expr) : Prop := ∀ z, D z → e.eval z ≠ 0

def EquivalentOn (D : ℂ → Prop) (a b : Expr) : Prop :=
  ∀ z, D z → a.Defined z ∧ b.Defined z ∧ a.eval z = b.eval z

theorem unit_defined (D : ℂ → Prop) : DefinedOn D unit := by
  intro z hz
  trivial

theorem unit_nonzero (D : ℂ → Prop) : NonzeroOn D unit := by
  intro z hz
  simp [unit, unitLabel, Expr.eval]

theorem zero_defined (D : ℂ → Prop) : DefinedOn D zero := by
  intro z hz
  exact ⟨trivial, unit_nonzero D z hz⟩

@[simp] theorem unit_value (z : ℂ) : unit.eval z = 1 := by
  simp [unit, unitLabel, Expr.eval]

@[simp] theorem zero_value (z : ℂ) : zero.eval z = 0 := by
  simp [zero, unit, unitLabel, Expr.eval]

theorem clicks_defined (D : ℂ → Prop) (k : Int) : DefinedOn D (.click k unit) := by
  intro z hz
  exact ⟨trivial, unit_nonzero D z hz⟩

@[simp] theorem clicks_value (k : Int) (z : ℂ) : (Expr.click k unit).eval z = k := by
  simp [Expr.eval, unit_value]

inductive Certificate (D : ℂ → Prop) : Expr → Expr → Prop where
  | refl {a} : DefinedOn D a → Certificate D a a
  | symm {a b} : Certificate D a b → Certificate D b a
  | trans {a b c} : Certificate D a b → Certificate D b c → Certificate D a c
  | windCongr {a a' b b'} : Certificate D a a' → Certificate D b b' →
      Certificate D (.wind a b) (.wind a' b')
  | spinCongr {a a' b b'} : Certificate D a a' → Certificate D b b' →
      Certificate D (.spin a b) (.spin a' b')
  | clickCongr (k : Int) {a b} : Certificate D a b → NonzeroOn D a →
      Certificate D (.click k a) (.click k b)
  | rootCongr {d d' a a'} : Certificate D d d' → Certificate D a a' →
      NonzeroOn D d → NonzeroOn D a →
      Certificate D (.root d a) (.root d' a')
  | powerCongr {a a' e e'} : Certificate D a a' → Certificate D e e' →
      NonzeroOn D a → Certificate D (.power a e) (.power a' e')
  | windAssoc (a b c) : DefinedOn D a → DefinedOn D b → DefinedOn D c →
      Certificate D (.wind (.wind a b) c) (.wind a (.wind b c))
  | windComm (a b) : DefinedOn D a → DefinedOn D b →
      Certificate D (.wind a b) (.wind b a)
  | windZero (a) : DefinedOn D a → Certificate D (.wind a zero) a
  | spinAssoc (a b c) : DefinedOn D a → DefinedOn D b → DefinedOn D c →
      Certificate D (.spin (.spin a b) c) (.spin a (.spin b c))
  | spinComm (a b) : DefinedOn D a → DefinedOn D b →
      Certificate D (.spin a b) (.spin b a)
  | spinUnit (a) : DefinedOn D a → Certificate D (.spin a unit) a
  | distributivity (a b c) : DefinedOn D a → DefinedOn D b → DefinedOn D c →
      Certificate D (.spin a (.wind b c)) (.wind (.spin a b) (.spin a c))
  | signedClickCancellation (k : Int) (operand : Expr) :
      DefinedOn D operand → NonzeroOn D operand →
      Certificate D (.wind (.click k operand) (.click (-k) operand)) zero
  | reciprocalCancellation (a) : DefinedOn D a → NonzeroOn D a →
      Certificate D (.spin a (.click 1 a)) unit
  | spinCancel {factor a b} :
      Certificate D (.spin factor a) (.spin factor b) → NonzeroOn D factor →
      Certificate D a b
  | ringAsClicks (r : RingLabel) : Certificate D (.ring r) (.click (r.val : Int) unit)
  | clicksWind (k l : Int) :
      Certificate D (.wind (.click k unit) (.click l unit)) (.click (k+l) unit)
  | clicksSpin (k l : Int) :
      Certificate D (.spin (.click k unit) (.click l unit)) (.click (k*l) unit)

/-- Every finite certificate preserves value and definedness on its declared
domain, with precisely the same bound input on both sides. -/
theorem Certificate.sound {D : ℂ → Prop} {a b : Expr} (proof : Certificate D a b) :
    EquivalentOn D a b := by
  intro z hz
  induction proof with
  | refl ha => exact ⟨ha z hz, ha z hz, rfl⟩
  | symm _ ih => exact ⟨ih.2.1, ih.1, ih.2.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1, ih₂.2.1, ih₁.2.2.trans ih₂.2.2⟩
  | windCongr _ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2.1, ih₂.2.1⟩,
      congrArg₂ (fun x y : ℂ => x+y) ih₁.2.2 ih₂.2.2⟩
  | spinCongr _ _ ih₁ ih₂ =>
    exact ⟨⟨ih₁.1, ih₂.1⟩, ⟨ih₁.2.1, ih₂.2.1⟩,
      congrArg₂ (fun x y : ℂ => x*y) ih₁.2.2 ih₂.2.2⟩
  | clickCongr k _ hn ih =>
    have hn' := hn z hz
    have hnr := hn'
    rw [ih.2.2] at hnr
    exact ⟨⟨ih.1, hn'⟩, ⟨ih.2.1, hnr⟩,
      congrArg (fun x : ℂ => (k : ℂ)/x) ih.2.2⟩
  | rootCongr _ _ hd ha ihd iha =>
    have hd' := hd z hz
    have ha' := ha z hz
    have hdr := hd'
    have har := ha'
    rw [ihd.2.2] at hdr
    rw [iha.2.2] at har
    exact ⟨⟨ihd.1, iha.1, hd', ha'⟩, ⟨ihd.2.1, iha.2.1, hdr, har⟩,
      congrArg₂ (fun d a : ℂ => a ^ d⁻¹) ihd.2.2 iha.2.2⟩
  | powerCongr _ _ ha iha ihe =>
    have ha' := ha z hz
    have har := ha'
    rw [iha.2.2] at har
    exact ⟨⟨iha.1, ihe.1, ha'⟩, ⟨iha.2.1, ihe.2.1, har⟩,
      congrArg₂ (fun a e : ℂ => a ^ e) iha.2.2 ihe.2.2⟩
  | windAssoc a b c ha hb hc =>
    exact ⟨⟨⟨ha z hz, hb z hz⟩, hc z hz⟩,
      ⟨ha z hz, hb z hz, hc z hz⟩, add_assoc _ _ _⟩
  | windComm a b ha hb =>
    exact ⟨⟨ha z hz, hb z hz⟩, ⟨hb z hz, ha z hz⟩, add_comm _ _⟩
  | windZero a ha =>
    refine ⟨⟨ha z hz, zero_defined D z hz⟩, ha z hz, ?_⟩
    simp [Expr.eval, zero_value]
  | spinAssoc a b c ha hb hc =>
    exact ⟨⟨⟨ha z hz, hb z hz⟩, hc z hz⟩,
      ⟨ha z hz, hb z hz, hc z hz⟩, mul_assoc _ _ _⟩
  | spinComm a b ha hb =>
    exact ⟨⟨ha z hz, hb z hz⟩, ⟨hb z hz, ha z hz⟩, mul_comm _ _⟩
  | spinUnit a ha =>
    refine ⟨⟨ha z hz, unit_defined D z hz⟩, ha z hz, ?_⟩
    simp [Expr.eval, unit_value]
  | distributivity a b c ha hb hc =>
    exact ⟨⟨ha z hz, hb z hz, hc z hz⟩,
      ⟨⟨ha z hz, hb z hz⟩, ha z hz, hc z hz⟩, mul_add _ _ _⟩
  | signedClickCancellation k operand hd hn =>
    refine ⟨⟨⟨hd z hz, hn z hz⟩, hd z hz, hn z hz⟩, zero_defined D z hz, ?_⟩
    simp [Expr.eval, zero_value, Int.cast_neg, neg_div]
  | reciprocalCancellation a hd hn =>
    refine ⟨⟨hd z hz, hd z hz, hn z hz⟩, unit_defined D z hz, ?_⟩
    simpa [Expr.eval, unit_value, one_div] using mul_inv_cancel₀ (hn z hz)
  | spinCancel _ hn ih =>
    exact ⟨ih.1.2, ih.2.1.2, mul_left_cancel₀ (hn z hz) ih.2.2⟩
  | ringAsClicks r =>
    refine ⟨trivial, clicks_defined D _ z hz, ?_⟩
    simp [Expr.eval, unit_value]
  | clicksWind k l =>
    refine ⟨⟨clicks_defined D k z hz, clicks_defined D l z hz⟩,
      clicks_defined D (k+l) z hz, ?_⟩
    simp [Expr.eval, unit_value, Int.cast_add]
  | clicksSpin k l =>
    refine ⟨⟨clicks_defined D k z hz, clicks_defined D l z hz⟩,
      clicks_defined D (k*l) z hz, ?_⟩
    simp [Expr.eval, unit_value, Int.cast_mul]

/-- An actual source-style signed-click cancellation certificate. -/
theorem cancelThree (D : ℂ → Prop) :
    Certificate D (.wind (.click 3 unit) (.click (-3) unit)) zero :=
  .signedClickCancellation 3 unit (unit_defined D) (unit_nonzero D)

/-- Multiplicative cancellation is available exactly with its nonzero premise. -/
theorem cancelNonzeroFactor {D : ℂ → Prop} {factor a b : Expr}
    (proof : Certificate D (.spin factor a) (.spin factor b))
    (nonzero : NonzeroOn D factor) : Certificate D a b :=
  .spinCancel proof nonzero

theorem unit_not_null {D : ℂ → Prop} (inhabited : ∃ z, D z) :
    ¬ Certificate D unit zero := by
  intro proof
  obtain ⟨z, hz⟩ := inhabited
  have h := (proof.sound z hz).2.2
  simp at h

theorem zero_cannot_be_cancelled {D : ℂ → Prop} (inhabited : ∃ z, D z) :
    ¬ NonzeroOn D zero := by
  intro nonzero
  obtain ⟨z, hz⟩ := inhabited
  exact nonzero z hz (zero_value z)

/-- An invalid subexpression cannot be erased merely because Lean's total
evaluation happens to yield a familiar value for the surrounding expression. -/
theorem no_certificate_from_undefined {D : ℂ → Prop} {a b : Expr}
    {z : ℂ} (hz : D z) (undefined : ¬ a.Defined z) : ¬ Certificate D a b :=
  fun proof => undefined (proof.sound z hz).1

theorem zero_times_divisionByNull_rejected {D : ℂ → Prop}
    (inhabited : ∃ z, D z) :
    ¬ Certificate D (.spin zero (.click 1 zero)) zero := by
  obtain ⟨z, hz⟩ := inhabited
  apply no_certificate_from_undefined hz
  simp [Expr.Defined, zero_value]

theorem undefined_power_zero_rejected {D : ℂ → Prop}
    (inhabited : ∃ z, D z) :
    ¬ Certificate D (.power (.click 1 zero) zero) unit := by
  obtain ⟨z, hz⟩ := inhabited
  apply no_certificate_from_undefined hz
  simp [Expr.Defined, zero_value]

#print axioms Certificate.sound
#print axioms unit_not_null
#print axioms zero_cannot_be_cancelled
#print axioms zero_times_divisionByNull_rejected
#print axioms undefined_power_zero_rejected

end
end ProofConstruction.Arithmetic

