import ProofConstruction.Arithmetic
import RHSerialization.NativeNaturals

/-!
Checked operational laws for native powers, roots, and repeated spins.

Natural powers agree with repeated composition. Taking a chosen natural root
and then that natural power recovers a nonzero operand even over the complex
numbers. The reverse order requires an explicit principal-argument sector;
positive real operands satisfy that sector condition. No unrestricted rule
`sqrt(x^2) = x` is introduced.

These lemmas retain the existing `Expr.Defined` policy. That policy excludes
zero bases of powers and zero operands of roots even where mathlib's total
complex operations have a value; it is not silently enlarged in this module.
-/
namespace ProofConstruction.PowerLaws
open RHSerialization.Native
open ProofConstruction.Arithmetic
noncomputable section

def repeatSpin (a : Expr) : Nat → Expr
  | 0 => unit
  | n + 1 => .spin (repeatSpin a n) a

theorem repeatSpin_value (a : Expr) (z : ℂ) :
    ∀ n : Nat, (repeatSpin a n).eval z = (a.eval z) ^ n
  | 0 => by simp [repeatSpin, unit_value]
  | n + 1 => by
    simp only [repeatSpin, Expr.eval, repeatSpin_value a z n, pow_succ]

theorem repeatSpin_defined (a : Expr) (z : ℂ) (ha : a.Defined z) :
    ∀ n : Nat, (repeatSpin a n).Defined z
  | 0 => trivial
  | n + 1 => ⟨repeatSpin_defined a z ha n, ha⟩

theorem natural_power_repeated (D : ℂ → Prop) (a : Expr) (n : Nat)
    (ha : DefinedOn D a) (hne : NonzeroOn D a) :
    EquivalentOn D (.power a (factoredNatural n)) (repeatSpin a n) := by
  intro z hz
  refine ⟨⟨ha z hz, factoredNatural_defined z n, hne z hz⟩,
    repeatSpin_defined a z (ha z hz) n, ?_⟩
  simp only [Expr.eval, factoredNatural_value, Complex.cpow_natCast, repeatSpin_value]

/-- Root first, natural power second: no reverse-branch inference is used. -/
theorem root_then_power (D : ℂ → Prop) (a : Expr) (n : Nat) (hn : n ≠ 0)
    (ha : DefinedOn D a) (hne : NonzeroOn D a) :
    EquivalentOn D
      (.power (.root (factoredNatural n) a) (factoredNatural n)) a := by
  intro z hz
  have hdegree : (factoredNatural n).eval z ≠ 0 := by
    rw [factoredNatural_value]
    exact_mod_cast hn
  have hroot : (Expr.root (factoredNatural n) a).Defined z :=
    ⟨factoredNatural_defined z n, ha z hz, hdegree, hne z hz⟩
  have hroot_ne : (Expr.root (factoredNatural n) a).eval z ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (hne z hz))
  refine ⟨⟨hroot, factoredNatural_defined z n, hroot_ne⟩, ha z hz, ?_⟩
  simp only [Expr.eval, factoredNatural_value, Complex.cpow_natCast]
  exact Complex.cpow_nat_inv_pow _ hn

/-- The exact argument sector required to reverse a natural power by the
principal natural root. The endpoint convention agrees with mathlib's log. -/
def RootSectorOn (D : ℂ → Prop) (a : Expr) (n : Nat) : Prop :=
  ∀ z, D z → -(Real.pi / (n : ℝ)) < (a.eval z).arg ∧
    (a.eval z).arg ≤ Real.pi / (n : ℝ)

theorem power_then_root_on_sector (D : ℂ → Prop) (a : Expr) (n : Nat) (hn : n ≠ 0)
    (ha : DefinedOn D a) (hne : NonzeroOn D a) (hsector : RootSectorOn D a n) :
    EquivalentOn D
      (.root (factoredNatural n) (.power a (factoredNatural n))) a := by
  intro z hz
  have hdegree : (factoredNatural n).eval z ≠ 0 := by
    rw [factoredNatural_value]
    exact_mod_cast hn
  have hpower : (Expr.power a (factoredNatural n)).Defined z :=
    ⟨ha z hz, factoredNatural_defined z n, hne z hz⟩
  have hpower_ne : (Expr.power a (factoredNatural n)).eval z ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (hne z hz))
  refine ⟨⟨factoredNatural_defined z n, hpower, hdegree, hpower_ne⟩, ha z hz, ?_⟩
  simp only [Expr.eval, factoredNatural_value, Complex.cpow_natCast]
  exact Complex.pow_cpow_nat_inv hn (hsector z hz).1 (hsector z hz).2

def PositiveRealOn (D : ℂ → Prop) (a : Expr) : Prop :=
  ∀ z, D z → ∃ r : ℝ, 0 < r ∧ a.eval z = (r : ℂ)

theorem positiveReal_nonzero {D : ℂ → Prop} {a : Expr} (ha : PositiveRealOn D a) :
    NonzeroOn D a := by
  intro z hz
  obtain ⟨r, hr, he⟩ := ha z hz
  rw [he]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hr)

theorem positiveReal_sector {D : ℂ → Prop} {a : Expr} (ha : PositiveRealOn D a)
    {n : Nat} (hn : n ≠ 0) : RootSectorOn D a n := by
  intro z hz
  obtain ⟨r, hr, he⟩ := ha z hz
  rw [he, Complex.arg_ofReal_of_nonneg hr.le]
  have hp : 0 < Real.pi / (n : ℝ) :=
    div_pos Real.pi_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  exact ⟨neg_lt_zero.mpr hp, hp.le⟩

theorem power_then_root_positive (D : ℂ → Prop) (a : Expr) (n : Nat) (hn : n ≠ 0)
    (ha : DefinedOn D a) (hpos : PositiveRealOn D a) :
    EquivalentOn D
      (.root (factoredNatural n) (.power a (factoredNatural n))) a :=
  power_then_root_on_sector D a n hn ha (positiveReal_nonzero hpos)
    (positiveReal_sector hpos hn)

/-- Existing conservative domain exclusions remain explicit. -/
theorem zero_base_power_undefined (z : ℂ) (e : Expr) :
    ¬ (Expr.power zero e).Defined z := by
  simp [Expr.Defined, zero_value]

theorem zero_operand_root_undefined (z : ℂ) (degree : Expr) :
    ¬ (Expr.root degree zero).Defined z := by
  simp [Expr.Defined, zero_value]

/-- A meaningful branch regression: squaring negative one and taking the
principal square root does not recover negative one. -/
theorem negative_one_reverse_root_rejected (z : ℂ) :
    (Expr.root (factoredNatural 2)
      (.power (.click (-1) unit) (factoredNatural 2))).eval z ≠
        (Expr.click (-1) unit).eval z := by
  norm_num [Expr.eval, factoredNatural_value, unit_value, Complex.cpow_two]

#print axioms natural_power_repeated
#print axioms root_then_power
#print axioms power_then_root_on_sector
#print axioms power_then_root_positive
#print axioms negative_one_reverse_root_rejected
#print axioms zero_base_power_undefined

end
end ProofConstruction.PowerLaws
