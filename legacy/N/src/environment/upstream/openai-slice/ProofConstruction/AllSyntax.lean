import ProofConstruction.ZeroBoundary
import ProofConstruction.PhaseLaws
import Mathlib.Analysis.SpecificLimits.Basic

/-!
One internal construction language for arithmetic, phase, and completion.

These constructors are proof data, not additional printed native glyphs.
`Meaning` is a structural interpretation using the standard complex operations.
`Derives` is an independently generated proof relation with one rule per valid
construction. There is no rule accepting an arbitrary equality as a proof.

The completeness theorem is relative to this explicit interpretation and its
domains. It does not derive all of mathematics from the bare prime monoid, and
it does not assert that every raw term is valid. Completion retains the whole
stage family and requires both proofs of every stage and actual convergence.

Zero-base power and root domains are exactly the separately justified continuous
extension in ZeroBoundary. Undefined children cannot be hidden by a parent.
-/
namespace ProofConstruction.AllSyntax
open RHSerialization.Native
open Filter
open scoped Topology
noncomputable section

abbrev PowerDomain := ZeroBoundary.PowerDomain
abbrev RootDomain := ZeroBoundary.RootDomain

inductive Term where
  | input : Term
  | ring : RingLabel → Term
  | click : Int → Term → Term
  | wind : Term → Term → Term
  | spin : Term → Term → Term
  | root : Term → Term → Term
  | power : Term → Term → Term
  | phase : RingClick → Term
  | completion : (Nat → Term) → Term

/-- Structural mathematical meaning, independent of the proof constructors. -/
def Meaning (z : ℂ) : Term → ℂ → Prop
  | .input, value => value = z
  | .ring r, value => value = (r.val : ℂ)
  | .click k operand, value =>
      ∃ v, Meaning z operand v ∧ v ≠ 0 ∧ value = (k : ℂ) / v
  | .wind a b, value =>
      ∃ u v, Meaning z a u ∧ Meaning z b v ∧ value = u + v
  | .spin a b, value =>
      ∃ u v, Meaning z a u ∧ Meaning z b v ∧ value = u * v
  | .root degree operand, value =>
      ∃ d v, Meaning z degree d ∧ Meaning z operand v ∧ RootDomain d v ∧ value = v ^ d⁻¹
  | .power base exponent, value =>
      ∃ b e, Meaning z base b ∧ Meaning z exponent e ∧ PowerDomain b e ∧ value = b ^ e
  | .phase c, value => 0 < c.denominator ∧ value = c.phase
  | .completion stages, value =>
      ∃ values : Nat → ℂ, (∀ n, Meaning z (stages n) (values n)) ∧
        Tendsto values atTop (𝓝 value)

/-- Generative proof rules for exactly the valid construction steps. -/
inductive Derives (z : ℂ) : Term → ℂ → Prop where
  | input : Derives z .input z
  | ring (r : RingLabel) : Derives z (.ring r) (r.val : ℂ)
  | click (k : Int) {operand : Term} {value : ℂ} :
      Derives z operand value → value ≠ 0 →
      Derives z (.click k operand) ((k : ℂ) / value)
  | wind {a b : Term} {u v : ℂ} : Derives z a u → Derives z b v →
      Derives z (.wind a b) (u + v)
  | spin {a b : Term} {u v : ℂ} : Derives z a u → Derives z b v →
      Derives z (.spin a b) (u * v)
  | root {degree operand : Term} {d v : ℂ} :
      Derives z degree d → Derives z operand v → RootDomain d v →
      Derives z (.root degree operand) (v ^ d⁻¹)
  | power {base exponent : Term} {b e : ℂ} :
      Derives z base b → Derives z exponent e → PowerDomain b e →
      Derives z (.power base exponent) (b ^ e)
  | phase (c : RingClick) : 0 < c.denominator → Derives z (.phase c) c.phase
  | completion {stages : Nat → Term} {values : Nat → ℂ} {value : ℂ} :
      (∀ n, Derives z (stages n) (values n)) → Tendsto values atTop (𝓝 value) →
      Derives z (.completion stages) value

theorem Derives.sound {z : ℂ} {term : Term} {value : ℂ}
    (proof : Derives z term value) : Meaning z term value := by
  induction proof with
  | input => rfl
  | ring _ => rfl
  | click _ _ hn ih => exact ⟨_, ih, hn, rfl⟩
  | wind _ _ iha ihb => exact ⟨_, _, iha, ihb, rfl⟩
  | spin _ _ iha ihb => exact ⟨_, _, iha, ihb, rfl⟩
  | root _ _ hd ihd iha => exact ⟨_, _, ihd, iha, hd, rfl⟩
  | power _ _ hd ihb ihe => exact ⟨_, _, ihb, ihe, hd, rfl⟩
  | phase _ hd => exact ⟨hd, rfl⟩
  | completion _ hlim ih => exact ⟨_, ih, hlim⟩

theorem complete (z : ℂ) (term : Term) :
    ∀ value, Meaning z term value → Derives z term value := by
  induction term with
  | input => intro value h; cases h; exact .input
  | ring r => intro value h; cases h; exact .ring r
  | click k operand ih =>
    rintro value ⟨v, hv, hn, rfl⟩
    exact .click k (ih v hv) hn
  | wind a b iha ihb =>
    rintro value ⟨u, v, hu, hv, rfl⟩
    exact .wind (iha u hu) (ihb v hv)
  | spin a b iha ihb =>
    rintro value ⟨u, v, hu, hv, rfl⟩
    exact .spin (iha u hu) (ihb v hv)
  | root degree operand ihd iha =>
    rintro value ⟨d, v, hd, hv, hdom, rfl⟩
    exact .root (ihd d hd) (iha v hv) hdom
  | power base exponent ihb ihe =>
    rintro value ⟨b, e, hb, he, hdom, rfl⟩
    exact .power (ihb b hb) (ihe e he) hdom
  | phase c => rintro value ⟨hd, rfl⟩; exact .phase c hd
  | completion stages ih =>
    rintro value ⟨values, hm, hlim⟩
    exact .completion (fun n => ih n (values n) (hm n)) hlim

theorem derives_iff_meaning (z : ℂ) (term : Term) (value : ℂ) :
    Derives z term value ↔ Meaning z term value :=
  ⟨Derives.sound, complete z term value⟩

theorem meaning_unique (z : ℂ) (term : Term) :
    ∀ a b, Meaning z term a → Meaning z term b → a = b := by
  induction term with
  | input => intro a b ha hb; exact ha.trans hb.symm
  | ring r => intro a b ha hb; exact ha.trans hb.symm
  | click k operand ih =>
    rintro a b ⟨u, hu, _, rfl⟩ ⟨v, hv, _, rfl⟩
    rw [ih u v hu hv]
  | wind a b iha ihb =>
    rintro u v ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    rw [iha _ _ ha₁ ha₂, ihb _ _ hb₁ hb₂]
  | spin a b iha ihb =>
    rintro u v ⟨a₁, b₁, ha₁, hb₁, rfl⟩ ⟨a₂, b₂, ha₂, hb₂, rfl⟩
    rw [iha _ _ ha₁ ha₂, ihb _ _ hb₁ hb₂]
  | root degree operand ihd iha =>
    rintro a b ⟨d₁, v₁, hd₁, hv₁, _, rfl⟩ ⟨d₂, v₂, hd₂, hv₂, _, rfl⟩
    rw [ihd _ _ hd₁ hd₂, iha _ _ hv₁ hv₂]
  | power base exponent ihb ihe =>
    rintro a b ⟨b₁, e₁, hb₁, he₁, _, rfl⟩ ⟨b₂, e₂, hb₂, he₂, _, rfl⟩
    rw [ihb _ _ hb₁ hb₂, ihe _ _ he₁ he₂]
  | phase c => intro a b ha hb; exact ha.2.trans hb.2.symm
  | completion stages ih =>
    rintro a b ⟨u, hu, hlimu⟩ ⟨v, hv, hlimv⟩
    have huv : u = v := funext (fun n => ih n _ _ (hu n) (hv n))
    rw [huv] at hlimu
    exact tendsto_nhds_unique hlimu hlimv

theorem Derives.unique {z : ℂ} {term : Term} {a b : ℂ}
    (ha : Derives z term a) (hb : Derives z term b) : a = b :=
  meaning_unique z term a b ha.sound hb.sound

def Valid (z : ℂ) (term : Term) : Prop := ∃ value, Meaning z term value

theorem valid_iff_derivable (z : ℂ) (term : Term) :
    Valid z term ↔ ∃ value, Derives z term value :=
  ⟨fun ⟨v, h⟩ => ⟨v, complete z term v h⟩, fun ⟨v, h⟩ => ⟨v, h.sound⟩⟩

/-- A valid construction carries its result and its generated proof. -/
structure Construction (z : ℂ) where
  term : Term
  value : ℂ
  proof : Derives z term value

namespace Construction

def input (z : ℂ) : Construction z := ⟨.input, z, .input⟩
def ring (z : ℂ) (r : RingLabel) : Construction z := ⟨.ring r, r.val, .ring r⟩

def click {z : ℂ} (k : Int) (a : Construction z) (hne : a.value ≠ 0) : Construction z :=
  ⟨.click k a.term, (k : ℂ) / a.value, .click k a.proof hne⟩

def wind {z : ℂ} (a b : Construction z) : Construction z :=
  ⟨.wind a.term b.term, a.value + b.value, .wind a.proof b.proof⟩

def spin {z : ℂ} (a b : Construction z) : Construction z :=
  ⟨.spin a.term b.term, a.value * b.value, .spin a.proof b.proof⟩

def root {z : ℂ} (degree operand : Construction z)
    (hdom : RootDomain degree.value operand.value) : Construction z :=
  ⟨.root degree.term operand.term, operand.value ^ degree.value⁻¹,
    .root degree.proof operand.proof hdom⟩

def power {z : ℂ} (base exponent : Construction z)
    (hdom : PowerDomain base.value exponent.value) : Construction z :=
  ⟨.power base.term exponent.term, base.value ^ exponent.value,
    .power base.proof exponent.proof hdom⟩

def phase (z : ℂ) (c : RingClick) : Construction z :=
  ⟨.phase c, c.phase, .phase c c.denominator_pos⟩

def completion {z : ℂ} (stages : Nat → Construction z) (value : ℂ)
    (hlim : Tendsto (fun n => (stages n).value) atTop (𝓝 value)) : Construction z :=
  ⟨.completion (fun n => (stages n).term), value,
    .completion (fun n => (stages n).proof) hlim⟩

theorem sound {z : ℂ} (c : Construction z) : Meaning z c.term c.value := c.proof.sound

end Construction

/-- Equality is obtained from two constructed values, not an unchecked equality rule. -/
inductive Equation (z : ℂ) (a b : Term) : Prop where
  | common {value : ℂ} : Derives z a value → Derives z b value → Equation z a b

theorem Equation.sound {z : ℂ} {a b : Term} (h : Equation z a b) :
    ∃ value, Meaning z a value ∧ Meaning z b value := by
  cases h with
  | common ha hb => exact ⟨_, ha.sound, hb.sound⟩

theorem Equation.values_equal {z : ℂ} {a b : Term} {u v : ℂ}
    (h : Equation z a b) (ha : Meaning z a u) (hb : Meaning z b v) : u = v := by
  obtain ⟨w, haw, hbw⟩ := h.sound
  exact (meaning_unique z a u w ha haw).trans (meaning_unique z b w v hbw hb)

theorem Equation.symm {z : ℂ} {a b : Term} (h : Equation z a b) : Equation z b a := by
  cases h with
  | common ha hb => exact .common hb ha

theorem Equation.trans {z : ℂ} {a b c : Term}
    (hab : Equation z a b) (hbc : Equation z b c) : Equation z a c := by
  cases hab with
  | @common u ha hb =>
    cases hbc with
    | @common v hb' hc =>
      have h : u = v := hb.unique hb'
      cases h
      exact .common ha hc

def ofExpr : Expr → Term
  | .input => .input
  | .ring r => .ring r
  | .click k a => .click k (ofExpr a)
  | .wind a b => .wind (ofExpr a) (ofExpr b)
  | .spin a b => .spin (ofExpr a) (ofExpr b)
  | .root d a => .root (ofExpr d) (ofExpr a)
  | .power a e => .power (ofExpr a) (ofExpr e)

/-- The zero-aware arithmetic subsystem embeds without changing its rules. -/
theorem ofExpr_derivation {z : ℂ} {expression : Expr} {value : ℂ}
    (proof : ZeroBoundary.Derives z expression value) :
    Derives z (ofExpr expression) value := by
  induction proof with
  | input => exact .input
  | ring r => exact .ring r
  | click k _ hn ih => exact .click k ih hn
  | wind _ _ iha ihb => exact .wind iha ihb
  | spin _ _ iha ihb => exact .spin iha ihb
  | root _ _ hd ihd iha => exact .root ihd iha hd
  | power _ _ hd ihb ihe => exact .power ihb ihe hd

theorem legacy_derivation {z : ℂ} {expression : Expr} {value : ℂ}
    (proof : Evaluation.Derives z expression value) :
    Derives z (ofExpr expression) value :=
  ofExpr_derivation (ZeroBoundary.legacy_derivation proof)

theorem meaning_ofExpr_derivation (z : ℂ) (expression : Expr) :
    ∀ value, Meaning z (ofExpr expression) value →
      ZeroBoundary.Derives z expression value := by
  induction expression with
  | input => intro value h; cases h; exact .input
  | ring r => intro value h; cases h; exact .ring r
  | click k operand ih =>
    rintro value ⟨v, hv, hn, rfl⟩
    exact .click k (ih v hv) hn
  | wind a b iha ihb =>
    rintro value ⟨u, v, hu, hv, rfl⟩
    exact .wind (iha u hu) (ihb v hv)
  | spin a b iha ihb =>
    rintro value ⟨u, v, hu, hv, rfl⟩
    exact .spin (iha u hu) (ihb v hv)
  | root degree operand ihd iha =>
    rintro value ⟨d, v, hd, hv, hdom, rfl⟩
    exact .root (ihd d hd) (iha v hv) hdom
  | power base exponent ihb ihe =>
    rintro value ⟨b, e, hb, he, hdom, rfl⟩
    exact .power (ihb b hb) (ihe e he) hdom

/-- Embedding neither loses nor adds an arithmetic derivation under the
zero-aware domain. It is not a claim that the older conservative domain is maximal. -/
theorem ofExpr_derivation_iff (z : ℂ) (expression : Expr) (value : ℂ) :
    Derives z (ofExpr expression) value ↔ ZeroBoundary.Derives z expression value :=
  ⟨fun h => meaning_ofExpr_derivation z expression value h.sound, ofExpr_derivation⟩

theorem ofExpr_valid_iff (z : ℂ) (expression : Expr) :
    Valid z (ofExpr expression) ↔ ZeroBoundary.ExtendedDefined z expression := by
  constructor
  · rintro ⟨value, h⟩
    exact (meaning_ofExpr_derivation z expression value h).sound.1
  · intro h
    exact ⟨_, (ofExpr_derivation (ZeroBoundary.complete z expression h)).sound⟩

theorem Equation.ofEvaluation {z : ℂ} {a b : Expr} (h : Evaluation.Equation z a b) :
    Equation z (ofExpr a) (ofExpr b) := by
  cases h with
  | shared value ha hb => exact .common (legacy_derivation ha) (legacy_derivation hb)

/-- The checked domain and mathematical identity are retained at the chosen input. -/
theorem Equation.ofEquivalentOn {D : ℂ → Prop} {a b : Expr}
    (h : Arithmetic.EquivalentOn D a b) (z : ℂ) (hz : D z) :
    Equation z (ofExpr a) (ofExpr b) :=
  Equation.ofEvaluation (Evaluation.Equation.ofEquivalentOn h z hz)

theorem Equation.ofCertificate {D : ℂ → Prop} {a b : Expr}
    (h : Arithmetic.Certificate D a b) (z : ℂ) (hz : D z) :
    Equation z (ofExpr a) (ofExpr b) :=
  Equation.ofEvaluation (Evaluation.Equation.ofCertificate h z hz)

def unit : Term := .ring unitLabel
def zero : Term := .click 0 unit

theorem unit_derives (z : ℂ) : Derives z unit 1 := by
  simpa only [unit, unitLabel, Nat.cast_one] using Derives.ring (z := z) unitLabel

theorem zero_derives (z : ℂ) : Derives z zero 0 := by
  simpa only [zero, Int.cast_zero, zero_div] using
    Derives.click (z := z) 0 (unit_derives z) one_ne_zero

theorem no_division_by_zero (z value : ℂ) (k : Int) :
    ¬ Derives z (.click k zero) value := by
  intro h
  cases h with
  | click _ hd hn => exact hn (hd.unique (zero_derives z))

theorem unit_not_null (z : ℂ) : ¬ Equation z unit zero := by
  intro h
  cases h with
  | common hu hz =>
    have hv := (unit_derives z).unique hu
    have hv' := hz.unique (zero_derives z)
    exact one_ne_zero (hv.trans hv')

def naturalStage (n : Nat) : Term := .click (n : Int) unit

theorem naturalStage_derives (z : ℂ) (n : Nat) :
    Derives z (naturalStage n) (n : ℂ) := by
  simpa only [naturalStage, Int.cast_natCast, div_one] using
    Derives.click (z := z) (n : Int) (unit_derives z) one_ne_zero

/-- The completion rule cannot assign a value to the divergent natural stages. -/
theorem no_divergent_completion (z value : ℂ) :
    ¬ Derives z (.completion naturalStage) value := by
  intro h
  obtain ⟨values, hs, hlim⟩ := h.sound
  have hv : values = fun n : Nat => (n : ℂ) :=
    funext (fun n => meaning_unique z (naturalStage n) _ _ (hs n)
      (naturalStage_derives z n).sound)
  rw [hv] at hlim
  have hreal : Tendsto (fun n : Nat => (n : ℝ)) atTop (𝓝 value.re) := by
    simpa only [Function.comp_def, Complex.natCast_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hlim
  exact not_tendsto_atTop_of_tendsto_nhds hreal tendsto_natCast_atTop_atTop

#print axioms Derives.sound
#print axioms complete
#print axioms meaning_unique
#print axioms valid_iff_derivable
#print axioms Equation.trans
#print axioms Equation.sound
#print axioms Equation.ofCertificate
#print axioms ofExpr_derivation
#print axioms ofExpr_derivation_iff
#print axioms ofExpr_valid_iff
#print axioms no_division_by_zero
#print axioms unit_not_null
#print axioms no_divergent_completion

end
end ProofConstruction.AllSyntax
