import ProofConstruction.Arithmetic

/-!
How a finite folding certificate is used in a theorem.

Logical binders remain Lean binders. No new printed syntax is introduced.
A certificate supplies evidence for its exact pair of scoped expressions on
its declared domain; substitution transports statements about those values.
For completion, equality at EVERY stage transports an existing convergence
proof. It does not infer convergence from a finite collection of examples.
-/
namespace ProofConstruction.Transport
open RHSerialization.Native ProofConstruction.Arithmetic Filter
open scoped Topology
noncomputable section

/-- Any property of the denoted value can be transported across a certified fold. -/
theorem preserves_statement {D : ℂ → Prop} {a b : Expr}
    (certificate : Certificate D a b) (Q : ℂ → Prop) {z : ℂ} (hz : D z) :
    Q (a.eval z) ↔ Q (b.eval z) := by
  rw [(certificate.sound z hz).2.2]

/-- This produces a universal theorem with exactly the stated domain hypotheses. -/
theorem proves_equation {D : ℂ → Prop} {a b : Expr}
    (certificate : Certificate D a b) :
    ∀ z, D z → a.eval z = b.eval z :=
  fun z hz => (certificate.sound z hz).2.2

/-- A conditional zero claim survives folding in either direction. -/
theorem null_iff {D : ℂ → Prop} {a b : Expr}
    (certificate : Certificate D a b) {z : ℂ} (hz : D z) :
    a.eval z = 0 ↔ b.eval z = 0 :=
  preserves_statement certificate (fun v => v = 0) hz

/-- Certified equal stages have the same convergence assertion, at any filter. -/
theorem completion_iff {ι : Type*} {D : ℂ → Prop} {a b : ι → Expr}
    (certificates : ∀ n, Certificate D (a n) (b n))
    {z : ℂ} (hz : D z) (stages : Filter ι) (value : ℂ) :
    Tendsto (fun n => (a n).eval z) stages (𝓝 value) ↔
      Tendsto (fun n => (b n).eval z) stages (𝓝 value) := by
  apply tendsto_congr
  intro n
  exact ((certificates n).sound z hz).2.2

/-- Given actual convergence on both sides, equal stages certify equal limits. -/
theorem completed_values_equal {ι : Type*} {D : ℂ → Prop} {a b : ι → Expr}
    (certificates : ∀ n, Certificate D (a n) (b n))
    {z : ℂ} (hz : D z) {stages : Filter ι} [NeBot stages] {u v : ℂ}
    (ha : Tendsto (fun n => (a n).eval z) stages (𝓝 u))
    (hb : Tendsto (fun n => (b n).eval z) stages (𝓝 v)) : u = v := by
  exact tendsto_nhds_unique ((completion_iff certificates hz stages u).mp ha) hb

end
end ProofConstruction.Transport
