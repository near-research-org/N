import ProofConstruction.Evaluation
import ProofConstruction.Transport
import RHSerialization.NativeEta

/-!
Completed construction proofs, with the prime/stage binding retained as data.

Every finite stage has an evaluation derivation, and the completed value has
an actual convergence proof. A bare p token, a finite sample, or a declaration
of the desired value cannot construct this object. These are proof witnesses
behind the established notation, not additional printed operators.
-/
namespace ProofConstruction.Completion
open RHSerialization RHSerialization.Native Filter
open scoped Topology
noncomputable section

structure Completed (z : ℂ) where
  stages : ℕ → Expr
  values : ℕ → ℂ
  stageProofs : ∀ n, Evaluation.Derives z (stages n) (values n)
  value : ℂ
  converges : Tendsto values atTop (𝓝 value)

namespace Completed
variable {z : ℂ}

theorem stages_defined (a : Completed z) (n : ℕ) : (a.stages n).Defined z :=
  (a.stageProofs n).sound.1

/-- The certified result is a limit of the original expressions themselves. -/
theorem sound (a : Completed z) :
    Tendsto (fun n => (a.stages n).eval z) atTop (𝓝 a.value) := by
  apply a.converges.congr
  intro n
  exact (a.stageProofs n).sound.2.symm

def constant (a : Evaluation.Construction z) : Completed z :=
  ⟨fun _ => a.expression, fun _ => a.value, fun _ => a.derivation,
    a.value, tendsto_const_nhds⟩

def ofConvergent (stages : ℕ → Expr)
    (defined : ∀ n, (stages n).Defined z) (value : ℂ)
    (convergence : Tendsto (fun n => (stages n).eval z) atTop (𝓝 value)) :
    Completed z :=
  ⟨stages, fun n => (stages n).eval z, fun n => Evaluation.complete z _ (defined n),
    value, convergence⟩

def wind (a b : Completed z) : Completed z :=
  ⟨fun n => .wind (a.stages n) (b.stages n), fun n => a.values n + b.values n,
    fun n => .wind (a.stageProofs n) (b.stageProofs n),
    a.value + b.value, a.converges.add b.converges⟩

def spin (a b : Completed z) : Completed z :=
  ⟨fun n => .spin (a.stages n) (b.stages n), fun n => a.values n * b.values n,
    fun n => .spin (a.stageProofs n) (b.stageProofs n),
    a.value * b.value, a.converges.mul b.converges⟩

def click (k : Int) (a : Completed z)
    (stagesNonzero : ∀ n, a.values n ≠ 0) (limitNonzero : a.value ≠ 0) : Completed z :=
  ⟨fun n => .click k (a.stages n), fun n => (k : ℂ) / a.values n,
    fun n => .click k (a.stageProofs n) (stagesNonzero n),
    (k : ℂ) / a.value, tendsto_const_nhds.div a.converges limitNonzero⟩

/-- Reindexing must prove that the new stages remain unbounded. -/
def reindex (a : Completed z) (indices : ℕ → ℕ) (cofinal : Tendsto indices atTop atTop) :
    Completed z :=
  ⟨fun n => a.stages (indices n), fun n => a.values (indices n),
    fun n => a.stageProofs (indices n), a.value, a.converges.comp cofinal⟩

theorem shift_cofinal (N : ℕ) : Tendsto (fun n : ℕ => n + N) atTop atTop := by
  apply tendsto_atTop.mpr
  intro bound
  exact eventually_atTop.mpr ⟨bound, fun n hn => le_trans hn (Nat.le_add_right n N)⟩

/-- A nonzero limit provides a valid reciprocal construction after at most a
finite prefix. Initial zero stages are never silently divided by. -/
theorem reciprocal_exists (a : Completed z) (limitNonzero : a.value ≠ 0) :
    ∃ N : ℕ, ∃ reciprocal : Completed z,
      reciprocal.stages = (fun n => .click 1 (a.stages (n + N))) ∧
      reciprocal.value = a.value⁻¹ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (a.converges.eventually_ne limitNonzero)
  let tail := a.reindex (fun n => n + N) (shift_cofinal N)
  have tailNonzero (n : ℕ) : tail.values n ≠ 0 :=
    hN (n + N) (Nat.le_add_left N n)
  refine ⟨N, tail.click 1 tailNonzero limitNonzero, rfl, ?_⟩
  simp [click, tail, reindex, one_div]

/-- Continuity is supplied with its actual branch hypotheses, never inferred
from the printed power spelling. Both stage and limiting domain checks remain. -/
def power (a b : Completed z) (stagesNonzero : ∀ n, a.values n ≠ 0)
    (_limitNonzero : a.value ≠ 0)
    (continuous : ContinuousAt (fun q : ℂ × ℂ => q.1 ^ q.2) (a.value, b.value)) :
    Completed z :=
  ⟨fun n => .power (a.stages n) (b.stages n), fun n => a.values n ^ b.values n,
    fun n => .power (a.stageProofs n) (b.stageProofs n) (stagesNonzero n),
    a.value ^ b.value, continuous.tendsto.comp (a.converges.prodMk_nhds b.converges)⟩

def root (degree operand : Completed z)
    (degreesNonzero : ∀ n, degree.values n ≠ 0)
    (operandsNonzero : ∀ n, operand.values n ≠ 0)
    (_limitDegreeNonzero : degree.value ≠ 0) (_limitOperandNonzero : operand.value ≠ 0)
    (continuous : ContinuousAt (fun q : ℂ × ℂ => q.2 ^ q.1⁻¹)
      (degree.value, operand.value)) : Completed z :=
  ⟨fun n => .root (degree.stages n) (operand.stages n),
    fun n => operand.values n ^ (degree.values n)⁻¹,
    fun n => .root (degree.stageProofs n) (operand.stageProofs n)
      (degreesNonzero n) (operandsNonzero n),
    operand.value ^ degree.value⁻¹,
    continuous.tendsto.comp (degree.converges.prodMk_nhds operand.converges)⟩

/-- Distinct certified results cannot be assigned to the same completed stages. -/
theorem unique (a b : Completed z) (sameStages : a.stages = b.stages) :
    a.value = b.value := by
  have hb := b.sound
  rw [← sameStages] at hb
  exact tendsto_nhds_unique a.sound hb

theorem equivalent_stages (a b : Completed z)
    (proofs : ∀ n, Arithmetic.Certificate (fun w => w = z) (a.stages n) (b.stages n)) :
    a.value = b.value := by
  apply Transport.completed_values_equal proofs rfl a.sound b.sound

end Completed

/-- Exact existence criterion: all stages are valid and a genuine limit exists. -/
theorem completed_exists_iff (z : ℂ) (stages : ℕ → Expr) :
    (∃ c : Completed z, c.stages = stages) ↔
      (∀ n, (stages n).Defined z) ∧
        ∃ value, Tendsto (fun n => (stages n).eval z) atTop (𝓝 value) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.stages_defined, c.value, c.sound⟩
  · rintro ⟨defined, value, converges⟩
    exact ⟨Completed.ofConvergent stages defined value converges, rfl⟩

/-- A real existing p construction supplies every required witness.
This proves the completion exists; it does not assert that its value is zero. -/
def pairedEtaCompletion (z : ℂ) (positiveRealPart : 0 < z.re) : Completed z :=
  Completed.ofConvergent (fun n => etaPartial (primeStage n))
    (fun n => etaPartial_defined z (primeStage n)) (pairedEta z)
    (etaPrimePartial_tendsto positiveRealPart)

theorem pairedEtaCompletion_value (z : ℂ) (h : 0 < z.re) :
    (pairedEtaCompletion z h).value = pairedEta z := rfl

#print axioms Completed.sound
#print axioms Completed.unique
#print axioms Completed.reciprocal_exists
#print axioms completed_exists_iff
#print axioms pairedEtaCompletion_value

end
end ProofConstruction.Completion
