import ProofConstruction.Transport
import RHSerialization.NativeDisplay

/-! Native examples with checked construction certificates and exact text.
Text retains its expression, operation scopes, domain and display role.
-/
namespace ProofConstruction.Examples
open RHSerialization.Native ProofConstruction.Arithmetic
noncomputable section

def everywhere : ℂ → Prop := fun _ => True
def threeLabel : RingLabel := ⟨3, Or.inr (by norm_num)⟩
def twoTimesThree : Expr := .spin (.ring twoLabel) (.ring threeLabel)
def sixClicks : Expr := .click 6 unit

/-- The proof is composed from prime-to-click proofs and integer multiplication. -/
theorem six_certificate (D : ℂ → Prop) : Certificate D twoTimesThree sixClicks := by
  exact .trans (.spinCongr (.ringAsClicks twoLabel) (.ringAsClicks threeLabel))
    (.clicksSpin 2 3)

theorem six_spelling :
    twoTimesThree.displayText "" .operand ++ " ≅ " ++
      sixClicks.displayText "" .action = "τ2τ3 ≅ →6τ1" := rfl

theorem cancellation_certificate (D : ℂ → Prop) : Certificate D cancellingThree zero :=
  cancelThree D

theorem cancellation_spelling :
    cancellingThree.displayText "" .action ++ " ≅ " ++
      zero.displayText "" .action = "→3τ1←3τ1 ≅ ≅" := rfl

/-- A certified base fold can be used under an arbitrary complex exponent.
This is congruence, with the base's nonzero condition discharged explicitly. -/
theorem power_six_certificate (D : ℂ → Prop) :
    Certificate D (.power twoTimesThree .input) (.power sixClicks .input) := by
  apply Certificate.powerCongr (six_certificate D)
    (.refl (a := Expr.input) (fun _ _ => trivial))
  intro z hz
  norm_num [twoTimesThree, Expr.eval, twoLabel, threeLabel]

/-- The same rewrite is usable under the fixed principal-root interpretation. -/
theorem root_six_certificate (D : ℂ → Prop) :
    Certificate D (.root (.ring twoLabel) twoTimesThree)
      (.root (.ring twoLabel) sixClicks) := by
  apply Certificate.rootCongr
    (.refl (a := Expr.ring twoLabel) (fun _ _ => trivial)) (six_certificate D)
  · intro z hz
    norm_num [Expr.eval, twoLabel]
  · intro z hz
    norm_num [twoTimesThree, Expr.eval, twoLabel, threeLabel]

/-- A conditional theorem retains its condition instead of silently cancelling zero. -/
theorem input_reciprocal_certificate :
    Certificate (fun z : ℂ => z ≠ 0) (.spin .input (.click 1 .input)) unit :=
  .reciprocalCancellation .input (fun _ _ => trivial) (fun _ h => h)

def quarterScalar : Expr := .click 1 (.spin (.ring twoLabel) (.ring twoLabel))

theorem same_quarter_text :
    quarterScalar.displayText "" .action = quarterPhaseDisplay.spelling := rfl

/-- Identical printed text is not permission to cross between scalar and phase domains. -/
theorem quarter_domains_distinct (z : ℂ) :
    quarterScalar.eval z ≠ quarterPhaseDisplay.eval := by
  rw [quarterPhase_value]
  intro h
  have hre := congrArg Complex.re h
  norm_num [quarterScalar, Expr.eval, twoLabel] at hre

/-- Multiplicative identity and additive null remain distinct. -/
theorem unit_null_distinct (z : ℂ) : unit.eval z ≠ zero.eval z := by simp

/-- Domains may make a conditional claim vacuous; they cannot be silently discarded. -/
theorem no_global_reciprocal_certificate :
    ¬ Certificate everywhere (.spin .input (.click 1 .input)) unit := by
  intro h
  have hd := (h.sound 0 trivial).1
  exact hd.2.2 rfl

end
end ProofConstruction.Examples
