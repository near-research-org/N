import RHSerialization.NativeDisplay
import RHSerialization.FinalCandidate

/-!
Final contextual serialization of the compact paired-eta construction.

The finite display and its denotation come from the same retained expression.
Composite bases are prime-ring products, the first positive term is the unit,
negative terms are signed reciprocal actions, and no terminal zero is printed
at a nonempty stage. The whole input spelling is supplied by its context.
This file does not claim a context-free or uniquely parsed glyph string.
-/
namespace RHSerialization.Native
noncomputable section
open Filter
open scoped Topology

theorem compactSpin_displayAdmissible (xs : List Expr)
    (hx : ∀ x ∈ xs, x.DisplayAdmissible) : (compactSpin xs).DisplayAdmissible := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact hx a (by simp)
    | cons b xs => exact ⟨hx a (by simp), ih (fun x h => hx x (by simp [h]))⟩

theorem factoredNatural_displayAdmissible (n : ℕ) : (factoredNatural n).DisplayAdmissible := by
  by_cases hn : n = 0
  · simp only [factoredNatural, ite_eq_left hn]
    trivial
  · rw [factoredNatural, ite_eq_right hn]
    apply compactSpin_displayAdmissible
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    trivial

theorem signedReciprocalPower_displayAdmissible (k : Int) (n : ℕ) :
    (signedReciprocalPower k n).DisplayAdmissible :=
  ⟨factoredNatural_displayAdmissible n, trivial⟩

theorem candidatePair_displayAdmissible (n : ℕ) : (candidatePair n).DisplayAdmissible := by
  constructor
  · by_cases hn : n = 0
    · simp only [ite_eq_left hn]
      trivial
    · simpa only [candidatePair, ite_eq_right hn] using
        signedReciprocalPower_displayAdmissible 1 (2*n+1)
  · exact signedReciprocalPower_displayAdmissible (-1) (2*n+2)

theorem compactWind_displayAdmissible (xs : List Expr)
    (hx : ∀ x ∈ xs, x.DisplayAdmissible) : (compactWind xs).DisplayAdmissible := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact hx a (by simp)
    | cons b xs => exact ⟨hx a (by simp), ih (fun x h => hx x (by simp [h]))⟩

theorem candidatePartial_displayAdmissible (p : ℕ) : (candidatePartial p).DisplayAdmissible := by
  apply compactWind_displayAdmissible
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact candidatePair_displayAdmissible n

theorem compactWind_defined (z : ℂ) (xs : List Expr)
    (hx : ∀ x ∈ xs, x.Defined z) : (compactWind xs).Defined z := by
  induction xs with
  | nil => simp [compactWind, zero, unit, unitLabel, Expr.Defined, Expr.eval]
  | cons a xs ih =>
    cases xs with
    | nil => exact hx a (by simp)
    | cons b xs => exact ⟨hx a (by simp), ih (fun x h => hx x (by simp [h]))⟩

theorem candidatePartial_defined (z : ℂ) (p : ℕ) : (candidatePartial p).Defined z := by
  apply compactWind_defined
  intro x hx
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
  exact candidatePair_defined z n

def displayedCandidate (inputText : String) (p : ℕ) : EncodedExpr :=
  encode inputText (candidatePartial p) (candidatePartial_displayAdmissible p)

theorem displayedCandidate_value (inputText : String) (p : ℕ) (z : ℂ) :
    (displayedCandidate inputText p).eval z = (etaPartial p).eval z :=
  candidatePartial_value z p

theorem displayedCandidate_defined (inputText : String) (p : ℕ) (z : ℂ) :
    (displayedCandidate inputText p).expression.Defined z :=
  candidatePartial_defined z p

theorem displayedCandidate_prime_tendsto (inputText : String) {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun k : ℕ => (displayedCandidate inputText (primeStage k)).eval z)
      atTop (𝓝 (pairedEta z)) := by
  simp only [displayedCandidate_value]
  exact etaPrimePartial_tendsto hz

def DisplayedCandidateRiemannHypothesis (inputSpelling : ℂ → String) : Prop :=
  ∀ z : ℂ, ((displayedZero (inputSpelling z)).eval z).re < z.re →
    z.re < ((displayedUnit (inputSpelling z)).eval z).re →
    Tendsto (fun k : ℕ => (displayedCandidate (inputSpelling z) (primeStage k)).eval z)
      atTop (𝓝 ((displayedZero (inputSpelling z)).eval z)) →
    z.re = ((displayedHalf (inputSpelling z)).eval z).re

theorem displayedCandidateRiemannHypothesis_iff (inputSpelling : ℂ → String) :
    DisplayedCandidateRiemannHypothesis inputSpelling ↔ RiemannHypothesis :=
  candidateRiemannHypothesis_iff

/-- A concrete input example: one fractional half and one quarter-turn phase.
The general theorem above does not substitute this example for arbitrary z. -/
def sampleInputText : String := half.displayText "" .action ++ quarterPhaseDisplay.spelling
def sampleInputValue : ℂ := half.eval 0 + quarterPhaseDisplay.eval

theorem sampleInputText_exact : sampleInputText = "→1τ2→1τ2τ2" := rfl
theorem sampleInputValue_exact : sampleInputValue = 1/2 + Complex.I := by
  simp [sampleInputValue, half_value, quarterPhase_value]

def sampleStageTwo : EncodedExpr := displayedCandidate sampleInputText 2

private theorem factoredNatural_prime (p : ℕ) (hp : p.Prime) :
    factoredNatural p = .ring ⟨p, Or.inr hp⟩ := by
  have hf := Nat.primeFactorsList_prime hp
  have hlen : (primeFactorRings p).length = 1 := by
    simp only [primeFactorRings, List.length_map, List.length_attach, hf]
    rfl
  have hall : ∀ x ∈ primeFactorRings p, x = .ring ⟨p, Or.inr hp⟩ := by
    intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    apply congrArg Expr.ring
    apply Subtype.ext
    have hq := q.property
    simpa [hf] using hq
  have hr := List.eq_replicate_length.mpr hall
  rw [hlen] at hr
  simp [factoredNatural, hp.ne_zero, hr, compactSpin]

theorem sampleStageTwo_spelling : sampleStageTwo.spelling =
    "→τ1←1→1τ2→1τ2τ2τ2→1→1τ2→1τ2τ2τ3←1→1τ2→1τ2τ2τ2τ2" := by
  have h2 : factoredNatural 2 = .ring twoLabel :=
    factoredNatural_prime 2 Nat.prime_two
  have h3 := factoredNatural_prime 3 Nat.prime_three
  change (Expr.wind (.wind unit (.click (-1) (.power (factoredNatural 2) .input)))
    (.wind (.click 1 (.power (factoredNatural 3) .input))
      (.click (-1) (.power (factoredNatural 4) .input)))).displayText sampleInputText .action = _
  rw [h2, h3, factoredNatural_four]
  rfl

theorem sampleStageTwo_value : sampleStageTwo.eval sampleInputValue =
    (etaPartial 2).eval (1/2 + Complex.I) := by
  rw [sampleInputValue_exact]
  exact displayedCandidate_value sampleInputText 2 _

#eval sampleStageTwo.spelling
#print axioms displayedCandidate_value
#print axioms displayedCandidate_defined
#print axioms displayedCandidate_prime_tendsto
#print axioms displayedCandidateRiemannHypothesis_iff
#print axioms sampleStageTwo_spelling

end
end RHSerialization.Native
