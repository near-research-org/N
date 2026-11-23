import ComplexityMachineCost
import ComplexityMachineParserCost

/-!
The complete SAT verifier with source-level counters: computing the input
length, recursive parsing, certificate-list lookups, formula evaluation and a
final branch. The source count is linear even on malformed inputs. It remains
a source operational count, not a TM2 step count or a compilation theorem.
-/
namespace Complexity

def satVerifierCount (input : Word × Word) : Bool × ℕ :=
  let parsed := ParserCost.formula input.1.length input.1
  match parsed.1 with
  | some (f, []) =>
      let checked := f.evalCount input.2
      (checked.1, input.1.length + parsed.2 + checked.2 + 1)
  | _ => (false, input.1.length + parsed.2 + 1)

/-- Instrumentation preserves the actual previously verified checker. -/
theorem satVerifierCount_value (input : Word × Word) :
    (satVerifierCount input).1 = satVerifier input := by
  simp only [satVerifierCount, satVerifier, decodeFormula,
    ← ParserCost.formula_erasure]
  split <;> simp_all [Formula.evalCount_value]

/-- Linear source work for all inputs and certificates, valid or malformed. -/
theorem satVerifierCount_steps (input : Word × Word) :
    (satVerifierCount input).2 ≤ 3 * input.1.length + 2 := by
  have hpbound := ParserCost.formula_calls_le input.1.length input.1
  cases hp : (ParserCost.formula input.1.length input.1).1 with
  | none => simp only [satVerifierCount, hp]; omega
  | some parsed =>
      rcases parsed with ⟨f, rest⟩
      cases rest with
      | nil =>
          have hd : decodeFormula input.1 = some f := by
            simp [decodeFormula, ← ParserCost.formula_erasure, hp]
          have he := decoded_evalCount_steps hd input.2
          simp only [satVerifierCount, hp]
          omega
      | cons bit tail => simp only [satVerifierCount, hp]; omega

/-- Bound in the exact input size of the benchmark's tagged pair encoding. -/
theorem satVerifierCount_steps_le_input (input : Word × Word) :
    (satVerifierCount input).2 ≤ 3 * (certificateEncoding.encode input).length + 2 := by
  have h := satVerifierCount_steps input
  rcases input with ⟨word, certificate⟩
  rw [certificateEncoding_length]
  dsimp only at h
  omega

end Complexity

#print axioms Complexity.satVerifierCount_value
#print axioms Complexity.satVerifierCount_steps
#print axioms Complexity.satVerifierCount_steps_le_input
