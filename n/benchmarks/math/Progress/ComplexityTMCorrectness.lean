import ComplexityTMValid

set_option backward.isDefEq.respectTransparency false

/-! Unconditional polynomial-time verification of the exact SAT language,
using the constructed finite-alphabet TM2 and proved bounded executions on
both valid and malformed inputs. Cook–Levin hardness and P != NP remain
separate obligations; neither is assumed here. -/
namespace Complexity.SatTM

theorem machine_correct : Correct := by
  rintro ⟨word, certificate⟩
  cases h : decodeFormula word with
  | none => exact correct_when_malformed word certificate h
  | some f => exact correct_when_decoded h certificate

theorem satVerifier_polytime : Polytime certificateEncoding.encode satVerifier :=
  polytime_of_correct machine_correct

/-- The membership half of the actual Cook–Levin target, now proved with a
uniform finite-alphabet machine, actual step bound and linear-size certificates. -/
theorem sat_in_np : InNP SAT := by
  refine ⟨satVerifier, satVerifier_polytime, Polynomial.X, ?_⟩
  intro word
  simpa using satVerifier_correct word

/-- The concrete machine also supplies the earlier bounded-simulation
interface. Its existence is now a construction, not an open assumption. -/
noncomputable def simulation : SatVerifierSimulation where
  tm := machine
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  finiteAlphabet := machine_finite_alphabets
  overhead := 160
  outputsFun input := by
    have actual := Classical.choice (machine_correct input)
    let n := (certificateEncoding.encode input).length
    let c := (satVerifierCount input).2
    have positive : 1 ≤ n + c + 1 := by omega
    have square := Nat.mul_le_mul_left (n + c + 1) positive
    simp only [Nat.mul_one] at square
    have first : 160 * n + 17 ≤ 160 * (n + c + 1) := by omega
    have budget : 160 * n + 17 ≤ 160 * (n + c + 1) ^ 2 := by
      simpa only [pow_two] using first.trans (Nat.mul_le_mul_left 160 square)
    have bounded := widenRun actual budget
    simpa only [n, c, Turing.TM2OutputsInTime, Turing.FinTM2.Cfg, Turing.FinTM2.step, machine, Equiv.refl, List.map_id_fun, id_eq, satVerifierCount_value] using bounded

end Complexity.SatTM

#print axioms Complexity.SatTM.machine_correct
#print axioms Complexity.SatTM.satVerifier_polytime
#print axioms Complexity.SatTM.sat_in_np
#print axioms Complexity.SatTM.simulation
