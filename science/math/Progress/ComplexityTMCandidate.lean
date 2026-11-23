import ComplexityTMProgram

set_option backward.isDefEq.respectTransparency false

/-! The complexity frontier now concerns this particular finite machine, not
an unspecified compiler or assumed cost oracle. -/
namespace Complexity.SatTM

/-- Complete correctness of the concrete program on the original benchmark's
input/output encodings, including the exact cleaned halt configuration. -/
def Correct : Prop := ∀ input : Word × Word,
  Nonempty (Turing.TM2OutputsInTime machine (certificateEncoding.encode input)
    (some (Computability.encodeBool (satVerifier input)))
    (160 * (certificateEncoding.encode input).length + 17))

/-- Once the fixed program's simulation is proved, the original polynomial
machine obligation follows with its actual linear step budget. -/
theorem polytime_of_correct (h : Correct) :
    Polytime certificateEncoding.encode satVerifier := by
  classical
  let compiled : Turing.TM2ComputableInPolyTime certificateEncoding.encode
      Computability.encodeBool satVerifier := {
    tm := machine
    inputAlphabet := Equiv.refl _
    outputAlphabet := Equiv.refl _
    time := 160 * Polynomial.X + 17
    outputsFun := fun input => by
      have actual := Classical.choice (h input)
      simpa only [Equiv.refl, List.map_id_fun, id_eq,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] using actual
  }
  exact ⟨compiled, machine_finite_alphabets⟩

end Complexity.SatTM

#print axioms Complexity.SatTM.polytime_of_correct
