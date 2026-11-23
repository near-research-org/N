import ComplexityMachineVerifierCost

/-!
Exact remaining bounded-simulation interface. A witness is an actual finite
machine plus proofs of bounded executions of the counted checker on EVERY
encoded input, with the required output-only halt configuration. It is not a
cost oracle. No witness is supplied or assumed as an axiom.
-/
namespace Complexity

/-- A concrete finite-stack simulation of the counted source algorithm. The
quadratic representation allowance must be proved from actual TM2 executions;
it cannot be inferred solely from the source-level linear recurrence. -/
structure SatVerifierSimulation extends Turing.TM2ComputableAux (Bool ⊕ Bool) Bool where
  finiteAlphabet : ∀ k, Finite (tm.Γ k)
  overhead : ℕ
  outputsFun : ∀ input : Word × Word,
    Turing.TM2OutputsInTime tm
      ((certificateEncoding.encode input).map inputAlphabet.invFun)
      (some ((Computability.encodeBool (satVerifierCount input).1).map outputAlphabet.invFun))
      (overhead * ((certificateEncoding.encode input).length + (satVerifierCount input).2 + 1) ^ 2)

/-- The checked source count supplies an actual polynomial budget once the
finite-stack simulation has been constructed and verified. -/
noncomputable def SatVerifierSimulation.toPolytime (s : SatVerifierSimulation) :
    Turing.TM2ComputableInPolyTime certificateEncoding.encode Computability.encodeBool satVerifier where
  toTM2ComputableAux := s.toTM2ComputableAux
  time := Polynomial.C s.overhead * (4 * Polynomial.X + 3) ^ 2
  outputsFun input := by
    have h := s.outputsFun input
    rw [satVerifierCount_value] at h
    refine { h with steps_le_m := h.steps_le_m.trans ?_ }
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_ofNat, Polynomial.eval_X]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have hb := satVerifierCount_steps_le_input input
    omega

theorem satVerifier_polytime_of_simulation (h : Nonempty SatVerifierSimulation) :
    Polytime certificateEncoding.encode satVerifier := by
  obtain ⟨s⟩ := h
  exact ⟨s.toPolytime, s.finiteAlphabet⟩

end Complexity

#print axioms Complexity.SatVerifierSimulation.toPolytime
#print axioms Complexity.satVerifier_polytime_of_simulation
