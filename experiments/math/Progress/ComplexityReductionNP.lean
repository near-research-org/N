import ComplexityReductionTableau

/-! The original NP verifier witness gives polynomially bounded accepting
computation tableaux. This changes neither the verifier nor its finite
alphabets; a uniform horizon accommodates every allowed certificate. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction

/-- Natural-coefficient polynomial time bounds are monotone in input size. -/
theorem natPolynomial_eval_mono (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      intro a b hab
      simpa only [Polynomial.eval_add] using Nat.add_le_add (hp hab) (hq hab)
  | monomial n a =>
      intro x y hxy
      simpa only [Polynomial.eval_monomial] using
        Nat.mul_le_mul_left a (Nat.pow_le_pow_left hxy n)

/-- Increasing the advertised bound preserves the actual run and its steps. -/
def outputsInTime_mono (tm : Turing.FinTM2) {input output} {s t : ℕ}
    (run : Turing.TM2OutputsInTime tm input output s) (hst : s ≤ t) :
    Turing.TM2OutputsInTime tm input output t :=
  { toEvalsTo := run.toEvalsTo, steps_le_m := run.steps_le_m.trans hst }

/-- Halting configurations faithfully retain their output stack. -/
theorem haltList_injective (tm : Turing.FinTM2) : Function.Injective (Turing.haltList tm) := by
  intro a b h
  have hs := congrArg (fun c : tm.Cfg => c.stk tm.k₁) h
  simpa [Turing.haltList] using hs

/-- Two fixed-horizon tableaux with the same machine and input cannot disagree
on the output, because every row follows the actual deterministic step. -/
theorem Tableau.output_unique {tm : Turing.FinTM2} {input output₁ output₂ time}
    (a : Tableau tm input output₁ time) (b : Tableau tm input output₂ time) :
    output₁ = output₂ := by
  apply haltList_injective tm
  calc
    Turing.haltList tm output₁ = a.row (Fin.last time) := a.terminal.symm
    _ = (paddedStep tm)^[time] (Turing.initList tm input) := a.row_eq_iterate time le_rfl
    _ = b.row (Fin.last time) := (b.row_eq_iterate time le_rfl).symm
    _ = Turing.haltList tm output₂ := b.terminal

abbrev VerifierMachine (verify : Word × Word → Bool) :=
  Turing.TM2ComputableInPolyTime certificateEncoding.encode Computability.encodeBool verify

/-- Input translated by the exact alphabet equivalence in the NP witness. -/
def verifierInput {verify} (machine : VerifierMachine verify) (x certificate : Word) :=
  List.map machine.inputAlphabet.invFun (certificateEncoding.encode (x, certificate))

/-- Boolean output translated by the original machine's alphabet equivalence. -/
def verifierOutput {verify} (machine : VerifierMachine verify) (b : Bool) :=
  List.map machine.outputAlphabet.invFun (Computability.encodeBool b)

/-- This one polynomial horizon works for all certificates allowed at size n. -/
noncomputable def verifierTimePolynomial {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) : Polynomial ℕ :=
  machine.time.comp (Polynomial.X + bound)

theorem verifierTimePolynomial_eval {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (n : ℕ) :
    (verifierTimePolynomial machine bound).eval n = machine.time.eval (n + bound.eval n) := by
  simp [verifierTimePolynomial]

/-- A real accepting tableau for the exact NP verifier and tagged input. -/
abbrev VerifierTableau {verify} (machine : VerifierMachine verify) (bound : Polynomial ℕ)
    (x certificate : Word) :=
  Tableau machine.tm (verifierInput machine x certificate) (verifierOutput machine true)
    (machine.time.eval (x.length + bound.eval x.length))

/-- The original total verifier produces its actual Boolean output within the
common horizon. The bound follows from polynomial monotonicity, not an oracle. -/
def verifierOutputsInTime {verify} (machine : VerifierMachine verify) (bound : Polynomial ℕ)
    (x certificate : Word) (hsize : certificate.length ≤ bound.eval x.length) :
    Turing.TM2OutputsInTime machine.tm (verifierInput machine x certificate)
      (some (verifierOutput machine (verify (x, certificate))))
      (machine.time.eval (x.length + bound.eval x.length)) := by
  refine outputsInTime_mono machine.tm (machine.outputsFun (x, certificate)) ?_
  apply natPolynomial_eval_mono
  rw [certificateEncoding_length]
  exact Nat.add_le_add_left hsize _

/-- Both directions are verified: an accepting computation supplies a tableau,
and a tableau cannot spuriously accept an input rejected by the verifier. -/
theorem verifier_accepts_iff_tableau {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (x certificate : Word)
    (hsize : certificate.length ≤ bound.eval x.length) :
    verify (x, certificate) = true ↔ Nonempty (VerifierTableau machine bound x certificate) := by
  have run := verifierOutputsInTime machine bound x certificate hsize
  obtain ⟨actual⟩ := (tableau_iff_outputs machine.tm _ _ _).2 ⟨run⟩
  constructor
  · intro accepted
    simpa only [accepted] using (show Nonempty (Tableau machine.tm
      (verifierInput machine x certificate) (verifierOutput machine (verify (x, certificate)))
      (machine.time.eval (x.length + bound.eval x.length))) from ⟨actual⟩)
  · rintro ⟨accepting⟩
    have houtputs := actual.output_unique accepting
    have hsymbol : machine.outputAlphabet.invFun (verify (x, certificate)) =
        machine.outputAlphabet.invFun true := by
      simpa [verifierOutput, Computability.encodeBool] using houtputs
    exact machine.outputAlphabet.symm.injective hsymbol

/-- A single polynomial stack allocation, independent of the chosen
certificate, suffices for every row of its accepting tableau. -/
noncomputable def verifierHeightPolynomial {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X + bound + verifierTimePolynomial machine bound *
    Polynomial.C (machinePushes machine.tm)

theorem verifierHeightPolynomial_eval {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (n : ℕ) :
    (verifierHeightPolynomial machine bound).eval n =
      n + bound.eval n + machine.time.eval (n + bound.eval n) * machinePushes machine.tm := by
  simp [verifierHeightPolynomial, verifierTimePolynomial_eval]

/-- Both the time horizon and stack-cell allocation now depend only on the
original input length and fixed verifier, as required by a uniform reduction. -/
theorem VerifierTableau.height_bound {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (x certificate : Word)
    (hsize : certificate.length ≤ bound.eval x.length)
    (tableau : VerifierTableau machine bound x certificate)
    (i : Fin (machine.time.eval (x.length + bound.eval x.length) + 1)) (k : machine.tm.K) :
    ((tableau.row i).stk k).length ≤ (verifierHeightPolynomial machine bound).eval x.length := by
  rw [verifierHeightPolynomial_eval]
  have h := tableau.height i k
  have hi : (verifierInput machine x certificate).length ≤ x.length + bound.eval x.length := by
    simp only [verifierInput, List.length_map, certificateEncoding_length]
    exact Nat.add_le_add_left hsize _
  exact h.trans (Nat.add_le_add_right hi _)

/-- Arbitrary languages in the original NP definition have exactly the
accepting tableaux of their original finite-alphabet verifier. No uniform
SAT compiler is assumed or supplied by this intermediate theorem. -/
theorem inNP_has_tableaux (L : Language) (hNP : InNP L) :
    ∃ (verify : Word × Word → Bool) (machine : VerifierMachine verify),
      (∀ k, Finite (machine.tm.Γ k)) ∧
      ∃ bound : Polynomial ℕ, ∀ x,
        x ∈ L ↔ ∃ certificate : Word,
          certificate.length ≤ bound.eval x.length ∧
          Nonempty (VerifierTableau machine bound x certificate) := by
  obtain ⟨verify, ⟨machine, finite⟩, bound, correct⟩ := hNP
  refine ⟨verify, machine, finite, bound, ?_⟩
  intro x
  rw [correct x]
  constructor
  · rintro ⟨certificate, hsize, accepted⟩
    exact ⟨certificate, hsize, (verifier_accepts_iff_tableau machine bound x certificate hsize).1 accepted⟩
  · rintro ⟨certificate, hsize, tableau⟩
    exact ⟨certificate, hsize, (verifier_accepts_iff_tableau machine bound x certificate hsize).2 tableau⟩

end Complexity.Reduction

#print axioms Complexity.Reduction.natPolynomial_eval_mono
#print axioms Complexity.Reduction.Tableau.output_unique
#print axioms Complexity.Reduction.verifierTimePolynomial_eval
#print axioms Complexity.Reduction.verifier_accepts_iff_tableau
#print axioms Complexity.Reduction.inNP_has_tableaux

#print axioms Complexity.Reduction.verifierHeightPolynomial_eval
#print axioms Complexity.Reduction.VerifierTableau.height_bound
