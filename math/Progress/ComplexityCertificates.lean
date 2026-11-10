import SAT

/-!
Finite SAT certificates for the existing explicit binary prefix encoding.
These results discharge the witness-size and semantic parts of SAT membership
in NP. They do not assume or claim a polynomial-time TM2 implementation.
-/
namespace Complexity

/-- One more than the greatest variable index occurring in the formula. -/
def Formula.variableBound : Formula → ℕ
  | .var i => i + 1
  | .neg p => p.variableBound
  | .conj p q => max p.variableBound q.variableBound
  | .disj p q => max p.variableBound q.variableBound

/-- Unary variable indices make the finite assignment no longer than the input. -/
theorem Formula.variableBound_le_encoded_length (f : Formula) :
    f.variableBound ≤ f.encode.length := by
  induction f with
  | var i => simp [variableBound, encode]
  | neg p ih => simp only [variableBound, encode, List.length_append, List.length_cons,
      List.length_nil]; omega
  | conj p q ihp ihq => simp only [variableBound, encode, List.length_append,
      List.length_cons, List.length_nil]; omega
  | disj p q ihp ihq => simp only [variableBound, encode, List.length_append,
      List.length_cons, List.length_nil]; omega

/-- Evaluation only uses the finitely many indexed variables in the syntax. -/
theorem Formula.eval_eq_of_agree (f : Formula) (a b : ℕ → Bool)
    (h : ∀ i, i < f.variableBound → a i = b i) : f.eval a = f.eval b := by
  induction f with
  | var i => exact h i (Nat.lt_succ_self i)
  | neg p ih => exact congrArg Bool.not (ih h)
  | conj p q ihp ihq =>
      have hp : p.eval a = p.eval b := ihp (fun i hi => h i (lt_of_lt_of_le hi (Nat.le_max_left _ _)))
      have hq : q.eval a = q.eval b := ihq (fun i hi => h i (lt_of_lt_of_le hi (Nat.le_max_right _ _)))
      simp only [Formula.eval, hp, hq]
  | disj p q ihp ihq =>
      have hp : p.eval a = p.eval b := ihp (fun i hi => h i (lt_of_lt_of_le hi (Nat.le_max_left _ _)))
      have hq : q.eval a = q.eval b := ihq (fun i hi => h i (lt_of_lt_of_le hi (Nat.le_max_right _ _)))
      simp only [Formula.eval, hp, hq]

/-- A missing certificate bit denotes false; valid certificates need only cover
variables which occur in the formula. -/
def assignmentOfCertificate (certificate : Word) (i : ℕ) : Bool :=
  certificate[i]?.getD false

def Formula.evalCertificate (f : Formula) (certificate : Word) : Bool :=
  f.eval (assignmentOfCertificate certificate)

/-- Restrict a possibly infinite Boolean assignment to the formula's variables. -/
def Formula.certificate (f : Formula) (a : ℕ → Bool) : Word :=
  List.ofFn (fun i : Fin f.variableBound => a i)

theorem Formula.certificate_length (f : Formula) (a : ℕ → Bool) :
    (f.certificate a).length = f.variableBound := by
  simp [certificate]

theorem Formula.certificate_eval (f : Formula) (a : ℕ → Bool) :
    f.evalCertificate (f.certificate a) = f.eval a := by
  apply eval_eq_of_agree
  intro i hi
  simp [assignmentOfCertificate, certificate, hi]

/-- Every satisfying assignment has a finite certificate bounded linearly by the
actual binary input length, and every accepted finite certificate is sound. -/
theorem Formula.satisfiable_iff_bounded_certificate (f : Formula) :
    f.Satisfiable ↔ ∃ certificate : Word,
      certificate.length ≤ f.encode.length ∧ f.evalCertificate certificate = true := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨f.certificate a, ?_, ?_⟩
    · rw [certificate_length]
      exact variableBound_le_encoded_length f
    · rw [certificate_eval]
      exact ha
  · rintro ⟨certificate, _, h⟩
    exact ⟨assignmentOfCertificate certificate, h⟩

/-- Finite certificates for the exact SAT language already used by Cook–Levin.
The remaining step is a uniform step-counted implementation of the parser and
checker, followed by the bounded-machine tableau reduction for NP hardness. -/
theorem sat_iff_bounded_certificate (word : Word) :
    word ∈ SAT ↔ ∃ f : Formula, ∃ certificate : Word,
      f.encode = word ∧ certificate.length ≤ word.length ∧
        f.evalCertificate certificate = true := by
  constructor
  · rintro ⟨f, hf, hs⟩
    obtain ⟨certificate, hlen, hcheck⟩ := f.satisfiable_iff_bounded_certificate.mp hs
    exact ⟨f, certificate, hf, by simpa [hf] using hlen, hcheck⟩
  · rintro ⟨f, certificate, hf, hlen, hcheck⟩
    refine ⟨f, hf, f.satisfiable_iff_bounded_certificate.mpr ?_⟩
    exact ⟨certificate, by simpa [hf] using hlen, hcheck⟩

end Complexity

#print axioms Complexity.Formula.variableBound_le_encoded_length
#print axioms Complexity.Formula.eval_eq_of_agree
#print axioms Complexity.Formula.certificate_eval
#print axioms Complexity.Formula.satisfiable_iff_bounded_certificate
#print axioms Complexity.sat_iff_bounded_certificate
