import ComplexityCertificates

/-! A finite, executable reference search for the exact SAT formulas. This is
not a claim of polynomial time: the number of enumerated assignments is
proved to be exactly 2^variableBound. It supplies a sound reference algorithm
for the later machine-level verifier/reduction work. -/
namespace Complexity

def wordsOfLength : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).map (false :: ·) ++ (wordsOfLength n).map (true :: ·)

theorem mem_wordsOfLength (n : ℕ) (word : Word) :
    word ∈ wordsOfLength n ↔ word.length = n := by
  induction n generalizing word with
  | zero => simp [wordsOfLength]
  | succ n ih =>
      cases word with
      | nil => simp [wordsOfLength]
      | cons bit tail => cases bit <;> simp [wordsOfLength, ih]

theorem wordsOfLength_length (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => simp [wordsOfLength]
  | succ n ih => simp [wordsOfLength, ih, pow_succ, Nat.mul_two]

def Formula.search (f : Formula) : Bool :=
  (wordsOfLength f.variableBound).any f.evalCertificate

/-- Finite enumeration is sound and complete for the original SAT semantics. -/
theorem Formula.search_eq_true_iff (f : Formula) : f.search = true ↔ f.Satisfiable := by
  simp only [search, List.any_eq_true]
  constructor
  · rintro ⟨certificate, _, h⟩
    exact ⟨assignmentOfCertificate certificate, h⟩
  · rintro ⟨a, ha⟩
    refine ⟨f.certificate a, ?_, ?_⟩
    · rw [mem_wordsOfLength, certificate_length]
    · rw [certificate_eval]
      exact ha

/-- The reference search enumerates an exponential number of certificates.
This is an upper-bound algorithm, not a lower bound for SAT or a proof of P ≠ NP. -/
theorem Formula.search_space_bound (f : Formula) :
    (wordsOfLength f.variableBound).length ≤ 2 ^ f.encode.length := by
  rw [wordsOfLength_length]
  exact Nat.pow_le_pow_right (by omega) f.variableBound_le_encoded_length

end Complexity

#print axioms Complexity.mem_wordsOfLength
#print axioms Complexity.wordsOfLength_length
#print axioms Complexity.Formula.search_eq_true_iff
#print axioms Complexity.Formula.search_space_bound
