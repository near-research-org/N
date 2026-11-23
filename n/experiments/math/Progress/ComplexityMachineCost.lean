import ComplexityVerifier

/-!
Counted execution of the actual certificate evaluator. One source step is one
formula-constructor inspection or one certificate-list inspection. Boolean
operations take one constructor step. These counts are NOT TM2 steps: encoding
and simulating this recursive evaluator on finite-alphabet stacks is a separate
obligation. In particular, no unbounded formula or natural number is hidden in
one TM2 symbol or finite-control state.
-/
namespace Complexity

/-- List lookup with its actual number of list inspections, including an empty
list or returned head. Indices are unary in the input formula encoding. -/
def lookupCount : Word → ℕ → Bool × ℕ
  | [], _ => (false, 1)
  | bit :: _, 0 => (bit, 1)
  | _ :: tail, i + 1 =>
      let r := lookupCount tail i
      (r.1, r.2 + 1)

theorem lookupCount_value (word : Word) (i : ℕ) :
    (lookupCount word i).1 = assignmentOfCertificate word i := by
  induction word generalizing i with
  | nil => simp [lookupCount, assignmentOfCertificate]
  | cons bit tail ih =>
      cases i with
      | zero => simp [lookupCount, assignmentOfCertificate]
      | succ i => simpa [lookupCount, assignmentOfCertificate] using ih i

theorem lookupCount_steps (word : Word) (i : ℕ) :
    (lookupCount word i).2 ≤ i + 1 := by
  induction word generalizing i with
  | nil => simp [lookupCount]
  | cons bit tail ih =>
      cases i with
      | zero => simp [lookupCount]
      | succ i => simpa only [lookupCount, Nat.add_le_add_iff_right] using ih i

/-- Counted evaluator, with both children evaluated explicitly. Its Boolean
result agrees with the original checker even without short-circuiting. -/
def Formula.evalCount (f : Formula) (certificate : Word) : Bool × ℕ :=
  match f with
  | .var i =>
      let r := lookupCount certificate i
      (r.1, r.2 + 1)
  | .neg p =>
      let r := p.evalCount certificate
      (!r.1, r.2 + 1)
  | .conj p q =>
      let rp := p.evalCount certificate
      let rq := q.evalCount certificate
      (rp.1 && rq.1, rp.2 + rq.2 + 1)
  | .disj p q =>
      let rp := p.evalCount certificate
      let rq := q.evalCount certificate
      (rp.1 || rq.1, rp.2 + rq.2 + 1)

theorem Formula.evalCount_value (f : Formula) (certificate : Word) :
    (f.evalCount certificate).1 = f.evalCertificate certificate := by
  induction f with
  | var i => simpa [evalCount, evalCertificate, eval] using lookupCount_value certificate i
  | neg p ih => simpa [evalCount, evalCertificate, eval] using congrArg Bool.not ih
  | conj p q ihp ihq => simp_all [evalCount, evalCertificate, eval]
  | disj p q ihp ihq => simp_all [evalCount, evalCertificate, eval]

/-- A linear source-step bound follows from the *actual unary* variable-index
encoding. This is true for every finite certificate, including short ones. -/
theorem Formula.evalCount_steps (f : Formula) (certificate : Word) :
    (f.evalCount certificate).2 ≤ f.encode.length := by
  induction f with
  | var i =>
      have h := lookupCount_steps certificate i
      simp only [evalCount, encode, List.length_append, List.length_cons,
        List.length_nil, List.length_replicate]
      omega
  | neg p ih =>
      simp only [evalCount, encode, List.length_append, List.length_cons,
        List.length_nil]
      omega
  | conj p q ihp ihq =>
      simp only [evalCount, encode, List.length_append, List.length_cons,
        List.length_nil]
      omega
  | disj p q ihp ihq =>
      simp only [evalCount, encode, List.length_append, List.length_cons,
        List.length_nil]
      omega

/-- Once parsing succeeds, the evaluator's count is bounded by the original
word length, not by an unrelated formula encoding or semantic size. -/
theorem decoded_evalCount_steps {word : Word} {f : Formula}
    (h : decodeFormula word = some f) (certificate : Word) :
    (f.evalCount certificate).2 ≤ word.length := by
  rw [← (decodeFormula_eq_some_iff word f).mp h]
  exact f.evalCount_steps certificate

/-- The same bound in the exact tagged-pair input size used by InNP. -/
theorem decoded_evalCount_steps_le_input {word : Word} {f : Formula}
    (h : decodeFormula word = some f) (certificate : Word) :
    (f.evalCount certificate).2 ≤ (certificateEncoding.encode (word, certificate)).length := by
  rw [certificateEncoding_length]
  exact (decoded_evalCount_steps h certificate).trans (Nat.le_add_right _ _)

end Complexity

#print axioms Complexity.lookupCount_value
#print axioms Complexity.lookupCount_steps
#print axioms Complexity.Formula.evalCount_value
#print axioms Complexity.Formula.evalCount_steps
#print axioms Complexity.decoded_evalCount_steps_le_input
