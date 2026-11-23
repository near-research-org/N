import ComplexityParser
import ComplexitySearch

/-! Executable SAT verifier and decision reference for the existing word
language. The semantic and witness-length claims are proved. No polynomial
TM2 running time or FTN program interpretation is assumed here. -/
namespace Complexity

/-- A total Boolean checker of a binary input and finite certificate. Invalid
syntax is rejected rather than mapped to a default satisfiable formula. -/
def satVerifier (input : Word × Word) : Bool :=
  match decodeFormula input.1 with
  | none => false
  | some f => f.evalCertificate input.2

/-- Completeness with a linear-size certificate and soundness for every accepted
certificate. This is the semantic part of the existing InNP definition. -/
theorem satVerifier_correct (word : Word) :
    word ∈ SAT ↔ ∃ certificate : Word,
      certificate.length ≤ word.length ∧ satVerifier (word, certificate) = true := by
  constructor
  · rintro ⟨f, hf, hs⟩
    obtain ⟨certificate, hlen, hcheck⟩ := f.satisfiable_iff_bounded_certificate.mp hs
    refine ⟨certificate, by simpa [hf] using hlen, ?_⟩
    simp only [satVerifier, ← hf, decodeFormula_encode]
    exact hcheck
  · rintro ⟨certificate, _, hcheck⟩
    cases hd : decodeFormula word with
    | none => simp [satVerifier, hd] at hcheck
    | some f =>
      refine ⟨f, (decodeFormula_eq_some_iff word f).mp hd,
        assignmentOfCertificate certificate, ?_⟩
      simpa [satVerifier, hd, Formula.evalCertificate] using hcheck

/-- Total reference decision procedure: parse, then exhaust finite assignments.
This does not establish polynomial time or a lower bound. -/
def decideSAT (word : Word) : Bool :=
  match decodeFormula word with
  | none => false
  | some f => f.search

theorem decideSAT_correct (word : Word) : decideSAT word = true ↔ word ∈ SAT := by
  cases hd : decodeFormula word with
  | none =>
    simp only [decideSAT, hd, Bool.false_eq_true, false_iff]
    rintro ⟨f, hf, _⟩
    have : decodeFormula word = some f := (decodeFormula_eq_some_iff word f).mpr hf
    simp [hd] at this
  | some f =>
    simp only [decideSAT, hd, Formula.search_eq_true_iff]
    constructor
    · intro hs
      exact ⟨f, (decodeFormula_eq_some_iff word f).mp hd, hs⟩
    · rintro ⟨g, hg, hs⟩
      have he : f = g := Formula.encode_injective
        (((decodeFormula_eq_some_iff word f).mp hd).trans hg.symm)
      simpa [he] using hs

/-- Prefix encoding has no collision that could make the contradictory formula
enter SAT through another, satisfying formula. -/
theorem contradiction_not_in_SAT :
    (Formula.conj (.var 0) (.neg (.var 0))).encode ∉ SAT := by
  rintro ⟨f, hf, hs⟩
  have he : f = Formula.conj (.var 0) (.neg (.var 0)) := Formula.encode_injective hf
  subst f
  exact contradiction_unsatisfiable hs

theorem satVerifier_accepts_variable :
    satVerifier ((Formula.var 0).encode, [true]) = true := by decide

theorem satVerifier_rejects_empty : satVerifier ([], [true]) = false := by decide

theorem decideSAT_rejects_contradiction :
    decideSAT ((Formula.conj (.var 0) (.neg (.var 0))).encode) = false := by decide

end Complexity

#print axioms Complexity.satVerifier_correct
#print axioms Complexity.decideSAT_correct
#print axioms Complexity.contradiction_not_in_SAT
#print axioms Complexity.satVerifier_accepts_variable
#print axioms Complexity.satVerifier_rejects_empty
#print axioms Complexity.decideSAT_rejects_contradiction
