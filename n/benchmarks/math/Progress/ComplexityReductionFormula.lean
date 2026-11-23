import ComplexityReductionCompleteCore
import ComplexityReductionFormulaInput
import ComplexityParser

/-! A concrete accepting-tableau SAT formula for every original NP verifier.
The certificate is represented by free bits in the legal initial input stack;
no certificate or complete configuration is enumerated. -/
set_option backward.isDefEq.respectTransparency false

namespace Complexity.Reduction
noncomputable section

/-- Fixed polynomial capacity includes every macrostep's intermediate states
and the one-symbol Boolean output. -/
def reductionHeight {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (n : ℕ) : ℕ :=
  n + bound.eval n + (machine.time.eval (n + bound.eval n) + 1) * machinePushes machine.tm + 1

/-- The complete formula: actual transitions, original bounded-certificate
input convention, and the exact cleaned true-output halt configuration. -/
def verifierFormula {verify} (machine : VerifierMachine verify) (bound : Polynomial ℕ)
    (v : Vocabulary machine.tm) (x : Word) : Formula :=
  let T := machine.time.eval (x.length + bound.eval x.length)
  let H := reductionHeight machine bound x.length
  .conj (coreFormula v H T)
    (.conj (initialFormula machine v (coreVars v H T 0) x (bound.eval x.length))
      (fixedConfigFormula v (coreVars v H T T)
        (Turing.haltList machine.tm (verifierOutput machine true))))

private theorem true_halt_height {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (n : ℕ) (k : machine.tm.K) :
    ((Turing.haltList machine.tm (verifierOutput machine true)).stk k).length ≤
      reductionHeight machine bound n := by
  by_cases hk : k = machine.tm.k₁
  · subst k
    simp [Turing.haltList, verifierOutput, Computability.encodeBool, reductionHeight]
  · simp [Turing.haltList, hk]

/-- Both semantic directions hold for the original verifier, original tagged
certificate convention, and original SAT syntax. This theorem supplies the
actual formula construction, not an assumed tableau compiler. -/
theorem verifierFormula_correct {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) (x : Word) :
    (verifierFormula machine bound v x).Satisfiable ↔
      ∃ certificate : Word, certificate.length ≤ bound.eval x.length ∧
        verify (x, certificate) = true := by
  classical
  let T := machine.time.eval (x.length + bound.eval x.length)
  let H := reductionHeight machine bound x.length
  have hcapacity : x.length + bound.eval x.length ≤ H := by
    dsimp [H, reductionHeight]
    omega
  have hout : ∀ k,
      ((Turing.haltList machine.tm (verifierOutput machine true)).stk k).length ≤ H :=
    true_halt_height machine bound x.length
  constructor
  · rintro ⟨a, ha⟩
    change ((coreFormula v H T).eval a &&
      ((initialFormula machine v (coreVars v H T 0) x (bound.eval x.length)).eval a &&
      (fixedConfigFormula v (coreVars v H T T)
        (Turing.haltList machine.tm (verifierOutput machine true))).eval a)) = true at ha
    simp only [Bool.and_eq_true] at ha
    obtain ⟨cfg, henc, hbounded, hnext⟩ := coreFormula_sound v H T a ha.1
    obtain ⟨certificate, hsize, hinit⟩ :=
      (eval_initialFormula machine v _ x _ a (cfg 0) (henc 0) (hbounded 0) hcapacity).mp ha.2.1
    have hhalt := (eval_fixedConfigFormula v _ a (cfg T) _ (henc T) (hbounded T) hout).mp ha.2.2
    let tableau : VerifierTableau machine bound x certificate := {
      row := fun i => cfg i.val
      initial := hinit
      terminal := hhalt
      next := fun i => (hnext i).symm
    }
    exact ⟨certificate, hsize,
      (verifier_accepts_iff_tableau machine bound x certificate hsize).mpr ⟨tableau⟩⟩
  · rintro ⟨certificate, hsize, accepted⟩
    obtain ⟨tableau⟩ := (verifier_accepts_iff_tableau machine bound x certificate hsize).mp accepted
    have hheight : ∀ i : Fin (T + 1), ∀ k,
        ((tableau.row i).stk k).length + machinePushes machine.tm ≤ H := by
      intro i k
      have hh := VerifierTableau.height_bound machine bound x certificate hsize tableau i k
      rw [verifierHeightPolynomial_eval] at hh
      dsimp [H, reductionHeight]
      simp only [Nat.add_mul, one_mul]
      omega
    obtain ⟨a, hcore, henc⟩ := coreFormula_complete v H T tableau.row
      (fun i => (tableau.next i).symm) hheight
    refine ⟨a, ?_⟩
    change ((coreFormula v H T).eval a &&
      ((initialFormula machine v (coreVars v H T 0) x (bound.eval x.length)).eval a &&
      (fixedConfigFormula v (coreVars v H T T)
        (Turing.haltList machine.tm (verifierOutput machine true))).eval a)) = true
    simp only [Bool.and_eq_true]
    refine ⟨hcore, ?_, ?_⟩
    · apply (eval_initialFormula machine v _ x _ a (tableau.row 0)
        (henc 0) (fun k => by have hh := hheight 0 k; omega) hcapacity).mpr
      exact ⟨certificate, hsize, tableau.initial⟩
    · apply (eval_fixedConfigFormula v _ a (tableau.row (Fin.last T)) _
        (henc (Fin.last T))
        (fun k => by have hh := hheight (Fin.last T) k; omega) hout).mpr
      exact tableau.terminal

/-- The formula is serialized using the benchmark's existing prefix encoding. -/
def verifierReduction {verify} (machine : VerifierMachine verify) (bound : Polynomial ℕ)
    (v : Vocabulary machine.tm) (x : Word) : Word :=
  (verifierFormula machine bound v x).encode

theorem encodedFormula_mem_SAT (f : Formula) : f.encode ∈ SAT ↔ f.Satisfiable := by
  constructor
  · rintro ⟨g, he, hs⟩
    have hg : g = f := Formula.encode_injective he
    simpa only [hg] using hs
  · intro hs
    exact ⟨f, rfl, hs⟩

theorem verifierReduction_correct {verify} (machine : VerifierMachine verify)
    (bound : Polynomial ℕ) (v : Vocabulary machine.tm) (x : Word) :
    verifierReduction machine bound v x ∈ SAT ↔
      ∃ certificate : Word, certificate.length ≤ bound.eval x.length ∧
        verify (x, certificate) = true := by
  exact (encodedFormula_mem_SAT _).trans (verifierFormula_correct machine bound v x)

/-- Every original NP language now has this explicit correct SAT reduction
function. The remaining Cook–Levin obligation is its uniform polynomial-time
TM2 implementation; correctness alone does not assert that cost theorem. -/
theorem inNP_has_explicit_SAT_formula (L : Language) (hNP : InNP L) :
    ∃ (verify : Word × Word → Bool) (machine : VerifierMachine verify)
      (bound : Polynomial ℕ) (v : Vocabulary machine.tm),
      ∀ x, x ∈ L ↔ verifierReduction machine bound v x ∈ SAT := by
  obtain ⟨verify, ⟨machine, finite⟩, bound, correct⟩ := hNP
  refine ⟨verify, machine, bound, finiteVocabulary machine.tm finite, ?_⟩
  intro x
  exact (correct x).trans (verifierReduction_correct machine bound _ x).symm

end
end Complexity.Reduction

#print axioms Complexity.Reduction.verifierFormula_correct
#print axioms Complexity.Reduction.verifierReduction_correct
#print axioms Complexity.Reduction.inNP_has_explicit_SAT_formula
