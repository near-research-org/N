# Lower ordered comparisons to existing N compositions and their scope witnesses.
import Base
import ./Canonical.bend as C
import ./CanonicalLean.bend as L
import ./CanonicalLemmaSearch.bend as Lemmas

def reverse_terms(terms: List<&2, C.Term>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: Nil{}
    case Con{C.Spin{base, forward, amount, unit}, rest}:
      Con{C.Spin{base, Bool.not(forward), amount, unit}, reverse_terms(rest)}

def gap_line(line: Nat, left: List<&2, C.Term>, right: List<&2, C.Term>) -> String:
  L.source_line(List.append(&2, C.Term, right, reverse_terms(left)), [C.Spin{"ε", True{}, "step" ++ Nat.show(line), False{}}])

def prefix_cases(cases: List<&2, String>, +line: String) -> List<&2, String>:
  match cases:
    case Nil{}: Nil{}
    case Con{rest, tail}: Con{line ++ "\n" ++ rest, prefix_cases(tail, line)}

def source_cases(comparisons: List<&2, Lemmas.Comparison>) -> List<&2, String>:
  match comparisons:
    case Nil{}: [""]
    case Con{Lemmas.Comparison{Lemmas.Equal{}, C.Statement{_, left, right}}, rest}:
      prefix_cases(source_cases(rest), L.source_line(left, right))
    case Con{Lemmas.Comparison{Lemmas.Strict{}, C.Statement{line, left, right}}, rest}:
      prefix_cases(source_cases(rest), gap_line(line, left, right))
    case Con{Lemmas.Comparison{Lemmas.Weak{}, C.Statement{line, +left, +right}}, rest}:
      +cases = source_cases(rest)
      List.append(&2, String, prefix_cases(cases, L.source_line(left, right)),
        prefix_cases(cases, gap_line(line, left, right)))

def source(sequent: Lemmas.Sequent) -> String:
  match sequent:
    case Lemmas.Sequent{premises, goal}:
      String.join(source_cases(List.append(&2, Lemmas.Comparison, premises, [goal])), "\n")

def witness_gap(real: Bool, a: String, b: String) -> String:
  match real:
    case True{}: "NOrder.ForwardGap (Real.log (" ++ a ++ ")) (Real.log (" ++ b ++ "))"
    case False{}: "NOrder.ForwardGap (" ++ a ++ ") (" ++ b ++ ")"

def witness_weak(real: Bool, a: String, b: String) -> String:
  match real:
    case True{}: "NOrder.RealWeakGap (" ++ a ++ ") (" ++ b ++ ")"
    case False{}: "NOrder.WeakGap (" ++ a ++ ") (" ++ b ++ ")"

def relation_text(relation: Lemmas.Relation, +a: String, +b: String, witness: Bool, real: Bool) -> String:
  match relation witness:
    case Lemmas.Equal{} _: a ++ " = " ++ b
    case Lemmas.Strict{} True{}: witness_gap(real, a, b)
    case Lemmas.Strict{} False{}: a ++ " < " ++ b
    case Lemmas.Weak{} True{}: witness_weak(real, a, b)
    case Lemmas.Weak{} False{}: a ++ " ≤ " ++ b

def proposition(comparison: Lemmas.Comparison, +reading: L.Reading, witness: Bool) -> String:
  match comparison:
    case Lemmas.Comparison{relation, C.Statement{_, left, right}}:
      relation_text(relation, L.value(reading, left), L.value(reading, right), witness, L.is_real(reading))

def fields(facts: List<&2, Lemmas.Comparison>, +reading: L.Reading, +witness: Bool) -> String:
  match facts:
    case Nil{}: ""
    case Con{Lemmas.Comparison{relation, C.Statement{+line, left, right}}, rest}:
      "  line" ++ Nat.show(line) ++ " : " ++ proposition(Lemmas.Comparison{relation, C.Statement{line, left, right}}, reading, witness) ++ "\n" ++
      fields(rest, reading, witness)

def lean_adapter() -> String:
  "def NOrder.ForwardGap (a b : ℝ) : Prop := ∃ h : ℝ, 0 < h ∧ b - a = h\n\n" ++
  "theorem NOrder.forward_iff (a b : ℝ) : NOrder.ForwardGap a b ↔ a < b := by\n" ++
  "  constructor\n  · rintro ⟨h, hp, heq⟩\n    rw [← heq] at hp\n    exact sub_pos.mp hp\n" ++
  "  · intro h\n    exact ⟨b - a, sub_pos.mpr h, rfl⟩\n\n" ++
  "def NOrder.WeakGap (a b : ℝ) : Prop := a = b ∨ NOrder.ForwardGap a b\n\n" ++
  "theorem NOrder.weak_iff (a b : ℝ) : NOrder.WeakGap a b ↔ a ≤ b := by\n" ++
  "  rw [NOrder.WeakGap, NOrder.forward_iff, le_iff_lt_or_eq]\n  exact or_comm\n\n" ++
  "theorem NOrder.real_forward_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :\n" ++
  "    NOrder.ForwardGap (Real.log a) (Real.log b) ↔ a < b :=\n" ++
  "  (NOrder.forward_iff _ _).trans (Real.log_lt_log_iff ha hb)\n\n" ++
  "def NOrder.RealWeakGap (a b : ℝ) : Prop := a = b ∨ NOrder.ForwardGap (Real.log a) (Real.log b)\n\n" ++
  "theorem NOrder.real_weak_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :\n" ++
  "    NOrder.RealWeakGap a b ↔ a ≤ b := by\n" ++
  "  rw [NOrder.RealWeakGap, NOrder.real_forward_iff _ _ ha hb, le_iff_lt_or_eq]\n  exact or_comm\n\n"

def order_rules(real: Bool) -> String:
  match real:
    case True{}: "(disch := positivity) only [NOrder.real_weak_iff, NOrder.real_forward_iff]"
    case False{}: "only [NOrder.weak_iff, NOrder.forward_iff]"

def proof_tactic(application: Maybe<&2, Lemmas.Application>) -> String:
  match application:
    case Some{Lemmas.Application{Lemmas.LeanApplication{name, args}, _, reverse, bindings, evidence}}:
      "  all_goals\n" ++ L.mathlib_tactic("    ", name, args, reverse, bindings, evidence)
    case _: "  all_goals first | assumption | linarith | nlinarith\n\n"

def premise_arguments(facts: List<&2, Lemmas.Comparison>, +rules: String) -> String:
  match facts:
    case Nil{}: ""
    case Con{Lemmas.Comparison{_, C.Statement{line, _, _}}, rest}:
      " (by simpa " ++ rules ++ " using line" ++ Nat.show(line) ++ ")" ++ premise_arguments(rest, rules)

def domains(names: List<&2, String>) -> String:
  match names:
    case Nil{}: ""
    case Con{name, rest}: " " ++ L.positive_evidence(name) ++ domains(rest)

def ordered_declarations(+premises: List<&2, Lemmas.Comparison>, +goal: Lemmas.Comparison,
                         +reading: L.Reading, +names: List<&2, String>, +line: Nat,
                         library: List<&2, Lemmas.Candidate>) -> String:
  +rules = order_rules(L.is_real(reading))
  +positivity = L.default_positivity(names, Nil{})
  +witness = "Scope1.witness_line" ++ Nat.show(line)
  L.theorem_declaration(witness, names, positivity ++ fields(premises, reading, True{}),
    proposition(goal, reading, True{}), "  simp " ++ rules ++ " at *\n" ++
    proof_tactic(Lemmas.find(library, None{}, goal, premises, Bool.not(L.is_real(reading))))) ++
  L.theorem_declaration(L.declaration_name("Scope1", line), names, positivity ++ fields(premises, reading, False{}),
    proposition(goal, reading, False{}), "  simpa " ++ rules ++ " using (@" ++ witness ++
    " " ++ L.names_text(names) ++ domains(names) ++ premise_arguments(premises, rules) ++ ")\n\n")

def declarations(sequent: Lemmas.Sequent, reading: L.Reading, library: List<&2, Lemmas.Candidate>) -> String:
  match sequent:
    case Lemmas.Sequent{+premises, Lemmas.Comparison{relation, C.Statement{+line, left, right}}}:
      +goal = {C.Statement{line, left, right} : C.Statement}
      +names = L.sort_names(L.collect(Con{goal, Lemmas.statements(premises)}, False{}, Nil{}))
      lean_adapter() ++ ordered_declarations(premises, Lemmas.Comparison{relation, goal}, reading, names, line, library)

def ordered_options(options: List<&2, L.Option>) -> Bool:
  match options:
    case Nil{}: True{}
    case Con{L.Option{"--namespace", _}, rest}: ordered_options(rest)
    case Con{L.Option{"--interpretation", _}, rest}: ordered_options(rest)
    case _: False{}

def emit_valid(valid: Bool, namespace: String, sequent: Lemmas.Sequent, reading: L.Reading,
               library: List<&2, Lemmas.Candidate>) -> L.Output:
  match valid:
    case True{}: L.finalize_message("", L.full_namespace(namespace), declarations(sequent, reading, library))
    case False{}: L.Invalid{"ordered imports preserve the source theorem's givens and accept only a Lean namespace override"}

def emit(candidate: Lemmas.Candidate, +path: String, +options: List<&2, L.Option>,
         library: List<&2, Lemmas.Candidate>) -> L.Output:
  match candidate:
    case Lemmas.Candidate{Lemmas.LeanFact{_, _, amount}, sequent}:
      +namespace = L.setting("--namespace", options, L.path_namespace(path))
      emit_valid({ordered_options(options) && L.namespace_valid(String.split(namespace, '.')) : Bool},
        namespace, sequent, Bool.pick(L.Reading, amount, L.AmountReading{}, L.RealReading{}), library)
    case _: L.Invalid{"expected an ordered Lean import"}
