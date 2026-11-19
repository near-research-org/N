# Lower imported comparisons to existing N compositions and scope witnesses.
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

type Product is Data:
  Product{size: String, definitions: String}

def prepend_product(product: Product, definitions: String) -> Product:
  match product:
    case Product{size, tail}: Product{size, definitions ++ tail}

def product_steps(factors: List<&2, String>, +size: String, +tag: String, +index: Nat) -> Product:
  match factors:
    case Nil{}: Product{size, ""}
    case Con{factor, rest}:
      +base = "base" ++ tag ++ "_" ++ Nat.show(index)
      +result = "product" ++ tag ++ "_" ++ Nat.show(index)
      +definitions =
        {L.source_line([C.Spin{"ε", True{}, size, False{}}], [C.Spin{base, True{}, "τ", False{}}]) ++ "\n" ++
          L.source_line([C.Spin{base, True{}, factor, False{}}], [C.Spin{"ε", True{}, result, False{}}]) ++ "\n" : String}
      prepend_product(product_steps(rest, result, tag, 1n+index), definitions)

def build_product(factors: List<&2, String>, tag: String) -> Product:
  match factors:
    case Con{first, rest}: product_steps(rest, first, tag, 1n)
    case Nil{}: Product{"", ""}

type Projection is Data:
  Projection{terms: List<&2, C.Term>, definitions: String}

def project_spin(product: Product, base: String, forward: Bool, unit: Bool, rest: Projection) -> Projection:
  match product rest:
    case Product{size, definition} Projection{terms, tail}:
      Projection{Con{C.Spin{base, forward, size, unit}, terms}, definition ++ tail}

def project_terms(terms: List<&2, C.Term>, +side: String, +index: Nat) -> Projection:
  match terms:
    case Nil{}: Projection{Nil{}, ""}
    case Con{C.Spin{base, forward, amount, unit}, rest}:
      project_spin(build_product(String.split(amount, '*'), side ++ "_" ++ Nat.show(index)),
        base, forward, unit, project_terms(rest, side, 1n+index))

def prefix_cases(cases: List<&2, String>, +prefix: String) -> List<&2, String>:
  match cases:
    case Nil{}: Nil{}
    case Con{rest, tail}: Con{prefix ++ rest, prefix_cases(tail, prefix)}

def finish_case(relation: Lemmas.Relation, line: Nat, +left: Projection, +right: Projection,
                +tail: List<&2, String>) -> List<&2, String>:
  match relation left right:
    case Lemmas.Equal{} Projection{a, intro_a} Projection{b, intro_b}:
      prefix_cases(tail, intro_a ++ intro_b ++ L.source_line(a, b) ++ "\n")
    case Lemmas.Strict{} Projection{a, intro_a} Projection{b, intro_b}:
      prefix_cases(tail, intro_a ++ intro_b ++ gap_line(line, a, b) ++ "\n")
    case Lemmas.Weak{} Projection{+a, +intro_a} Projection{+b, +intro_b}:
      +definitions = intro_a ++ intro_b
      List.append(&2, String, prefix_cases(tail, definitions ++ L.source_line(a, b) ++ "\n"),
        prefix_cases(tail, definitions ++ gap_line(line, a, b) ++ "\n"))

def source_cases(comparisons: List<&2, Lemmas.Comparison>) -> List<&2, String>:
  match comparisons:
    case Nil{}: [""]
    case Con{Lemmas.Comparison{relation, C.Statement{+line, left, right}}, rest}:
      finish_case(relation, line, project_terms(left, Nat.show(line) ++ "l", 1n),
        project_terms(right, Nat.show(line) ++ "r", 1n), source_cases(rest))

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

def proof_tactic(application: Maybe<&2, Lemmas.Application>, products: Bool) -> String:
  match application:
    case Some{Lemmas.Application{Lemmas.LeanApplication{name, args}, _, reverse, bindings, evidence}}:
      "  all_goals\n" ++ L.mathlib_tactic("    ", name, args, reverse, bindings, evidence, products)
    case _: "  all_goals first | assumption | (ring; done) | linarith | nlinarith\n\n"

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
                         library: List<&2, Lemmas.Candidate>, products: Bool) -> String:
  +rules = order_rules(L.is_real(reading))
  +positivity = L.default_positivity(names, Nil{})
  +witness = "Scope1.witness_line" ++ Nat.show(line)
  L.theorem_declaration(witness, names, positivity ++ fields(premises, reading, True{}),
    proposition(goal, reading, True{}), "  simp " ++ rules ++ " at *\n" ++
    proof_tactic(Lemmas.find(library, None{}, goal, premises, Bool.not(L.is_real(reading))), products)) ++
  L.theorem_declaration(L.declaration_name("Scope1", line), names, positivity ++ fields(premises, reading, False{}),
    proposition(goal, reading, False{}), "  simpa " ++ rules ++ " using (@" ++ witness ++
    " " ++ L.names_text(names) ++ domains(names) ++ premise_arguments(premises, rules) ++ ")\n\n")

def product_adapter() -> String:
  "theorem NProduct.multiply_iff (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :\n" ++
  "    (0 < c ∧ ∃ A : ℝ, 0 < A ∧ Real.exp a = A ^ (1 : ℝ) ∧ A ^ b = Real.exp c) ↔ a * b = c := by\n" ++
  "  constructor\n" ++
  "  · rintro ⟨_, A, hA, hbase, h⟩\n" ++
  "    rw [Real.rpow_one] at hbase\n" ++
  "    rw [← hbase, Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp, Real.exp_eq_exp] at h\n" ++
  "    simpa only [mul_comm] using h\n" ++
  "  · rintro rfl\n" ++
  "    refine ⟨mul_pos ha hb, Real.exp a, Real.exp_pos _, ?_, ?_⟩\n" ++
  "    · simp only [Real.rpow_one]\n" ++
  "    · rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp, mul_comm]\n\n"

def emit_declarations(order: Bool, +products: Bool, +sequent: Lemmas.Sequent, +reading: L.Reading,
                      library: List<&2, Lemmas.Candidate>) -> String:
  match order sequent:
    case True{} Lemmas.Sequent{+premises, Lemmas.Comparison{relation, C.Statement{+line, left, right}}}:
      +goal = {C.Statement{line, left, right} : C.Statement}
      +names = L.sort_names(L.collect(Con{goal, Lemmas.statements(premises)}, False{}, Nil{}))
      lean_adapter() ++ ordered_declarations(premises, Lemmas.Comparison{relation, goal}, reading, names, line, library, products)
    case False{} Lemmas.Sequent{+premises, Lemmas.Comparison{relation, C.Statement{+line, left, right}}}:
      +goal = {C.Statement{line, left, right} : C.Statement}
      +comparison = {Lemmas.Comparison{relation, goal} : Lemmas.Comparison}
      +names = L.sort_names(L.collect(Con{goal, Lemmas.statements(premises)}, False{}, Nil{}))
      L.theorem_declaration(L.declaration_name("Scope1", line), names,
        L.default_positivity(names, Nil{}) ++ fields(premises, reading, False{}),
        proposition(comparison, reading, False{}),
        proof_tactic(Lemmas.find(library, None{}, comparison, premises, Bool.not(L.is_real(reading))), products))

def declarations(+sequent: Lemmas.Sequent, reading: L.Reading, library: List<&2, Lemmas.Candidate>) -> String:
  +products = Lemmas.sequent_product(sequent)
  Bool.pick(String, products, product_adapter(), "") ++
    emit_declarations(Lemmas.sequent_order(sequent), products, sequent, reading, library)

def scoped_options(options: List<&2, L.Option>) -> Bool:
  match options:
    case Nil{}: True{}
    case Con{L.Option{"--namespace", _}, rest}: scoped_options(rest)
    case Con{L.Option{"--interpretation", _}, rest}: scoped_options(rest)
    case _: False{}

def emit_valid(valid: Bool, namespace: String, sequent: Lemmas.Sequent, reading: L.Reading,
               library: List<&2, Lemmas.Candidate>) -> L.Output:
  match valid:
    case True{}: L.finalize_message("", L.full_namespace(namespace), declarations(sequent, reading, library))
    case False{}: L.Invalid{"scoped imports preserve the source theorem's givens and accept only a Lean namespace override"}

def emit(candidate: Lemmas.Candidate, +path: String, +options: List<&2, L.Option>,
         library: List<&2, Lemmas.Candidate>) -> L.Output:
  match candidate:
    case Lemmas.Candidate{Lemmas.LeanFact{_, _, amount}, sequent}:
      +namespace = L.setting("--namespace", options, L.path_namespace(path))
      emit_valid({scoped_options(options) && L.namespace_valid(String.split(namespace, '.')) : Bool},
        namespace, sequent, Bool.pick(L.Reading, amount, L.AmountReading{}, L.RealReading{}), library)
    case _: L.Invalid{"expected a scoped Lean import"}
