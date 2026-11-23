# Lower imported comparisons to existing N compositions and scope witnesses.
import Base
import ./Canonical.bend as C
import ./CanonicalAlternatives.bend as Alternatives
import ./CanonicalAmounts.bend as Amounts
import ./CanonicalBackchain.bend as Backchain
import ./CanonicalLean.bend as L
import ./CanonicalLeanImport.bend as Imports
import ./CanonicalLemmaSearch.bend as Lemmas

def reverse_terms(terms: List<&2, C.Term>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: Nil{}
    case Con{C.Spin{base, forward, amount, unit}, rest}:
      Con{C.Spin{base, Bool.not(forward), amount, unit}, reverse_terms(rest)}

def strict_gap_lines(line: Nat, left: List<&2, C.Term>, right: List<&2, C.Term>) -> String:
  +tag = Nat.show(line)
  +pos = "pos" ++ tag
  +step = "step" ++ tag
  L.source_line([C.Spin{"ε", True{}, pos, False{}}], [C.Spin{step, True{}, "τ", False{}}]) ++ "\n" ++
    L.source_line(List.append(&2, C.Term, right, reverse_terms(left)), [C.Spin{"ε", True{}, step, False{}}])

def weak_gap_lines(line: Nat, left: List<&2, C.Term>, right: List<&2, C.Term>) -> String:
  +tag = Nat.show(line)
  +root = "root" ++ tag
  +base = "sqbase" ++ tag
  +slack = "slack" ++ tag
  L.source_line([C.Spin{"ε", True{}, root, False{}}], [C.Spin{base, True{}, "τ", False{}}]) ++ "\n" ++
    L.source_line([C.Spin{base, True{}, root, False{}}], [C.Spin{"ε", True{}, slack, False{}}]) ++ "\n" ++
    L.source_line(List.append(&2, C.Term, right, reverse_terms(left)), [C.Spin{"ε", True{}, slack, False{}}])

def apart_gap_lines(line: Nat, left: List<&2, C.Term>, right: List<&2, C.Term>) -> String:
  +tag = Nat.show(line)
  +diff = "diff" ++ tag
  +base = "nzbase" ++ tag
  +inv = "nzinv" ++ tag
  L.source_line(List.append(&2, C.Term, left, reverse_terms(right)), [C.Spin{"ε", True{}, diff, False{}}]) ++ "\n" ++
    L.source_line([C.Spin{"ε", True{}, diff, False{}}], [C.Spin{base, True{}, "τ", False{}}]) ++ "\n" ++
    L.source_line([C.Spin{base, True{}, inv, False{}}], [C.Spin{"ε", True{}, "τ", False{}}])

type Product is Data:
  Product{size: String, definitions: String}

def prepend_product(product: Product, definitions: String) -> Product:
  match product:
    case Product{size, tail}: Product{size, definitions ++ tail}

def eps(size: String) -> C.Term:
  C.Spin{"ε", True{}, size, False{}}

def forward(base: String, size: String) -> C.Term:
  C.Spin{base, True{}, size, False{}}

def introduced_multiply(a: String, b: String, +tag: String) -> Product:
  +base = "base" ++ tag
  +size = "product" ++ tag
  Product{size, L.source_line([eps(a)], [forward(base, "τ")]) ++ "\n" ++
    L.source_line([forward(base, b)], [eps(size)]) ++ "\n"}

def introduced_sum(a: String, b: String, +tag: String) -> Product:
  +size = "sum" ++ tag
  Product{size, L.source_line([eps(a), eps(b)], [eps(size)]) ++ "\n"}

def combine(add: Bool, a: Product, b: Product, tag: String) -> Product:
  match add a b:
    case True{} Product{x, left} Product{y, right}: prepend_product(introduced_sum(x, y, tag), left ++ right)
    case False{} Product{x, left} Product{y, right}: prepend_product(introduced_multiply(x, y, tag), left ++ right)

def introduced_inverse(value: Product, +tag: String) -> Product:
  match value:
    case Product{input, definitions}:
      +base = "base" ++ tag
      +size = "reciprocal" ++ tag
      Product{size, definitions ++ L.source_line([eps(input)], [forward(base, "τ")]) ++ "\n" ++
        L.source_line([eps("τ")], [forward(base, size)]) ++ "\n"}

# Four steps per decimal digit suffice for binary decomposition.
def digit_budget(n: Nat) -> Nat:
  Nat.mul(4n, String.length(Nat.show(n)))

def double_count(half: Product, odd: Bool, +tag: String) -> Product:
  match half:
    case Product{+previous, definitions}:
      +size = "count" ++ tag
      Product{size, definitions ++ L.source_line(Con{eps(previous), Con{eps(previous),
          Bool.pick(List<&2, C.Term>, odd, [eps("τ")], Nil{})}}, [eps(size)]) ++ "\n"}

def numeral_steps(fuel: Nat, +n: Nat, +tag: String) -> Product:
  match fuel n:
    case 0n _: Product{"τ", ""}
    case _ 0n: Product{"τ", ""}
    case _ 1n: Product{"τ", ""}
    case 1n+remaining _:
      double_count(numeral_steps(remaining, Nat.div(n, 2n), tag ++ "_h"),
        Nat.is_eq(Nat.mod(n, 2n), 1n), tag)

def square_scope(half: Product, tag: String) -> Product:
  match half:
    case Product{+size, definitions}: prepend_product(introduced_multiply(size, size, tag), definitions)

def power_factor(odd: Bool, square: Product, base: String, tag: String) -> Product:
  match odd square:
    case True{} Product{size, definitions}: prepend_product(introduced_multiply(size, base, tag), definitions)
    case False{} _: square

def power_steps(fuel: Nat, +n: Nat, +base: String, +tag: String) -> Product:
  match fuel n:
    case _ 0n: Product{"τ", ""}
    case _ 1n: Product{base, ""}
    case 0n _: Product{base, ""}
    case 1n+remaining _:
      +half = power_steps(remaining, Nat.div(n, 2n), base, tag ++ "_h")
      power_factor(Nat.is_eq(Nat.mod(n, 2n), 1n), square_scope(half, tag ++ "_s"), base, tag)

def power_scope(base: Product, +n: Nat, tag: String) -> Product:
  match base:
    case Product{size, definitions}:
      prepend_product(power_steps(digit_budget(n), n, size, tag), definitions)

def build_size(expr: Amounts.Expr, +tag: String) -> Product:
  match expr:
    case Amounts.Symbol{name}: Product{name, ""}
    case Amounts.Numeral{+n}: numeral_steps(digit_budget(n), n, tag)
    case Amounts.Add{a, b}: combine(True{}, build_size(a, tag ++ "_a"), build_size(b, tag ++ "_b"), tag)
    case Amounts.Mul{a, b}: combine(False{}, build_size(a, tag ++ "_a"), build_size(b, tag ++ "_b"), tag)
    case Amounts.Inv{x}: introduced_inverse(build_size(x, tag ++ "_a"), tag)
    case Amounts.Pow{base, n}: power_scope(build_size(base, tag ++ "_a"), n, tag)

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
      project_spin(build_size(Amounts.value(amount), side ++ "_" ++ Nat.show(index) ++ "_1"),
        base, forward, unit, project_terms(rest, side, 1n+index))

def prefix_cases(cases: List<&2, String>, +prefix: String) -> List<&2, String>:
  match cases:
    case Nil{}: Nil{}
    case Con{rest, tail}: Con{prefix ++ rest, prefix_cases(tail, prefix)}

def finish_case(relation: Lemmas.Relation, +line: Nat, +left: Projection, +right: Projection,
                +tail: List<&2, String>) -> List<&2, String>:
  match relation left right:
    case Lemmas.Equal{} Projection{a, intro_a} Projection{b, intro_b}:
      prefix_cases(tail, intro_a ++ intro_b ++ L.source_line(a, b) ++ "\n")
    case Lemmas.Strict{} Projection{a, intro_a} Projection{b, intro_b}:
      prefix_cases(tail, intro_a ++ intro_b ++ strict_gap_lines(line, a, b) ++ "\n")
    case Lemmas.Apart{} Projection{a, intro_a} Projection{b, intro_b}:
      prefix_cases(tail, intro_a ++ intro_b ++ apart_gap_lines(line, a, b) ++ "\n")
    case Lemmas.Weak{} Projection{a, intro_a} Projection{b, intro_b}:
      prefix_cases(tail, intro_a ++ intro_b ++ weak_gap_lines(line, a, b) ++ "\n")
    case _ _ _: Nil{}

def lowered_case(comparison: Lemmas.Comparison, +tail: List<&2, String>) -> List<&2, String>:
  match comparison:
    case Lemmas.Comparison{relation, C.Statement{+line, left, right}}:
      finish_case(relation, line, project_terms(left, Nat.show(line) ++ "l", 1n),
        project_terms(right, Nat.show(line) ++ "r", 1n), tail)
    case Lemmas.Either{_, p, q}: List.append(&2, String, lowered_case(p, tail), lowered_case(q, tail))

def source_cases(comparisons: List<&2, Lemmas.Comparison>) -> List<&2, String>:
  match comparisons:
    case Nil{}: [""]
    case Con{comparison, rest}: lowered_case(Lemmas.normal_order(comparison), source_cases(rest))

def source(sequent: Lemmas.Sequent) -> String:
  match sequent:
    case Lemmas.Sequent{premises, goal}:
      String.join(source_cases(List.append(&2, Lemmas.Comparison, premises, [goal])), "\n")

def entry_source(item: Imports.Entry) -> String:
  match item:
    case Imports.Single{Lemmas.Candidate{_, sequent}}: source(sequent)
    case Imports.Paired{+kind, _, +shared, +left, +right}:
      source(Imports.direction(kind, shared, left, right, True{})) ++ "\n" ++
        source(Imports.direction(kind, shared, left, right, False{}))

def needs_metadata(item: Imports.Entry) -> Bool:
  False{}

def witness_gap(real: Bool, a: String, b: String) -> String:
  match real:
    case True{}: "NOrder.ForwardGap (Real.log (" ++ a ++ ")) (Real.log (" ++ b ++ "))"
    case False{}: "NOrder.ForwardGap (" ++ a ++ ") (" ++ b ++ ")"

def witness_weak(real: Bool, a: String, b: String) -> String:
  match real:
    case True{}: "NOrder.RealWeakGap (" ++ a ++ ") (" ++ b ++ ")"
    case False{}: "NOrder.WeakGap (" ++ a ++ ") (" ++ b ++ ")"

def relation_text(relation: Lemmas.Relation, +a: String, +b: String, witness: Bool, +real: Bool) -> String:
  match relation witness:
    case rel False{}: L.ordinary_comparison(rel, a, b)
    case Lemmas.Equal{} True{}: a ++ " = " ++ b
    case Lemmas.Strict{} True{}: witness_gap(real, a, b)
    case Lemmas.Weak{} True{}: witness_weak(real, a, b)
    case Lemmas.Apart{} True{}: "(" ++ witness_gap(real, a, b) ++ " ∨ " ++ witness_gap(real, b, a) ++ ")"
    case Lemmas.NotStrict{} True{}: witness_weak(real, b, a)
    case Lemmas.NotWeak{} True{}: witness_gap(real, b, a)

def proposition(comparison: Lemmas.Comparison, +reading: L.Reading, +witness: Bool) -> String:
  match comparison:
    case Lemmas.Comparison{relation, C.Statement{_, left, right}}:
      relation_text(relation, L.value(reading, left), L.value(reading, right), witness, L.is_real(reading))
    case Lemmas.Either{_, p, q}: "(" ++ proposition(p, reading, witness) ++ " ∨ " ++ proposition(q, reading, witness) ++ ")"

def fields(facts: List<&2, Lemmas.Comparison>, +reading: L.Reading, +witness: Bool) -> String:
  match facts:
    case Nil{}: ""
    case Con{+fact, rest}:
      "  line" ++ Nat.show(Lemmas.line_of(fact)) ++ " : " ++ proposition(fact, reading, witness) ++ "\n" ++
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
    case True{}: "(disch := positivity) only [NOrder.real_weak_iff, NOrder.real_forward_iff, " ++ L.order_normalization() ++ "]"
    case False{}: "only [NOrder.weak_iff, NOrder.forward_iff, " ++ L.order_normalization() ++ "]"

def chain_or_fallback(plan: Maybe<&2, Backchain.Proof>, reading: L.Reading) -> String:
  match plan:
    case Some{proof}: "  all_goals\n" ++ L.chain_tactics(proof, reading, "    ")
    case None{}: "  all_goals first | assumption | (ring; done) | linarith | nlinarith\n\n"

def proof_tactic(application: Maybe<&2, Lemmas.Application>, products: Bool, goal: Lemmas.Comparison,
                 premises: List<&2, Lemmas.Comparison>, +reading: L.Reading, library: List<&2, Lemmas.Candidate>) -> String:
  match application:
    case Some{Lemmas.Application{Lemmas.LeanApplication{name, args}, reverse, bindings, evidence}}:
      "  all_goals\n" ++ L.mathlib_tactic("    ", name, args, reverse, bindings, evidence, products)
    case _: chain_or_fallback(Backchain.prove(library, goal, premises, Bool.not(L.is_real(reading))), reading)

def comparison_proof(+library: List<&2, Lemmas.Candidate>, +goal: Lemmas.Comparison,
                     +premises: List<&2, Lemmas.Comparison>, +reading: L.Reading, products: Bool) -> String:
  proof_tactic(Lemmas.find(library, None{}, goal, premises, Bool.not(L.is_real(reading))),
    products, goal, premises, reading, library)

def premise_arguments(facts: List<&2, Lemmas.Comparison>, +rules: String) -> String:
  match facts:
    case Nil{}: ""
    case Con{fact, rest}:
      " (by simpa " ++ rules ++ " using line" ++ Nat.show(Lemmas.line_of(fact)) ++ ")" ++ premise_arguments(rest, rules)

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
    comparison_proof(library, goal, premises, reading, products)) ++
  L.theorem_declaration(L.declaration_name("Scope1", line), names, positivity ++ fields(premises, reading, False{}),
    proposition(goal, reading, False{}), "  simpa " ++ rules ++ " using (@" ++ witness ++
    " " ++ L.names_text(names) ++ domains(names) ++ premise_arguments(premises, rules) ++ ")\n\n")

def alternative_proof(found: Maybe<&2, Alternatives.Proof>, reading: L.Reading) -> String:
  match found:
    case Some{plan}: Alternatives.emit(plan, reading, "  ") ++ "\n"
    case None{}: chain_or_fallback(None{}, reading)

def alternative_declarations(+premises: List<&2, Lemmas.Comparison>, +goal: Lemmas.Comparison,
                             +reading: L.Reading, +names: List<&2, String>, library: List<&2, Lemmas.Candidate>) -> String:
  +rules = order_rules(L.is_real(reading))
  +positivity = L.default_positivity(names, Nil{})
  +line = Lemmas.line_of(goal)
  +ordinary = L.declaration_name("Scope1", line)
  L.theorem_declaration(ordinary, names, positivity ++ fields(premises, reading, False{}), proposition(goal, reading, False{}),
    alternative_proof(Alternatives.prove(goal, premises, library, Bool.not(L.is_real(reading))), reading)) ++
  L.theorem_declaration("Scope1.witness_line" ++ Nat.show(line), names, positivity ++ fields(premises, reading, True{}),
    proposition(goal, reading, True{}), "  simpa " ++ rules ++ " using (@" ++ ordinary ++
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

def inverse_adapter() -> String:
  "theorem NProduct.inverse_iff (a q : ℝ) (ha : 0 < a) :\n" ++
  "    (0 < q ∧ ∃ A : ℝ, 0 < A ∧ Real.exp a = A ^ (1 : ℝ) ∧ Real.exp 1 = A ^ q) ↔ q = a⁻¹ := by\n" ++
  "  constructor\n" ++
  "  · rintro ⟨_, A, hA, hbase, h⟩\n" ++
  "    rw [Real.rpow_one] at hbase\n" ++
  "    rw [← hbase, Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp, Real.exp_eq_exp] at h\n" ++
  "    exact ((eq_div_iff ha.ne').2 (show q * a = 1 by simpa only [mul_comm] using h.symm)).trans (one_div a)\n" ++
  "  · rintro rfl\n" ++
  "    refine ⟨inv_pos.mpr ha, Real.exp a, Real.exp_pos _, ?_, ?_⟩\n" ++
  "    · simp only [Real.rpow_one]\n" ++
  "    · rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp, mul_inv_cancel₀ ha.ne']\n\n"

def emit_formulas(alternatives: Nat, order: Bool, products: Bool, +premises: List<&2, Lemmas.Comparison>,
                  +goal: Lemmas.Comparison, +names: List<&2, String>, +reading: L.Reading,
                  library: List<&2, Lemmas.Candidate>) -> String:
  match alternatives order:
    case 1n+_ _: alternative_declarations(premises, goal, reading, names, library)
    case 0n True{}:
      ordered_declarations(premises, goal, reading, names, Lemmas.line_of(goal), library, products)
    case 0n False{}:
      L.theorem_declaration(L.declaration_name("Scope1", Lemmas.line_of(goal)), names,
        L.default_positivity(names, Nil{}) ++ fields(premises, reading, False{}),
        proposition(goal, reading, False{}),
        comparison_proof(library, goal, premises, reading, products))

def emit_declarations(order: Bool, products: Bool, sequent: Lemmas.Sequent, reading: L.Reading,
                      library: List<&2, Lemmas.Candidate>) -> String:
  match sequent:
    case Lemmas.Sequent{+premises, +goal}:
      +formulas = {Con{goal, premises} : List<&2, Lemmas.Comparison>}
      +names = L.sort_names(L.collect(Lemmas.statements(formulas), False{}, Nil{}))
      emit_formulas(Lemmas.alternatives_in(formulas), order, products, premises, goal, names, reading, library)

def adapters(order: Bool, products: Bool) -> String:
  Bool.pick(String, products, product_adapter() ++ inverse_adapter(), "") ++ Bool.pick(String, order, lean_adapter(), "")

def adapters(order: Bool, products: Bool) -> String:
  Bool.pick(String, products, product_adapter() ++ inverse_adapter(), "") ++ Bool.pick(String, order, lean_adapter(), "")

def declarations(+sequent: Lemmas.Sequent, reading: L.Reading, library: List<&2, Lemmas.Candidate>) -> String:
  +products = Lemmas.sequent_product(sequent)
  +order = Lemmas.sequent_order(sequent)
  adapters(order, products) ++ emit_declarations(order, products, sequent, reading, library)

def shared_arguments(facts: List<&2, Lemmas.Comparison>) -> String:
  match facts:
    case Nil{}: ""
    case Con{fact, rest}: " line" ++ Nat.show(Lemmas.line_of(fact)) ++ shared_arguments(rest)

def scope_application(prefix: String, sequent: Lemmas.Sequent, shared: List<&2, Lemmas.Comparison>) -> String:
  match sequent:
    case Lemmas.Sequent{premises, +goal}:
      +names = L.sort_names(L.collect(Lemmas.statements(Con{goal, premises}), False{}, Nil{}))
      "(@" ++ prefix ++ "." ++ L.declaration_name("Scope1", Lemmas.line_of(goal)) ++ " " ++ L.names_text(names) ++
        domains(names) ++ shared_arguments(shared) ++ ")"

def aggregate_theorem(kind: Imports.Connective, names: List<&2, String>, assumptions: String, lhs: String, rhs: String,
                      calls: String) -> String:
  match kind:
    case Imports.Equivalence{}:
      L.theorem_declaration("Scope1.proves_iff", names, assumptions, lhs ++ " ↔ " ++ rhs, "  exact Iff.intro " ++ calls ++ "\n\n")
    case Imports.Conjunction{}:
      L.theorem_declaration("Scope1.proves_and", names, assumptions, lhs ++ " ∧ " ++ rhs, "  exact And.intro " ++ calls ++ "\n\n")

def aggregate(kind: Imports.Connective, +shared: List<&2, Lemmas.Comparison>, +left: Lemmas.Comparison,
              +right: Lemmas.Comparison, +reading: L.Reading, calls: String) -> String:
  +names = L.sort_names(L.collect(Lemmas.statements(Con{left, Con{right, shared}}), False{}, Nil{}))
  +assumptions = L.default_positivity(names, Nil{}) ++ fields(shared, reading, False{})
  +lhs = "(" ++ proposition(left, reading, False{}) ++ ")"
  +rhs = "(" ++ proposition(right, reading, False{}) ++ ")"
  aggregate_theorem(kind, names, assumptions, lhs, rhs, calls)

def paired_declarations(+kind: Imports.Connective, +shared: List<&2, Lemmas.Comparison>, +left: Lemmas.Comparison,
                        +right: Lemmas.Comparison, +reading: L.Reading, +library: List<&2, Lemmas.Candidate>) -> String:
  +first = Imports.direction(kind, shared, left, right, True{})
  +second = Imports.direction(kind, shared, left, right, False{})
  +first_order = Lemmas.sequent_order(first)
  +second_order = Lemmas.sequent_order(second)
  +first_product = Lemmas.sequent_product(first)
  +second_product = Lemmas.sequent_product(second)
  adapters({first_order || second_order : Bool}, {first_product || second_product : Bool}) ++
    "namespace First\n\n" ++ emit_declarations(first_order, first_product, first, reading, library) ++ "end First\n\n" ++
    "namespace Second\n\n" ++ emit_declarations(second_order, second_product, second, reading, library) ++ "end Second\n\n" ++
    aggregate(kind, shared, left, right, reading,
      scope_application("First", first, shared) ++ " " ++ scope_application("Second", second, shared))

def scoped_options(options: List<&2, L.Option>) -> Bool:
  match options:
    case Nil{}: True{}
    case Con{L.Option{"--namespace", _}, rest}: scoped_options(rest)
    case Con{L.Option{"--interpretation", _}, rest}: scoped_options(rest)
    case _: False{}

def entry_declarations(item: Imports.Entry, library: List<&2, Lemmas.Candidate>) -> String:
  match item:
    case Imports.Single{Lemmas.Candidate{Lemmas.LeanFact{_, _, amount}, sequent}}:
      declarations(sequent, Bool.pick(L.Reading, amount, L.AmountReading{}, L.RealReading{}), library)
    case Imports.Paired{kind, Lemmas.LeanFact{_, _, amount}, shared, left, right}:
      paired_declarations(kind, shared, left, right, Bool.pick(L.Reading, amount, L.AmountReading{}, L.RealReading{}), library)
    case _: ""

def emit_valid(valid: Bool, namespace: String, item: Imports.Entry,
               library: List<&2, Lemmas.Candidate>) -> L.Output:
  match valid:
    case True{}: L.finalize_message("", L.full_namespace(namespace), entry_declarations(item, library))
    case False{}: L.Invalid{"scoped imports preserve the source theorem's givens and accept only a Lean namespace override"}

def emit(item: Imports.Entry, path: String, +options: List<&2, L.Option>,
         library: List<&2, Lemmas.Candidate>) -> L.Output:
  +namespace = L.setting("--namespace", options, L.path_namespace(path))
  emit_valid({scoped_options(options) && L.namespace_valid(String.split(namespace, '.')) : Bool}, namespace, item, library)
