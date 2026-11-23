# Match a checked comparison lemma against a goal and its in-scope facts.
import Base
import ./Canonical.bend as C
import ./CanonicalAmounts.bend as Amounts
import ./CanonicalSearch.bend as Search

type Relation is Data:
  Equal{}
  Strict{}
  Weak{}
  Apart{}
  NotStrict{}
  NotWeak{}

type Comparison is Data:
  Comparison{relation: Relation, statement: C.Statement}
  Either{line: Nat, left: Comparison, right: Comparison}

def line_of(comparison: Comparison) -> Nat:
  match comparison:
    case Comparison{_, C.Statement{line, _, _}}: line
    case Either{line, _, _}: line

def numbered(comparison: Comparison, +line: Nat) -> Comparison:
  match comparison:
    case Comparison{rel, C.Statement{_, a, b}}: Comparison{rel, C.Statement{line, a, b}}
    case Either{_, p, q}: Either{line, numbered(p, line), numbered(q, line)}

def alternatives(comparison: Comparison) -> Nat:
  match comparison:
    case Comparison{_, _}: 0n
    case Either{_, p, q}: 1n+Nat.add(alternatives(p), alternatives(q))

def alternatives_in(facts: List<&2, Comparison>) -> Nat:
  match facts:
    case Nil{}: 0n
    case Con{fact, rest}: Nat.add(alternatives(fact), alternatives_in(rest))

type Sequent is Data:
  Sequent{premises: List<&2, Comparison>, goal: Comparison}

def collect_comparisons(lines: List<&2, Comparison>, reversed: List<&2, Comparison>) -> Maybe<&2, Sequent>:
  match lines reversed:
    case Nil{} Nil{}: None{}
    case Nil{} Con{goal, premises}: Some{Sequent{List.reverse(&2, Comparison, premises), goal}}
    case Con{comparison, rest} _: collect_comparisons(rest, Con{comparison, reversed})

def comparisons(lines: List<&2, C.Statement>) -> List<&2, Comparison>:
  match lines:
    case Nil{}: Nil{}
    case Con{C.Statement{_, _, Nil{}}, rest}: comparisons(rest)
    case Con{statement, rest}: Con{Comparison{Equal{}, statement}, comparisons(rest)}

def collect(lines: List<&2, C.Statement>) -> Maybe<&2, Sequent>:
  collect_comparisons(comparisons(lines), Nil{})

def statement_leaves(comparison: Comparison, rest: List<&2, C.Statement>) -> List<&2, C.Statement>:
  match comparison:
    case Comparison{_, statement}: Con{statement, rest}
    case Either{_, p, q}: statement_leaves(p, statement_leaves(q, rest))

def statements(lines: List<&2, Comparison>) -> List<&2, C.Statement>:
  match lines:
    case Nil{}: Nil{}
    case Con{comparison, rest}: statement_leaves(comparison, statements(rest))

def equalities(lines: List<&2, Comparison>) -> List<&2, C.Statement>:
  match lines:
    case Nil{}: Nil{}
    case Con{Comparison{Equal{}, statement}, rest}: Con{statement, equalities(rest)}
    case Con{_, rest}: equalities(rest)

def ordered(comparison: Comparison) -> Bool:
  match comparison:
    case Comparison{Equal{}, _}: False{}
    case _: True{}

def has_order(lines: List<&2, Comparison>) -> Bool:
  match lines:
    case Nil{}: False{}
    case Con{line, rest}: {ordered(line) || has_order(rest) : Bool}

def sequent_order(sequent: Sequent) -> Bool:
  match sequent:
    case Sequent{premises, goal}: {ordered(goal) || has_order(premises) : Bool}

def products(terms: List<&2, C.Term>) -> Bool:
  match terms:
    case Nil{}: False{}
    case Con{C.Spin{_, _, amount, _}, rest}: {Amounts.compound(amount) || products(rest) : Bool}

def statement_product(statement: C.Statement) -> Bool:
  match statement:
    case C.Statement{_, left, right}: {products(left) || products(right) : Bool}

def formula_product(comparison: Comparison) -> Bool:
  match comparison:
    case Comparison{_, statement}: statement_product(statement)
    case Either{_, p, q}: {formula_product(p) || formula_product(q) : Bool}

def comparisons_product(comparisons: List<&2, Comparison>) -> Bool:
  match comparisons:
    case Nil{}: False{}
    case Con{formula, rest}: {formula_product(formula) || comparisons_product(rest) : Bool}

def sequent_product(sequent: Sequent) -> Bool:
  match sequent:
    case Sequent{premises, goal}: {formula_product(goal) || comparisons_product(premises) : Bool}

def scoped_import(+sequent: Sequent) -> Bool:
  {sequent_order(sequent) || sequent_product(sequent) : Bool}

def statement_epsilon(statement: C.Statement) -> Bool:
  match statement:
    case C.Statement{_, left, right}: Bool.and(Search.epsilon_terms(left), Search.epsilon_terms(right))

def epsilon_premises(premises: List<&2, C.Statement>) -> Bool:
  match premises:
    case Nil{}: True{}
    case Con{statement, rest}: Bool.and(statement_epsilon(statement), epsilon_premises(rest))

def amount_supported(terms: List<&2, C.Term>) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{C.Spin{_, _, "ε", _}, _}: False{}
    case Con{_, rest}: amount_supported(rest)

def accepts_amount(statements: List<&2, C.Statement>) -> Bool:
  match statements:
    case Nil{}: True{}
    case Con{C.Statement{_, left, right}, rest}:
      {amount_supported(left) && amount_supported(right) && accepts_amount(rest) : Bool}

type Argument is Data:
  RealType{}
  Instance{}
  Premise{}
  Positive{name: String}
  Variable{name: String}
  Project{selector: String}

type Origin is Data:
  Native{file: String, amount: Bool}
  LeanFact{name: String, arguments: List<&2, Argument>, amount: Bool}

type Candidate is Data:
  Candidate{origin: Origin, sequent: Sequent}

def eligible_lemma(eligible: Bool, source: String, sequent: Sequent,
                   rest: List<&2, Candidate>) -> List<&2, Candidate>:
  match eligible sequent:
    case False{} _: rest
    case True{} Sequent{+premises, +goal}:
      Con{Candidate{Native{source, accepts_amount(statements(Con{goal, premises}))}, Sequent{premises, goal}}, rest}

def add_lemma(sequent: Maybe<&2, Sequent>, source: String, rest: List<&2, Candidate>) -> List<&2, Candidate>:
  match sequent:
    case None{}: rest
    case Some{Sequent{+premises, Comparison{Equal{}, +goal}}}:
      eligible_lemma({epsilon_premises(statements(premises)) && statement_epsilon(goal) : Bool},
        source, Sequent{premises, Comparison{Equal{}, goal}}, rest)
    case _: rest

def from_scopes(scopes: List<&2, C.Scope>, +source: String, tail: List<&2, Candidate>) -> List<&2, Candidate>:
  match scopes:
    case Nil{}: tail
    case Con{C.Scope{statements}, rest}:
      add_lemma(collect(statements), source, from_scopes(rest, source, tail))

type Binding is Data:
  Binding{formal: String, actual: String}

def conjunct_projection(args: List<&2, Argument>) -> Bool:
  match args:
    case Nil{}: False{}
    case Con{Project{"1"}, _}: True{}
    case Con{Project{"2"}, _}: True{}
    case Con{_, rest}: conjunct_projection(rest)

def lookup(bindings: List<&2, Binding>, +formal: String) -> String:
  match bindings:
    case Nil{}: ""
    case Con{Binding{key, actual}, rest}:
      Bool.pick(String, String.eq(formal, key), actual, lookup(rest, formal))

# A real parameter appearing exclusively in the discarded conjunct can be
# instantiated at the unit turn when applying the source theorem.
def complete_component(args: List<&2, Argument>, +bindings: List<&2, Binding>) -> List<&2, Binding>:
  match args:
    case Nil{}: bindings
    case Con{Variable{+name}, rest}:
      complete_component(rest, Bool.pick(List<&2, Binding>, String.is_empty(lookup(bindings, name)),
        Con{Binding{name, "τ"}, bindings}, bindings))
    case Con{_, rest}: complete_component(rest, bindings)

def bind_or_check(reserved: Bool, +formal: String, +actual: String, +existing: String,
                  +bindings: List<&2, Binding>) -> Maybe<&2, List<&2, Binding>>:
  match reserved:
    case True{}:
      Bool.pick(Maybe<&2, List<&2, Binding>>, String.eq(formal, actual), Some{bindings}, None{})
    case False{}:
      Bool.pick(Maybe<&2, List<&2, Binding>>, String.is_empty(existing), Some{Con{Binding{formal, actual}, bindings}},
        Bool.pick(Maybe<&2, List<&2, Binding>>, String.eq(existing, actual), Some{bindings}, None{}))

def unify_term(same_spin: Bool, +formal: String, actual: String,
               +bindings: List<&2, Binding>) -> Maybe<&2, List<&2, Binding>>:
  match same_spin:
    case False{}: None{}
    case True{}:
      bind_or_check({String.eq(formal, "τ") || String.eq(formal, "ε") : Bool},
        formal, actual, lookup(bindings, formal), bindings)

def unify_constant(same: Bool, bindings: List<&2, Binding>) -> Maybe<&2, List<&2, Binding>>:
  Bool.pick(Maybe<&2, List<&2, Binding>>, same, Some{bindings}, None{})

def unify_amount(formal: Amounts.Expr, actual: Amounts.Expr, pending: Maybe<&2, List<&2, Binding>>) -> Maybe<&2, List<&2, Binding>>:
  match formal actual pending:
    case Amounts.Symbol{a} _ Some{bindings}: unify_term(True{}, a, Amounts.encode(actual), bindings)
    case Amounts.Numeral{a} Amounts.Numeral{b} Some{bindings}: unify_constant(Nat.is_eq(a, b), bindings)
    case Amounts.Add{x, y} Amounts.Add{a, b} Some{bindings}: unify_amount(y, b, unify_amount(x, a, Some{bindings}))
    case Amounts.Mul{x, y} Amounts.Mul{a, b} Some{bindings}: unify_amount(y, b, unify_amount(x, a, Some{bindings}))
    case Amounts.Inv{x} Amounts.Inv{a} Some{bindings}: unify_amount(x, a, Some{bindings})
    case Amounts.Pow{x, n} Amounts.Pow{a, m} Some{bindings}:
      unify_amount(x, a, unify_constant(Nat.is_eq(n, m), bindings))
    case _ _ _: None{}

def unify_spin(base_match: Maybe<&2, List<&2, Binding>>, same_direction: Bool, formal: String,
               actual: String) -> Maybe<&2, List<&2, Binding>>:
  match base_match same_direction:
    case Some{bindings} True{}:
      unify_amount(Amounts.normalize(Amounts.value(formal)), Amounts.normalize(Amounts.value(actual)), Some{bindings})
    case _ _: None{}

def same_base_kind(+formal: String, +actual: String) -> Bool:
  {Bool.not(String.eq(formal, "τ") || String.eq(actual, "τ")) &&
    Bool.not(Bool.xor(String.eq(formal, "ε"), String.eq(actual, "ε"))) : Bool}

def unify_terms(pattern: List<&2, C.Term>, target: List<&2, C.Term>,
                pending: Maybe<&2, List<&2, Binding>>) -> Maybe<&2, List<&2, Binding>>:
  match pattern target pending:
    case Nil{} Nil{} Some{bindings}: Some{bindings}
    case Con{C.Spin{+base, forward, formal, False{}}, p} Con{C.Spin{+base_other, other, actual, False{}}, t} Some{bindings}:
      unify_terms(p, t, unify_spin(unify_term(same_base_kind(base, base_other), base, base_other, bindings),
        Bool.not(Bool.xor(forward, other)), formal, actual))
    case _ _ _: None{}

def unify_statement(pattern: C.Statement, actual: C.Statement, reverse: Bool,
                    bindings: List<&2, Binding>) -> Maybe<&2, List<&2, Binding>>:
  match pattern actual reverse:
    case C.Statement{_, a, b} C.Statement{_, left, right} False{}:
      unify_terms(b, right, unify_terms(a, left, Some{bindings}))
    case C.Statement{_, a, b} C.Statement{_, left, right} True{}:
      unify_terms(b, left, unify_terms(a, right, Some{bindings}))

def same_terms(a: List<&2, C.Term>, b: List<&2, C.Term>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case Con{C.Spin{x, dx, sx, ux}, xs} Con{C.Spin{y, dy, sy, uy}, ys}:
      {String.eq(x, y) && Bool.not(Bool.xor(dx, dy)) && Bool.not(Bool.xor(ux, uy)) &&
       String.eq(sx, sy) && same_terms(xs, ys) : Bool}
    case _ _: False{}

def weak_alternative(line: Nat, +a: List<&2, C.Term>, +b: List<&2, C.Term>, +x: List<&2, C.Term>,
                     +y: List<&2, C.Term>, original: Comparison) -> Comparison:
  Bool.pick(Comparison, {(same_terms(a, x) && same_terms(b, y)) || (same_terms(a, y) && same_terms(b, x)) : Bool},
    Comparison{Weak{}, C.Statement{line, a, b}}, original)

def order_alternative(+line: Nat, +left: Comparison, +right: Comparison) -> Comparison:
  match left right:
    case Comparison{Strict{}, C.Statement{_, +a, +b}} Comparison{Equal{}, C.Statement{_, +x, +y}}:
      weak_alternative(line, a, b, x, y, Either{line, left, right})
    case Comparison{Equal{}, C.Statement{_, +x, +y}} Comparison{Strict{}, C.Statement{_, +a, +b}}:
      weak_alternative(line, a, b, x, y, Either{line, left, right})
    case Comparison{Strict{}, C.Statement{_, +a, +b}} Comparison{Strict{}, C.Statement{_, x, y}}:
      Bool.pick(Comparison, {same_terms(a, y) && same_terms(b, x) : Bool},
        Comparison{Apart{}, C.Statement{line, a, b}}, Either{line, left, right})
    case _ _: Either{line, left, right}

def normal_order(comparison: Comparison) -> Comparison:
  match comparison:
    case Comparison{NotStrict{}, C.Statement{line, left, right}}: Comparison{Weak{}, C.Statement{line, right, left}}
    case Comparison{NotWeak{}, C.Statement{line, left, right}}: Comparison{Strict{}, C.Statement{line, right, left}}
    case Either{line, p, q}: order_alternative(line, normal_order(p), normal_order(q))
    case _: comparison

def unify_order(pattern: Comparison, actual: Comparison, reverse: Bool,
                pending: Maybe<&2, List<&2, Binding>>) -> Maybe<&2, List<&2, Binding>>:
  match pattern actual reverse pending:
    case Comparison{Equal{}, p} Comparison{Equal{}, a} _ Some{bindings}: unify_statement(p, a, reverse, bindings)
    case Comparison{Strict{}, p} Comparison{Strict{}, a} False{} Some{bindings}: unify_statement(p, a, False{}, bindings)
    case Comparison{Weak{}, p} Comparison{Weak{}, a} False{} Some{bindings}: unify_statement(p, a, False{}, bindings)
    case Comparison{Apart{}, p} Comparison{Apart{}, a} _ Some{bindings}: unify_statement(p, a, reverse, bindings)
    case Either{_, p, q} Either{_, a, b} False{} Some{bindings}:
      unify_order(q, b, False{}, unify_order(p, a, False{}, Some{bindings}))
    case _ _ _ _: None{}

def unify_comparison(pattern: Comparison, actual: Comparison, reverse: Bool,
                     bindings: List<&2, Binding>) -> Maybe<&2, List<&2, Binding>>:
  unify_order(normal_order(pattern), normal_order(actual), reverse, Some{bindings})

def unify_comparison(pattern: Comparison, actual: Comparison, reverse: Bool,
                     bindings: List<&2, Binding>) -> Maybe<&2, List<&2, Binding>>:
  unify_order(normal_order(pattern), normal_order(actual), reverse, Some{bindings})

type Use is Data:
  Use{line: Nat, reverse: Bool}

type Match is Data:
  Match{bindings: List<&2, Binding>, evidence: List<&2, Use>}

def add_match(result: Maybe<&2, List<&2, Binding>>, +line: Nat, reverse: Bool,
              evidence: List<&2, Use>, rest: List<&2, Match>) -> List<&2, Match>:
  match result:
    case None{}: rest
    case Some{bindings}: Con{Match{bindings, Con{Use{line, reverse}, evidence}}, rest}

def matching_facts(facts: List<&2, Comparison>, +premise: Comparison, +bindings: List<&2, Binding>,
                   +evidence: List<&2, Use>, tail: List<&2, Match>) -> List<&2, Match>:
  match facts:
    case Nil{}: tail
    case Con{+fact, rest}:
      +line = line_of(fact)
      add_match(unify_comparison(premise, fact, False{}, bindings), line, False{}, evidence,
        add_match(unify_comparison(premise, fact, True{}, bindings), line, True{}, evidence,
          matching_facts(rest, premise, bindings, evidence, tail)))

def match_premise(matches: List<&2, Match>, +premise: Comparison,
                  +facts: List<&2, Comparison>) -> List<&2, Match>:
  match matches:
    case Nil{}: Nil{}
    case Con{Match{bindings, evidence}, rest}:
      matching_facts(facts, premise, bindings, evidence, match_premise(rest, premise, facts))

def prove_premises(premises: List<&2, Comparison>, matches: List<&2, Match>,
                   +facts: List<&2, Comparison>) -> Maybe<&2, Match>:
  match premises matches:
    case _ Nil{}: None{}
    case Nil{} Con{found, _}: Some{found}
    case Con{premise, rest} Con{first, others}:
      prove_premises(rest, match_premise(Con{first, others}, premise, facts), facts)

type Certificate is Data:
  NativeProof{source: String, premises: List<&2, C.Statement>, goal: C.Statement, steps: List<&2, Search.Step>}
  LeanApplication{name: String, arguments: List<&2, Argument>}

type Application is Data:
  Application{certificate: Certificate, reverse: Bool,
              bindings: List<&2, Binding>, evidence: List<&2, Use>}

def planned_application(plan: Search.Plan, source: String, facts: List<&2, C.Statement>, goal: C.Statement, reverse: Bool,
                        bindings: List<&2, Binding>, evidence: List<&2, Use>) -> Maybe<&2, Application>:
  match plan:
    case Search.Unresolved{}: None{}
    case Search.Solved{steps}:
      Some{Application{NativeProof{source, facts, goal, steps}, reverse, bindings, evidence}}

def certify(origin: Origin, sequent: Sequent, reverse: Bool,
            bindings: List<&2, Binding>, evidence: List<&2, Use>) -> Maybe<&2, Application>:
  match origin sequent:
    case Native{source, _} Sequent{+premises, Comparison{Equal{}, C.Statement{line, +left, +right}}}:
      +facts = equalities(premises)
      planned_application(Search.plan(facts, left, right), source, facts, C.Statement{line, left, right}, reverse, bindings, evidence)
    case Native{_, _} _: None{}
    case LeanFact{name, arguments, _} _:
      Some{Application{LeanApplication{name, arguments}, reverse, bindings, evidence}}

def found_application(found: Maybe<&2, Match>, origin: Origin, sequent: Sequent,
                       reverse: Bool) -> Maybe<&2, Application>:
  match found:
    case None{}: None{}
    case Some{Match{bindings, evidence}}:
      certify(origin, sequent, reverse, bindings, List.reverse(&2, Use, evidence))

def apply_match(found: Maybe<&2, List<&2, Binding>>, origin: Origin,
                sequent: Sequent, facts: List<&2, Comparison>, reverse: Bool) -> Maybe<&2, Application>:
  match found sequent:
    case None{} _: None{}
    case Some{bindings} Sequent{+premises, target}:
      found_application(prove_premises(premises, [Match{bindings, Nil{}}], facts),
        origin, Sequent{premises, target}, reverse)

def usable(origin: Origin, amount: Bool) -> Bool:
  match origin amount:
    case Native{_, False{}} True{}: False{}
    case Native{_, _} _: True{}
    case LeanFact{_, _, reading} _: Bool.not(Bool.xor(reading, amount))

def attempt_usable(eligible: Bool, origin: Origin, sequent: Sequent, goal: Comparison,
                   facts: List<&2, Comparison>, +reverse: Bool) -> Maybe<&2, Application>:
  match eligible sequent:
    case False{} _: None{}
    case True{} Sequent{premises, +target}:
      apply_match(unify_comparison(target, goal, reverse, Nil{}), origin, Sequent{premises, target}, facts, reverse)

def attempt(candidate: Candidate, goal: Comparison, facts: List<&2, Comparison>,
            reverse: Bool, amount: Bool) -> Maybe<&2, Application>:
  match candidate:
    case Candidate{+origin, sequent}: attempt_usable(usable(origin, amount), origin, sequent, goal, facts, reverse)

def prefer(first: Maybe<&2, Application>, second: Maybe<&2, Application>) -> Maybe<&2, Application>:
  match first:
    case None{}: second
    case Some{application}: Some{application}

def find(lemmas: List<&2, Candidate>, found: Maybe<&2, Application>,
         +goal: Comparison, +facts: List<&2, Comparison>, +amount: Bool) -> Maybe<&2, Application>:
  match lemmas found:
    case _ Some{application}: Some{application}
    case Nil{} None{}: None{}
    case Con{+candidate, rest} None{}:
      find(rest, prefer(attempt(candidate, goal, facts, False{}, amount), attempt(candidate, goal, facts, True{}, amount)),
        goal, facts, amount)
