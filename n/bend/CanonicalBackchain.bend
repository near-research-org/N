# Discover missing premises by working backward from a concrete comparison.
import Base
import ./Canonical.bend as C
import ./CanonicalAmounts.bend as Amounts
import ./CanonicalLemmaSearch.bend as L

type Rule is Data:
  Rule{goal: L.Comparison, name: String, arguments: List<&2, L.Argument>,
       reverse: Bool, bindings: List<&2, L.Binding>, premises: List<&2, L.Comparison>}

type Step is Data:
  Step{line: Nat, rule: Rule, evidence: List<&2, L.Use>}

type Proof is Data:
  Proof{steps: List<&2, Step>, result: L.Use}

def normalized_amount(amount: String) -> String:
  Amounts.encode(Amounts.normalize(Amounts.value(amount)))

def spin_key(term: C.Term) -> String:
  match term:
    case C.Spin{base, forward, amount, unit}:
      base ++ Bool.pick(String, forward, "+", "-") ++
        Bool.pick(String, unit, "#", normalized_amount(amount))

def side_key(terms: List<&2, C.Term>) -> String:
  match terms:
    case Nil{}: ""
    case Con{term, rest}: spin_key(term) ++ "|" ++ side_key(rest)

def mark(relation: L.Relation) -> String:
  match relation:
    case L.Equal{}: "="
    case L.Strict{}: "<"
    case L.Weak{}: "~"
    case L.Apart{}: "#"
    case L.NotStrict{}: "?"
    case L.NotWeak{}: "%"

def relation_key(goal: L.Comparison) -> String:
  match goal:
    case L.Comparison{relation, C.Statement{_, left, right}}: side_key(left) ++ mark(relation) ++ side_key(right)
    case L.Either{_, p, q}: "or(" ++ relation_key(p) ++ "," ++ relation_key(q) ++ ")"

def key(goal: L.Comparison) -> String:
  relation_key(L.normal_order(goal))

def key(goal: L.Comparison) -> String:
  relation_key(L.normal_order(goal))

def insert_key(+item: String, +set: List<&2, String>) -> List<&2, String>:
  Bool.pick(List<&2, String>, List.contains(~String, ~String.eq, set, item), set, Con{item, set})

def keep_amount(expr: Amounts.Expr, base: String, forward: Bool, set: List<&2, String>) -> List<&2, String>:
  insert_key(side_key([C.Spin{base, forward, Amounts.encode(expr), False{}}]), set)

def amount_sides(expr: Amounts.Expr, +base: String, +forward: Bool, set: List<&2, String>) -> List<&2, String>:
  match expr:
    case Amounts.Add{+left, +right}:
      keep_amount(Amounts.Add{left, right}, base, forward, amount_sides(left, base, forward, amount_sides(right, base, forward, set)))
    case Amounts.Mul{+left, +right}:
      keep_amount(Amounts.Mul{left, right}, base, forward, amount_sides(left, base, forward, amount_sides(right, base, forward, set)))
    case Amounts.Inv{+input}: keep_amount(Amounts.Inv{input}, base, forward, amount_sides(input, base, forward, set))
    case Amounts.Pow{+input, exponent}:
      keep_amount(Amounts.Pow{input, exponent}, base, forward, amount_sides(input, base, forward, set))
    case _: keep_amount(expr, base, forward, set)

def term_sides(terms: List<&2, C.Term>, set: List<&2, String>) -> List<&2, String>:
  match terms:
    case Nil{}: set
    case Con{C.Spin{base, forward, amount, _}, rest}:
      amount_sides(Amounts.normalize(Amounts.value(amount)), base, forward, term_sides(rest, set))

def add_side(+terms: List<&2, C.Term>, set: List<&2, String>) -> List<&2, String>:
  insert_key(side_key(terms), term_sides(terms, set))

def formula_sides(goal: L.Comparison, set: List<&2, String>) -> List<&2, String>:
  match goal:
    case L.Comparison{_, C.Statement{_, left, right}}: add_side(left, add_side(right, set))
    case L.Either{+line, +p, +q}: insert_key(key(L.Either{line, p, q}), formula_sides(p, formula_sides(q, set)))

def scope_sides(comparisons: List<&2, L.Comparison>, set: List<&2, String>) -> List<&2, String>:
  match comparisons:
    case Nil{}: set
    case Con{goal, rest}: scope_sides(rest, formula_sides(goal, set))

def in_scope(goal: L.Comparison, +sides: List<&2, String>) -> Bool:
  match goal:
    case L.Comparison{_, C.Statement{_, left, right}}:
      {List.contains(~String, ~String.eq, sides, side_key(left)) &&
       List.contains(~String, ~String.eq, sides, side_key(right)) : Bool}
    case L.Either{line, p, q}: List.contains(~String, ~String.eq, sides, key(L.Either{line, p, q}))

def bound_name(+name: String, bindings: List<&2, L.Binding>) -> String:
  match name:
    case "τ": name
    case "ε": name
    case _: L.lookup(bindings, name)

def unary(+input: String, op: String) -> String:
  Bool.pick(String, String.is_empty(input), "", input ++ "." ++ op)

def binary(+left: String, +right: String, op: String) -> String:
  Bool.pick(String, {String.is_empty(left) || String.is_empty(right) : Bool}, "", left ++ "." ++ right ++ "." ++ op)

def scalar(expr: Amounts.Expr, +bindings: List<&2, L.Binding>) -> String:
  match expr:
    case Amounts.Symbol{name}: bound_name(name, bindings)
    case Amounts.Numeral{n}: Nat.show(n)
    case Amounts.Add{a, b}: binary(scalar(a, bindings), scalar(b, bindings), "+")
    case Amounts.Mul{a, b}: binary(scalar(a, bindings), scalar(b, bindings), "*")
    case Amounts.Inv{input}: unary(scalar(input, bindings), "!")
    case Amounts.Pow{input, exponent}: unary(scalar(input, bindings), "^" ++ Nat.show(exponent))

def add_spin(+base: String, forward: Bool, +amount: String, rest: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, List<&2, C.Term>>:
  match rest:
    case None{}: None{}
    case Some{tail}:
      Bool.pick(Maybe<&2, List<&2, C.Term>>, {String.is_empty(base) || String.is_empty(amount) || Amounts.compound(base) : Bool},
        None{}, Some{Con{C.Spin{base, forward, normalized_amount(amount), False{}}, tail}})

def ground_terms(terms: List<&2, C.Term>, +bindings: List<&2, L.Binding>) -> Maybe<&2, List<&2, C.Term>>:
  match terms:
    case Nil{}: Some{Nil{}}
    case Con{C.Spin{base, forward, amount, False{}}, rest}:
      add_spin(bound_name(base, bindings), forward, scalar(Amounts.normalize(Amounts.value(amount)), bindings),
        ground_terms(rest, bindings))
    case _: None{}

def grounded(relation: L.Relation, left: Maybe<&2, List<&2, C.Term>>,
             right: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, L.Comparison>:
  match left right:
    case Some{a} Some{b}: Some{L.Comparison{relation, C.Statement{0n, a, b}}}
    case _ _: None{}

def ground_alternatives(p: Maybe<&2, L.Comparison>, q: Maybe<&2, L.Comparison>) -> Maybe<&2, L.Comparison>:
  match p q:
    case Some{left} Some{right}: Some{L.Either{0n, left, right}}
    case _ _: None{}

def ground(goal: L.Comparison, +bindings: List<&2, L.Binding>) -> Maybe<&2, L.Comparison>:
  match goal:
    case L.Comparison{relation, C.Statement{_, a, b}}:
      grounded(relation, ground_terms(a, bindings), ground_terms(b, bindings))
    case L.Either{_, p, q}: ground_alternatives(ground(p, bindings), ground(q, bindings))

def add_premise(found: Maybe<&2, L.Comparison>, rest: Maybe<&2, List<&2, L.Comparison>>,
                sides: List<&2, String>, target: String) -> Maybe<&2, List<&2, L.Comparison>>:
  match found rest:
    case Some{+goal} Some{tail}:
      Bool.pick(Maybe<&2, List<&2, L.Comparison>>, {in_scope(goal, sides) && Bool.not(String.eq(key(goal), target)) : Bool},
        Some{Con{goal, tail}}, None{})
    case _ _: None{}

def ground_all(goals: List<&2, L.Comparison>, +bindings: List<&2, L.Binding>,
                +sides: List<&2, String>, +target: String) -> Maybe<&2, List<&2, L.Comparison>>:
  match goals:
    case Nil{}: Some{Nil{}}
    case Con{premise, rest}:
      add_premise(ground(premise, bindings), ground_all(rest, bindings, sides, target), sides, target)

def arguments_bound(args: List<&2, L.Argument>, +bindings: List<&2, L.Binding>) -> Bool:
  match args:
    case Nil{}: True{}
    case Con{L.Variable{name}, rest}: {Bool.not(String.is_empty(L.lookup(bindings, name))) && arguments_bound(rest, bindings) : Bool}
    case Con{_, rest}: arguments_bound(rest, bindings)

def add_anchors(matches: List<&2, L.Match>, tail: List<&2, List<&2, L.Binding>>) -> List<&2, List<&2, L.Binding>>:
  match matches:
    case Nil{}: tail
    case Con{L.Match{bindings, _}, rest}: Con{bindings, add_anchors(rest, tail)}

def try_anchor(ready: Maybe<&2, L.Comparison>, premise: L.Comparison, +bindings: List<&2, L.Binding>,
               facts: List<&2, L.Comparison>, tail: List<&2, List<&2, L.Binding>>) -> List<&2, List<&2, L.Binding>>:
  match ready:
    case Some{_}: Con{bindings, tail}
    case None{}: add_anchors(L.matching_facts(facts, premise, bindings, Nil{}, Nil{}), Con{bindings, tail})

def anchor_premise(assignments: List<&2, List<&2, L.Binding>>, +premise: L.Comparison,
                   +facts: List<&2, L.Comparison>) -> List<&2, List<&2, L.Binding>>:
  match assignments:
    case Nil{}: Nil{}
    case Con{+bindings, rest}:
      try_anchor(ground(premise, bindings), premise, bindings, facts, anchor_premise(rest, premise, facts))

# Free variables are grounded by matching a premise to the input facts.
# Unmatched premises can be postponed until a later premise binds their names.
def anchored(premises: List<&2, L.Comparison>, assignments: List<&2, List<&2, L.Binding>>,
             +facts: List<&2, L.Comparison>) -> List<&2, List<&2, L.Binding>>:
  match premises:
    case Nil{}: assignments
    case Con{premise, rest}: anchored(rest, anchor_premise(assignments, premise, facts), facts)

def add_rule(ready: Bool, grounded: Maybe<&2, List<&2, L.Comparison>>, goal: L.Comparison,
             name: String, args: List<&2, L.Argument>, reverse: Bool, bindings: List<&2, L.Binding>,
             tail: List<&2, Rule>) -> List<&2, Rule>:
  match ready grounded:
    case True{} Some{premises}: Con{Rule{goal, name, args, reverse, bindings, premises}, tail}
    case _ _: tail

def rules_with(assignments: List<&2, List<&2, L.Binding>>, +premises: List<&2, L.Comparison>, +goal: L.Comparison,
               +name: String, +args: List<&2, L.Argument>, +reverse: Bool,
               +sides: List<&2, String>, tail: List<&2, Rule>) -> List<&2, Rule>:
  match assignments:
    case Nil{}: tail
    case Con{+bindings, rest}:
      add_rule({arguments_bound(args, bindings) || L.conjunct_projection(args) : Bool}, ground_all(premises, bindings, sides, key(goal)),
        goal, name, args, reverse, bindings, rules_with(rest, premises, goal, name, args, reverse, sides, tail))

def rules_matching(found: Maybe<&2, List<&2, L.Binding>>, +premises: List<&2, L.Comparison>, goal: L.Comparison,
                   name: String, args: List<&2, L.Argument>, reverse: Bool,
                   facts: List<&2, L.Comparison>, sides: List<&2, String>, tail: List<&2, Rule>) -> List<&2, Rule>:
  match found:
    case None{}: tail
    case Some{bindings}: rules_with(anchored(premises, [bindings], facts), premises, goal, name, args, reverse, sides, tail)

def rules_for(library: List<&2, L.Candidate>, +goal: L.Comparison, +reading: Bool,
              +facts: List<&2, L.Comparison>, +sides: List<&2, String>) -> List<&2, Rule>:
  match library:
    case Nil{}: Nil{}
    case Con{L.Candidate{L.LeanFact{+name, +args, amount}, L.Sequent{+premises, +result}}, rest}:
      +tail = rules_for(rest, goal, reading, facts, sides)
      Bool.pick(List<&2, Rule>, Bool.xor(amount, reading), tail,
        rules_matching(L.unify_comparison(result, goal, False{}, Nil{}), premises, goal, name, args, False{}, facts, sides,
          rules_matching(L.unify_comparison(result, goal, True{}, Nil{}), premises, goal, name, args, True{}, facts, sides, tail)))
    case Con{_, rest}: rules_for(rest, goal, reading, facts, sides)

type Fact is Data:
  Fact{key: String, use: L.Use}

def scan_facts(facts: List<&2, Fact>, +wanted: String, found: Maybe<&2, L.Use>) -> Maybe<&2, L.Use>:
  match facts found:
    case _ Some{use}: Some{use}
    case Nil{} _: None{}
    case Con{Fact{name, use}, rest} _:
      scan_facts(rest, wanted, Bool.pick(Maybe<&2, L.Use>, String.eq(name, wanted), Some{use}, None{}))

def find_fact(facts: List<&2, Fact>, wanted: String) -> Maybe<&2, L.Use>:
  scan_facts(facts, wanted, None{})

def given_fact(+formula: L.Comparison, rest: List<&2, Fact>) -> List<&2, Fact>:
  match formula:
    case L.Comparison{L.Equal{}, C.Statement{+line, +a, +b}}:
      Con{Fact{side_key(a) ++ "=" ++ side_key(b), L.Use{line, False{}}},
        Con{Fact{side_key(b) ++ "=" ++ side_key(a), L.Use{line, True{}}}, rest}}
    case L.Comparison{L.Apart{}, C.Statement{+line, +a, +b}}:
      Con{Fact{side_key(a) ++ "#" ++ side_key(b), L.Use{line, False{}}},
        Con{Fact{side_key(b) ++ "#" ++ side_key(a), L.Use{line, True{}}}, rest}}
    case _: Con{Fact{relation_key(formula), L.Use{L.line_of(formula), False{}}}, rest}

def given_facts(comparisons: List<&2, L.Comparison>) -> List<&2, Fact>:
  match comparisons:
    case Nil{}: Nil{}
    case Con{formula, rest}: given_fact(L.normal_order(formula), given_facts(rest))

def add_use(found: Maybe<&2, L.Use>, tail: Maybe<&2, List<&2, L.Use>>) -> Maybe<&2, List<&2, L.Use>>:
  match found tail:
    case Some{head} Some{rest}: Some{Con{head, rest}}
    case _ _: None{}

def prove_premises(premises: List<&2, L.Comparison>, +facts: List<&2, Fact>) -> Maybe<&2, List<&2, L.Use>>:
  match premises:
    case Nil{}: Some{Nil{}}
    case Con{goal, rest}: add_use(find_fact(facts, key(goal)), prove_premises(rest, facts))

type Ledger is Data:
  Ledger{known: List<&2, Fact>, steps: List<&2, Step>, next_line: Nat}

type Resolution is Data:
  Resolution{ledger: Ledger, pending: List<&2, Rule>, changed: Bool}

def discharge_rule(already: Maybe<&2, L.Use>, evidence: Maybe<&2, List<&2, L.Use>>, label: String,
                  rule: Rule, resolution: Resolution) -> Resolution:
  match already evidence resolution:
    case Some{_} _ _: resolution
    case None{} Some{inputs} Resolution{Ledger{known, steps, +line}, pending, _}:
      Resolution{Ledger{Con{Fact{label, L.Use{line, False{}}}, known},
        Con{Step{line, rule, inputs}, steps}, 1n+line}, pending, True{}}
    case None{} None{} Resolution{ledger, pending, changed}:
      Resolution{ledger, Con{rule, pending}, changed}

def discharge_one(rule: Rule, resolution: Resolution) -> Resolution:
  match rule resolution:
    case Rule{+goal, name, args, reverse, bindings, +premises} Resolution{Ledger{+known, steps, line}, pending, changed}:
      +label = key(goal)
      discharge_rule(find_fact(known, label), prove_premises(premises, known), label,
        Rule{goal, name, args, reverse, bindings, premises}, Resolution{Ledger{known, steps, line}, pending, changed})

def discharge(rules: List<&2, Rule>, resolution: Resolution) -> Resolution:
  match rules resolution:
    case Nil{} Resolution{ledger, remaining, changed}: Resolution{ledger, List.reverse(&2, Rule, remaining), changed}
    case Con{rule, rest} _: discharge(rest, discharge_one(rule, resolution))

# Each productive pass takes at least one rule out of the pending list.
def settle(fuel: Nat, resolution: Resolution) -> Resolution:
  match fuel resolution:
    case 1n+remaining Resolution{ledger, rules, True{}}:
      settle(remaining, discharge(rules, Resolution{ledger, Nil{}, False{}}))
    case _ _: resolution

type Queue is Data:
  Queue{todo: List<&2, L.Comparison>, seen: List<&2, String>}

def add_goals(goals: List<&2, L.Comparison>, queue: Queue) -> Queue:
  match goals queue:
    case Nil{} _: queue
    case Con{+goal, rest} Queue{+todo, +seen}:
      +name = key(goal)
      add_goals(rest, Bool.pick(Queue, List.contains(~String, ~String.eq, seen, name),
        Queue{todo, seen}, Queue{Con{goal, todo}, Con{name, seen}}))

def queue_rules(rules: List<&2, Rule>, queue: Queue) -> Queue:
  match rules:
    case Nil{}: queue
    case Con{Rule{_, _, _, _, _, premises}, rest}: queue_rules(rest, add_goals(premises, queue))

def record_inputs(evidence: List<&2, L.Use>, names: List<&2, Nat>) -> List<&2, Nat>:
  match evidence:
    case Nil{}: names
    case Con{L.Use{line, _}, rest}: record_inputs(rest, Con{line, names})

type Selection is Data:
  Selection{needed: List<&2, Nat>, picked: List<&2, Step>}

def take_step(+step: Step, selection: Selection) -> Selection:
  match step selection:
    case Step{+line, rule, +evidence} Selection{+needed, +picked}:
      Bool.pick(Selection, List.contains(~Nat, ~Nat.is_eq, needed, line),
        Selection{record_inputs(evidence, needed), Con{Step{line, rule, evidence}, picked}}, Selection{needed, picked})

def selected_steps(steps: List<&2, Step>, selection: Selection) -> List<&2, Step>:
  match steps selection:
    case Nil{} Selection{_, picked}: picked
    case Con{step, rest} _: selected_steps(rest, take_step(step, selection))

def proof_for(result: L.Use, steps: List<&2, Step>) -> Proof:
  match result:
    case L.Use{+line, reverse}: Proof{selected_steps(steps, Selection{[line], Nil{}}), L.Use{line, reverse}}

type Scope is Data:
  Scope{library: List<&2, L.Candidate>, facts: List<&2, L.Comparison>, sides: List<&2, String>, amount: Bool}

type Agenda is Data:
  Agenda{queue: Queue, resolution: Resolution, result: Maybe<&2, L.Use>}

def agenda(queue: Queue, resolution: Resolution, target: String) -> Agenda:
  match resolution:
    case Resolution{Ledger{+known, steps, line}, pending, changed}:
      Agenda{queue, Resolution{Ledger{known, steps, line}, pending, changed}, find_fact(known, target)}

def visit(rules: List<&2, Rule>, queue: Queue, resolution: Resolution, target: String) -> Agenda:
  match rules resolution:
    case Nil{} _: agenda(queue, resolution, target)
    case Con{+head, +rest} Resolution{ledger, pending, _}:
      +active = List.append(&2, Rule, Con{head, rest}, pending)
      agenda(queue_rules(Con{head, rest}, queue),
        settle(List.length(&2, Rule, active), Resolution{ledger, active, True{}}), target)

def revisit(already: Maybe<&2, L.Use>, scope: Scope, target: String, goal: L.Comparison,
             queue: Queue, resolution: Resolution) -> Agenda:
  match already scope:
    case Some{_} _: agenda(queue, resolution, target)
    case None{} Scope{library, facts, sides, amount}: visit(rules_for(library, goal, amount, facts, sides), queue, resolution, target)

def advance(scope: Scope, target: String, +goal: L.Comparison, queue: Queue, resolution: Resolution) -> Agenda:
  match resolution:
    case Resolution{Ledger{+known, steps, line}, pending, changed}:
      revisit(find_fact(known, key(goal)), scope, target, goal, queue,
        Resolution{Ledger{known, steps, line}, pending, changed})

# Distinct grounded obligations are visited once. They use the original scope's
# sides or their subexpressions. Compound obligations use the disjunctions
# present in the scope. Negated order uses the reversed strict or weak key.
# A cycle never yields a proof without an already proved premise.
def expand(fuel: Nat, +scope: Scope, +target: String, work: Agenda) -> Maybe<&2, Proof>:
  match fuel work:
    case _ Agenda{_, Resolution{Ledger{_, steps, _}, _, _}, Some{use}}: Some{proof_for(use, steps)}
    case 1n+remaining Agenda{Queue{Con{goal, rest}, seen}, resolution, None{}}:
      expand(remaining, scope, target, advance(scope, target, goal, Queue{rest, seen}, resolution))
    case _ _: None{}

def prove(library: List<&2, L.Candidate>, +goal: L.Comparison, +facts: List<&2, L.Comparison>, amount: Bool) -> Maybe<&2, Proof>:
  +target = key(goal)
  +sides = scope_sides(Con{goal, facts}, Nil{})
  +width = List.length(&2, String, sides)
  expand(Nat.mul(4n, Nat.mul(width, width)), Scope{library, facts, sides, amount}, target,
    agenda(Queue{[goal], [target]}, Resolution{Ledger{given_facts(facts), Nil{}, Nat.add(1n, L.line_of(goal))}, Nil{}, False{}}, target))
