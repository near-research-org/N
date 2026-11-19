# Search over the signed comparisons in a canonical N scope.
import Base
import ./Canonical.bend as C

type Step is Data:
  Step{line: Nat, reverse: Bool, left: List<&2, C.Term>, right: List<&2, C.Term>}

type Plan is Data:
  Solved{steps: List<&2, Step>}
  Unresolved{}

def epsilon_terms(terms: List<&2, C.Term>) -> Bool:
  match terms:
    case Nil{}: True{}
    case Con{C.Spin{"ε", _, _, False{}}, rest}: epsilon_terms(rest)
    case _: False{}

def has_amount(terms: List<&2, C.Term>, +name: String) -> Bool:
  match terms:
    case Nil{}: False{}
    case Con{C.Spin{_, _, amount, _}, rest}: Bool.or(String.eq(name, amount), has_amount(rest, name))

def reversed(terms: List<&2, C.Term>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: Nil{}
    case Con{C.Spin{base, forward, amount, unit}, rest}:
      Con{C.Spin{base, Bool.not(forward), amount, unit}, reversed(rest)}

def replace_term(matches: Bool, forward: Bool, original: C.Term,
                  expansion: List<&2, C.Term>, rest: List<&2, C.Term>) -> List<&2, C.Term>:
  match matches forward:
    case True{} True{}: List.append(&2, C.Term, expansion, rest)
    case True{} False{}: List.append(&2, C.Term, reversed(expansion), rest)
    case False{} _: Con{original, rest}

def substitute(terms: List<&2, C.Term>, +name: String, +expansion: List<&2, C.Term>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: Nil{}
    case Con{C.Spin{base, +forward, +amount, unit}, rest}:
      replace_term(String.eq(name, amount), forward, C.Spin{base, forward, amount, unit},
        expansion, substitute(rest, name, expansion))

def prepend_found(found: Maybe<&2, List<&2, C.Term>>, term: C.Term) -> Maybe<&2, List<&2, C.Term>>:
  match found:
    case None{}: None{}
    case Some{rest}: Some{Con{term, rest}}

def remove_opposite(remaining: List<&2, C.Term>, +name: String, +forward: Bool) -> Maybe<&2, List<&2, C.Term>>:
  match remaining:
    case Nil{}: None{}
    case Con{C.Spin{base, +sign, +amount, unit}, +rest}:
      Bool.pick(Maybe<&2, List<&2, C.Term>>,
        {String.eq(name, amount) && Bool.xor(forward, sign) : Bool},
        Some{rest}, prepend_found(remove_opposite(rest, name, forward), C.Spin{base, sign, amount, unit}))

def add_balance(canceled: Maybe<&2, List<&2, C.Term>>, original: C.Term,
                remaining: List<&2, C.Term>) -> List<&2, C.Term>:
  match canceled:
    case Some{rest}: rest
    case None{}: Con{original, remaining}

def balance(terms: List<&2, C.Term>, +remaining: List<&2, C.Term>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: remaining
    case Con{C.Spin{base, +forward, +amount, unit}, rest}:
      balance(rest, add_balance(remove_opposite(remaining, amount, forward),
        C.Spin{base, forward, amount, unit}, remaining))

def balanced(left: List<&2, C.Term>, right: List<&2, C.Term>) -> Bool:
  List.is_empty(&2, C.Term, balance(reversed(right), balance(left, Nil{})))

def make_step(applicable: Bool, +name: String, +expansion: List<&2, C.Term>,
              left: List<&2, C.Term>, right: List<&2, C.Term>, line: Nat, reverse: Bool) -> Maybe<&2, Step>:
  match applicable:
    case True{}: Some{Step{line, reverse, substitute(left, name, expansion), substitute(right, name, expansion)}}
    case False{}: None{}

def attempt(pattern: List<&2, C.Term>, +expansion: List<&2, C.Term>, +left: List<&2, C.Term>,
            +right: List<&2, C.Term>, line: Nat, reverse: Bool) -> Maybe<&2, Step>:
  match pattern:
    case Con{C.Spin{"ε", True{}, +name, False{}}, Nil{}}:
      make_step({Bool.not(String.eq(name, "τ") || String.eq(name, "ε")) &&
        epsilon_terms(expansion) && (has_amount(left, name) || has_amount(right, name)) : Bool},
        name, expansion, left, right, line, reverse)
    case _: None{}

def prepend_step(step: Maybe<&2, Step>, rest: List<&2, Step>) -> List<&2, Step>:
  match step:
    case None{}: rest
    case Some{found}: Con{found, rest}

def candidates(facts: List<&2, C.Statement>, +left: List<&2, C.Term>, +right: List<&2, C.Term>) -> List<&2, Step>:
  match facts:
    case Nil{}: Nil{}
    case Con{C.Statement{+line, +a, +b}, rest}:
      prepend_step(attempt(a, b, left, right, line, False{}),
        prepend_step(attempt(b, a, left, right, line, True{}), candidates(rest, left, right)))

def step_balanced(step: Step) -> Bool:
  match step:
    case Step{_, _, left, right}: balanced(left, right)

def first_balanced(steps: List<&2, Step>, pending: Maybe<&2, Step>) -> Maybe<&2, Step>:
  match steps pending:
    case _ Some{step}: Some{step}
    case Nil{} None{}: None{}
    case Con{+step, rest} None{}:
      first_balanced(rest, Bool.pick(Maybe<&2, Step>, step_balanced(step), Some{step}, None{}))

def second_step(first: Step, facts: List<&2, C.Statement>) -> Maybe<&2, Step>:
  match first:
    case Step{_, _, left, right}: first_balanced(candidates(facts, left, right), None{})

def finish_pair(final: Maybe<&2, Step>, first: Step) -> Plan:
  match final:
    case Some{second}: Solved{[first, second]}
    case None{}: Unresolved{}

def find_pair(frontier: List<&2, Step>, +facts: List<&2, C.Statement>, pending: Plan) -> Plan:
  match frontier pending:
    case _ Solved{steps}: Solved{steps}
    case Nil{} Unresolved{}: Unresolved{}
    case Con{+step, rest} Unresolved{}:
      find_pair(rest, facts, finish_pair(second_step(step, facts), step))

def prefer_shortest(single: Maybe<&2, Step>, candidates: List<&2, Step>, facts: List<&2, C.Statement>) -> Plan:
  match single:
    case Some{step}: Solved{[step]}
    case None{}: find_pair(candidates, facts, Unresolved{})

def start_search(valid: Bool, +facts: List<&2, C.Statement>, left: List<&2, C.Term>, right: List<&2, C.Term>) -> Plan:
  match valid:
    case False{}: Unresolved{}
    case True{}:
      +frontier = candidates(facts, left, right)
      prefer_shortest(first_balanced(frontier, None{}), frontier, facts)

def plan(facts: List<&2, C.Statement>, +left: List<&2, C.Term>, +right: List<&2, C.Term>) -> Plan:
  start_search({epsilon_terms(left) && epsilon_terms(right) : Bool}, facts, left, right)
