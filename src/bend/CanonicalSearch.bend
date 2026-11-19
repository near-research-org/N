# Search over the signed comparisons in a canonical N scope.
import Base
import ./Canonical.bend as C

type Plan is Data:
  Rewrite{line: Nat, reverse: Bool, left: List<&2, C.Term>, right: List<&2, C.Term>}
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

def canceled(+left: List<&2, C.Term>, +right: List<&2, C.Term>, line: Nat, reverse: Bool) -> Plan:
  Bool.pick(Plan, List.is_empty(&2, C.Term, balance(reversed(right), balance(left, Nil{}))),
    Rewrite{line, reverse, left, right}, Unresolved{})

def check_substitution(applicable: Bool, +name: String, +expansion: List<&2, C.Term>,
                       left: List<&2, C.Term>, right: List<&2, C.Term>, line: Nat, reverse: Bool) -> Plan:
  match applicable:
    case True{}: canceled(substitute(left, name, expansion), substitute(right, name, expansion), line, reverse)
    case False{}: Unresolved{}

def attempt(pattern: List<&2, C.Term>, +expansion: List<&2, C.Term>, +left: List<&2, C.Term>,
            +right: List<&2, C.Term>, line: Nat, reverse: Bool) -> Plan:
  match pattern:
    case Con{C.Spin{"ε", True{}, +name, False{}}, Nil{}}:
      check_substitution({Bool.not(String.eq(name, "τ") || String.eq(name, "ε")) &&
        epsilon_terms(expansion) && (has_amount(left, name) || has_amount(right, name)) : Bool},
        name, expansion, left, right, line, reverse)
    case _: Unresolved{}

def choose(first: Plan, second: Plan) -> Plan:
  match first:
    case Unresolved{}: second
    case Rewrite{line, reverse, left, right}: Rewrite{line, reverse, left, right}

def search(facts: List<&2, C.Statement>, pending: Plan, +left: List<&2, C.Term>, +right: List<&2, C.Term>) -> Plan:
  match facts pending:
    case _ Rewrite{line, reverse, a, b}: Rewrite{line, reverse, a, b}
    case Nil{} Unresolved{}: Unresolved{}
    case Con{C.Statement{+line, +a, +b}, rest} Unresolved{}:
      search(rest, choose(attempt(a, b, left, right, line, False{}),
        attempt(b, a, left, right, line, True{})), left, right)

def plan(facts: List<&2, C.Statement>, +left: List<&2, C.Term>, +right: List<&2, C.Term>) -> Plan:
  Bool.pick(Plan, {epsilon_terms(left) && epsilon_terms(right) : Bool},
    search(facts, Unresolved{}, left, right), Unresolved{})
