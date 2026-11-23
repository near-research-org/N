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

type Path is Data:
  Path{left: List<&2, C.Term>, right: List<&2, C.Term>,
       expanded: List<&2, String>, history: List<&2, Step>}

def residual(left: List<&2, C.Term>, right: List<&2, C.Term>) -> List<&2, C.Term>:
  balance(reversed(right), balance(left, Nil{}))

def make_path(applicable: Bool, +name: String, +expansion: List<&2, C.Term>,
              +path: Path, line: Nat, reverse: Bool) -> Maybe<&2, Path>:
  match applicable path:
    case True{} Path{left, right, expanded, history}:
      +a = substitute(left, name, expansion)
      +b = substitute(right, name, expansion)
      Some{Path{a, b, Con{name, expanded}, Con{Step{line, reverse, a, b}, history}}}
    case _ _: None{}

def already_expanded(path: Path, name: String) -> Bool:
  match path:
    case Path{_, _, expanded, _}: List.contains(~String, ~String.eq, expanded, name)

def attempt(pattern: List<&2, C.Term>, +expansion: List<&2, C.Term>, +path: Path,
            remaining: List<&2, C.Term>, line: Nat, reverse: Bool) -> Maybe<&2, Path>:
  match pattern:
    case Con{C.Spin{"ε", True{}, +name, False{}}, Nil{}}:
      make_path({Bool.not(String.eq(name, "τ") || String.eq(name, "ε") || already_expanded(path, name)) &&
        epsilon_terms(expansion) && has_amount(remaining, name) : Bool},
        name, expansion, path, line, reverse)
    case _: None{}

def prepend_path(path: Maybe<&2, Path>, rest: List<&2, Path>) -> List<&2, Path>:
  match path:
    case None{}: rest
    case Some{found}: Con{found, rest}

def candidates(facts: List<&2, C.Statement>, +path: Path,
               +remaining: List<&2, C.Term>, tail: List<&2, Path>) -> List<&2, Path>:
  match facts:
    case Nil{}: tail
    case Con{C.Statement{+line, +a, +b}, rest}:
      prepend_path(attempt(a, b, path, remaining, line, False{}),
        prepend_path(attempt(b, a, path, remaining, line, True{}), candidates(rest, path, remaining, tail)))

def expand_path(+facts: List<&2, C.Statement>, +path: Path, tail: List<&2, Path>) -> List<&2, Path>:
  match path:
    case Path{left, right, _, _}: candidates(facts, path, residual(left, right), tail)

def expand_all(frontier: List<&2, Path>, +facts: List<&2, C.Statement>) -> List<&2, Path>:
  match frontier:
    case Nil{}: Nil{}
    case Con{path, rest}: expand_path(facts, path, expand_all(rest, facts))

def term_key(term: C.Term) -> String:
  match term:
    case C.Spin{_, forward, amount, _}: Bool.pick(String, forward, "+", "-") ++ amount

def term_order(a: C.Term, b: C.Term) -> Bool:
  String.is_le(term_key(a), term_key(b))

# The remaining choices depend on the net coefficients and the names
# already expanded. Equivalent paths can share the same search state.
def path_key(path: Path) -> String:
  match path:
    case Path{left, right, expanded, _}:
      String.join(List.sort(~String, ~String.is_le, expanded), ",") ++ "|" ++
        C.terms_json(List.sort(~C.Term, ~term_order, residual(left, right)))

def deduplicate(paths: List<&2, Path>, +seen: List<&2, String>) -> List<&2, Path>:
  match paths:
    case Nil{}: Nil{}
    case Con{+path, rest}:
      +key = path_key(path)
      +already = List.contains(~String, ~String.eq, seen, key)
      prepend_path(Bool.pick(Maybe<&2, Path>, already, None{}, Some{path}),
        deduplicate(rest, Bool.pick(List<&2, String>, already, seen, Con{key, seen})))

def close_path(path: Path) -> Plan:
  match path:
    case Path{left, right, _, history}:
      Bool.pick(Plan, List.is_empty(&2, C.Term, residual(left, right)),
        Solved{List.reverse(&2, Step, history)}, Unresolved{})

def first_solution(paths: List<&2, Path>, pending: Plan) -> Plan:
  match paths pending:
    case _ Solved{steps}: Solved{steps}
    case Nil{} Unresolved{}: Unresolved{}
    case Con{path, rest} Unresolved{}: first_solution(rest, close_path(path))

def eligible_name(terms: List<&2, C.Term>, +names: List<&2, String>) -> List<&2, String>:
  match terms:
    case Con{C.Spin{"ε", True{}, +name, False{}}, Nil{}}:
      Bool.pick(List<&2, String>, {String.eq(name, "τ") || String.eq(name, "ε") ||
        List.contains(~String, ~String.eq, names, name) : Bool}, names, Con{name, names})
    case _: names

def scope_names(facts: List<&2, C.Statement>, names: List<&2, String>) -> List<&2, String>:
  match facts:
    case Nil{}: names
    case Con{C.Statement{_, a, b}, rest}: scope_names(rest, eligible_name(a, eligible_name(b, names)))

def search_layers(fuel: Nat, frontier: List<&2, Path>, pending: Plan,
                  +facts: List<&2, C.Statement>) -> Plan:
  match fuel frontier pending:
    case _ _ Solved{steps}: Solved{steps}
    case _ Nil{} Unresolved{}: Unresolved{}
    case 0n _ Unresolved{}: Unresolved{}
    case 1n+remaining Con{head, tail} Unresolved{}:
      +next = deduplicate(expand_all(Con{head, tail}, facts), Nil{})
      search_layers(remaining, next, first_solution(next, Unresolved{}), facts)

def start_search(valid: Bool, +facts: List<&2, C.Statement>, left: List<&2, C.Term>, right: List<&2, C.Term>) -> Plan:
  match valid:
    case False{}: Unresolved{}
    case True{}:
      +root = {Path{left, right, Nil{}, Nil{}} : Path}
      # Each step expands a previously unused name, so the scope bounds the path.
      search_layers(List.length(&2, String, scope_names(facts, Nil{})), [root], close_path(root), facts)

def plan(facts: List<&2, C.Statement>, +left: List<&2, C.Term>, +right: List<&2, C.Term>) -> Plan:
  start_search({epsilon_terms(left) && epsilon_terms(right) : Bool}, facts, left, right)
