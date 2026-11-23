import Base
import ../../../../inventions/n/bend/CanonicalAmounts.bend as Amounts
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ../../../../inventions/n/bend/Canonical.bend as C
import ../../../../inventions/n/bend/CanonicalSearch.bend as Search
import ../../../../inventions/n/bend/CanonicalLean.bend as Lean
import ../../../../inventions/n/bend/main.bend as CLI

# Unit turns of named positive bases become signed additive log coordinates.
def coordinates(terms: List<&2, C.Term>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: Nil{}
    case Con{C.Spin{base, forward, "τ", False{}}, rest}:
      Con{C.Spin{"ε", forward, base, False{}}, coordinates(rest)}
    case _: []

def unit_turns(terms: List<&2, C.Term>) -> List<&2, C.Term>:
  match terms:
    case Nil{}: Nil{}
    case Con{C.Spin{_, forward, name, _}, rest}:
      Con{C.Spin{name, forward, "τ", False{}}, unit_turns(rest)}

type Choice is Data:
  Choice{label: C.Term, expansion: List<&2, C.Term>}

def signed(+name: String, +expansion: List<&2, C.Term>, tail: List<&2, Choice>) -> List<&2, Choice>:
  Con{Choice{C.Spin{"ε", True{}, name, False{}}, expansion},
    Con{Choice{C.Spin{"ε", False{}, name, False{}}, Search.reversed(expansion)}, tail}}

type Query is Data:
  Query{facts: List<&2, C.Statement>, choices: List<&2, Choice>}

def add_column(valid: Bool, prepared: Maybe<&2, Query>, line: Nat, +name: String,
               +value: List<&2, C.Term>) -> Maybe<&2, Query>:
  match valid prepared:
    case True{} Some{Query{facts, choices}}:
      Some{Query{Con{C.Statement{line, value, [C.Spin{"ε", True{}, name, False{}}]}, facts},
                 signed(name, value, choices)}}
    case _ _: None{}

def prepare(rows: List<&2, C.Statement>, +target: String, +known: String) -> Maybe<&2, Query>:
  match rows:
    case Nil{}: Some{Query{[], signed(known, [C.Spin{"ε", True{}, known, False{}}], [])}}
    case Con{C.Statement{line, +left, Con{C.Spin{+name, True{}, "τ", False{}}, Nil{}}}, rest}:
      +value = coordinates(left)
      add_column({Bool.not(String.eq(name, target) || String.eq(name, known)) &&
                  Nat.is_eq(List.length(&2, C.Term, value), List.length(&2, C.Term, left)) : Bool},
                 prepare(rest, target, known), line, name, value)
    case _: None{}

# Enumerate signed multisets by length, with repetitions. Precheck the expanded
# residual, then ask the ordinary backward search to prove each matching goal.
def proof_result(plan: Search.Plan, chosen: List<&2, C.Term>) -> Maybe<&2, List<&2, C.Term>>:
  match plan:
    case Search.Solved{_}: Some{List.reverse(&2, C.Term, chosen)}
    case _: None{}

def check_candidate(matches: Bool, facts: List<&2, C.Statement>, target: List<&2, C.Term>,
                    +chosen: List<&2, C.Term>) -> Maybe<&2, List<&2, C.Term>>:
  match matches:
    case True{}: proof_result(Search.plan(facts, chosen, target), chosen)
    case False{}: None{}

def first(found: Maybe<&2, List<&2, C.Term>>, other: Maybe<&2, List<&2, C.Term>>) -> Maybe<&2, List<&2, C.Term>>:
  match found:
    case Some{answer}: Some{answer}
    case None{}: other

def exact(+length: Nat, options: List<&2, Choice>, +facts: List<&2, C.Statement>,
          +target: List<&2, C.Term>, +chosen: List<&2, C.Term>,
          +expanded: List<&2, C.Term>) -> Maybe<&2, List<&2, C.Term>>:
  match length options:
    case 0n _: check_candidate(List.is_empty(&2, C.Term, Search.residual(expanded, target)), facts, target, chosen)
    case _ Nil{}: None{}
    case 1n+shorter Con{Choice{+label, +expansion}, +tail}:
      first(exact(shorter, Con{Choice{label, expansion}, tail}, facts, target,
               Con{label, chosen}, List.append(&2, C.Term, expansion, expanded)),
               exact(length, tail, facts, target, chosen, expanded))

def shortest(+limit: Nat, +options: List<&2, Choice>, +facts: List<&2, C.Statement>,
             +target: List<&2, C.Term>) -> Maybe<&2, List<&2, C.Term>>:
  match limit:
    case 0n: exact(0n, options, facts, target, [], [])
    case 1n+smaller:
      first(shortest(smaller, options, facts, target), exact(limit, options, facts, target, [], []))

def report(found: Maybe<&2, List<&2, C.Term>>, target: List<&2, C.Term>) -> IO(Unit):
  match found:
    case Some{answer}: IO.print(Lean.source_line(unit_turns(answer), unit_turns(target)))
    case None{}: IO.die(Unit, 1, "no expression within the requested length")

def start(distinct: Bool, query: Maybe<&2, Query>, target: String, limit: Nat) -> IO(Unit):
  match distinct query:
    case True{} Some{Query{facts, options}}:
      +goal = {[C.Spin{"ε", True{}, target, False{}}] : List<&2, C.Term>}
      report(shortest(limit, options, facts, goal), goal)
    case _ _: IO.die(Unit, 2, "expected independent observables and an unobserved target")

def compiled(doc: C.Compilation, +target: String, +known: String, limit: Nat) -> IO(Unit):
  match doc:
    case C.Compiled{Con{C.Scope{rows}, Nil{}}, _, _}:
      start(Bool.not(String.eq(target, known)), prepare(rows, target, known), target, limit)
    case _: IO.die(Unit, 2, "expected one N scope of unit-turn decompositions")

def search(file: String, target: String, known: String, bound: Maybe<&2, Nat>) -> IO(Unit):
  match bound:
    case Some{n}:
      do IO<Unit>:
        bytes : Bytes.Bytes <- CLI.read_all_bytes(file)
        compiled(C.compile(bytes), target, known, n)
    case None{}: IO.die(Unit, 2, "bound must be a natural number")

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{file, Con{target, Con{known, Con{bound, Nil{}}}}}:
      search(file, target, known, Amounts.decimal(bound, Some{0n}))
    case _: IO.die(Unit, 2, "usage: FindCharacter.bend DECOMPOSITIONS.n TARGET KNOWN LENGTH")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
