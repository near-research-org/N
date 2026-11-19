# Backward matching of typed equality conclusions with a shared substitution.
import Base
import ./ConjectureMarker.bend as Marker
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./CanonicalTypedImport.bend as Typed
import ./main.bend as CLI
import ./CanonicalLean.bend as L
import ./Canonical.bend as C

type Term is Data:
  Atom{symbol: String}
  Application{fn: Term, arg: Term}

def parse_tokens(tokens: List<&2, String>, stack: List<&2, Term>) -> Maybe<&2, Term>:
  match tokens stack:
    case Nil{} Con{term, Nil{}}: Some{term}
    case Con{"@", rest} Con{arg, Con{fn, tail}}: parse_tokens(rest, Con{Application{fn, arg}, tail})
    case Con{"@", _} _: None{}
    case Con{token, rest} _: parse_tokens(rest, Con{Atom{token}, stack})
    case _ _: None{}

def parse(text: String) -> Maybe<&2, Term>:
  parse_tokens(String.split(text, ' '), Nil{})

def same(a: Term, b: Term) -> Bool:
  match a b:
    case Atom{x} Atom{y}: String.eq(x, y)
    case Application{f, x} Application{g, y}: {same(f, g) && same(x, y) : Bool}
    case _ _: False{}

type Binding is Data:
  Bound{name: String, value: Term}

type Match is Data:
  Fits{bindings: List<&2, Binding>}
  Miss{}

def bind(remaining: List<&2, Binding>, +name: String, +value: Term, +all: List<&2, Binding>) -> Match:
  match remaining:
    case Nil{}: Fits{Con{Bound{name, value}, all}}
    case Con{Bound{key, known}, rest}:
      Bool.pick(Match, String.eq(key, name), Bool.pick(Match, same(known, value), Fits{all}, Miss{}),
        bind(rest, name, value, all))

def unify(pattern: Term, +actual: Term, state: Match) -> Match:
  match pattern actual state:
    case _ _ Miss{}: Miss{}
    case Atom{SCon{Chr{118}, index}} _ Fits{+bindings}: bind(bindings, index, actual, bindings)
    case Atom{x} Atom{y} Fits{bindings}: Bool.pick(Match, String.eq(x, y), Fits{bindings}, Miss{})
    case Application{p, q} Application{x, y} Fits{bindings}: unify(q, y, unify(p, x, Fits{bindings}))
    case _ _ _: Miss{}

def include_index(result: Match, index: Nat, rest: List<&2, String>) -> List<&2, String>:
  match result:
    case Fits{_}: Con{Nat.show(index), rest}
    case Miss{}: rest

def local_arguments(givens: List<&2, Maybe<&2, Term>>, +domain: Term, +state: Match, +index: Nat) -> List<&2, String>:
  match givens:
    case Nil{}: Nil{}
    case Con{Some{ty}, rest}: include_index(unify(domain, ty, state), index,
      local_arguments(rest, domain, state, 1n+index))
    case Con{None{}, rest}: local_arguments(rest, domain, state, 1n+index)

def domain_plan(domain: Maybe<&2, Term>, givens: List<&2, Maybe<&2, Term>>, state: Match) -> String:
  match domain:
    case Some{ty}: String.join(local_arguments(givens, ty, state, 0n), ",")
    case None{}: ""

def plans(domains: List<&2, String>, +givens: List<&2, Maybe<&2, Term>>, +state: Match) -> List<&2, String>:
  match domains:
    case Nil{}: Nil{}
    case Con{"", Nil{}}: Nil{}
    case Con{d, rest}: Con{domain_plan(parse(d), givens, state), plans(rest, givens, state)}

def given_terms(domains: List<&2, String>) -> List<&2, Maybe<&2, Term>>:
  match domains:
    case Nil{}: Nil{}
    case Con{"", Nil{}}: Nil{}
    case Con{d, rest}: Con{parse(d), given_terms(rest)}

def plan(result: Match, direction: String, origin: String, domains: String, givens: List<&2, Maybe<&2, Term>>,
         tail: List<&2, String>) -> List<&2, String>:
  match result:
    case Miss{}: tail
    case Fits{bs}: Con{origin ++ "~" ++ direction ++ "~" ++
      String.join(plans(String.split(domains, ';'), givens, Fits{bs}), ";"), tail}

def directions(left: Maybe<&2, Term>, right: Maybe<&2, Term>, +origin: String, +domains: String,
               +x: Term, +y: Term, +givens: List<&2, Maybe<&2, Term>>, tail: List<&2, String>) -> List<&2, String>:
  match left right:
    case Some{+l} Some{+r}:
      plan(unify(r, y, unify(l, x, Fits{Nil{}})), "0", origin, domains, givens,
        plan(unify(r, x, unify(l, y, Fits{Nil{}})), "1", origin, domains, givens, tail))
    case _ _: tail

def safe_directions(valid: Bool, left: String, right: String, codes: String, domains: String,
                    x: Term, y: Term, givens: List<&2, Maybe<&2, Term>>, tail: List<&2, String>) -> List<&2, String>:
  match valid:
    case False{}: tail
    case True{}: directions(parse(left), parse(right), codes, domains, x, y, givens, tail)

def match_row(fields: List<&2, String>, x: Term, y: Term, givens: List<&2, Maybe<&2, Term>>,
              tail: List<&2, String>) -> List<&2, String>:
  match fields:
    case Con{left, Con{right, Con{domains, Con{SCon{Chr{115}, +codes}, Nil{}}}}}:
      safe_directions(Typed.text_chars(String.split(codes, ',')), left, right, codes, domains, x, y, givens, tail)
    case _: tail

def matches(rows: List<&2, String>, +x: Term, +y: Term, +givens: List<&2, Maybe<&2, Term>>) -> List<&2, String>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}: match_row(String.split(row, '\t'), x, y, givens, matches(rest, x, y, givens))

def query(left: Maybe<&2, Term>, right: Maybe<&2, Term>, domains: String, rows: List<&2, String>) -> String:
  match left right:
    case Some{x} Some{y}: String.join(matches(rows, x, y, given_terms(String.split(domains, ';'))), "|")
    case _ _: ""

def search(fields: List<&2, String>, rows: List<&2, String>) -> String:
  match fields:
    case Con{left, Con{right, Con{domains, Con{_, Nil{}}}}}: query(parse(left), parse(right), domains, rows)
    case _: ""

def write_search(rows: List<&2, String>, output: String, runtime: String, +namespace: String, required: Bool) -> IO(Unit):
  match rows:
    case Con{goal, rest}: CLI.write_all(output, runtime ++ "\nopen Lean Elab Command in\n" ++
      "set_option maxHeartbeats 8000000 in\nrun_cmd liftTermElabM <| NTypedReplay.certify `" ++
      L.full_namespace(namespace) ++ " " ++ Bool.pick(String, required, "true", "false") ++ " \"" ++
      search(String.split(goal, '\t'), rest) ++ "\"\n")
    case Nil{}: IO.die(Unit, 1, "missing typed search goal")

def decoded_runtime(decoded: C.UTFState, rows: List<&2, String>, output: String, namespace: String, required: Bool) -> IO(Unit):
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}: write_search(rows, output, String.reverse(reversed), namespace, required)
    case _: IO.die(Unit, 1, "invalid checker runtime")

def run_valid(input: String, output: String, runtime: String, namespace: String, required: Bool) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- CLI.read_all_bytes(input)
    support : Bytes.Bytes <- CLI.read_all_bytes(runtime)
    decoded_runtime(C.utf_go(Bytes.to_string(support), C.UTF{True{}, 0, 0, 0, ""}), String.lines(Bytes.to_string(raw)), output, namespace, required)

def checked_namespace(valid: Bool, input: String, output: String, runtime: String, namespace: String, required: Bool) -> IO(Unit):
  match valid:
    case True{}: run_valid(input, output, runtime, namespace, required)
    case False{}: IO.die(Unit, 1, "invalid typed scope namespace")

def run(input: String, output: String, runtime: String, +namespace: String, required: Bool) -> IO(Unit):
  checked_namespace(L.namespace_valid(String.split(namespace, '.')), input, output, runtime, namespace, required)

def source_request(input: String, output: String, runtime: String, +source: String, namespace: String) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- CLI.read_all_bytes(source)
    run(input, output, runtime, namespace, Marker.active(Marker.decoded_goals(source, C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}))))

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{input, Con{output, Con{runtime, Con{+source, Nil{}}}}}:
      source_request(input, output, runtime, source, L.path_namespace(source))
    case Con{input, Con{output, Con{runtime, Con{source, Con{namespace, Nil{}}}}}}:
      source_request(input, output, runtime, source, namespace)
    case _: IO.die(Unit, 2, "expected input, output, checker runtime, source and optional namespace")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
