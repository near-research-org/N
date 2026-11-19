# Backward matching of typed equality conclusions with a shared substitution.
import Base
import ./ConjectureMarker.bend as Marker
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./CanonicalTypedImport.bend as Typed
import ./main.bend as CLI
import ./CanonicalLean.bend as L
import ./Canonical.bend as C

import ./SearchTerms.bend as T

def include_index(result: T.Match, index: Nat, rest: List<&2, String>) -> List<&2, String>:
  match result:
    case T.Fits{_}: Con{Nat.show(index), rest}
    case T.Miss{}: rest

def local_arguments(givens: List<&2, Maybe<&2, T.Term>>, +domain: T.Term, +state: T.Match, +index: Nat) -> List<&2, String>:
  match givens:
    case Nil{}: Nil{}
    case Con{Some{ty}, rest}: include_index(T.unify(domain, ty, state), index,
      local_arguments(rest, domain, state, 1n+index))
    case Con{None{}, rest}: local_arguments(rest, domain, state, 1n+index)

def domain_plan(domain: Maybe<&2, T.Term>, givens: List<&2, Maybe<&2, T.Term>>, state: T.Match) -> String:
  match domain:
    case Some{ty}: String.join(local_arguments(givens, ty, state, 0n), ",")
    case None{}: ""

def plans(domains: List<&2, String>, +givens: List<&2, Maybe<&2, T.Term>>, +state: T.Match) -> List<&2, String>:
  match domains:
    case Nil{}: Nil{}
    case Con{"", Nil{}}: Nil{}
    case Con{d, rest}: Con{domain_plan(T.parse(d), givens, state), plans(rest, givens, state)}

def given_terms(domains: List<&2, String>) -> List<&2, Maybe<&2, T.Term>>:
  match domains:
    case Nil{}: Nil{}
    case Con{"", Nil{}}: Nil{}
    case Con{d, rest}: Con{T.parse(d), given_terms(rest)}

def plan(result: T.Match, direction: String, origin: String, domains: String, givens: List<&2, Maybe<&2, T.Term>>,
         tail: List<&2, String>) -> List<&2, String>:
  match result:
    case T.Miss{}: tail
    case T.Fits{bs}: Con{origin ++ "~" ++ direction ++ "~" ++
      String.join(plans(String.split(domains, ';'), givens, T.Fits{bs}), ";"), tail}

def directions(left: Maybe<&2, T.Term>, right: Maybe<&2, T.Term>, +origin: String, +domains: String,
               +x: T.Term, +y: T.Term, +givens: List<&2, Maybe<&2, T.Term>>, tail: List<&2, String>) -> List<&2, String>:
  match left right:
    case Some{+l} Some{+r}:
      plan(T.unify(r, y, T.unify(l, x, T.Fits{Nil{}})), "0", origin, domains, givens,
        plan(T.unify(r, x, T.unify(l, y, T.Fits{Nil{}})), "1", origin, domains, givens, tail))
    case _ _: tail

def safe_directions(valid: Bool, left: String, right: String, codes: String, domains: String,
                    x: T.Term, y: T.Term, givens: List<&2, Maybe<&2, T.Term>>, tail: List<&2, String>) -> List<&2, String>:
  match valid:
    case False{}: tail
    case True{}: directions(T.parse(left), T.parse(right), codes, domains, x, y, givens, tail)

def match_row(fields: List<&2, String>, x: T.Term, y: T.Term, givens: List<&2, Maybe<&2, T.Term>>,
              tail: List<&2, String>) -> List<&2, String>:
  match fields:
    case Con{left, Con{right, Con{domains, Con{SCon{Chr{115}, +codes}, Nil{}}}}}:
      safe_directions(Typed.text_chars(String.split(codes, ',')), left, right, codes, domains, x, y, givens, tail)
    case _: tail

def matches(rows: List<&2, String>, +x: T.Term, +y: T.Term, +givens: List<&2, Maybe<&2, T.Term>>) -> List<&2, String>:
  match rows:
    case Nil{}: Nil{}
    case Con{row, rest}: match_row(String.split(row, '\t'), x, y, givens, matches(rest, x, y, givens))

def query(left: Maybe<&2, T.Term>, right: Maybe<&2, T.Term>, domains: String, rows: List<&2, String>) -> String:
  match left right:
    case Some{x} Some{y}: String.join(matches(rows, x, y, given_terms(String.split(domains, ';'))), "|")
    case _ _: ""

def search(fields: List<&2, String>, rows: List<&2, String>) -> String:
  match fields:
    case Con{left, Con{right, Con{domains, Con{_, Nil{}}}}}: query(T.parse(left), T.parse(right), domains, rows)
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
