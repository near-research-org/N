# Interpret the scope IR from the same native frontend used by compile.
import Base
import bend-net-json@0.3.0.0/json.bend as J
import ./Canonical.bend as C
import ./MathReport.bend as Math
import ./NativeIO.bend as Host

def text(field: Maybe<&2, J.Val>) -> String:
  match field:
    case Some{J.Str{value}}: value
    case Some{J.Num{value}}: value
    case _: ""

def rows(field: Maybe<&2, J.Val>) -> List<&2, J.Val>:
  match field:
    case Some{J.Arr{items}}: items
    case _: Nil{}

def terms(items: List<&2, J.Val>) -> List<&2, C.Term>:
  match items:
    case Nil{}: Nil{}
    case Con{+term, rest}:
      Con{C.Spin{text(J.get(term, "base")), String.eq(text(J.get(term, "direction")), "1"),
        text(J.get(term, "amount")), String.eq(text(J.get(term, "unit")), "τ")}, terms(rest)}

def statements(items: List<&2, J.Val>) -> List<&2, C.Statement>:
  match items:
    case Nil{}: Nil{}
    case Con{+statement, rest}:
      +line = Maybe.default(&2, Nat, Nat.read(text(J.get(statement, "line"))), 0n)
      Con{C.Statement{line, terms(rows(J.get(statement, "lhs"))), terms(rows(J.get(statement, "rhs")))}, statements(rest)}

def scopes(items: List<&2, J.Val>) -> List<&2, C.Scope>:
  match items:
    case Nil{}: Nil{}
    case Con{scope, rest}: Con{C.Scope{statements(rows(J.get(scope, "statements")))}, scopes(rest)}

def exit_status(ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.die(Unit, 1, "")

def write_result(overwrite: Bool, target: String, result: String) -> IO(Unit):
  match overwrite:
    case True{}: IO.die(Unit, 2, "The output path must differ from the source path.")
    case False{}: IO.try(Unit, Host.atomic_write(target, result))

def publish(report: Result<&2, &2, String, Math.Report>, original: String, output: Maybe<&2, String>) -> IO(Unit):
  match report output:
    case Fail{message} _: IO.die(Unit, 2, message)
    case Done{Math.Report{ok, body}} None{}:
      do IO<Unit>:
        IO.write(body)
        exit_status(ok)
    case Done{Math.Report{ok, body}} Some{+target}:
      do IO<Unit>:
        same : Bool <- Host.same_file(original, target)
        write_result(same, target, body)
        exit_status(ok)

def report_scope(typed: Bool, version: String, document: List<&2, C.Scope>, original: String,
                 +options: Math.Options) -> IO(Unit):
  match typed version options:
    case True{} _ _: IO.die(Unit, 2, "Use lean or search to interpret a typed N statement.")
    case False{} "1" Math.Options{_, _, _, output, _}: publish(Math.report(document, options), original, output)
    case _ _ _: IO.die(Unit, 2, "Unsupported canonical scope IR.")

def load(parsed: Maybe<&2, J.Val>, original: String, options: Math.Options) -> IO(Unit):
  match parsed:
    case Some{+value}:
      report_scope(Maybe.is_some(&2, J.Val, J.get(value, "typed_scope")), text(J.get(value, "version")),
        scopes(rows(J.get(value, "scopes"))), original, options)
    case None{}: IO.die(Unit, 2, "Invalid canonical scope IR.")

def with_options(result: Result<&2, &2, String, Math.Options>, original: String, source: String) -> IO(Unit):
  match result:
    case Fail{message}: IO.die(Unit, 2, message)
    case Done{options}:
      do IO<Unit>:
        contents : String <- IO.try(String, Host.read_text(source))
        load(J.parse(contents), original, options)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"explain", Con{original, Con{source, options}}}:
      with_options(Math.parse(options, Done{Math.initial(False{})}), original, source)
    case Con{"solve", Con{original, Con{source, options}}}:
      with_options(Math.parse(options, Done{Math.initial(True{})}), original, source)
    case _: IO.die(Unit, 2, "Expected an N source before the report options.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
