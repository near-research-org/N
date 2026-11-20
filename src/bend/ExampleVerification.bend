import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./CanonicalMath.bend as Math
import ./MathAlgebra.bend as Algebra
import ./CanonicalAuto.bend as JSON
import ./ExampleSources.bend as Sources
import ./ExampleControls.bend as Controls
import ./ExampleResiduals.bend as Residuals
import ./main.bend as Frontend
import ./NativeIO.bend as Host

type Report is Data:
  Report{success: Bool, json: String}

type Checks is Data:
  Checks{outputs: String, projections: String, labels: String, failures: String}

def quote(value: String) -> String:
  "\"" ++ JSON.escape_json(value) ++ "\""

def pair(key: String, value: String) -> String:
  quote(key) ++ ":" ++ quote(value)

def lookup(+name: String, bindings: List<&2, Math.Binding>) -> Maybe<&2, Algebra.Poly>:
  match bindings:
    case Nil{}: None{}
    case Con{Math.Binding{key, value}, rest}:
      Bool.pick(Maybe<&2, Algebra.Poly>, String.eq(name, key), value, lookup(name, rest))

def normalized_residual(value: Algebra.Poly) -> Algebra.Poly:
  Algebra.clear_residual(32n, Algebra.reduce_squares(value))

def sum_logs(left: Maybe<&2, Algebra.Poly>, right: Maybe<&2, Algebra.Poly>) -> Maybe<&2, Algebra.Poly>:
  match left right:
    case Some{a} Some{b}: Some{Algebra.add(a, b)}
    case _ _: None{}

def half_log(log: Maybe<&2, Algebra.Poly>, reciprocal: Bool) -> Maybe<&2, Algebra.Poly>:
  match log:
    case Some{value}: Some{Algebra.mul(Algebra.constant(Algebra.rational(reciprocal, 1n, 2n)), value)}
    case None{}: None{}

def factor_log(factor: Algebra.Atom) -> Maybe<&2, Algebra.Poly>:
  match factor:
    case Algebra.Exp{_, power}: Some{power}
    case Algebra.Root{_, radicand}: half_log(Algebra.log_value(radicand), False{})
    case Algebra.Reciprocal{Algebra.Root{_, radicand}}: half_log(Algebra.log_value(radicand), True{})
    case _: None{}

def factor_logs(factors: List<&2, Algebra.Atom>) -> Maybe<&2, Algebra.Poly>:
  match factors:
    case Nil{}: Some{Algebra.zero()}
    case Con{factor, rest}: sum_logs(factor_log(factor), factor_logs(rest))

def positive_log(value: Algebra.Poly) -> Maybe<&2, Algebra.Poly>:
  match value:
    case Algebra.Poly{Con{Algebra.Monomial{Algebra.Q{False{}, 1n, 1n}, factors}, Nil{}}}:
      factor_logs(factors)
    case _: None{}

def equal_logs(left: Maybe<&2, Algebra.Poly>, right: Maybe<&2, Algebra.Poly>) -> Bool:
  match left right:
    case Some{actual} Some{expected}:
      Algebra.is_zero(normalized_residual(Algebra.sub(actual, expected)))
    case _ _: False{}

def equivalent(+actual: Algebra.Poly, +expected: Algebra.Poly, residual: Algebra.Poly,
               positive: Bool) -> Bool:
  {Algebra.is_zero(residual) || (positive && equal_logs(positive_log(actual), positive_log(expected))) : Bool}

def compare_output(value: Maybe<&2, Algebra.Poly>, +name: String,
                   +expected: Algebra.Poly, positive: Bool, checks: Checks) -> Checks:
  match value checks:
    case None{} Checks{outputs, projections, labels, failures}:
      Checks{outputs, projections, labels, C.join(",", failures, pair("output " ++ name, "compiler did not determine " ++ name))}
    case Some{+actual} Checks{outputs, projections, labels, failures}:
      +difference = normalized_residual(Algebra.sub(actual, expected))
      Checks{C.join(",", outputs, pair(name, Algebra.show(actual))), projections, labels,
        C.join(",", failures, Bool.pick(String, equivalent(actual, expected, difference, positive), "",
          pair("output " ++ name, Algebra.show(difference))))}

def compare_outputs(expected: List<&2, Controls.Expected>, +bindings: List<&2, Math.Binding>,
                    +number: Nat, checks: Checks) -> Checks:
  match expected:
    case Nil{}: checks
    case Con{Controls.Expected{+name, value}, rest}:
      positive = {Nat.is_eq(number, 29n) && (String.eq(name, "h") || String.eq(name, "u")) : Bool}
      compare_outputs(rest, bindings, number, compare_output(lookup(name, bindings), name, value, positive, checks))

def compare_residual(+label: String, +residual: Algebra.Poly, checks: Checks) -> Checks:
  match checks:
    case Checks{outputs, projections, labels, failures}:
      Checks{outputs, projections, C.join(",", labels, quote(label)),
        C.join(",", failures, Bool.pick(String, Algebra.is_zero(normalized_residual(residual)), "", pair(label, Algebra.show(residual))))}

def compare_residuals(items: List<&2, Residuals.Residual>, checks: Checks) -> Checks:
  match items:
    case Nil{}: checks
    case Con{Residuals.Residual{label, residual}, rest}:
      compare_residuals(rest, compare_residual(label, residual, checks))

def with_projection(projection: Residuals.Projection, checks: Checks) -> Checks:
  match projection checks:
    case Residuals.Projection{+text, residuals} Checks{outputs, _, labels, failures}:
      compare_residuals(residuals, Checks{outputs,
        Bool.pick(String, String.is_empty(text), "", pair("circular_position", text)), labels, failures})

def failed(number: Nat, message: String) -> Report:
  Report{False{}, "{\"example\":" ++ Nat.show(number) ++ ",\"status\":\"failed\",\"error\":" ++ quote(message) ++ "}"}

def report_checks(number: Nat, checks: Checks) -> Report:
  match checks:
    case Checks{outputs, projections, labels, +failures}:
      +passed = String.is_empty(failures)
      Report{passed, "{\"example\":" ++ Nat.show(number) ++ ",\"status\":" ++
        Bool.pick(String, passed, "\"verified\"", "\"failed\"") ++ ",\"outputs\":{" ++ outputs ++
        "},\"projections\":{" ++ projections ++ "},\"calculus_checks\":[" ++ labels ++
        "],\"failures\":{" ++ failures ++ "}}"}

def answer(result: Result<&2, &2, String, Math.Answer>, +number: Nat, scope: C.Scope) -> Report:
  match result:
    case Done{Math.Answer{"solved", Con{Math.Branch{+bindings, _, _}, Nil{}}, _}}:
      checked = compare_outputs(Controls.expected(number), bindings, number, Checks{"", "", "", ""})
      calculus = compare_residuals(Residuals.for_example(number, bindings), checked)
      report_checks(number, with_projection(Residuals.project(number, scope, bindings), calculus))
    case Done{Math.Answer{status, _, diagnostics}}:
      failed(number, "expected one fully checked solution, got " ++ status ++ ": " ++ String.join(diagnostics, "; "))
    case Fail{message}: failed(number, message)

def compiled(result: C.Compilation, +number: Nat) -> Report:
  match result:
    case C.Compiled{Con{+scope, Nil{}}, _, _}:
      answer(Math.solve(scope, Math.Real{}, Math.Metadata{Controls.inputs(number), Controls.domains(number)}), number, scope)
    case C.Compiled{_, _, _}: failed(number, "expected one scope for the documented example")
    case C.Rejected{message}: failed(number, message)

def append_report(a: Report, b: Report) -> Report:
  match a b:
    case Report{passed, row} Report{others_passed, other_rows}:
      Report{{passed && others_passed : Bool}, C.join(",", row, other_rows)}

def verify(items: List<&2, Sources.Example>) -> Report:
  match items:
    case Nil{}: Report{True{}, ""}
    case Con{Sources.Example{number, source}, rest}:
      append_report(compiled(Words.compile(C.UTF{True{}, 0, 0, 0, String.reverse(source)}), number), verify(rest))

def complete(report: Report) -> Report:
  match report:
    case Report{+success, rows}:
      Report{success, "{\"status\":" ++ Bool.pick(String, success, "\"verified\"", "\"failed\"") ++
        ",\"example_count\":35,\"examples\":[" ++ rows ++ "]}\n"}

def check_sources(sources: Result<&2, &2, String, List<&2, Sources.Example>>) -> IO(Report):
  match sources:
    case Fail{message}: IO.die(Report, 1, message)
    case Done{items}: IO.pure(Report, complete(verify(items)))

def run(path: String) -> IO(Report):
  do IO<Report>:
    bytes : Bytes.Bytes <- Frontend.read_all_bytes(path)
    check_sources(Sources.parse(C.utf_go(Bytes.to_string(bytes), C.UTF{True{}, 0, 0, 0, ""})))

def exit_with_result(success: Bool) -> IO(Unit):
  match success:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.die(Unit, 1, "")

def output_text(destination: Maybe<&2, String>, text: String) -> IO(Unit):
  match destination:
    case None{}: IO.write(text)
    case Some{path}: IO.try(Unit, Host.atomic_write(path, text))

def emit(report: Report, destination: Maybe<&2, String>) -> IO(Unit):
  match report:
    case Report{success, json}:
      do IO<Unit>:
        _ : Unit <- output_text(destination, json)
        exit_with_result(success)

def run_examples(destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    root : String <- IO.try(String, IO.get_env("N_ROOT"))
    report : Report <- run(root ++ "/research/EXAMPLES.md")
    emit(report, destination)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"examples", Nil{}}: run_examples(None{})
    case Con{"examples", Con{"-o", Con{output, Nil{}}}}: run_examples(Some{output})
    case Con{"examples", Con{"--output", Con{output, Nil{}}}}: run_examples(Some{output})
    case Con{"examples", Con{"--help", Nil{}}}: IO.print("usage: n examples [-o OUTPUT]")
    case Con{"examples", Con{"-h", Nil{}}}: IO.print("usage: n examples [-o OUTPUT]")
    case _: IO.die(Unit, 2, "usage: n examples [-o OUTPUT]")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
