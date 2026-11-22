import Base
import ./Canonical.bend as C
import ./MathReport.bend as Report
import ./CanonicalMath.bend as M

def forward(base: String, name: String) -> C.Term:
  C.Spin{base, True{}, name, False{}}

def output(result: Result<&2, &2, String, Report.Report>) -> IO(Unit):
  match result:
    case Done{Report.Report{_, text}}: IO.write(text)
    case Fail{message}: IO.die(Unit, 2, message)

def demo(mode: String) -> List<&2, C.Scope>:
  match mode:
    case "square": [C.Scope{[
      C.Statement{1n, [forward("A", "τ")], [forward("ε", "r")]},
      C.Statement{2n, [forward("A", "r")], [forward("ε", "a")]}
    ]}]
    case "division": [C.Scope{[
      C.Statement{1n, [forward("A", "τ")], [forward("ε", "b")]},
      C.Statement{2n, [forward("A", "q")], [forward("ε", "a")]}
    ]}]
    case "product": [C.Scope{[
      C.Statement{1n, [forward("A", "τ")], [forward("ε", "a")]},
      C.Statement{2n, [forward("A", "b")], [forward("ε", "c")]}
    ]}]
    case _: [C.Scope{[C.Statement{1n, [forward("ε", "h"), forward("ε", "h")], [forward("ε", "τ")]}]}]

def execute(scopes: List<&2, C.Scope>, options: Result<&2, &2, String, Report.Options>) -> IO(Unit):
  match options:
    case Done{opts}: output(Report.report(scopes, opts))
    case Fail{message}: IO.die(Unit, 2, message)

def run(args: List<String>) -> IO(Unit):
  match args:
    case Con{mode, rest}: execute(demo(mode), Report.parse(rest, Done{Report.initial(True{})}))
    case Nil{}: execute(demo(""), Done{Report.initial(True{})})

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
