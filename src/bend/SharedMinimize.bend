import Base
import bend-net-json@0.3.0.0/json.bend as Json
import ./NativeIO.bend as Host
import ./MinimizeArgs.bend as Opt
import ./MinimizeIO.bend as M
import ./SharedProof.bend as S

def goals(items: List<&2, S.Goal>) -> List<&2, Json.Val>:
  match items:
    case Nil{}: Nil{}
    case Con{S.Goal{line, a, b}, rest}:
      Con{Json.Arr{[Json.Num{Nat.show(line)}, Json.Str{a}, Json.Str{b}]}, goals(rest)}

def joins(items: List<&2, S.Join>) -> List<&2, Json.Val>:
  match items:
    case Nil{}: Nil{}
    case Con{S.Join{S.Edge{a, b}, pivot}, rest}:
      Con{M.object([("claim", Json.Arr{[Json.Str{a}, Json.Str{b}]}), ("pivot", Json.Str{pivot})]), joins(rest)}

def optimal_json(targets: List<&2, S.Goal>, +steps: List<&2, S.Join>) -> String:
  +data = Json.encode(M.object([("status", Json.Str{"optimal"}), ("cost", Json.Num{Nat.show(List.length(&2, S.Join, steps))}),
    ("goals", Json.Arr{goals(targets)}), ("steps", Json.Arr{joins(steps)})]))
  String.drop(String.take(data, Nat.sub(String.length(data), 1n)), 1n)

def worker_report(result: S.Solution, certificate: String) -> IO(Unit):
  match result:
    case S.Unreachable{}: IO.print("\"status\":\"unreachable\"")
    case S.Optimal{targets, steps, proof}:
      do IO<Unit>:
        M.write_file(certificate, proof)
        IO.print(optimal_json(targets, steps))

def solve(problem: Result<&2, &2, String, S.Problem>, certificate: String) -> IO(Unit):
  match problem:
    case Done{parsed}: worker_report(S.solve(parsed), certificate)
    case Fail{message}: IO.die(Unit, 2, message)

def worker(source: String, certificate: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- M.read(source)
    solve(S.parse(text), certificate)

def report_json(data: String, imports: String) -> String:
  "{\"rule\":\"atomic-equality-transitivity\",\"imports\":" ++ imports ++ "," ++ String.trim(data) ++ "}"

def timed_out(imports: String) -> IO(Unit):
  M.report(report_json("\"status\":\"unresolved\",\"diagnostic\":\"Shared proof search or replay timed out.\"", imports), False{})

def checked(ok: Bool, log: String, report: String, output: String, certificate: String) -> IO(Unit):
  match ok:
    case True{}:
      do IO<Unit>:
        text : String <- M.read(certificate)
        M.write(output, text)
        M.report(report, True{})
    case False{}: IO.die(Unit, 2, "Shared proof replay failed: " ++ String.trim(log))

def replay_report(result: Result<&1, &1, U32 & String, String>, output: String, report: String,
                  imports: String, certificate: String) -> IO(Unit):
  match result:
    case Done{+log}: checked(String.contains(log, "'nShared' does not depend on any axioms"), log, report, output, certificate)
    case Fail{(124, _)}: timed_out(imports)
    case Fail{(_, message)}: IO.die(Unit, 2, "Shared proof replay failed: " ++ String.trim(message))

def replay(has_proof: Bool, before_deadline: Bool, remaining: Nat, ctx: M.Context, +entry: M.Entry,
           data: String, output: String, +certificate: String) -> IO(Unit):
  match has_proof before_deadline ctx entry:
    case False{} _ _ M.Entry{_, _, imports}: M.report(report_json(data, imports), False{})
    case True{} False{} _ M.Entry{_, _, imports}: timed_out(imports)
    case True{} True{} M.Context{root, wrapper, _, _, _} M.Entry{_, _, +imports}:
      do IO<Unit>:
        result : Result<&1, &1, U32 & String, String> <- Host.run(wrapper,
          M.args(["--lean-compress", root, certificate]), "", "", Opt.timeout_ms(remaining))
        replay_report(result, output, report_json(data, imports), imports, certificate)

def after_worker(result: Result<&1, &1, U32 & String, String>, ctx: M.Context, +entry: M.Entry, +deadline: Nat,
                 output: String, +certificate: String) -> IO(Unit):
  match result entry:
    case Fail{(124, _)} M.Entry{_, _, imports}: timed_out(imports)
    case Fail{(_, message)} _: IO.die(Unit, 2, String.trim(message))
    case Done{report} _:
      do IO<Unit>:
        found : Bool <- M.exists(certificate)
        +now : Nat <- IO.now()
        replay(found, Nat.is_lt(now, deadline), Nat.sub(deadline, now), ctx, entry, report, output, certificate)

def run_worker(in_time: Bool, remaining: Nat, +ctx: M.Context, +entry: M.Entry, deadline: Nat, output: String) -> IO(Unit):
  match in_time ctx entry:
    case False{} _ M.Entry{_, _, imports}: timed_out(imports)
    case True{} M.Context{_, _, executable, work, _} M.Entry{source, _, _}:
      +certificate = work ++ "/Shared.lean"
      do IO<Unit>:
        result : Result<&1, &1, U32 & String, String> <- Host.run(executable,
          M.args(["--shared-worker", source, certificate]), "", "", Opt.timeout_ms(remaining))
        after_worker(result, ctx, entry, deadline, output, certificate)

def start_run(+ctx: M.Context, +source: String, +output: String, +deadline: Nat) -> IO(Unit):
  do IO<Unit>:
    M.check_output(source, output, "")
    scope : Bool <- M.exists(source ++ ".scope")
    old_scope : Bool <- M.exists(source ++ ".order")
    M.different({scope || old_scope : Bool}, "Shared proof search requires a native N comparison document.")
    entry : M.Entry <- M.link(ctx, source, 0)
    +now : Nat <- IO.now()
    run_worker(Nat.is_lt(now, deadline), Nat.sub(deadline, now), ctx, entry, deadline, output)

def run(duration: Maybe<&2, U32>, ctx: M.Context, source: String, output: String) -> IO(Unit):
  match duration:
    case None{}: IO.die(Unit, 2, "Search time must be positive and finite.")
    case Some{milliseconds}:
      do IO<Unit>:
        start : Nat <- IO.now()
        start_run(ctx, source, output, Nat.add(start, U32.to_nat(milliseconds)))

def handle_arguments(parsed: Result<&2, &2, String, Opt.Args>, ctx: M.Context) -> IO(Unit):
  match parsed:
    case Done{Opt.Args{source, +opts}}:
      run(Opt.duration(Opt.setting(opts, "--seconds", "60")), ctx, source, Opt.setting(opts, "--output", ""))
    case Fail{message}: IO.die(Unit, 2, message)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case ["--shared-worker", source, certificate]: worker(source, certificate)
    case Con{root, Con{wrapper, Con{self, Con{temp, Con{packages, Con{"compress", rest}}}}}}:
      handle_arguments(Opt.parse(rest, False{}), M.Context{root, wrapper, self, temp, packages})
    case _: IO.die(Unit, 2, "Usage: n compress SOURCE.")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
