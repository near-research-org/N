# Stage external imports through the same package linker as canonical compile.
import Base
import ./main.bend as Frontend
import ./MathReport.bend as Math
import ./CanonicalCLI.bend as CLI
import ./NativeIO.bend as Host

def linked(status: Result<&1, &1, U32 & String, String>, stage: String, options: Math.Options) -> IO(Unit):
  match status:
    case Fail{(code, message)}: IO.die(Unit, code, message)
    case Done{_}:
      do IO<Unit>:
        entry : String <- CLI.read_unicode_file(stage ++ "/entry")
        Frontend.parsed_math(Done{options}, String.trim_end(entry))

def stage_math(+root: String, source: String, +stage: String, options: Math.Options) -> IO(Unit):
  do IO<Unit>:
    built : Result<&1, &1, U32 & String, String> <-
      Host.run(root ++ "/src/bin/n-build", "PackageImports.bend", "", "", 120000)
    binary : String <- CLI.package_binary(built)
    status : Result<&1, &1, U32 & String, String> <-
      Host.run(binary, CLI.package_args(root, source, stage), "", "", 120000)
    linked(status, stage, options)

def run_math(imported: Bool, source: String, options: Math.Options) -> IO(Unit):
  match imported:
    case False{}: Frontend.parsed_math(Done{options}, source)
    case True{}:
      do IO<Unit>:
        root : String <- IO.try(String, IO.get_env("N_ROOT"))
        stage : String <- IO.try(String, IO.get_env("N_STAGE"))
        stage_math(root, source, stage, options)

def output_path(options: Math.Options) -> Maybe<&2, String>:
  match options:
    case Math.Options{_, _, _, output, _}: output

def with_options(result: Result<&2, &2, String, Math.Options>, +source: String) -> IO(Unit):
  match result:
    case Fail{message}: IO.die(Unit, 2, message)
    case Done{+options}:
      do IO<Unit>:
        _ : Unit <- CLI.validate_paths(source, output_path(options))
        raw : String <- CLI.read_string(source)
        run_math(String.starts_with(String.trim_start(raw), "from"), source, options)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"explain", Con{source, options}}: with_options(Math.parse(options, Done{Math.initial(False{})}), source)
    case Con{"solve", Con{source, options}}: with_options(Math.parse(options, Done{Math.initial(True{})}), source)
    case _:
      IO.die(Unit, 2, "usage: n explain|solve SOURCE.n [--interpretation real|amount|circle] [--scope INDEX] [--input NAME] [--bind NAME=VALUE] [-o OUTPUT]")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
