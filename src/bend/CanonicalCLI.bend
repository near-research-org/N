import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-kit-files@0.1.0.0/files.bend as Fs
import ./main.bend as Frontend
import ./Canonical.bend as C
import ./ChatDisplay.bend as Chat
import ./NativeIO.bend as Host

def output_text(destination: Maybe<&2, String>, text: String) -> IO(Unit):
  match destination:
    case None{}: IO.write(text)
    case Some{path}: IO.try(Unit, Host.atomic_write(path, text))

def source_usage(command: String) -> String:
  "usage: n " ++ command ++ " SOURCE.n [-o OUTPUT]"

def check_source(info: Result<&1, &1, U32 & String, Fs.Info>, path: String) -> IO(Unit):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}: IO.pure(Unit, Unit{})
    case _: IO.die(Unit, 2, "Not a source file: " ++ path)

def check_alias(same: Bool) -> IO(Unit):
  match same:
    case True{}: IO.die(Unit, 2, "The output path must differ from the source path.")
    case False{}: IO.pure(Unit, Unit{})

def check_destination(+source: String, destination: Maybe<&2, String>) -> IO(Unit):
  match destination:
    case None{}: IO.pure(Unit, Unit{})
    case Some{path}:
      do IO<Unit>:
        same : Bool <- Host.same_file(source, path)
        check_alias(same)

def validate_paths(+source: String, destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(source)
    _ : Unit <- check_source(info, source)
    check_destination(source, destination)

def read_string(path: String) -> IO(String):
  do IO<String>:
    bytes : Bytes.Bytes <- Frontend.read_all_bytes(path)
    return Bytes.to_string(bytes)

def decoded_text(decoded: C.UTFState) -> String:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}: String.reverse(reversed)
    case _: ""

def read_unicode_file(path: String) -> IO(String):
  do IO<String>:
    text : String <- read_string(path)
    return decoded_text(C.utf_go(text, C.UTF{True{}, 0, 0, 0, ""}))

def with_imports(+ir: String, +imports: String) -> String:
  Bool.pick(String, String.eq(String.trim(imports), "{}"), ir,
    "{\"imports\":" ++ String.trim(imports) ++ "," ++ String.drop(ir, 1n))

def compile_result(entry: String, +stage: String, records: String, destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- Frontend.run_transpile(entry, Some{stage ++ "/compiled.json"})
    ir : String <- read_unicode_file(stage ++ "/compiled.json")
    output_text(destination, with_imports(ir, records))

def finish_link(status: Result<&1, &1, U32 & String, String>, +stage: String,
                destination: Maybe<&2, String>) -> IO(Unit):
  match status:
    case Fail{(code, message)}: IO.die(Unit, code, message)
    case Done{_}:
      do IO<Unit>:
        entry : String <- read_unicode_file(stage ++ "/entry")
        records : String <- read_unicode_file(stage ++ "/records.json")
        compile_result(String.trim_end(entry), stage, records, destination)

def package_binary(status: Result<&1, &1, U32 & String, String>) -> IO(String):
  match status:
    case Done{path}: IO.pure(String, String.trim_end(path))
    case Fail{(_, message)}: IO.die(String, 2, message)

def package_args(root: String, source: String, stage: String) -> String:
  String.join(Con{"link", Con{root, Con{source, Con{stage, Con{"explicit", Nil{}}}}}},
    SCon{Chr{31}, SNil{}})

def link_with_root(+root: String, source: String, +stage: String, destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    built : Result<&1, &1, U32 & String, String> <-
      Host.run(root ++ "/src/bin/n-build", "PackageImports.bend", "", "", 120000)
    binary : String <- package_binary(built)
    status : Result<&1, &1, U32 & String, String> <-
      Host.run(binary, package_args(root, source, stage), "", "", 120000)
    finish_link(status, stage, destination)

def stage_imports(source: String, stage: String, destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    root : String <- IO.try(String, IO.get_env("N_ROOT"))
    link_with_root(root, source, stage, destination)

def compile_module(has_imports: Bool, source: String, stage: String, destination: Maybe<&2, String>) -> IO(Unit):
  match has_imports:
    case True{}: stage_imports(source, stage, destination)
    case False{}: compile_result(source, stage, "{}", destination)

def stage_compile(has_imports: Bool, source: String, destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    stage : String <- IO.try(String, IO.get_env("N_STAGE"))
    compile_module(has_imports, source, stage, destination)

def render_compile(+source: String, +destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- validate_paths(source, destination)
    raw : String <- read_string(source)
    stage_compile(String.starts_with(String.trim_start(raw), "from"), source, destination)

def render_chat(+source: String, +destination: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- validate_paths(source, destination)
    text : String <- Chat.render(source)
    output_text(destination, text)

def show_usage(to_stdout: Bool, usage: String) -> IO(Unit):
  match to_stdout:
    case True{}: IO.print(usage)
    case False{}: IO.die(Unit, 2, usage)

def run_source_command(command: String, source: String, destination: Maybe<&2, String>) -> IO(Unit):
  match command:
    case "chat": render_chat(source, destination)
    case _: render_compile(source, destination)

type SourceArgs is Data:
  SourceArgs{source: String, destination: Maybe<&2, String>}
  Help{}
  Invalid{}

def equals_output(+source: String, +flag: String) -> SourceArgs:
  Bool.pick(SourceArgs, String.starts_with(flag, "--output="),
    SourceArgs{source, Some{String.drop(flag, 9n)}}, Invalid{})

def parse_source_args(args: List<String>) -> SourceArgs:
  match args:
    case Con{"-h", Nil{}}: Help{}
    case Con{"--help", Nil{}}: Help{}
    case Con{source, Nil{}}: SourceArgs{source, None{}}
    case Con{source, Con{"-o", Con{output, Nil{}}}}: SourceArgs{source, Some{output}}
    case Con{source, Con{"--output", Con{output, Nil{}}}}: SourceArgs{source, Some{output}}
    case Con{"-o", Con{output, Con{source, Nil{}}}}: SourceArgs{source, Some{output}}
    case Con{"--output", Con{output, Con{source, Nil{}}}}: SourceArgs{source, Some{output}}
    case Con{source, Con{flag, Nil{}}}: equals_output(source, flag)
    case _: Invalid{}

def dispatch_source(+command: String, args: SourceArgs) -> IO(Unit):
  match args:
    case Help{}: show_usage(True{}, source_usage(command))
    case SourceArgs{source, destination}: run_source_command(command, source, destination)
    case Invalid{}: show_usage(False{}, source_usage(command))

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"compile", rest}: dispatch_source("compile", parse_source_args(rest))
    case Con{"chat", rest}: dispatch_source("chat", parse_source_args(rest))
    case _: IO.die(Unit, 2, "expected compile or chat")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
