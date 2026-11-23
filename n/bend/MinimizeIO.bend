import Base
import bend-kit-files@0.1.0.0/files.bend as Fs
import bend-net-json@0.3.0.0/json.bend as Json
import ./Canonical.bend as C
import ./NativeIO.bend as Host
import ./MinimizeArgs.bend as Opt

type Context is Data:
  Context{root: String, wrapper: String, executable: String, work: String, packages: String}

type Entry is Data:
  Entry{path: String, stage: String, imports: String}

def decode(st: C.UTFState) -> IO(String):
  match st:
    case C.UTF{True{}, 0, _, _, reversed}: IO.pure(String, String.reverse(reversed))
    case _: IO.die(String, 2, "input is not valid UTF-8")

def bytes_text(bytes: List<&2, U32>) -> String:
  match bytes:
    case Nil{}: ""
    case Con{byte, rest}: SCon{Chr{byte}, bytes_text(rest)}

def read_chunk(data: File & Result<&1, &1, U32 & String, List<&2, U32>>, state: C.UTFState,
                next: File -> C.UTFState -> IO(String)) -> IO(String):
  (f, result) = data
  match result:
    case Done{Nil{}}:
      do IO<String>:
        File.close(f)
        decode(state)
    case Done{bytes}: next(f, C.utf_go(bytes_text(bytes), state))
    case Fail{(_, message)}:
      do IO<String>:
        File.close(f)
        IO.die(String, 2, message)

def read_go(fuel: Nat, file: File, state: C.UTFState) -> IO(String):
  match fuel:
    case 0n:
      do IO<String>:
        File.close(file)
        IO.die(String, 2, "input exceeded the read limit")
    case 1n+rest:
      do IO<String>:
        data : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(file, 65536)
        read_chunk(data, state, read_go(rest))

def read(path: String) -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open(path, "r"))
    read_go(4096n, f, C.UTF{True{}, 0, 0, 0, ""})

def args(items: List<&2, String>) -> String:
  String.join(items, Char.show(Chr{31}))

def regular(found: Result<&1, &1, U32 & String, Fs.Info>) -> Bool:
  match found:
    case Done{Fs.Info{Fs.Regular{}, _, _}}: True{}
    case _: False{}

def exists(path: String) -> IO(Bool):
  do IO<Bool>:
    info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path)
    return regular(info)

def different(same: Bool, message: String) -> IO(Unit):
  match same:
    case True{}: IO.die(Unit, 2, message)
    case False{}: IO.pure(Unit, Unit{})

def check_output(+source: String, output: String, incumbent: String) -> IO(Unit):
  match output:
    case "": IO.pure(Unit, Unit{})
    case +output:
      do IO<Unit>:
        same : Bool <- Host.same_file(source, output)
        different(same, "The output path must differ from the source path.")
        sidecar : Bool <- Host.same_file(source ++ ".scope", output)
        different(sidecar, "The certificate output must differ from the source and its scope metadata.")
        prior : Bool <- Host.same_file(incumbent, output)
        different(prior, "The certificate output must differ from the incumbent.")

def write(output: String, text: String) -> IO(Unit):
  match output:
    case "": IO.pure(Unit, Unit{})
    case output: IO.try(Unit, Host.atomic_write(output, text))

def write_file(path: String, text: String) -> IO(Unit):
  IO.try(Unit, Host.atomic_write(path, text))

def object(fields: List<&2, Sigma<&2, &2, String, _ => Json.Val>>) -> Json.Val:
  Json.Obj{Map.from_list(&2, Json.Val, fields)}

def emit_status(ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.die(Unit, 1, "")

def report(+json: String, ok: Bool) -> IO(Unit):
  do IO<Unit>:
    IO.print(json)
    emit_status(ok)

def failure(res: Result<&1, &1, U32 & String, String>) -> IO(String):
  match res:
    case Done{out}: IO.pure(String, out)
    case Fail{(_, message)}: IO.die(String, 2, String.trim(message))

def link(ctx: Context, source: String, timeout: U32) -> IO(Entry):
  match ctx:
    case Context{root, _, _, work, package_exe}:
      +stage = work ++ "/packages"
      do IO<Entry>:
        result : Result<&1, &1, U32 & String, String> <- Host.run(package_exe,
          args(["link", root, source, stage, "explicit"]), "", "", timeout)
        _ : String <- failure(result)
        entry : String <- read(stage ++ "/entry")
        imports : String <- read(stage ++ "/records.json")
        return Entry{String.trim(entry), stage, String.trim(imports)}

def annotate(ctx: Context, +stage: String, +certificate: String, +steps: String) -> IO(String):
  match ctx:
    case Context{_, _, _, _, package_exe}:
      +arguments = Bool.pick(List<&2, String>, String.is_empty(steps),
        ["annotate", stage, certificate], ["annotate", stage, certificate, steps])
      do IO<String>:
        result : Result<&1, &1, U32 & String, String> <- Host.run(package_exe,
          args(arguments), "", "", 0)
        _ : String <- failure(result)
        read(certificate)
