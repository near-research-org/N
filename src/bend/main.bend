import Base
import bend-kit-files@0.2.0.0/files.bend as Fs
import ./Read.bend as R
import ./Emit.bend as E

def read_done(r: File & Result<&1, &1, U32 & String, String>) -> IO(String):
  (f, res) = r
  do IO<String>:
    File.close(f)
    s : String <- IO.pass(String, res)
    return s

def read_sized(r: File & Result<&1, &1, U32 & String, U32>) -> IO(String):
  (f, res) = r
  match res:
    case Fail{_}:
      do IO<String>:
        File.close(f)
        IO.die(String, 1, "cannot stat input file")
    case Done{n}:
      IO.bind(File & Result<&1, &1, U32 & String, String>, String, File.read(f, n), read_done)

def read_all(path: String) -> IO(String):
  do IO<String>:
    f : File <- IO.try(File, File.open(Fs.path.normalize(path), "r"))
    r : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    s : String <- read_sized(r)
    return s

def write_done(r: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (f, res) = r
  do IO<Unit>:
    File.close(f)
    u : Unit <- IO.pass(Unit, res)
    return u

def write_all(path: String, content: String) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open(Fs.path.normalize(path), "w"))
    r : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, content)
    u : Unit <- write_done(r)
    return u

def report_check(s: R.Summary) -> IO(Unit):
  match s:
    case R.Sum{txt, 1n+hp, 0n, _}:
      IO.print(txt ++ Nat.show(1n+hp) ++ " hold")
    case R.Sum{_, 0n, 0n, _}:
      do IO<Unit>:
        IO.print("0 hold (empty FTN file)")
        IO.die(Unit, 1, "")
    case R.Sum{txt, h, 1n+bp, _}:
      do IO<Unit>:
        IO.print(txt ++ Nat.show(h) ++ " hold, " ++ Nat.show(1n+bp) ++ " rejected")
        IO.die(Unit, 1, "")

def emit_target(out_opt: Maybe<&2, String>, lean_src: String) -> IO(Unit):
  match out_opt:
    case None{}:
      IO.write(lean_src)
    case Some{out_path}:
      write_all(out_path, lean_src)

def report_transpile(s: R.Summary, out_opt: Maybe<&2, String>) -> IO(Unit):
  match s:
    case R.Sum{_, 1n+_, 0n, vs}:
      emit_target(out_opt, E.Emit.lean_file(vs))
    case R.Sum{_, 0n, 0n, _}:
      IO.die(Unit, 1, "cannot transpile empty FTN file")
    case R.Sum{txt, h, 1n+bp, _}:
      do IO<Unit>:
        IO.print_err(txt ++ Nat.show(h) ++ " hold, " ++ Nat.show(1n+bp) ++ " rejected")
        IO.die(Unit, 1, "")

def run_check(path: String) -> IO(Unit):
  do IO<Unit>:
    src : String <- read_all(path)
    report_check(R.Read.file(src))

def run_transpile(path: String, out_opt: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    src : String <- read_all(path)
    report_transpile(R.Read.file(src), out_opt)

def dispatch_shorthand(is_flag: Bool, path: String) -> IO(Unit):
  match is_flag:
    case True{}:
      IO.die(Unit, 2, "usage: bend main.bend [check FILE.n | transpile FILE.n [OUT.lean]]")
    case False{}:
      run_check(path)

def dispatch_mode(is_check: Bool, is_transpile: Bool, +cmd: String, rest: List<String>) -> IO(Unit):
  match is_check is_transpile rest:
    case True{} False{} Con{p, Nil{}}:
      run_check(p)
    case False{} True{} Con{p, Nil{}}:
      run_transpile(p, None{})
    case False{} True{} Con{p, Con{out_path, Nil{}}}:
      run_transpile(p, Some{out_path})
    case False{} False{} Nil{}:
      dispatch_shorthand(String.starts_with(cmd, "-"), cmd)
    case _ _ _:
      IO.die(Unit, 2, "usage: bend main.bend [check FILE.n | transpile FILE.n [OUT.lean]]")

def go(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.die(Unit, 2, "usage: bend main.bend [check FILE.n | transpile FILE.n [OUT.lean]]")
    case Con{+cmd, rest}:
      dispatch_mode(String.eq(cmd, "check"), String.eq(cmd, "transpile"), cmd, rest)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
