import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-kit-files@0.2.0.0/files.bend as Fs
import ./Read.bend as R
import ./Emit.bend as E

type ReadState is Type:
  RS{done: Bool, file: File, rem: U32, acc: Bytes.Bytes}

def read_chunk_got(got_zero: Bool, +rem_after: U32, f2: File, acc: Bytes.Bytes, chunk: Bytes.Bytes) -> ReadState:
  match got_zero:
    case True{}:
      RS{True{}, f2, 0, acc}
    case False{}:
      RS{U32.is_eq(rem_after, 0), f2, rem_after, Bytes.append(acc, chunk)}

def read_chunk_len(+rem: U32, f2: File, acc: Bytes.Bytes, clen: Bytes.Bytes & U32) -> IO(ReadState):
  match clen:
    case Tuple{chunk2, +got}:
      IO.pure(ReadState, read_chunk_got(U32.is_eq(got, 0), (rem - U32.min(got, rem) : U32), f2, acc, chunk2))

def read_chunk_res(+rem: U32, acc: Bytes.Bytes, pair: File & Result<&1, &1, U32 & String, Bytes.Bytes>) -> IO(ReadState):
  match pair:
    case Tuple{f2, Fail{_}}:
      do IO<ReadState>:
        File.close(f2)
        IO.die(ReadState, 1, "cannot read input file")
    case Tuple{f2, Done{chunk}}:
      read_chunk_len(rem, f2, acc, Bytes.length(chunk))

def read_chunks(fuel: Nat, st: ReadState) -> IO(Bytes.Bytes):
  match fuel st:
    case _ RS{True{}, f, _, acc}:
      do IO<Bytes.Bytes>:
        File.close(f)
        return acc
    case 0n RS{False{}, f, _, acc}:
      do IO<Bytes.Bytes>:
        File.close(f)
        return acc
    case 1n+fp RS{False{}, f, +rem, acc}:
      do IO<Bytes.Bytes>:
        pair : File & Result<&1, &1, U32 & String, Bytes.Bytes> <- Fs.read_bytes(f, rem)
        st2 : ReadState <- read_chunk_res(rem, acc, pair)
        out : Bytes.Bytes <- read_chunks(fp, st2)
        return out

def read_sized(r: File & Result<&1, &1, U32 & String, U32>) -> IO(Bytes.Bytes):
  (f, res) = r
  match res:
    case Fail{_}:
      do IO<Bytes.Bytes>:
        File.close(f)
        IO.die(Bytes.Bytes, 1, "cannot stat input file")
    case Done{+n}:
      read_chunks(4096n, RS{U32.is_eq(n, 0), f, n, Bytes.new(0)})

def read_all_bytes(path: String) -> IO(Bytes.Bytes):
  do IO<Bytes.Bytes>:
    f : File <- IO.try(File, File.open(Fs.path.normalize(path), "r"))
    r : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    b : Bytes.Bytes <- read_sized(r)
    return b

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

def report_transpile(path: String, s: R.Summary, out_opt: Maybe<&2, String>) -> IO(Unit):
  match s:
    case R.Sum{_, 1n+_, 0n, vs}:
      emit_target(out_opt, E.Emit.lean_output(path, vs))
    case R.Sum{_, 0n, 0n, _}:
      IO.die(Unit, 1, "cannot transpile empty FTN file")
    case R.Sum{txt, h, 1n+bp, _}:
      do IO<Unit>:
        IO.print_err(txt ++ Nat.show(h) ++ " hold, " ++ Nat.show(1n+bp) ++ " rejected")
        IO.die(Unit, 1, "")

def run_check(path: String) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    report_check(R.Read.bytes(raw))

def run_transpile(+path: String, out_opt: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    report_transpile(path, R.Read.bytes(raw), out_opt)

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
