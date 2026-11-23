import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes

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

def byte_string(bytes: List<&2, U32>) -> String:
  match bytes:
    case Nil{}:
      ""
    case Con{byte, rest}:
      SCon{Chr{byte}, byte_string(rest)}

def read_chunk_res(+rem: U32, acc: Bytes.Bytes, pair: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(ReadState):
  match pair:
    case Tuple{f2, Fail{_}}:
      do IO<ReadState>:
        File.close(f2)
        IO.die(ReadState, 1, "cannot read input file")
    case Tuple{f2, Done{chunk}}:
      read_chunk_len(rem, f2, acc, Bytes.length(Bytes.from_string(byte_string(chunk))))

def read_complete(complete: Bool, f: File, acc: Bytes.Bytes) -> IO(Bytes.Bytes):
  match complete:
    case True{}:
      do IO<Bytes.Bytes>:
        File.close(f)
        return acc
    case False{}:
      do IO<Bytes.Bytes>:
        File.close(f)
        IO.die(Bytes.Bytes, 1, "input ended before its reported size")

def read_chunks(fuel: Nat, st: ReadState) -> IO(Bytes.Bytes):
  match fuel st:
    case _ RS{True{}, f, rem, acc}:
      read_complete(U32.is_eq(rem, 0), f, acc)
    case 0n RS{False{}, f, _, acc}:
      do IO<Bytes.Bytes>:
        File.close(f)
        IO.die(Bytes.Bytes, 1, "input exceeded the read limit")
    case 1n+fp RS{False{}, f, +rem, acc}:
      do IO<Bytes.Bytes>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, rem)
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
    f : File <- IO.try(File, File.open(path, "r"))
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
    f : File <- IO.try(File, File.open(path, "w"))
    r : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, content)
    u : Unit <- write_done(r)
    return u
