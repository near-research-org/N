import Base
import ./Read.bend as R

def got(r: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(List<&2, U32>):
  (f, res) = r
  do IO<List<&2, U32>>:
    File.close(f)
    xs : List<&2, U32> <- IO.pass(List<&2, U32>, res)
    return xs

def sized(r: File & Result<&1, &1, U32 & String, U32>) -> IO(List<&2, U32>):
  (f, res) = r
  match res:
    case Fail{e}:
      IO.die(List<&2, U32>, 1, "cannot read the file")
    case Done{n}:
      IO.bind(File & Result<&1, &1, U32 & String, List<&2, U32>>, List<&2, U32>, File.read_bytes(f, n), got)

def read_all(path: String) -> IO(List<&2, U32>):
  do IO<List<&2, U32>>:
    f : File <- IO.try(File, File.open(path, "r"))
    r : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    xs : List<&2, U32> <- sized(r)
    return xs

def nats(xs: List<&2, U32>) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, t}:
      U32.to_nat(x) <> nats(t)

def report(r: R.Report) -> IO(Unit):
  match r:
    case R.Report{t, h, f}:
      match f:
        case 0n:
          IO.print(t ++ Nat.show(h) ++ " hold")
        case 1n+g:
          do IO<Unit>:
            IO.print(t ++ Nat.show(h) ++ " hold, " ++ Nat.show(1n+g) ++ " do not")
            IO.die(Unit, 1, "")

def go(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.die(Unit, 2, "usage: n FILE.n")
    case Con{p, _}:
      do IO<Unit>:
        bs : List<&2, U32> <- read_all(p)
        report(R.Read.file(nats(bs)))

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
