# Target for closed positive-real scopes, using their accumulated log amounts.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./SourceIO.bend as FileIO
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words

type Code is Data:
  Ok{bytes: String}
  Bad{why: String}

def op(byte: U32) -> String:
  SCon{Chr{byte}, ""}

def cat(left: Code, right: Code) -> Code:
  match left right:
    case Bad{why} _: Bad{why}
    case _ Bad{why}: Bad{why}
    case Ok{a} Ok{b}: Ok{a ++ b}

def named(byte: U32, name: String) -> String:
  op(byte) ++ name ++ " "

def has(names: List<&2, String>, name: String) -> Bool:
  List.contains(~String, ~String.eq, names, name)

def load(found: Bool, +name: String) -> Code:
  match found:
    case False{}: Bad{"undefined particle operand " ++ name}
    case True{}: Ok{named(2, name)}

def amount(+name: String, names: List<&2, String>) -> Code:
  match name:
    case "τ": Ok{op(1)}
    case _: load(has(names, name), name)

def magnitude(term: C.Term, +names: List<&2, String>) -> Code:
  match term:
    case C.Spin{"ε", _, q, _}: amount(q, names)
    case C.Spin{+b, _, q, _}:
      cat(load(has(names, "@" ++ b), "@" ++ b), cat(amount(q, names), Ok{op(6)}))

def append_term(first: Bool, forward: Bool, value: Code, next: Code) -> Code:
  match first forward:
    case True{} True{}: cat(value, next)
    case True{} False{}: cat(Ok{op(8)}, cat(value, cat(Ok{op(5)}, next)))
    case False{} True{}: cat(value, cat(Ok{op(4)}, next))
    case False{} False{}: cat(value, cat(Ok{op(5)}, next))

def accumulate(terms: List<&2, C.Term>, +names: List<&2, String>, first: Bool) -> Code:
  match terms:
    case Nil{}: Ok{""}
    case Con{C.Spin{b, +forward, q, unit}, rest}:
      append_term(first, forward, magnitude(C.Spin{b, forward, q, unit}, names),
        accumulate(rest, names, False{}))

type Target is Data:
  Bind{slot: String, transform: Code}
  Invalid{why: String}

def destination(rhs: List<&2, C.Term>, +names: List<&2, String>) -> Target:
  match rhs:
    case Con{C.Spin{"ε", True{}, q, _}, Nil{}}: Bind{q, Ok{""}}
    case Con{C.Spin{b, True{}, "τ", _}, Nil{}}: Bind{"@" ++ b, Ok{""}}
    case Con{C.Spin{+b, True{}, q, _}, Nil{}}:
      Bind{q, cat(load(has(names, "@" ++ b), "@" ++ b), Ok{op(7)})}
    case _: Invalid{"expected one forward result term"}

def bindable(+key: String, +names: List<&2, String>) -> Bool:
  +symbol = Bool.pick(String, String.starts_with(key, "@"), String.drop(key, 1n), key)
  Bool.not({has(names, symbol) || has(names, "@" ++ symbol) || String.eq(symbol, "ε") || String.eq(symbol, "τ") : Bool})

type Row is Data:
  Stored{slot: String, bytes: String}
  Error{why: String}

def fresh_row(fresh: Bool, +key: String, +line: Nat, code: Code) -> Row:
  match fresh code:
    case False{} _: Error{"line " ++ Nat.show(line) ++ ": result must be a fresh name"}
    case True{} Bad{why}: Error{"line " ++ Nat.show(line) ++ ": " ++ why}
    case True{} Ok{bytes}: Stored{key, bytes ++ named(3, key)}

def lower_row(target: Target, lhs: List<&2, C.Term>, line: Nat, +names: List<&2, String>) -> Row:
  match target:
    case Invalid{why}: Error{"line " ++ Nat.show(line) ++ ": " ++ why}
    case Bind{+key, transform}:
      fresh_row(bindable(key, names), key, line, cat(accumulate(lhs, names, True{}), transform))

def rows(stmts: List<&2, C.Statement>, previous: Row, +names: List<&2, String>) -> Code:
  match stmts previous:
    case _ Error{why}: Bad{why}
    case Nil{} Stored{_, bytes}: Ok{bytes}
    case Con{C.Statement{line, lhs, rhs}, rest} Stored{+key, bytes}:
      +bound : List<&2, String> = Con{key, names}
      cat(Ok{bytes}, rows(rest, lower_row(destination(rhs, bound), lhs, line, bound), bound))

def output(code: Code, out: String) -> IO(Unit):
  match code:
    case Bad{why}: IO.die(Unit, 1, why)
    case Ok{bytes}: FileIO.write_all(out, "NP" ++ op(1) ++ bytes ++ op(9))

def emit(doc: C.Compilation, out: String) -> IO(Unit):
  match doc:
    case C.Rejected{why}: IO.die(Unit, 1, why)
    case C.Compiled{Con{C.Scope{stmts}, Nil{}}, _, _}: output(rows(stmts, Stored{"", ""}, Nil{}), out)
    case _: IO.die(Unit, 1, "expected one closed arithmetic scope")

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{src, Con{out, Nil{}}}:
      do IO<Unit>:
        raw : Bytes.Bytes <- FileIO.read_all_bytes(src)
        emit(Words.compile(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""})), out)
    case _: IO.die(Unit, 2, "usage: ParticleMain SOURCE.n OUTPUT.npb")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
