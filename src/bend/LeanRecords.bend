# Exchange UTF-8 extraction records and Lean command literals.
import Base
import ./NativeIO.bend as Native

def close_result(-A: Type, handle: File, result: Result<&1, &1, U32 & String, A>) -> IO(A):
  do IO<A>:
    File.close(handle)
    IO.pass(A, result)

def finish(-A: Type, pair: File & Result<&1, &1, U32 & String, A>) -> IO(A):
  (handle, result) = pair
  close_result(A, handle, result)

def read_contents(handle: File, size: Result<&1, &1, U32 & String, U32>) -> IO(String):
  match size:
    case Fail{error}: close_result(String, handle, Fail{error})
    case Done{bytes}:
      do IO<String>:
        text : File & Result<&1, &1, U32 & String, String> <- File.read(handle, bytes)
        finish(String, text)

def read_size(pair: File & Result<&1, &1, U32 & String, U32>) -> IO(String):
  (handle, size) = pair
  read_contents(handle, size)

def read(path: String) -> IO(String):
  do IO<String>:
    handle : File <- IO.try(File, File.open(path, "r"))
    size : File & Result<&1, &1, U32 & String, U32> <- File.size(handle)
    read_size(size)

def write(path: String, content: String) -> IO(Unit):
  do IO<Unit>:
    handle : File <- IO.try(File, File.open(path, "w"))
    result : File & Result<&1, &1, U32 & String, Unit> <- File.write(handle, content)
    finish(Unit, result)

def records(rows: List<&2, String>, +prefix: String) -> List<&2, String>:
  match rows:
    case Nil{}: Nil{}
    case Con{+row, tail}:
      +rest = records(tail, prefix)
      Bool.pick(List<&2, String>, String.starts_with(row, prefix),
        Con{String.drop(row, String.length(prefix)), rest}, rest)

def seek_record(rows: List<&2, String>, output: String) -> IO(Unit):
  match rows:
    case Con{row, Nil{}}: write(output, row ++ "\n")
    case _: IO.die(Unit, 1, "Lean did not produce one supported N comparison record.")

def extracted(log: String, output: String) -> IO(Unit):
  do IO<Unit>:
    data : String <- read(log)
    seek_record(records(String.lines(data), "NEXTRACT\t"), output)

def escape_lean(text: String) -> String:
  match text:
    case SNil{}: ""
    case SCon{c, rest}:
      match c:
        case '"': "\\\"" ++ escape_lean(rest)
        case '\\': "\\\\" ++ escape_lean(rest)
        case '\n': "\\n" ++ escape_lean(rest)
        case '\r': "\\r" ++ escape_lean(rest)
        case '\t': "\\t" ++ escape_lean(rest)
        case _: SCon{c, escape_lean(rest)}

def command(verb: String, argument: String) -> IO(Unit):
  IO.print(verb ++ " \"" ++ escape_lean(argument) ++ "\"")

def catalog_totals(origin: List<&2, String>, typed: List<&2, String>) -> String:
  match origin typed:
    case Con{_, Con{exact, Con{total, Nil{}}}} Con{all_typed, Con{mathlib_typed, Con{_, Con{_, Nil{}}}}}:
      String.join([all_typed, mathlib_typed, exact, total], "\n") ++ "\n"
    case _ _: ""

def catalog_counts(counts: List<&2, String>, origin: List<&2, String>, typed: List<&2, String>) -> String:
  match counts origin typed:
    case Con{_, Nil{}} Con{mathlib, Nil{}} Con{terms, Nil{}}:
      catalog_totals(String.split(mathlib, '\t'), String.split(terms, '\t'))
    case _ _ _: ""

def write_catalog(empty: Bool, totals: String, rows: List<&2, String>, output: String, counts: String) -> IO(Unit):
  match empty:
    case True{}: IO.die(Unit, 1, "Lean did not produce the expected Mathlib catalog counts.")
    case False{}:
      do IO<Unit>:
        _ : Unit <- write(counts, totals)
        write(output, String.join(records(rows, "NEXTRACT\t"), "\n") ++ "\n")

def catalog_rows(+rows: List<&2, String>, output: String, counts: String) -> IO(Unit):
  +totals = catalog_counts(records(rows, "NEXTRACT_COUNT\t"),
    records(rows, "NEXTRACT_MATHLIB\t"), records(rows, "NEXTRACT_TYPED\t"))
  write_catalog(String.is_empty(totals), totals, rows, output, counts)

def catalog(log: String, output: String, counts: String) -> IO(Unit):
  do IO<Unit>:
    data : String <- read(log)
    catalog_rows(String.lines(data), output, counts)

def lean_result(result: Result<&1, &1, U32 & String, String>, log: String) -> IO(Unit):
  match result:
    case Done{text}: write(log, text)
    case Fail{(code, text)}:
      do IO<Unit>:
        write(log, text)
        IO.die(Unit, code, "")

def arguments(args: List<String>) -> List<&2, String>:
  match args:
    case Nil{}: Nil{}
    case Con{+one, rest}: Con{one, arguments(rest)}

def checked_lean(valid: Bool, executable: String, cwd: String, paths: String, log: String,
                 +separator: Char, args: List<&2, String>) -> IO(Unit):
  match valid:
    case False{}: IO.die(Unit, 2, "Lean command arguments cannot contain a unit separator.")
    case True{}:
      do IO<Unit>:
        result : Result<&1, &1, U32 & String, String> <- Native.run(executable,
          String.join(args, Char.show(separator)), cwd, paths, 900000)
        lean_result(result, log)

def has_separator(arg: String) -> Bool:
  String.contains(arg, Char.show(Chr{31}))

def run_lean(executable: String, cwd: String, paths: String, log: String, +args: List<&2, String>) -> IO(Unit):
  +separator = {Chr{31} : Char}
  checked_lean(Bool.not(List.any(~&2, ~String, ~has_separator, args)),
    executable, cwd, paths, log, separator, args)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"extracted", Con{log, Con{output, Nil{}}}}: extracted(log, output)
    case Con{"extract-command", Con{name, Nil{}}}: command("#n_extract", name)
    case Con{"catalog-command", Con{path, Nil{}}}: command("#n_extract_mathlib", path)
    case Con{"catalog", Con{log, Con{output, Con{counts, Nil{}}}}}: catalog(log, output, counts)
    case Con{"lean", Con{exe, Con{cwd, Con{paths, Con{log, args}}}}}:
      run_lean(exe, cwd, paths, log, arguments(args))
    case _: IO.die(Unit, 2, "invalid internal Lean extraction command")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
