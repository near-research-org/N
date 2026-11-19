import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-kit-files@0.1.0.0/files.bend as Fs
import ./Canonical.bend as C
import ./CanonicalLean.bend as L
import ./LeanBindings.bend as Bindings
import ./ConjectureMarker.bend as Marker
import ./TypedMain.bend as Typed
import ./main.bend as CLI

def read(path: String) -> IO(String):
  do IO<String>:
    raw : Bytes.Bytes <- CLI.read_all_bytes(path)
    return Bytes.to_string(raw)

def record_mode(fields: List<&2, String>) -> String:
  match fields:
    case Con{_, Con{mode, _}}: mode
    case _: ""

def mode(row: String) -> String:
  record_mode(String.split(row, '\t'))

def regular(info: Result<&1, &1, U32 & String, Fs.Info>) -> Bool:
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}: True{}
    case _: False{}

def mode_with_scope(scoped: Bool, +source: String) -> IO(String):
  match scoped:
    case True{}:
      do IO<String>:
        data : String <- read(source ++ ".scope")
        return mode(Typed.record_line(String.lines(data)))
    case False{}:
      do IO<String>:
        older : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(source ++ ".order")
        return Bool.pick(String, regular(older), "scoped", "")

def scope_mode(+source: String) -> IO(String):
  do IO<String>:
    info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(source ++ ".scope")
    mode_with_scope(regular(info), source)

def goal_state(state: C.UTFState, path: String) -> IO(Unit):
  match state:
    case C.UTF{True{}, 0, _, _, _}:
      IO.print(Bool.pick(String, Marker.active(Marker.decoded_goals(path, state)), "goal", "declaration"))
    case _: IO.die(Unit, 1, "input is not valid UTF-8")

def goal_file(+path: String) -> IO(Unit):
  do IO<Unit>:
    bytes : String <- read(path)
    goal_state(C.utf_go(bytes, C.UTF{True{}, 0, 0, 0, ""}), path)

def emit_typed(options: List<&2, L.Option>, source: String, output: String, namespace: String) -> IO(Unit):
  match options:
    case Nil{}: Typed.emit_file(source, output, namespace, True{})
    case Con{L.Option{"--namespace", override}, tail}: emit_typed(tail, source, output, override)
    case Con{L.Option{"--interpretation", "real"}, tail}: emit_typed(tail, source, output, namespace)
    case _: IO.die(Unit, 2, "Typed scopes preserve their input domains and accept only a namespace override.")

def normalized_binding(duplicate: Bool, value: Maybe<&2, String>, key: String,
                       options: List<&2, L.Option>) -> List<&2, L.Option>:
  match duplicate value:
    case True{} _: [L.Option{"invalid", "Duplicate binding."}]
    case False{} Some{literal}: Con{L.Option{key, literal}, options}
    case _ _: [L.Option{"invalid", "Bindings accept exact numbers, fractions, e, or pi. A denominator cannot be zero."}]

def prepare_option(binding: Bool, +key: String, value: String, +options: List<&2, L.Option>) -> List<&2, L.Option>:
  match binding:
    case True{}: normalized_binding(Bool.not(String.is_empty(L.setting(key, options, ""))),
      Bindings.normalize(value), key, options)
    case False{}: Con{L.Option{key, value}, options}

def prepare_options(options: List<&2, L.Option>) -> List<&2, L.Option>:
  match options:
    case Nil{}: Nil{}
    case Con{L.Option{+key, value}, rest}:
      prepare_option(String.starts_with(key, "--bind="), key, value, prepare_options(rest))

def emit(kind: String, +source: String, output: String, options: List<&2, L.Option>) -> IO(Unit):
  match kind:
    case "typed": emit_typed(options, source, output, L.path_namespace(source))
    case _: CLI.read_scoped_source_for_bridge(source, Some{output}, prepare_options(options))

def emit_file(+source: String, output: String, args: List<String>) -> IO(Unit):
  do IO<Unit>:
    kind : String <- scope_mode(source)
    emit(kind, source, output, L.parse_options(args))

def import_kind(kind: String, row: String, path: String) -> IO(Unit):
  match kind:
    case "typed": Typed.import_row(row, path)
    case _: CLI.import_records([row], Some{path})

def import_row(+kind: String, +row: String, path: String) -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- import_kind(kind, row, path)
    IO.print(kind)

def import_loaded(+row: String, output: String) -> IO(Unit):
  import_row(mode(row), row, output)

def import_file(record: String, output: String) -> IO(Unit):
  do IO<Unit>:
    data : String <- read(record)
    import_loaded(Typed.record_line(String.lines(data)), output)

def inspect_companions(+path: String) -> IO(Unit):
  do IO<Unit>:
    scope : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".scope")
    _ : Bool <- CLI.check_companion(scope, path ++ ".scope", "N scope 1\n")
    order : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".order")
    _ : Bool <- CLI.check_companion(order, path ++ ".order", "N order 1\n")
    return Unit{}

def records(rows: List<&2, String>, +prefix: String) -> List<&2, String>:
  match rows:
    case Nil{}: Nil{}
    case Con{+row, tail}:
      +rest = records(tail, prefix)
      Bool.pick(List<&2, String>, String.starts_with(row, prefix),
        Con{String.drop(row, String.length(prefix)), rest}, rest)

def seek_record(rows: List<&2, String>, output: String) -> IO(Unit):
  match rows:
    case Con{row, Nil{}}: CLI.write_all(output, row ++ "\n")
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
        _ : Unit <- CLI.write_all(counts, totals)
        CLI.write_all(output, String.join(records(rows, "NEXTRACT\t"), "\n") ++ "\n")

def catalog_rows(+rows: List<&2, String>, output: String, counts: String) -> IO(Unit):
  +totals = catalog_counts(records(rows, "NEXTRACT_COUNT\t"),
    records(rows, "NEXTRACT_MATHLIB\t"), records(rows, "NEXTRACT_TYPED\t"))
  write_catalog(String.is_empty(totals), totals, rows, output, counts)

def catalog(log: String, output: String, counts: String) -> IO(Unit):
  do IO<Unit>:
    data : String <- read(log)
    catalog_rows(String.lines(data), output, counts)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"goal", Con{file, Nil{}}}: goal_file(file)
    case Con{"scope", Con{file, Nil{}}}:
      do IO<Unit>:
        kind : String <- scope_mode(file)
        IO.print(kind)
    case Con{"emit", Con{source, Con{output, options}}}: emit_file(source, output, options)
    case Con{"import", Con{record, Con{output, Nil{}}}}: import_file(record, output)
    case Con{"companions", Con{output, Nil{}}}: inspect_companions(output)
    case Con{"extracted", Con{log, Con{output, Nil{}}}}: extracted(log, output)
    case Con{"extract-command", Con{name, Nil{}}}: command("#n_extract", name)
    case Con{"catalog-command", Con{path, Nil{}}}: command("#n_extract_mathlib", path)
    case Con{"catalog", Con{log, Con{output, Con{counts, Nil{}}}}}: catalog(log, output, counts)
    case _: IO.die(Unit, 2, "invalid internal Lean bridge command")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
