# Materialize a checked Lean structure signature as one canonical N scope.
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-net-json@0.3.0.0/json.bend as J
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./SourceIO.bend as FileIO

type Structure is Data:
  Structure{origin: String, module_name: String, label: String, signature: String, source: String}

def decoded(state: C.UTFState) -> IO(String):
  match state:
    case C.UTF{True{}, 0, _, _, reversed}: IO.pure(String, String.reverse(reversed))
    case _: IO.die(String, 1, "input is not valid UTF-8")

def read(path: String) -> IO(String):
  do IO<String>:
    bytes : Bytes.Bytes <- FileIO.read_all_bytes(path)
    decoded(C.utf_go(Bytes.to_string(bytes), C.UTF{True{}, 0, 0, 0, ""}))

def as_text(value: Maybe<&2, J.Val>) -> String:
  match value:
    case Some{J.Str{text}}: text
    case _: ""

def as_rows(value: Maybe<&2, J.Val>) -> List<&2, J.Val>:
  match value:
    case Some{J.Arr{rows}}: rows
    case _: Nil{}

def slot_label(slot: Maybe<&2, J.Val>) -> String:
  match slot:
    case Some{field}: as_text(J.get(field, "label"))
    case _: ""

def module_parts(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}: True{}
    case Con{part, rest}: {Words.word_name(part) && module_parts(rest) : Bool}

def valid_namespace(+name: String) -> Bool:
  {Bool.not(String.is_empty(name)) && module_parts(String.split(name, '.')) : Bool}

def symbol(name: String) -> String:
  "ε ↑ " ++ name

def line(name: String) -> String:
  symbol(name) ++ "\n"

def parameter_lines(parameters: List<&2, J.Val>, +record: String) -> String:
  match parameters:
    case Nil{}: ""
    case Con{row, rest}:
      +parameter = as_text(J.get(row, "label"))
      line(record ++ ".Parameters." ++ parameter) ++ line(record ++ ".ParameterTypes." ++ parameter) ++
        parameter_lines(rest, record)

def slot_type(slot: Maybe<&2, J.Val>) -> String:
  match slot:
    case Some{field}: as_text(J.get(field, "parameter"))
    case _: ""

def field_type_line(+parameter: String, +record: String, field: String) -> String:
  +type_slot = symbol(record ++ ".FieldTypes." ++ field)
  type_slot ++ Bool.pick(String, String.is_empty(parameter), "", " ≅ " ++ symbol(record ++ ".Parameters." ++ parameter)) ++ "\n"

def field_lines(fields: List<&2, J.Val>, +record: String) -> String:
  match fields:
    case Nil{}: ""
    case Con{+row, rest}:
      +field = slot_label(J.get(row, "slot"))
      +declared = symbol(record ++ ".Fields." ++ field)
      field_type_line(slot_type(J.get(row, "slot")), record, field) ++
        symbol(record ++ ".Recovered." ++ field) ++ " ≅ " ++ declared ++ "\n" ++ field_lines(rest, record)

def source_text(+record: String, parameters: List<&2, J.Val>, fields: List<&2, J.Val>) -> String:
  line(record) ++ parameter_lines(parameters, record) ++
    line(record ++ ".Constructor") ++ field_lines(fields, record) ++
    symbol(record ++ ".Rebuilt") ++ " ≅ " ++ line(record ++ ".Value")

def validated(compiled: C.Compilation, ok: Bool, structure: Structure) -> Maybe<&2, Structure>:
  match compiled ok:
    case C.Compiled{_, _, _} True{}: Some{structure}
    case _ _: None{}

def schema(valid: Bool, origin: String, +modname: String, +label: String, signature: String, +source: String)
    -> Maybe<&2, Structure>:
  validated(Words.compile(C.UTF{True{}, 0, 0, 0, String.reverse(source)}),
    {valid && valid_namespace(modname) && Words.word_name(label) : Bool},
    Structure{origin, modname, label, signature, source})

def parsed(value: Maybe<&2, J.Val>, +origin: String, signature: String) -> Maybe<&2, Structure>:
  match value:
    case Some{+doc}:
      +label = as_text(J.get(doc, "label"))
      schema(String.eq(origin, as_text(J.get(doc, "origin"))), origin, as_text(J.get(doc, "module")), label, signature,
        source_text(label, as_rows(J.get(doc, "parameters")), as_rows(J.get(doc, "fields"))))
    case _: None{}

def parse_row(fields: List<&2, String>) -> Maybe<&2, Structure>:
  match fields:
    case [origin, "structure", +signature]: parsed(J.parse(signature), origin, signature)
    case _: None{}

def record(rows: List<&2, String>) -> String:
  match rows:
    case ["N scope 1", row, ""]: row
    case ["N scope 1", row]: row
    case [row, ""]: row
    case [row]: row
    case _: ""

def materialize(value: Maybe<&2, Structure>, +row: String, +output: String) -> IO(Unit):
  match value:
    case Some{Structure{_, _, _, _, source}}:
      do IO<Unit>:
        FileIO.write_all(output, source)
        FileIO.write_all(output ++ ".scope", "N scope 1\n" ++ row ++ "\n")
    case _: IO.die(Unit, 1, "invalid N structure signature")

def import_row(+row: String, output: String) -> IO(Unit):
  materialize(parse_row(String.split(row, '\t')), row, output)

def import_file(path: String, output: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- read(path)
    import_row(record(String.lines(text)), output)

def lean_payload(namespace: String, origin: String, modname: String, support: String, signature: String) -> String:
  "import Lean\nimport " ++ modname ++ "\n\n" ++ support ++
    "\nrun_cmd Lean.Elab.Command.liftTermElabM do\n  NStructure.replay (" ++ J.encode(J.Str{namespace}) ++
    ").toName (" ++ J.encode(J.Str{origin}) ++ ").toName " ++ J.encode(J.Str{signature}) ++ "\n"

type Action is Data:
  EmitLean{support: String, namespace: String}
  EmitIR{}

def emit_ir(compiled: C.Compilation, signature: String, output: String) -> IO(Unit):
  match compiled:
    case C.Compiled{scopes, _, _}:
      FileIO.write_all(output, "{\"version\":1,\"typed_scope\":\"structure\",\"structure\":" ++ signature ++
        ",\"scopes\":[" ++ C.scopes_json(scopes) ++ "]}\n")
    case _: IO.die(Unit, 1, "invalid N structure source")

def publish(valid: Bool, +namespace: String, origin: String, modname: String, signature: String,
    support: String, output: String) -> IO(Unit):
  match valid:
    case True{}: FileIO.write_all(output, lean_payload(namespace, origin, modname, support, signature))
    case False{}: IO.die(Unit, 2, "invalid Lean namespace")

def emit_checked(valid: Bool, structure: Structure, action: Action, output: String) -> IO(Unit):
  match valid structure action:
    case True{} Structure{_, _, _, signature, source} EmitIR{}:
      emit_ir(Words.compile(C.UTF{True{}, 0, 0, 0, String.reverse(source)}), signature, output)
    case True{} Structure{origin, modname, label, signature, _} EmitLean{support, +ns}:
      +chosen = Bool.pick(String, String.is_empty(ns), label, ns)
      +full = Bool.pick(String, {String.eq(chosen, "NCanonical") || String.starts_with(chosen, "NCanonical.") : Bool}, chosen, "NCanonical." ++ chosen)
      publish(valid_namespace(full), full, origin, modname, signature, support, output)
    case _ _ _: IO.die(Unit, 1, "the N source differs from its structure signature")

def emit(value: Maybe<&2, Structure>, source: String, action: Action, output: String) -> IO(Unit):
  match value:
    case Some{+structure}:
      match structure:
        case Structure{_, _, _, _, authored}: emit_checked(String.eq(source, authored), structure, action, output)
    case _: IO.die(Unit, 1, "invalid N structure signature")

def emit_file(+source: String, action: Action, output: String) -> IO(Unit):
  do IO<Unit>:
    text : String <- read(source)
    scope : String <- read(source ++ ".scope")
    emit(parse_row(String.split(record(String.lines(scope)), '\t')), text, action, output)

def lean_file(source: String, output: String, path: String, namespace: String) -> IO(Unit):
  do IO<Unit>:
    support : String <- read(path)
    emit_file(source, EmitLean{support, namespace}, output)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case ["import", source, output]: import_file(source, output)
    case ["compile", source, output]: emit_file(source, EmitIR{}, output)
    case ["lean", source, output, support, namespace]: lean_file(source, output, support, namespace)
    case _: IO.die(Unit, 2, "invalid internal structure bridge command")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
