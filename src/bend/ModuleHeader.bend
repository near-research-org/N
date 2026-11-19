# Separate module imports from the unchanged scope body.
import Base
import ./Canonical.bend as C
import ./ConjectureMarker.bend as Marker
import ./CanonicalWords.bend as Words
import ./TypedValues.bend as Values
import ./SourceIO.bend as FileIO
import ./CanonicalAuto.bend as Auto
import ./CanonicalLemmaSearch.bend as Lemmas
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes

def module_parts(parts: List<&2, String>) -> Bool:
  match parts:
    case Nil{}: True{}
    case Con{part, rest}: Bool.and(Words.word_name(part), module_parts(rest))

type Header is Data:
  Import{module_name: String, decl: String}
  Body{}
  Invalid{}

def parse_tokens(tokens: List<&2, String>) -> Header:
  match tokens:
    case Con{"from", Con{+modname, Con{"import", Con{+name, Nil{}}}}}:
      Bool.pick(Header, {module_parts(String.split(modname, '.')) && Words.valid_label(name) : Bool},
        Import{modname, name}, Invalid{})
    case Con{"from", _}: Invalid{}
    case _: Body{}

type Parts is Data:
  Parts{rows: String, body: List<&2, String>}
  Error{}

def next(parsed: Header, line: String, result: Parts) -> Parts:
  match parsed result:
    case Import{modname, name} Parts{rows, body}: Parts{modname ++ "\t" ++ name ++ "\n" ++ rows, body}
    case Body{} Parts{"", body}: Parts{"", Con{line, body}}
    case _ _: Error{}

def separate(lines: List<&2, String>) -> Parts:
  match lines:
    case Nil{}: Parts{"", Nil{}}
    case Con{+line, rest}: next(parse_tokens(List.filter(~String, ~(s => Bool.not(String.is_empty(s))),
      String.split(String.trim(line), ' '))), line, separate(rest))

def write_parts(parts: Parts, +output: String) -> IO(Unit):
  match parts:
    case Error{}: IO.die(Unit, 1, "expected from Module import declaration at the start of the file")
    case Parts{rows, body}:
      do IO<Unit>:
        _ : Unit <- FileIO.write_all(output ++ ".imports", rows)
        FileIO.write_all(output, String.join(body, "\n"))

def parse(decoded: C.UTFState, output: String) -> IO(Unit):
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}: write_parts(separate(String.split(String.reverse(reversed), '\n')), output)
    case _: IO.die(Unit, 1, "input is not valid UTF-8")

def run(source: String, output: String) -> IO(Unit):
  do IO<Unit>:
    bytes : Bytes.Bytes <- FileIO.read_all_bytes(source)
    parse(C.utf_go(Bytes.to_string(bytes), C.UTF{True{}, 0, 0, 0, ""}), output)

def native_kind(amount: Maybe<&2, Auto.Definition>, lemmas: List<&2, Lemmas.Candidate>) -> IO(Unit):
  match amount lemmas:
    case Some{Auto.Definition{_, own, _, _}} _: IO.print("amount " ++ own)
    case None{} Con{_, Nil{}}: IO.print("comparison")
    case _ _: IO.die(Unit, 1, "expected one exported amount or comparison")

def export_kind(parsed: C.Compilation) -> IO(Unit):
  match parsed:
    case C.Compiled{+scopes, _, _}: native_kind(Auto.single_definition(scopes, ""), Lemmas.from_scopes(scopes, "", Nil{}))
    case _: IO.die(Unit, 1, "invalid N package declaration")

def marked_export(parsed: C.Compilation, goals: Marker.Goals) -> IO(Unit):
  match parsed:
    case C.Compiled{scopes, _, _}: native_kind(None{}, Lemmas.from_scopes(Marker.select_scopes(scopes, goals, True{}, 1n), "", Nil{}))
    case _: IO.die(Unit, 1, "invalid N package declaration")

def export_parsed(parsed: C.Compilation, +goals: Marker.Goals) -> IO(Unit):
  match goals:
    case Marker.Marked{Nil{}}: export_kind(parsed)
    case _: marked_export(parsed, goals)

def export_source(+decoded: C.UTFState) -> IO(Unit):
  export_parsed(Words.compile(Marker.normalize(decoded)), Marker.decoded_goals("", decoded))

def inspect_export(source: String) -> IO(Unit):
  do IO<Unit>:
    bytes : Bytes.Bytes <- FileIO.read_all_bytes(source)
    export_source(C.utf_go(Bytes.to_string(bytes), C.UTF{True{}, 0, 0, 0, ""}))

def emit_value_scope(result: Result<&2, &2, String, String>, output: String) -> IO(Unit):
  match result:
    case Done{scope}: FileIO.write_all(output, scope)
    case Fail{message}: IO.die(Unit, 1, message)

def link_values(+source: String, manifest: String) -> IO(Unit):
  do IO<Unit>:
    body : Bytes.Bytes <- FileIO.read_all_bytes(source)
    rows : Bytes.Bytes <- FileIO.read_all_bytes(manifest)
    emit_value_scope(Values.link(Words.compile(Marker.normalize(C.utf_go(Bytes.to_string(body),
      C.UTF{True{}, 0, 0, 0, ""}))), String.lines(Bytes.to_string(rows))), source ++ ".scope")

def validated_value(valid: Bool) -> IO(Unit):
  match valid:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.die(Unit, 1, "typed value source differs from its exported scope")

def value_rows(rows: List<&2, String>, parsed: C.Compilation, name: String) -> IO(Unit):
  match rows:
    case Con{"N scope 1", Con{row, Con{"", Nil{}}}}: validated_value(Values.valid_export(parsed, Values.read(String.split(row, '\t')), name))
    case Con{"N scope 1", Con{row, Nil{}}}: validated_value(Values.valid_export(parsed, Values.read(String.split(row, '\t')), name))
    case _: validated_value(False{})

def check_value(+source: String, name: String) -> IO(Unit):
  do IO<Unit>:
    body : Bytes.Bytes <- FileIO.read_all_bytes(source)
    rows : Bytes.Bytes <- FileIO.read_all_bytes(source ++ ".scope")
    value_rows(String.lines(Bytes.to_string(rows)), Words.compile(C.utf_go(Bytes.to_string(body),
      C.UTF{True{}, 0, 0, 0, ""})), name)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"link-values", Con{source, Con{manifest, Nil{}}}}: link_values(source, manifest)
    case Con{"value", Con{source, Con{name, Nil{}}}}: check_value(source, name)
    case Con{"kind", Con{source, Nil{}}}: inspect_export(source)
    case Con{source, Con{output, Nil{}}}: run(source, output)
    case _: IO.die(Unit, 2, "expected SOURCE BODY")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
