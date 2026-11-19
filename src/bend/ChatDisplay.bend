import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./main.bend as CLI
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./ConjectureMarker.bend as Marker
import ./ModuleHeader.bend as Header

# Display uses the authored scopes, before imported definitions are expanded.
def write_display(parsed: C.Compilation, goals: Marker.Goals, rows: String, +output: String) -> IO(Unit):
  match parsed:
    case C.Rejected{message}: IO.die(Unit, 1, message)
    case C.Compiled{scopes, _, _}:
      do IO<Unit>:
        _ : Unit <- CLI.write_all(output ++ ".imports", rows)
        CLI.write_all(output, Marker.ir(goals, C.document_json(scopes)))

def display_body(+body: String, path: String, rows: String, output: String) -> IO(Unit):
  write_display(Words.compile(Marker.normalize(C.UTF{True{}, 0, 0, 0, String.reverse(body)})),
    Marker.goals(Marker.legacy_file(path), body), rows, output)

def display_parts(parts: Header.Parts, path: String, output: String) -> IO(Unit):
  match parts:
    case Header.Error{}: IO.die(Unit, 1, "expected from Module import declaration at the start of the file")
    case Header.Parts{rows, lines}: display_body(String.join(lines, "\n"), path, rows, output)

def display_decoded(decoded: C.UTFState, path: String, output: String) -> IO(Unit):
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      display_parts(Header.separate(String.split(String.reverse(reversed), '\n')), path, output)
    case _: IO.die(Unit, 1, "input is not valid UTF-8")

def display(+source: String, output: String) -> IO(Unit):
  do IO<Unit>:
    bytes : Bytes.Bytes <- CLI.read_all_bytes(source)
    display_decoded(C.utf_go(Bytes.to_string(bytes), C.UTF{True{}, 0, 0, 0, ""}), source, output)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{source, Con{output, Nil{}}}: display(source, output)
    case _: IO.die(Unit, 2, "expected SOURCE.n OUTPUT.json")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
