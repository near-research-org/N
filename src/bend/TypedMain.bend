import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./Canonical.bend as C
import ./ConjectureMarker.bend as Marker
import ./CanonicalLean.bend as L
import ./CanonicalTypedImport.bend as Typed
import ./main.bend as CLI

def record_line(rows: List<&2, String>) -> String:
  match rows:
    case Con{"N scope 1", Con{row, Con{"", Nil{}}}}: row
    case Con{"N scope 1", Con{row, Nil{}}}: row
    case Con{row, Con{"", Nil{}}}: row
    case Con{row, Nil{}}: row
    case _: ""

def from_record(found: Maybe<&2, Typed.Scope>, row: String, +output: String) -> IO(Unit):
  match found:
    case None{}: IO.die(Unit, 1, "invalid typed Lean equality scope")
    case Some{scope}:
      do IO<Unit>:
        _ : Unit <- CLI.write_all(output, Marker.for_file(output, Typed.scope_source(scope)))
        CLI.write_all(output ++ ".scope", "N scope 1\n" ++ row ++ "\n")

def import_row(+row: String, output: String) -> IO(Unit):
  from_record(Typed.read(String.split(row, '\t')), row, output)

def import_file(record: String, output: String) -> IO(Unit):
  do IO<Unit>:
    contents : Bytes.Bytes <- CLI.read_all_bytes(record)
    import_row(record_line(String.lines(Bytes.to_string(contents))), output)

def emit_checked(valid: Bool, scope: Typed.Scope, namespace: String, output: String, with_proof: Bool) -> IO(Unit):
  match valid:
    case False{}: IO.die(Unit, 1, "the N source differs from its imported scope; reimport the Lean statement")
    case True{}:
      CLI.emit_scoped_lean(L.finalize_message("", L.full_namespace(namespace), Typed.declarations(scope, with_proof)), Nil{}, Some{output})

def emit_scope(found: Maybe<&2, Typed.Scope>, decoded: C.UTFState,
               +namespace: String, output: String, with_proof: Bool) -> IO(Unit):
  match found decoded:
    case Some{+scope} C.UTF{True{}, 0, _, _, reversed}:
      emit_checked({L.namespace_valid(String.split(namespace, '.')) &&
          String.eq(String.reverse(reversed), Typed.scope_source(scope)) : Bool}, scope, namespace, output, with_proof)
    case _ _: IO.die(Unit, 1, "invalid typed N scope")

def emit_file(+source: String, output: String, namespace: String, with_proof: Bool) -> IO(Unit):
  do IO<Unit>:
    contents : Bytes.Bytes <- CLI.read_all_bytes(source)
    metadata : Bytes.Bytes <- CLI.read_all_bytes(source ++ ".scope")
    emit_scope(Typed.read(String.split(record_line(String.lines(Bytes.to_string(metadata))), '\t')),
      Marker.normalize(source, C.utf_go(Bytes.to_string(contents), C.UTF{True{}, 0, 0, 0, ""})), namespace, output)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"from-lean", Con{record, Con{output, Nil{}}}}: import_file(record, output)
    case Con{"lean", Con{+source, Con{output, Nil{}}}}: emit_file(source, output, L.path_namespace(source), True{})
    case Con{"lean", Con{source, Con{output, Con{namespace, Nil{}}}}}: emit_file(source, output, namespace, True{})
    case Con{"lean", Con{source, Con{output, Con{namespace, Con{"--statement-only", Nil{}}}}}}:
      emit_file(source, output, namespace, False{})
    case _: IO.die(Unit, 2, "usage: TypedMain.bend from-lean RECORD OUT.n | lean SOURCE.n OUT.lean [NAMESPACE [--statement-only]]")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
