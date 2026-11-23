# Lightweight canonical N parser entrypoint (pure UTF-8 N -> JSON IR, zero sidecars).
import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-kit-files@0.1.0.0/files.bend as Fs
import ./SourceIO.bend as FileIO
import ./Canonical.bend as C
import ./CanonicalWords.bend as Words
import ./ConjectureMarker.bend as Marker

def reject_sidecar(info: Result<&1, &1, U32 & String, Fs.Info>, sidecar: String) -> IO(Unit):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      IO.die(Unit, 1, "Forbidden sidecar file: " ++ sidecar ++ " (.n alone must carry the mathematical claim)")
    case _: IO.pure(Unit, Unit{})

def check_not_forbidden(forbidden: Bool, path: String) -> IO(Unit):
  match forbidden:
    case True{}: IO.die(Unit, 1, "Forbidden file suffix (.conjecture.n): " ++ path ++ " (use .n with ≅? instead)")
    case False{}: IO.pure(Unit, Unit{})

def emit_ir(parsed: C.Compilation, goals: Marker.Goals, out: String) -> IO(Unit):
  match parsed:
    case C.Rejected{msg}: IO.die(Unit, 1, msg)
    case C.Compiled{scopes, _, _}:
      FileIO.write_all(out, Marker.ir(goals, "{\"version\":1,\"scopes\":[" ++ C.scopes_json(scopes) ++ "]}\n"))

def run_decoded(+decoded: C.UTFState, out: String) -> IO(Unit):
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      emit_ir(Words.compile(Marker.normalize(decoded)),
        Marker.goals(False{}, String.reverse(reversed)), out)
    case _: IO.die(Unit, 1, "input is not valid UTF-8")

def transpile(+path: String, out: String) -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- check_not_forbidden(Marker.forbidden_file(path), path)
    scope_info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".scope")
    _ : Unit <- reject_sidecar(scope_info, path ++ ".scope")
    order_info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".order")
    _ : Unit <- reject_sidecar(order_info, path ++ ".order")
    raw : Bytes.Bytes <- FileIO.read_all_bytes(path)
    run_decoded(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}), out)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"transpile", Con{src, Con{out, Nil{}}}}: transpile(src, out)
    case _: IO.die(Unit, 2, "usage: ParseMain transpile SOURCE.n OUT.json")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
