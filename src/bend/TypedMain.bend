import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import ./Canonical.bend as C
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
    case None{}: IO.die(Unit, 1, "invalid typed Lean scope")
    case Some{scope}:
      do IO<Unit>:
        _ : Unit <- CLI.write_all(output, Typed.scope_source(scope))
        CLI.write_all(output ++ ".scope", "N scope 1\n" ++ row ++ "\n")

def import_row(+row: String, output: String) -> IO(Unit):
  from_record(Typed.read(String.split(row, '\t')), row, output)

def import_file(record: String, output: String) -> IO(Unit):
  do IO<Unit>:
    contents : Bytes.Bytes <- CLI.read_all_bytes(record)
    import_row(record_line(String.lines(Bytes.to_string(contents))), output)

# A typed conjecture can be normalized by a supplied library of typed N facts.
# The main rewrite uses the checked projections. Its side conditions can also
# use standard simplification and the finite-type instance.
def valid_source(valid: Bool, scope: Typed.Scope) -> IO(Typed.Scope):
  match valid:
    case True{}: IO.pure(Typed.Scope, scope)
    case False{}: IO.die(Typed.Scope, 1, "the N source differs from its imported scope; reimport the Lean statement")

def decoded_source(found: Maybe<&2, Typed.Scope>, decoded: C.UTFState) -> IO(Typed.Scope):
  match found decoded:
    case Some{+scope} C.UTF{True{}, 0, _, _, reversed}:
      valid_source(String.eq(String.reverse(reversed), Typed.scope_source(scope)), scope)
    case _ _: IO.die(Typed.Scope, 1, "invalid typed N scope")

def checked_source(+path: String) -> IO(Typed.Scope):
  do IO<Typed.Scope>:
    raw : Bytes.Bytes <- CLI.read_all_bytes(path)
    meta : Bytes.Bytes <- CLI.read_all_bytes(path ++ ".scope")
    decoded_source(Typed.read(String.split(record_line(String.lines(Bytes.to_string(meta))), '\t')),
      C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}))

def emit_valid(valid: Bool, scope: Typed.Scope, namespace: String, output: String) -> IO(Unit):
  match valid:
    case False{}: IO.die(Unit, 2, "invalid typed N namespace")
    case True{}:
      CLI.emit_scoped_lean(L.finalize_message("", L.full_namespace(namespace), Typed.declarations(scope)), Nil{}, Some{output})

def emit_file(source: String, output: String, +namespace: String) -> IO(Unit):
  do IO<Unit>:
    scope : Typed.Scope <- checked_source(source)
    emit_valid(L.namespace_valid(String.split(namespace, '.')), scope, namespace, output)

type RewriteLibrary is Data:
  Library{declarations: String, rules: List<&2, String>}

def in_namespace(+ns: String, source: String) -> String:
  "namespace " ++ ns ++ "\n" ++ source ++ "\nend " ++ ns ++ "\n"

def prepend_rule(+scope: Typed.Scope, +ns: String, tail: RewriteLibrary) -> IO(RewriteLibrary):
  match scope tail:
    case Typed.Comparison{_, proof, _, _, _, _} Library{body, rules}:
      IO.pure(RewriteLibrary, Library{in_namespace(ns, Typed.declarations(scope)) ++ body,
        Con{ns ++ ".Scope1." ++ proof, rules}})

def rewrite_library(paths: List<String>, +index: Nat) -> IO(RewriteLibrary):
  match paths:
    case Nil{}: IO.pure(RewriteLibrary, Library{"", Nil{}})
    case Con{path, rest}:
      do IO<RewriteLibrary>:
        scope : Typed.Scope <- checked_source(path)
        tail : RewriteLibrary <- rewrite_library(rest, 1n+index)
        prepend_rule(scope, "ImportedRule" ++ Nat.show(index), tail)

def emit_normalized(goal: String, output: String, scope: Typed.Scope, lib: RewriteLibrary) -> IO(Unit):
  match lib:
    case Library{body, lemmas}:
      +selected = "[" ++ String.join(lemmas, ", ") ++ "]"
      +certificate = "theorem Scope1.by_rewriting : Scope1.statement := by\n" ++
        "  unfold Scope1.statement\n  intros\n  simp (config := { failIfUnchanged := false }) " ++
        "(disch := first | toFinite_tac | solve | simp | simp " ++ selected ++ ") only " ++ selected ++
        " at *\n  all_goals intros\n  all_goals itauto\n"
      CLI.emit_scoped_lean(L.finalize_message("", L.full_namespace(L.path_namespace(goal)),
        body ++ Typed.declarations(scope) ++ certificate), Nil{}, Some{output})

def normalize(valid: Bool, +goal: String, output: String, rules: List<String>) -> IO(Unit):
  match valid:
    case False{}: IO.die(Unit, 2, "expected a typed N conjecture")
    case True{}:
      do IO<Unit>:
        scope : Typed.Scope <- checked_source(goal)
        lib : RewriteLibrary <- rewrite_library(rules, 0n)
        emit_normalized(goal, output, scope, lib)

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"from-lean", Con{record, Con{output, Nil{}}}}: import_file(record, output)
    case Con{"lean", Con{+source, Con{output, Nil{}}}}: emit_file(source, output, L.path_namespace(source))
    case Con{"lean", Con{source, Con{output, Con{namespace, Nil{}}}}}: emit_file(source, output, namespace)
    case Con{"normalize", Con{+goal, Con{output, rules}}}: normalize(L.is_conjecture_file(goal), goal, output, rules)
    case _: IO.die(Unit, 2, "usage: TypedMain.bend from-lean RECORD OUT.n | lean SOURCE.n OUT.lean [NAMESPACE] | normalize GOAL.conjecture.n OUT.lean [RULE.n ...]")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
