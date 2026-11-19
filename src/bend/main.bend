import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-kit-files@0.1.0.0/files.bend as Fs
import ./Read.bend as R
import ./Emit.bend as E
import ./Canonical.bend as C
import ./ConjectureMarker.bend as Marker
import ./CanonicalTypedImport.bend as Typed
import ./CanonicalLean.bend as L
import ./CanonicalAuto.bend as Auto
import ./CanonicalWords.bend as Words
import ./CanonicalLemmaSearch.bend as Lemmas
import ./CanonicalLeanImport.bend as Imports
import ./CanonicalScopedImport.bend as ScopedImport
import ./NativeDeclaration.bend as NativeDecl
import ./CanonicalRedundancy.bend as Redundancy
import ./MathReport.bend as Math
import ./NativeIO.bend as Host

type ReadState is Type:
  RS{done: Bool, file: File, rem: U32, acc: Bytes.Bytes}

def read_chunk_got(got_zero: Bool, +rem_after: U32, f2: File, acc: Bytes.Bytes, chunk: Bytes.Bytes) -> ReadState:
  match got_zero:
    case True{}:
      RS{True{}, f2, 0, acc}
    case False{}:
      RS{U32.is_eq(rem_after, 0), f2, rem_after, Bytes.append(acc, chunk)}

def read_chunk_len(+rem: U32, f2: File, acc: Bytes.Bytes, clen: Bytes.Bytes & U32) -> IO(ReadState):
  match clen:
    case Tuple{chunk2, +got}:
      IO.pure(ReadState, read_chunk_got(U32.is_eq(got, 0), (rem - U32.min(got, rem) : U32), f2, acc, chunk2))

def byte_string(bytes: List<&2, U32>) -> String:
  match bytes:
    case Nil{}:
      ""
    case Con{byte, rest}:
      SCon{Chr{byte}, byte_string(rest)}

def read_chunk_res(+rem: U32, acc: Bytes.Bytes, pair: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(ReadState):
  match pair:
    case Tuple{f2, Fail{_}}:
      do IO<ReadState>:
        File.close(f2)
        IO.die(ReadState, 1, "cannot read input file")
    case Tuple{f2, Done{chunk}}:
      read_chunk_len(rem, f2, acc, Bytes.length(Bytes.from_string(byte_string(chunk))))

def read_complete(complete: Bool, f: File, acc: Bytes.Bytes) -> IO(Bytes.Bytes):
  match complete:
    case True{}:
      do IO<Bytes.Bytes>:
        File.close(f)
        return acc
    case False{}:
      do IO<Bytes.Bytes>:
        File.close(f)
        IO.die(Bytes.Bytes, 1, "input ended before its reported size")

def read_chunks(fuel: Nat, st: ReadState) -> IO(Bytes.Bytes):
  match fuel st:
    case _ RS{True{}, f, rem, acc}:
      read_complete(U32.is_eq(rem, 0), f, acc)
    case 0n RS{False{}, f, _, acc}:
      do IO<Bytes.Bytes>:
        File.close(f)
        IO.die(Bytes.Bytes, 1, "input exceeded the read limit")
    case 1n+fp RS{False{}, f, +rem, acc}:
      do IO<Bytes.Bytes>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, rem)
        st2 : ReadState <- read_chunk_res(rem, acc, pair)
        out : Bytes.Bytes <- read_chunks(fp, st2)
        return out

def read_sized(r: File & Result<&1, &1, U32 & String, U32>) -> IO(Bytes.Bytes):
  (f, res) = r
  match res:
    case Fail{_}:
      do IO<Bytes.Bytes>:
        File.close(f)
        IO.die(Bytes.Bytes, 1, "cannot stat input file")
    case Done{+n}:
      read_chunks(4096n, RS{U32.is_eq(n, 0), f, n, Bytes.new(0)})

def read_all_bytes(path: String) -> IO(Bytes.Bytes):
  do IO<Bytes.Bytes>:
    f : File <- IO.try(File, File.open(path, "r"))
    r : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
    b : Bytes.Bytes <- read_sized(r)
    return b

def write_done(r: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (f, res) = r
  do IO<Unit>:
    File.close(f)
    u : Unit <- IO.pass(Unit, res)
    return u

def write_all(path: String, content: String) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open(path, "w"))
    r : File & Result<&1, &1, U32 & String, Unit> <- File.write(f, content)
    u : Unit <- write_done(r)
    return u

def report_check(s: R.Summary) -> IO(Unit):
  match s:
    case R.Sum{txt, 1n+hp, 0n, _}:
      IO.print(txt ++ Nat.show(1n+hp) ++ " hold")
    case R.Sum{_, 0n, 0n, _}:
      do IO<Unit>:
        IO.print("0 hold (empty FTN file)")
        IO.die(Unit, 1, "")
    case R.Sum{txt, h, 1n+bp, _}:
      do IO<Unit>:
        IO.print(txt ++ Nat.show(h) ++ " hold, " ++ Nat.show(1n+bp) ++ " rejected")
        IO.die(Unit, 1, "")

def emit_target(out_opt: Maybe<&2, String>, lean_src: String) -> IO(Unit):
  match out_opt:
    case None{}:
      IO.write(lean_src)
    case Some{out_path}:
      write_all(out_path, lean_src)

def report_transpile(path: String, s: R.Summary, out_opt: Maybe<&2, String>) -> IO(Unit):
  match s:
    case R.Sum{_, 1n+_, 0n, vs}:
      emit_target(out_opt, E.Emit.lean_output(path, vs))
    case R.Sum{_, 0n, 0n, _}:
      IO.die(Unit, 1, "cannot transpile empty FTN file")
    case R.Sum{txt, h, 1n+bp, _}:
      do IO<Unit>:
        IO.print_err(txt ++ Nat.show(h) ++ " hold, " ++ Nat.show(1n+bp) ++ " rejected")
        IO.die(Unit, 1, "")

def run_legacy_check(path: String) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    report_check(R.Read.bytes(raw))

def run_legacy_transpile(+path: String, out_opt: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    report_transpile(path, R.Read.bytes(raw), out_opt)

type Request is Data:
  CheckN{goals: Marker.Goals}
  TranspileN{output: Maybe<&2, String>, goals: Marker.Goals}
  MathN{options: Math.Options, goals: Marker.Goals}
  LeanN{output: Maybe<&2, String>, options: List<&2, L.Option>, goals: Marker.Goals}

def with_goals(request: Request, goals: Marker.Goals) -> Request:
  match request:
    case CheckN{_}: CheckN{goals}
    case TranspileN{output, _}: TranspileN{output, goals}
    case MathN{options, _}: MathN{options, goals}
    case LeanN{output, options, _}: LeanN{output, options, goals}

def request_goals(request: Request) -> Marker.Goals:
  match request:
    case CheckN{goals}: goals
    case TranspileN{_, goals}: goals
    case MathN{_, goals}: goals
    case LeanN{_, _, goals}: goals

def keep_lean_imports(definitions: List<&2, Auto.Definition>, +lean: String) -> String:
  match definitions:
    case Nil{}: lean
    case _:
      Auto.lean_source("NCanonical.ImportedAmounts", definitions) ++
        String.drop(lean, String.length("import Mathlib\n"))

def emit_scoped_lean(result: L.Output, definitions: List<&2, Auto.Definition>,
                     output: Maybe<&2, String>) -> IO(Unit):
  match result:
    case L.Invalid{message}: IO.die(Unit, 2, message)
    case L.Generated{source}: emit_target(output, keep_lean_imports(definitions, source))

def add_local_lemmas(requested: List<&2, String>, scopes: List<&2, C.Scope>,
                     file: String, library: List<&2, Lemmas.Candidate>) -> List<&2, Lemmas.Candidate>:
  match requested:
    case Nil{}: Lemmas.from_scopes(scopes, file, library)
    case _: library

def add_proof_file(parsed: C.Compilation, file: String, library: List<&2, Lemmas.Candidate>) -> List<&2, Lemmas.Candidate>:
  match parsed:
    case C.Rejected{_}: library
    case C.Compiled{+scopes, _, _}:
      add_local_lemmas(Auto.requested_scopes(scopes, Nil{}), scopes, file, library)

def selected_proof_scopes(scopes: List<&2, C.Scope>, goals: Marker.Goals, index: Nat) -> List<&2, C.Scope>:
  Marker.select_scopes(scopes, goals, True{}, index)

def proof_candidate(parsed: C.Compilation, goals: Marker.Goals, +file: String, library: List<&2, Lemmas.Candidate>) -> List<&2, Lemmas.Candidate>:
  match parsed:
    case C.Rejected{_}: library
    case C.Compiled{scopes, _, _}: add_proof_file(C.Compiled{selected_proof_scopes(scopes, goals, 1n), 0n, 0n}, file, library)

def candidate_source(+decoded: C.UTFState, +file: String, library: List<&2, Lemmas.Candidate>) -> List<&2, Lemmas.Candidate>:
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      proof_candidate(Words.compile(Marker.normalize(decoded)), Marker.goals(Marker.legacy_file(file), String.reverse(reversed)), file, library)
    case _: library

def read_proof_file(info: Result<&1, &1, U32 & String, Fs.Info>, path: String, +file: String,
                    library: List<&2, Lemmas.Candidate>) -> IO(List<&2, Lemmas.Candidate>):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      do IO<List<&2, Lemmas.Candidate>>:
        raw : Bytes.Bytes <- read_all_bytes(path)
        return candidate_source(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}), file, library)
    case _: IO.pure(List<&2, Lemmas.Candidate>, library)

def read_native_without_scope(sidecar: Result<&1, &1, U32 & String, Fs.Info>, +path: String, file: String,
                              library: List<&2, Lemmas.Candidate>) -> IO(List<&2, Lemmas.Candidate>):
  match sidecar:
    case Done{Fs.Info{Fs.Regular{}, _, _}}: IO.pure(List<&2, Lemmas.Candidate>, library)
    case _:
      do IO<List<&2, Lemmas.Candidate>>:
        info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path)
        read_proof_file(info, path, file, library)

def read_native_proof(sidecar: Result<&1, &1, U32 & String, Fs.Info>, +path: String, file: String,
                      library: List<&2, Lemmas.Candidate>) -> IO(List<&2, Lemmas.Candidate>):
  match sidecar:
    case Done{Fs.Info{Fs.Regular{}, _, _}}: IO.pure(List<&2, Lemmas.Candidate>, library)
    case _:
      do IO<List<&2, Lemmas.Candidate>>:
        older_scope : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".order")
        read_native_without_scope(older_scope, path, file, library)

def proof_library(names: List<&2, String>, +directory: String, library: List<&2, Lemmas.Candidate>) -> IO(List<&2, Lemmas.Candidate>):
  match names:
    case Nil{}: IO.pure(List<&2, Lemmas.Candidate>, library)
    case Con{+name, rest}:
      do IO<List<&2, Lemmas.Candidate>>:
        sidecar : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(directory ++ name ++ ".scope")
        next : List<&2, Lemmas.Candidate> <- read_native_proof(sidecar, directory ++ name, name, library)
        proof_library(rest, directory, next)

def sibling_proof_names(names: List<&2, String>, +entry: String) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+name, rest}:
      +siblings = sibling_proof_names(rest, entry)
      Bool.pick(List<&2, String>, {String.ends_with(name, ".n") && Bool.not(String.eq(name, entry)) : Bool},
        Con{name, siblings}, siblings)

def sibling_proofs(result: Result<&1, &1, U32 & String, List<&2, String>>, directory: String,
                   entry: String) -> IO(List<&2, Lemmas.Candidate>):
  match result:
    case Fail{_}: IO.pure(List<&2, Lemmas.Candidate>, Nil{})
    case Done{names}:
      proof_library(List.sort(~String, ~String.is_ge, sibling_proof_names(names, entry)),
        directory, Nil{})

def read_lean_catalog(info: Result<&1, &1, U32 & String, Fs.Info>, path: String) -> IO(List<&2, Lemmas.Candidate>):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      do IO<List<&2, Lemmas.Candidate>>:
        raw : Bytes.Bytes <- read_all_bytes(path)
        return Imports.catalog(String.lines(Bytes.to_string(raw)))
    case _: IO.pure(List<&2, Lemmas.Candidate>, Nil{})

def lean_catalog(+directory: String) -> IO(List<&2, Lemmas.Candidate>):
  +path = directory ++ ".n-lean-catalog"
  do IO<List<&2, Lemmas.Candidate>>:
    info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path)
    read_lean_catalog(info, path)

def emit_lean_request(prove: Bool, +goals: Marker.Goals, scopes: List<&2, C.Scope>, +path: String, options: List<&2, L.Option>,
                      definitions: List<&2, Auto.Definition>, output: Maybe<&2, String>) -> IO(Unit):
  match prove:
    case False{}: emit_scoped_lean(L.emit_parsed(scopes, path, options, goals, Nil{}), definitions, output)
    case True{}:
      +entry = L.filename(String.split(path, '/'))
      +directory = String.take(path, Nat.sub(String.length(path), String.length(entry)))
      do IO<Unit>:
        entries : Result<&1, &1, U32 & String, List<&2, String>> <- Fs.list_dir(directory ++ ".")
        library : List<&2, Lemmas.Candidate> <- sibling_proofs(entries, directory, entry)
        facts : List<&2, Lemmas.Candidate> <- lean_catalog(directory)
        emit_scoped_lean(L.emit_parsed(scopes, path, options, goals,
          List.append(&2, Lemmas.Candidate, library, facts)), definitions, output)

def math_status(ok: Bool) -> IO(Unit):
  match ok:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.die(Unit, 1, "")

def math_write(same: Bool, path: String, text: String) -> IO(Unit):
  match same:
    case True{}: IO.die(Unit, 2, "Output must differ from the source file.")
    case False{}:
      do IO<Unit>:
        result : Result<&1, &1, U32 & String, Unit> <- Host.atomic_write(path, text)
        IO.pass(Unit, result)

def math_output(path: String, output: Maybe<&2, String>, report: Math.Report) -> IO(Unit):
  match output report:
    case None{} Math.Report{ok, text}:
      do IO<Unit>:
        IO.write(text)
        math_status(ok)
    case Some{+target} Math.Report{ok, text}:
      do IO<Unit>:
        same : Bool <- Host.same_file(path, target)
        _ : Unit <- math_write(same, target, text)
        math_status(ok)

def math_report(result: Result<&2, &2, String, Math.Report>, path: String, options: Math.Options) -> IO(Unit):
  match result options:
    case Fail{message} _: IO.die(Unit, 2, message)
    case Done{report} Math.Options{_, _, _, output, _}: math_output(path, output, report)

def report_math(scopes: List<&2, C.Scope>, path: String, +options: Math.Options) -> IO(Unit):
  math_report(Math.report(scopes, options), path, options)

def report_source(document: List<&2, C.Scope>, scopes: Nat, statements: Nat, +path: String, request: Request) -> IO(Unit):
  match request:
    case CheckN{_}:
      IO.print("N syntax valid: " ++ Nat.show(scopes) ++ " scope(s), " ++ Nat.show(statements) ++ " statement/expression(s); semantics not checked")
    case TranspileN{output, goals}: emit_target(output, Marker.ir(goals, C.document_json(document)))
    case MathN{options, _}: report_math(document, path, options)
    case LeanN{output, args, +goals}: emit_lean_request(Marker.active(goals), goals, document, path, args, Nil{}, output)

def read_export(info: Result<&1, &1, U32 & String, Fs.Info>, path: String, file: String,
                definitions: List<&2, Auto.Definition>) -> IO(List<&2, Auto.Definition>):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      do IO<List<&2, Auto.Definition>>:
        raw : Bytes.Bytes <- read_all_bytes(path)
        return Auto.read_exports(raw, file, definitions)
    case _: IO.pure(List<&2, Auto.Definition>, definitions)

def read_candidate(eligible: Bool, +path: String, file: String,
                   definitions: List<&2, Auto.Definition>) -> IO(List<&2, Auto.Definition>):
  match eligible:
    case False{}: IO.pure(List<&2, Auto.Definition>, definitions)
    case True{}:
      do IO<List<&2, Auto.Definition>>:
        info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path)
        read_export(info, path, file, definitions)

def auto_library(names: List<&2, String>, +directory: String, +entry: String,
                 definitions: List<&2, Auto.Definition>) -> IO(List<&2, Auto.Definition>):
  match names:
    case Nil{}: IO.pure(List<&2, Auto.Definition>, List.reverse(&2, Auto.Definition, definitions))
    case Con{+name, rest}:
      do IO<List<&2, Auto.Definition>>:
        next : List<&2, Auto.Definition> <- read_candidate(
          {String.ends_with(name, ".n") && Bool.not(String.eq(name, entry)) : Bool},
          directory ++ name, name, definitions)
        auto_library(rest, directory, entry, next)

def linked_options(options: List<&2, L.Option>) -> Bool:
  match options:
    case Nil{}: True{}
    case Con{L.Option{"--interpretation", +reading}, rest}:
      {(String.eq(reading, "real") || String.eq(reading, "amount")) && linked_options(rest) : Bool}
    case Con{L.Option{"--namespace", name}, rest}:
      {L.namespace_valid(String.split(name, '.')) && linked_options(rest) : Bool}
    case _: False{}

def linked_lean(valid: Bool, namespace: String, definitions: List<&2, Auto.Definition>,
                output: Maybe<&2, String>) -> IO(Unit):
  match valid:
    case True{}: emit_target(output, Auto.lean_source(namespace, definitions))
    case False{}: IO.die(Unit, 2, "named amount definitions use the real or amount reading, with an optional Lean namespace")

def linked_with_namespace(+name: String, +options: List<&2, L.Option>, definitions: List<&2, Auto.Definition>,
                          output: Maybe<&2, String>) -> IO(Unit):
  linked_lean({linked_options(options) && String.is_empty(L.option_errors(options, Nil{}, options)) : Bool},
    Bool.pick(String, String.is_empty(name), "", L.full_namespace(name)), definitions, output)

def report_linked(result: Result<&2, &2, String, List<&2, Auto.Definition>>, path: String, request: Request) -> IO(Unit):
  match result request:
    case Fail{message} _: IO.die(Unit, 1, message)
    case Done{_} CheckN{_}: IO.print("N syntax valid: named amounts resolved; semantics not checked")
    case Done{definitions} TranspileN{output, _}: emit_target(output, Auto.document_json(definitions))
    case Done{definitions} MathN{options, _}: report_math([C.Scope{Auto.statements(definitions, 1n)}], path, options)
    case Done{definitions} LeanN{output, +options, _}:
      linked_with_namespace(L.setting("--namespace", options, ""), options, definitions, output)

type NamedN is Data:
  ClosedN{root: Auto.Definition}
  ScopedN{document: List<&2, C.Scope>, requested: List<&2, String>}

def report_scoped(linked: Result<&2, &2, String, List<&2, C.Scope>>,
                  used: Result<&2, &2, String, List<&2, Auto.Definition>>, +path: String, request: Request) -> IO(Unit):
  match linked used request:
    case Fail{message} _ _: IO.die(Unit, 1, message)
    case _ Fail{message} _: IO.die(Unit, 1, message)
    case Done{_} Done{_} CheckN{_}: IO.print("N syntax valid: named amounts resolved; semantics not checked")
    case Done{scopes} Done{definitions} TranspileN{output, goals}: emit_target(output, Marker.ir(goals, Auto.scope_json(scopes, definitions)))
    case Done{scopes} Done{_} MathN{options, _}: report_math(scopes, path, options)
    case Done{scopes} Done{definitions} LeanN{output, options, +goals}:
      emit_lean_request(Marker.active(goals), goals, scopes, path, options, definitions, output)

def link_named_with(named: NamedN, +library: List<&2, Auto.Definition>, path: String, request: Request) -> IO(Unit):
  match named:
    case ClosedN{root}: report_linked(Auto.link(root, library), path, request)
    case ScopedN{scopes, words}:
      report_scoped(Auto.link_document(scopes, library), Auto.link_names(words, library), path, request)

def visible_exports(definitions: List<&2, Auto.Definition>, +rows: List<&2, String>) -> List<&2, Auto.Definition>:
  match definitions:
    case Nil{}: Nil{}
    case Con{+d, rest}: Auto.add_candidate(Auto.visible(d, rows), d, visible_exports(rest, rows))

def apply_module_bindings(info: Result<&1, &1, U32 & String, Fs.Info>, bindings_path: String,
                          named: NamedN, definitions: List<&2, Auto.Definition>, path: String,
                          request: Request) -> IO(Unit):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      do IO<Unit>:
        raw : Bytes.Bytes <- read_all_bytes(bindings_path)
        link_named_with(named, visible_exports(definitions, String.lines(Bytes.to_string(raw))), path, request)
    case _: link_named_with(named, definitions, path, request)

def listed_auto(result: Result<&1, &1, U32 & String, List<&2, String>>, +directory: String, entry: String,
                named: NamedN, path: String, request: Request) -> IO(Unit):
  match result:
    case Fail{_}: IO.die(Unit, 1, "cannot read the N library beside " ++ entry)
    case Done{names}:
      do IO<Unit>:
        definitions : List<&2, Auto.Definition> <- auto_library(names, directory, entry, Nil{})
        info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(directory ++ ".n-amount-imports")
        apply_module_bindings(info, directory ++ ".n-amount-imports", named, definitions, path, request)

def link_locally(+named: NamedN, +path: String, +directory: String, +entry: String, request: Request) -> IO(Unit):
  match named:
    case ScopedN{_, Nil{}}: link_named_with(named, Nil{}, path, request)
    case _:
      do IO<Unit>:
        names : Result<&1, &1, U32 & String, List<&2, String>> <- Fs.list_dir(directory ++ ".")
        listed_auto(names, directory, entry, named, path, request)

def choose_named(suitable: Bool, root: Maybe<&2, Auto.Definition>, +scopes: List<&2, C.Scope>) -> NamedN:
  match suitable root:
    case True{} Some{defn}: ClosedN{defn}
    case _ _: ScopedN{scopes, Auto.requested_scopes(scopes, Nil{})}

def can_use_closed(request: Request) -> Bool:
  match request:
    case LeanN{_, options, _}: linked_options(options)
    case _: True{}

def parse_named(parsed: C.Compilation, +path: String, +request: Request) -> IO(Unit):
  match parsed:
    case C.Rejected{message}: IO.die(Unit, 1, message)
    case C.Compiled{+scopes, _, _}:
      +entry = L.filename(String.split(path, '/'))
      +directory = String.take(path, Nat.sub(String.length(path), String.length(entry)))
      +named = choose_named({Bool.not(Marker.active(request_goals(request))) && can_use_closed(request) : Bool},
        Auto.single_definition(scopes, entry), scopes)
      link_locally(named, path, directory, entry, request)

def redundancy_options(request: Request) -> List<&2, L.Option>:
  match request:
    case LeanN{_, options, _}: options
    case _: Nil{}

def validated_source(error: String, compact: Bool, +parsed: C.Compilation, path: String, request: Request) -> IO(Unit):
  match error compact parsed:
    case "" True{} C.Compiled{document, scopes, statements}: report_source(document, scopes, statements, path, request)
    case "" False{} _: parse_named(parsed, path, request)
    case _ _ _: IO.die(Unit, 1, error)

def validate_source(+parsed: C.Compilation, compact: Bool, +path: String, +request: Request) -> IO(Unit):
  match parsed:
    case C.Compiled{items, _, _}: validated_source(Redundancy.scopes(items, redundancy_options(request), request_goals(request), 1n), compact, parsed, path, request)
    case C.Rejected{error}: IO.die(Unit, 1, error)

def compile_source(+parsed: C.Compilation, decoded: C.UTFState, path: String, request: Request) -> IO(Unit):
  match parsed:
    case C.Compiled{_, _, _}: validate_source(parsed, True{}, path, request)
    case C.Rejected{_}: validate_source(Words.compile(decoded), False{}, path, request)

def run_decoded(+decoded: C.UTFState, path: String, request: Request) -> IO(Unit):
  compile_source(C.compile_unicode(decoded), decoded, path, request)

def typed_document(parsed: C.Compilation, row: String, request: Request) -> IO(Unit):
  match parsed request:
    case C.Compiled{_, _, _} CheckN{_}: IO.print("N syntax valid: typed scope matches its source")
    case C.Compiled{_, _, _} MathN{_, _}: IO.die(Unit, 2, "Use lean or search to interpret a typed N statement.")
    case C.Compiled{scopes, _, _} TranspileN{output, goals}:
      emit_target(output, Marker.ir(goals, "{\"version\":1,\"typed_scope\":\"" ++ Auto.escape_json(row) ++
        "\",\"scopes\":[" ++ C.scopes_json(scopes) ++ "]}\n"))
    case _ _: IO.die(Unit, 1, "invalid typed N source")

def checked_typed_document(valid: Bool, decoded: C.UTFState, row: String, request: Request) -> IO(Unit):
  match valid:
    case True{}: typed_document(Words.compile(decoded), row, request)
    case False{}: IO.die(Unit, 1, "the N source differs from its imported scope")

def typed_source(found: Maybe<&2, Typed.Scope>, +decoded: C.UTFState, row: String, request: Request) -> IO(Unit):
  match found decoded:
    case Some{scope} C.UTF{True{}, 0, _, _, reversed}:
      checked_typed_document(String.eq(String.reverse(reversed), Typed.scope_source(scope)), decoded, row, request)
    case _ _: IO.die(Unit, 1, "invalid typed N scope")

def source_record(+fields: List<&2, String>, row: String, decoded: C.UTFState, path: String, request: Request) -> IO(Unit):
  match fields:
    case Con{_, Con{"typed", _}}: typed_source(Typed.read(fields), decoded, row, request)
    case _: run_decoded(decoded, path, request)

def source_rows(rows: List<&2, String>, decoded: C.UTFState, path: String, request: Request) -> IO(Unit):
  match rows:
    case Con{"N scope 1", Con{+row, Con{"", Nil{}}}}: source_record(String.split(row, '\t'), row, decoded, path, request)
    case Con{"N scope 1", Con{+row, Nil{}}}: source_record(String.split(row, '\t'), row, decoded, path, request)
    case _: IO.die(Unit, 1, "invalid N scope metadata")

def inspect_sidecar(info: Result<&1, &1, U32 & String, Fs.Info>, +path: String,
                    decoded: C.UTFState, request: Request) -> IO(Unit):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      do IO<Unit>:
        raw : Bytes.Bytes <- read_all_bytes(path ++ ".scope")
        source_rows(String.lines(Bytes.to_string(raw)), decoded, path, request)
    case _: run_decoded(decoded, path, request)

def inspect_source(info: Result<&1, &1, U32 & String, Fs.Info>, +path: String, +decoded: C.UTFState, request: Request) -> IO(Unit):
  match decoded:
    case C.UTF{True{}, 0, _, _, reversed}:
      inspect_sidecar(info, path, Marker.normalize(decoded),
        with_goals(request, Marker.goals(Marker.legacy_file(path), String.reverse(reversed))))
    case _: IO.die(Unit, 1, "input is not valid UTF-8")

def run_source(+path: String, request: Request) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".scope")
    inspect_source(info, path, C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""}), request)

def run_check(path: String) -> IO(Unit):
  run_source(path, CheckN{Marker.Marked{Nil{}}})

def run_transpile(path: String, output: Maybe<&2, String>) -> IO(Unit):
  run_source(path, TranspileN{output, Marker.Marked{Nil{}}})

def emit_scope_request(valid: Bool, candidate: Imports.Entry, +path: String,
                        options: List<&2, L.Option>, output: Maybe<&2, String>) -> IO(Unit):
  match valid:
    case False{}: IO.die(Unit, 1, "the N source differs from its imported scope; reimport the Lean statement")
    case True{}:
      +entry = L.filename(String.split(path, '/'))
      +directory = String.take(path, Nat.sub(String.length(path), String.length(entry)))
      do IO<Unit>:
        library : List<&2, Lemmas.Candidate> <- lean_catalog(directory)
        emit_scoped_lean(ScopedImport.emit(candidate, path, options, library), Nil{}, output)

def checked_scope_source(decoded: C.UTFState, rows: List<&2, Imports.Record>, path: String,
                          options: List<&2, L.Option>, output: Maybe<&2, String>) -> IO(Unit):
  match decoded rows:
    case C.UTF{True{}, 0, _, _, reversed} Con{Imports.Record{_, +item}, Nil{}}:
      emit_scope_request({ScopedImport.needs_metadata(item) && String.eq(String.reverse(reversed), ScopedImport.entry_source(item)) : Bool},
        item, path, options, output)
    case _ _: IO.die(Unit, 1, "invalid scope metadata beside the N source")

def read_imported_scope(sidecar: String, +path: String, output: Maybe<&2, String>,
                        options: List<&2, L.Option>) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    metadata : Bytes.Bytes <- read_all_bytes(sidecar)
    checked_scope_source(Marker.normalize(C.utf_go(Bytes.to_string(raw), C.UTF{True{}, 0, 0, 0, ""})),
      Imports.entries(String.lines(Bytes.to_string(metadata))), path, options, output)

def read_scope_request(info: Result<&1, &1, U32 & String, Fs.Info>, sidecar: String, path: String,
                        output: Maybe<&2, String>, options: List<&2, L.Option>) -> IO(Unit):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}: read_imported_scope(sidecar, path, output, options)
    case _: run_source(path, LeanN{output, options, Marker.Marked{Nil{}}})

def read_scoped_source(info: Result<&1, &1, U32 & String, Fs.Info>, +path: String,
                       output: Maybe<&2, String>, options: List<&2, L.Option>) -> IO(Unit):
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      read_imported_scope(path ++ ".scope", path, output, options)
    case _:
      +sidecar = path ++ ".order"
      do IO<Unit>:
        older_scope : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(sidecar)
        read_scope_request(older_scope, sidecar, path, output, options)

def run_lean(+path: String, output: Maybe<&2, String>, args: List<String>) -> IO(Unit):
  do IO<Unit>:
    info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".scope")
    read_scoped_source(info, path, output, L.parse_options(args))

def generated_companion(valid: Bool, path: String) -> IO(Bool):
  match valid:
    case True{}: IO.pure(Bool, True{})
    case False{}: IO.die(Bool, 1, "existing file is not generated N scope metadata: " ++ path)

def check_companion(info: Result<&1, &1, U32 & String, Fs.Info>, +path: String, header: String) -> IO(Bool):
  match info:
    case Fail{(2, _)}: IO.pure(Bool, False{})
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      do IO<Bool>:
        raw : Bytes.Bytes <- read_all_bytes(path)
        generated_companion(String.starts_with(Bytes.to_string(raw), header), path)
    case _: IO.die(Bool, 1, "cannot access N scope metadata: " ++ path)

def remove_companion(remove: Bool, path: String) -> IO(Unit):
  match remove:
    case False{}: IO.pure(Unit, Unit{})
    case True{}:
      do IO<Unit>:
        result : Result<&1, &1, U32 & String, Unit> <- Fs.remove(path)
        IO.pass(Unit, result)

def write_companion(scoped: Bool, +path: String, text: String) -> IO(Unit):
  match scoped:
    case True{}: write_all(path, "N scope 1\n" ++ text ++ "\n")
    case False{}: IO.pure(Unit, Unit{})

def import_to_file(record: Imports.Record, +path: String) -> IO(Unit):
  match record:
    case Imports.Record{text, +item}:
      +scope = path ++ ".scope"
      +legacy = path ++ ".order"
      +scoped = ScopedImport.needs_metadata(item)
      do IO<Unit>:
        scope_info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(scope)
        has_scope : Bool <- check_companion(scope_info, scope, "N scope 1\n")
        legacy_info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(legacy)
        has_legacy : Bool <- check_companion(legacy_info, legacy, "N order 1\n")
        _ : Unit <- write_companion(scoped, scope, text)
        _ : Unit <- write_all(path, Marker.for_file(path, ScopedImport.entry_source(item)))
        _ : Unit <- remove_companion({has_scope && Bool.not(scoped) : Bool}, scope)
        remove_companion(has_legacy, legacy)

def emit_import(rows: List<&2, Imports.Record>, output: Maybe<&2, String>) -> IO(Unit):
  match rows output:
    case Con{Imports.Record{_, item}, Nil{}} None{}: IO.write(ScopedImport.entry_source(item))
    case Con{record, Nil{}} Some{path}: import_to_file(record, path)
    case _ _: IO.die(Unit, 1, "expected one supported Lean comparison statement")

def write_native_import(text: String, output: Maybe<&2, String>) -> IO(Unit):
  match output:
    case None{}: IO.write(text)
    case Some{+path}:
      do IO<Unit>:
        info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".scope")
        old : Bool <- check_companion(info, path ++ ".scope", "N scope 1\n")
        legacy_info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path ++ ".order")
        legacy : Bool <- check_companion(legacy_info, path ++ ".order", "N order 1\n")
        _ : Unit <- write_all(path, Marker.for_file(path, text))
        _ : Unit <- remove_companion(old, path ++ ".scope")
        remove_companion(legacy, path ++ ".order")

def imported_native(found: Maybe<&2, String>, rest: List<&2, String>, rows: List<&2, String>, output: Maybe<&2, String>) -> IO(Unit):
  match found rest:
    case Some{text} Nil{}: write_native_import(text, output)
    case Some{text} Con{"", Nil{}}: write_native_import(text, output)
    case Some{_} _: IO.die(Unit, 1, "expected one native declaration")
    case None{} _: emit_import(Imports.entries(rows), output)

def import_records(+rows: List<&2, String>, output: Maybe<&2, String>) -> IO(Unit):
  match rows:
    case Con{row, rest}: imported_native(NativeDecl.source(String.split(row, '\t')), rest, rows, output)
    case Nil{}: IO.die(Unit, 1, "expected a Lean declaration")

def run_import(path: String, output: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    import_records(String.lines(Bytes.to_string(raw)), output)

def usage() -> String:
  "usage: bend main.bend [check FILE.n | transpile FILE.n [OUT.json] | explain FILE.n [OPTIONS] | solve FILE.n [OPTIONS] | lean FILE.n [OUT.lean] [--interpretation real|amount|circle] | from-lean RECORD [OUT.n] | legacy-check FILE.n | legacy-transpile FILE.n [OUT.lean]]"

def dispatch_shorthand(is_flag: Bool, path: String) -> IO(Unit):
  match is_flag:
    case True{}:
      IO.die(Unit, 2, usage())
    case False{}:
      run_check(path)

def dispatch_mode(is_check: Bool, is_transpile: Bool, is_legacy_check: Bool, is_legacy_transpile: Bool, +cmd: String, rest: List<String>) -> IO(Unit):
  match is_check is_transpile is_legacy_check is_legacy_transpile rest:
    case True{} False{} False{} False{} Con{p, Nil{}}:
      run_check(p)
    case False{} True{} False{} False{} Con{p, Nil{}}:
      run_transpile(p, None{})
    case False{} True{} False{} False{} Con{p, Con{out_path, Nil{}}}:
      run_transpile(p, Some{out_path})
    case False{} False{} True{} False{} Con{p, Nil{}}:
      run_legacy_check(p)
    case False{} False{} False{} True{} Con{p, Nil{}}:
      run_legacy_transpile(p, None{})
    case False{} False{} False{} True{} Con{p, Con{out_path, Nil{}}}:
      run_legacy_transpile(p, Some{out_path})
    case False{} False{} False{} False{} Nil{}:
      dispatch_shorthand(String.starts_with(cmd, "-"), cmd)
    case _ _ _ _ _:
      IO.die(Unit, 2, usage())

def lean_output_path(to_stdout: Bool, output: String) -> Maybe<&2, String>:
  match to_stdout:
    case True{}: None{}
    case False{}: Some{output}

def dispatch_lean(has_option: Bool, path: String, +head: String, rest: List<String>) -> IO(Unit):
  match has_option:
    case True{}:
      run_lean(path, None{}, Con{head, rest})
    case False{}:
      run_lean(path, lean_output_path(String.eq(head, "-"), head), rest)

def run_command(is_lean: Bool, +cmd: String, rest: List<String>) -> IO(Unit):
  match is_lean rest:
    case True{} Con{path, Nil{}}:
      run_lean(path, None{}, Nil{})
    case True{} Con{path, Con{+head, tail}}:
      dispatch_lean(String.starts_with(head, "--"), path, head, tail)
    case True{} Nil{}:
      IO.die(Unit, 2, usage())
    case False{} _:
      dispatch_mode(String.eq(cmd, "check"), String.eq(cmd, "transpile"), String.eq(cmd, "legacy-check"), String.eq(cmd, "legacy-transpile"), cmd, rest)

def dispatch_import(args: List<String>) -> IO(Unit):
  match args:
    case Con{path, Nil{}}: run_import(path, None{})
    case Con{path, Con{output, Nil{}}}: run_import(path, Some{output})
    case _: IO.die(Unit, 2, usage())

def parsed_math(options: Result<&2, &2, String, Math.Options>, path: String) -> IO(Unit):
  match options:
    case Fail{message}: IO.die(Unit, 2, message)
    case Done{opts}: run_source(path, MathN{opts, Marker.Marked{Nil{}}})

def dispatch_math(solve: Bool, args: List<String>) -> IO(Unit):
  match args:
    case Con{path, rest}: parsed_math(Math.parse(rest, Done{Math.initial(solve)}), path)
    case Nil{}: IO.die(Unit, 2, usage())

def go(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.die(Unit, 2, usage())
    case Con{"explain", rest}: dispatch_math(False{}, rest)
    case Con{"solve", rest}: dispatch_math(True{}, rest)
    case Con{"from-lean", rest}:
      dispatch_import(rest)
    case Con{+cmd, rest}:
      run_command(String.eq(cmd, "lean"), cmd, rest)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
