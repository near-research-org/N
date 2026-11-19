# Stage package declarations, preserving the exact bytes used for package pins.
import Base
import bend-kit-files@0.2.0.0/files.bend as Fs
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-net-json@0.3.0.0/json.bend as J
import ./Canonical.bend as C
import ./CanonicalAuto.bend as Auto
import ./CanonicalLemmaSearch.bend as Lemmas
import ./CanonicalWords.bend as Words
import ./MathModules.bend as Vocabulary
import ./ConjectureMarker.bend as Marker
import ./ModuleHeader.bend as Header
import ./TypedValues.bend as Values
import ./SourceIO.bend as FileIO

type PkgKey is Data:
  PkgKey{module_name: String, name: String}

type PkgCandidate is Data:
  PkgCandidate{key: PkgKey, path: String}

type PkgSnapshot is Data:
  PkgSnapshot{path: String, original: String, scope: Maybe<&2, String>, order: Maybe<&2, String>, digest: String}

type PkgEntry is Data:
  PkgEntry{key: PkgKey, file: String, body: String, scope: Maybe<&2, String>, order: Maybe<&2, String>,
    digest: String, origin: String, rule: String, value: String, amount: Bool, deps: List<&2, PkgKey>}

type PkgContext is Data:
  PkgContext{roots: List<&2, String>, source: String, pins: Map<&2, J.Val>, reserved: List<&2, String>}

type PkgJob is Data:
  Visit{key: PkgKey, ancestors: List<&2, PkgKey>, proof_only: Bool}
  Install{entry: PkgEntry}

type PkgSourceParts is Data:
  PkgSourceParts{deps: List<&2, PkgKey>, text: String}
  BadHeader{}

type PkgKind is Data:
  Amount{}
  Comparison{}
  Skip{}
  BadKind{}

def map_data(~A: Data, ~B: Data, ~f: A -> B, xs: List<&2, A>) -> List<&2, B>:
  match xs:
    case Nil{}: Nil{}
    case Con{head, rest}: Con{f(head), map_data(~A, ~B, ~f, rest)}

def realpath(path: String) -> IO(Result<&1, &1, U32 & String, String>):
  import "./package_effects.c"

def symlink(source: String, target: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./package_effects.c"

def lock_dir(path: String) -> IO(Result<&1, &1, U32 & String, U32>):
  import "./package_effects.c"

def unlock_dir(fd: U32) -> IO(Unit):
  import "./package_effects.c"

def replace_file(path: String, data: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./package_effects.c"

def qualified(key: PkgKey) -> String:
  match key:
    case PkgKey{module_name, name}: module_name ++ "." ++ name

def key_name(key: PkgKey) -> String:
  match key:
    case PkgKey{_, name}: name

def key_eq(a: PkgKey, b: PkgKey) -> Bool:
  String.eq(qualified(a), qualified(b))

def import_line(key: PkgKey) -> String:
  match key:
    case PkgKey{module_name, name}: "from " ++ module_name ++ " import " ++ name

def entry_key(entry: PkgEntry) -> PkgKey:
  match entry:
    case PkgEntry{key, _, _, _, _, _, _, _, _, _, _}: key

def entry_file(entry: PkgEntry) -> String:
  match entry:
    case PkgEntry{_, file, _, _, _, _, _, _, _, _, _}: file

def path_eq(path: String, result: Result<&1, &1, U32 & String, String>) -> Bool:
  match result:
    case Done{actual}: String.eq(path, actual)
    case _: False{}

def read_raw(path: String) -> IO(String):
  do IO<String>:
    bytes : Bytes.Bytes <- FileIO.read_all_bytes(path)
    return Bytes.to_string(bytes)

def write_raw(path: String, data: String) -> IO(Unit):
  do IO<Unit>:
    file : File <- IO.try(File, File.open(path, "w"))
    written : File & Result<&1, &1, U32 & String, Unit> <- Fs.write_bytes(file, Bytes.from_string(data))
    FileIO.write_done(written)

def is_regular(info: Result<&1, &1, U32 & String, Fs.Info>) -> Bool:
  match info:
    case Done{Fs.Info{Fs.Regular{}, _, _}}: True{}
    case _: False{}

def regular(path: String) -> IO(Bool):
  do IO<Bool>:
    state : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path)
    return is_regular(state)

def read_optional(exists: Bool, path: String) -> IO(Maybe<&2, String>):
  match exists:
    case False{}: IO.pure(Maybe<&2, String>, None{})
    case True{}:
      do IO<Maybe<&2, String>>:
        data : String <- read_raw(path)
        return Some{data}

def optional(+path: String) -> IO(Maybe<&2, String>):
  do IO<Maybe<&2, String>>:
    exists : Bool <- regular(path)
    read_optional(exists, path)

def maybe_text(contents: Maybe<&2, String>) -> String:
  match contents:
    case Some{s}: s
    case None{}: ""

def has_value(-A: Data, value: Maybe<&2, A>) -> Bool:
  match value:
    case Some{_}: True{}
    case None{}: False{}

def put_optional(path: String, contents: Maybe<&2, String>) -> IO(Unit):
  match contents:
    case None{}: IO.pure(Unit, Unit{})
    case Some{s}: write_raw(path, s)

def sl_drop(+s: String, suffix: String) -> String:
  String.take(s, Nat.sub(String.length(s), String.length(suffix)))

def omit_suffix(+s: String, +suffix: String) -> String:
  Bool.pick(String, String.ends_with(s, suffix), sl_drop(s, suffix), s)

def header_key(fields: List<&2, String>, tail: List<&2, PkgKey>) -> List<&2, PkgKey>:
  match fields:
    case Con{modname, Con{name, Nil{}}}: Con{PkgKey{modname, name}, tail}
    case _: tail

def header_keys(rows: List<&2, String>) -> List<&2, PkgKey>:
  match rows:
    case Con{line, tail}: header_key(String.split(line, '\t'), header_keys(tail))
    case Nil{}: Nil{}

def separated(parts: Header.Parts) -> PkgSourceParts:
  match parts:
    case Header.Parts{rows, body}: PkgSourceParts{header_keys(String.lines(rows)), String.join(body, "\n")}
    case _: BadHeader{}

def parts(has_header: Bool, content: String) -> PkgSourceParts:
  match has_header:
    case True{}: separated(Header.separate(String.split(content, '\n')))
    case False{}: PkgSourceParts{Nil{}, content}

def split_source(+s: String) -> PkgSourceParts:
  parts(String.starts_with(String.trim(s), "from"), s)

def source_compilation(body: String, marked: Bool) -> C.Compilation:
  +decoded = C.utf_go(body, C.UTF{True{}, 0, 0, 0, ""})
  Words.compile(Bool.pick(C.UTFState, marked, Marker.normalize(decoded), decoded))

def text_has_marker(+body: String) -> Bool:
  String.contains(body, "≅?")

def class_from_shape(amount: Maybe<&2, Auto.Definition>, comparisons: List<&2, Lemmas.Candidate>, name: String) -> PkgKind:
  match amount comparisons:
    case Some{Auto.Definition{_, own, _, _}} _:
      Bool.pick(PkgKind, String.eq(own, name), Amount{}, BadKind{})
    case None{} Con{_, Nil{}}: Comparison{}
    case _ _: BadKind{}

def classify_scopes(parsed: C.Compilation, +goals: Marker.Goals, name: String) -> PkgKind:
  match parsed goals:
    case C.Compiled{+scopes, _, _} Marker.Marked{Nil{}}:
      class_from_shape(Auto.single_definition(scopes, ""), Lemmas.from_scopes(scopes, "", Nil{}), name)
    case C.Compiled{scopes, _, _} _:
      class_from_shape(None{}, Lemmas.from_scopes(Marker.select_scopes(scopes, goals, True{}, 1n), "", Nil{}), name)
    case _ _: BadKind{}

def native_kind(+body: String, name: String) -> PkgKind:
  +decoded = C.utf_go(body, C.UTF{True{}, 0, 0, 0, ""})
  classify_scopes(Words.compile(Marker.normalize(decoded)), Marker.decoded_goals("", decoded), name)

def meta_row(rows: List<&2, String>) -> Maybe<&2, String>:
  match rows:
    case Con{"N scope 1", Con{row, Nil{}}}: Some{row}
    case Con{"N scope 1", Con{row, Con{"", Nil{}}}}: Some{row}
    case Con{"N order 1", Con{row, Nil{}}}: Some{row}
    case Con{"N order 1", Con{row, Con{"", Nil{}}}}: Some{row}
    case _: None{}

def metadata(scope: Maybe<&2, String>, order: Maybe<&2, String>) -> Maybe<&2, String>:
  match scope order:
    case Some{contents} _: Some{contents}
    case None{} _: order

def value_row(row: String, scope: Bool) -> Maybe<&2, Values.Value>:
  match scope:
    case True{}: Values.read(String.split(row, '\t'))
    case False{}: None{}

def annotated_value(typed_value: Maybe<&2, Values.Value>, proof_only: Bool, origin: String, kind: String,
    +package: PkgEntry) -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match typed_value proof_only package:
    case Some{_} True{} _: Done{None{}}
    case Some{v} False{} PkgEntry{+key, +file, +body, scope, order, digest, _, _, row, _, deps}:
      Bool.pick(Result<&2, &2, String, Maybe<&2, PkgEntry>>,
        Values.valid_export(source_compilation(body, False{}), Some{v}, key_name(key)),
        Done{Some{PkgEntry{key, file, body, scope, order, digest, origin, "", row, False{}, deps}}},
        Fail{"Invalid typed value " ++ qualified(key) ++ ": typed value source differs from its exported scope"})
    case None{} _ PkgEntry{key, file, body, scope, order, digest, _, _, +row, _, deps}:
      Done{Some{PkgEntry{key, file, body, scope, order, digest, origin,
        Bool.pick(String, String.eq(kind, "typed"), "", row), "", False{}, deps}}}

def parse_annotation(fields: List<&2, String>, body: String, file: String, +key: PkgKey, row: String, snapshot: PkgSnapshot,
    deps: List<&2, PkgKey>, typed_value: Maybe<&2, Values.Value>, proof_only: Bool) -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match fields snapshot:
    case Con{origin, Con{kind, _}} PkgSnapshot{_, _, scope, order, digest}:
      annotated_value(typed_value, proof_only, origin, kind,
        PkgEntry{key, file, body, scope, order, digest, "", "", row, False{}, deps})
    case _ _: Fail{"Incomplete scope metadata for " ++ qualified(key)}

def make_native(kind: PkgKind, +body: String, +file: String, +key: PkgKey, +snapshot: PkgSnapshot,
    deps: List<&2, PkgKey>, proof_only: Bool) -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match kind snapshot:
    case Comparison{} PkgSnapshot{path, _, scope, order, digest}:
      +as_proof = {Marker.legacy_file(path) || text_has_marker(body) : Bool}
      +filename = Bool.pick(String, as_proof, file, omit_suffix(file, ".n") ++ ".conjecture.n")
      Done{Some{PkgEntry{key, filename, body, scope, order, digest, "", "", "", False{}, deps}}}
    case Amount{} PkgSnapshot{_, _, scope, order, digest}:
      Bool.pick(Result<&2, &2, String, Maybe<&2, PkgEntry>>, proof_only, Done{None{}},
        Done{Some{PkgEntry{key, file, body, scope, order, digest, "", "", "", True{}, deps}}})
    case _ _: Fail{qualified(key) ++ " does not export the amount " ++ key_name(key) ++ " or a valid comparison"}

def checked_annotation(annotation: Maybe<&2, String>, +snapshot: PkgSnapshot, key: PkgKey, file: String,
    body: String, deps: List<&2, PkgKey>, proof_only: Bool) -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match annotation snapshot:
    case Some{+row} PkgSnapshot{_, _, +scope, _, _}:
      parse_annotation(String.split(row, '\t'), body, file, key, row, snapshot, deps,
        value_row(row, has_value(String, scope)), proof_only)
    case None{} _: Fail{"Invalid scope metadata for " ++ qualified(key)}

def entry_metadata(meta: Maybe<&2, String>, snapshot: PkgSnapshot, key: PkgKey,
    file: String, path: String, +body: String, deps: List<&2, PkgKey>, name: String, proof_only: Bool)
    -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match meta:
    case Some{m}: checked_annotation(meta_row(String.lines(m)), snapshot, key, file, body, deps, proof_only)
    case None{}:
      +kind = Bool.pick(PkgKind, String.ends_with(path, ".conjecture.n"), Comparison{}, native_kind(body, name))
      make_native(kind, body, file, key, snapshot, deps, proof_only)

def entry_file_name(key: PkgKey, leaf: String) -> String:
  match key:
    case PkgKey{modname, _}: modname ++ "." ++ leaf

def make_entry(parts: PkgSourceParts, +key: PkgKey, +snapshot: PkgSnapshot, proof_only: Bool) -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match parts snapshot:
    case PkgSourceParts{deps, body} PkgSnapshot{+path, _, scope, order, _}:
      entry_metadata(metadata(scope, order), snapshot, key, entry_file_name(key, Fs.path.file_name(path)), path,
        body, deps, key_name(key), proof_only)
    case _ _: Fail{"expected from Module import declaration at the start of the file"}

def length_bytes(count: Nat, +n: U32, acc: String) -> String:
  match count:
    case 0n: acc
    case 1n+rest:
      +byte = (n % 256 : U32)
      length_bytes(rest, (n / 256 : U32), SCon{Chr{byte}, acc})

def framed_bytes(suffix: String, body: String, measured: Bytes.Bytes & U32) -> String:
  (_, count) = measured
  suffix ++ SCon{Chr{0}, length_bytes(8n, count, body)}

def framed(suffix: String, +body: String) -> String:
  framed_bytes(suffix, body, Bytes.length(Bytes.from_string(body)))

def framed_optional(suffix: String, contents: Maybe<&2, String>) -> String:
  match contents:
    case None{}: ""
    case Some{body}: framed(suffix, body)

def digest_bytes(data: String) -> IO(String):
  import "./package_effects.c"

def revision(body: String, scope: Maybe<&2, String>, order: Maybe<&2, String>) -> IO(String):
  digest_bytes(framed("", body) ++ framed_optional(".scope", scope) ++ framed_optional(".order", order))

def snapshot(+path: String) -> IO(PkgSnapshot):
  do IO<PkgSnapshot>:
    +body : String <- read_raw(path)
    +scope : Maybe<&2, String> <- optional(path ++ ".scope")
    +order : Maybe<&2, String> <- optional(path ++ ".order")
    hash : String <- revision(body, scope, order)
    return PkgSnapshot{path, body, scope, order, hash}

def snapshot_digest(s: PkgSnapshot) -> String:
  match s:
    case PkgSnapshot{_, _, _, _, digest}: digest

def snap_parts(+s: PkgSnapshot, key: PkgKey, proof_only: Bool) -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match s:
    case PkgSnapshot{_, src, _, _, _}: make_entry(split_source(src), key, s, proof_only)

def existing_paths(paths: List<&2, String>) -> IO(List<&2, String>):
  match paths:
    case Nil{}: IO.pure(List<&2, String>, Nil{})
    case Con{+path, tail}:
      do IO<List<&2, String>>:
        present : Bool <- regular(path)
        +rest : List<&2, String> <- existing_paths(tail)
        return Bool.pick(List<&2, String>, present, Con{path, rest}, rest)

def possible_paths(dirs: List<&2, String>, +rel: String) -> List<&2, String>:
  match dirs:
    case Nil{}: Nil{}
    case Con{root, rest}:
      +base = Fs.path.join(root, rel)
      Con{base ++ ".n", Con{base ++ ".conjecture.n", possible_paths(rest, rel)}}

def rel_name(key: PkgKey) -> String:
  match key:
    case PkgKey{modname, decl}: String.join(String.split(modname, '.'), "/") ++ "/" ++ decl

def pin_value(value: Maybe<&2, J.Val>) -> String:
  match value:
    case Some{J.Str{digest}}: digest
    case _: ""

def pins_get(pins: Map<&2, J.Val>, name: String) -> String:
  pin_value(J.get.of(pins, name))

def choose_pinned(paths: List<&2, String>, +pin: String, +qual: String) -> IO(Result<&2, &2, String, PkgSnapshot>):
  match paths:
    case Nil{}: IO.pure(Result<&2, &2, String, PkgSnapshot>, Fail{"Locked N import changed: " ++ qual})
    case Con{path, rest}:
      do IO<Result<&2, &2, String, PkgSnapshot>>:
        +snap : PkgSnapshot <- snapshot(path)
        Bool.pick(IO(Result<&2, &2, String, PkgSnapshot>), String.eq(snapshot_digest(snap), pin),
          IO.pure(Result<&2, &2, String, PkgSnapshot>, Done{snap}), choose_pinned(rest, pin, qual))

def select_path(paths: List<&2, String>, +key: PkgKey, +pin: String, unpinned: Bool) -> IO(Result<&2, &2, String, PkgSnapshot>):
  match paths unpinned:
    case Nil{} _: IO.pure(Result<&2, &2, String, PkgSnapshot>, Fail{"Unknown N import " ++ qualified(key)})
    case Con{path, Nil{}} _:
      do IO<Result<&2, &2, String, PkgSnapshot>>:
        +snap : PkgSnapshot <- snapshot(path)
        return Bool.pick(Result<&2, &2, String, PkgSnapshot>,
          {String.is_empty(pin) || String.eq(snapshot_digest(snap), pin) : Bool}, Done{snap},
          Fail{"Locked N import changed: " ++ qualified(key)})
    case _ True{}:
      IO.pure(Result<&2, &2, String, PkgSnapshot>,
        Fail{"Ambiguous N import " ++ qualified(key) ++ ": " ++ String.join(paths, ", ")})
    case _ False{}: choose_pinned(paths, pin, qualified(key))

def select_nonself(self: Bool, snap: PkgSnapshot, +key: PkgKey, proof_only: Bool) -> Result<&2, &2, String, Maybe<&2, PkgEntry>>:
  match self:
    case True{}: Fail{"Self import " ++ qualified(key)}
    case False{}: snap_parts(snap, key, proof_only)

def check_selection(selection: Result<&2, &2, String, PkgSnapshot>, source: String, key: PkgKey, proof_only: Bool)
    -> IO(Result<&2, &2, String, Maybe<&2, PkgEntry>>):
  match selection:
    case Fail{message}: IO.pure(Result<&2, &2, String, Maybe<&2, PkgEntry>>, Fail{message})
    case Done{+snap}:
      match snap:
        case PkgSnapshot{path, _, _, _, _}:
          do IO<Result<&2, &2, String, Maybe<&2, PkgEntry>>>:
            actual : Result<&1, &1, U32 & String, String> <- realpath(path)
            return select_nonself(path_eq(source, actual), snap, key, proof_only)

def load_entry(context: PkgContext, +key: PkgKey, proof_only: Bool) -> IO(Result<&2, &2, String, Maybe<&2, PkgEntry>>):
  match context:
    case PkgContext{roots, source, pins, _}:
      +pin = pins_get(pins, qualified(key))
      do IO<Result<&2, &2, String, Maybe<&2, PkgEntry>>>:
        paths : List<&2, String> <- existing_paths(possible_paths(roots, rel_name(key)))
        selection : Result<&2, &2, String, PkgSnapshot> <- select_path(paths, key, pin, String.is_empty(pin))
        check_selection(selection, source, key, proof_only)

def present(entries: List<&2, PkgEntry>, +key: PkgKey) -> Bool:
  match entries:
    case Nil{}: False{}
    case Con{entry, rest}: {key_eq(key, entry_key(entry)) || present(rest, key) : Bool}

def conflict(entry: PkgEntry, installed: List<&2, PkgEntry>, +reserved: List<&2, String>) -> String:
  match entry:
    case PkgEntry{_, +file, _, scope, order, _, _, _, _, _, _}:
      +files = map_data(~PkgEntry, ~String, ~entry_file, installed)
      +available = List.append(&2, String, files, reserved)
      +filename_conflict = List.contains(~String, ~String.eq, available, file)
      +metadata_conflict = {has_value(String, scope) && List.contains(~String, ~String.eq, reserved, file ++ ".scope") ||
        has_value(String, order) && List.contains(~String, ~String.eq, reserved, file ++ ".order") : Bool}
      Bool.pick(String, filename_conflict, "Package filename collision: " ++ file,
        Bool.pick(String, metadata_conflict, "Package metadata collision: " ++ file, ""))

def dependency_jobs(deps: List<&2, PkgKey>, +ancestors: List<&2, PkgKey>, tail: List<&2, PkgJob>) -> List<&2, PkgJob>:
  match deps:
    case Nil{}: tail
    case Con{key, rest}: Con{Visit{key, ancestors, False{}}, dependency_jobs(rest, ancestors, tail)}

type WalkState is Data:
  WalkState{jobs: List<&2, PkgJob>, entries: List<&2, PkgEntry>}
  WalkError{error: String}

def install_step(problem: String, jobs: List<&2, PkgJob>, entries: List<&2, PkgEntry>) -> WalkState:
  match problem:
    case "": WalkState{jobs, entries}
    case _: WalkError{problem}

def resolve_step(loaded: Result<&2, &2, String, Maybe<&2, PkgEntry>>, ancestors: List<&2, PkgKey>,
    rest: List<&2, PkgJob>, entries: List<&2, PkgEntry>) -> WalkState:
  match loaded:
    case Fail{message}: WalkError{message}
    case Done{None{}}: WalkState{rest, entries}
    case Done{Some{+entry}}:
      match entry:
        case PkgEntry{_, _, _, _, _, _, _, _, _, _, deps}:
          WalkState{dependency_jobs(deps, ancestors, Con{Install{entry}, rest}), entries}

def visit(cycle: Bool, found: Bool, +key: PkgKey, ancestors: List<&2, PkgKey>, proof_only: Bool,
    rest: List<&2, PkgJob>, context: PkgContext, entries: List<&2, PkgEntry>) -> IO(WalkState):
  match cycle found:
    case True{} _:
      +chain = List.reverse(&2, PkgKey, Con{key, ancestors})
      IO.pure(WalkState, WalkError{"Cyclic import: " ++ String.join(map_data(~PkgKey, ~String, ~qualified, chain), " -> ")})
    case False{} True{}: IO.pure(WalkState, WalkState{rest, entries})
    case False{} False{}:
      do IO<WalkState>:
        loaded : Result<&2, &2, String, Maybe<&2, PkgEntry>> <- load_entry(context, key, proof_only)
        return resolve_step(loaded, Con{key, ancestors}, rest, entries)

def walk_step(job: PkgJob, rest: List<&2, PkgJob>, +context: PkgContext, +entries: List<&2, PkgEntry>) -> IO(WalkState):
  match job:
    case Visit{+key, +ancestors, proof_only}:
      visit(List.contains(~PkgKey, ~key_eq, ancestors, key), present(entries, key), key, ancestors, proof_only, rest, context, entries)
    case Install{+entry}:
      match context:
        case PkgContext{_, _, _, reserved}:
          IO.pure(WalkState, install_step(conflict(entry, entries, reserved), rest, Con{entry, entries}))

def walk_count(fuel: Nat, state: WalkState, +context: PkgContext) -> IO(Result<&2, &2, String, List<&2, PkgEntry>>):
  match fuel state:
    case _ WalkError{message}: IO.pure(Result<&2, &2, String, List<&2, PkgEntry>>, Fail{message})
    case _ WalkState{Nil{}, entries}: IO.pure(Result<&2, &2, String, List<&2, PkgEntry>>, Done{entries})
    case 0n _: IO.pure(Result<&2, &2, String, List<&2, PkgEntry>>, Fail{"Package dependency limit reached"})
    case 1n+remaining WalkState{Con{job, rest}, entries}:
      do IO<Result<&2, &2, String, List<&2, PkgEntry>>>:
        next : WalkState <- walk_step(job, rest, context, entries)
        walk_count(remaining, next, context)

def walk(jobs: List<&2, PkgJob>, context: PkgContext, entries: List<&2, PkgEntry>) -> IO(Result<&2, &2, String, List<&2, PkgEntry>>):
  walk_count(16384n, WalkState{jobs, entries}, context)

def require_entries(result: Result<&2, &2, String, List<&2, PkgEntry>>) -> IO(List<&2, PkgEntry>):
  match result:
    case Done{v}: IO.pure(List<&2, PkgEntry>, v)
    case Fail{e}: IO.die(List<&2, PkgEntry>, 1, e)

def normalized_dir(result: Result<&1, &1, U32 & String, String>, path: String) -> String:
  match result:
    case Done{p}: p
    case _: Fs.path.normalize(path)

def home_path(+path: String, +home: String) -> String:
  Bool.pick(String, String.eq(path, "~"), home,
    Bool.pick(String, String.starts_with(path, "~/"), home ++ String.drop(path, 1n), path))

def collect_roots(paths: List<&2, String>, +home: String, +seen: List<&2, String>) -> IO(List<&2, String>):
  match paths:
    case Nil{}: IO.pure(List<&2, String>, List.reverse(&2, String, seen))
    case Con{head, tail}:
      +path = home_path(head, home)
      do IO<List<&2, String>>:
        actual : Result<&1, &1, U32 & String, String> <- realpath(path)
        +normalized : String = normalized_dir(actual, path)
        collect_roots(tail, home, Bool.pick(List<&2, String>,
          List.contains(~String, ~String.eq, seen, normalized), seen, Con{normalized, seen}))

def env_or_empty(result: Result<&1, &1, U32 & String, String>) -> String:
  match result:
    case Done{value}: value
    case _: ""

def package_roots(root: String) -> IO(List<&2, String>):
  do IO<List<&2, String>>:
    paths : Result<&1, &1, U32 & String, String> <- IO.get_env("N_PATH")
    home : Result<&1, &1, U32 & String, String> <- IO.get_env("HOME")
    +extra : List<&2, String> = List.filter(~String, ~(p => Bool.not(String.is_empty(p))),
      String.split(env_or_empty(paths), ':'))
    collect_roots(Con{Fs.path.join(root, "stdlib"), extra}, env_or_empty(home), Nil{})

def directory_names(result: Result<&1, &1, U32 & String, List<&2, String>>) -> List<&2, String>:
  match result:
    case Done{names}: names
    case Fail{_}: Nil{}

def names_in(path: String) -> IO(List<&2, String>):
  do IO<List<&2, String>>:
    result : Result<&1, &1, U32 & String, List<&2, String>> <- Fs.list_dir(path)
    return directory_names(result)

type PkgFolder is Data:
  PkgFolder{path: String, module_name: String}

def add_module(+module_name: String, child: String) -> String:
  C.join(".", module_name, child)

type ScanTask is Data:
  ReadFolder{folder: PkgFolder}
  ScanFiles{names: List<&2, String>, folder: PkgFolder}
type ScanState is Data:
  ScanState{tasks: List<&2, ScanTask>, exports: List<&2, PkgCandidate>}

def scan_child(info: Result<&1, &1, U32 & String, Fs.Info>, valid_dir: Bool, +leaf: String, +path: String,
    +module_name: String, +todo: List<&2, ScanTask>, +result: List<&2, PkgCandidate>) -> IO(ScanState):
  match info valid_dir:
    case Done{Fs.Info{Fs.Directory{}, _, _}} True{}:
      do IO<ScanState>:
        actual : Result<&1, &1, U32 & String, String> <- realpath(path)
        +dirs : List<&2, ScanTask> = Bool.pick(List<&2, ScanTask>, path_eq(path, actual),
          Con{ReadFolder{PkgFolder{path, add_module(module_name, leaf)}}, todo}, todo)
        return ScanState{dirs, result}
    case Done{Fs.Info{Fs.Regular{}, _, _}} _:
      +name = omit_suffix(omit_suffix(leaf, ".n"), ".conjecture")
      +usable = {String.ends_with(leaf, ".n") && Bool.not(String.is_empty(module_name)) && Words.valid_label(name) : Bool}
      +next = Bool.pick(List<&2, PkgCandidate>, usable, Con{PkgCandidate{PkgKey{module_name, name}, path}, result}, result)
      IO.pure(ScanState, ScanState{todo, next})
    case _ _: IO.pure(ScanState, ScanState{todo, result})

def scan(fuel: Nat, state: ScanState) -> IO(List<&2, PkgCandidate>):
  match fuel state:
    case _ ScanState{Nil{}, result}: IO.pure(List<&2, PkgCandidate>, List.reverse(&2, PkgCandidate, result))
    case 0n _: IO.die(List<&2, PkgCandidate>, 1, "Package catalog scan limit reached")
    case 1n+remaining ScanState{Con{ReadFolder{PkgFolder{+folder, module_name}}, todo}, result}:
      do IO<List<&2, PkgCandidate>>:
        names : List<&2, String> <- names_in(folder)
        scan(remaining, ScanState{Con{ScanFiles{names, PkgFolder{folder, module_name}}, todo}, result})
    case 1n+remaining ScanState{Con{ScanFiles{Nil{}, _}, todo}, result}:
      scan(remaining, ScanState{todo, result})
    case 1n+remaining ScanState{Con{ScanFiles{Con{+leaf, tail}, PkgFolder{+folder, +module_name}}, todo}, result}:
      +path = Fs.path.join(folder, leaf)
      do IO<List<&2, PkgCandidate>>:
        info : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(path)
        next : ScanState <- scan_child(info, Words.word_name(leaf), leaf, path, module_name,
          Con{ScanFiles{tail, PkgFolder{folder, module_name}}, todo}, result)
        scan(remaining, next)

def root_tasks(paths: List<&2, String>) -> List<&2, ScanTask>:
  match paths:
    case Nil{}: Nil{}
    case Con{path, rest}: Con{ReadFolder{PkgFolder{path, ""}}, root_tasks(rest)}

def optional_candidates(discover: Bool, paths: List<&2, String>) -> IO(List<&2, PkgCandidate>):
  match discover:
    case False{}: IO.pure(List<&2, PkgCandidate>, Nil{})
    case True{}: scan(65536n, ScanState{root_tasks(paths), Nil{}})

def staged_candidate(entry: PkgEntry, key: PkgKey, allow_statements: Bool, original: List<&2, PkgEntry>,
    updated: List<&2, PkgEntry>) -> List<&2, PkgEntry>:
  match entry:
    case PkgEntry{_, _, _, _, _, _, _, _, +value, +amount, _}:
      Bool.pick(List<&2, PkgEntry>, {allow_statements || amount || Bool.not(String.is_empty(value)) : Bool}, updated, original)

def discovered(result: Result<&2, &2, String, List<&2, PkgEntry>>, key: PkgKey, allow_statements: Bool,
    fallback: List<&2, PkgEntry>) -> List<&2, PkgEntry>:
  match result:
    case Done{Con{+entry, rest}}: staged_candidate(entry, key, allow_statements, fallback, Con{entry, rest})
    case _: fallback

def discover_candidate(skip: Bool, +key: PkgKey, allow_statements: Bool, context: PkgContext,
    +entries: List<&2, PkgEntry>) -> IO(List<&2, PkgEntry>):
  match skip:
    case True{}: IO.pure(List<&2, PkgEntry>, entries)
    case False{}:
      do IO<List<&2, PkgEntry>>:
        built : Result<&2, &2, String, List<&2, PkgEntry>> <- walk([Visit{key, Nil{}, False{}}], context, entries)
        return discovered(built, key, allow_statements, entries)

def discover_entries(catalog: List<&2, PkgCandidate>, +context: PkgContext, +allow_statements: Bool,
    +entries: List<&2, PkgEntry>) -> IO(List<&2, PkgEntry>):
  match catalog:
    case Nil{}: IO.pure(List<&2, PkgEntry>, entries)
    case Con{PkgCandidate{+key, _}, tail}:
      do IO<List<&2, PkgEntry>>:
        updated : List<&2, PkgEntry> <- discover_candidate(present(entries, key), key, allow_statements, context, entries)
        discover_entries(tail, context, allow_statements, updated)

def string_values(pairs: List<&2, Sigma<&2, &2, String, _ => J.Val>>) -> Bool:
  match pairs:
    case Nil{}: True{}
    case Con{(_, J.Str{s}), rest}: {Nat.is_eq(String.length(s), 64n) && string_values(rest) : Bool}
    case _: False{}

def checked_pins(valid: Bool, pins: Map<&2, J.Val>, file: String) -> IO(Map<&2, J.Val>):
  match valid:
    case True{}: IO.pure(Map<&2, J.Val>, pins)
    case False{}: IO.die(Map<&2, J.Val>, 1, "Invalid package pins in " ++ file)

def pin_object(maybe: Maybe<&2, J.Val>, file: String) -> IO(Map<&2, J.Val>):
  match maybe:
    case Some{J.Obj{+pins}}: checked_pins(string_values(Map.to_list(&2, J.Val, pins)), pins, file)
    case _: IO.die(Map<&2, J.Val>, 1, "Invalid package pins in " ++ file)

def read_pin_text(contents: Maybe<&2, String>, file: String) -> IO(Map<&2, J.Val>):
  match contents:
    case None{}: IO.pure(Map<&2, J.Val>, Map.new(&2, J.Val))
    case Some{s}: pin_object(J.parse(s), file)

def read_pins(+file: String) -> IO(Map<&2, J.Val>):
  do IO<Map<&2, J.Val>>:
    contents : Maybe<&2, String> <- optional(file)
    read_pin_text(contents, file)

def is_sibling(+name: String) -> Bool:
  {String.starts_with(name, ".n-lean-catalog") || String.ends_with(name, ".n") ||
    String.ends_with(name, ".n.scope") || String.ends_with(name, ".n.order") : Bool}

def reserve_siblings(names: List<&2, String>, +parent: String) -> IO(List<&2, String>):
  match names:
    case Nil{}: IO.pure(List<&2, String>, Nil{})
    case Con{+name, rest}:
      do IO<List<&2, String>>:
        exists : Bool <- regular(Fs.path.join(parent, name))
        +tail : List<&2, String> <- reserve_siblings(rest, parent)
        return Bool.pick(List<&2, String>, exists, Con{name, tail}, tail)

def write_entry(entry: PkgEntry, +folder: String) -> IO(Unit):
  match entry:
    case PkgEntry{_, file, body, scope, order, _, _, _, _, _, _}:
      +path = Fs.path.join(folder, file)
      do IO<Unit>:
        write_raw(path, body)
        put_optional(path ++ ".scope", scope)
        put_optional(path ++ ".order", order)

def write_packages(entries: List<&2, PkgEntry>, +folder: String) -> IO(Unit):
  match entries:
    case Nil{}: IO.pure(Unit, Unit{})
    case Con{e, tail}:
      do IO<Unit>:
        write_entry(e, folder)
        write_packages(tail, folder)

def write_sibling(skip: Bool, +name: String, parent: String, folder: String) -> IO(Unit):
  match skip:
    case True{}: IO.pure(Unit, Unit{})
    case False{}: IO.try(Unit, symlink(Fs.path.join(parent, name), Fs.path.join(folder, name)))

def write_siblings(names: List<&2, String>, +parent: String, +folder: String, +base: String) -> IO(Unit):
  match names:
    case Nil{}: IO.pure(Unit, Unit{})
    case Con{+name, rest}:
      do IO<Unit>:
        write_sibling(String.eq(name, base), name, parent, folder)
        write_siblings(rest, parent, folder, base)

def amount_exports(entries: List<&2, PkgEntry>, +direct: List<&2, PkgKey>) -> List<&2, Vocabulary.Export>:
  match entries:
    case Nil{}: Nil{}
    case Con{PkgEntry{+key, _, _, _, _, digest, _, _, _, True{}, _}, rest}:
      Con{Vocabulary.Export{qualified(key), key_name(key), digest, List.contains(~PkgKey, ~key_eq, direct, key)},
        amount_exports(rest, direct)}
    case Con{_, rest}: amount_exports(rest, direct)

def rewrite_refs(deps: List<&2, PkgKey>) -> String:
  match deps:
    case Nil{}: ""
    case Con{+key, rest}: "\t" ++ key_name(key) ++ "=" ++ qualified(key) ++ rewrite_refs(rest)

def binding_row(alias: String, file: String, label: String, deps: List<&2, PkgKey>) -> String:
  alias ++ "\t" ++ file ++ "\t" ++ label ++ rewrite_refs(deps)

def amount_rows(entries: List<&2, PkgEntry>, +exports: List<&2, Vocabulary.Export>) -> List<&2, String>:
  match entries:
    case Nil{}: Nil{}
    case Con{PkgEntry{+key, +file, _, _, _, _, _, _, _, True{}, +deps}, rest}:
      +name = key_name(key)
      +qualified_name = qualified(key)
      +tail : List<&2, String> = Con{binding_row(qualified_name, file, name, deps), amount_rows(rest, exports)}
      List.filter.put(String, binding_row(name, file, name, deps), tail,
        List.contains(~String, ~String.eq, Vocabulary.keys(Vocabulary.choices(name, exports)), qualified_name))
    case Con{_, rest}: amount_rows(rest, exports)

def rule_rows(entries: List<&2, PkgEntry>) -> List<&2, String>:
  match entries:
    case Nil{}: Nil{}
    case Con{PkgEntry{_, _, _, _, _, _, _, "", _, _, _}, tail}: rule_rows(tail)
    case Con{PkgEntry{_, _, _, _, _, _, _, row, _, _, _}, tail}: Con{row, rule_rows(tail)}

def entry_json(entry: PkgEntry) -> J.Val:
  match entry:
    case PkgEntry{_, _, _, _, _, digest, +origin, _, _, _, _}:
      +base = Map.set(&2, J.Val, Map.new(&2, J.Val), "sha256", J.Str{digest})
      J.Obj{Bool.pick(Map<&2, J.Val>, String.is_empty(origin), base, Map.set(&2, J.Val, base, "origin", J.Str{origin}))}

def key_json(key: PkgKey) -> J.Val:
  J.Str{qualified(key)}

def entry_links(entry: PkgEntry) -> J.Val:
  match entry:
    case PkgEntry{_, file, _, _, _, _, _, _, _, _, deps}:
      J.Arr{Con{J.Str{file}, map_data(~PkgKey, ~J.Val, ~(key_json), deps)}}

def manifest(entries: List<&2, PkgEntry>, +records: Map<&2, J.Val>, +files: Map<&2, J.Val>) ->
    Map<&2, J.Val> & Map<&2, J.Val>:
  match entries:
    case Nil{}: (records, files)
    case Con{+entry, rest}:
      +name = qualified(entry_key(entry))
      manifest(rest, Map.set(&2, J.Val, records, name, entry_json(entry)),
        Map.set(&2, J.Val, files, name, entry_links(entry)))

def value_exports(entries: List<&2, PkgEntry>, +direct: List<&2, PkgKey>) -> List<&2, Vocabulary.Export>:
  match entries:
    case Nil{}: Nil{}
    case Con{PkgEntry{_, _, _, _, _, _, _, _, "", _, _}, rest}: value_exports(rest, direct)
    case Con{PkgEntry{+key, _, _, _, _, digest, _, _, _, _, _}, rest}:
      Con{Vocabulary.Export{qualified(key), key_name(key), digest, List.contains(~PkgKey, ~key_eq, direct, key)},
        value_exports(rest, direct)}

def selected_value(entries: List<&2, PkgEntry>, +key: String) -> String:
  match entries:
    case Nil{}: ""
    case Con{PkgEntry{own, _, _, _, _, _, _, _, value, _, _}, rest}:
      Bool.pick(String, String.eq(key, qualified(own)), value, selected_value(rest, key))

def value_as(parsed: Maybe<&2, Values.Value>, label: String) -> Maybe<&2, Values.Value>:
  match parsed:
    case None{}: None{}
    case Some{Values.Value{_, level, nodes}}: Some{Values.Value{label, level, nodes}}

def bound_value(entries: List<&2, PkgEntry>, key: String, label: String) -> Maybe<&2, Values.Value>:
  value_as(Values.read(String.split(selected_value(entries, key), '\t')), label)

def write_value_scope(linked: Result<&2, &2, String, String>, +entry: String, stage: String,
    keys: List<&2, String>) -> IO(Unit):
  match linked:
    case Done{scope}:
      do IO<Unit>:
        FileIO.write_all(entry ++ ".scope", scope)
        FileIO.write_all(Fs.path.join(stage, "resolved.json"), J.encode(J.Arr{map_data(~String, ~J.Val, ~(s => J.Str{s}), keys)}))
    case Fail{message}: IO.die(Unit, 1, message)

def typed_choices(left: List<&2, String>, right: List<&2, String>, +a: String, +b: String, +entries: List<&2, PkgEntry>,
    entry: String, stage: String) -> IO(Unit):
  match left right:
    case Nil{} Nil{}: IO.pure(Unit, Unit{})
    case Con{+first, Nil{}} Con{+second, Nil{}}:
      write_value_scope(Values.equality(bound_value(entries, first, a), bound_value(entries, second, b)), entry, stage,
        Bool.pick(List<&2, String>, String.eq(first, second), [first], [first, second]))
    case _ _:
      +reads = List.append(&2, String, left, right)
      IO.die(Unit, 1, "Cannot resolve typed comparison " ++ a ++ " ≅ " ++ b ++ " with exports " ++ String.join(reads, ", "))

def link_operands(parsed: Values.Operands, +entries: List<&2, PkgEntry>, +exports: List<&2, Vocabulary.Export>,
    entry: String, stage: String) -> IO(Unit):
  match parsed:
    case Values.NoOperands{}: IO.pure(Unit, Unit{})
    case Values.ComparisonOperands{+a, +b}: typed_choices(Vocabulary.keys(Vocabulary.choices(a, exports)),
      Vocabulary.keys(Vocabulary.choices(b, exports)), a, b, entries, entry, stage)

def link_values(scope: Maybe<&2, String>, order: Maybe<&2, String>, body: String, entries: List<&2, PkgEntry>,
    exports: List<&2, Vocabulary.Export>, entry: String, stage: String) -> IO(Unit):
  match scope order:
    case None{} None{}: link_operands(Values.operands(source_compilation(body, True{})), entries, exports, entry, stage)
    case _ _: IO.pure(Unit, Unit{})

def write_list(rows: List<&2, String>, file: String) -> IO(Unit):
  match rows:
    case Nil{}: IO.pure(Unit, Unit{})
    case _: write_raw(file, String.join(rows, "\n") ++ "\n")

def write_rules(rows: List<&2, String>, +file: String, prior: Maybe<&2, String>) -> IO(Unit):
  match rows:
    case Nil{}: IO.pure(Unit, Unit{})
    case _:
      do IO<Unit>:
        removed : Result<&1, &1, U32 & String, Unit> <- Fs.remove(file)
        write_raw(file, String.join(rows, "\n") ++ "\n" ++ maybe_text(prior))

def write_manifest(+stage: String, entry: String, direct: List<&2, PkgKey>, bundle: Map<&2, J.Val> & Map<&2, J.Val>) -> IO(Unit):
  (records, links) = bundle
  do IO<Unit>:
    FileIO.write_all(Fs.path.join(stage, "entry"), entry ++ "\n")
    FileIO.write_all(Fs.path.join(stage, "records.json"), J.encode(J.Obj{records}) ++ "\n")
    FileIO.write_all(Fs.path.join(stage, "links.json"), J.encode(J.Obj{links}) ++ "\n")
    FileIO.write_all(Fs.path.join(stage, "direct.json"), J.encode(J.Arr{map_data(~PkgKey, ~J.Val, ~key_json, direct)}) ++ "\n")

def persist_stage(stage: String, entry: String, direct: List<&2, PkgKey>, entries: List<&2, PkgEntry>) -> IO(Unit):
  write_manifest(stage, entry, direct, manifest(entries, Map.new(&2, J.Val), Map.new(&2, J.Val)))

def without_companions(names: List<&2, String>, +base: String) -> List<&2, String>:
  match names:
    case Nil{}: Nil{}
    case Con{+name, rest}: List.filter.put(String, name, without_companions(rest, base),
      {Bool.not(String.eq(name, base ++ ".scope") || String.eq(name, base ++ ".order")) : Bool})

def materialize(+entries: List<&2, PkgEntry>, +direct: List<&2, PkgKey>, +source: String, +stage: String,
    +body: String, +reserved: List<&2, String>) -> IO(Unit):
  match entries:
    case Nil{}: persist_stage(stage, source, direct, entries)
    case _:
      +folder = Fs.path.join(stage, "library")
      +base = Fs.path.file_name(source)
      +parent = Fs.path.parent(source)
      +entry = Fs.path.join(folder, base)
      +catalog = Fs.path.join(folder, ".n-lean-catalog")
      do IO<Unit>:
        IO.try(Unit, Fs.mkdir(folder))
        +scope : Maybe<&2, String> <- optional(source ++ ".scope")
        +order : Maybe<&2, String> <- optional(source ++ ".order")
        write_raw(entry, body)
        put_optional(entry ++ ".scope", scope)
        put_optional(entry ++ ".order", order)
        +symlinks : List<&2, String> = without_companions(reserved, base)
        write_siblings(symlinks, parent, folder, base)
        write_packages(entries, folder)
        write_list(List.sort(~String, ~String.is_le, amount_rows(entries, amount_exports(entries, direct))), Fs.path.join(folder, ".n-amount-imports"))
        prior : Maybe<&2, String> <- optional(catalog)
        write_rules(rule_rows(entries), catalog, prior)
        link_values(scope, order, body, entries, value_exports(entries, direct), entry, stage)
        persist_stage(stage, entry, direct, entries)

def resolve_catalog(+direct: List<&2, PkgKey>, +available: List<&2, PkgCandidate>, roots: List<&2, String>,
    +source: String, +stage: String, body: String, discover: Bool) -> IO(Unit):
  match direct available:
    case Nil{} Nil{}: persist_stage(stage, source, Nil{}, Nil{})
    case _ _:
      +parent = Fs.path.parent(source)
      do IO<Unit>:
        pins : Map<&2, J.Val> <- read_pins(Fs.path.join(parent, "n.lock"))
        siblings : List<&2, String> <- names_in(parent)
        +reserved : List<&2, String> <- reserve_siblings(List.filter(~String, ~(name => is_sibling(name)), siblings), parent)
        +context : PkgContext = PkgContext{roots, source, pins, reserved}
        built : Result<&2, &2, String, List<&2, PkgEntry>> <- walk(dependency_jobs(direct, Nil{}, Nil{}), context, Nil{})
        explicit : List<&2, PkgEntry> <- require_entries(built)
        all : List<&2, PkgEntry> <- discover_entries(available, context, discover, explicit)
        materialize(List.reverse(&2, PkgEntry, all), direct, source, stage, body, reserved)

def resolve_all(top: PkgSourceParts, root: String, source: String, stage: String, discover: Bool) -> IO(Unit):
  match top:
    case BadHeader{}: IO.die(Unit, 1, "expected from Module import declaration at the start of the file")
    case PkgSourceParts{direct, body}:
      do IO<Unit>:
        +roots : List<&2, String> <- package_roots(root)
        available : List<&2, PkgCandidate> <- optional_candidates(True{}, roots)
        resolve_catalog(direct, available, roots, source, stage, body, discover)

def link(root: String, source: String, stage: String, discover: Bool) -> IO(Unit):
  do IO<Unit>:
    +absolute : String <- IO.try(String, realpath(source))
    +work : String <- IO.try(String, realpath(stage))
    +original : String <- read_raw(absolute)
    write_raw(Fs.path.join(work, "original"), original)
    resolve_all(split_source(original), root, absolute, work, discover)

def checked_json(parsed: Maybe<&2, J.Val>, path: String) -> IO(J.Val):
  match parsed:
    case Some{value}: IO.pure(J.Val, value)
    case None{}: IO.die(J.Val, 1, "Invalid JSON in " ++ path)

def json_at(+path: String) -> IO(J.Val):
  do IO<J.Val>:
    text : String <- read_raw(path)
    checked_json(J.parse(text), path)

def json_map(value: J.Val) -> Map<&2, J.Val>:
  match value:
    case J.Obj{map}: map
    case _: Map.new(&2, J.Val)

def text_array(vals: List<&2, J.Val>) -> List<&2, String>:
  match vals:
    case Nil{}: Nil{}
    case Con{J.Str{s}, tail}: Con{s, text_array(tail)}
    case Con{_, tail}: text_array(tail)

def json_strings(value: J.Val) -> List<&2, String>:
  match value:
    case J.Arr{values}: text_array(values)
    case _: Nil{}

def map_strings(value: Maybe<&2, J.Val>) -> List<&2, String>:
  match value:
    case Some{v}: json_strings(v)
    case None{}: Nil{}

def link_info(links: Map<&2, J.Val>, key: String) -> List<&2, String>:
  map_strings(J.get.of(links, key))

def field(record: J.Val, key: String) -> String:
  match record:
    case J.Obj{obj}: pins_get(obj, key)
    case _: ""

type ClosureState is Data:
  ClosureState{pending: List<&2, String>, seen: Map<&2, J.Val>}

def visit_record(known: Maybe<&2, J.Val>, found: Maybe<&2, J.Val>, +key: String, tail: List<&2, String>,
    seen: Map<&2, J.Val>, links: Map<&2, J.Val>) -> ClosureState:
  match known found:
    case None{} Some{record}:
      +deps = List.tail(&2, String, link_info(links, key))
      ClosureState{List.append(&2, String, deps, tail), Map.set(&2, J.Val, seen, key, record)}
    case _ _: ClosureState{tail, seen}

def closure_count(fuel: Nat, state: ClosureState, +records: Map<&2, J.Val>, +links: Map<&2, J.Val>)
    -> Map<&2, J.Val>:
  match fuel state:
    case _ ClosureState{Nil{}, seen}: seen
    case 0n ClosureState{_, seen}: seen
    case 1n+remaining ClosureState{Con{+key, tail}, +seen}:
      closure_count(remaining, visit_record(J.get.of(seen, key), J.get.of(records, key), key, tail, seen, links), records, links)

def closure(todo: List<&2, String>, records: Map<&2, J.Val>, links: Map<&2, J.Val>) -> Map<&2, J.Val>:
  closure_count(16384n, ClosureState{todo, Map.new(&2, J.Val)}, records, links)

def last_text(last: Maybe<&2, String>) -> String:
  match last:
    case Some{value}: value
    case None{}: ""

def tail_name(name: String, sep: Char) -> String:
  last_text(List.last(&2, String, String.split(name, sep)))

def line_key(+name: String) -> String:
  +leaf = tail_name(name, '.')
  import_line(PkgKey{omit_suffix(name, "." ++ leaf), leaf})

def linked_file_used(link: List<&2, String>, record: J.Val, +lean: String, +applied: List<&2, String>,
    constants: List<&2, String>) -> Bool:
  match link:
    case Con{+filename, _}:
      +origin = field(record, "origin")
      {List.contains(~String, ~String.eq, applied, filename) || String.contains(lean, "-- " ++ filename ++ " defines ") ||
        Bool.not(String.is_empty(origin)) && List.contains(~String, ~String.eq, constants, origin) : Bool}
    case _: False{}

def record_used(key: String, record: J.Val, lean: String, applied: List<&2, String>,
    constants: List<&2, String>, links: Map<&2, J.Val>) -> Bool:
  linked_file_used(link_info(links, key), record, lean, applied, constants)

def find_used(pairs: List<&2, Sigma<&2, &2, String, _ => J.Val>>, +lean: String, +applied: List<&2, String>,
    +constants: List<&2, String>, +links: Map<&2, J.Val>, +direct: List<&2, String>) -> List<&2, String>:
  match pairs:
    case Nil{}: Nil{}
    case Con{(+key, record), tail}:
      +remaining = find_used(tail, lean, applied, constants, links, direct)
      +used = {List.contains(~String, ~String.eq, direct, key) ||
        record_used(key, record, lean, applied, constants, links) : Bool}
      Bool.pick(List<&2, String>, used, Con{key, remaining}, remaining)

def inherited(keys: List<&2, String>, +links: Map<&2, J.Val>) -> List<&2, String>:
  match keys:
    case Nil{}: Nil{}
    case Con{key, tail}:
      List.append(&2, String, List.tail(&2, String, link_info(links, key)), inherited(tail, links))

def roots_only(used: List<&2, String>, +deps: List<&2, String>, +direct: List<&2, String>) -> List<&2, String>:
  match used:
    case Nil{}: Nil{}
    case Con{+key, rest}: List.filter.put(String, key, roots_only(rest, deps, direct),
      {List.contains(~String, ~String.eq, direct, key) || Bool.not(List.contains(~String, ~String.eq, deps, key)) : Bool})

def reports(+used: List<&2, String>, links: Map<&2, J.Val>, direct: List<&2, String>) -> List<&2, String>:
  List.sort(~String, ~String.is_le, roots_only(used, inherited(used, links), direct))

def provenance(pairs: List<&2, Sigma<&2, &2, String, _ => J.Val>>) -> List<&2, String>:
  match pairs:
    case Nil{}: Nil{}
    case Con{(name, obj), tail}:
      Con{"-- N package pin " ++ name ++ " " ++ field(obj, "sha256") ++ "\n", provenance(tail)}

def pinned_provenance(records: Map<&2, J.Val>) -> String:
  +rows = provenance(Map.to_list(&2, J.Val, records))
  String.join(List.sort(~String, ~String.is_le, rows), "")

def postamble(names: List<&2, String>, records: Map<&2, J.Val>) -> String:
  match names:
    case Nil{}: ""
    case _:
      "\n" ++ String.join(map_data(~String, ~String, ~(name => "-- " ++ line_key(name) ++ "\n"), names), "") ++ pinned_provenance(records)

def prefixed(lines: List<&2, String>, +prefix: String) -> List<&2, String>:
  match lines:
    case Nil{}: Nil{}
    case Con{+line, rest}:
      +trimmed = String.trim(line)
      +tail = prefixed(rest, prefix)
      Bool.pick(List<&2, String>, String.starts_with(trimmed, prefix),
        Con{String.drop(trimmed, String.length(prefix)), tail}, tail)

def replay_origins(lines: List<&2, String>) -> List<&2, String>:
  match lines:
    case Nil{}: Nil{}
    case Con{+line, tail}:
      +trimmed = String.trim(line)
      +rest = replay_origins(tail)
      Bool.pick(List<&2, String>, String.contains(trimmed, "N applied "),
        Con{tail_name(trimmed, ' '), rest}, rest)

def parsed_constants(parsed: Maybe<&2, J.Val>) -> List<&2, String>:
  match parsed:
    case Some{v}: map_data(~String, ~String, ~(s => tail_name(s, ':')), json_strings(v))
    case None{}: Nil{}

def step_constants(contents: String) -> List<&2, String>:
  parsed_constants(J.parse(contents))

def optional_arg(+path: String) -> IO(String):
  match path:
    case "-": IO.pure(String, "")
    case "": IO.pure(String, "")
    case _: read_raw(path)

def write_annotated(+suffix: String, path: String, lean: String) -> IO(Unit):
  match suffix:
    case "": IO.pure(Unit, Unit{})
    case _: write_raw(path, lean ++ suffix)

def resolved_imports(data: Maybe<&2, String>) -> List<&2, String>:
  match data:
    case None{}: Nil{}
    case Some{text}: map_strings(J.parse(text))

def annotate(+stage: String, +lean_file: String, steps_file: String, replay_file: String) -> IO(Unit):
  do IO<Unit>:
    +records_json : J.Val <- json_at(Fs.path.join(stage, "records.json"))
    +links_json : J.Val <- json_at(Fs.path.join(stage, "links.json"))
    +direct_json : J.Val <- json_at(Fs.path.join(stage, "direct.json"))
    auto_used : Maybe<&2, String> <- optional(Fs.path.join(stage, "resolved.json"))
    +lean : String <- read_raw(lean_file)
    steps : String <- optional_arg(steps_file)
    replay : String <- optional_arg(replay_file)
    +links : Map<&2, J.Val> = json_map(links_json)
    +records : Map<&2, J.Val> = json_map(records_json)
    +direct : List<&2, String> = json_strings(direct_json)
    +applied : List<&2, String> = prefixed(String.lines(lean), "-- N applied ")
    +constants : List<&2, String> = List.append(&2, String, step_constants(steps),
      List.append(&2, String, prefixed(applied, "Lean theorem "), replay_origins(String.lines(replay))))
    +used : List<&2, String> = find_used(Map.to_list(&2, J.Val, records), lean, applied, constants, links,
      List.append(&2, String, direct, resolved_imports(auto_used)))
    +reported : List<&2, String> = reports(used, links, direct)
    +pinset : Map<&2, J.Val> = closure(reported, records, links)
    write_annotated(postamble(reported, pinset), lean_file, lean)
    FileIO.write_all(Fs.path.join(stage, "used-roots.json"), J.encode(J.Arr{map_data(~String, ~J.Val, ~(s => J.Str{s}), reported)}) ++ "\n")
    IO.print(J.encode(J.Obj{pinset}))

def merge_pins(pairs: List<&2, Sigma<&2, &2, String, _ => J.Val>>, +pins: Map<&2, J.Val>) -> Result<&2, &2, String, Map<&2, J.Val>>:
  match pairs:
    case Nil{}: Done{pins}
    case Con{(+name, entry), tail}:
      +digest = field(entry, "sha256")
      +old = pins_get(pins, name)
      Bool.pick(Result<&2, &2, String, Map<&2, J.Val>>,
        {Nat.is_eq(String.length(digest), 64n) && (String.is_empty(old) || String.eq(old, digest)) : Bool},
        merge_pins(tail, Map.set(&2, J.Val, pins, name, J.Str{digest})),
        Fail{"Conflicting locked revision for " ++ name})

def pretty_pin_rows(pairs: List<&2, Sigma<&2, &2, String, _ => J.Val>>) -> List<&2, String>:
  match pairs:
    case Nil{}: Nil{}
    case Con{(name, value), tail}:
      Con{"  " ++ J.encode(J.Str{name}) ++ ": " ++ J.encode(value), pretty_pin_rows(tail)}

def pretty_pins(pins: Map<&2, J.Val>) -> String:
  "{\n" ++ String.join(List.sort(~String, ~String.is_le, pretty_pin_rows(Map.to_list(&2, J.Val, pins))), ",\n") ++ "\n}\n"

def save_header(additions: List<&2, String>, source: String, body: String) -> IO(Unit):
  match additions:
    case Nil{}: IO.pure(Unit, Unit{})
    case _:
      IO.try(Unit, replace_file(source, String.join(map_data(~String, ~String, ~(name => line_key(name)), additions), "\n") ++ "\n" ++ body))

def save_pins(merged: Result<&2, &2, String, Map<&2, J.Val>>, lockfile: String,
    additions: List<&2, String>, source: String, original: String) -> IO(Unit):
  match merged:
    case Fail{e}: IO.die(Unit, 1, e)
    case Done{pins}:
      do IO<Unit>:
        IO.try(Unit, replace_file(lockfile, pretty_pins(pins)))
        save_header(additions, source, original)

def checked_save(same: Bool, +source: String, keys: List<&2, String>, used: List<&2, Sigma<&2, &2, String, _ => J.Val>>, body: String) -> IO(Unit):
  match same:
    case False{}: IO.die(Unit, 1, "The N source changed while its proof was being checked.")
    case True{}:
      +lockfile = Fs.path.join(Fs.path.parent(source), "n.lock")
      do IO<Unit>:
        pins : Map<&2, J.Val> <- read_pins(lockfile)
        save_pins(merge_pins(used, pins), lockfile, keys, source, body)

def new_imports(roots: List<&2, String>, +direct: List<&2, String>) -> List<&2, String>:
  match roots:
    case Nil{}: Nil{}
    case Con{+key, rest}: List.filter.put(String, key, new_imports(rest, direct),
      Bool.not(List.contains(~String, ~String.eq, direct, key)))

def save_used(+absolute: String, +stage: String, pairs: List<&2, Sigma<&2, &2, String, _ => J.Val>>) -> IO(Unit):
  match pairs:
    case Nil{}: IO.pure(Unit, Unit{})
    case _:
      do IO<Unit>:
        direct_json : J.Val <- json_at(Fs.path.join(stage, "direct.json"))
        roots_json : J.Val <- json_at(Fs.path.join(stage, "used-roots.json"))
        +original : String <- read_raw(Fs.path.join(stage, "original"))
        +fd : U32 <- IO.try(U32, lock_dir(Fs.path.parent(absolute)))
        current : String <- read_raw(absolute)
        +direct : List<&2, String> = json_strings(direct_json)
        additions : List<&2, String> = new_imports(json_strings(roots_json), direct)
        checked_save(String.eq(current, original), absolute, additions, pairs, original)
        unlock_dir(fd)

def save(+stage: String, source: String, used_file: String) -> IO(Unit):
  do IO<Unit>:
    absolute : String <- IO.try(String, realpath(source))
    used : J.Val <- json_at(used_file)
    save_used(absolute, stage, Map.to_list(&2, J.Val, json_map(used)))

def dispatch(args: List<String>) -> IO(Unit):
  match args:
    case Con{"link", Con{root, Con{source, Con{stage, Con{"explicit", Nil{}}}}}}: link(root, source, stage, False{})
    case Con{"link", Con{root, Con{source, Con{stage, Con{"discover", Nil{}}}}}}: link(root, source, stage, True{})
    case Con{"annotate", Con{stage, Con{lean, Nil{}}}}: annotate(stage, lean, "", "")
    case Con{"annotate", Con{stage, Con{lean, Con{steps, Nil{}}}}}: annotate(stage, lean, steps, "")
    case Con{"annotate", Con{stage, Con{lean, Con{steps, Con{replay, Nil{}}}}}}: annotate(stage, lean, steps, replay)
    case Con{"save", Con{stage, Con{source, Con{used, Nil{}}}}}: save(stage, source, used)
    case _: IO.die(Unit, 2, "expected link ROOT SOURCE STAGE explicit|discover, annotate STAGE LEAN [STEPS [REPLAY]], or save STAGE SOURCE USED")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch(args)
