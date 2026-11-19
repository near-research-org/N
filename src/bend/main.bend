import Base
import bend-kit-bytes@0.3.2.0/bytes.bend as Bytes
import bend-kit-files@0.1.0.0/files.bend as Fs
import ./Read.bend as R
import ./Emit.bend as E
import ./Canonical.bend as C
import ./CanonicalLean.bend as L
import ./CanonicalChain.bend as Chain
import ./CanonicalAuto.bend as Auto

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

def report_canonical_check(result: C.Compilation) -> IO(Unit):
  match result:
    case C.Rejected{message}:
      IO.die(Unit, 1, message)
    case C.Compiled{_, scopes, statements}:
      IO.print("N syntax valid: " ++ Nat.show(scopes) ++ " scope(s), " ++ Nat.show(statements) ++ " statement/expression(s); semantics not checked")

def report_canonical_transpile(result: C.Compilation, output: Maybe<&2, String>) -> IO(Unit):
  match result:
    case C.Rejected{message}:
      IO.die(Unit, 1, message)
    case C.Compiled{document, _, _}:
      emit_target(output, C.document_json(document))

def run_check(path: String) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    report_canonical_check(C.compile(raw))

def run_transpile(path: String, output: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    raw : Bytes.Bytes <- read_all_bytes(path)
    report_canonical_transpile(C.compile(raw), output)

def report_lean(result: L.Output, output: Maybe<&2, String>) -> IO(Unit):
  match result:
    case L.Generated{source}:
      emit_target(output, source)
    case L.Invalid{message}:
      IO.die(Unit, 2, message)

def compile_lean(result: C.Compilation, path: String, output: Maybe<&2, String>, args: List<String>) -> IO(Unit):
  match result:
    case C.Rejected{message}:
      IO.die(Unit, 1, message)
    case C.Compiled{document, _, _}:
      report_lean(L.emit(document, path, args), output)

type ProofTask is Data:
  LoadProof{module: String}
  EmitProof{module: String, lean: String}

type ProofBuild is Data:
  ProofBuild{tasks: List<&2, ProofTask>, active: List<&2, String>, done: List<&2, String>, lean: String}

def schedule_proofs(imports: List<&2, String>, rest: List<&2, ProofTask>) -> List<&2, ProofTask>:
  match imports:
    case Nil{}: rest
    case Con{name, more}: Con{LoadProof{name}, schedule_proofs(more, rest)}

def proof_document(parsed: Result<&2, &2, String, Chain.Document>, +module: String, plan: ProofBuild) -> IO(ProofBuild):
  match parsed plan:
    case Fail{error} _: IO.die(ProofBuild, 1, error)
    case Done{Chain.Document{imports, source}} ProofBuild{rest, active, done, lean}:
      IO.pure(ProofBuild, ProofBuild{schedule_proofs(imports, Con{EmitProof{module, source}, rest}), Con{module, active}, done, lean})

def load_proof(seen: Bool, recursive: Bool, +directory: String, +module: String, plan: ProofBuild) -> IO(ProofBuild):
  match seen recursive:
    case True{} _: IO.pure(ProofBuild, plan)
    case False{} True{}: IO.die(ProofBuild, 1, "cyclic N proof import at " ++ module)
    case False{} False{}:
      do IO<ProofBuild>:
        raw : Bytes.Bytes <- read_all_bytes(directory ++ module ++ ".chain.n")
        proof_document(Chain.parse(module, raw), module, plan)

def build_proofs(fuel: Nat, +directory: String, plan: ProofBuild, output: Maybe<&2, String>) -> IO(Unit):
  match fuel plan:
    case _ ProofBuild{Nil{}, _, _, lean}: emit_target(output, lean)
    case 0n _: IO.die(Unit, 1, "N proof import graph exceeded the module limit")
    case 1n+fp ProofBuild{Con{EmitProof{module, source}, rest}, Con{_, active}, done, lean}:
      build_proofs(fp, directory, ProofBuild{rest, active, Con{module, done}, lean ++ source}, output)
    case 1n+fp ProofBuild{Con{LoadProof{+module}, rest}, +active, +done, lean}:
      do IO<Unit>:
        next : ProofBuild <- load_proof(Chain.exists_name(done, module), Chain.exists_name(active, module), directory, module,
          ProofBuild{rest, active, done, lean})
        build_proofs(fp, directory, next, output)
    case _ _: IO.die(Unit, 2, "invalid N proof import state")

def run_valid_chain(valid: Bool, directory: String, module: String, output: Maybe<&2, String>) -> IO(Unit):
  match valid:
    case False{}: IO.die(Unit, 1, "a .chain.n filename must start with a letter and contain only letters, digits, and underscores")
    case True{}:
      build_proofs(4096n, directory, ProofBuild{[LoadProof{module}], Nil{}, Nil{}, Chain.preamble()}, output)

def run_chain(+path: String, output: Maybe<&2, String>, args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      +name = L.filename(String.split(path, '/'))
      +module = String.take(name, Nat.sub(String.length(name), 8n))
      run_valid_chain(Chain.identifier(module), String.take(path, Nat.sub(String.length(path), String.length(name))), module, output)
    case _: IO.die(Unit, 2, ".chain.n proof files supply their own types and assumptions")

def auto_filename(+name: String) -> Bool:
  {String.ends_with(name, ".auto.n") &&
    Chain.identifier(String.take(name, Nat.sub(String.length(name), 7n))) : Bool}

def accept_auto(parsed: Result<&2, &2, String, Auto.Definition>) -> IO(Auto.Definition):
  match parsed:
    case Fail{message}: IO.die(Auto.Definition, 1, message)
    case Done{defn}: IO.pure(Auto.Definition, defn)

def auto_library_entry(valid: Bool, directory: String, +name: String) -> IO(List<&2, Auto.Definition>):
  match valid:
    case False{}: IO.pure(List<&2, Auto.Definition>, Nil{})
    case True{}:
      do IO<List<&2, Auto.Definition>>:
        raw : Bytes.Bytes <- read_all_bytes(directory ++ name)
        defn : Auto.Definition <- accept_auto(Auto.parse(raw, name))
        return [defn]

def auto_library(names: List<&2, String>, +directory: String, +entry: String,
                 definitions: List<&2, Auto.Definition>) -> IO(List<&2, Auto.Definition>):
  match names:
    case Nil{}: IO.pure(List<&2, Auto.Definition>, List.reverse(&2, Auto.Definition, definitions))
    case Con{+name, rest}:
      do IO<List<&2, Auto.Definition>>:
        next : List<&2, Auto.Definition> <- auto_library_entry(
          {auto_filename(name) && Bool.not(String.eq(name, entry)) : Bool}, directory, name)
        auto_library(rest, directory, entry, List.append(&2, Auto.Definition, next, definitions))

def auto_emit(result: Result<&2, &2, String, String>, output: Maybe<&2, String>) -> IO(Unit):
  match result:
    case Fail{message}: IO.die(Unit, 1, message)
    case Done{lean}: emit_target(output, lean)

def listed_auto(result: Result<&1, &1, U32 & String, List<&2, String>>, directory: String, +entry: String,
                root: Auto.Definition, output: Maybe<&2, String>) -> IO(Unit):
  match result:
    case Fail{_}: IO.die(Unit, 1, "cannot read the N library beside " ++ entry)
    case Done{names}:
      do IO<Unit>:
        definitions : List<&2, Auto.Definition> <- auto_library(names, directory, entry, Nil{})
        auto_emit(Auto.generate(root, definitions), output)

def auto_start(valid: Bool, path: String, +directory: String, +entry: String, output: Maybe<&2, String>) -> IO(Unit):
  match valid:
    case False{}: IO.die(Unit, 1, "an .auto.n filename must start with a letter and contain only letters, digits, and underscores")
    case True{}:
      do IO<Unit>:
        raw : Bytes.Bytes <- read_all_bytes(path)
        root : Auto.Definition <- accept_auto(Auto.parse(raw, entry))
        names : Result<&1, &1, U32 & String, List<&2, String>> <- Fs.list_dir(directory ++ ".")
        listed_auto(names, directory, entry, root, output)

def run_auto(+path: String, output: Maybe<&2, String>, args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      +name = L.filename(String.split(path, '/'))
      auto_start(auto_filename(name), path, String.take(path, Nat.sub(String.length(path), String.length(name))),
        name, output)
    case _: IO.die(Unit, 2, ".auto.n files define closed N amounts")

def run_lean_source(auto: Bool, chain: Bool, +path: String, output: Maybe<&2, String>, args: List<String>) -> IO(Unit):
  match auto chain:
    case True{} _: run_auto(path, output, args)
    case False{} True{}: run_chain(path, output, args)
    case False{} False{}:
      do IO<Unit>:
        raw : Bytes.Bytes <- read_all_bytes(path)
        compile_lean(C.compile(raw), path, output, args)

def run_lean(+path: String, output: Maybe<&2, String>, args: List<String>) -> IO(Unit):
  run_lean_source(String.ends_with(path, ".auto.n"), String.ends_with(path, ".chain.n"), path, output, args)

def usage() -> String:
  "usage: bend main.bend [check FILE.n | transpile FILE.n [OUT.json] | lean FILE.n [OUT.lean] [--interpretation real|amount|circle] | legacy-check FILE.n | legacy-transpile FILE.n [OUT.lean]]"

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

def go(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.die(Unit, 2, usage())
    case Con{+cmd, rest}:
      run_command(String.eq(cmd, "lean"), cmd, rest)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    go(args)
