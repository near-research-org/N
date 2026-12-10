# Parser + verifier + runtime compressor/re-exporter CLI for N.
import Base
import ./parser/parser.bend as P
import ./verifier/verifier.bend as V
import ./runtime/runtime.bend as R

type TaggedDecl is Data:
  TaggedDecl{rel: String, decl: P.Decl}

type FailedDecl is Data:
  FailedDecl{td: TaggedDecl, reason: String}

type PassRes is Data:
  PassRes{env: V.Env, rem: List<&2, FailedDecl>, prog: U32}

type FixRes is Data:
  FixRes{env: V.Env, rem: List<&2, FailedDecl>}

type LoadedFile is Data:
  LoadedFile{mod: P.Module, header: String}

type ParseState is Data:
  ParseState{mods: List<&2, LoadedFile>, decls: List<&2, TaggedDecl>, errs: U32}

def read_utf8.fin(+path: String, r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> Result<&2, &2, String, String>:
  match r:
    case Fail{(_, msg)}:
      Fail{path ++ ": " ++ msg}
    case Done{(status, (out, err))}:
      Bool.pick(Result<&2, &2, String, String>, U32.is_eq(status, 0), Done{out}, Fail{path ++ ": " ++ err})

def read_utf8(+path: String) -> IO(Result<&2, &2, String, String>):
  do IO<Result<&2, &2, String, String>>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("cat", [path], "", 1048576, 5000)
    return read_utf8.fin(path, r)

def write_utf8.fin(+path: String, r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> Result<&2, &2, String, Unit>:
  match r:
    case Fail{(_, msg)}:
      Fail{path ++ ": " ++ msg}
    case Done{(status, (_, err))}:
      Bool.pick(Result<&2, &2, String, Unit>, U32.is_eq(status, 0), Done{Unit{}}, Fail{path ++ ": " ++ err})

def write_utf8(+path: String, content: String) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("tee", [path], content, 1048576, 5000)
    return write_utf8.fin(path, r)

def finish_header(acc: List<&2, String>) -> String:
  match acc:
    case Nil{}:
      ""
    case Con{h, t}:
      String.join(List.reverse(&2, String, Con{h, t}), "\n") ++ "\n"

def take_header.go(lines: List<&2, String>, +acc: List<&2, String>) -> String:
  match lines:
    case Nil{}:
      finish_header(acc)
    case Con{+raw, rest}:
      +tr = String.trim(raw)
      Bool.pick(String, String.starts_with(tr, "#") || String.is_empty(tr),
        take_header.go(rest, Con{raw, acc}),
        finish_header(acc))

def take_header(src: String) -> String:
  take_header.go(String.lines(src), Nil{})

def tag_decls(+rel: String, ds: List<&2, P.Decl>, acc: List<&2, TaggedDecl>) -> List<&2, TaggedDecl>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      tag_decls(rel, rest, Con{TaggedDecl{rel, d}, acc})

def parse_one_file.res(
  +rel: String, hdr: String, pm: Result<&2, &2, String, P.Module>,
  st: ParseState
) -> IO(ParseState):
  match pm:
    case Fail{msg}:
      ParseState{mods, decls, +errs} = st
      do IO<ParseState>:
        _ : Unit <- IO.print("PARSE FAIL: " ++ msg)
        return ParseState{mods, decls, (errs + 1 : U32)}
    case Done{P.Module{r, imps, +ds}}:
      ParseState{mods, decls, errs} = st
      IO.pure(ParseState, ParseState{Con{LoadedFile{P.Module{r, imps, ds}, hdr}, mods}, tag_decls(rel, ds, decls), errs})

def parse_one_file(
  +rel: String, src: Result<&2, &2, String, String>, st: ParseState
) -> IO(ParseState):
  match src:
    case Fail{msg}:
      ParseState{mods, decls, +errs} = st
      do IO<ParseState>:
        _ : Unit <- IO.print("READ FAIL: " ++ msg)
        return ParseState{mods, decls, (errs + 1 : U32)}
    case Done{+text}:
      parse_one_file.res(rel, take_header(text), P.parse_module(rel, text), st)

def parse_files(paths: List<&1, String>, st: ParseState) -> IO(ParseState):
  match paths:
    case Nil{}:
      ParseState{mods, decls, errs} = st
      IO.pure(ParseState, ParseState{List.reverse(&2, LoadedFile, mods), List.reverse(&2, TaggedDecl, decls), errs})
    case Con{+rel, rest}:
      do IO<ParseState>:
        src : Result<&2, &2, String, String> <- read_utf8(rel)
        st2 : ParseState <- parse_one_file(rel, src, st)
        parse_files(rest, st2)

def pass_step(
  res: Result<&2, &2, String, V.Env>,
  td: TaggedDecl,
  env: V.Env,
  rem: List<&2, FailedDecl>,
  +prog: U32
) -> PassRes:
  match res:
    case Done{env2}:
      PassRes{env2, rem, (prog + 1 : U32)}
    case Fail{msg}:
      PassRes{env, Con{FailedDecl{td, msg}, rem}, prog}

def strip_reasons(fs: List<&2, FailedDecl>) -> List<&2, TaggedDecl>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{FailedDecl{td, _}, rest}:
      Con{td, strip_reasons(rest)}

def run_pass(ds: List<&2, TaggedDecl>, st: PassRes) -> PassRes:
  match ds:
    case Nil{}:
      PassRes{env, rem, prog} = st
      PassRes{env, List.reverse(&2, FailedDecl, rem), prog}
    case Con{TaggedDecl{+rel, +d}, rest}:
      PassRes{+env, rem, prog} = st
      run_pass(rest, pass_step(V.fold_decl(d, env), TaggedDecl{rel, d}, env, rem, prog))

def fixpoint.step(
  st: PassRes,
  cont: List<&2, TaggedDecl> -> V.Env -> FixRes
) -> FixRes:
  PassRes{+env2, +rem, +prog} = st
  Bool.pick(FixRes, U32.is_eq(prog, 0), FixRes{env2, rem}, cont(strip_reasons(rem), env2))

def mark_exhausted(ds: List<&2, TaggedDecl>) -> List<&2, FailedDecl>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{td, rest}:
      Con{FailedDecl{td, "unresolved dependency cycle"}, mark_exhausted(rest)}

def fixpoint(fuel: Nat, ds: List<&2, TaggedDecl>, env: V.Env) -> FixRes:
  match fuel:
    case 0n:
      FixRes{env, mark_exhausted(ds)}
    case 1n+p:
      fixpoint.step(run_pass(ds, PassRes{env, Nil{}, 0}), d2 => e2 => fixpoint(p, d2, e2))

def rewrite_one.res(+rel: String, wr: Result<&2, &2, String, Unit>, +rewritten: U32, +errs: U32) -> IO(U32 & U32):
  match wr:
    case Fail{msg}:
      do IO<U32 & U32>:
        _ : Unit <- IO.print("WRITE FAIL: " ++ msg)
        return (rewritten, (errs + 1 : U32))
    case Done{_}:
      do IO<U32 & U32>:
        _ : Unit <- IO.print("COMPRESSED: " ++ rel)
        return ((rewritten + 1 : U32), errs)

def rewrite_one.step(mc: R.ModComp, hdr: String, +rewritten: U32, +errs: U32) -> IO(U32 & U32):
  match mc:
    case R.ModComp{_, False{}}:
      IO.pure(U32 & U32, (rewritten, errs))
    case R.ModComp{P.Module{+rel, imps, ds}, True{}}:
      do IO<U32 & U32>:
        wr : Result<&2, &2, String, Unit> <- write_utf8(rel, hdr ++ R.print_module(P.Module{rel, imps, ds}))
        rewrite_one.res(rel, wr, rewritten, errs)

def compress_and_export(mods: List<&2, LoadedFile>, +env: V.Env, st: U32 & U32) -> IO(U32 & U32):
  match mods:
    case Nil{}:
      IO.pure(U32 & U32, st)
    case Con{LoadedFile{m, hdr}, rest}:
      (rewritten, errs) = st
      do IO<U32 & U32>:
        st2 : U32 & U32 <- rewrite_one.step(R.compress_module(m, env), hdr, rewritten, errs)
        compress_and_export(rest, env, st2)

def print_fails(rem: List<&2, FailedDecl>, +errs: U32) -> IO(U32):
  match rem:
    case Nil{}:
      IO.pure(U32, errs)
    case Con{FailedDecl{TaggedDecl{rel, P.Decl{ln, nm, _}}, msg}, rest}:
      do IO<U32>:
        _ : Unit <- IO.print("VERIFY FAIL: " ++ rel ++ ":" ++ U32.show(ln) ++ " " ++ nm ++ " (" ++ msg ++ ")")
        print_fails(rest, (errs + 1 : U32))

def report_compressed(st: U32 & U32) -> IO(Unit):
  (rewritten, errs) = st
  IO.print("REWRITTEN: " ++ U32.show(rewritten) ++ " TOTAL ERRORS: " ++ U32.show(errs))

def run_args.report(res: FixRes, mods: List<&2, LoadedFile>, parse_errs: U32) -> IO(Unit):
  match res:
    case FixRes{env, Nil{}}:
      do IO<Unit>:
        st : U32 & U32 <- compress_and_export(mods, env, (0, parse_errs))
        report_compressed(st)
    case FixRes{_, Con{h, t}}:
      do IO<Unit>:
        total : U32 <- print_fails(Con{h, t}, parse_errs)
        _ : Unit <- IO.print("TOTAL ERRORS: " ++ U32.show(total))
        return Unit{}

def run_args.fin(st: ParseState) -> IO(Unit):
  ParseState{mods, +all_decls, parse_errs} = st
  run_args.report(fixpoint(1n+List.length(&2, TaggedDecl, all_decls), all_decls, V.empty_env()), mods, parse_errs)

def run_args(args: List<&1, String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.print("usage: main <file.n ...>")
    case Con{_, files}:
      do IO<Unit>:
        st : ParseState <- parse_files(files, ParseState{Nil{}, Nil{}, 0})
        run_args.fin(st)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    run_args(args)
