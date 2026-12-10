# Minimal parser + canonical anti-reminting verifier CLI runner for N.
import Base
import ./parser/parser.bend as P
import ./verifier/verifier.bend as V

type TaggedDecl is Data:
  TaggedDecl{rel: String, decl: P.Decl}

type FailedDecl is Data:
  FailedDecl{td: TaggedDecl, reason: String}

type PassRes is Data:
  PassRes{env: V.Env, rem: List<&2, FailedDecl>, prog: U32}

type FixRes is Data:
  FixRes{env: V.Env, rem: List<&2, FailedDecl>}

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

def tag_decls(+rel: String, ds: List<&2, P.Decl>, acc: List<&2, TaggedDecl>) -> List<&2, TaggedDecl>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      tag_decls(rel, rest, Con{TaggedDecl{rel, d}, acc})

def parse_one_file.res(
  +rel: String, pm: Result<&2, &2, String, P.Module>,
  acc: List<&2, TaggedDecl>, +errs: U32
) -> IO(List<&2, TaggedDecl> & U32):
  match pm:
    case Fail{msg}:
      do IO<List<&2, TaggedDecl> & U32>:
        _ : Unit <- IO.print("PARSE FAIL: " ++ msg)
        return (acc, (errs + 1 : U32))
    case Done{P.Module{_, _, ds}}:
      IO.pure(List<&2, TaggedDecl> & U32, (tag_decls(rel, ds, acc), errs))

def parse_one_file(
  +rel: String, src: Result<&2, &2, String, String>,
  st: List<&2, TaggedDecl> & U32
) -> IO(List<&2, TaggedDecl> & U32):
  match src:
    case Fail{msg}:
      (acc, +errs) = st
      do IO<List<&2, TaggedDecl> & U32>:
        _ : Unit <- IO.print("READ FAIL: " ++ msg)
        return (acc, (errs + 1 : U32))
    case Done{text}:
      (acc, +errs) = st
      parse_one_file.res(rel, P.parse_module(rel, text), acc, errs)

def parse_files(
  paths: List<&1, String>, st: List<&2, TaggedDecl> & U32
) -> IO(List<&2, TaggedDecl> & U32):
  match paths:
    case Nil{}:
      (acc, errs) = st
      IO.pure(List<&2, TaggedDecl> & U32, (List.reverse(&2, TaggedDecl, acc), errs))
    case Con{+rel, rest}:
      do IO<List<&2, TaggedDecl> & U32>:
        src : Result<&2, &2, String, String> <- read_utf8(rel)
        st2 : List<&2, TaggedDecl> & U32 <- parse_one_file(rel, src, st)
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

def fixpoint(fuel: Nat, ds: List<&2, TaggedDecl>, env: V.Env) -> FixRes:
  match fuel:
    case 0n:
      FixRes{env, Nil{}}
    case 1n+p:
      fixpoint.step(run_pass(ds, PassRes{env, Nil{}, 0}), d2 => e2 => fixpoint(p, d2, e2))

def check_all_subterms.one(
  r: Result<&2, &2, String, Unit>,
  +rel: String, +ln: U32, +nm: String, +errs: U32
) -> IO(U32):
  match r:
    case Done{_}:
      IO.pure(U32, errs)
    case Fail{msg}:
      do IO<U32>:
        _ : Unit <- IO.print("VERIFY FAIL: " ++ rel ++ ":" ++ U32.show(ln) ++ " " ++ nm ++ " (" ++ msg ++ ")")
        return (errs + 1 : U32)

def check_all_subterms(
  ds: List<&2, TaggedDecl>, +env: V.Env, +errs: U32
) -> IO(U32):
  match ds:
    case Nil{}:
      IO.pure(U32, errs)
    case Con{TaggedDecl{+rel, P.Decl{+ln, +nm, body}}, rest}:
      do IO<U32>:
        errs2 : U32 <- check_all_subterms.one(V.check_subterms(P.Decl{ln, nm, body}, env), rel, ln, nm, errs)
        check_all_subterms(rest, env, errs2)

def print_fails(rem: List<&2, FailedDecl>, +errs: U32) -> IO(U32):
  match rem:
    case Nil{}:
      IO.pure(U32, errs)
    case Con{FailedDecl{TaggedDecl{rel, P.Decl{ln, nm, _}}, msg}, rest}:
      do IO<U32>:
        _ : Unit <- IO.print("VERIFY FAIL: " ++ rel ++ ":" ++ U32.show(ln) ++ " " ++ nm ++ " (" ++ msg ++ ")")
        print_fails(rest, (errs + 1 : U32))

def run_args.report(res: FixRes, all_decls: List<&2, TaggedDecl>, parse_errs: U32) -> IO(Unit):
  match res:
    case FixRes{env, Nil{}}:
      do IO<Unit>:
        total : U32 <- check_all_subterms(all_decls, env, parse_errs)
        _ : Unit <- IO.print("TOTAL ERRORS: " ++ U32.show(total))
        return Unit{}
    case FixRes{_, Con{h, t}}:
      do IO<Unit>:
        total : U32 <- print_fails(Con{h, t}, parse_errs)
        _ : Unit <- IO.print("TOTAL ERRORS: " ++ U32.show(total))
        return Unit{}

def run_args.fin(st: List<&2, TaggedDecl> & U32) -> IO(Unit):
  (+all_decls, parse_errs) = st
  run_args.report(fixpoint(64n, all_decls, V.empty_env()), all_decls, parse_errs)

def run_args(args: List<&1, String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.print("usage: main <file.n ...>")
    case Con{_, files}:
      do IO<Unit>:
        st : List<&2, TaggedDecl> & U32 <- parse_files(files, (Nil{}, 0))
        run_args.fin(st)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    run_args(args)
