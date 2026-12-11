# Parser + verifier + runtime compressor/re-exporter + stream IO CLI for N.
import Base
import ./parser/parser.bend as P
import ./verifier/verifier.bend as V
import ./runtime/runtime.bend as R
import ./io/io.bend as I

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

type LayerOut is Data:
  LayerOut{env: V.Env, rewritten: U32, errs: U32}

type CompOut is Data:
  CompOut{mods: List<&2, LoadedFile>, rewritten: U32, errs: U32}

type ImpStep is Data:
  ImpStep{st: ParseState, pend: List<&2, String>}

type EvalCtx is Data:
  EvalCtx{env: V.Env, mods: List<&2, LoadedFile>, errs: U32}

def drop2(cs: List<&2, Char>) -> List<&2, Char>:
  match cs:
    case Con{_, Con{_, rest}}:
      rest
    case other:
      other

def strip_dot_slash(+p: String) -> String:
  Bool.pick(String, String.starts_with(p, "./"), String.from_list(drop2(String.to_list(p))), p)

def lift_paths(xs: List<&1, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{strip_dot_slash(h), lift_paths(t)}

def str_in_list(+x: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Bool.pick(Bool, String.eq(x, h), True{}, str_in_list(x, t))

def dedup_paths.step(
  dup: Bool, +h: String, seen: List<&2, String>,
  cont: List<&2, String> -> List<&2, String>
) -> List<&2, String>:
  match dup:
    case True{}:
      cont(seen)
    case False{}:
      Con{h, cont(Con{h, seen})}

def dedup_paths(xs: List<&2, String>, +seen: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      dedup_paths.step(str_in_list(h, seen), h, seen, s2 => dedup_paths(t, s2))

def drop_listed(xs: List<&2, String>, +skip: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      +rest = drop_listed(t, skip)
      Bool.pick(List<&2, String>, str_in_list(h, skip), rest, Con{h, rest})

def in_world_model(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{h, t}:
      Bool.pick(Bool, String.starts_with(h, "verified_model/world_model/"), True{}, in_world_model(t))

def world_model_ambient() -> List<&2, String>:
  [
    "verified_model/world_model/standard_model.n",
    "verified_model/world_model/gravity.n",
    "verified_model/world_model/cosmology.n"
  ]

def non_empty_lines(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      +rest = non_empty_lines(t)
      Bool.pick(List<&2, String>, String.is_empty(h), rest, Con{h, rest})

def discover_stdlib.fin(r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> List<&2, String>:
  match r:
    case Fail{_}:
      Nil{}
    case Done{(status, (out, _))}:
      Bool.pick(List<&2, String>, U32.is_eq(status, 0), non_empty_lines(String.lines(out)), Nil{})

def discover_stdlib() -> IO(List<&2, String>):
  do IO<List<&2, String>>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("sh", ["-c", "find stdlib -name '*.n' 2>/dev/null | sort"], "", 1048576, 5000)
    return discover_stdlib.fin(r)

def read_utf8.fin(+path: String, r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> Result<&2, &2, String, String>:
  match r:
    case Fail{(_, msg)}:
      Fail{path ++ ": " ++ msg}
    case Done{(status, (out, err))}:
      Bool.pick(Result<&2, &2, String, String>, U32.is_eq(status, 0), Done{out}, Fail{path ++ ": " ++ err})

def read_utf8(+path: String) -> IO(Result<&2, &2, String, String>):
  do IO<Result<&2, &2, String, String>>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("cat", [path], "", 8388608, 10000)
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

def parse_files(paths: List<&2, String>, st: ParseState) -> IO(ParseState):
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

def collect_decls(mods: List<&2, LoadedFile>, acc: List<&2, TaggedDecl>) -> List<&2, TaggedDecl>:
  match mods:
    case Nil{}:
      List.reverse(&2, TaggedDecl, acc)
    case Con{LoadedFile{P.Module{rel, _, ds}, _}, rest}:
      collect_decls(rest, tag_decls(rel, ds, acc))

def rewrite_one.res(
  +rel: String, lf: LoadedFile, wr: Result<&2, &2, String, Unit>,
  out: List<&2, LoadedFile>, +rewritten: U32, +errs: U32
) -> IO(CompOut):
  match wr:
    case Fail{msg}:
      do IO<CompOut>:
        _ : Unit <- IO.print("WRITE FAIL: " ++ msg)
        return CompOut{Con{lf, out}, rewritten, (errs + 1 : U32)}
    case Done{_}:
      do IO<CompOut>:
        _ : Unit <- IO.print("COMPRESSED: " ++ rel)
        return CompOut{Con{lf, out}, (rewritten + 1 : U32), errs}

def rewrite_one.step(
  mc: R.ModComp, +hdr: String, out: List<&2, LoadedFile>, +rewritten: U32, +errs: U32
) -> IO(CompOut):
  match mc:
    case R.ModComp{m, False{}}:
      IO.pure(CompOut, CompOut{Con{LoadedFile{m, hdr}, out}, rewritten, errs})
    case R.ModComp{P.Module{+rel, +imps, +ds}, True{}}:
      +m2 = {P.Module{rel, imps, ds} : P.Module}
      do IO<CompOut>:
        wr : Result<&2, &2, String, Unit> <- write_utf8(rel, hdr ++ R.print_module(m2))
        rewrite_one.res(rel, LoadedFile{m2, hdr}, wr, out, rewritten, errs)

def mod_rel(m: P.Module) -> String:
  P.Module{rel, _, _} = m
  rel

def compress_and_export.pick(
  hit: Bool, m: P.Module, hdr: String, env: V.Env,
  out: List<&2, LoadedFile>, rewritten: U32, errs: U32
) -> IO(CompOut):
  match hit:
    case True{}:
      rewrite_one.step(R.compress_module(m, env), hdr, out, rewritten, errs)
    case False{}:
      IO.pure(CompOut, CompOut{Con{LoadedFile{m, hdr}, out}, rewritten, errs})

def compress_and_export.one(
  lf: LoadedFile, env: V.Env, targets: List<&2, String>,
  out: List<&2, LoadedFile>, rewritten: U32, errs: U32
) -> IO(CompOut):
  LoadedFile{+m, hdr} = lf
  compress_and_export.pick(str_in_list(mod_rel(m), targets), m, hdr, env, out, rewritten, errs)

def compress_and_export(
  mods: List<&2, LoadedFile>, +env: V.Env, +targets: List<&2, String>,
  st: CompOut
) -> IO(CompOut):
  match mods:
    case Nil{}:
      CompOut{out, rewritten, errs} = st
      IO.pure(CompOut, CompOut{List.reverse(&2, LoadedFile, out), rewritten, errs})
    case Con{lf, rest}:
      CompOut{out, rewritten, errs} = st
      do IO<CompOut>:
        st2 : CompOut <- compress_and_export.one(lf, env, targets, out, rewritten, errs)
        compress_and_export(rest, env, targets, st2)

def print_fails(rem: List<&2, FailedDecl>, +errs: U32) -> IO(U32):
  match rem:
    case Nil{}:
      IO.pure(U32, errs)
    case Con{FailedDecl{TaggedDecl{rel, P.Decl{ln, nm, _}}, msg}, rest}:
      do IO<U32>:
        _ : Unit <- IO.print("VERIFY FAIL: " ++ rel ++ ":" ++ U32.show(ln) ++ " " ++ nm ++ " (" ++ msg ++ ")")
        print_fails(rest, (errs + 1 : U32))

def layer_finish(env: V.Env, rem: List<&2, FailedDecl>, rewritten: U32, errs: U32) -> IO(LayerOut):
  do IO<LayerOut>:
    errs2 : U32 <- print_fails(rem, errs)
    return LayerOut{env, rewritten, errs2}

def layer_recheck.fin(res2: FixRes, rewritten: U32, errs: U32) -> IO(LayerOut):
  FixRes{env2, rem2} = res2
  layer_finish(env2, rem2, rewritten, errs)

def layer_recheck(mods2: List<&2, LoadedFile>, base_env: V.Env, rewritten: U32, errs: U32) -> IO(LayerOut):
  +decls2 = collect_decls(mods2, Nil{})
  layer_recheck.fin(fixpoint(1n+List.length(&2, TaggedDecl, decls2), decls2, base_env), rewritten, errs)

def layer_verify.pick(
  same: Bool, env1: V.Env, rem1: List<&2, FailedDecl>,
  mods2: List<&2, LoadedFile>, base_env: V.Env, rewritten2: U32, errs2: U32
) -> IO(LayerOut):
  match same:
    case True{}:
      layer_finish(env1, rem1, rewritten2, errs2)
    case False{}:
      layer_recheck(mods2, base_env, rewritten2, errs2)

def layer_verify(
  rewritten0: U32, res1: FixRes, base_env: V.Env, st: CompOut
) -> IO(LayerOut):
  FixRes{env1, rem1} = res1
  CompOut{mods2, +rewritten2, errs2} = st
  layer_verify.pick(U32.is_eq(rewritten2, rewritten0), env1, rem1, mods2, base_env, rewritten2, errs2)

def run_layer.stage(
  +res1: FixRes, mods: List<&2, LoadedFile>, targets: List<&2, String>,
  +base_env: V.Env, +rewritten: U32, errs1: U32
) -> IO(LayerOut):
  FixRes{env1, _} = res1
  do IO<LayerOut>:
    comp : CompOut <- compress_and_export(mods, env1, targets, CompOut{Nil{}, rewritten, errs1})
    layer_verify(rewritten, res1, base_env, comp)

def run_layer.parsed(
  st: ParseState, targets: List<&2, String>, +base_env: V.Env, +rewritten: U32
) -> IO(LayerOut):
  ParseState{mods, +all_decls, errs1} = st
  run_layer.stage(fixpoint(1n+List.length(&2, TaggedDecl, all_decls), all_decls, base_env), mods, targets, base_env, rewritten, errs1)

def run_layer(
  paths: List<&2, String>, targets: List<&2, String>, cur: LayerOut
) -> IO(LayerOut):
  match paths:
    case Nil{}:
      IO.pure(LayerOut, cur)
    case Con{h, t}:
      LayerOut{base_env, rewritten, errs} = cur
      do IO<LayerOut>:
        st : ParseState <- parse_files(Con{h, t}, ParseState{Nil{}, Nil{}, errs})
        run_layer.parsed(st, targets, base_env, rewritten)

def report_layer_out(out: LayerOut) -> IO(Unit):
  LayerOut{_, rw, errs} = out
  IO.print("REWRITTEN: " ++ U32.show(rw) ++ " TOTAL ERRORS: " ++ U32.show(errs))

def run_all_layers(+targets: List<&2, String>, +stdlib_paths: List<&2, String>) -> IO(Unit):
  +wm_paths = Bool.pick(List<&2, String>, in_world_model(targets), world_model_ambient(), Nil{})
  +rest_paths = drop_listed(drop_listed(targets, stdlib_paths), wm_paths)
  do IO<Unit>:
    out1 : LayerOut <- run_layer(stdlib_paths, targets, LayerOut{V.empty_env(), 0, 0})
    out2 : LayerOut <- run_layer(wm_paths, targets, out1)
    out3 : LayerOut <- run_layer(rest_paths, targets, out2)
    report_layer_out(out3)

def first_tok(xs: List<&2, String>) -> String:
  match xs:
    case Nil{}:
      "unknown"
    case Con{h, _}:
      h

def sha256_file.fin(r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> String:
  match r:
    case Fail{_}:
      "error"
    case Done{(status, (out, _))}:
      Bool.pick(String, U32.is_eq(status, 0), first_tok(I.split_ws(out)), "error")

def sha256_file(+path: String) -> IO(String):
  do IO<String>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("shasum", ["-a", "256", path], "", 4096, 5000)
    return sha256_file.fin(r)

def fmt_2dec(+val100: U32) -> String:
  +w = (val100 / 100 : U32)
  +f = (val100 % 100 : U32)
  pad = Bool.pick(String, (f < 10 : U32), "0", "")
  U32.show(w) ++ "." ++ pad ++ U32.show(f)

def report_stream(kind: String, hash: String, res: Maybe<&2, I.StreamStats>) -> IO(Unit):
  match res:
    case None{}:
      IO.print("STREAM FAIL: unknown stream kind " ++ kind)
    case Some{I.StreamStats{+rows, +w1, +w2, +w3, +chi2}}:
      chi2_dof = Bool.pick(U32, U32.is_eq(rows, 0), 0, (chi2 / rows : U32))
      IO.print("STREAM " ++ kind ++ " sha256=" ++ hash ++ " rows=" ++ U32.show(rows) ++ " w1=" ++ U32.show(w1) ++ "/" ++ U32.show(rows) ++ " w2=" ++ U32.show(w2) ++ "/" ++ U32.show(rows) ++ " w3=" ++ U32.show(w3) ++ "/" ++ U32.show(rows) ++ " chi2_dof=" ++ fmt_2dec(chi2_dof))

def run_stream.loaded(+kind: String, hash: String, src: Result<&2, &2, String, String>) -> IO(Unit):
  match src:
    case Fail{msg}:
      IO.print("STREAM READ FAIL: " ++ msg)
    case Done{text}:
      report_stream(kind, hash, I.eval_stream(kind, text))

def run_stream(kind: String, +path: String) -> IO(Unit):
  do IO<Unit>:
    hash : String <- sha256_file(path)
    src : Result<&2, &2, String, String> <- read_utf8(path)
    run_stream.loaded(kind, hash, src)

def lift_dots(xs: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{h, t}:
      Con{strip_dot_slash(h), lift_dots(t)}

def discover_all_n() -> IO(List<&2, String>):
  do IO<List<&2, String>>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("sh", ["-c", "find . -name '*.n' -not -path './.git/*' 2>/dev/null | sort"], "", 1048576, 5000)
    return lift_dots(discover_stdlib.fin(r))

def run_verify_list(files: List<&2, String>) -> IO(Unit):
  +targets = dedup_paths(files, Nil{})
  do IO<Unit>:
    stdlib_paths : List<&2, String> <- discover_stdlib()
    run_all_layers(targets, stdlib_paths)

def run_verify_args(rest: List<&2, String>) -> IO(Unit):
  match rest:
    case Nil{}:
      do IO<Unit>:
        all_n : List<&2, String> <- discover_all_n()
        run_verify_list(all_n)
    case Con{h, t}:
      run_verify_list(Con{h, t})

def run_install.fin(r: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(Unit):
  match r:
    case Fail{(_, msg)}:
      IO.print("INSTALL FAIL: " ++ msg)
    case Done{(status, (_, err))}:
      Bool.pick(IO(Unit), U32.is_eq(status, 0),
        IO.print("INSTALLED: ~/.local/bin/n"),
        IO.print("INSTALL FAIL: " ++ err))

def run_install() -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("sh", ["-c", "mkdir -p \"$HOME/.local/bin\" && \"$HOME/.bend/bin/bend\" bootstrap/main.bend -o \"$HOME/.local/bin/.n.tmp\" && mv \"$HOME/.local/bin/.n.tmp\" \"$HOME/.local/bin/n\""], "", 1048576, 60000)
    run_install.fin(r)

def chars_end_dot_n(cs: List<&2, Char>) -> Bool:
  match cs:
    case Con{Chr{46}, Con{Chr{110}, Nil{}}}:
      True{}
    case Con{_, rest}:
      chars_end_dot_n(rest)
    case Nil{}:
      False{}

def is_n_file(p: String) -> Bool:
  chars_end_dot_n(String.to_list(p))

def imp_paths(imps: List<&2, String>, acc: List<&2, String>) -> List<&2, String>:
  match imps:
    case Nil{}:
      acc
    case Con{imp, rest}:
      imp_paths(rest, Con{imp ++ ".n", acc})

def prepend_list(xs: List<&2, String>, ys: List<&2, String>) -> List<&2, String>:
  match xs:
    case Nil{}:
      ys
    case Con{h, t}:
      Con{h, prepend_list(t, ys)}

def load_imp_one.res(
  +rel: String, hdr: String, pm: Result<&2, &2, String, P.Module>,
  st: ParseState, pend: List<&2, String>
) -> IO(ImpStep):
  match pm:
    case Fail{msg}:
      ParseState{mods, decls, +errs} = st
      do IO<ImpStep>:
        _ : Unit <- IO.print("PARSE FAIL: " ++ msg)
        return ImpStep{ParseState{mods, decls, (errs + 1 : U32)}, pend}
    case Done{P.Module{r, +imps, +ds}}:
      ParseState{mods, decls, errs} = st
      IO.pure(ImpStep, ImpStep{
        ParseState{Con{LoadedFile{P.Module{r, imps, ds}, hdr}, mods}, tag_decls(rel, ds, decls), errs},
        imp_paths(imps, pend)})

def load_imp_one(
  +rel: String, src: Result<&2, &2, String, String>,
  st: ParseState, pend: List<&2, String>
) -> IO(ImpStep):
  match src:
    case Fail{msg}:
      ParseState{mods, decls, +errs} = st
      do IO<ImpStep>:
        _ : Unit <- IO.print("READ FAIL: " ++ msg)
        return ImpStep{ParseState{mods, decls, (errs + 1 : U32)}, pend}
    case Done{+text}:
      load_imp_one.res(rel, take_header(text), P.parse_module(rel, text), st, pend)

def load_imports.cont(
  step: ImpStep, rel: String, seen: List<&2, String>,
  cont: List<&2, String> -> List<&2, String> -> ParseState -> IO(ParseState)
) -> IO(ParseState):
  ImpStep{st2, pend2} = step
  cont(pend2, Con{rel, seen}, st2)

def load_imports.step(
  seen_hit: Bool, +rel: String, rest: List<&2, String>,
  +seen: List<&2, String>, st: ParseState,
  cont: List<&2, String> -> List<&2, String> -> ParseState -> IO(ParseState)
) -> IO(ParseState):
  match seen_hit:
    case True{}:
      cont(rest, seen, st)
    case False{}:
      do IO<ParseState>:
        src : Result<&2, &2, String, String> <- read_utf8(rel)
        step : ImpStep <- load_imp_one(rel, src, st, rest)
        load_imports.cont(step, rel, seen, cont)

def load_imports(
  fuel: Nat, pend: List<&2, String>, +seen: List<&2, String>, st: ParseState
) -> IO(ParseState):
  match fuel:
    case 0n:
      ParseState{mods, decls, errs} = st
      IO.pure(ParseState, ParseState{List.reverse(&2, LoadedFile, mods), List.reverse(&2, TaggedDecl, decls), errs})
    case 1n+p:
      match pend:
        case Nil{}:
          ParseState{mods, decls, errs} = st
          IO.pure(ParseState, ParseState{List.reverse(&2, LoadedFile, mods), List.reverse(&2, TaggedDecl, decls), errs})
        case Con{+rel, rest}:
          load_imports.step(str_in_list(rel, seen), rel, rest, seen, st, p2 => s2 => st2 => load_imports(p, p2, s2, st2))

def load_layer_ro.fin(res: FixRes, errs1: U32) -> IO(LayerOut):
  FixRes{env2, rem2} = res
  layer_finish(env2, rem2, 0, errs1)

def load_layer_ro.parsed(st: ParseState, base_env: V.Env) -> IO(LayerOut):
  ParseState{_, +all_decls, errs1} = st
  load_layer_ro.fin(fixpoint(1n+List.length(&2, TaggedDecl, all_decls), all_decls, base_env), errs1)

def load_layer_ro(paths: List<&2, String>, cur: LayerOut) -> IO(LayerOut):
  match paths:
    case Nil{}:
      IO.pure(LayerOut, cur)
    case Con{h, t}:
      LayerOut{base_env, _, errs} = cur
      do IO<LayerOut>:
        st : ParseState <- parse_files(Con{h, t}, ParseState{Nil{}, Nil{}, errs})
        load_layer_ro.parsed(st, base_env)

def load_eval_ctx.fin(res: FixRes, mods: List<&2, LoadedFile>, errs1: U32) -> IO(EvalCtx):
  FixRes{env2, rem2} = res
  do IO<EvalCtx>:
    errs2 : U32 <- print_fails(rem2, errs1)
    return EvalCtx{env2, mods, errs2}

def load_eval_ctx.parsed(st: ParseState, base_env: V.Env) -> IO(EvalCtx):
  ParseState{mods, +all_decls, errs1} = st
  load_eval_ctx.fin(fixpoint(1n+List.length(&2, TaggedDecl, all_decls), all_decls, base_env), mods, errs1)

def load_eval_ctx.amb_fin(out1: LayerOut) -> EvalCtx:
  LayerOut{env, _, errs} = out1
  EvalCtx{env, Nil{}, errs}

def load_eval_ctx.ambient(+stdlib_paths: List<&2, String>) -> IO(EvalCtx):
  do IO<EvalCtx>:
    out1 : LayerOut <- load_layer_ro(stdlib_paths, LayerOut{V.empty_env(), 0, 0})
    return load_eval_ctx.amb_fin(out1)

def load_eval_ctx.imp(
  out2: LayerOut, file: String, ambient_seen: List<&2, String>
) -> IO(EvalCtx):
  LayerOut{base_env, _, errs0} = out2
  do IO<EvalCtx>:
    st : ParseState <- load_imports(64n, Con{file, Nil{}}, ambient_seen, ParseState{Nil{}, Nil{}, errs0})
    load_eval_ctx.parsed(st, base_env)

def load_eval_ctx.file(+file: String, +stdlib_paths: List<&2, String>) -> IO(EvalCtx):
  +wm_paths = Bool.pick(List<&2, String>, String.starts_with(file, "verified_model/world_model/"), world_model_ambient(), Nil{})
  +ambient_seen = prepend_list(wm_paths, stdlib_paths)
  do IO<EvalCtx>:
    out1 : LayerOut <- load_layer_ro(stdlib_paths, LayerOut{V.empty_env(), 0, 0})
    out2 : LayerOut <- load_layer_ro(wm_paths, out1)
    load_eval_ctx.imp(out2, file, ambient_seen)

def last_decl_name.go(ds: List<&2, P.Decl>, cur: Maybe<&2, String>) -> Maybe<&2, String>:
  match ds:
    case Nil{}:
      cur
    case Con{P.Decl{_, nm, _}, rest}:
      last_decl_name.go(rest, Some{nm})

def last_decl_name(ds: List<&2, P.Decl>) -> Maybe<&2, String>:
  last_decl_name.go(ds, None{})

def find_mod_entry.pick(
  hit: Bool, ds: List<&2, P.Decl>, cont: Unit -> Maybe<&2, String>
) -> Maybe<&2, String>:
  match hit:
    case True{}:
      last_decl_name(ds)
    case False{}:
      cont(Unit{})

def find_mod_entry(+rel: String, mods: List<&2, LoadedFile>) -> Maybe<&2, String>:
  match mods:
    case Nil{}:
      None{}
    case Con{LoadedFile{P.Module{r, _, ds}, _}, rest}:
      find_mod_entry.pick(String.eq(r, rel), ds, _ => find_mod_entry(rel, rest))

def read_entry_name.pm(pm: Result<&2, &2, String, P.Module>) -> Maybe<&2, String>:
  match pm:
    case Fail{_}:
      None{}
    case Done{P.Module{_, _, ds}}:
      last_decl_name(ds)

def read_entry_name.src(rel: String, src: Result<&2, &2, String, String>) -> Maybe<&2, String>:
  match src:
    case Fail{_}:
      None{}
    case Done{text}:
      read_entry_name.pm(P.parse_module(rel, text))

def resolve_entry_name.pick(found: Maybe<&2, String>, +rel: String) -> IO(Maybe<&2, String>):
  match found:
    case Some{nm}:
      IO.pure(Maybe<&2, String>, Some{nm})
    case None{}:
      do IO<Maybe<&2, String>>:
        src : Result<&2, &2, String, String> <- read_utf8(rel)
        return read_entry_name.src(rel, src)

def resolve_entry_name(+rel: String, mods: List<&2, LoadedFile>) -> IO(Maybe<&2, String>):
  resolve_entry_name.pick(find_mod_entry(rel, mods), rel)

def print_eval_res(prefix: String, r: Result<&2, &2, String, P.Expr>) -> IO(Unit):
  match r:
    case Fail{msg}:
      IO.print("EVAL FAIL: " ++ msg)
    case Done{expr}:
      IO.print(prefix ++ P.print_expr(expr))

def write_eval_res.fin(out_path: String, prefix: String, rendered: String, wr: Result<&2, &2, String, Unit>) -> IO(Unit):
  match wr:
    case Fail{msg}:
      IO.print("WRITE FAIL: " ++ msg)
    case Done{_}:
      IO.print("WROTE: " ++ out_path ++ " (" ++ prefix ++ rendered ++ ")")

def write_eval_res(+out_path: String, prefix: String, r: Result<&2, &2, String, P.Expr>) -> IO(Unit):
  match r:
    case Fail{msg}:
      IO.print("EVAL FAIL: " ++ msg)
    case Done{expr}:
      +rendered = P.print_expr(expr)
      do IO<Unit>:
        wr : Result<&2, &2, String, Unit> <- write_utf8(out_path, rendered ++ "\n")
        write_eval_res.fin(out_path, prefix, rendered, wr)

def emit_eval_out(out_opt: Maybe<&2, String>, prefix: String, r: Result<&2, &2, String, P.Expr>) -> IO(Unit):
  match out_opt:
    case None{}:
      print_eval_res(prefix, r)
    case Some{out_path}:
      write_eval_res(out_path, prefix, r)

def eval_parsed(parsed: Result<&2, &2, String, P.Expr>, env: V.Env) -> IO(Unit):
  match parsed:
    case Fail{msg}:
      IO.print("PARSE FAIL: " ++ msg)
    case Done{expr}:
      print_eval_res("", R.eval_expr(expr, env))

def eval_with_ctx.ok(ok: Bool, errs: U32, env: V.Env, expr_str: String) -> IO(Unit):
  match ok:
    case True{}:
      eval_parsed(P.parse_expr(expr_str), env)
    case False{}:
      IO.print("EVAL ABORTED: " ++ U32.show(errs) ++ " error(s)")

def eval_with_ctx(ctx: EvalCtx, expr_str: String) -> IO(Unit):
  EvalCtx{env, _, +errs} = ctx
  eval_with_ctx.ok(U32.is_eq(errs, 0), errs, env, expr_str)

def run_eval.pick(has_file: Bool, first: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match has_file:
    case True{}:
      do IO<Unit>:
        stdlib_paths : List<&2, String> <- discover_stdlib()
        ctx : EvalCtx <- load_eval_ctx.file(first, stdlib_paths)
        eval_with_ctx(ctx, String.join(rest, " "))
    case False{}:
      do IO<Unit>:
        stdlib_paths : List<&2, String> <- discover_stdlib()
        ctx : EvalCtx <- load_eval_ctx.ambient(stdlib_paths)
        eval_with_ctx(ctx, String.join(all, " "))

def run_eval_args(rest: List<&2, String>) -> IO(Unit):
  match rest:
    case Nil{}:
      IO.print("usage: n --eval [file.n] <expr>")
    case Con{+first, Nil{}}:
      run_eval.pick(False{}, first, Nil{}, Con{first, Nil{}})
    case Con{+first, +more}:
      run_eval.pick(is_n_file(first), first, more, Con{first, more})

def run_file.exec(entry: Maybe<&2, String>, file: String, env: V.Env, out_opt: Maybe<&2, String>) -> IO(Unit):
  match entry:
    case None{}:
      IO.print("RUN FAIL: no declarations in " ++ file)
    case Some{+nm}:
      emit_eval_out(out_opt, nm ++ " => ", R.eval_expr(P.Atom{nm}, env))

def run_file.ok(ok: Bool, errs: U32, +file: String, env: V.Env, mods: List<&2, LoadedFile>, out_opt: Maybe<&2, String>) -> IO(Unit):
  match ok:
    case True{}:
      do IO<Unit>:
        entry : Maybe<&2, String> <- resolve_entry_name(file, mods)
        run_file.exec(entry, file, env, out_opt)
    case False{}:
      IO.print("RUN ABORTED: " ++ U32.show(errs) ++ " error(s)")

def run_file.ctx(ctx: EvalCtx, file: String, out_opt: Maybe<&2, String>) -> IO(Unit):
  EvalCtx{env, mods, +errs} = ctx
  run_file.ok(U32.is_eq(errs, 0), errs, file, env, mods, out_opt)

def run_file(+file: String, out_opt: Maybe<&2, String>) -> IO(Unit):
  do IO<Unit>:
    stdlib_paths : List<&2, String> <- discover_stdlib()
    ctx : EvalCtx <- load_eval_ctx.file(file, stdlib_paths)
    run_file.ctx(ctx, file, out_opt)

def run_file_args.flag(is_o: Bool, file: String, out_path: String) -> IO(Unit):
  match is_o:
    case True{}:
      run_file(file, Some{out_path})
    case False{}:
      IO.print("usage: n --run <file.n> [-o <out>]")

def run_file_args(rest: List<&2, String>) -> IO(Unit):
  match rest:
    case Con{file, Nil{}}:
      run_file(file, None{})
    case Con{file, Con{flag, Con{out_path, Nil{}}}}:
      run_file_args.flag(String.eq(flag, "-o"), file, out_path)
    case _:
      IO.print("usage: n --run <file.n> [-o <out>]")

def usage_str() -> String:
  "usage: n <file.n ...> | --verify [file.n ...] | --eval [file.n] <expr> | --run <file.n> [-o <out>] | --stream <cc|gwtc|sparc|pantheon|planck> <path> | --install | --help"

def dispatch_flag.inst(is_inst: Bool, all: List<&2, String>) -> IO(Unit):
  match is_inst:
    case True{}:
      run_install()
    case False{}:
      run_verify_list(all)

def dispatch_flag.run(is_run: Bool, +h: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match is_run:
    case True{}:
      run_file_args(rest)
    case False{}:
      dispatch_flag.inst(String.eq(h, "--install"), all)

def dispatch_flag.eval(is_ev: Bool, +h: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match is_ev:
    case True{}:
      run_eval_args(rest)
    case False{}:
      dispatch_flag.run(String.eq(h, "--run"), h, rest, all)

def dispatch_flag.ver(is_ver: Bool, +h: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match is_ver:
    case True{}:
      run_verify_args(rest)
    case False{}:
      dispatch_flag.eval(String.eq(h, "--eval"), h, rest, all)

def dispatch_flag.help(is_help: Bool, +h: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match is_help:
    case True{}:
      IO.print(usage_str())
    case False{}:
      dispatch_flag.ver(String.eq(h, "--verify"), h, rest, all)

def dispatch_targets.pick(is_st: Bool, +h: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match is_st:
    case True{}:
      match rest:
        case Con{kind, Con{path, Nil{}}}:
          run_stream(kind, path)
        case _:
          IO.print(usage_str())
    case False{}:
      dispatch_flag.help(String.eq(h, "--help"), h, rest, all)

def dispatch_targets(xs: List<&2, String>) -> IO(Unit):
  match xs:
    case Nil{}:
      IO.print(usage_str())
    case Con{+h, +t}:
      dispatch_targets.pick(String.eq(h, "--stream"), h, t, Con{h, t})

def run_args(args: List<&1, String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.print(usage_str())
    case Con{_, files}:
      dispatch_targets(lift_paths(files))

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<&1, String> <- IO.args()
    run_args(args)
