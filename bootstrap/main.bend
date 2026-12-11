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

def concat_loaded(a: List<&2, LoadedFile>, b: List<&2, LoadedFile>) -> List<&2, LoadedFile>:
  match a:
    case Nil{}:
      b
    case Con{h, t}:
      Con{h, concat_loaded(t, b)}

def load_layer_mods.st(st: ParseState, base_env: V.Env, prev_mods: List<&2, LoadedFile>) -> IO(EvalCtx):
  ParseState{mods, +all_decls, errs1} = st
  load_eval_ctx.fin(fixpoint(1n+List.length(&2, TaggedDecl, all_decls), all_decls, base_env), concat_loaded(prev_mods, mods), errs1)

def load_layer_mods(paths: List<&2, String>, cur: EvalCtx) -> IO(EvalCtx):
  match paths:
    case Nil{}:
      IO.pure(EvalCtx, cur)
    case Con{h, t}:
      EvalCtx{base_env, prev_mods, errs} = cur
      do IO<EvalCtx>:
        st : ParseState <- parse_files(Con{h, t}, ParseState{Nil{}, Nil{}, errs})
        load_layer_mods.st(st, base_env, prev_mods)

def load_eval_ctx.parsed(st: ParseState, base_env: V.Env, prev_mods: List<&2, LoadedFile>) -> IO(EvalCtx):
  ParseState{mods, +all_decls, errs1} = st
  load_eval_ctx.fin(fixpoint(1n+List.length(&2, TaggedDecl, all_decls), all_decls, base_env), concat_loaded(prev_mods, mods), errs1)

def load_eval_ctx.ambient(+stdlib_paths: List<&2, String>) -> IO(EvalCtx):
  load_layer_mods(stdlib_paths, EvalCtx{V.empty_env(), Nil{}, 0})

def load_eval_ctx.imp(
  out2: EvalCtx, file: String, ambient_seen: List<&2, String>
) -> IO(EvalCtx):
  EvalCtx{base_env, prev_mods, errs0} = out2
  do IO<EvalCtx>:
    st : ParseState <- load_imports(64n, Con{file, Nil{}}, ambient_seen, ParseState{Nil{}, Nil{}, errs0})
    load_eval_ctx.parsed(st, base_env, prev_mods)

def load_eval_ctx.file(+file: String, +stdlib_paths: List<&2, String>) -> IO(EvalCtx):
  +wm_paths = world_model_ambient()
  +ambient_seen = prepend_list(wm_paths, stdlib_paths)
  do IO<EvalCtx>:
    out1 : EvalCtx <- load_layer_mods(stdlib_paths, EvalCtx{V.empty_env(), Nil{}, 0})
    out2 : EvalCtx <- load_layer_mods(wm_paths, out1)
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

# Throwaway Stage-0 binary emitter (reads N byte/word lists + macos.n headers -> executable Mach-O).
type BVal is Data:
  VNum{n: U32}
  VList{xs: List<&2, BVal>}
  VPair{a: BVal, b: BVal}
  VUnit{}

type DMItem is Data:
  DMItem{name: String, body: P.Expr}

type NumItem is Data:
  NumItem{key: String, val: U32}

type EvOut is Data:
  EvOut{val: BVal, rem: List<&2, BVal>}

type DeclMap is Data:
  DMEmpty{}
  DMLeaf{es: List<&2, DMItem>}
  DMNode{z: DeclMap, o: DeclMap}

def dm_find_b.pick(eq: Bool, e: P.Expr, k: Unit -> Maybe<&2, P.Expr>) -> Maybe<&2, P.Expr>:
  match eq:
    case True{}:
      Some{e}
    case False{}:
      k(Unit{})

def dm_find_b(es: List<&2, DMItem>, +k: String) -> Maybe<&2, P.Expr>:
  match es:
    case Nil{}:
      None{}
    case Con{DMItem{+nm, e}, rest}:
      dm_find_b.pick(String.eq(nm, k), e, _ => dm_find_b(rest, k))

def dm_ins.br(b: Bool, z: DeclMap, o: DeclMap, f: DeclMap -> DeclMap) -> DeclMap:
  match b:
    case True{}:
      DMNode{f(z), o}
    case False{}:
      DMNode{z, f(o)}

def dm_ins(d: Nat, +h: U32, kv: DMItem, tr: DeclMap) -> DeclMap:
  match d:
    case 0n:
      match tr:
        case DMLeaf{es}:
          DMLeaf{Con{kv, es}}
        case _:
          DMLeaf{Con{kv, Nil{}}}
    case 1n+p:
      match tr:
        case DMNode{z, o}:
          dm_ins.br(U32.is_eq((h % 2 : U32), 0), z, o, s => dm_ins(p, (h / 2 : U32), kv, s))
        case _:
          dm_ins.br(U32.is_eq((h % 2 : U32), 0), DMEmpty{}, DMEmpty{}, s => dm_ins(p, (h / 2 : U32), kv, s))

def dm_get.br(b: Bool, z: DeclMap, o: DeclMap, f: DeclMap -> Maybe<&2, P.Expr>) -> Maybe<&2, P.Expr>:
  match b:
    case True{}:
      f(z)
    case False{}:
      f(o)

def dm_get(d: Nat, tr: DeclMap, +h: U32, +k: String) -> Maybe<&2, P.Expr>:
  match d:
    case 0n:
      match tr:
        case DMLeaf{es}:
          dm_find_b(es, k)
        case _:
          None{}
    case 1n+p:
      match tr:
        case DMNode{z, o}:
          dm_get.br(U32.is_eq((h % 2 : U32), 0), z, o, s => dm_get(p, s, (h / 2 : U32), k))
        case _:
          None{}

def dm_add_ds(ds: List<&2, P.Decl>, tr: DeclMap) -> DeclMap:
  match ds:
    case Nil{}:
      tr
    case Con{P.Decl{_, +nm, body}, rest}:
      dm_add_ds(rest, dm_ins(16n, V.str_hash(nm), DMItem{nm, body}, tr))

def dm_from_mods(mods: List<&2, LoadedFile>, tr: DeclMap) -> DeclMap:
  match mods:
    case Nil{}:
      tr
    case Con{LoadedFile{P.Module{_, _, ds}, _}, rest}:
      dm_from_mods(rest, dm_add_ds(ds, tr))

def bv_len(xs: List<&2, BVal>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, t}:
      bv_len(t, (acc + 1 : U32))

def bv_app(a: List<&2, BVal>, b: List<&2, BVal>) -> List<&2, BVal>:
  match a:
    case Nil{}:
      b
    case Con{h, t}:
      Con{h, bv_app(t, b)}

def u32_app(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match a:
    case Nil{}:
      b
    case Con{h, t}:
      Con{h, u32_app(t, b)}

def u32_len(xs: List<&2, U32>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{_, t}:
      u32_len(t, (acc + 1 : U32))

def u32_z(n: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      acc
    case 1n+p:
      u32_z(p, Con{0, acc})

def bv_z(n: Nat, acc: List<&2, BVal>) -> List<&2, BVal>:
  match n:
    case 0n:
      acc
    case 1n+p:
      bv_z(p, Con{VNum{0}, acc})

def u32_pow(e: Nat, +b: U32, acc: U32) -> U32:
  match e:
    case 0n:
      acc
    case 1n+p:
      u32_pow(p, b, (acc * b : U32))

def le32_u(+w: U32) -> List<&2, U32>:
  [U32.and(w, 255), U32.and(U32.shrn(w, 8n), 255), U32.and(U32.shrn(w, 16n), 255), U32.and(U32.shrn(w, 24n), 255)]

def be32_u(+w: U32) -> List<&2, U32>:
  [U32.and(U32.shrn(w, 24n), 255), U32.and(U32.shrn(w, 16n), 255), U32.and(U32.shrn(w, 8n), 255), U32.and(w, 255)]

def u_to_bv(xs: List<&2, U32>) -> List<&2, BVal>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{b, t}:
      Con{VNum{b}, u_to_bv(t)}

def le32_bvs(xs: List<&2, BVal>) -> List<&2, BVal>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{VNum{w}, t}:
      bv_app(u_to_bv(le32_u(w)), le32_bvs(t))
    case Con{_, t}:
      le32_bvs(t)

def be32_bvs(xs: List<&2, BVal>) -> List<&2, BVal>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{VNum{w}, t}:
      bv_app(u_to_bv(be32_u(w)), be32_bvs(t))
    case Con{_, t}:
      be32_bvs(t)

def map_off(xs: List<&2, BVal>, +off: U32) -> List<&2, BVal>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{VNum{n}, t}:
      Con{VNum{(n + off : U32)}, map_off(t, off)}
    case Con{_, t}:
      map_off(t, off)

def bv_to_u.cons(n: U32, r: Result<&2, &2, String, List<&2, U32>>) -> Result<&2, &2, String, List<&2, U32>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{bs}:
      Done{Con{U32.and(n, 255), bs}}

def bv_to_u(xs: List<&2, BVal>) -> Result<&2, &2, String, List<&2, U32>>:
  match xs:
    case Nil{}:
      Done{Nil{}}
    case Con{VNum{n}, t}:
      bv_to_u.cons(n, bv_to_u(t))
    case Con{_, _}:
      Fail{"non-byte element"}

def num_table() -> List<&2, NumItem>:
  [NumItem{"0", 0}, NumItem{"1", 1}, NumItem{"2", 2}, NumItem{"3", 3}, NumItem{"4", 4}, NumItem{"5", 5}, NumItem{"6", 6}, NumItem{"7", 7}, NumItem{"8", 8}, NumItem{"9", 9}, NumItem{"10", 10}, NumItem{"16", 16}, NumItem{"32", 32}, NumItem{"64", 64}, NumItem{"128", 128}, NumItem{"256", 256}, NumItem{"16K", 16384}]

def lookup_num.pick(eq: Bool, n: U32, k: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match eq:
    case True{}:
      Some{n}
    case False{}:
      k(Unit{})

def lookup_num(tbl: List<&2, NumItem>, +s: String) -> Maybe<&2, U32>:
  match tbl:
    case Nil{}:
      None{}
    case Con{NumItem{k, n}, rest}:
      lookup_num.pick(String.eq(k, s), n, _ => lookup_num(rest, s))

def flat_pair(v: BVal) -> List<&2, BVal>:
  match v:
    case VPair{a, b}:
      bv_app(flat_pair(a), flat_pair(b))
    case other:
      Con{other, Nil{}}

def take_hole(args: List<&2, BVal>) -> Result<&2, &2, String, EvOut>:
  match args:
    case Nil{}:
      Fail{"missing hole arg"}
    case Con{+x, Nil{}}:
      Done{EvOut{x, Con{x, Nil{}}}}
    case Con{x, rest}:
      Done{EvOut{x, rest}}

def is_hole(+s: String) -> Bool:
  String.eq(s, "ℕ") || String.eq(s, "ℤ") || String.eq(s, "𝔹") || String.eq(s, "𝔹₈[]") || String.eq(s, "[]") || String.eq(s, "𝕎₃₂")

def if_m(b: Bool, t: Unit -> Maybe<&2, BVal>, f: Unit -> Maybe<&2, BVal>) -> Maybe<&2, BVal>:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def if_u(b: Bool, t: Unit -> Maybe<&2, U32>, f: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match b:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def bin_u32(+op: String, +a: U32, +b: U32) -> Maybe<&2, U32>:
  if_u(String.eq(op, "+"), _ => Some{(a + b : U32)}, _ =>
  if_u(String.eq(op, "∸"), _ => Some{Bool.pick(U32, (a < b : U32), 0, (a - b : U32))}, _ =>
  if_u(String.eq(op, "*"), _ => Some{(a * b : U32)}, _ =>
  if_u(String.eq(op, "/"), _ => Some{Bool.pick(U32, U32.is_eq(b, 0), 0, (a / b : U32))}, _ =>
  if_u(String.eq(op, "%"), _ => Some{Bool.pick(U32, U32.is_eq(b, 0), 0, (a % b : U32))}, _ =>
  if_u(String.eq(op, "^"), _ => Some{u32_pow(U32.to_nat(b), a, 1)}, _ =>
  if_u(String.eq(op, "≪"), _ => Some{U32.shln(a, U32.to_nat(b))}, _ =>
  if_u(String.eq(op, "≫"), _ => Some{U32.shrn(a, U32.to_nat(b))}, _ =>
  if_u(String.eq(op, "|"), _ => Some{U32.or(a, b)}, _ =>
  if_u(String.eq(op, "&"), _ => Some{U32.and(a, b)}, _ =>
  if_u(String.eq(op, "^ᵇ"), _ => Some{U32.xor(a, b)}, _ => None{})))))))))))

def wrap_num_m(m: Maybe<&2, U32>) -> Maybe<&2, BVal>:
  match m:
    case None{}:
      None{}
    case Some{n}:
      Some{VNum{n}}

def apply_op.pair(a: BVal, b: BVal, +nm: String) -> Maybe<&2, BVal>:
  match a b:
    case VNum{x} VNum{y}:
      wrap_num_m(bin_u32(nm, x, y))
    case VNum{+n} VList{+xs}:
      if_m(String.eq(nm, "::"), _ => Some{VList{Con{VNum{n}, xs}}}, _ =>
      if_m(String.eq(nm, "↓"), _ => Some{VList{List.drop(&2, BVal, xs, U32.to_nat(n))}}, _ =>
      if_m(String.eq(nm, "↾ₙ"), _ => Some{VList{List.take(&2, BVal, xs, U32.to_nat(n))}}, _ => None{})))
    case VList{l1} VList{l2}:
      if_m(String.eq(nm, "++"), _ => Some{VList{bv_app(l1, l2)}}, _ => None{})
    case h VList{t}:
      if_m(String.eq(nm, "::"), _ => Some{VList{Con{h, t}}}, _ => None{})
    case _ _:
      None{}

def apply_op(+nm: String, v: BVal) -> Maybe<&2, BVal>:
  match v:
    case VNum{+n}:
      if_m(String.eq(nm, "≻"), _ => Some{VNum{(n + 1 : U32)}}, _ =>
      if_m(String.eq(nm, "≺"), _ => Some{VNum{Bool.pick(U32, U32.is_eq(n, 0), 0, (n - 1 : U32))}}, _ =>
      if_m(String.eq(nm, "0ₙ"), _ => Some{VList{bv_z(U32.to_nat(n), Nil{})}}, _ =>
      if_m(String.eq(nm, "le32ᵇ"), _ => Some{VList{u_to_bv(le32_u(n))}}, _ =>
      if_m(String.eq(nm, "be32"), _ => Some{VList{u_to_bv(be32_u(n))}}, _ => None{})))))
    case VList{+xs}:
      if_m(String.eq(nm, "le32[]"), _ => Some{VList{le32_bvs(xs)}}, _ =>
      if_m(String.eq(nm, "be32[]"), _ => Some{VList{be32_bvs(xs)}}, _ =>
      if_m(String.eq(nm, "|[]|"), _ => Some{VNum{bv_len(xs, 0)}}, _ =>
      if_m(String.eq(nm, "ascii_lo"), _ => Some{VList{map_off(xs, 96)}}, _ =>
      if_m(String.eq(nm, "ascii_hi"), _ => Some{VList{map_off(xs, 64)}}, _ =>
      if_m(String.eq(nm, "ascii_dig"), _ => Some{VList{map_off(xs, 48)}}, _ => None{}))))))
    case VPair{+a, +b}:
      if_m(String.eq(nm, "π₁"), _ => Some{a}, _ =>
      if_m(String.eq(nm, "π₂"), _ => Some{b}, _ =>
      apply_op.pair(a, b, nm)))
    case VUnit{}:
      None{}

def ev_bind(
  r: Result<&2, &2, String, EvOut>,
  f: BVal -> List<&2, BVal> -> Result<&2, &2, String, EvOut>
) -> Result<&2, &2, String, EvOut>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{EvOut{v, rem}}:
      f(v, rem)

def ev_atom.lookup(m: Maybe<&2, P.Expr>, +s: String, args: List<&2, BVal>, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match m:
    case None{}:
      Fail{"unbound " ++ s}
    case Some{body}:
      rec(body, args)

def ev_atom.uop(m: Maybe<&2, BVal>, rem: List<&2, BVal>, +s: String, dm: DeclMap, args: List<&2, BVal>, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match m:
    case Some{res}:
      Done{EvOut{res, rem}}
    case None{}:
      ev_atom.lookup(dm_get(16n, dm, V.str_hash(s), s), s, args, rec)

def ev_atom.uop_arg(r: Result<&2, &2, String, EvOut>, +s: String, dm: DeclMap, args: List<&2, BVal>, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match r:
    case Fail{_}:
      ev_atom.lookup(dm_get(16n, dm, V.str_hash(s), s), s, args, rec)
    case Done{EvOut{v, rem}}:
      ev_atom.uop(apply_op(s, v), rem, s, dm, args, rec)

def ev_atom.hole(h: Bool, +s: String, dm: DeclMap, +args: List<&2, BVal>, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match h:
    case True{}:
      take_hole(args)
    case False{}:
      ev_atom.uop_arg(take_hole(args), s, dm, args, rec)

def ev_atom.empty(eq: Bool, +s: String, dm: DeclMap, args: List<&2, BVal>, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match eq:
    case True{}:
      Done{EvOut{VList{Nil{}}, args}}
    case False{}:
      ev_atom.hole(is_hole(s), s, dm, args, rec)

def ev_atom.num(m: Maybe<&2, U32>, +s: String, dm: DeclMap, args: List<&2, BVal>, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match m:
    case Some{n}:
      Done{EvOut{VNum{n}, args}}
    case None{}:
      ev_atom.empty(String.eq(s, "∅"), s, dm, args, rec)

def ev_seq.lookup(m: Maybe<&2, P.Expr>, +nm: String, xv: BVal, rem1: List<&2, BVal>, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match m:
    case None{}:
      Fail{"unknown fn " ++ nm}
    case Some{body}:
      ev_bind(rec(body, flat_pair(xv)), rv => _ => Done{EvOut{rv, rem1}})

def ev_seq.op(m: Maybe<&2, BVal>, +nm: String, xv: BVal, rem1: List<&2, BVal>, dm: DeclMap, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match m:
    case Some{res}:
      Done{EvOut{res, rem1}}
    case None{}:
      ev_seq.lookup(dm_get(16n, dm, V.str_hash(nm), nm), nm, xv, rem1, rec)

def ev_ast.seq(f: P.Expr, +xv: BVal, r1: List<&2, BVal>, +dm: DeclMap, rec: P.Expr -> List<&2, BVal> -> Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, EvOut>:
  match f:
    case P.Atom{+nm}:
      ev_seq.op(apply_op(nm, xv), nm, xv, r1, dm, rec)
    case f2:
      ev_bind(rec(f2, flat_pair(xv)), rv => _ => Done{EvOut{rv, r1}})

def ev_ast(+fuel: Nat, e: P.Expr, +dm: DeclMap, args: List<&2, BVal>) -> Result<&2, &2, String, EvOut>:
  match fuel:
    case 0n:
      Fail{"eval fuel exhausted"}
    case 1n+p:
      match e:
        case P.Top{}:
          Done{EvOut{VUnit{}, args}}
        case P.Bot{a}:
          ev_ast(p, a, dm, args)
        case P.Lift{a}:
          ev_ast(p, a, dm, args)
        case P.Seal{a}:
          ev_ast(p, a, dm, args)
        case P.Par{a, b}:
          ev_bind(ev_ast(p, a, dm, args), va => r1 => ev_bind(ev_ast(p, b, dm, r1), vb => r2 => Done{EvOut{VPair{va, vb}, r2}}))
        case P.Atom{+s}:
          ev_atom.num(lookup_num(num_table(), s), s, dm, args, b => a => ev_ast(p, b, dm, a))
        case P.Seq{f, x}:
          ev_bind(ev_ast(p, x, dm, args), xv => r1 => ev_ast.seq(f, xv, r1, dm, b => a => ev_ast(p, b, dm, a)))

def hex_nib(+c: U32) -> U32:
  Bool.pick(U32, (c < 58 : U32), (c - 48 : U32),
  Bool.pick(U32, (c < 71 : U32), (c - 55 : U32), (c - 87 : U32)))

def hex_to_bytes(cs: List<&2, Char>) -> List<&2, U32>:
  match cs:
    case Con{Chr{a}, Con{Chr{b}, rest}}:
      Con{U32.or(U32.shln(hex_nib(a), 4n), hex_nib(b)), hex_to_bytes(rest)}
    case _:
      Nil{}

def splice_u(+bs: List<&2, U32>, +off: U32, +rep: List<&2, U32>) -> List<&2, U32>:
  pre = List.take(&2, U32, bs, U32.to_nat(off))
  suf = List.drop(&2, U32, bs, U32.to_nat((off + u32_len(rep, 0) : U32)))
  u32_app(pre, u32_app(rep, suf))

def wr_to_res(wr: Result<&1, &1, U32 & String, Unit>) -> Result<&2, &2, String, Unit>:
  match wr:
    case Fail{(_, msg)}:
      Fail{msg}
    case Done{_}:
      Done{Unit{}}

def write_raw_file.fin(f: File, wr: Result<&1, &1, U32 & String, Unit>) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    _ : Unit <- File.close(f)
    return wr_to_res(wr)

def write_raw_file.pair(pair: File & Result<&1, &1, U32 & String, Unit>) -> IO(Result<&2, &2, String, Unit>):
  (f2, wr) = pair
  write_raw_file.fin(f2, wr)

def write_raw_file.op(bs: List<&2, U32>, rf: Result<&1, &1, U32 & String, File>) -> IO(Result<&2, &2, String, Unit>):
  match rf:
    case Fail{(_, msg)}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{msg})
    case Done{f}:
      do IO<Result<&2, &2, String, Unit>>:
        pair : (File & Result<&1, &1, U32 & String, Unit>) <- File.write_bytes(f, bs)
        write_raw_file.pair(pair)

def write_raw_file(path: String, bs: List<&2, U32>) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    rf : Result<&1, &1, U32 & String, File> <- File.open(path, "w")
    write_raw_file.op(bs, rf)

def hash_page_io(+tmp: String, page: List<&2, U32>) -> IO(List<&2, U32>):
  do IO<List<&2, U32>>:
    _ : Result<&2, &2, String, Unit> <- write_raw_file(tmp, page)
    hx : String <- sha256_file(tmp)
    return hex_to_bytes(String.to_list(hx))

def hash_pages_io(n: Nat, +tmp: String, +bs: List<&2, U32>) -> IO(List<&2, U32>):
  match n:
    case 0n:
      IO.pure(List<&2, U32>, Nil{})
    case 1n+p:
      do IO<List<&2, U32>>:
        h : List<&2, U32> <- hash_page_io(tmp, List.take(&2, U32, bs, 16384n))
        t : List<&2, U32> <- hash_pages_io(p, tmp, List.drop(&2, U32, bs, 16384n))
        return u32_app(h, t)

def emit_macho.finish(+out_path: String, +nbytes: U32, wr: Result<&2, &2, String, Unit>) -> IO(Unit):
  match wr:
    case Fail{msg}:
      IO.print("WRITE FAIL: " ++ msg)
    case Done{_}:
      do IO<Unit>:
        _ : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("chmod", ["+x", out_path], "", 4096, 5000)
        IO.print("EMITTED: " ++ out_path ++ " (" ++ U32.show(nbytes) ++ " bytes)")

def emit_macho.sign(+out_path: String, +hdr_bs: List<&2, U32>, +dir_bs: List<&2, U32>, +code_bs: List<&2, U32>) -> IO(Unit):
  +code_len = u32_len(code_bs, 0)
  +hdr_len = u32_len(hdr_bs, 0)
  +pages = (((code_len + 1024 : U32) + 16383 : U32) / 16384 : U32)
  +tlim = (pages * 16384 : U32)
  +ssz = (116 + (pages * 32 : U32) : U32)
  +lvm = (((ssz + 16383 : U32) / 16384 : U32) * 16384 : U32)
  h1 = splice_u(hdr_bs, 136, le32_u(tlim))
  h2 = splice_u(h1, 152, le32_u(tlim))
  h3 = splice_u(h2, 280, le32_u(tlim))
  h4 = splice_u(h3, 288, le32_u(lvm))
  h5 = splice_u(h4, 296, le32_u(tlim))
  h6 = splice_u(h5, 304, le32_u(ssz))
  h7 = splice_u(h6, 416, le32_u(tlim))
  hf = splice_u(h7, 420, le32_u(ssz))
  d1 = splice_u(dir_bs, 4, be32_u(ssz))
  d2 = splice_u(d1, 24, be32_u((ssz - 20 : U32)))
  d3 = splice_u(d2, 48, be32_u(pages))
  d4 = splice_u(d3, 52, be32_u(tlim))
  df = splice_u(d4, 96, be32_u(tlim))
  +tpages = u32_app(hf, u32_app(u32_z(U32.to_nat((1024 - hdr_len : U32)), Nil{}), u32_app(code_bs, u32_z(U32.to_nat(((tlim - 1024 : U32) - code_len : U32)), Nil{}))))
  do IO<Unit>:
    slots : List<&2, U32> <- hash_pages_io(U32.to_nat(pages), out_path ++ ".page.tmp", tpages)
    _ : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("rm", ["-f", out_path ++ ".page.tmp"], "", 4096, 5000)
    img : List<&2, U32> = u32_app(tpages, u32_app(df, slots))
    wr : Result<&2, &2, String, Unit> <- write_raw_file(out_path, img)
    emit_macho.finish(out_path, (tlim + ssz : U32), wr)

def unpack_bytes_res(r: Result<&2, &2, String, EvOut>) -> Result<&2, &2, String, List<&2, U32>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{EvOut{VList{xs}, _}}:
      bv_to_u(xs)
    case Done{EvOut{_, _}}:
      Fail{"not a byte list"}

def emit_macho.dir(+out_path: String, hdr_bs: List<&2, U32>, code_bs: List<&2, U32>, r: Result<&2, &2, String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.print("DIR FAIL: " ++ e)
    case Done{dir_bs}:
      emit_macho.sign(out_path, hdr_bs, dir_bs, code_bs)

def emit_macho.hdr(+out_path: String, +dm: DeclMap, code_bs: List<&2, U32>, r: Result<&2, &2, String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.print("HDR FAIL: " ++ e)
    case Done{hdr_bs}:
      emit_macho.dir(out_path, hdr_bs, code_bs, unpack_bytes_res(ev_ast(256n, P.Atom{"macho_directory_prefix"}, dm, Nil{})))

def emit_macho.code(+out_path: String, +dm: DeclMap, r: Result<&2, &2, String, List<&2, U32>>) -> IO(Unit):
  match r:
    case Fail{e}:
      IO.print("CODE FAIL: " ++ e)
    case Done{+code_bs}:
      +clen = u32_len(code_bs, 0)
      emit_macho.hdr(out_path, dm, code_bs, unpack_bytes_res(ev_ast(256n, P.Seq{P.Atom{"macho_fixed_header"}, P.Atom{"ℕ"}}, dm, Con{VNum{clen}, Nil{}})))

def compile_n_expr(+dm: DeclMap, e: P.Expr, +out_path: String) -> IO(Unit):
  emit_macho.code(out_path, dm, unpack_bytes_res(ev_ast(4096n, e, dm, Nil{})))

def run_compile.parsed(res: Result<&2, &2, String, P.Expr>, mods: List<&2, LoadedFile>, out_path: String) -> IO(Unit):
  match res:
    case Fail{msg}:
      IO.print("PARSE FAIL: " ++ msg)
    case Done{expr}:
      compile_n_expr(dm_from_mods(mods, DMEmpty{}), expr, out_path)

def run_compile.exec(entry_opt: Maybe<&2, String>, file: String, mods: List<&2, LoadedFile>, out_path: String) -> IO(Unit):
  match entry_opt:
    case None{}:
      IO.print("COMPILE FAIL: no entry in " ++ file)
    case Some{expr_str}:
      run_compile.parsed(P.parse_expr(expr_str), mods, out_path)

def run_compile.ok(ok: Bool, errs: U32, +file: String, expr_opt: Maybe<&2, String>, +mods: List<&2, LoadedFile>, out_path: String) -> IO(Unit):
  match ok:
    case True{}:
      match expr_opt:
        case Some{expr_str}:
          run_compile.exec(Some{expr_str}, file, mods, out_path)
        case None{}:
          do IO<Unit>:
            entry : Maybe<&2, String> <- resolve_entry_name(file, mods)
            run_compile.exec(entry, file, mods, out_path)
    case False{}:
      IO.print("COMPILE ABORTED: " ++ U32.show(errs) ++ " error(s)")

def run_compile.ctx(ctx: EvalCtx, file: String, expr_opt: Maybe<&2, String>, out_path: String) -> IO(Unit):
  EvalCtx{_, mods, +errs} = ctx
  run_compile.ok(U32.is_eq(errs, 0), errs, file, expr_opt, mods, out_path)

def run_compile(+file: String, expr_opt: Maybe<&2, String>, out_path: String) -> IO(Unit):
  do IO<Unit>:
    stdlib_paths : List<&2, String> <- discover_stdlib()
    ctx : EvalCtx <- load_eval_ctx.file(file, stdlib_paths)
    run_compile.ctx(ctx, file, expr_opt, out_path)

def run_compile_args.o(is_o: Bool, file: String, expr_opt: Maybe<&2, String>, out_path: String) -> IO(Unit):
  match is_o:
    case True{}:
      run_compile(file, expr_opt, out_path)
    case False{}:
      IO.print("usage: n --compile <file.n> [expr] -o <out>")

def run_compile_args(rest: List<&2, String>) -> IO(Unit):
  match rest:
    case Con{file, Con{flag, Con{out_path, Nil{}}}}:
      run_compile_args.o(String.eq(flag, "-o"), file, None{}, out_path)
    case Con{file, Con{expr, Con{flag, Con{out_path, Nil{}}}}}:
      run_compile_args.o(String.eq(flag, "-o"), file, Some{expr}, out_path)
    case _:
      IO.print("usage: n --compile <file.n> [expr] -o <out>")

def usage_str() -> String:
  "usage: n <file.n ...> | --verify [file.n ...] | --eval [file.n] <expr> | --run <file.n> [-o <out>] | --compile <file.n> [expr] -o <out> | --stream <cc|gwtc|sparc|pantheon|planck> <path> | --install | --help"

def dispatch_flag.inst(is_inst: Bool, all: List<&2, String>) -> IO(Unit):
  match is_inst:
    case True{}:
      run_install()
    case False{}:
      run_verify_list(all)

def dispatch_flag.comp(is_comp: Bool, +h: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match is_comp:
    case True{}:
      run_compile_args(rest)
    case False{}:
      dispatch_flag.inst(String.eq(h, "--install"), all)

def dispatch_flag.run(is_run: Bool, +h: String, rest: List<&2, String>, all: List<&2, String>) -> IO(Unit):
  match is_run:
    case True{}:
      run_file_args(rest)
    case False{}:
      dispatch_flag.comp(String.eq(h, "--compile"), h, rest, all)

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
