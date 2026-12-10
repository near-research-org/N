# Stage-0 Bend 2 bootstrap CLI for N (`check`, `verify`, `eval`, `emit`, `stage1`).
import Base
import ./stdlib/io/files.bend as Fs
import ./stdlib/core/control.bend as Ctrl
import ./stdlib/core/pair.bend as Pr
import ./stdlib/core/option.bend as Opt
import ./stdlib/core/result.bend as Res
import ./stdlib/collections/list.bend as Lst
import ./stdlib/text/ident.bend as Ident
import ./stdlib/bytes/bytes.bend as Bytes
import ./stdlib/bytes/rope.bend as Rope
import ./src/parser/ast.bend as Ast
import ./src/runtime/eval.bend as Eval
import ./src/verifier/nbe.bend as Nbe
import ./src/verifier/verify.bend as Ver

type RawFile is Data:
  RawFile{rel: String, rope: Rope.ByteRope}

type LoadedBundle is Data:
  LoadedBundle{mods: List<&2, Ast.Module>, raws: List<&2, RawFile>}

type ClosureState is Data:
  ClosureState{
    queue: List<&2, String>,
    seen: List<&2, String>,
    mods_rev: List<&2, Ast.Module>,
    raws_rev: List<&2, RawFile>
  }

def usage_msg() -> String:
  "usage: n_stage0 <file.n | check <file.n|dir> | verify [root] <file.n|stdlib|dir> | eval <file.n|dir> expr | emit <file.n|dir> expr out | stage1 <file.n|dir> out>"

def fail_exit(msg: String) -> IO(Unit):
  do IO<Unit>:
    _ : Unit <- IO.print_err(msg)
    IO.exit(1)

def keep_workspace_dir(name: String) -> Bool:
  +n = name
  Bool.not(String.starts_with(n, ".")) &&
  Bool.not(String.eq(n, "bootstrap")) &&
  Bool.not(String.eq(n, "target"))

def is_n_path(p: String) -> Bool:
  +fn = Fs.path.file_name(p)
  Bool.not(String.starts_with(fn, ".")) && String.eq(Fs.path.extension(fn), "n")

def discover_workspace_n(root: String) -> IO(List<&2, String>):
  Fs.walk_files(~keep_workspace_dir, ~is_n_path, root)

def discover_stdlib_n(root: String) -> IO(List<&2, String>):
  Fs.walk_files_under(~keep_workspace_dir, ~is_n_path, Fs.path.join(root, "stdlib"), "stdlib")

def join_root_rel(+root: String, +rel: String) -> String:
  Bool.pick(String, String.is_empty(root), rel, Fs.path.join(root, rel))

def parse_bytes_pair(
  +rel: String, pair: Bytes.Bytes & Bytes.Bytes
) -> Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>:
  (b1, b2) = pair
  txt = Bytes.to_utf8(b1)
  rope = Rope.br_from_bytes(b2)
  Res.res_map(
    String, Ast.Module, Sigma<&2, &2, Ast.Module, _ => RawFile>,
    Ast.parse_module(rel, txt),
    m => (m, RawFile{rel, rope}))

def parse_read_file(
  +rel: String, r: Result<&2, &1, String, Bytes.Bytes>
) -> Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{bs}:
      parse_bytes_pair(rel, Bytes.clone(bs))

def load_one_module(
  +root: String, +rel: String
) -> IO(Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>):
  do IO<Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>>:
    r : Result<&2, &1, String, Bytes.Bytes> <- Fs.read_file(join_root_rel(root, rel))
    return parse_read_file(rel, r)

def load_all_modules.step(
  one: Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>,
  cont: Ast.Module -> RawFile -> IO(Result<&2, &2, String, LoadedBundle>)
) -> IO(Result<&2, &2, String, LoadedBundle>):
  match one:
    case Fail{e}:
      IO.pure(Result<&2, &2, String, LoadedBundle>, Fail{e})
    case Done{(m, rf)}:
      cont(m, rf)

def load_all_modules(
  rels: List<&2, String>, +root: String,
  mods_acc: List<&2, Ast.Module>, raw_acc: List<&2, RawFile>
) -> IO(Result<&2, &2, String, LoadedBundle>):
  match rels:
    case Nil{}:
      IO.pure(
        Result<&2, &2, String, LoadedBundle>,
        Done{LoadedBundle{List.reverse(&2, Ast.Module, mods_acc), List.reverse(&2, RawFile, raw_acc)}})
    case Con{+rel, rest}:
      do IO<Result<&2, &2, String, LoadedBundle>>:
        one : Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>> <- load_one_module(root, rel)
        load_all_modules.step(one, m => rf => load_all_modules(rest, root, Con{m, mods_acc}, Con{rf, raw_acc}))

def chmod_if_ok(+path: String, wr: Result<&2, &2, String, Unit>) -> IO(Result<&2, &2, String, Unit>):
  match wr:
    case Fail{e}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{e})
    case Done{_}:
      do IO<Result<&2, &2, String, Unit>>:
        _ : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("/bin/chmod", ["755", path], "", 4096, 5000)
        return Done{Unit{}}

def write_exec_rope(+path: String, rope: Rope.ByteRope) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    wr : Result<&2, &2, String, Unit> <- Fs.write_file(path, Rope.br_to_bytes(rope))
    chmod_if_ok(path, wr)

def resolve_file_root.done(
  +file_path: String, found: Maybe<&2, String>
) -> IO(Sigma<&2, &2, String, _ => String>):
  match found:
    case Some{+r}:
      IO.pure(Sigma<&2, &2, String, _ => String>, (r, Fs.path.relative_to(r, file_path)))
    case None{}:
      do IO<Sigma<&2, &2, String, _ => String>>:
        has_std : Bool <- Fs.is_dir("stdlib")
        return (Bool.pick(String, has_std, ".", ""), Ident.strip_dot_slash(file_path))

def resolve_file_root(+file_path: String) -> IO(Sigma<&2, &2, String, _ => String>):
  do IO<Sigma<&2, &2, String, _ => String>>:
    found : Maybe<&2, String> <- Fs.find_ancestor_with_dir(12n, Fs.path.parent(Ident.strip_dot_slash(file_path)), "stdlib")
    resolve_file_root.done(file_path, found)

def enqueue_unseen_nonstd(
  deps: List<&2, String>, +seen: List<&2, String>, +q: List<&2, String>
) -> List<&2, String>:
  match deps:
    case Nil{}:
      q
    case Con{+d, rest}:
      keep = Bool.not(String.starts_with(d, "stdlib/")) &&
        Bool.not(Lst.str_list_has(seen, d)) &&
        Bool.not(Lst.str_list_has(q, d))
      next_q = Bool.pick(List<&2, String>, keep, List.append(&2, String, q, [d]), q)
      enqueue_unseen_nonstd(rest, seen, next_q)

def filter_existing_imps(deps: List<&2, String>, +root: String) -> IO(List<&2, String>):
  match deps:
    case Nil{}:
      IO.pure(List<&2, String>, Nil{})
    case Con{+d, rest}:
      do IO<List<&2, String>>:
        ok : Bool <- Fs.is_regular(join_root_rel(root, d))
        +tail : List<&2, String> <- filter_existing_imps(rest, root)
        return Bool.pick(List<&2, String>, ok, Con{d, tail}, tail)

def load_target_closure.advance(
  +root: String, +has_ftn: Bool, +rel: String,
  rest_q: List<&2, String>, seen: List<&2, String>,
  mods_rev: List<&2, Ast.Module>, raws_rev: List<&2, RawFile>,
  one: Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>
) -> IO(Result<&2, &2, String, ClosureState>):
  match one:
    case Fail{e}:
      IO.pure(Result<&2, &2, String, ClosureState>, Fail{e})
    case Done{(Ast.Module{+mrel, +imps, ds}, rf)}:
      +seen2 = {Con{rel, seen} : List<&2, String>}
      +irels = Ver.imps_to_rels(imps)
      cand = Ctrl.when(List<&2, String>,
        has_ftn && Bool.not(String.eq(mrel, "verified_model/FTN.n")) && Bool.not(String.starts_with(mrel, "stdlib/")),
        u => Con{"verified_model/FTN.n", irels},
        u => irels)
      do IO<Result<&2, &2, String, ClosureState>>:
        existing : List<&2, String> <- filter_existing_imps(cand, root)
        q2 : List<&2, String> <- IO.pure(List<&2, String>, enqueue_unseen_nonstd(existing, seen2, rest_q))
        return Done{ClosureState{q2, seen2, Con{Ast.Module{mrel, imps, ds}, mods_rev}, Con{rf, raws_rev}}}

def load_target_closure.next(
  step: Result<&2, &2, String, ClosureState>,
  cont: ClosureState -> IO(Result<&2, &2, String, LoadedBundle>)
) -> IO(Result<&2, &2, String, LoadedBundle>):
  match step:
    case Fail{e}:
      IO.pure(Result<&2, &2, String, LoadedBundle>, Fail{e})
    case Done{st}:
      cont(st)

def load_target_closure(
  fuel: Nat, +root: String, +has_ftn: Bool, st: ClosureState
) -> IO(Result<&2, &2, String, LoadedBundle>):
  match fuel st:
    case 0n ClosureState{_, _, mods_rev, raws_rev}:
      IO.pure(
        Result<&2, &2, String, LoadedBundle>,
        Done{LoadedBundle{List.reverse(&2, Ast.Module, mods_rev), List.reverse(&2, RawFile, raws_rev)}})
    case _ ClosureState{Nil{}, _, mods_rev, raws_rev}:
      IO.pure(
        Result<&2, &2, String, LoadedBundle>,
        Done{LoadedBundle{List.reverse(&2, Ast.Module, mods_rev), List.reverse(&2, RawFile, raws_rev)}})
    case 1n+nf ClosureState{Con{+rel, +rest_q}, +seen, +mods_rev, +raws_rev}:
      +nf2 = nf
      Ctrl.when(IO(Result<&2, &2, String, LoadedBundle>),
        Lst.str_list_has(seen, rel) || String.starts_with(rel, "stdlib/"),
        u => load_target_closure(nf2, root, has_ftn, ClosureState{rest_q, seen, mods_rev, raws_rev}),
        u => (
          do IO<Result<&2, &2, String, LoadedBundle>>:
            one : Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>> <- load_one_module(root, rel)
            step : Result<&2, &2, String, ClosureState> <- load_target_closure.advance(root, has_ftn, rel, rest_q, seen, mods_rev, raws_rev, one)
            load_target_closure.next(step, st2 => load_target_closure(nf2, root, has_ftn, st2))))

def merge_bundles(b1: LoadedBundle, b2: LoadedBundle) -> LoadedBundle:
  LoadedBundle{m1, r1} = b1
  LoadedBundle{m2, r2} = b2
  LoadedBundle{List.append(&2, Ast.Module, m1, m2), List.append(&2, RawFile, r1, r2)}

def merge_loaded(
  std_loaded: Result<&2, &2, String, LoadedBundle>,
  closure_loaded: Result<&2, &2, String, LoadedBundle>
) -> Result<&2, &2, String, LoadedBundle>:
  Res.res_map(
    String, Sigma<&2, &2, LoadedBundle, _ => LoadedBundle>, LoadedBundle,
    Res.res_zip(String, LoadedBundle, LoadedBundle, std_loaded, closure_loaded),
    +p => merge_bundles(Pr.sig_fst(LoadedBundle, LoadedBundle, p), Pr.sig_snd(LoadedBundle, LoadedBundle, p)))

def load_std_only(+root: String) -> IO(Result<&2, &2, String, LoadedBundle>):
  Ctrl.when(IO(Result<&2, &2, String, LoadedBundle>),
    String.is_empty(root),
    u => IO.pure(Result<&2, &2, String, LoadedBundle>, Done{LoadedBundle{Nil{}, Nil{}}}),
    u => (
      do IO<Result<&2, &2, String, LoadedBundle>>:
        has_std : Bool <- Fs.is_dir(Fs.path.join(root, "stdlib"))
        Ctrl.when(IO(Result<&2, &2, String, LoadedBundle>), has_std,
          x => (
            do IO<Result<&2, &2, String, LoadedBundle>>:
              srels : List<&2, String> <- discover_stdlib_n(root)
              load_all_modules(srels, root, Nil{}, Nil{})),
          x => IO.pure(Result<&2, &2, String, LoadedBundle>, Done{LoadedBundle{Nil{}, Nil{}}}))))

def load_target_bundle(+root: String, +target: String) -> IO(Result<&2, &2, String, LoadedBundle>):
  +fspath = join_root_rel(root, target)
  do IO<Result<&2, &2, String, LoadedBundle>>:
    ok : Bool <- Fs.is_regular(fspath)
    Ctrl.when(IO(Result<&2, &2, String, LoadedBundle>), Bool.not(ok),
      u => IO.pure(Result<&2, &2, String, LoadedBundle>, Fail{"target not found: " ++ fspath}),
      u => (
        do IO<Result<&2, &2, String, LoadedBundle>>:
          std_loaded : Result<&2, &2, String, LoadedBundle> <- load_std_only(root)
          has_ftn : Bool <- Fs.is_regular(join_root_rel(root, "verified_model/FTN.n"))
          closure_loaded : Result<&2, &2, String, LoadedBundle> <- load_target_closure(
            4096n, root, has_ftn, ClosureState{[target], Nil{}, Nil{}, Nil{}})
          return merge_loaded(std_loaded, closure_loaded)))

def load_workspace_dir(+root: String) -> IO(Result<&2, &2, String, LoadedBundle>):
  do IO<Result<&2, &2, String, LoadedBundle>>:
    rels : List<&2, String> <- discover_workspace_n(root)
    load_all_modules(rels, root, Nil{}, Nil{})

def load_root_or_file(+target_raw: String) -> IO(Result<&2, &2, String, LoadedBundle>):
  Ctrl.when(IO(Result<&2, &2, String, LoadedBundle>), String.ends_with(target_raw, ".n"),
    u => (
      do IO<Result<&2, &2, String, LoadedBundle>>:
        +rf : Sigma<&2, &2, String, _ => String> <- resolve_file_root(target_raw)
        load_target_bundle(Pr.sig_fst(String, String, rf), Pr.sig_snd(String, String, rf))),
    u => load_workspace_dir(target_raw))

def register_mod_decls(prog: Eval.Prog, m: Ast.Module) -> Eval.Prog:
  Ast.Module{_, _, ds} = m
  Eval.register_decls(ds, prog)

def build_prog.mods(ms: List<&2, Ast.Module>, prog: Eval.Prog) -> Eval.Prog:
  match ms:
    case Nil{}:
      prog
    case Con{m, rest}:
      build_prog.mods(rest, register_mod_decls(prog, m))

def is_stdlib_mod(m: Ast.Module) -> Bool:
  Ast.Module{rel, _, _} = m
  String.starts_with(rel, "stdlib/")

def is_ftn_mod(m: Ast.Module) -> Bool:
  Ast.Module{rel, _, _} = m
  String.eq(rel, "verified_model/FTN.n")

def is_other_mod(m: Ast.Module) -> Bool:
  Ast.Module{+rel, _, _} = m
  Bool.not(String.starts_with(rel, "stdlib/")) && Bool.not(String.eq(rel, "verified_model/FTN.n"))

def build_prog(+ms: List<&2, Ast.Module>) -> Eval.Prog:
  std_ms = Lst.list_filter(~Ast.Module, ~is_stdlib_mod, ms)
  ftn_ms = Lst.list_filter(~Ast.Module, ~is_ftn_mod, ms)
  oth_ms = Lst.list_filter(~Ast.Module, ~is_other_mod, ms)
  p1 = build_prog.mods(std_ms, Eval.empty_prog())
  p2 = build_prog.mods(ftn_ms, p1)
  Eval.finalize_prog(build_prog.mods(oth_ms, p2))

def raw_file_to_pair_val(rf: RawFile) -> Eval.Val:
  RawFile{rel, rope} = rf
  Eval.VPar{Eval.VBytes{Rope.br_from_utf8(rel)}, Eval.VBytes{rope}}

def raw_files_to_val(rfs: List<&2, RawFile>) -> Eval.Val:
  Eval.list_to_val(Lst.list_map(~RawFile, ~Eval.Val, ~raw_file_to_pair_val, rfs))

# ---- CLI Command Runners ----
def run_check.done(loaded: Result<&2, &2, String, LoadedBundle>) -> IO(Unit):
  match loaded:
    case Fail{e}:
      fail_exit("CHECK FAILED: " ++ e)
    case Done{LoadedBundle{+ms, _}}:
      +mcount = U32.from_nat(List.length(&2, Ast.Module, ms))
      +dcount = Ver.count_total_decls(ms, 0)
      IO.print("OK: parsed " ++ U32.show(mcount) ++ " modules (" ++ U32.show(dcount) ++ " declarations)")

def run_check(+target: String) -> IO(Unit):
  do IO<Unit>:
    loaded : Result<&2, &2, String, LoadedBundle> <- load_root_or_file(target)
    run_check.done(loaded)

def run_verify.report(rep: Ver.VerifyReport) -> IO(Unit):
  Ver.VerifyReport{+mc, +dc, +ac, +errs} = rep
  +ecnt = U32.from_nat(List.length(&2, Ver.VerifyErr, errs))
  Ctrl.when(IO(Unit), U32.is_eq(ecnt, 0),
    u => IO.print("VERIFIED: " ++ U32.show(mc) ++ " modules, " ++ U32.show(dc) ++ " declarations, " ++ U32.show(ac) ++ " HQ seal items, 0 errors"),
    u => fail_exit("VERIFY FAILED (" ++ U32.show(ecnt) ++ " errors across " ++ U32.show(mc) ++ " modules):\n" ++ Ver.format_verify_errors(errs)))

def run_verify_mods_io(
  ms: List<&2, Ast.Module>,
  +all_ms: List<&2, Ast.Module>,
  +base_sc: Nbe.Scope,
  +uid: U32,
  +fms: List<&2, Ver.FinishedMod>,
  +alg_total: U32,
  +errs_acc: List<&2, Ver.VerifyErr>
) -> IO(Sigma<&2, &2, U32, _ => List<&2, Ver.VerifyErr>>):
  match ms:
    case Nil{}:
      IO.pure(Sigma<&2, &2, U32, _ => List<&2, Ver.VerifyErr>>, (alg_total, errs_acc))
    case Con{Ast.Module{+rel, +imps, +ds}, rest}:
      do IO<Sigma<&2, &2, U32, _ => List<&2, Ver.VerifyErr>>>:
        _ : Unit <- IO.print("  checking " ++ rel ++ " ...")
        +one : Sigma<&2, &2, Ver.FinishedMod, _ => (Sigma<&2, &2, U32, _ => (Sigma<&2, &2, U32, _ => List<&2, Ver.VerifyErr>>)>)> = Ver.verify_single_non_std(Ast.Module{rel, imps, ds}, all_ms, base_sc, uid, fms)
        +merrs : List<&2, Ver.VerifyErr> = Ver.one_errs(one)
        +ec : U32 = U32.from_nat(List.length(&2, Ver.VerifyErr, merrs))
        _ : Unit <- IO.print("    -> " ++ rel ++ ": " ++ U32.show(ec) ++ " errors")
        run_verify_mods_io(
          rest, all_ms, base_sc, Ver.one_uid(one),
          Con{Ver.one_fm(one), fms},
          (alg_total + Ver.one_acount(one) : U32),
          List.append(&2, Ver.VerifyErr, errs_acc, merrs))

def run_verify.stream(+ms: List<&2, Ast.Module>) -> IO(Unit):
  +mcount = U32.from_nat(List.length(&2, Ast.Module, ms))
  +dcount = Ver.count_total_decls(ms, 0)
  do IO<Unit>:
    _ : Unit <- IO.print("  checking stdlib/* ...")
    +std_res : Sigma<&2, &2, Nbe.Scope, _ => List<&2, Ver.VerifyErr>> = Ver.verify_stdlib_items(ms)
    +base_sc : Nbe.Scope = Pr.sig_fst(Nbe.Scope, List<&2, Ver.VerifyErr>, std_res)
    +std_errs : List<&2, Ver.VerifyErr> = Pr.sig_snd(Nbe.Scope, List<&2, Ver.VerifyErr>, std_res)
    _ : Unit <- IO.print("    -> stdlib: " ++ U32.show(U32.from_nat(List.length(&2, Ver.VerifyErr, std_errs))) ++ " errors")
    +has_ftn : Bool = Opt.opt_is_some(Ast.Module, Ver.find_module(ms, "verified_model/FTN.n"))
    +non_std : List<&2, Ast.Module> = Ver.collect_non_std_mods(ms)
    +topo_res : Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, Ver.VerifyErr>> = Ver.topo_non_std(non_std, ms, has_ftn)
    non_std_out : Sigma<&2, &2, U32, _ => List<&2, Ver.VerifyErr>> <- run_verify_mods_io(
      Ver.topo_res_mods(topo_res), ms, base_sc, Ver.scope_uid(base_sc), Nil{}, 0, Nil{})
    run_verify.report(Ver.verify_workspace.report(mcount, dcount, std_errs, Ver.topo_res_errs(topo_res), non_std_out))

def run_verify.done(loaded: Result<&2, &2, String, LoadedBundle>) -> IO(Unit):
  match loaded:
    case Fail{e}:
      fail_exit("VERIFY LOAD FAILED: " ++ e)
    case Done{LoadedBundle{ms, _}}:
      run_verify.stream(ms)

def run_verify_target(+root: String, +target_raw: String) -> IO(Unit):
  do IO<Unit>:
    loaded : Result<&2, &2, String, LoadedBundle> <- load_target_bundle(root, Ident.strip_dot_slash(target_raw))
    run_verify.done(loaded)

def run_verify_file(+file_path: String) -> IO(Unit):
  do IO<Unit>:
    +rf : Sigma<&2, &2, String, _ => String> <- resolve_file_root(file_path)
    run_verify_target(Pr.sig_fst(String, String, rf), Pr.sig_snd(String, String, rf))

def run_verify_stdlib_only.done(loaded: Result<&2, &2, String, LoadedBundle>) -> IO(Unit):
  match loaded:
    case Fail{e}:
      IO.print_err(e)
    case Done{LoadedBundle{ms, _}}:
      std_errs = Pr.sig_snd(Nbe.Scope, List<&2, Ver.VerifyErr>, Ver.verify_stdlib_items(ms))
      IO.print(Ver.format_verify_errors(std_errs))

def run_verify_stdlib_only(+root: String) -> IO(Unit):
  do IO<Unit>:
    loaded : Result<&2, &2, String, LoadedBundle> <- load_std_only(root)
    run_verify_stdlib_only.done(loaded)

def run_verify(+target: String) -> IO(Unit):
  Ctrl.when(IO(Unit), String.ends_with(target, ".n"),
    u => run_verify_file(target),
    u => Ctrl.when(IO(Unit), String.eq(target, "stdlib"),
      x => run_verify_stdlib_only("."),
      x => (
        do IO<Unit>:
          loaded : Result<&2, &2, String, LoadedBundle> <- load_workspace_dir(target)
          run_verify.done(loaded))))

def run_eval.out(v: Eval.Val) -> IO(Unit):
  match v:
    case Eval.VErr{msg}:
      fail_exit("EVAL ERROR: " ++ msg)
    case ok:
      IO.print(Eval.show_val(ok))

def run_eval.expr(pr: Result<&2, &2, String, Ast.Expr>, prog: Eval.Prog) -> IO(Unit):
  match pr:
    case Fail{e}:
      fail_exit("PARSE ERROR: " ++ e)
    case Done{expr}:
      run_eval.out(Eval.eval_expr(500000000n, expr, prog))

def run_eval.done(+expr_str: String, loaded: Result<&2, &2, String, LoadedBundle>) -> IO(Unit):
  match loaded:
    case Fail{e}:
      fail_exit("LOAD ERROR: " ++ e)
    case Done{LoadedBundle{ms, _}}:
      run_eval.expr(Ast.parse_full(Ast.tokenize(expr_str)), build_prog(ms))

def run_eval(+target: String, +expr_str: String) -> IO(Unit):
  do IO<Unit>:
    loaded : Result<&2, &2, String, LoadedBundle> <- load_root_or_file(target)
    run_eval.done(expr_str, loaded)

def run_stage1.written(+out_path: String, +len: U32, wr: Result<&2, &2, String, Unit>) -> IO(Unit):
  match wr:
    case Fail{e}:
      fail_exit("WRITE ERROR: " ++ e)
    case Done{_}:
      IO.print("OK: Stage 1 ARM64 Mach-O binary emitted to " ++ out_path ++ " (" ++ U32.show(len) ++ " bytes)")

def run_stage1.rope(+out_path: String, mrope: Maybe<&2, Rope.ByteRope>) -> IO(Unit):
  match mrope:
    case None{}:
      fail_exit("STAGE1 ERROR: compiler did not return Bytes")
    case Some{+rope}:
      +len = Rope.br_len(rope)
      do IO<Unit>:
        wr : Result<&2, &2, String, Unit> <- write_exec_rope(out_path, rope)
        run_stage1.written(out_path, len, wr)

def run_stage1.res(+out_path: String, v: Eval.Val) -> IO(Unit):
  match v:
    case Eval.VErr{msg}:
      fail_exit("STAGE1 EVAL ERROR: " ++ msg)
    case Eval.VInl{img}:
      run_stage1.rope(out_path, Eval.val_to_rope(img))
    case Eval.VPar{Eval.VBool{True{}}, img}:
      run_stage1.rope(out_path, Eval.val_to_rope(img))
    case other:
      fail_exit("STAGE1 REJECTED: " ++ Eval.show_val(other))

def run_stage1.done(+out_path: String, loaded: Result<&2, &2, String, LoadedBundle>) -> IO(Unit):
  match loaded:
    case Fail{e}:
      fail_exit("LOAD ERROR: " ++ e)
    case Done{LoadedBundle{ms, rfs}}:
      prog = build_prog(ms)
      files_val = raw_files_to_val(rfs)
      res = Eval.run(
        500000000n,
        Eval.FEval{Ast.Atom{"compile_workspace_macho"}, Nil{}},
        [Eval.KMoreApps{[files_val]}],
        prog)
      run_stage1.res(out_path, res)

def run_stage1(+target: String, +out_path: String) -> IO(Unit):
  do IO<Unit>:
    loaded : Result<&2, &2, String, LoadedBundle> <- load_root_or_file(target)
    run_stage1.done(out_path, loaded)

def run_emit.expr(+out_path: String, pr: Result<&2, &2, String, Ast.Expr>, prog: Eval.Prog) -> IO(Unit):
  match pr:
    case Fail{e}:
      fail_exit("PARSE ERROR: " ++ e)
    case Done{expr}:
      run_stage1.res(out_path, Eval.eval_expr(500000000n, expr, prog))

def run_emit.done(+expr_str: String, +out_path: String, loaded: Result<&2, &2, String, LoadedBundle>) -> IO(Unit):
  match loaded:
    case Fail{e}:
      fail_exit("LOAD ERROR: " ++ e)
    case Done{LoadedBundle{ms, _}}:
      run_emit.expr(out_path, Ast.parse_full(Ast.tokenize(expr_str)), build_prog(ms))

def run_emit(+target: String, +expr_str: String, +out_path: String) -> IO(Unit):
  do IO<Unit>:
    loaded : Result<&2, &2, String, LoadedBundle> <- load_root_or_file(target)
    run_emit.done(expr_str, out_path, loaded)

def dispatch_cli(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+arg1, Nil{}}}:
      Ctrl.when(IO(Unit), String.ends_with(arg1, ".n"),
        u => run_verify_file(arg1),
        u => IO.print_err(usage_msg()))
    case Con{_, Con{+cmd, Con{+arg1, Nil{}}}}:
      Ctrl.when(IO(Unit), String.eq(cmd, "check"),
        u => run_check(arg1),
        u => Ctrl.when(IO(Unit), String.eq(cmd, "verify"),
          x => run_verify(arg1),
          x => IO.print_err(usage_msg())))
    case Con{_, Con{+cmd, Con{+root, Con{+arg2, Nil{}}}}}:
      Ctrl.when(IO(Unit), String.eq(cmd, "eval"),
        u => run_eval(root, arg2),
        u => Ctrl.when(IO(Unit), String.eq(cmd, "stage1"),
          x => run_stage1(root, arg2),
          x => Ctrl.when(IO(Unit), String.eq(cmd, "verify"),
            y => Ctrl.when(IO(Unit), String.eq(arg2, "stdlib"),
              z => run_verify_stdlib_only(root),
              z => run_verify_target(root, arg2)),
            y => IO.print_err(usage_msg()))))
    case Con{_, Con{+cmd, Con{+root, Con{+arg2, Con{+arg3, Nil{}}}}}}:
      Ctrl.when(IO(Unit), String.eq(cmd, "emit"),
        u => run_emit(root, arg2, arg3),
        u => IO.print_err(usage_msg()))
    case _:
      IO.print_err(usage_msg())

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch_cli(args)
