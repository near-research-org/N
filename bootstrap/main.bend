# Stage-0 Bend 2 bootstrap CLI for N (`check`, `eval`, `stage1`).
import Base
import ./stdlib/math/bigint.bend as Big
import ./stdlib/io/files.bend as Fs
import ./stdlib/core/control.bend as Ctrl
import ./stdlib/bytes/rope.bend as Rope
import ./src/parser/ast.bend as Ast
import ./src/runtime/eval.bend as Eval
import ./src/verifier/nbe.bend as Nbe
import ./src/verifier/verify.bend as Ver

type DirItem is Data:
  DirItem{full: String, rel: String}

type RawFile is Data:
  RawFile{rel: String, text: String, bytes: List<&2, U32>}

def read_text_close(pair: File & Result<&1, &1, U32 & String, String>) -> IO(Result<&2, &2, String, String>):
  match pair:
    case (f, Done{txt}):
      do IO<Result<&2, &2, String, String>>:
        _ : Unit <- File.close(f)
        return Done{txt}
    case (f, Fail{(_, msg)}):
      do IO<Result<&2, &2, String, String>>:
        _ : Unit <- File.close(f)
        return Fail{msg}

def read_text_open(
  +path: String, res: Result<&1, &1, U32 & String, File>
) -> IO(Result<&2, &2, String, String>):
  match res:
    case Fail{(_, msg)}:
      IO.pure(Result<&2, &2, String, String>, Fail{path ++ ": " ++ msg})
    case Done{f}:
      do IO<Result<&2, &2, String, String>>:
        pair : File & Result<&1, &1, U32 & String, String> <- File.read(f, 16777216)
        read_text_close(pair)

def read_text(+path: String) -> IO(Result<&2, &2, String, String>):
  do IO<Result<&2, &2, String, String>>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    read_text_open(path, res)

def read_bytes_close(pair: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(Result<&2, &2, String, List<&2, U32>>):
  match pair:
    case (f, Done{bs}):
      do IO<Result<&2, &2, String, List<&2, U32>>>:
        _ : Unit <- File.close(f)
        return Done{bs}
    case (f, Fail{(_, msg)}):
      do IO<Result<&2, &2, String, List<&2, U32>>>:
        _ : Unit <- File.close(f)
        return Fail{msg}

def read_bytes_open(
  +path: String, res: Result<&1, &1, U32 & String, File>
) -> IO(Result<&2, &2, String, List<&2, U32>>):
  match res:
    case Fail{(_, msg)}:
      IO.pure(Result<&2, &2, String, List<&2, U32>>, Fail{path ++ ": " ++ msg})
    case Done{f}:
      do IO<Result<&2, &2, String, List<&2, U32>>>:
        pair : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 16777216)
        read_bytes_close(pair)

def read_raw_bytes(+path: String) -> IO(Result<&2, &2, String, List<&2, U32>>):
  do IO<Result<&2, &2, String, List<&2, U32>>>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    read_bytes_open(path, res)

def write_bytes_close(
  +path: String, pair: File & Result<&1, &1, U32 & String, Unit>
) -> IO(Result<&2, &2, String, Unit>):
  match pair:
    case (f, Done{_}):
      do IO<Result<&2, &2, String, Unit>>:
        _ : Unit <- File.close(f)
        _ : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("/bin/chmod", ["755", path], "", 4096, 5000)
        return Done{Unit{}}
    case (f, Fail{(_, msg)}):
      do IO<Result<&2, &2, String, Unit>>:
        _ : Unit <- File.close(f)
        return Fail{path ++ ": " ++ msg}

def write_bytes_open(
  +path: String, data: List<&2, U32>, res: Result<&1, &1, U32 & String, File>
) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{(_, msg)}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{path ++ ": " ++ msg})
    case Done{f}:
      do IO<Result<&2, &2, String, Unit>>:
        pair : File & Result<&1, &1, U32 & String, Unit> <- File.write_bytes(f, data)
        write_bytes_close(path, pair)

def write_exec_binary(+path: String, data: List<&2, U32>) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "w")
    write_bytes_open(path, data, res)

def join_rel(+prefix: String, +name: String) -> String:
  Ctrl.when(String, String.is_empty(prefix), u => name, u => prefix ++ "/" ++ name)

def skip_dir_entry(+name: String) -> Bool:
  String.starts_with(name, ".") || String.eq(name, "bootstrap") || String.eq(name, "target")

def df_dirs(df: Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>) -> List<&2, DirItem>:
  (d, _) = df
  d

def df_files(df: Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>) -> List<&2, String>:
  (_, f) = df
  f

def classify_entry.stat(
  st: Result<&1, &1, U32 & String, Fs.Info>,
  +cfull: String, +crel: String,
  +acc: Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>
) -> Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>:
  match st:
    case Done{Fs.Info{Fs.Directory{}, _, _}}:
      (Con{DirItem{cfull, crel}, df_dirs(acc)}, df_files(acc))
    case Done{Fs.Info{Fs.Regular{}, _, _}}:
      Ctrl.when(Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>, String.ends_with(crel, ".n"),
        u => (df_dirs(acc), Con{crel, df_files(acc)}),
        u => acc)
    case _:
      acc

def classify_entries(
  entries: List<&2, String>, +dir_full: String, +dir_rel: String,
  +acc: Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>
) -> IO(Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>):
  match entries:
    case Nil{}:
      IO.pure(Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>, acc)
    case Con{+name, +rest}:
      Ctrl.when(IO(Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>), skip_dir_entry(name),
        u => classify_entries(rest, dir_full, dir_rel, acc),
        u => (
          +cfull = Fs.path.join(dir_full, name)
          +crel = join_rel(dir_rel, name)
          do IO<Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>>>:
            st : Result<&1, &1, U32 & String, Fs.Info> <- Fs.stat(cfull)
            classify_entries(rest, dir_full, dir_rel, classify_entry.stat(st, cfull, crel, acc))))

def listed_entries(lr: Result<&1, &1, U32 & String, List<&2, String>>) -> List<&2, String>:
  match lr:
    case Fail{_}:
      Nil{}
    case Done{es}:
      es

def discover_n_files(
  fuel: Nat, todo: List<&2, DirItem>, files: List<&2, String>
) -> IO(List<&2, String>):
  match fuel todo:
    case 0n _:
      IO.pure(List<&2, String>, List.sort(~String, ~String.is_le, files))
    case _ Nil{}:
      IO.pure(List<&2, String>, List.sort(~String, ~String.is_le, files))
    case 1n+p Con{DirItem{+full, +rel}, rest}:
      do IO<List<&2, String>>:
        lr : Result<&1, &1, U32 & String, List<&2, String>> <- Fs.list_dir(full)
        +df : Sigma<&2, &2, List<&2, DirItem>, _ => List<&2, String>> <- classify_entries(listed_entries(lr), full, rel, (rest, files))
        discover_n_files(p, df_dirs(df), df_files(df))

def check_loaded_parsed(
  rel: String, txt: String, bs: List<&2, U32>,
  pr: Result<&2, &2, String, Ast.Module>
) -> Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>:
  match pr:
    case Fail{e}:
      Fail{e}
    case Done{m}:
      Done{(m, RawFile{rel, txt, bs})}

def check_loaded_one(
  +rel: String,
  tr: Result<&2, &2, String, String>,
  br: Result<&2, &2, String, List<&2, U32>>
) -> Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>:
  match tr br:
    case Fail{e} _:
      Fail{e}
    case _ Fail{e}:
      Fail{e}
    case Done{+txt} Done{bs}:
      check_loaded_parsed(rel, txt, bs, Ast.parse_module(rel, txt))

def pair_mod(p: Sigma<&2, &2, Ast.Module, _ => RawFile>) -> Ast.Module:
  (m, _) = p
  m

def pair_raw(p: Sigma<&2, &2, Ast.Module, _ => RawFile>) -> RawFile:
  (_, r) = p
  r

def res_get_ok(r: Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>) -> Sigma<&2, &2, Ast.Module, _ => RawFile>:
  match r:
    case Done{v}:
      v
    case Fail{_}:
      (Ast.Module{"", Nil{}, Nil{}}, RawFile{"", "", Nil{}})

def res_get_err(r: Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>>) -> String:
  match r:
    case Done{_}:
      "load error"
    case Fail{e}:
      e

def load_all_modules(
  +root: String, rels: List<&2, String>,
  +mods_acc: List<&2, Ast.Module>, +raw_acc: List<&2, RawFile>
) -> IO(Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>):
  match rels:
    case Nil{}:
      IO.pure(
        Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>,
        Done{(List.reverse(&2, Ast.Module, mods_acc), List.reverse(&2, RawFile, raw_acc))})
    case Con{+rel, +rest}:
      +full = Fs.path.join(root, rel)
      do IO<Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>>:
        tr : Result<&2, &2, String, String> <- read_text(full)
        br : Result<&2, &2, String, List<&2, U32>> <- read_raw_bytes(full)
        +one : Result<&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>> = check_loaded_one(rel, tr, br)
        Ctrl.when(IO(Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>),
          Result.is_done(&2, &2, String, Sigma<&2, &2, Ast.Module, _ => RawFile>, one),
          u => (
            +mr = res_get_ok(one)
            load_all_modules(root, rest, Con{pair_mod(mr), mods_acc}, Con{pair_raw(mr), raw_acc})),
          u => IO.pure(
            Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>,
            Fail{res_get_err(one)}))

def count_decls(ms: List<&2, Ast.Module>, +acc: U32) -> U32:
  match ms:
    case Nil{}:
      acc
    case Con{Ast.Module{_, _, ds}, rest}:
      count_decls(rest, (acc + U32.from_nat(List.length(&2, Ast.Decl, ds)) : U32))

def build_prog.mods(ms: List<&2, Ast.Module>, prog: Eval.Prog) -> Eval.Prog:
  match ms:
    case Nil{}:
      prog
    case Con{Ast.Module{_, _, ds}, rest}:
      build_prog.mods(rest, Eval.register_decls(ds, prog))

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
  +std_ms = List.filter(~Ast.Module, ~is_stdlib_mod, ms)
  +ftn_ms = List.filter(~Ast.Module, ~is_ftn_mod, ms)
  +oth_ms = List.filter(~Ast.Module, ~is_other_mod, ms)
  p0 = {Eval.Prog{Map.new(&2, Eval.GDef), Map.new(&2, Bool)} : Eval.Prog}
  p1 = build_prog.mods(std_ms, p0)
  p2 = build_prog.mods(ftn_ms, p1)
  Eval.finalize_prog(build_prog.mods(oth_ms, p2))

def string_to_ascii_bytes(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{Chr{c}, rest}:
      Con{(c .&. 255 : U32), string_to_ascii_bytes(rest)}

def raw_files_to_val(rfs: List<&2, RawFile>) -> Eval.Val:
  match rfs:
    case Nil{}:
      Eval.VInl{Eval.VTop{}}
    case Con{RawFile{rel, _, bs}, rest}:
      pair = {Eval.VPar{Eval.VBytes{Rope.br_from_list(string_to_ascii_bytes(rel))}, Eval.VBytes{Rope.br_from_list(bs)}} : Eval.Val}
      Eval.VInr{Eval.VPar{pair, raw_files_to_val(rest)}}

def run_check.done(
  loaded: Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>
) -> IO(Unit):
  match loaded:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("CHECK FAILED: " ++ e)
        IO.exit(1)
    case Done{(+ms, _)}:
      +mcount = U32.from_nat(List.length(&2, Ast.Module, ms))
      +dcount = count_decls(ms, 0)
      IO.print("OK: parsed " ++ U32.show(mcount) ++ " modules (" ++ U32.show(dcount) ++ " declarations)")

def run_check(+root: String) -> IO(Unit):
  do IO<Unit>:
    rels : List<&2, String> <- discover_n_files(4096n, [DirItem{root, ""}], Nil{})
    loaded : Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>> <- load_all_modules(root, rels, Nil{}, Nil{})
    run_check.done(loaded)

def run_verify.report(rep: Ver.VerifyReport) -> IO(Unit):
  Ver.VerifyReport{+mc, +dc, +ac, +errs} = rep
  +ecnt = U32.from_nat(List.length(&2, Ver.VerifyErr, errs))
  Ctrl.when(IO(Unit), U32.is_eq(ecnt, 0),
    u => IO.print("VERIFIED: " ++ U32.show(mc) ++ " modules, " ++ U32.show(dc) ++ " declarations, " ++ U32.show(ac) ++ " HQ seal items, 0 errors"),
    u => (
      do IO<Unit>:
        _ : Unit <- IO.print_err("VERIFY FAILED (" ++ U32.show(ecnt) ++ " errors across " ++ U32.show(mc) ++ " modules):\n" ++ Ver.format_verify_errors(errs))
        IO.exit(1)))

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

def std_res_sc(r: Sigma<&2, &2, Nbe.Scope, _ => List<&2, Ver.VerifyErr>>) -> Nbe.Scope:
  (sc, _) = r
  sc

def std_res_errs(r: Sigma<&2, &2, Nbe.Scope, _ => List<&2, Ver.VerifyErr>>) -> List<&2, Ver.VerifyErr>:
  (_, es) = r
  es

def run_verify.stream(+ms: List<&2, Ast.Module>) -> IO(Unit):
  +mcount = U32.from_nat(List.length(&2, Ast.Module, ms))
  +dcount = Ver.count_total_decls(ms, 0)
  +std_items = Ver.collect_std_items(ms)
  all_std_names = Ver.collect_std_names(std_items)
  std_rounds = Nat.add(List.length(&2, Ver.StdItem, std_items), 2n)
  do IO<Unit>:
    _ : Unit <- IO.print("  checking stdlib/* ...")
    +std_res : Sigma<&2, &2, Nbe.Scope, _ => List<&2, Ver.VerifyErr>> = Ver.check_std_rounds(std_rounds, std_items, all_std_names, Ver.empty_prim_scope(), Nil{})
    +base_sc : Nbe.Scope = std_res_sc(std_res)
    +std_errs : List<&2, Ver.VerifyErr> = List.reverse(&2, Ver.VerifyErr, std_res_errs(std_res))
    _ : Unit <- IO.print("    -> stdlib: " ++ U32.show(U32.from_nat(List.length(&2, Ver.VerifyErr, std_errs))) ++ " errors")
    +has_ftn : Bool = Maybe.is_some(&2, Ast.Module, Ver.find_module(ms, "verified_model/FTN.n"))
    +non_std : List<&2, Ast.Module> = Ver.collect_non_std_mods(ms, has_ftn)
    +topo_res : Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, Ver.VerifyErr>> = Ver.topo_non_std(non_std, ms, has_ftn)
    non_std_out : Sigma<&2, &2, U32, _ => List<&2, Ver.VerifyErr>> <- run_verify_mods_io(Ver.topo_res_mods(topo_res), ms, base_sc, Ver.scope_uid(base_sc), Nil{}, 0, Nil{})
    run_verify.report(Ver.verify_workspace.report(mcount, dcount, std_errs, Ver.topo_res_errs(topo_res), non_std_out))

def run_verify.done(
  loaded: Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>
) -> IO(Unit):
  match loaded:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("VERIFY LOAD FAILED: " ++ e)
        IO.exit(1)
    case Done{(ms, _)}:
      run_verify.stream(ms)

def run_verify(+root: String) -> IO(Unit):
  do IO<Unit>:
    rels : List<&2, String> <- discover_n_files(4096n, [DirItem{root, ""}], Nil{})
    loaded : Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>> <- load_all_modules(root, rels, Nil{}, Nil{})
    run_verify.done(loaded)

def run_verify_stdlib_only.done(
  loaded: Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>
) -> IO(Unit):
  match loaded:
    case Fail{e}:
      IO.print_err(e)
    case Done{(+ms, _)}:
      +std_items = Ver.collect_std_items(ms)
      all_std_names = Ver.collect_std_names(std_items)
      std_rounds = Nat.add(List.length(&2, Ver.StdItem, std_items), 2n)
      std_res = Ver.check_std_rounds(std_rounds, std_items, all_std_names, Ver.empty_prim_scope(), Nil{})
      std_errs = List.reverse(&2, Ver.VerifyErr, std_res_errs(std_res))
      IO.print(Ver.format_verify_errors(std_errs))

def run_verify_stdlib_only(+root: String) -> IO(Unit):
  do IO<Unit>:
    rels : List<&2, String> <- discover_n_files(4096n, [DirItem{root, ""}], Nil{})
    loaded : Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>> <- load_all_modules(root, rels, Nil{}, Nil{})
    run_verify_stdlib_only.done(loaded)

def run_eval.out(v: Eval.Val) -> IO(Unit):
  match v:
    case Eval.VErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("EVAL ERROR: " ++ msg)
        IO.exit(1)
    case ok:
      IO.print(Eval.show_val(ok))

def run_eval.expr(
  pr: Result<&2, &2, String, Ast.Expr>, prog: Eval.Prog
) -> IO(Unit):
  match pr:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("PARSE ERROR: " ++ e)
        IO.exit(1)
    case Done{expr}:
      v = Eval.eval_expr(500000000n, expr, prog)
      run_eval.out(v)

def run_eval.done(
  +expr_str: String,
  loaded: Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>
) -> IO(Unit):
  match loaded:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("LOAD ERROR: " ++ e)
        IO.exit(1)
    case Done{(ms, _)}:
      prog = build_prog(ms)
      run_eval.expr(Ast.parse_full(Ast.tokenize(expr_str)), prog)

def run_eval(+root: String, +expr_str: String) -> IO(Unit):
  do IO<Unit>:
    rels : List<&2, String> <- discover_n_files(4096n, [DirItem{root, ""}], Nil{})
    loaded : Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>> <- load_all_modules(root, rels, Nil{}, Nil{})
    run_eval.done(expr_str, loaded)

def run_stage1.written(+out_path: String, +len: U32, wr: Result<&2, &2, String, Unit>) -> IO(Unit):
  match wr:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("WRITE ERROR: " ++ e)
        IO.exit(1)
    case Done{_}:
      IO.print("OK: Stage 1 ARM64 Mach-O binary emitted to " ++ out_path ++ " (" ++ U32.show(len) ++ " bytes)")

def run_stage1.bytes(+out_path: String, mbs: Maybe<&2, List<&2, U32>>) -> IO(Unit):
  match mbs:
    case None{}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("STAGE1 ERROR: compiler did not return Bytes")
        IO.exit(1)
    case Some{+bs}:
      +len = U32.from_nat(List.length(&2, U32, bs))
      do IO<Unit>:
        wr : Result<&2, &2, String, Unit> <- write_exec_binary(out_path, bs)
        run_stage1.written(out_path, len, wr)

def run_stage1.res(+out_path: String, v: Eval.Val) -> IO(Unit):
  match v:
    case Eval.VErr{msg}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("STAGE1 EVAL ERROR: " ++ msg)
        IO.exit(1)
    case Eval.VInl{img}:
      run_stage1.bytes(out_path, Eval.val_to_bytes(img))
    case Eval.VPar{Eval.VBool{True{}}, img}:
      run_stage1.bytes(out_path, Eval.val_to_bytes(img))
    case other:
      do IO<Unit>:
        _ : Unit <- IO.print_err("STAGE1 REJECTED: " ++ Eval.show_val(other))
        IO.exit(1)

def run_stage1.done(
  +out_path: String,
  loaded: Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>
) -> IO(Unit):
  match loaded:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("LOAD ERROR: " ++ e)
        IO.exit(1)
    case Done{(+ms, rfs)}:
      prog = build_prog(ms)
      files_val = raw_files_to_val(rfs)
      res = Eval.run(
        500000000n,
        Eval.FEval{Ast.Atom{"compile_workspace_macho"}, Nil{}},
        [Eval.KMoreApps{[files_val]}],
        prog)
      run_stage1.res(out_path, res)

def run_stage1(+root: String, +out_path: String) -> IO(Unit):
  do IO<Unit>:
    rels : List<&2, String> <- discover_n_files(4096n, [DirItem{root, ""}], Nil{})
    loaded : Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>> <- load_all_modules(root, rels, Nil{}, Nil{})
    run_stage1.done(out_path, loaded)

def run_emit.expr(
  +out_path: String, pr: Result<&2, &2, String, Ast.Expr>, prog: Eval.Prog
) -> IO(Unit):
  match pr:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("PARSE ERROR: " ++ e)
        IO.exit(1)
    case Done{expr}:
      run_stage1.res(out_path, Eval.eval_expr(500000000n, expr, prog))

def run_emit.done(
  +expr_str: String, +out_path: String,
  loaded: Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>>
) -> IO(Unit):
  match loaded:
    case Fail{e}:
      do IO<Unit>:
        _ : Unit <- IO.print_err("LOAD ERROR: " ++ e)
        IO.exit(1)
    case Done{(ms, _)}:
      prog = build_prog(ms)
      run_emit.expr(out_path, Ast.parse_full(Ast.tokenize(expr_str)), prog)

def run_emit(+root: String, +expr_str: String, +out_path: String) -> IO(Unit):
  do IO<Unit>:
    rels : List<&2, String> <- discover_n_files(4096n, [DirItem{root, ""}], Nil{})
    loaded : Result<&2, &2, String, Sigma<&2, &2, List<&2, Ast.Module>, _ => List<&2, RawFile>>> <- load_all_modules(root, rels, Nil{}, Nil{})
    run_emit.done(expr_str, out_path, loaded)

def dispatch_cli(args: List<String>) -> IO(Unit):
  match args:
    case Con{_, Con{+cmd, Con{+root, Nil{}}}}:
      Ctrl.when(IO(Unit), String.eq(cmd, "check"),
        u => run_check(root),
        u => Ctrl.when(IO(Unit), String.eq(cmd, "verify"),
          x => run_verify(root),
          x => IO.print_err("usage: n_stage0 <check root | verify root | eval root expr | emit root expr out | stage1 root out>")))
    case Con{_, Con{+cmd, Con{+root, Con{+arg2, Nil{}}}}}:
      Ctrl.when(IO(Unit), String.eq(cmd, "eval"),
        u => run_eval(root, arg2),
        u => Ctrl.when(IO(Unit), String.eq(cmd, "stage1"),
          x => run_stage1(root, arg2),
          x => Ctrl.when(IO(Unit), String.eq(cmd, "verify") && String.eq(arg2, "stdlib"),
            y => run_verify_stdlib_only(root),
            y => IO.print_err("usage: n_stage0 <check root | verify root | eval root expr | emit root expr out | stage1 root out>"))))
    case Con{_, Con{+cmd, Con{+root, Con{+arg2, Con{+arg3, Nil{}}}}}}:
      Ctrl.when(IO(Unit), String.eq(cmd, "emit"),
        u => run_emit(root, arg2, arg3),
        u => IO.print_err("usage: n_stage0 <check root | verify root | eval root expr | emit root expr out | stage1 root out>"))
    case _:
      IO.print_err("usage: n_stage0 <check root | verify root | eval root expr | emit root expr out | stage1 root out>")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch_cli(args)
