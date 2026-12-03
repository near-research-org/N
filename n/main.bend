import Base
import ./ast.bend as Ast
import ./parser.bend as Parser
import ./vacuity.bend as Vacuity
import ./env.bend as Env
import ./emit.bend as Emit

# ============================================================================
# Theory of N — Native `.n` Compiler & Proof Engine CLI (`n/main.bend`)
#
# 100% pure Bend 2, ZERO `@unsafe`, ZERO `?TODO`, mandatory termination.
# Compiles to native binary `./n/n` via:
#   ~/.bend/bin/bend n/main.bend -o n/n
#
# Commands:
#   n check <file.n>   Parse, anti-vacuity check, synthesize zero-axiom Bend 2
#                      proofs into `.n-build/<mod>.bend`, and verify with Bend 2
#   n emit <file.n>    Parse, anti-vacuity check, synthesize and write `.bend`
#   n version          Print version banner
#   n --help           Print usage
# ============================================================================

# ----------------------------------------------------------------------------
# 0. Control Flow, String & Path Helpers
# ----------------------------------------------------------------------------

def if_b(-R: Type, b: Bool, t: Unit -> R, e: Unit -> R) -> R:
  match b:
    case True{}: t(Unit{})
    case False{}: e(Unit{})

def on_result(-E: Data, -A: Data, -R: Type, r: Result<&2, &2, E, A>, on_done: @+x: A -> R, on_fail: @+e: E -> R) -> R:
  match r:
    case Done{+x}: on_done(x)
    case Fail{+e}: on_fail(e)

def str_in_list(+s: String, xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}: False{}
    case Con{h, t}:
      if_b(Bool, String.eq(s, h), _ => True{}, _ => str_in_list(s, t))

def strip_dot_slash(+s: String) -> String:
  if_b(String, String.starts_with(s, "./"),
    _ => String.drop(s, 2n),
    _ => s)

def basename_of.go(s: String, +cur: String) -> String:
  match s:
    case SNil{}: String.reverse(cur)
    case SCon{+c, +rest}:
      if_b(String, Char.is_eq(c, '/'),
        _ => basename_of.go(rest, SNil{}),
        _ => basename_of.go(rest, SCon{c, cur}))

def basename_of(s: String) -> String:
  basename_of.go(s, SNil{})

def drop_after_last_slash.rev(rev: String) -> String:
  match rev:
    case SNil{}: "."
    case SCon{+c, +rest}:
      if_b(String, Char.is_eq(c, '/'),
        _ =>
          +out = String.reverse(rest)
          if_b(String, String.is_empty(out), _ => ".", _ => out),
        _ => drop_after_last_slash.rev(rest))

def parent_dir(+path: String) -> String:
  drop_after_last_slash.rev(String.reverse(path))

def path_to_mod_name(+path: String) -> String:
  +trimmed = String.trim(path)
  if_b(String, String.starts_with(trimmed, "/"),
    _ => Env.normalize_module_name(basename_of(trimmed)),
    _ => Env.normalize_module_name(strip_dot_slash(trimmed)))

def first_nonempty_line(lines: List<&2, String>) -> String:
  match lines:
    case Nil{}: "All terms check."
    case Con{+l, rest}:
      +tl = String.trim(l)
      if_b(String, String.is_empty(tl),
        _ => first_nonempty_line(rest),
        _ => tl)

# ----------------------------------------------------------------------------
# 1. File, Directory & Subprocess IO Wrappers
# ----------------------------------------------------------------------------

def err_pair_msg(err: U32 & String) -> String:
  (code, msg) = err
  msg ++ " (code " ++ U32.show(code) ++ ")"

def close_and_return_read(pair: File & Result<&1, &1, U32 & String, String>) -> IO(Result<&2, &2, String, String>):
  (f, res) = pair
  match res:
    case Done{txt}:
      IO.bind(Unit, Result<&2, &2, String, String>, File.close(f), _ => IO.pure(Result<&2, &2, String, String>, Done{txt}))
    case Fail{err}:
      IO.bind(Unit, Result<&2, &2, String, String>, File.close(f), _ => IO.pure(Result<&2, &2, String, String>, Fail{err_pair_msg(err)}))

def on_open_read(res: Result<&1, &1, U32 & String, File>) -> IO(Result<&2, &2, String, String>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, String>, Fail{err_pair_msg(err)})
    case Done{f}:
      IO.bind(File & Result<&1, &1, U32 & String, String>, Result<&2, &2, String, String>,
        File.read(f, 2097152),
        close_and_return_read)

def read_file_all(+path: String) -> IO(Result<&2, &2, String, String>):
  IO.bind(Result<&1, &1, U32 & String, File>, Result<&2, &2, String, String>,
    File.open(path, "r"),
    on_open_read)

def close_and_return_write(pair: File & Result<&1, &1, U32 & String, Unit>) -> IO(Result<&2, &2, String, Unit>):
  (f, res) = pair
  match res:
    case Done{_}:
      IO.bind(Unit, Result<&2, &2, String, Unit>, File.close(f), _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}}))
    case Fail{err}:
      IO.bind(Unit, Result<&2, &2, String, Unit>, File.close(f), _ => IO.pure(Result<&2, &2, String, Unit>, Fail{err_pair_msg(err)}))

def on_open_write(+content: String, res: Result<&1, &1, U32 & String, File>) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{err_pair_msg(err)})
    case Done{f}:
      IO.bind(File & Result<&1, &1, U32 & String, Unit>, Result<&2, &2, String, Unit>,
        File.write(f, content),
        close_and_return_write)

def write_file_all(+path: String, +content: String) -> IO(Result<&2, &2, String, Unit>):
  IO.bind(Result<&1, &1, U32 & String, File>, Result<&2, &2, String, Unit>,
    File.open(path, "w"),
    r => on_open_write(content, r))

def handle_mkdir_out(+dir: String, +code: U32, +err_s: String) -> IO(Result<&2, &2, String, Unit>):
  if_b(IO(Result<&2, &2, String, Unit>), U32.is_eq(code, 0),
    _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}}),
    _ => IO.pure(Result<&2, &2, String, Unit>, Fail{"mkdir -p " ++ dir ++ " exited " ++ U32.show(code) ++ ": " ++ err_s}))

def on_mkdir_done(+dir: String, res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{"mkdir -p " ++ dir ++ " failed: " ++ err_pair_msg(err)})
    case Done{(code, (_, err_s))}:
      handle_mkdir_out(dir, code, err_s)

def ensure_dir(+dir: String) -> IO(Result<&2, &2, String, Unit>):
  if_b(IO(Result<&2, &2, String, Unit>), Bool.or(String.is_empty(dir), String.eq(dir, ".")),
    _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}}),
    _ => IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Result<&2, &2, String, Unit>,
      Process.run("mkdir", Con{"-p", Con{dir, Nil{}}}, "", 4096, 10000),
      r => on_mkdir_done(dir, r)))

def on_home_env(res: Result<&1, &1, U32 & String, String>) -> IO(String):
  match res:
    case Done{+home}:
      if_b(IO(String), String.is_empty(home),
        _ => IO.pure(String, "bend"),
        _ => IO.pure(String, home ++ "/.bend/bin/bend"))
    case Fail{_}:
      IO.pure(String, "bend")

def on_bend_bin_env(res: Result<&1, &1, U32 & String, String>) -> IO(String):
  match res:
    case Done{+bin}:
      if_b(IO(String), String.is_empty(bin),
        _ => IO.bind(Result<&1, &1, U32 & String, String>, String, IO.get_env("HOME"), on_home_env),
        _ => IO.pure(String, bin))
    case Fail{_}:
      IO.bind(Result<&1, &1, U32 & String, String>, String, IO.get_env("HOME"), on_home_env)

def resolve_bend_bin() -> IO(String):
  IO.bind(Result<&1, &1, U32 & String, String>, String, IO.get_env("BEND_BIN"), on_bend_bin_env)

# ----------------------------------------------------------------------------
# 2. Transitive `.n` Module Loader (Parse + Anti-Vacuity Gate + Topo Sort)
# ----------------------------------------------------------------------------

type LoadedMod is Data:
  LoadedMod{
    name: String,
    src_path: String,
    out_path: String,
    ast: Ast.Module
  }

type LoadState is Data:
  LoadState{
    visited: List<&2, String>,
    ordered: List<&2, LoadedMod>
  }

def LS.visited(st: LoadState) -> List<&2, String>:
  match st:
    case LoadState{v, _}: v

def LS.ordered(st: LoadState) -> List<&2, LoadedMod>:
  match st:
    case LoadState{_, o}: o

type LoadMode is Data:
  LMOne{mod_name: String, src_path: String}
  LMList{imps: List<&2, String>}
  LMAfterOne{rest: List<&2, String>, res: Result<&2, &2, String, LoadState>}
  LMAfterRead{mod_name: String, src_path: String, res: Result<&2, &2, String, String>}
  LMAfterImps{lm: LoadedMod, res: Result<&2, &2, String, LoadState>}

def parse_and_check_vacuity(+src_path: String, +src: String) -> Result<&2, &2, String, Ast.Module>:
  on_result(String, Ast.Module, Result<&2, &2, String, Ast.Module>,
    Parser.parse_module(src),
    +m => on_result(String, Unit, Result<&2, &2, String, Ast.Module>,
      Vacuity.check_module(m),
      +_ => Done{m},
      +verr => Fail{"anti-vacuity check failed in " ++ src_path ++ ": " ++ verr}),
    +perr => Fail{"parse error in " ++ src_path ++ ": " ++ perr})

def load_work(
  +fuel: Nat,
  mode: LoadMode,
  +st: LoadState
) -> IO(Result<&2, &2, String, LoadState>):
  match fuel mode:
    case 0n _:
      IO.pure(Result<&2, &2, String, LoadState>, Fail{"module import graph exceeded depth limit"})
    case 1n+f LMAfterOne{rest, res}:
      on_result(String, LoadState, IO(Result<&2, &2, String, LoadState>), res,
        +st1 => load_work(f, LMList{rest}, st1),
        +e => IO.pure(Result<&2, &2, String, LoadState>, Fail{e}))
    case 1n+f LMAfterImps{+lm, res}:
      on_result(String, LoadState, IO(Result<&2, &2, String, LoadState>), res,
        +st2 =>
          +out = {LoadState{LS.visited(st2), List.append(&2, LoadedMod, LS.ordered(st2), Con{lm, Nil{}})} : LoadState}
          IO.pure(Result<&2, &2, String, LoadState>, Done{out}),
        +e => IO.pure(Result<&2, &2, String, LoadState>, Fail{e}))
    case 1n+f LMAfterRead{+mod_name, +src_path, res}:
      on_result(String, String, IO(Result<&2, &2, String, LoadState>), res,
        +src => on_result(String, Ast.Module, IO(Result<&2, &2, String, LoadState>),
          parse_and_check_vacuity(src_path, src),
          +m =>
            +st1 = {LoadState{Con{mod_name, LS.visited(st)}, LS.ordered(st)} : LoadState}
            +imps = Env.Env.module_imports(m)
            +out_path = Env.module_to_build_path(".", mod_name)
            +lm = {LoadedMod{mod_name, src_path, out_path, m} : LoadedMod}
            IO.bind(Result<&2, &2, String, LoadState>, Result<&2, &2, String, LoadState>,
              load_work(f, LMList{imps}, st1),
              r => load_work(f, LMAfterImps{lm, r}, st1)),
          +e => IO.pure(Result<&2, &2, String, LoadState>, Fail{e})),
        +e => IO.pure(Result<&2, &2, String, LoadState>, Fail{"cannot read " ++ src_path ++ ": " ++ e}))
    case 1n+f LMList{imps}:
      match imps:
        case Nil{}:
          IO.pure(Result<&2, &2, String, LoadState>, Done{st})
        case Con{+imp, +rest}:
          +canon = Env.normalize_module_name(imp)
          if_b(IO(Result<&2, &2, String, LoadState>), Env.is_builtin_kernel_module(canon),
            _ => load_work(f, LMList{rest}, st),
            _ =>
              +imp_src = Env.module_to_rel_source_path(canon)
              IO.bind(Result<&2, &2, String, LoadState>, Result<&2, &2, String, LoadState>,
                load_work(f, LMOne{canon, imp_src}, st),
                r => load_work(f, LMAfterOne{rest, r}, st)))
    case 1n+f LMOne{+mod_name, +src_path}:
      if_b(IO(Result<&2, &2, String, LoadState>), str_in_list(mod_name, LS.visited(st)),
        _ => IO.pure(Result<&2, &2, String, LoadState>, Done{st}),
        _ => IO.bind(Result<&2, &2, String, String>, Result<&2, &2, String, LoadState>,
          read_file_all(src_path),
          r => load_work(f, LMAfterRead{mod_name, src_path, r}, st)))

# ----------------------------------------------------------------------------
# 3. Emit `.n-build/<mod>.bend` & Run Bend 2 `--check-only` Verification
# ----------------------------------------------------------------------------

def print_bend_output(+out_s: String, +err_s: String) -> IO(Unit):
  +t_out = String.trim(out_s)
  +t_err = String.trim(err_s)
  +msg = if_b(String, String.is_empty(t_err),
           _ => t_out,
           _ => if_b(String, String.is_empty(t_out), _ => t_err, _ => t_out ++ "\n" ++ t_err))
  if_b(IO(Unit), String.is_empty(msg),
    _ => IO.pure(Unit, Unit{}),
    _ => IO.print_err(msg))

def handle_bend_out(
  +mod_name: String,
  +out_path: String,
  +code: U32,
  +out_s: String,
  +err_s: String
) -> IO(Result<&2, &2, String, Unit>):
  if_b(IO(Result<&2, &2, String, Unit>), U32.is_eq(code, 0),
    _ =>
      +summary = first_nonempty_line(String.lines(out_s))
      IO.bind(Unit, Result<&2, &2, String, Unit>,
        IO.print("OK   " ++ mod_name ++ " -> " ++ out_path ++ " (" ++ summary ++ ")"),
        _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}})),
    _ =>
      IO.bind(Unit, Result<&2, &2, String, Unit>,
        print_bend_output(out_s, err_s),
        _ => IO.pure(Result<&2, &2, String, Unit>, Fail{"bend --check-only failed for " ++ out_path ++ " (exit " ++ U32.show(code) ++ ")"})))

def handle_bend_result(
  +mod_name: String,
  +out_path: String,
  res: Result<&1, &1, U32 & String, U32 & (String & String)>
) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{err}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{"failed to invoke bend on " ++ out_path ++ ": " ++ err_pair_msg(err)})
    case Done{(code, (out_s, err_s))}:
      handle_bend_out(mod_name, out_path, code, out_s, err_s)

def after_write_file(
  +mod_name: String,
  +out_path: String,
  +do_check: Bool,
  +bend_bin: String,
  res: Result<&2, &2, String, Unit>
) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{e}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{"cannot write " ++ out_path ++ ": " ++ e})
    case Done{_}:
      if_b(IO(Result<&2, &2, String, Unit>), do_check,
        _ => IO.bind(Result<&1, &1, U32 & String, U32 & (String & String)>, Result<&2, &2, String, Unit>,
          Process.run(bend_bin, Con{out_path, Con{"--check-only", Nil{}}}, "", 262144, 180000),
          r => handle_bend_result(mod_name, out_path, r)),
        _ => IO.bind(Unit, Result<&2, &2, String, Unit>,
          IO.print("EMIT " ++ mod_name ++ " -> " ++ out_path),
          _ => IO.pure(Result<&2, &2, String, Unit>, Done{Unit{}})))

def after_ensure_dir(
  +mod_name: String,
  +out_path: String,
  +bend_src: String,
  +do_check: Bool,
  +bend_bin: String,
  res: Result<&2, &2, String, Unit>
) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{e}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{e})
    case Done{_}:
      IO.bind(Result<&2, &2, String, Unit>, Result<&2, &2, String, Unit>,
        write_file_all(out_path, bend_src),
        r => after_write_file(mod_name, out_path, do_check, bend_bin, r))

def emit_and_check_one(
  +env: Env.Env,
  +lm: LoadedMod,
  +do_check: Bool,
  +bend_bin: String
) -> IO(Result<&2, &2, String, Unit>):
  LoadedMod{+mod_name, +src_path, +out_path, +m} = lm
  on_result(String, String, IO(Result<&2, &2, String, Unit>),
    Emit.emit_module(env, mod_name, m),
    +bend_src => IO.bind(Result<&2, &2, String, Unit>, Result<&2, &2, String, Unit>,
      ensure_dir(parent_dir(out_path)),
      r => after_ensure_dir(mod_name, out_path, bend_src, do_check, bend_bin, r)),
    +err => IO.pure(Result<&2, &2, String, Unit>, Fail{"proof/emit error in " ++ src_path ++ ": " ++ err}))

def process_mods(
  mods: List<&2, LoadedMod>,
  +env: Env.Env,
  +do_check: Bool,
  +bend_bin: String
) -> IO(Unit):
  match mods:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+lm, rest}:
      LoadedMod{+mod_name, _, _, +m} = lm
      +env1 = Env.Env.add_module(env, mod_name, m)
      IO.bind(Result<&2, &2, String, Unit>, Unit,
        emit_and_check_one(env, lm, do_check, bend_bin),
        r => on_result(String, Unit, IO(Unit), r,
          +_ => process_mods(rest, env1, do_check, bend_bin),
          +err => IO.die(Unit, 1, err)))

# ----------------------------------------------------------------------------
# 4. CLI Entrypoint (`main`)
# ----------------------------------------------------------------------------

def usage_text() -> String:
  "n — Theory of N Equilibrium Proof Engine & Bend 2 Compiler\n"
  ++ "\n"
  ++ "Usage:\n"
  ++ "  n check <file.n>   Parse, anti-vacuity check, synthesize zero-axiom Bend 2\n"
  ++ "                     proofs (.n-build/<mod>.bend), and verify with Bend 2\n"
  ++ "  n emit <file.n>    Parse, anti-vacuity check, and write .n-build/<mod>.bend\n"
  ++ "  n version          Show compiler version\n"
  ++ "  n --help           Show this help\n"

def after_load_all(
  +do_check: Bool,
  +bend_bin: String,
  res: Result<&2, &2, String, LoadState>
) -> IO(Unit):
  match res:
    case Fail{err}:
      IO.die(Unit, 1, err)
    case Done{+st}:
      process_mods(LS.ordered(st), Env.Env.with_kernel(), do_check, bend_bin)

def run_pipeline(+file_path: String, +do_check: Bool) -> IO(Unit):
  +mod_name = path_to_mod_name(file_path)
  IO.bind(String, Unit,
    resolve_bend_bin(),
    +bend_bin =>
      IO.bind(Result<&2, &2, String, LoadState>, Unit,
        load_work(256n, LMOne{mod_name, file_path}, LoadState{Nil{}, Nil{}}),
        r => after_load_all(do_check, bend_bin, r)))

def dispatch_file_cmd(+cmd: String, rest: List<String>) -> IO(Unit):
  match rest:
    case Con{+file, Nil{}}:
      if_b(IO(Unit), String.eq(cmd, "check"),
        _ => run_pipeline(file, True{}),
        _ => if_b(IO(Unit), String.eq(cmd, "emit"),
          _ => run_pipeline(file, False{}),
          _ => IO.die(Unit, 2, "unknown command '" ++ cmd ++ "'\n\n" ++ usage_text())))
    case _:
      IO.die(Unit, 2, "expected '<file.n>' after '" ++ cmd ++ "'\n\n" ++ usage_text())

def dispatch_args(args: List<String>) -> IO(Unit):
  match args:
    case Nil{}:
      IO.print(usage_text())
    case Con{+cmd, rest}:
      if_b(IO(Unit), Bool.or(String.eq(cmd, "--help"), Bool.or(String.eq(cmd, "-h"), String.eq(cmd, "help"))),
        _ => IO.print(usage_text()),
        _ => if_b(IO(Unit), Bool.or(String.eq(cmd, "version"), Bool.or(String.eq(cmd, "--version"), String.eq(cmd, "-v"))),
          _ => IO.print("n 0.1.0 (Theory of N Equilibrium Compiler / Pure Bend 2)"),
          _ => dispatch_file_cmd(cmd, rest)))

def main() -> IO(Unit):
  IO.bind(List<String>, Unit, IO.args(), dispatch_args)
