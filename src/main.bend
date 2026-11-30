# src/main.bend — CLI entry point for the N v0.1 compiler/verifier (Bend 2 -> Lean 4)
# Pure total Bend 2 (zero @unsafe, zero custom foreign code; `ALL PROOFS CHECK`).
import Base
import ./AST.bend as A
import ./Lexer.bend as L
import ./Parser.bend as P
import ./EmitLean.bend as E
import ./Host.bend as H

def if_else(-R: Type, c: Bool, t: Unit -> R, f: Unit -> R) -> R:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def usage() -> String:
  "N v0.1 — Pure Bend 2 -> Lean 4 theorem & algebra compiler\n"
  ++ "Usage:\n"
  ++ "  bend src/main.bend emit <file.n>     Emit generated Lean 4 source\n"
  ++ "  bend src/main.bend check <file.n>    Verify all laws & run evals via Lean 4\n"
  ++ "  bend src/main.bend run <file.n>      Alias for check\n"
  ++ "Env:\n"
  ++ "  N_LEAN_PATH / LEAN_PATH   Directory containing NCore.olean, Kernel.olean, and Kernel/*.olean\n"
  ++ "  N_LEAN_BIN                Optional path to lean executable\n"

def is_allowed_axiom(+name: String) -> Bool:
  Bool.or(String.eq(name, "propext"),
  Bool.or(String.eq(name, "Classical.choice"),
          String.eq(name, "Quot.sound")))

def drop_until_char(s: String, +ch: Char) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      if_else(String, Char.is_eq(h, ch),
        _ => t,
        _ => drop_until_char(t, ch))

def take_until_char(s: String, +ch: Char) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      if_else(String, Char.is_eq(h, ch),
        _ => SNil{},
        _ => SCon{h, take_until_char(t, ch)})

def all_axioms_clean(xs: List<&2, String>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{h, +t}:
      +trimmed = String.trim(h)
      if_else(Bool, String.is_empty(trimmed),
        _ => all_axioms_clean(t),
        _ => Bool.and(is_allowed_axiom(trimmed), all_axioms_clean(t)))

def line_axioms_clean(+line: String) -> Bool:
  if_else(Bool, String.contains(line, "depends on axioms:"),
    _ => all_axioms_clean(String.split(take_until_char(drop_until_char(line, '['), ']'), ',')),
    _ => True{})

def lines_axioms_clean(lines: List<&2, String>) -> Bool:
  match lines:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(line_axioms_clean(h), lines_axioms_clean(t))

def print_eval_lines(lines: List<&2, String>) -> IO(Unit):
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+h, +t}:
      if_else(IO(Unit), String.starts_with(h, "[eval "),
        _ => do IO<Unit>:
          IO.print(h)
          print_eval_lines(t),
        _ => print_eval_lines(t))

def print_axiom_lines(lines: List<&2, String>) -> IO(Unit):
  match lines:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case Con{+h, +t}:
      if_else(IO(Unit), String.contains(h, "depends on axioms:"),
        _ => do IO<Unit>:
          IO.print_err("  " ++ h)
          print_axiom_lines(t),
        _ => print_axiom_lines(t))

def resolve_lean_path_fallback(r2: Result<&1, &1, U32 & String, String>) -> String:
  match r2:
    case Done{v}:
      v
    case Fail{_}:
      ""

def resolve_lean_path_first(r1: Result<&1, &1, U32 & String, String>) -> IO(String):
  match r1:
    case Done{+v}:
      if_else(IO(String), String.is_empty(v),
        _ => do IO<String>:
          r2 : Result<&1, &1, U32 & String, String> <- IO.get_env("LEAN_PATH")
          return resolve_lean_path_fallback(r2),
        _ => IO.pure(String, v))
    case Fail{_}:
      do IO<String>:
        r2 : Result<&1, &1, U32 & String, String> <- IO.get_env("LEAN_PATH")
        return resolve_lean_path_fallback(r2)

def resolve_lean_path() -> IO(String):
  do IO<String>:
    r1 : Result<&1, &1, U32 & String, String> <- IO.get_env("N_LEAN_PATH")
    resolve_lean_path_first(r1)

def compile_after_parse(pr: P.ProgRes) -> E.EmitRes:
  match pr:
    case P.ProgErr{l, m}:
      E.EErr{l, "parse error: " ++ m}
    case P.ProgOk{stmts}:
      E.emit_program(stmts)

def compile_after_lex(lr: L.LexRes) -> E.EmitRes:
  match lr:
    case L.LErr{l, m}:
      E.EErr{l, "lex error: " ++ m}
    case L.LOk{toks}:
      compile_after_parse(P.parse(toks))

def compile_source(src: String) -> E.EmitRes:
  compile_after_lex(L.lex(src))

def plural(+n: U32, sg: String, pl: String) -> String:
  U32.show(n) ++ " " ++ Bool.pick(String, U32.is_eq(n, 1), sg, pl)

def handle_lean_result(+path: String, +thms: U32, +evals: U32, res: U32 & String) -> IO(Unit):
  (+code, +out) = res
  if_else(IO(Unit), U32.is_zero(code),
    _ => if_else(IO(Unit), Bool.or(String.contains(out, "sorryAx"), Bool.not(lines_axioms_clean(String.lines(out)))),
      _ => do IO<Unit>:
        IO.print_err("✗ FAILED " ++ path ++ " (disallowed axiom or sorryAx detected)")
        print_axiom_lines(String.lines(out))
        IO.exit(1),
      _ => do IO<Unit>:
        print_eval_lines(String.lines(out))
        IO.print("✓ PROVED " ++ path ++ " (" ++ plural(thms, "law", "laws") ++ " verified, " ++ plural(evals, "eval", "evals") ++ ", 0 sorry, 0 custom axioms)")),
    _ => do IO<Unit>:
      IO.print_err("✗ FAILED " ++ path ++ " (Lean exit code " ++ U32.show(code) ++ ")")
      IO.print_err(out)
      if_else(IO(Unit), String.contains(out, "unknown module prefix 'NCore'"),
        _ => IO.print_err("hint: set LEAN_PATH or N_LEAN_PATH to the directory containing NCore.olean, Kernel.olean, and Kernel/*.olean"),
        _ => IO.pure(Unit, Unit{}))
      IO.exit(1))

def run_emit_or_check(+mode: String, +path: String, er: E.EmitRes) -> IO(Unit):
  match er:
    case E.EErr{line, msg}:
      do IO<Unit>:
        IO.print_err(path ++ ":" ++ U32.show(line) ++ ": " ++ msg)
        IO.exit(1)
    case E.EOk{+lean_src, +thms, +evals}:
      if_else(IO(Unit), String.eq(mode, "emit"),
        _ => IO.write(lean_src),
        _ => do IO<Unit>:
          lp : String <- resolve_lean_path()
          res : U32 & String <- H.Host.run_lean(lean_src, lp)
          handle_lean_result(path, thms, evals, res))

def run_after_read(+mode: String, +path: String, rf: U32 & String) -> IO(Unit):
  (+code, +content) = rf
  if_else(IO(Unit), U32.is_zero(code),
    _ => run_emit_or_check(mode, path, compile_source(content)),
    _ => do IO<Unit>:
      IO.print_err("error reading '" ++ path ++ "': " ++ content)
      IO.exit(1))

def dispatch_cmd(+cmd: String, +path: String) -> IO(Unit):
  if_else(IO(Unit), Bool.or(String.eq(cmd, "emit"), Bool.or(String.eq(cmd, "check"), String.eq(cmd, "run"))),
    _ => do IO<Unit>:
      rf : U32 & String <- H.Host.read_file(path)
      run_after_read(cmd, path, rf),
    _ => do IO<Unit>:
      IO.print_err("unknown command: '" ++ cmd ++ "'\n\n" ++ usage())
      IO.exit(2))

def dispatch_rest(rest: List<&1, String>) -> IO(Unit):
  match rest:
    case Nil{}:
      do IO<Unit>:
        IO.print_err(usage())
        IO.exit(2)
    case Con{+cmd, tail1}:
      match tail1:
        case Nil{}:
          if_else(IO(Unit), Bool.or(String.eq(cmd, "--help"), String.eq(cmd, "-h")),
            _ => IO.write(usage()),
            _ => do IO<Unit>:
              IO.print_err("missing input file for '" ++ cmd ++ "'\n\n" ++ usage())
              IO.exit(2))
        case Con{path, tail2}:
          match tail2:
            case Nil{}:
              dispatch_cmd(cmd, path)
            case Con{extra, _}:
              do IO<Unit>:
                IO.print_err("unexpected extra argument: '" ++ extra ++ "'\n\n" ++ usage())
                IO.exit(2)

def dispatch_args(args: List<&1, String>) -> IO(Unit):
  match args:
    case Nil{}:
      do IO<Unit>:
        IO.print_err(usage())
        IO.exit(2)
    case Con{_, rest}:
      dispatch_rest(rest)

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    dispatch_args(args)
