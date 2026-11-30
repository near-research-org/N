# N/lang/Host.bend — Pure Bend 2 host bridge using Base's built-in File & Process.run effects
# Zero @unsafe, zero custom foreign C/JS code; passes `bend --check-only` with ALL PROOFS CHECK
# and runs identically in both JS mode (`bend N/lang/main.bend`) and native C binaries (`-o`).
import Base

def if_else(-R: Type, c: Bool, t: Unit -> R, f: Unit -> R) -> R:
  match c:
    case True{}:
      t(Unit{})
    case False{}:
      f(Unit{})

def finish_read(p: File & Result<&1, &1, U32 & String, String>) -> IO(U32 & String):
  (fh, res) = p
  match res:
    case Done{text}:
      do IO<U32 & String>:
        File.close(fh)
        return (0, text)
    case Fail{err}:
      (code, msg) = err
      do IO<U32 & String>:
        File.close(fh)
        return (code, msg)

def read_with_cap(fh: File, cap: U32) -> IO(U32 & String):
  do IO<U32 & String>:
    p : File & Result<&1, &1, U32 & String, String> <- File.read(fh, cap)
    finish_read(p)

def read_after_size(p: File & Result<&1, &1, U32 & String, U32>) -> IO(U32 & String):
  (fh, res) = p
  match res:
    case Done{+sz}:
      read_with_cap(fh, Bool.pick(U32, U32.is_zero(sz), 65536, (sz + 1 : U32)))
    case Fail{_}:
      read_with_cap(fh, 4194304)

def read_after_open(res: Result<&1, &1, U32 & String, File>) -> IO(U32 & String):
  match res:
    case Fail{err}:
      (code, msg) = err
      IO.pure(U32 & String, (code, msg))
    case Done{fh}:
      do IO<U32 & String>:
        p : File & Result<&1, &1, U32 & String, U32> <- File.size(fh)
        read_after_size(p)

# Reads an entire UTF-8 file of arbitrary length.
# Returns (0, contents) on success, or (errno, error_message) on failure.
def Host.read_file(path: String) -> IO(U32 & String):
  do IO<U32 & String>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    read_after_open(res)

def unpack_proc(res: Result<&1, &1, U32 & String, U32 & (String & String)>) -> U32 & String:
  match res:
    case Fail{err}:
      (code, msg) = err
      (127, "failed to launch lean (" ++ U32.show(code) ++ "): " ++ msg ++ "\n")
    case Done{ok}:
      (status, outs) = ok
      (out, err) = outs
      (status, out ++ err)

def run_lean_bin(+bin: String, +lean_src: String, +lean_path: String) -> IO(U32 & String):
  if_else(IO(U32 & String), String.is_empty(lean_path),
    _ => do IO<U32 & String>:
      res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run(bin, ["--stdin"], lean_src, 16777216, 120000)
      return unpack_proc(res),
    _ => do IO<U32 & String>:
      res : Result<&1, &1, U32 & String, U32 & (String & String)> <- Process.run("/usr/bin/env", ["LEAN_PATH=" ++ lean_path, bin, "--stdin"], lean_src, 16777216, 120000)
      return unpack_proc(res))

def try_elan_fallback(first_res: U32 & String, lean_src: String, lean_path: String,
    home_res: Result<&1, &1, U32 & String, String>) -> IO(U32 & String):
  match home_res:
    case Fail{_}:
      IO.pure(U32 & String, first_res)
    case Done{home}:
      run_lean_bin(home ++ "/.elan/bin/lean", lean_src, lean_path)

def check_lean_retry(res: U32 & String, lean_src: String, lean_path: String) -> IO(U32 & String):
  (+code, +out) = res
  if_else(IO(U32 & String), U32.is_eq(code, 127),
    _ => do IO<U32 & String>:
      home_res : Result<&1, &1, U32 & String, String> <- IO.get_env("HOME")
      try_elan_fallback((code, out), lean_src, lean_path, home_res),
    _ => IO.pure(U32 & String, (code, out)))

def run_lean_with_env(env_bin: Result<&1, &1, U32 & String, String>,
    +lean_src: String, +lean_path: String) -> IO(U32 & String):
  match env_bin:
    case Done{+bin}:
      if_else(IO(U32 & String), String.is_empty(bin),
        _ => do IO<U32 & String>:
          res : U32 & String <- run_lean_bin("lean", lean_src, lean_path)
          check_lean_retry(res, lean_src, lean_path),
        _ => run_lean_bin(bin, lean_src, lean_path))
    case Fail{_}:
      do IO<U32 & String>:
        res : U32 & String <- run_lean_bin("lean", lean_src, lean_path)
        check_lean_retry(res, lean_src, lean_path)

# Pipes `lean_src` directly to `lean --stdin` with LEAN_PATH=<lean_path> (no temp files!),
# returning (exit_code, combined_stdout_stderr).
def Host.run_lean(lean_src: String, lean_path: String) -> IO(U32 & String):
  do IO<U32 & String>:
    env_bin : Result<&1, &1, U32 & String, String> <- IO.get_env("N_LEAN_BIN")
    run_lean_with_env(env_bin, lean_src, lean_path)
