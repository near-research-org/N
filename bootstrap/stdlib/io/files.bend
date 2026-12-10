# POSIX paths plus directory and metadata effects. Source: https://github.com/paymog/bend-kit/tree/main/files
import Base
import ../core/control.bend as Ctrl
import ../core/option.bend as Opt
import ../core/pair.bend as Pr
import ../text/ident.bend as Ident
import ../bytes/bytes.bend as Bytes

# The path.* defs are pure and lexical: they never touch the disk.
# The effects are thin OS calls; each failure is (errno, text).
#   import ./files/files.bend as Fs

def path.is_absolute(p: String) -> Bool:
  String.starts_with(p, "/")

def path.join.rel(bare: Bool, a: String, b: String) -> String:
  match bare:
    case True{}:
      a ++ b
    case False{}:
      a ++ "/" ++ b

def path.join.if(abs: Bool, +a: String, b: String) -> String:
  match abs:
    case True{}:
      b
    case False{}:
      path.join.rel(String.is_empty(a) || String.ends_with(a, "/"), a, b)

# b when b is absolute; otherwise b under a.
def path.join(a: String, +b: String) -> String:
  path.join.if(path.is_absolute(b), a, b)

def path.norm.pop.if(up: Bool, h: String, t: List<&2, String>) ->
  List<&2, String>:
  match up:
    case True{}:
      ".." <> (h <> t)
    case False{}:
      t

# A ".." above the root is dropped; above a relative start it is kept.
def path.norm.pop(stack: List<&2, String>, abs: Bool) -> List<&2, String>:
  match stack:
    case Nil{}:
      Bool.pick(List<&2, String>, abs, Nil{}, [".."])
    case Con{+h, t}:
      path.norm.pop.if(String.eq(h, ".."), h, t)

def path.norm.step(
  skip: Bool, up: Bool, s: String, stack: List<&2, String>, abs: Bool
) -> List<&2, String>:
  match skip:
    case True{}:
      stack
    case False{}:
      match up:
        case True{}:
          path.norm.pop(stack, abs)
        case False{}:
          s <> stack

# The kept segments, last first.
def path.norm.go(segs: List<&2, String>, stack: List<&2, String>, +abs: Bool) ->
  List<&2, String>:
  match segs:
    case Nil{}:
      stack
    case Con{+s, t}:
      path.norm.go(t,
        path.norm.step(String.eq(s, "") || String.eq(s, "."), String.eq(s, ".."),
          s, stack, abs),
        abs)

def path.norm.fin(abs: Bool, body: String) -> String:
  match abs:
    case True{}:
      "/" ++ body
    case False{}:
      match body:
        case SNil{}:
          "."
        case SCon{h, t}:
          SCon{h, t}

# Drops empty and "." segments and resolves "..", as POSIX normpath does
# (RFC 3986 §5.2.4 for paths), but always to one leading "/".
def path.normalize(+p: String) -> String:
  +abs = path.is_absolute(p)
  path.norm.fin(abs,
    String.join(List.reverse(&2, String,
      path.norm.go(String.split(p, '/'), Nil{}, abs)), "/"))

def path.parent(p: String) -> String:
  +n = path.normalize(p)
  path.norm.fin(path.is_absolute(n),
    String.join(List.reverse(&2, String,
      List.tail(&2, String, List.reverse(&2, String, String.split(n, '/')))), "/"))

def path.file_name.fin(m: Maybe<&2, String>) -> String:
  +s = Opt.opt_unwrap_or(String, m, "")
  Bool.pick(String, String.eq(s, "."), "", s)

# The last segment of the normalized path; "" for "/" and ".".
def path.file_name(p: String) -> String:
  path.file_name.fin(List.last(&2, String, String.split(path.normalize(p), '/')))

def path.extension.fin(bare: Bool, ext: String) -> String:
  match bare:
    case True{}:
      ""
    case False{}:
      ext

def path.extension.go(rev: List<&2, String>) -> String:
  match rev:
    case Nil{}:
      ""
    case Con{ext, Nil{}}:
      ""
    case Con{ext, Con{prev, rest}}:
      path.extension.fin(String.is_empty(prev) && List.is_empty(&2, String, rest),
        ext)

# The text after the file name's last ".", without the dot. A leading dot
# does not start one: ".bashrc" has none.
def path.extension(p: String) -> String:
  path.extension.go(List.reverse(&2, String, String.split(path.file_name(p), '.')))

def path.join_rel(+prefix: String, +name: String) -> String:
  Ctrl.when(String, String.is_empty(prefix), u => name, u => prefix ++ "/" ++ name)

def path.relative_to(+root: String, +full: String) -> String:
  +r = Ident.strip_dot_slash(root)
  +f = Ident.strip_dot_slash(full)
  Ctrl.when(String, String.eq(r, ".") || String.is_empty(r),
    u => f,
    u => Ident.strip_prefix(f, r ++ "/"))

type FileType is Data:
  Regular{}
  Directory{}
  Other{}

# size and whole Unix seconds are (hi, lo), each with 64 bits.
type Info is Data:
  Info{kind: FileType, size: Sigma<&2, &2, U32, _ => U32>, mtime: Sigma<&2, &2, U32, _ => U32>}

# Entry names, NUL-separated, in the order the OS gives them.
def list_dir.raw(path: String) -> IO(Result<&1, &1, U32 & String, String>):
  import "./effs/files.c"
  import "./effs/files.js"

# (kind, size, mtime); kind 0 is a regular file, 1 a directory, 2 other.
# Symbolic links are followed.
def stat.raw(path: String) ->
  IO(Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)>):
  import "./effs/files.c"
  import "./effs/files.js"

def mkdir(path: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

# Removes a file or an empty directory.
def remove(path: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

def rename(from: String, to: String) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

# Creates a new, empty, private directory under the system temp dir.
def temp_dir() -> IO(Result<&1, &1, U32 & String, String>):
  import "./effs/files.c"
  import "./effs/files.js"

# A successful zero-length read is EOF (or max = 0). Reads at most 1 MiB
# per call; a short read is not necessarily EOF. Errors retain the File.
def read.words(file: File, max: U32) ->
  IO(File & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/files.c"
  import "./effs/files.js"

# The size of an open file as (hi, lo): hi * 2^32 + lo bytes. Errors retain the File.
def size64(file: File) ->
  IO(File & Result<&1, &1, U32 & String, U32 & U32>):
  import "./effs/files.c"
  import "./effs/files.js"

# read.words at byte offset hi * 2^32 + lo. The file position does not move.
def read.words.at(file: File, hi: U32, lo: U32, max: U32) ->
  IO(File & Result<&1, &1, U32 & String, U32 & Array<U32>>):
  import "./effs/files.c"
  import "./effs/files.js"

def read_bytes.wrap(result: Result<&1, &1, U32 & String, U32 & Array<U32>>) ->
  Result<&1, &1, U32 & String, Bytes.Bytes>:
  match result:
    case Fail{err}:
      Fail{err}
    case Done{(len, words)}:
      Done{Bytes.Bytes{len, words}}

def read_bytes.pair(pair: File & Result<&1, &1, U32 & String, U32 & Array<U32>>) ->
  File & Result<&1, &1, U32 & String, Bytes.Bytes>:
  match pair:
    case (handle, result):
      (handle, read_bytes.wrap(result))

# The existing Bytes layout, without an octet List or String.
def read_bytes(file: File, max: U32) ->
  IO(File & Result<&1, &1, U32 & String, Bytes.Bytes>):
  do IO<File & Result<&1, &1, U32 & String, Bytes.Bytes>>:
    pair : File & Result<&1, &1, U32 & String, U32 & Array<U32>> <- read.words(file, max)
    return read_bytes.pair(pair)

# Writes the entire buffer or fails. Errors retain the File; writes before
# an error are not rolled back. A len beyond the word array fails EINVAL.
def write.words(file: File, len: U32, words: Array<U32>) ->
  IO(File & Result<&1, &1, U32 & String, Unit>):
  import "./effs/files.c"
  import "./effs/files.js"

def write_bytes(file: File, data: Bytes.Bytes) ->
  IO(File & Result<&1, &1, U32 & String, Unit>):
  Bytes.Bytes{len, buf} = data
  write.words(file, len, buf)

def list_dir.fin(r: Result<&1, &1, U32 & String, String>) ->
  Result<&1, &1, U32 & String, List<&2, String>>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{s}:
      Done{List.sort(~String, ~String.is_le,
        List.filter(~String, ~(n => Bool.not(String.is_empty(n))),
          String.split(s, Chr{0})))}

# Entry names, without "." and "..", sorted.
def list_dir(path: String) ->
  IO(Result<&1, &1, U32 & String, List<&2, String>>):
  do IO<Result<&1, &1, U32 & String, List<&2, String>>>:
    r : Result<&1, &1, U32 & String, String> <- list_dir.raw(path)
    return list_dir.fin(r)

def stat.kind(+k: U32) -> FileType:
  Bool.pick(FileType, U32.is_eq(k, 0), Regular{},
    Bool.pick(FileType, U32.is_eq(k, 1), Directory{}, Other{}))

def stat.fin(r: Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)>) ->
  Result<&1, &1, U32 & String, Info>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{(k, (size_hi, size_lo), (mtime_hi, mtime_lo))}:
      Done{Info{stat.kind(k), (size_hi, size_lo), (mtime_hi, mtime_lo)}}

def stat(path: String) -> IO(Result<&1, &1, U32 & String, Info>):
  do IO<Result<&1, &1, U32 & String, Info>>:
    r : Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)> <- stat.raw(path)
    return stat.fin(r)

def exists(path: String) -> IO(Bool):
  do IO<Bool>:
    r : Result<&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32)> <- stat.raw(path)
    return Result.is_done(&1, &1, U32 & String, U32 & (U32 & U32) & (U32 & U32), r)

def info_is_dir(r: Result<&1, &1, U32 & String, Info>) -> Bool:
  match r:
    case Done{Info{Directory{}, _, _}}:
      True{}
    case _:
      False{}

def info_is_regular(r: Result<&1, &1, U32 & String, Info>) -> Bool:
  match r:
    case Done{Info{Regular{}, _, _}}:
      True{}
    case _:
      False{}

def is_dir(path: String) -> IO(Bool):
  do IO<Bool>:
    st : Result<&1, &1, U32 & String, Info> <- stat(path)
    return info_is_dir(st)

def is_regular(path: String) -> IO(Bool):
  do IO<Bool>:
    st : Result<&1, &1, U32 & String, Info> <- stat(path)
    return info_is_regular(st)

# ---- Whole-File Packed Bytes Read & Write ----
def read_file.eof(
  eof: Bool, f: File, acc: Bytes.Bytes, chunk: Bytes.Bytes,
  cont: File -> Bytes.Bytes -> IO(Result<&2, &1, String, Bytes.Bytes>)
) -> IO(Result<&2, &1, String, Bytes.Bytes>):
  match eof chunk:
    case True{} Bytes.Bytes{_, _}:
      do IO<Result<&2, &1, String, Bytes.Bytes>>:
        _ : Unit <- File.close(f)
        return Done{acc}
    case False{} chunk2:
      cont(f, Bytes.append(acc, chunk2))

def read_file.chunk(
  +path: String,
  pair: File & Result<&1, &1, U32 & String, Bytes.Bytes>,
  acc: Bytes.Bytes,
  cont: File -> Bytes.Bytes -> IO(Result<&2, &1, String, Bytes.Bytes>)
) -> IO(Result<&2, &1, String, Bytes.Bytes>):
  match pair acc:
    case (f, Fail{(_, msg)}) Bytes.Bytes{_, _}:
      do IO<Result<&2, &1, String, Bytes.Bytes>>:
        _ : Unit <- File.close(f)
        return Fail{path ++ ": " ++ msg}
    case (f, Done{Bytes.Bytes{+clen, cbuf}}) acc2:
      read_file.eof(U32.is_eq(clen, 0), f, acc2, Bytes.Bytes{clen, cbuf}, cont)

def read_file.loop(
  fuel: Nat, +path: String, f: File, acc: Bytes.Bytes
) -> IO(Result<&2, &1, String, Bytes.Bytes>):
  match fuel:
    case 0n:
      do IO<Result<&2, &1, String, Bytes.Bytes>>:
        _ : Unit <- File.close(f)
        return Done{acc}
    case 1n+p:
      do IO<Result<&2, &1, String, Bytes.Bytes>>:
        pair : File & Result<&1, &1, U32 & String, Bytes.Bytes> <- read_bytes(f, 1048576)
        read_file.chunk(path, pair, acc, f2 => acc2 => read_file.loop(p, path, f2, acc2))

def read_file.open(
  +path: String, res: Result<&1, &1, U32 & String, File>
) -> IO(Result<&2, &1, String, Bytes.Bytes>):
  match res:
    case Fail{(_, msg)}:
      IO.pure(Result<&2, &1, String, Bytes.Bytes>, Fail{path ++ ": " ++ msg})
    case Done{f}:
      read_file.loop(4096n, path, f, Bytes.new(0))

def read_file(+path: String) -> IO(Result<&2, &1, String, Bytes.Bytes>):
  do IO<Result<&2, &1, String, Bytes.Bytes>>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    read_file.open(path, res)

def write_file.close(
  +path: String, pair: File & Result<&1, &1, U32 & String, Unit>
) -> IO(Result<&2, &2, String, Unit>):
  match pair:
    case (f, Done{_}):
      do IO<Result<&2, &2, String, Unit>>:
        _ : Unit <- File.close(f)
        return Done{Unit{}}
    case (f, Fail{(_, msg)}):
      do IO<Result<&2, &2, String, Unit>>:
        _ : Unit <- File.close(f)
        return Fail{path ++ ": " ++ msg}

def write_file.open(
  +path: String, data: Bytes.Bytes, res: Result<&1, &1, U32 & String, File>
) -> IO(Result<&2, &2, String, Unit>):
  match res:
    case Fail{(_, msg)}:
      IO.pure(Result<&2, &2, String, Unit>, Fail{path ++ ": " ++ msg})
    case Done{f}:
      do IO<Result<&2, &2, String, Unit>>:
        pair : File & Result<&1, &1, U32 & String, Unit> <- write_bytes(f, data)
        write_file.close(path, pair)

def write_file(+path: String, data: Bytes.Bytes) -> IO(Result<&2, &2, String, Unit>):
  do IO<Result<&2, &2, String, Unit>>:
    res : Result<&1, &1, U32 & String, File> <- File.open(path, "w")
    write_file.open(path, data, res)

# ---- Recursive Directory Walk & Ancestor Discovery ----
type WalkDir is Data:
  WalkDir{full: String, rel: String}

def walk_files.stat(
  ~keep_dir: String -> Bool, ~keep_file: String -> Bool,
  st: Result<&1, &1, U32 & String, Info>,
  +name: String, +cfull: String, +crel: String,
  +acc: Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>
) -> Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>:
  match st:
    case Done{Info{Directory{}, _, _}}:
      +dirs = Pr.sig_fst(List<&2, WalkDir>, List<&2, String>, acc)
      +files = Pr.sig_snd(List<&2, WalkDir>, List<&2, String>, acc)
      Bool.pick(Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>, keep_dir(name),
        (Con{WalkDir{cfull, crel}, dirs}, files), acc)
    case Done{Info{Regular{}, _, _}}:
      +dirs = Pr.sig_fst(List<&2, WalkDir>, List<&2, String>, acc)
      +files = Pr.sig_snd(List<&2, WalkDir>, List<&2, String>, acc)
      Bool.pick(Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>, keep_file(crel),
        (dirs, Con{crel, files}), acc)
    case _:
      acc

def walk_files.entries(
  ~keep_dir: String -> Bool, ~keep_file: String -> Bool,
  entries: List<&2, String>, +dir_full: String, +dir_rel: String,
  +acc: Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>
) -> IO(Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>):
  match entries:
    case Nil{}:
      IO.pure(Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>, acc)
    case Con{+name, +rest}:
      Ctrl.when(IO(Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>),
        String.eq(name, ".") || String.eq(name, ".."),
        u => walk_files.entries(~keep_dir, ~keep_file, rest, dir_full, dir_rel, acc),
        u => (
          +cfull = path.join(dir_full, name)
          +crel = path.join_rel(dir_rel, name)
          do IO<Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>>>:
            st : Result<&1, &1, U32 & String, Info> <- stat(cfull)
            walk_files.entries(~keep_dir, ~keep_file, rest, dir_full, dir_rel,
              walk_files.stat(~keep_dir, ~keep_file, st, name, cfull, crel, acc))))

def walk_files.loop(
  ~keep_dir: String -> Bool, ~keep_file: String -> Bool,
  fuel: Nat, todo: List<&2, WalkDir>, files: List<&2, String>
) -> IO(List<&2, String>):
  match fuel todo:
    case 0n _:
      IO.pure(List<&2, String>, List.sort(~String, ~String.is_le, files))
    case _ Nil{}:
      IO.pure(List<&2, String>, List.sort(~String, ~String.is_le, files))
    case 1n+p Con{WalkDir{+full, +rel}, rest}:
      do IO<List<&2, String>>:
        lr : Result<&1, &1, U32 & String, List<&2, String>> <- list_dir(full)
        entries : List<&2, String> <- IO.pure(List<&2, String>, Result.default(&1, &1, U32 & String, List<&2, String>, lr, Nil{}))
        +df : Sigma<&2, &2, List<&2, WalkDir>, _ => List<&2, String>> <- walk_files.entries(~keep_dir, ~keep_file, entries, full, rel, (rest, files))
        walk_files.loop(~keep_dir, ~keep_file, p, Pr.sig_fst(List<&2, WalkDir>, List<&2, String>, df), Pr.sig_snd(List<&2, WalkDir>, List<&2, String>, df))

def walk_files_under(
  ~keep_dir: String -> Bool, ~keep_file: String -> Bool,
  +full_root: String, +rel_root: String
) -> IO(List<&2, String>):
  walk_files.loop(~keep_dir, ~keep_file, 4096n, [WalkDir{full_root, rel_root}], Nil{})

def walk_files(
  ~keep_dir: String -> Bool, ~keep_file: String -> Bool, +root: String
) -> IO(List<&2, String>):
  walk_files_under(~keep_dir, ~keep_file, root, "")

def find_ancestor_with_dir(
  fuel: Nat, +cur: String, +marker_subdir: String
) -> IO(Maybe<&2, String>):
  match fuel:
    case 0n:
      IO.pure(Maybe<&2, String>, None{})
    case 1n+p:
      do IO<Maybe<&2, String>>:
        hit : Bool <- is_dir(path.join(cur, marker_subdir))
        Ctrl.when(IO(Maybe<&2, String>), hit,
          u => IO.pure(Maybe<&2, String>, Some{cur}),
          u => (
            +parent = path.parent(cur)
            Ctrl.when(IO(Maybe<&2, String>), String.eq(parent, cur) || String.eq(cur, "."),
              x => IO.pure(Maybe<&2, String>, None{}),
              x => find_ancestor_with_dir(p, parent, marker_subdir))))

def mkdir_all.dir(r: Result<&1, &1, U32 & String, Info>) ->
  Result<&1, &1, U32 & String, Unit>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{Info{Directory{}, size, mtime}}:
      Done{Unit{}}
    case Done{i}:
      Fail{(17, "File exists")}

def mkdir_all.fail(exists: Bool, e: U32 & String,
  k: IO(Result<&1, &1, U32 & String, Unit>)) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  match exists:
    case True{}:
      k
    case False{}:
      IO.pure(Result<&1, &1, U32 & String, Unit>, Fail{e})

def mkdir_all.step(r: Result<&1, &1, U32 & String, Unit>,
  k: IO(Result<&1, &1, U32 & String, Unit>)) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  match r:
    case Fail{(+code, text)}:
      mkdir_all.fail(U32.is_eq(code, 17), (code, text), k)
    case Done{u}:
      k

def mkdir_all.go(segs: List<&2, String>, +at: String) ->
  IO(Result<&1, &1, U32 & String, Unit>):
  match segs:
    case Nil{}:
      do IO<Result<&1, &1, U32 & String, Unit>>:
        r : Result<&1, &1, U32 & String, Info> <- stat(at)
        return mkdir_all.dir(r)
    case Con{s, t}:
      +next = path.join(at, s)
      do IO<Result<&1, &1, U32 & String, Unit>>:
        r : Result<&1, &1, U32 & String, Unit> <- mkdir(next)
        mkdir_all.step(r, mkdir_all.go(t, next))

# Creates the directory and any missing parents. Succeeds when it is
# already a directory; fails if a component is not a directory.
def mkdir_all(+path: String) -> IO(Result<&1, &1, U32 & String, Unit>):
  mkdir_all.go(
    List.filter(~String, ~(n => Bool.not(String.eq(n, ""))),
      String.split(path, '/')),
    Bool.pick(String, path.is_absolute(path), "/", "."))
