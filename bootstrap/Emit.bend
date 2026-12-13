# bend bootstrap/Emit.bend bootstrap/ARM64.n RET /tmp/ret.bin
# bend bootstrap/Emit.bend bootstrap/ARM64.n callX16 /tmp/call.bin
# bend bootstrap/Emit.bend link bootstrap/ARM64.n RET /tmp/ret && /tmp/ret
import Base

# The fragment required by ARM64.n. Names carry no numeric meaning.
type Form is Data:
  Construct{}
  Refute{}
  Parallel{left: Form, right: Form}
  Sequence{left: Form, right: Form}

def polarity(x: Form) -> Form:
  match x:
    case Construct{}: Refute{}
    case Refute{}: Construct{}
    case Parallel{a, b}: Parallel{polarity(a), polarity(b)}
    case Sequence{a, b}: Sequence{polarity(b), polarity(a)}

law Laws.polarity:
  for x: Form
  {polarity(polarity(x)) == x : Form}

def Laws.polarity(x):
  match x:
    case Construct{}: {==}
    case Refute{}: {==}
    case Parallel{a, b}:
      %Laws.polarity(a) : {polarity(polarity(x)) == Parallel{_, b} : Form}
      %Laws.polarity(b) : {polarity(polarity(x)) == Parallel{polarity(polarity(a)), _} : Form}
      {==}
    case Sequence{a, b}:
      %Laws.polarity(a) : {polarity(polarity(x)) == Sequence{_, b} : Form}
      %Laws.polarity(b) : {polarity(polarity(x)) == Sequence{polarity(polarity(a)), _} : Form}
      {==}

def superposition(x: Form, +y: Form) -> Form:
  match x:
    case Construct{}: y
    case Refute{}: polarity(y)
    case Parallel{a, b}: Parallel{superposition(a, y), superposition(b, y)}
    case Sequence{a, b}: superposition(a, superposition(b, y))

# Parallel trees of bits, of any size.
def Bits(x: Form) -> Type:
  match x:
    case Construct{}: Unit
    case Refute{}: Unit
    case Parallel{a, b}: Bits(a) & Bits(b)
    case Sequence{_, _}: Empty

# A bare tree acting on ⊤ returns its bits.
law Laws.bits:
  for x: Form
  for tree: Bits(x)
  {superposition(x, Construct{}) == x : Form}

def Laws.bits(x, tree):
  match x:
    case Construct{}: {==}
    case Refute{}: {==}
    case Parallel{a, b}:
      (left, right) = tree
      %Laws.bits(a, left) : {superposition(x, Construct{}) == Parallel{_, b} : Form}
      %Laws.bits(b, right) : {superposition(x, Construct{}) == Parallel{superposition(a, Construct{}), _} : Form}
      {==}
    case Sequence{_, _}:
      match tree:

# The dual of ∘ ⊤ x acts just like x, for every input.
law Laws.protected:
  for x: Form
  for tree: Bits(x)
  for +y: Form
  {superposition(polarity(Sequence{Construct{}, x}), y) == superposition(x, y) : Form}

def Laws.protected(x, tree, y):
  match x:
    case Construct{}: Laws.polarity(y)
    case Refute{}: {==}
    case Parallel{a, b}:
      (left, right) = tree
      %Laws.protected(a, left, y) :
        {superposition(polarity(x), polarity(y)) == Parallel{_, superposition(b, y)} : Form}
      %Laws.protected(b, right, y) :
        {superposition(polarity(x), polarity(y)) == Parallel{superposition(polarity(a), polarity(y)), _} : Form}
      {==}
    case Sequence{_, _}:
      match tree:

# For C = ∥ x ∘ ⊤ y and independent bits a,b, the nested action
# ⊙ ⊙ ⊙ a b C b equals ∥ ⊙ x a ⊙ y b.
def bit(value: Bool) -> Form:
  match value:
    case False{}: Construct{}
    case True{}: Refute{}

law Laws.independent:
  for x: Form
  for y: Form
  for left: Bits(x)
  for right: Bits(y)
  for a: Bool
  for b: Bool
  {superposition(superposition(superposition(bit(a), bit(b)),
     Parallel{x, Sequence{Construct{}, y}}), bit(b)) ==
   Parallel{superposition(x, bit(a)), superposition(y, bit(b))} : Form}

def Laws.independent(x, y, left, right, a, b):
  match a b:
    case False{} False{}: {==}
    case True{} True{}: {==}
    case False{} True{}:
      %Laws.protected(x, left, Construct{}) :
        {superposition(polarity(Parallel{x, Sequence{Construct{}, y}}), Refute{}) ==
         Parallel{_, superposition(y, Refute{})} : Form}
      %Laws.protected(y, right, Refute{}) :
        {superposition(polarity(Parallel{x, Sequence{Construct{}, y}}), Refute{}) ==
         Parallel{superposition(polarity(x), Refute{}), _} : Form}
      {==}
    case True{} False{}:
      %Laws.protected(x, left, Refute{}) :
        {superposition(polarity(Parallel{x, Sequence{Construct{}, y}}), Construct{}) ==
         Parallel{_, superposition(y, Construct{})} : Form}
      %Laws.protected(y, right, Construct{}) :
        {superposition(polarity(Parallel{x, Sequence{Construct{}, y}}), Construct{}) ==
         Parallel{superposition(polarity(x), Construct{}), _} : Form}
      {==}

def Names() -> Data:
  Map<&2, Maybe<&2, Form>>

def lookup(names: Names(), key: String) -> Maybe<&2, Form>:
  Pair.snd(Names(), Maybe<&2, Form>, Map.get(Maybe<&2, Form>, None{}, names, key))

def push(value: Maybe<&2, Form>, key: String, stack: List<Form>) -> Result<String, List<Form>>:
  match value:
    case Some{x}: Done{x <> stack}
    case None{}: Fail{"Unknown symbol " ++ key}

def step(token: String, stack: List<Form>, names: Names()) -> Result<String, List<Form>>:
  match token stack:
    case "⊤" _: Done{Construct{} <> stack}
    case "⊥" _: Done{Refute{} <> stack}
    case "†" Con{x, rest}: Done{polarity(x) <> rest}
    case "∥" Con{x, Con{y, rest}}: Done{Parallel{x, y} <> rest}
    case "∘" Con{x, Con{y, rest}}: Done{Sequence{x, y} <> rest}
    case "⊙" Con{x, Con{y, rest}}: Done{superposition(x, y) <> rest}
    case "†" _: Fail{"Missing input to †"}
    case "∥" _: Fail{"Missing input to ∥"}
    case "∘" _: Fail{"Missing input to ∘"}
    case "⊙" _: Fail{"Missing input to ⊙"}
    case _ _:
      +key: String = token
      push(lookup(names, key), key, stack)

def read_form(tokens: List<&2, String>, +names: Names()) -> Result<String, List<Form>>:
  match tokens:
    case Nil{}: Done{Nil{}}
    case t <> ts:
      do Result<String, List<Form>>:
        stack : List<Form> <- read_form(ts, names)
        step(t, stack, names)

def bind(key: String, +names: Names(), stack: List<Form>) -> Result<String, Names()>:
  match stack:
    case x <> Nil{}: Done{Map.set(&2, Maybe<&2, Form>, names, key, Some{x})}
    case _: Fail{"Expected one expression for " ++ key}

def declare(tokens: List<&2, String>, +names: Names()) -> Result<String, Names()>:
  match tokens:
    case Nil{}: Done{names}
    case +key <> body:
      do Result<String, Names()>:
        stack : List<Form> <- read_form(body, names)
        bind(key, names, stack)

def clean(line: String) -> String:
  match line:
    case SNil{}: ""
    case SCon{'#', _}: ""
    case SCon{+c, rest}: SCon{Bool.pick(Char, Char.is_space(c), ' ', c), clean(rest)}

def parse(lines: List<&2, String>, names: Names()) -> Result<String, Names()>:
  match lines:
    case Nil{}: Done{names}
    case line <> rest:
      parts = String.split(clean(line), ' ')
      tokens = List.filter(~String, ~(s => Bool.not(String.is_empty(s))), parts)
      do Result<String, Names()>:
        next : Names() <- declare(tokens, names)
        parse(rest, next)

# Each parallel layer doubles the number of bits, most significant first.
def pack(depth: Nat, x: Form) -> Maybe<&2, U32>:
  match depth x:
    case 0n Construct{}: Some{0}
    case 0n Refute{}: Some{1}
    case 1n+k Parallel{a, b}:
      +n = k
      do Maybe<&2, U32>:
        hi : U32 <- pack(n, a)
        lo : U32 <- pack(n, b)
        return ((hi << Nat.pow(2n, n)) .|. lo : U32)
    case _ _: None{}

def little_endian(a: Maybe<&2, U32>, b: Maybe<&2, U32>, c: Maybe<&2, U32>, d: Maybe<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match a b c d:
    case Some{w} Some{x} Some{y} Some{z}: Some{[z, y, x, w]}
    case _ _ _ _: None{}

def emit(word: Form) -> Maybe<&2, List<&2, U32>>:
  match word:
    case Sequence{Sequence{a, b}, Sequence{c, d}}:
      little_endian(pack(3n, a), pack(3n, b), pack(3n, c), pack(3n, d))
    case _: None{}

law Laws.emit:
  for a: Form
  for b: Form
  for c: Form
  for d: Form
  for w: U32
  for x: U32
  for y: U32
  for z: U32
  for aw: {Some{w} == pack(3n, a) : Maybe<&2, U32>}
  for bx: {Some{x} == pack(3n, b) : Maybe<&2, U32>}
  for cy: {Some{y} == pack(3n, c) : Maybe<&2, U32>}
  for dz: {Some{z} == pack(3n, d) : Maybe<&2, U32>}
  {emit(Sequence{Sequence{a, b}, Sequence{c, d}}) == Some{[z, y, x, w]} : Maybe<&2, List<&2, U32>>}

def Laws.emit(a, b, c, d, w, x, y, z, aw, bx, cy, dz):
  %aw : {little_endian(_, pack(3n, b), pack(3n, c), pack(3n, d)) == Some{[z, y, x, w]} : Maybe<&2, List<&2, U32>>}
  %bx : {little_endian(Some{w}, _, pack(3n, c), pack(3n, d)) == Some{[z, y, x, w]} : Maybe<&2, List<&2, U32>>}
  %cy : {little_endian(Some{w}, Some{x}, _, pack(3n, d)) == Some{[z, y, x, w]} : Maybe<&2, List<&2, U32>>}
  %dz : {little_endian(Some{w}, Some{x}, Some{y}, _) == Some{[z, y, x, w]} : Maybe<&2, List<&2, U32>>}
  {==}

# A word holds bytes under two sequence layers. Above words, ∘ composes
# instructions. Prepend the left side to the tail, then the right side.
def program(code: Form, tail: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match code:
    case Sequence{Sequence{Parallel{_, _}, _}, _}:
      do Maybe<&2, List<&2, U32>>:
        bytes : List<&2, U32> <- emit(code)
        return List.append(&2, U32, bytes, tail)
    case Sequence{later, first}:
      do Maybe<&2, List<&2, U32>>:
        rest : List<&2, U32> <- program(later, tail)
        program(first, rest)
    case _: None{}

def finish(-A: Type, pair: File & Result<&1, &1, U32 & String, A>) -> IO(A):
  (file, result) = pair
  do IO<A>:
    File.close(file)
    IO.pass(A, result)

def source(info: File & Result<&1, &1, U32 & String, U32>) -> IO(String):
  (file, size) = info
  do IO<String>:
    n : U32 <- IO.pass(U32, size)
    data : File & Result<&1, &1, U32 & String, String> <- File.read(file, n)
    finish(String, data)

type Target is Type:
  Raw{path: String}
  Executable{path: String}

# The caller supplies an initial return value. The instructions come from .n.
def linked(result: U32 & (String & String)) -> IO(Unit):
  match result:
    case (0, _): IO.pure(Unit, Unit{})
    case (status, (_, err)): IO.die(Unit, status, err)

def link(bytes: List<&2, U32>, path: String) -> IO(Unit):
  fields = List.foldr(~&2, ~U32, ~List<&2, String>, ~(x => xs => U32.show(x) <> xs), bytes, Nil{})
  asm = ".text\n.globl _main\n_main:\n  mov w0, #0\n  .byte " ++ String.join(fields, ", ") ++ "\n"
  args: List<String> = ["clang", "-arch", "arm64", "-x", "assembler", "-o", path, "-"]
  do IO<Unit>:
    status : U32 & (String & String) <- IO.try(U32 & (String & String),
      Process.run("/usr/bin/xcrun", args, asm, 65536, 60000))
    linked(status)

def write(bytes: Maybe<&2, List<&2, U32>>, out: Target) -> IO(Unit):
  match bytes out:
    case None{} _: IO.die(Unit, 1, "Expected one or more 32-bit instructions")
    case Some{bs} Executable{path}: link(bs, path)
    case Some{bs} Raw{path}:
      do IO<Unit>:
        file : File <- IO.try(File, File.open(path, "w"))
        result : File & Result<&1, &1, U32 & String, Unit> <- File.write_bytes(file, bs)
        finish(Unit, result)

def select(value: Maybe<&2, Form>, key: String, out: Target) -> IO(Unit):
  match value:
    case None{}: IO.die(Unit, 1, "Unknown symbol " ++ key)
    case Some{x}: write(program(x, Nil{}), out)

def compile(parsed: Result<String, Names()>, +key: String, out: Target) -> IO(Unit):
  match parsed:
    case Fail{msg}: IO.die(Unit, 1, msg)
    case Done{names}: select(lookup(names, key), key, out)

def build(path: String, key: String, out: Target) -> IO(Unit):
  do IO<Unit>:
    file : File <- IO.try(File, File.open(path, "r"))
    info : File & Result<&1, &1, U32 & String, U32> <- File.size(file)
    text : String <- source(info)
    compile(parse(String.lines(text), Map.new(&2, Maybe<&2, Form>)), key, out)

def run(args: List<String>) -> IO(Unit):
  match args:
    case _ <> "link" <> path <> key <> out <> Nil{}: build(path, key, Executable{out})
    case _ <> path <> key <> out <> Nil{}: build(path, key, Raw{out})
    case _: IO.die(Unit, 1, "Usage: Emit [link] source.n symbol output")

def main() -> IO(Unit):
  do IO<Unit>:
    args : List<String> <- IO.args()
    run(args)
