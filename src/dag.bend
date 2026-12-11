import Base
import ./hq.bend as HQ

# Numeric operands are bijective base two. The high one of n+1 is implicit,
# so there are no leading-zero representations even for 256-bit operands.
type UInt is Data:
  End{}
  LowZero{upper: UInt}
  LowOne{upper: UInt}

type Signed is Data:
  Zed{}
  Pos{minus_one: UInt}
  Neg{minus_one: UInt}

def zigzag_enc(x: Signed) -> UInt:
  match x:
    case Zed{}:
      End{}
    case Pos{n}:
      LowOne{n}
    case Neg{n}:
      LowZero{n}

def zigzag_dec(n: UInt) -> Signed:
  match n:
    case End{}:
      Zed{}
    case LowZero{x}:
      Neg{x}
    case LowOne{x}:
      Pos{x}

def uint_succ(n: UInt) -> UInt:
  match n:
    case End{}:
      LowZero{End{}}
    case LowZero{x}:
      LowOne{x}
    case LowOne{x}:
      LowZero{uint_succ(x)}

def operand_count(n: Nat, acc: UInt) -> UInt:
  match n:
    case 0n: acc
    case 1n+p: operand_count(p, uint_succ(acc))

def operand(n: Nat) -> UInt:
  operand_count(n, End{})

def Bits() -> Data:
  List<&2, Bool>

type Read<-A: Data> is Data:
  Bad{}
  Got{value: A, tail: Bits}

def gamma_put(n: UInt, tail: Bits) -> Bits:
  match n:
    case End{}:
      True{} <> tail
    case LowZero{x}:
      False{} <> gamma_put(x, False{} <> tail)
    case LowOne{x}:
      False{} <> gamma_put(x, True{} <> tail)

def gamma_extend(r: Read<UInt>) -> Read<UInt>:
  match r:
    case Got{x, Con{False{}, t}}:
      Got{LowZero{x}, t}
    case Got{x, Con{True{}, t}}:
      Got{LowOne{x}, t}
    case _:
      Bad{}

def gamma_read(b: Bits) -> Read<UInt>:
  match b:
    case Nil{}:
      Bad{}
    case Con{True{}, t}:
      Got{End{}, t}
    case Con{False{}, t}:
      gamma_extend(gamma_read(t))

def gamma_enc(n: UInt) -> Bits:
  gamma_put(n, [])

def complete(-A: Data, r: Read<A>) -> Result<&2, &2, Unit, A>:
  match r:
    case Got{x, Nil{}}:
      Done{x}
    case _:
      Fail{Unit{}}

def gamma_dec(b: Bits) -> Result<&2, &2, Unit, UInt>:
  complete(UInt, gamma_read(b))

type Tag is Data:
  TopTag{}
  BotTag{}
  TensorTag{}
  ComposeTag{}
  LiftTag{}
  StageTag{}

def tag_put(t: Tag, b: Bits) -> Bits:
  match t:
    case TopTag{}:
      False{} <> (False{} <> (False{} <> b))
    case BotTag{}:
      False{} <> (False{} <> (True{} <> b))
    case TensorTag{}:
      False{} <> (True{} <> (False{} <> b))
    case ComposeTag{}:
      False{} <> (True{} <> (True{} <> b))
    case LiftTag{}:
      True{} <> (False{} <> (False{} <> b))
    case StageTag{}:
      True{} <> (False{} <> (True{} <> b))

def tag_read(b: Bits) -> Read<Tag>:
  match b:
    case Con{False{}, Con{False{}, Con{False{}, t}}}:
      Got{TopTag{}, t}
    case Con{False{}, Con{False{}, Con{True{}, t}}}:
      Got{BotTag{}, t}
    case Con{False{}, Con{True{}, Con{False{}, t}}}:
      Got{TensorTag{}, t}
    case Con{False{}, Con{True{}, Con{True{}, t}}}:
      Got{ComposeTag{}, t}
    case Con{True{}, Con{False{}, Con{False{}, t}}}:
      Got{LiftTag{}, t}
    case Con{True{}, Con{False{}, Con{True{}, t}}}:
      Got{StageTag{}, t}
    case _:
      Bad{}
# Reader composition preserves the unused suffix of every field.
def Reader(-A: Data) -> Type:
  Bits -> Read<A>

def Reader.pure(-A: Data, x: A) -> Reader(A):
  b => Got{x, b}

def Reader.next(-A: Data, -B: Data, r: Read<A>, k: A -> Reader(B)) -> Read<B>:
  match r:
    case Bad{}:
      Bad{}
    case Got{x, t}:
      k(x)(t)

def Reader.bind(-A: Data, -B: Data, p: Reader(A), k: A -> Reader(B)) -> Reader(B):
  b => Reader.next(A, B, p(b), k)

def reject(-A: Data) -> Reader(A):
  b => Bad{}

def uint_nat(n: UInt) -> Nat:
  match n:
    case End{}:
      0n
    case LowZero{x}:
      1n+Nat.double(uint_nat(x))
    case LowOne{x}:
      2n+Nat.double(uint_nat(x))

def fits_width(n: UInt, w: Nat) -> Bool:
  match n w:
    case End{} _:
      True{}
    case _ 0n:
      False{}
    case LowZero{x} 1n+k:
      fits_width(x, k)
    case LowOne{x} 1n+k:
      fits_width(x, k)

def small_uint(+n: UInt, fits: Bool) -> Reader(Nat):
  match fits:
    case False{}:
      reject(Nat)
    case True{}:
      Reader.pure(Nat, uint_nat(n))

# Node IDs, lengths, grades and schema IDs in this envelope use 16 payload bits.
def nat_read() -> Reader(Nat):
  Reader.bind(UInt, Nat, gamma_read, +n => small_uint(n, fits_width(n, 16n)))

def nat_put(n: Nat, b: Bits) -> Bits:
  gamma_put(operand(n), b)

type Ty is Data:
  TUnit{}
  TBool{}
  TByte{}
  TNat{}
  TInt{}
  TRat{}
  THQ{}
  Prod{left: Ty, right: Ty}
  Sum{left: Ty, right: Ty}
  Vec{bound: Nat, item: Ty}
  Fun{left: Ty, right: Ty}
  Port{id: Nat}

def ty_put(t: Ty, b: Bits) -> Bits:
  match t:
    case TUnit{}:
      nat_put(0n, b)
    case TBool{}:
      nat_put(1n, b)
    case TByte{}:
      nat_put(2n, b)
    case TNat{}:
      nat_put(3n, b)
    case TInt{}:
      nat_put(4n, b)
    case TRat{}:
      nat_put(5n, b)
    case THQ{}:
      nat_put(6n, b)
    case Prod{x, y}:
      nat_put(7n, ty_put(x, ty_put(y, b)))
    case Sum{x, y}:
      nat_put(8n, ty_put(x, ty_put(y, b)))
    case Vec{n, x}:
      nat_put(9n, nat_put(n, ty_put(x, b)))
    case Fun{x, y}:
      nat_put(10n, ty_put(x, ty_put(y, b)))
    case Port{n}:
      nat_put(11n, nat_put(n, b))

def ty_variant(left: Reader(Ty), right: Reader(Ty), code: Nat) -> Reader(Ty):
  match code:
    case 0n:
      Reader.pure(Ty, TUnit{})
    case 1n:
      Reader.pure(Ty, TBool{})
    case 2n:
      Reader.pure(Ty, TByte{})
    case 3n:
      Reader.pure(Ty, TNat{})
    case 4n:
      Reader.pure(Ty, TInt{})
    case 5n:
      Reader.pure(Ty, TRat{})
    case 6n:
      Reader.pure(Ty, THQ{})
    case 7n:
      do Reader<Ty>:
        a : Ty <- left
        b : Ty <- right
        return Prod{a, b}
    case 8n:
      do Reader<Ty>:
        a : Ty <- left
        b : Ty <- right
        return Sum{a, b}
    case 9n:
      do Reader<Ty>:
        n : Nat <- nat_read()
        a : Ty <- left
        return Vec{n, a}
    case 10n:
      do Reader<Ty>:
        a : Ty <- left
        b : Ty <- right
        return Fun{a, b}
    case 11n:
      do Reader<Ty>:
        n : Nat <- nat_read()
        return Port{n}
    case _:
      reject(Ty)

def ty_read(+depth: Nat) -> Reader(Ty):
  match depth:
    case 0n:
      reject(Ty)
    case 1n+d:
      Reader.bind(Nat, Ty, nat_read(), ty_variant(b => ty_read(d)(b), b => ty_read(d)(b)))

def bits_eq(a: Bits, b: Bits) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{False{}, x} Con{False{}, y}:
      bits_eq(x, y)
    case Con{True{}, x} Con{True{}, y}:
      bits_eq(x, y)
    case _ _:
      False{}

def ty_eq(a: Ty, b: Ty) -> Bool:
  bits_eq(ty_put(a, []), ty_put(b, []))
type Rational is Data:
  Fraction{num: Signed, den_minus_one: UInt}

type Value is Data:
  VUnit{}
  VBool{bit: Bool}
  VByte{byte: Word(8n)}
  VNat{n: UInt}
  VInt{i: Signed}
  VRat{q: Rational}
  VHQ{w: Rational, x: Rational, y: Rational, z: Rational}
  VPair{left: Value, right: Value}
  VLeft{value: Value}
  VRight{value: Value}
  VNil{}
  VCons{head: Value, tail: Value}
  VClosure{body: Nat, dom: Ty, cod: Ty, binders: List<&2, Ty>, captured: List<&2, Value>}

# Base Words store the least significant bit first. The wire transmits the
# most significant bit first, including for opaque byte literals.
def byte_put(w: Word(8n), tail: Bits) -> Bits:
  match w:
    case WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}: Con{h, Con{g, Con{f, Con{e, Con{d, Con{c, Con{b, Con{a, tail}}}}}}}}

def byte_read(b: Bits) -> Read<Word(8n)>:
  match b:
    case Con{h, Con{g, Con{f, Con{e, Con{d, Con{c, Con{b, Con{a, tail}}}}}}}}: Got{WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}}, tail}
    case _: Bad{}

def uint_pred(n: UInt) -> UInt:
  match n:
    case End{}:
      End{}
    case LowOne{x}:
      LowZero{x}
    case LowZero{End{}}:
      End{}
    case LowZero{x}:
      LowOne{uint_pred(x)}

def rat_put(r: Rational, b: Bits) -> Bits:
  match r:
    case Fraction{x, y}:
      gamma_put(zigzag_enc(x), gamma_put(uint_succ(y), b))

def vec_len(v: Value) -> Nat:
  match v:
    case VCons{h, t}:
      1n+vec_len(t)
    case _:
      0n

def vec_prefix(in_tail: Bool, n: Nat, b: Bits) -> Bits:
  match in_tail:
    case True{}:
      b
    case False{}:
      nat_put(n, b)

def value_put(+v: Value, in_tail: Bool, b: Bits) -> Bits:
  match v:
    case VUnit{}:
      b
    case VBool{False{}}:
      nat_put(0n, b)
    case VBool{True{}}:
      nat_put(1n, b)
    case VByte{x}:
      byte_put(x, b)
    case VNat{x}:
      gamma_put(x, b)
    case VInt{x}:
      gamma_put(zigzag_enc(x), b)
    case VRat{x}:
      rat_put(x, b)
    case VHQ{w, x, y, z}:
      rat_put(w, rat_put(x, rat_put(y, rat_put(z, b))))
    case VPair{x, y}:
      value_put(x, False{}, value_put(y, False{}, b))
    case VLeft{x}:
      nat_put(0n, value_put(x, False{}, b))
    case VRight{x}:
      nat_put(1n, value_put(x, False{}, b))
    case VNil{}:
      vec_prefix(in_tail, 0n, b)
    case VCons{x, t}:
      vec_prefix(in_tail, 1n+vec_len(t), value_put(x, False{}, value_put(t, True{}, b)))
    # Closure addresses exist only inside an admitted evaluator activation.
    # Literal admission rejects them before either renderer is called.
    case VClosure{id, a, z, ts, captured}: b

def rational_den(n: Signed, d: UInt) -> Reader(Rational):
  match d:
    case End{}:
      reject(Rational)
    case LowZero{x}:
      Reader.pure(Rational, Fraction{n, uint_pred(LowZero{x})})
    case LowOne{x}:
      Reader.pure(Rational, Fraction{n, uint_pred(LowOne{x})})

def rat_read() -> Reader(Rational):
  do Reader<Rational>:
    n : UInt <- gamma_read
    d : UInt <- gamma_read
    Reader.bind(Rational, Rational, rational_den(zigzag_dec(n), d), Reader.pure(Rational))

def bool_value(n: Nat) -> Reader(Value):
  match n:
    case 0n:
      Reader.pure(Value, VBool{False{}})
    case 1n:
      Reader.pure(Value, VBool{True{}})
    case _:
      reject(Value)

def sum_value(a: Reader(Value), b: Reader(Value), n: Nat) -> Reader(Value):
  match n:
    case 0n:
      Reader.bind(Value, Value, a, x => Reader.pure(Value, VLeft{x}))
    case 1n:
      Reader.bind(Value, Value, b, x => Reader.pure(Value, VRight{x}))
    case _:
      reject(Value)

def limited_vec(n: Nat, admit: Bool, k: Nat -> Reader(Value)) -> Reader(Value):
  match admit:
    case True{}:
      k(n)
    case False{}:
      reject(Value)

type LiteralMode is Data:
  Single{}
  EmptyVec{}
  MoreVec{element: LiteralMode, tail: LiteralMode}

def vector_mode(n: Nat) -> LiteralMode:
  match n:
    case 0n: EmptyVec{}
    case 1n+k: MoreVec{Single{}, vector_mode(k)}

# Repetition descends on the declared element count even for zero-bit Unit.
def value_read(+t: Ty, mode: LiteralMode) -> Reader(Value):
  match t mode:
    case _ EmptyVec{}: Reader.pure(Value, VNil{})
    case +item MoreVec{single, rest}:
      do Reader<Value>:
        h : Value <- value_read(item, single)
        tail : Value <- value_read(item, rest)
        return VCons{h, tail}
    case TUnit{} Single{}:
      Reader.pure(Value, VUnit{})
    case TBool{} Single{}:
      Reader.bind(Nat, Value, nat_read(), bool_value)
    case TByte{} Single{}:
      Reader.bind(Word(8n), Value, byte_read, x => Reader.pure(Value, VByte{x}))
    case TNat{} Single{}:
      Reader.bind(UInt, Value, gamma_read, x => Reader.pure(Value, VNat{x}))
    case TInt{} Single{}:
      Reader.bind(UInt, Value, gamma_read, x => Reader.pure(Value, VInt{zigzag_dec(x)}))
    case TRat{} Single{}:
      Reader.bind(Rational, Value, rat_read(), x => Reader.pure(Value, VRat{x}))
    case THQ{} Single{}:
      do Reader<Value>:
        w : Rational <- rat_read()
        x : Rational <- rat_read()
        y : Rational <- rat_read()
        z : Rational <- rat_read()
        return VHQ{w, x, y, z}
    case Prod{a, b} Single{}:
      do Reader<Value>:
        x : Value <- value_read(a, Single{})
        y : Value <- value_read(b, Single{})
        return VPair{x, y}
    case Sum{a, b} Single{}:
      Reader.bind(Nat, Value, nat_read(), sum_value(x => value_read(a, Single{})(x), x => value_read(b, Single{})(x)))
    case Vec{bound, item} Single{}:
      Reader.bind(Nat, Value, nat_read(), +n => limited_vec(n, Nat.is_le(n, bound), k => value_read(item, vector_mode(k))))
    case _ _: reject(Value)

type Header is Data:
  Sig{universe: Nat, stage: Nat, dom: Ty, cod: Ty}

type Source is Data:
  One{}
  Literal{val: Value}
  Input{id: Nat}
  Wire{}

type Negative is Data:
  Refusal{code: Nat}
  Refutation{port: Nat, evidence: Ty}

type Abstraction is Data:
  Raise{sig: Header, level: Nat, body: DAG}
  Bind{sig: Header, parameters: List<&2, Ty>, body: DAG}
  ParamRef{sig: Header, index: Nat}
  ShareDef{body: DAG}
  ShareRef{id: Nat}

type DAG is Data:
  Top0{sig: Header, src: Source}
  Bot{sig: Header, cut: Negative}
  Tensor{sig: Header, left: DAG, right: DAG}
  Compose{sig: Header, left: DAG, right: DAG}
  Lift{form: Abstraction}
  Stage{sig: Header, target: Nat, envelope: Nat, body: DAG}

def header_put(h: Header, b: Bits) -> Bits:
  match h:
    case Sig{u, s, a, z}:
      nat_put(u, nat_put(s, ty_put(a, ty_put(z, b))))

def header_read(+depth: Nat) -> Reader(Header):
  do Reader<Header>:
    u : Nat <- nat_read()
    s : Nat <- nat_read()
    a : Ty <- ty_read(depth)
    z : Ty <- ty_read(depth)
    return Sig{u, s, a, z}

def header_cod(h: Header) -> Ty:
  match h:
    case Sig{u, s, a, z}:
      z

def types_put(ts: List<&2, Ty>, b: Bits) -> Bits:
  match ts:
    case Nil{}:
      b
    case Con{x, t}:
      ty_put(x, types_put(t, b))

def types_read(n: Nat, +depth: Nat) -> Reader(List<&2, Ty>):
  match n:
    case 0n:
      Reader.pure(List<&2, Ty>, [])
    case 1n+k:
      do Reader<List<&2, Ty>>:
        x : Ty <- ty_read(depth)
        t : List<&2, Ty> <- types_read(k, depth)
        return Con{x, t}

type PrefixEvent is Data:
  Node{tag: Tag, fields: Bits}

def event(tag: Tag, variant: Nat, sig: Header, operands: Bits) -> PrefixEvent:
  Node{tag, nat_put(variant, header_put(sig, operands))}

def visit(+g: DAG, tail: List<&2, PrefixEvent>) -> List<&2, PrefixEvent>:
  match g:
    case Top0{h, One{}}:
      event(TopTag{}, 0n, h, []) <> tail
    case Top0{h, Literal{v}}:
      event(TopTag{}, 1n, h, value_put(v, False{}, [])) <> tail
    case Top0{h, Input{i}}:
      event(TopTag{}, 2n, h, nat_put(i, [])) <> tail
    case Top0{h, Wire{}}:
      event(TopTag{}, 3n, h, []) <> tail
    case Bot{h, Refusal{i}}:
      event(BotTag{}, 0n, h, nat_put(i, [])) <> tail
    case Bot{h, Refutation{i, t}}:
      event(BotTag{}, 1n, h, nat_put(i, ty_put(t, []))) <> tail
    case Tensor{h, l, r}:
      event(TensorTag{}, 0n, h, []) <> visit(l, visit(r, tail))
    case Compose{h, l, r}:
      event(ComposeTag{}, 0n, h, []) <> visit(l, visit(r, tail))
    case Lift{Raise{h, n, x}}:
      event(LiftTag{}, 0n, h, nat_put(n, [])) <> visit(x, tail)
    case Lift{Bind{h, ts, x}}:
      event(LiftTag{}, 1n, h, nat_put(List.length(&2, Ty, ts), types_put(ts, []))) <> visit(x, tail)
    case Lift{ParamRef{h, n}}:
      event(LiftTag{}, 2n, h, nat_put(n, [])) <> tail
    case Lift{ShareDef{x}}:
      Node{LiftTag{}, nat_put(3n, [])} <> visit(x, tail)
    case Lift{ShareRef{i}}:
      Node{LiftTag{}, nat_put(4n, nat_put(i, []))} <> tail
    case Stage{h, s, e, x}:
      event(StageTag{}, 0n, h, nat_put(s, nat_put(e, []))) <> visit(x, tail)

def pack(events: List<&2, PrefixEvent>) -> Bits:
  match events:
    case Nil{}:
      []
    case Con{Node{t, b}, rest}:
      tag_put(t, List.append(&2, Bool, b, pack(rest)))

def length_from(b: Bits, acc: Nat) -> Nat:
  match b:
    case Nil{}: acc
    case Con{x, t}: length_from(t, 1n+acc)

def bit_len(b: Bits) -> Nat:
  length_from(b, 0n)

def frame(+root: Bits) -> Bits:
  List.append(&2, Bool, [False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{}], nat_put(bit_len(root), root))

def meaningful(g: DAG) -> Bits:
  frame(pack(visit(g, [])))

def event_length(events: List<&2, PrefixEvent>, acc: Nat) -> Nat:
  match events:
    case Nil{}: acc
    case Con{Node{tag, b}, rest}: event_length(rest, 3n+Nat.add(bit_len(b), acc))

def root_length(g: DAG) -> Nat:
  event_length(visit(g, []), 0n)

def meaningful_length(g: DAG) -> Nat:
  +n = root_length(g)
  8n+Nat.add(bit_len(gamma_enc(operand(n))), n)

def pad_count(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n: 7n
    case 2n: 6n
    case 3n: 5n
    case 4n: 4n
    case 5n: 3n
    case 6n: 2n
    case 7n: 1n
    case 8n+k: pad_count(k)

def padding_bits(b: Bits) -> Bits:
  List.replicate(Bool, pad_count(bit_len(b)), False{})

def append_bits(b: Bits, tail: Bits) -> Bits:
  List.reverse.go(&2, Bool, List.reverse(&2, Bool, b), tail)

def take_reversed(n: Nat, bits: Bits, acc: Bits) -> Bits:
  match n bits:
    case 0n _: List.reverse(&2, Bool, acc)
    case 1n+k Nil{}: List.reverse(&2, Bool, acc)
    case 1n+k Con{b, t}: take_reversed(k, t, b <> acc)

def take_bits(n: Nat, b: Bits) -> Bits:
  take_reversed(n, b, [])

def pad(+b: Bits) -> Bits:
  append_bits(b, padding_bits(b))

def encode_canonical(g: DAG) -> Bits:
  pad(meaningful(g))

def glyph(t: Tag) -> String:
  match t:
    case TopTag{}:
      "⊤₀"
    case BotTag{}:
      "⊥"
    case TensorTag{}:
      "⊗"
    case ComposeTag{}:
      "∘"
    case LiftTag{}:
      "↑"
    case StageTag{}:
      "▸"

def field_text(b: Bits, tail: String) -> String:
  match b:
    case Nil{}:
      SCon{']', tail}
    case Con{False{}, t}:
      SCon{'0', field_text(t, tail)}
    case Con{True{}, t}:
      SCon{'1', field_text(t, tail)}

def binary_digits(n: UInt, suffix: String) -> String:
  match n:
    case End{}: SCon{'1', suffix}
    case LowZero{p}: binary_digits(p, SCon{'0', suffix})
    case LowOne{p}: binary_digits(p, SCon{'1', suffix})

def field_width(n: Nat, suffix: String) -> String:
  match n:
    case 0n: SCon{'0', suffix}
    case 1n+p: binary_digits(operand(p), suffix)

def escaped_fields(+b: Bits, tail: String) -> String:
  SCon{'[', field_width(bit_len(b), SCon{'|', field_text(b, tail)})}

def render(events: List<&2, PrefixEvent>) -> String:
  match events:
    case Nil{}:
      ""
    case Con{Node{t, b}, rest}:
      glyph(t) ++ escaped_fields(b, render(rest))

def spell_canonical(g: DAG) -> String:
  render(visit(g, []))
def node_variant(+depth: Nat, first: Reader(DAG), second: Reader(DAG), tag: Tag, variant: Nat) -> Reader(DAG):
  match tag variant:
    case TopTag{} 0n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        return Top0{h, One{}}
    case TopTag{} 1n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        Reader.bind(Header, DAG, Reader.pure(Header, h), +sig => Reader.bind(Value, DAG, value_read(header_cod(sig), Single{}),
            v => Reader.pure(DAG, Top0{sig, Literal{v}})))
    case TopTag{} 2n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        n : Nat <- nat_read()
        return Top0{h, Input{n}}
    case TopTag{} 3n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        return Top0{h, Wire{}}
    case BotTag{} 0n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        n : Nat <- nat_read()
        return Bot{h, Refusal{n}}
    case BotTag{} 1n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        n : Nat <- nat_read()
        t : Ty <- ty_read(depth)
        return Bot{h, Refutation{n, t}}
    case TensorTag{} 0n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        l : DAG <- first
        r : DAG <- second
        return Tensor{h, l, r}
    case ComposeTag{} 0n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        l : DAG <- first
        r : DAG <- second
        return Compose{h, l, r}
    case LiftTag{} 0n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        n : Nat <- nat_read()
        x : DAG <- first
        return Lift{Raise{h, n, x}}
    case LiftTag{} 1n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        n : Nat <- nat_read()
        ts : List<&2, Ty> <- types_read(n, depth)
        x : DAG <- first
        return Lift{Bind{h, ts, x}}
    case LiftTag{} 2n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        n : Nat <- nat_read()
        return Lift{ParamRef{h, n}}
    case LiftTag{} 3n:
      do Reader<DAG>:
        x : DAG <- first
        return Lift{ShareDef{x}}
    case LiftTag{} 4n:
      do Reader<DAG>:
        n : Nat <- nat_read()
        return Lift{ShareRef{n}}
    case StageTag{} 0n:
      do Reader<DAG>:
        h : Header <- header_read(depth)
        n : Nat <- nat_read()
        e : Nat <- nat_read()
        x : DAG <- first
        return Stage{h, n, e, x}
    case _ _:
      reject(DAG)

def node_read(+depth: Nat) -> Reader(DAG):
  match depth:
    case 0n:
      reject(DAG)
    case 1n+d:
      do Reader<DAG>:
        tag : Tag <- tag_read
        variant : Nat <- nat_read()
        node_variant(1n+d, b => node_read(d)(b), b => node_read(d)(b), tag, variant)

def syntax_parse(+b: Bits) -> Result<&2, &2, Unit, DAG>:
  complete(DAG, node_read(1n+bit_len(b))(b))

# Compare the *entire* re-framed input, including final byte padding.
def same_frame(g: DAG, ok: Bool) -> Result<&2, &2, Unit, DAG>:
  match ok:
    case True{}:
      Done{g}
    case False{}:
      Fail{Unit{}}

def check_frame(r: Result<&2, &2, Unit, DAG>, b: Bits) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{g}:
      +x = g
      same_frame(x, bits_eq(encode_canonical(x), b))

def body_slice(n: UInt, tail: Bits, original: Bits, fits: Bool) -> Result<&2, &2, Unit, DAG>:
  match fits:
    case False{}:
      Fail{Unit{}}
    case True{}:
      check_frame(syntax_parse(take_bits(uint_nat(n), tail)), original)

def root_frame(r: Read<UInt>, original: Bits) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Bad{}:
      Fail{Unit{}}
    case Got{n, tail}:
      +k = n
      body_slice(k, tail, original, fits_width(k, 24n))

def unframe(+b: Bits) -> Result<&2, &2, Unit, DAG>:
  match b:
    case Con{False{}, Con{False{}, Con{False{}, Con{False{}, Con{False{}, Con{False{}, Con{False{}, Con{True{}, tail}}}}}}}}:
      root_frame(gamma_read(tail), b)
    case _:
      Fail{Unit{}}

type TextMode is Data:
  AtNode{}
  AtWidth{}
  InFields{}

def lex_acc(s: String, mode: TextMode, acc: Bits) -> Maybe<&2, Bits>:
  match s mode:
    case SNil{} AtNode{}:
      Some{List.reverse(&2, Bool, acc)}
    case SCon{'⊤', SCon{'₀', SCon{'[', tail}}} AtNode{}:
      lex_acc(tail, AtWidth{}, List.reverse.go(&2, Bool, tag_put(TopTag{}, []), acc))
    case SCon{'⊥', SCon{'[', tail}} AtNode{}:
      lex_acc(tail, AtWidth{}, List.reverse.go(&2, Bool, tag_put(BotTag{}, []), acc))
    case SCon{'⊗', SCon{'[', tail}} AtNode{}:
      lex_acc(tail, AtWidth{}, List.reverse.go(&2, Bool, tag_put(TensorTag{}, []), acc))
    case SCon{'∘', SCon{'[', tail}} AtNode{}:
      lex_acc(tail, AtWidth{}, List.reverse.go(&2, Bool, tag_put(ComposeTag{}, []), acc))
    case SCon{'↑', SCon{'[', tail}} AtNode{}:
      lex_acc(tail, AtWidth{}, List.reverse.go(&2, Bool, tag_put(LiftTag{}, []), acc))
    case SCon{'▸', SCon{'[', tail}} AtNode{}:
      lex_acc(tail, AtWidth{}, List.reverse.go(&2, Bool, tag_put(StageTag{}, []), acc))
    case SCon{'0', t} InFields{}:
      lex_acc(t, InFields{}, False{} <> acc)
    case SCon{'1', t} InFields{}:
      lex_acc(t, InFields{}, True{} <> acc)
    case SCon{']', t} InFields{}:
      lex_acc(t, AtNode{}, acc)
    case SCon{'0', t} AtWidth{}: lex_acc(t, AtWidth{}, acc)
    case SCon{'1', t} AtWidth{}: lex_acc(t, AtWidth{}, acc)
    case SCon{'|', t} AtWidth{}: lex_acc(t, InFields{}, acc)
    case _ _:
      None{}

def lex_state(s: String, mode: TextMode) -> Maybe<&2, Bits>:
  lex_acc(s, mode, [])

def lex(s: String, inside: Bool) -> Maybe<&2, Bits>:
  match inside:
    case True{}: lex_state(s, InFields{})
    case False{}: lex_state(s, AtNode{})

def check_spelling(r: Result<&2, &2, Unit, DAG>, s: String) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Fail{e}:
      Fail{e}
    case Done{g}:
      +x = g
      same_frame(x, String.eq(spell_canonical(x), s))

def parse_spelling(b: Maybe<&2, Bits>, s: String) -> Result<&2, &2, Unit, DAG>:
  match b:
    case None{}:
      Fail{Unit{}}
    case Some{x}:
      check_spelling(syntax_parse(x), s)
def positive_mag(x: UInt) -> HQ.Mag:
  match x:
    case End{}: HQ.one_mag()
    case LowZero{h}: HQ.Bit{False{}, positive_mag(h)}
    case LowOne{h}: HQ.Bit{True{}, positive_mag(h)}

def signed_mag(x: Signed) -> HQ.Mag:
  match x:
    case Zed{}: HQ.End{}
    case Pos{n}: positive_mag(n)
    case Neg{n}: positive_mag(n)

def scalar_fits(x: Signed) -> Bool:
  HQ.mag_valid(256n, signed_mag(x))

def reduced(r: Rational) -> Bool:
  match r:
    case Fraction{x, d}:
      +q = {HQ.Frac{False{}, signed_mag(x), positive_mag(d)} : HQ.Rat}
      HQ.wide_eq(q, HQ.rat_admit(q))

def inhabits(v: Value, t: Ty) -> Bool:
  match v t:
    case VUnit{} TUnit{}: True{}
    case VBool{x} TBool{}: True{}
    case VByte{x} TByte{}: True{}
    case VNat{x} TNat{}: HQ.mag_valid(256n, HQ.mag_dec(positive_mag(x)))
    case VInt{x} TInt{}: scalar_fits(x)
    case VRat{x} TRat{}: reduced(x)
    case VHQ{w, x, y, z} THQ{}: (reduced(w) && reduced(x)) && (reduced(y) && reduced(z))
    case VPair{x, y} Prod{a, b}: inhabits(x, a) && inhabits(y, b)
    case VLeft{x} Sum{a, b}: inhabits(x, a)
    case VRight{x} Sum{a, b}: inhabits(x, b)
    case VNil{} Vec{n, a}: True{}
    case VCons{x, t} Vec{1n+k, +a}: inhabits(x, a) && inhabits(t, Vec{k, a})
    case _ _: False{}

def tuple_ty(ts: List<&2, Ty>) -> Ty:
  match ts:
    case Nil{}: TUnit{}
    case Con{x, Nil{}}: x
    case Con{x, t}: Prod{x, tuple_ty(t)}

def header_dom(h: Header) -> Ty:
  match h:
    case Sig{u, s, a, b}: a

def same_grade(h: Header, k: Header) -> Bool:
  match h k:
    case Sig{u, s, a, b} Sig{v, t, c, d}:
      Nat.is_eq(u, v) && Nat.is_eq(s, t)

def tensor_ok(h: Header, +l: Header, +r: Header) -> Bool:
  match h:
    case Sig{+u, +s, a, b}:
      +grade = {Sig{u, s, TUnit{}, TUnit{}} : Header}
      (same_grade(grade, l) && same_grade(grade, r)) && (ty_eq(a, Prod{header_dom(l), header_dom(r)}) && ty_eq(b, Prod{header_cod(l),
          header_cod(r)}))

def compose_ok(+h: Header, +l: Header, +r: Header) -> Bool:
  (same_grade(h, l) && same_grade(h, r)) && ((ty_eq(header_dom(h), header_dom(r)) && ty_eq(header_cod(h),
      header_cod(l))) && ty_eq(header_dom(l), header_cod(r)))

def raise_ok(h: Header, target: Nat, child: Header) -> Bool:
  match h child:
    case Sig{+u, s, a, b} Sig{v, t, c, d}:
      ((Nat.is_eq(u, target) && Nat.is_lt(v, u)) && Nat.is_eq(s, t)) && (ty_eq(a, c) && ty_eq(b, d))

def stage_ok(h: Header, +target: Nat, child: Header) -> Bool:
  match h child:
    case Sig{u, s, a, b} Sig{v, t, c, d}:
      ((Nat.is_eq(t, target) && Nat.is_lt(s, target)) && Nat.is_eq(u, v)) && (ty_eq(a, c) && ty_eq(b, d))

def abstracts(+h: Header, ts: List<&2, Ty>, child_cod: Ty) -> Bool:
  ty_eq(header_dom(h), TUnit{}) && ty_eq(header_cod(h), Fun{tuple_ty(ts), child_cod})

def bind_ok(+h: Header, +ts: List<&2, Ty>, +child: Header) -> Bool:
  +args = tuple_ty(ts)
  direct = ty_eq(header_dom(h), args) && ty_eq(header_cod(h), header_cod(child))
  (same_grade(h, child) && ty_eq(args, header_dom(child))) && (direct || abstracts(h, ts, header_cod(child)))

def param_ok(+h: Header, found: Maybe<&2, Ty>) -> Bool:
  match found:
    case None{}: False{}
    case Some{+a}: ty_eq(header_cod(h), a) || ty_eq(a, Fun{header_dom(h), header_cod(h)})

def word_type(width: Nat) -> Ty:
  match width:
    case 0n: TUnit{}
    case 1n+k: Prod{TBool{}, word_type(k)}

def is_bounded_word(left: Nat, t: Ty) -> Bool:
  match left t:
    case _ TUnit{}: True{}
    case 1n+k Prod{TBool{}, rest}: is_bounded_word(k, rest)
    case _ _: False{}

def four_type(+scalar: Ty) -> Ty:
  Prod{scalar, Prod{scalar, Prod{scalar, scalar}}}

def rational_parts_type(+width: Nat) -> Ty:
  +word = word_type(width)
  Prod{TBool{}, Prod{word, word}}

# RSI/1 release table. Six is a typed data inlet for a verification row.
# Ten is exclusively a negative equality witness. The alternative and
# equality signatures are polymorphic in the constructor field type.
def positive_port(id: Nat, +a: Ty, +b: Ty) -> Bool:
  match id:
    case 0n: ty_eq(a, Prod{TBool{}, Prod{b, b}})
    case 1n: ty_eq(a, TRat{}) && ty_eq(b, rational_parts_type(2n))
    case 2n: ty_eq(a, rational_parts_type(5n)) && ty_eq(b, TRat{})
    case 3n: ty_eq(a, THQ{}) && ty_eq(b, four_type(TRat{}))
    case 4n: ty_eq(a, four_type(TRat{})) && ty_eq(b, THQ{})
    case 5n: ty_eq(a, rational_parts_type(2n)) && ty_eq(b, TRat{})
    case 6n: True{}
    case 7n: ty_eq(a, TRat{}) && ty_eq(b, rational_parts_type(1n))
    case 11n: ty_eq(a, Prod{TBool{}, Prod{TBool{}, TBool{}}}) && ty_eq(b, Prod{TBool{}, TBool{}})
    case 12n: ty_eq(a, Prod{THQ{}, THQ{}}) && ty_eq(b, THQ{})
    case 13n: ty_eq(a, Prod{THQ{}, THQ{}}) && ty_eq(b, THQ{})
    case 14n:
      match a:
        case Prod{+w1, Prod{+w2, TBool{}}}:
          (ty_eq(w1, w2) && (ty_eq(b, Prod{w1, TBool{}}) || ty_eq(b, w1))) && is_bounded_word(16n, w1)
        case Prod{+w1, TBool{}}:
          (ty_eq(b, Prod{w1, TBool{}}) || ty_eq(b, w1)) && is_bounded_word(16n, w1)
        case _: False{}
    case 8n: ty_eq(a, Prod{b, b})
    case 9n:
      match a:
        case Prod{Sum{x, y}, z}: ty_eq(z, Prod{b, b})
        case _: False{}
    case _: False{}

def source_ok(+h: Header, src: Source) -> Bool:
  match src:
    case One{}: ty_eq(header_cod(h), TUnit{})
    case Literal{v}: inhabits(v, header_cod(h))
    case Wire{}: ty_eq(header_dom(h), header_cod(h))
    case Input{id}: positive_port(id, header_dom(h), header_cod(h))

def negative_ok(+h: Header, cut: Negative) -> Bool:
  match cut:
    case Refusal{code}: True{}
    case Refutation{port, t}: Nat.is_eq(port, 10n) && ty_eq(header_dom(h), t)

# Pool nodes keep only local operands and their ordered child indices.
# Fully comparing each key works even with adversarial hash collisions.
type Cell is Data:
  Entry{key: Bits, node: DAG, sig: Header, index: Nat, free: Nat}

type Link is Data:
  Link{wire: Nat, pool: Nat, sig: Header, closed: Bool}

# The search tree orders serialized keys, never the children of a circuit.
# Equal keys have equal length and agree at every bit. Rotations preserve
# pool addresses and bound lookup depth independently of insertion order.
type Keys is Data:
  EmptyKeys{}
  KeyNode{height: Nat, key: Bits, index: Nat, left: Keys, right: Keys}

def compare_keys(a: Bits, b: Bits) -> Cmp:
  match a b:
    case Nil{} Nil{}: EQ{}
    case Nil{} Con{x, t}: LT{}
    case Con{x, t} Nil{}: GT{}
    case Con{False{}, x} Con{True{}, y}: LT{}
    case Con{True{}, x} Con{False{}, y}: GT{}
    case Con{False{}, x} Con{False{}, y}: compare_keys(x, y)
    case Con{True{}, x} Con{True{}, y}: compare_keys(x, y)

def key_height(tree: Keys) -> Nat:
  match tree:
    case EmptyKeys{}: 0n
    case KeyNode{h, k, i, l, r}: h

def key_node(key: Bits, id: Nat, +left: Keys, +right: Keys) -> Keys:
  KeyNode{1n+Nat.max(key_height(left), key_height(right)), key, id, left, right}

def rotate_left(+tree: Keys) -> Keys:
  match tree:
    case KeyNode{h, a, i, left, KeyNode{j, b, k, middle, right}}: key_node(b, k, key_node(a, i, left, middle), right)
    case _: tree

def rotate_right(+tree: Keys) -> Keys:
  match tree:
    case KeyNode{h, a, i, KeyNode{j, b, k, left, middle}, right}: key_node(b, k, left, key_node(a, i, middle, right))
    case _: tree

def lean_left(+tree: Keys) -> Bool:
  match tree:
    case EmptyKeys{}: False{}
    case KeyNode{h, k, i, l, r}: Nat.is_gt(key_height(l), key_height(r))

def lean_right(tree: Keys) -> Bool:
  match tree:
    case EmptyKeys{}: False{}
    case KeyNode{h, k, i, l, r}: Nat.is_gt(key_height(r), key_height(l))

def balance_keys(+key: Bits, +id: Nat, +left: Keys, +right: Keys, high_left: Bool, high_right: Bool) -> Keys:
  match high_left high_right:
    case True{} _:
      pivot = Bool.pick(Keys, lean_right(left), rotate_left(left), left)
      rotate_right(key_node(key, id, pivot, right))
    case False{} True{}:
      pivot = Bool.pick(Keys, lean_left(right), rotate_right(right), right)
      rotate_left(key_node(key, id, left, pivot))
    case False{} False{}: key_node(key, id, left, right)

def rebalance(key: Bits, id: Nat, +l: Keys, +r: Keys) -> Keys:
  +hl = key_height(l)
  +hr = key_height(r)
  balance_keys(key, id, l, r, Nat.is_gt(hl, 1n+hr), Nat.is_gt(hr, 1n+hl))

def ordered(-A: Type, cmp: Cmp, l: Unit -> A, e: Unit -> A, r: Unit -> A) -> A:
  match cmp:
    case LT{}: l(Unit{})
    case EQ{}: e(Unit{})
    case GT{}: r(Unit{})

def find_key(tree: Keys, +key: Bits) -> Maybe<&2, Nat>:
  match tree:
    case EmptyKeys{}: None{}
    case KeyNode{h, k, i, left, right}:
      ordered(Maybe<&2, Nat>, compare_keys(key, k), u => find_key(left, key), u => Some{i}, u => find_key(right, key))

def add_key(+tree: Keys, +key: Bits, +id: Nat) -> Keys:
  match tree:
    case EmptyKeys{}: key_node(key, id, EmptyKeys{}, EmptyKeys{})
    case KeyNode{h, k, i, l, r}:
      ordered(Keys, compare_keys(key, k), u => rebalance(k, i, add_key(l, key, id), r), u => tree, u => rebalance(k, i, l, add_key(r, key, id)))

type Arena is Data:
  Arena{cells: List<&2, Cell>, size: Nat, visible: List<&2, Link>, next: Nat, keys: Keys}

type Address is Data:
  At{index: Nat, sig: Header}

def Built(-A: Data) -> Data:
  Sigma<&2, &2, A, x => Arena>

def Builder(-A: Data) -> Type:
  Arena -> Result<&2, &2, Unit, Built(A)>

def Builder.pure(-A: Data, x: A) -> Builder(A):
  s => Done{(x, s)}

def Builder.next(-A: Data, -B: Data, r: Result<&2, &2, Unit, Built(A)>, k: A -> Builder(B)) -> Result<&2, &2, Unit, Built(B)>:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{x, s}}: k(x)(s)

def Builder.bind(-A: Data, -B: Data, p: Builder(A), k: A -> Builder(B)) -> Builder(B):
  s => Builder.next(A, B, p(s), k)

def branch(-A: Type, ok: Bool, yes: Unit -> A, no: Unit -> A) -> A:
  match ok:
    case True{}: yes(Unit{})
    case False{}: no(Unit{})

def cell_at(+cells: List<&2, Cell>, +i: Nat) -> Maybe<&2, Cell>:
  match cells:
    case Nil{}: None{}
    case Con{Entry{k, g, h, newest, f}, rest}:
      branch(Maybe<&2, Cell>, Nat.is_le(i, newest), u => List.get(&2, Cell, cells, Nat.sub(newest, i)), u => None{})

def demand(r: Maybe<&2, Cell>) -> Nat:
  match r:
    case None{}: 0n
    case Some{Entry{k, g, h, i, f}}: f

def node_demand(g: DAG, +cells: List<&2, Cell>) -> Nat:
  match g:
    case Lift{ParamRef{h, i}}: 1n+i
    case Tensor{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}: Nat.max(demand(cell_at(cells, i)), demand(cell_at(cells, j)))
    case Compose{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}: Nat.max(demand(cell_at(cells, i)), demand(cell_at(cells, j)))
    case Lift{Bind{h, ts, Lift{ShareRef{i}}}}: Nat.sub(demand(cell_at(cells, i)), List.length(&2, Ty, ts))
    case Lift{Raise{h, n, Lift{ShareRef{i}}}}: demand(cell_at(cells, i))
    case Stage{h, s, e, Lift{ShareRef{i}}}: demand(cell_at(cells, i))
    case _: 0n

def insert_cell(hit: Maybe<&2, Nat>, +key: Bits, +g: DAG, +h: Header, +cells: List<&2, Cell>, +size: Nat, refs: List<&2, Link>, next: Nat,
    keys: Keys) -> Result<&2, &2, Unit, Built(Address)>:
  match hit:
    case None{}:
      Bool.pick(Result<&2, &2, Unit, Built(Address)>, Nat.is_lt(size, 65536n), Done{(At{size, h}, Arena{Entry{key, g, h, size, node_demand(g,
          cells)} <> cells, 1n+size, refs, next, add_key(keys, key, size)})}, Fail{Unit{}})
    case Some{i}:
      Done{(At{i, h}, Arena{cells, size, refs, next, keys})}

def metadata_ok(n: Nat) -> Bool:
  Nat.is_le(n, 131070n)

def type_metadata(t: Ty) -> Bool:
  match t:
    case Prod{a, b}: type_metadata(a) && type_metadata(b)
    case Sum{a, b}: type_metadata(a) && type_metadata(b)
    case Fun{a, b}: type_metadata(a) && type_metadata(b)
    case Vec{n, a}: metadata_ok(n) && type_metadata(a)
    case Port{i}: Nat.is_le(i,10n)
    case _: True{}

def signature_metadata(h: Header) -> Bool:
  match h:
    case Sig{u, s, a, b}: (metadata_ok(u) && metadata_ok(s)) && (type_metadata(a) && type_metadata(b))

def operand_metadata(g: DAG) -> Bool:
  match g:
    case Top0{h, Input{i}}: metadata_ok(i)
    case Bot{h, Refusal{c}}: metadata_ok(c)
    case Bot{h, Refutation{p, t}}: metadata_ok(p) && type_metadata(t)
    case Lift{Raise{h, n, x}}: metadata_ok(n)
    case Lift{Bind{h, +ts, x}}: metadata_ok(List.length(&2, Ty, ts)) && List.all(~&2, ~Ty, ~type_metadata, ts)
    case Lift{ParamRef{h, i}}: metadata_ok(i)
    case Stage{h, n, e, x}: metadata_ok(n) && metadata_ok(e)
    case _: True{}

def store_checked(ok: Bool, +g: DAG, h: Header, s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match ok s:
    case False{} _: Fail{Unit{}}
    case True{} Arena{+cells, size, refs, next, +keys}:
      +key = pack(visit(g, []))
      insert_cell(find_key(keys, key), key, g, h, cells, size, refs, next, keys)

def store_cell(ok: Bool, +g: DAG, +h: Header) -> Builder(Address):
  store_checked((ok && signature_metadata(h)) && operand_metadata(g), g, h)

def edge(i: Nat) -> DAG:
  Lift{ShareRef{i}}

def store_tensor(+h: Header, l: Address, r: Address) -> Builder(Address):
  match l r:
    case At{i, a} At{j, b}:
      store_cell(tensor_ok(h, a, b), Tensor{h, edge(i), edge(j)}, h)

def store_compose(+h: Header, l: Address, r: Address) -> Builder(Address):
  match l r:
    case At{i, a} At{j, b}:
      store_cell(compose_ok(h, a, b), Compose{h, edge(i), edge(j)}, h)

def store_raise(+h: Header, +n: Nat, a: Address) -> Builder(Address):
  match a:
    case At{i, c}: store_cell(raise_ok(h, n, c), Lift{Raise{h, n, edge(i)}}, h)

def store_stage(+h: Header, +n: Nat, e: Nat, a: Address) -> Builder(Address):
  match a:
    case At{i, c}: store_cell(stage_ok(h, n, c), Stage{h, n, e, edge(i)}, h)

def store_bind(+h: Header, +ts: List<&2, Ty>, a: Address) -> Builder(Address):
  match a:
    case At{i, c}: store_cell(bind_ok(h, ts, c), Lift{Bind{h, ts, edge(i)}}, h)

def resolve_link(refs: List<&2, Link>, +id: Nat) -> Maybe<&2, Address>:
  match refs:
    case Nil{}: None{}
    case Con{Link{w, i, h, closed}, tail}:
      branch(Maybe<&2, Address>, Nat.is_eq(w, id), u => Some{At{i, h}}, u => resolve_link(tail, id))

def require_link(hit: Maybe<&2, Address>, s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match hit:
    case None{}: Fail{Unit{}}
    case Some{a}: Done{(a, s)}

def resolve(id: Nat, +s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match s:
    case Arena{cells, size, refs, next, keys}: require_link(resolve_link(refs, id), s)

def reserve(s: Arena) -> Result<&2, &2, Unit, Built(Nat)>:
  match s:
    case Arena{cells, size, refs, +next, keys}: Done{(next, Arena{cells, size, refs, 1n+next, keys})}

def publish_ref(w: Nat, +addr: Address, s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match addr s:
    case At{+i, h} Arena{+cells, size, refs, next, +keys}:
      Done{(addr, Arena{cells, size, Link{w, i, h, Nat.is_eq(demand(cell_at(cells, i)), 0n)} <> refs, next, keys})}

def inherit_closed(refs: List<&2, Link>) -> List<&2, Link>:
  match refs:
    case Nil{}: []
    case Con{Link{w, i, h, True{}}, rest}: Link{w, i, h, True{}} <> inherit_closed(rest)
    case Con{l, rest}: inherit_closed(rest)

def export_closed(+refs: List<&2, Link>, +start: Nat, +outer: List<&2, Link>) -> List<&2, Link>:
  match refs:
    case Nil{}: outer
    case Con{Link{+w, i, h, True{}}, rest}:
      branch(List<&2, Link>, Nat.is_le(start, w), u => Link{w, i, h, True{}} <> export_closed(rest, start, outer), u => export_closed(rest,
          start, outer))
    case Con{l, rest}: export_closed(rest, start, outer)

def leave_scope(r: Result<&2, &2, Unit, Built(Address)>, start: Nat, refs: List<&2, Link>) -> Result<&2, &2, Unit, Built(Address)>:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{x, Arena{cells, size, local, next, keys}}}: Done{(x, Arena{cells, size, export_closed(local, start, refs), next, keys})}

def scoped(body: Builder(Address), s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match s:
    case Arena{cells, size, +refs, +next, keys}:
      leave_scope(body(Arena{cells, size, inherit_closed(refs), next, keys}), next, refs)

def index_graph(+g: DAG, +params: List<&2, Ty>) -> Builder(Address):
  match g:
    case Top0{h, x}: store_cell(source_ok(h, x), g, h)
    case Bot{h, c}: store_cell(negative_ok(h, c), g, h)
    case Tensor{h, l, r}:
      do Builder<Address>:
        a : Address <- index_graph(l, params)
        b : Address <- index_graph(r, params)
        store_tensor(h, a, b)
    case Compose{h, l, r}:
      do Builder<Address>:
        a : Address <- index_graph(l, params)
        b : Address <- index_graph(r, params)
        store_compose(h, a, b)
    case Lift{Raise{h, n, x}}:
      Builder.bind(Address, Address, index_graph(x, params), store_raise(h, n))
    case Stage{h, n, e, x}:
      Builder.bind(Address, Address, index_graph(x, params), store_stage(h, n, e))
    case Lift{Bind{h, ts, x}}:
      extended = List.append(&2, Ty, List.reverse(&2, Ty, ts), params)
      Builder.bind(Address, Address, scoped(index_graph(x, extended)), store_bind(h, ts))
    case Lift{ParamRef{h, i}}:
      store_cell(param_ok(h, List.get(&2, Ty, params, i)), g, h)
    case Lift{ShareRef{i}}:
      s => resolve(i, s)
    case Lift{ShareDef{x}}:
      do Builder<Address>:
        id : Nat <- reserve
        a : Address <- index_graph(x, params)
        publish_ref(id, a)
type Use is Data:
  Use{index: Nat, many: Bool}

def bump(uses: List<&2, Use>, +id: Nat) -> List<&2, Use>:
  match uses:
    case Nil{}: [Use{id, False{}}]
    case Con{Use{+i, +many}, +rest}:
      branch(List<&2, Use>, Nat.is_eq(i, id), u => Use{i, True{}} <> rest, u => Use{i, many} <> bump(rest, id))

def count_of(uses: List<&2, Use>, +id: Nat) -> Maybe<&2, Bool>:
  match uses:
    case Nil{}: None{}
    case Con{Use{i, m}, t}: branch(Maybe<&2, Bool>, Nat.is_eq(i, id), u => Some{m}, u => count_of(t, id))

# The contextual pool already separates terms that depend on different frames.
def count_edges(g: DAG, counts: List<&2, Use>) -> List<&2, Use>:
  match g:
    case Tensor{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}: bump(bump(counts, i), j)
    case Compose{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}: bump(bump(counts, i), j)
    case Lift{Raise{h, n, Lift{ShareRef{i}}}}: bump(counts, i)
    case Lift{Bind{h, ts, Lift{ShareRef{i}}}}: bump(counts, i)
    case Stage{h, s, e, Lift{ShareRef{i}}}: bump(counts, i)
    case _: counts

def count_reachable(seen: Maybe<&2, Bool>, g: DAG, uses: List<&2, Use>) -> List<&2, Use>:
  match seen:
    case None{}: uses
    case Some{x}: count_edges(g, uses)

# Pool indices increase after the children. Visiting cells in reverse index
# order counts every incoming edge of each reachable distinct parent once.
def census(cells: List<&2, Cell>, +uses: List<&2, Use>) -> List<&2, Use>:
  match cells:
    case Nil{}: uses
    case Con{Entry{k, g, h, i, free}, rest}: census(rest, count_reachable(count_of(uses, i), g, uses))

type Label is Data:
  Label{pool: Nat, wire: Nat}

type Names is Data:
  Names{defs: List<&2, Label>, next: Nat}

def lookup_name(defs: List<&2, Label>, +i: Nat) -> Maybe<&2, Nat>:
  match defs:
    case Nil{}: None{}
    case Con{Label{k, w}, t}: branch(Maybe<&2, Nat>, Nat.is_eq(i, k), u => Some{w}, u => lookup_name(t, i))

def select_node(r: Maybe<&2, Cell>) -> Maybe<&2, DAG>:
  match r:
    case None{}: None{}
    case Some{Entry{k, g, h, i, f}}: Some{g}

def lookup_cell(cells: List<&2, Cell>, i: Nat) -> Maybe<&2, DAG>:
  select_node(cell_at(cells, i))

def Emitted() -> Type:
  Result<&2, &1, Unit, DAG & Names>

def Emit() -> Type:
  Names -> Emitted

def emit_map(r: Emitted, f: DAG -> DAG) -> Emitted:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{x, s}}: Done{(f(x), s)}

def emit_pair(r: Emitted, right: Emit, f: DAG -> DAG -> DAG) -> Emitted:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{x, s}}: emit_map(right(s), f(x))

def seal_name(r: Emitted, id: Nat, w: Nat) -> Emitted:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{x, Names{defs, n}}}: Done{(Lift{ShareDef{x}}, Names{Label{id, w} <> defs, n})}

def label_occurrence(many: Maybe<&2, Bool>, existing: Maybe<&2, Nat>, id: Nat, body: Emit, +s: Names) -> Emitted:
  match many existing s:
    case None{} _ _: Fail{Unit{}}
    case Some{False{}} _ _: body(s)
    case Some{True{}} Some{w} _: Done{(edge(w), s)}
    case Some{True{}} None{} Names{defs, +w}: seal_name(body(Names{defs, 1n+w}), id, w)

def emit_node(found: Maybe<&2, DAG>, child1: Nat -> Emit, child2: Nat -> Emit, s: Names) -> Emitted:
  match found:
    case None{}: Fail{Unit{}}
    case Some{Tensor{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}}: emit_pair(child1(i)(s), child2(j), l => r => Tensor{h, l, r})
    case Some{Compose{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}}: emit_pair(child1(i)(s), child2(j), l => r => Compose{h, l, r})
    case Some{Lift{Raise{h, n, Lift{ShareRef{i}}}}}: emit_map(child1(i)(s), x => Lift{Raise{h, n, x}})
    case Some{Stage{h, n, e, Lift{ShareRef{i}}}}: emit_map(child1(i)(s), x => Stage{h, n, e, x})
    case Some{Lift{Bind{h, ts, Lift{ShareRef{i}}}}}: emit_map(child1(i)(s), x => Lift{Bind{h, ts, x}})
    case Some{g}: Done{(g, s)}

def emit_index(+fuel: Nat, +cells: List<&2, Cell>, +counts: List<&2, Use>, +id: Nat, +s: Names) -> Emitted:
  match fuel s:
    case 0n _: Fail{Unit{}}
    case 1n+d Names{defs, next}:
      body = {state => emit_node(lookup_cell(cells, id), i => ns => emit_index(d, cells, counts, i, ns), i => ns => emit_index(d, cells,
          counts, i, ns), state) : Emit}
      label_occurrence(count_of(counts, id), lookup_name(defs, id), id, body, s)

def emitted_graph(r: Emitted) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{+g, s}}: same_frame(g, Nat.is_le(root_length(g), 33554430n))

# A closed structural node is shared across lexical regions. An open node
# can share only with occurrences in the same frame. The second pool makes
# those different keys explicit before counting unique incoming edges.
def index_of(a: Address) -> DAG:
  match a:
    case At{i, h}: edge(i)

def specialize_children(g: DAG, left: Nat -> Builder(Address), right: Nat -> Builder(Address), bound: Nat -> Builder(Address)) -> Builder(DAG):
  match g:
    case Tensor{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}:
      do Builder<DAG>:
        a : Address <- left(i)
        b : Address <- right(j)
        return Tensor{h, index_of(a), index_of(b)}
    case Compose{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}:
      do Builder<DAG>:
        a : Address <- left(i)
        b : Address <- right(j)
        return Compose{h, index_of(a), index_of(b)}
    case Lift{Raise{h, n, Lift{ShareRef{i}}}}:
      do Builder<DAG>:
        a : Address <- left(i)
        return Lift{Raise{h, n, index_of(a)}}
    case Lift{Bind{h, ts, Lift{ShareRef{i}}}}:
      do Builder<DAG>:
        a : Address <- bound(i)
        return Lift{Bind{h, ts, index_of(a)}}
    case Stage{h, t, e, Lift{ShareRef{i}}}:
      do Builder<DAG>:
        a : Address <- left(i)
        return Stage{h, t, e, index_of(a)}
    case other: Builder.pure(DAG, other)

def save_context(key: Bits, h: Header, g: DAG, s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match s:
    case Arena{cells, size, refs, next, keys}: insert_cell(None{}, key, g, h, cells, size, refs, next, keys)

def use_context(hit: Maybe<&2, Nat>, key: Bits, h: Header, node: Builder(DAG), s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match hit:
    case Some{i}: Done{(At{i, h}, s)}
    case None{}: Builder.bind(DAG, Address, node, save_context(key, h))(s)

def find_context(+key: Bits, h: Header, node: Builder(DAG), +s: Arena) -> Result<&2, &2, Unit, Built(Address)>:
  match s:
    case Arena{cells, size, refs, next, keys}: use_context(find_key(keys, key), key, h, node, s)

def context_cell(c: Maybe<&2, Cell>, scope: Nat, left: Nat -> Builder(Address), right: Nat -> Builder(Address),
    bound: Nat -> Builder(Address)) -> Builder(Address):
  match c:
    case None{}: s => Fail{Unit{}}
    case Some{Entry{k, g, h, i, free}}:
      region = Bool.pick(Nat, Nat.is_eq(free, 0n), 0n, scope)
      key = nat_put(i, nat_put(region, []))
      s => find_context(key, h, specialize_children(g, left, right, bound), s)

def context_index(+depth: Nat, +cells: List<&2, Cell>, +scope: Nat, id: Nat) -> Builder(Address):
  match depth:
    case 0n: s => Fail{Unit{}}
    case 1n+d:
      context_cell(cell_at(cells, id), scope, i => context_index(d, cells, scope, i), i => context_index(d, cells, scope, i),
          i => Builder.bind(Nat, Address, reserve, fresh => context_index(d, cells, fresh, i)))

def numbered_root(r: Result<&2, &2, Unit, Built(Address)>) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{At{+i, h}, Arena{+cells, n, links, next, keys}}}:
      emitted_graph(emit_index(n, cells, census(cells, [Use{i, False{}}]), i, Names{[], 0n}))

def canonical_root(r: Result<&2, &2, Unit, Built(Address)>) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Fail{e}: Fail{e}
    case Done{Tuple{At{i, h}, Arena{cells, n, refs, next, keys}}}:
      numbered_root(context_index(n, cells, 0n, i)(Arena{[], 0n, [], 1n, EmptyKeys{}}))

# Executable reader obligations. The proof interprets the same tree as
# conjunctions of exact field-width, literal-shape and recursion witnesses.
type CodecCheck is Data:
  Trivial{}
  Impossible{}
  Test{value: Bool}
  Both{left: CodecCheck, right: CodecCheck}

def passes(check: CodecCheck) -> Bool:
  match check:
    case Trivial{}: True{}
    case Impossible{}: False{}
    case Test{b}: b
    case Both{a, b}: passes(a) && passes(b)

def field_check(n: Nat) -> CodecCheck:
  Test{fits_width(operand(n), 16n)}

def ty_checks(depth: Nat, t: Ty) -> CodecCheck:
  match depth t:
    case 0n _: Impossible{}
    case 1n+ +d Prod{x, y}: Both{ty_checks(d, x), ty_checks(d, y)}
    case 1n+ +d Sum{x, y}: Both{ty_checks(d, x), ty_checks(d, y)}
    case 1n+ +d Fun{x, y}: Both{ty_checks(d, x), ty_checks(d, y)}
    case 1n+ +d Vec{n, x}: Both{field_check(n), ty_checks(d, x)}
    case 1n+ +d Port{n}: field_check(n)
    case 1n+ +d _: Trivial{}

def header_checks(+depth: Nat, h: Header) -> CodecCheck:
  match h:
    case Sig{u, s, a, b}: Both{field_check(u), Both{field_check(s), Both{ty_checks(depth, a), ty_checks(depth, b)}}}

def value_checks(+v: Value, +t: Ty, repeated: Bool) -> CodecCheck:
  match v t repeated:
    case VNil{} _ True{}: Trivial{}
    case VCons{x, xs} +item True{}: Both{value_checks(x, item, False{}), value_checks(xs, item, True{})}
    case VNil{} Vec{n, +item} False{}: Both{field_check(vec_len(v)), Both{Test{Nat.is_le(vec_len(v), n)}, value_checks(v, item, True{})}}
    case VCons{x, xs} Vec{n, +item} False{}: Both{field_check(vec_len(v)), Both{Test{Nat.is_le(vec_len(v), n)}, value_checks(v, item, True{})}}
    case VUnit{} TUnit{} False{}: Trivial{}
    case VBool{x} TBool{} False{}: Trivial{}
    case VByte{x} TByte{} False{}: Trivial{}
    case VNat{x} TNat{} False{}: Trivial{}
    case VInt{x} TInt{} False{}: Trivial{}
    case VRat{x} TRat{} False{}: Trivial{}
    case VHQ{w, x, y, z} THQ{} False{}: Trivial{}
    case VPair{x, y} Prod{a, b} False{}: Both{value_checks(x, a, False{}), value_checks(y, b, False{})}
    case VLeft{x} Sum{a, b} False{}: value_checks(x, a, False{})
    case VRight{x} Sum{a, b} False{}: value_checks(x, b, False{})
    case _ _ _: Impossible{}

def types_checks(+depth: Nat, ts: List<&2, Ty>) -> CodecCheck:
  match ts:
    case Nil{}: Trivial{}
    case Con{t, xs}: Both{ty_checks(depth, t), types_checks(depth, xs)}

def graph_checks(depth: Nat, +g: DAG) -> CodecCheck:
  match depth g:
    case 0n _: Impossible{}
    case 1n+ +d Top0{h, One{}}: header_checks(1n+d, h)
    case 1n+ +d Top0{+h, Literal{v}}: Both{header_checks(1n+d, h), value_checks(v, header_cod(h), False{})}
    case 1n+ +d Top0{h, Input{i}}: Both{header_checks(1n+d, h), field_check(i)}
    case 1n+ +d Top0{h, Wire{}}: header_checks(1n+d, h)
    case 1n+ +d Bot{h, Refusal{i}}: Both{header_checks(1n+d, h), field_check(i)}
    case 1n+ +d Bot{h, Refutation{i, t}}: Both{header_checks(1n+d, h), Both{field_check(i), ty_checks(1n+d, t)}}
    case 1n+ +d Tensor{h, l, r}: Both{header_checks(1n+d, h), Both{graph_checks(d, l), graph_checks(d, r)}}
    case 1n+ +d Compose{h, l, r}: Both{header_checks(1n+d, h), Both{graph_checks(d, l), graph_checks(d, r)}}
    case 1n+ +d Lift{Raise{h, n, x}}: Both{header_checks(1n+d, h), Both{field_check(n), graph_checks(d, x)}}
    case 1n+ +d Lift{Bind{h, +ts, x}}: Both{header_checks(1n+d, h), Both{field_check(List.length(&2, Ty, ts)), Both{types_checks(1n+d, ts), graph_checks(d, x)}}}
    case 1n+ +d Lift{ParamRef{h, i}}: Both{header_checks(1n+d, h), field_check(i)}
    case 1n+ +d Lift{ShareDef{x}}: graph_checks(d, x)
    case 1n+ +d Lift{ShareRef{i}}: field_check(i)
    case 1n+ +d Stage{h, n, e, x}: Both{header_checks(1n+d, h), Both{field_check(n), Both{field_check(e), graph_checks(d, x)}}}

# Evidence is an exhibited value or outer constructor. A port ID locates
# a supplied witness. The test inspects only that witness and the input.
type Pattern is Data:
  EqualTo{value: Value}
  RepeatedField{}
  BoolAlternatives{}
  SumAlternatives{}
  HQFields{}
  HQValue{}
  FullAddBit{}
  HQMul{}
  HQAdd{}
  CarryFold{}
  RationalParts{width: Nat}
  BuildFraction{width: Nat}
  OnFalse{}
  OnTrue{}
  OnLeft{}
  OnRight{}
  OnPair{}
  OnNil{}
  OnCons{}

type Binding is Data:
  Supplied{id: Nat, kind: Ty, value: Value}
  Exhibit{id: Nat, domain: Ty, codomain: Ty, pattern: Pattern}
  Schema{id: Nat, pattern: Pattern}

type Grant is Data:
  Successor{source: Nat, target: Nat, envelope: Nat}

type Env is Data:
  Env{ports: List<&2, Binding>, grants: List<&2, Grant>}

def release_pattern(id: Nat, p: Pattern) -> Bool:
  match id p:
    case 0n BoolAlternatives{}: True{}
    case 1n RationalParts{2n}: True{}
    case 2n BuildFraction{5n}: True{}
    case 3n HQFields{}: True{}
    case 4n HQValue{}: True{}
    case 5n BuildFraction{2n}: True{}
    case 7n RationalParts{1n}: True{}
    case 8n RepeatedField{}: True{}
    case 9n SumAlternatives{}: True{}
    case 10n EqualTo{x}: True{}
    case 11n FullAddBit{}: True{}
    case 12n HQMul{}: True{}
    case 13n HQAdd{}: True{}
    case 14n CarryFold{}: True{}
    case _ _: False{}

# The commitment is the immutable structural preimage. It includes the
# arena resolving every captured closure, the grant environment, the child
# address, lexical frame and input. Sealing shares these immutable records.
type StageCommitment is Data:
  Snapshot{source: Nat, cells: List<&2, Cell>, child: Nat, env: Env, frame: List<&2, Value>, input: Value}

type StageSealResult is Data:
  Sealed{commitment: StageCommitment, target: Nat, successor_envelope: Nat}

type SealTrace is Data:
  SingleSeal{seal: StageSealResult}
  InOrder{first: SealTrace, second: SealTrace}

type Fault is Data:
  StageOutput{seals: SealTrace, value: Value}
  StageFailure{seals: SealTrace, cause: Fault}
  OutOfFuel{}
  BudgetOverflow{}
  InvalidGraph{}
  BadArgument{}
  MissingPort{id: Nat}
  Refused{code: Nat}
  Refuted{id: Nat}
  EqCut{id: Nat}
  NoSuccessor{target: Nat, envelope: Nat}
  BadParameter{index: Nat}

type EvalResult is Data:
  Ok{val: Value, energy_bill: Nat}
  Cut{code: Fault, energy_bill: Nat}

type Work is Data:
  Meter{outcome: EvalResult, unused: Nat}
  Transition{seals: SealTrace, outcome: EvalResult, unused: Nat}

def add_charge(amount: Nat, r: EvalResult) -> EvalResult:
  match r:
    case Ok{x, bill}: Ok{x, Nat.add(bill, amount)}
    case Cut{c, bill}: Cut{c, Nat.add(bill, amount)}

def charged(amount: Nat, w: Work) -> Work:
  match w:
    case Meter{r, n}: Meter{add_charge(amount, r), n}
    case Transition{s, r, n}: Transition{s, add_charge(amount, r), n}

# The value-only compatibility API exposes transitions at its typed boundary.
# request preserves the successor value and receipts for stage-aware callers.
def settle(w: Work) -> EvalResult:
  match w:
    case Meter{Ok{x, bill}, n}: Ok{x, 1n+bill}
    case Meter{Cut{c, bill}, n}: Cut{c, 1n+bill}
    case Transition{s, Ok{v, bill}, n}: Cut{StageOutput{s, v}, 1n+bill}
    case Transition{s, Cut{c, bill}, n}: Cut{StageFailure{s, c}, 1n+bill}

def port_answer(valid: Bool, id: Nat, v: Value) -> EvalResult:
  match valid:
    case True{}: Ok{v, 1n}
    case False{}: Cut{MissingPort{id}, 1n}

def value_same(a: Value, b: Value) -> Bool:
  bits_eq(value_put(a, False{}, []), value_put(b, False{}, []))

def coordinates(w: Rational, x: Rational, y: Rational, z: Rational) -> Value:
  VPair{VRat{w}, VPair{VRat{x}, VPair{VRat{y}, VRat{z}}}}

def mag_digits(width: Nat, m: HQ.Mag) -> Value:
  match width m:
    case 0n _: VUnit{}
    case 1n+k HQ.End{}: VPair{VBool{False{}}, mag_digits(k, HQ.End{})}
    case 1n+k HQ.Bit{bit, t}: VPair{VBool{bit}, mag_digits(k, t)}

def signed_negative(x: Signed) -> Bool:
  match x:
    case Neg{m}: True{}
    case _: False{}

def expose_fraction(q: Rational, +width: Nat, cod: Ty, id: Nat) -> EvalResult:
  match q:
    case Fraction{+x, d}:
      +a = signed_mag(x)
      +b = positive_mag(d)
      branch(EvalResult, HQ.mag_valid(width, a) && HQ.mag_valid(width, b), u => port_answer(ty_eq(cod, rational_parts_type(width)), id,
          VPair{VBool{signed_negative(x)}, VPair{mag_digits(width, a), mag_digits(width, b)}}), u => Cut{BudgetOverflow{}, 1n})

def digits_mag(v: Value) -> HQ.Mag:
  match v:
    case VPair{VBool{x}, t}: HQ.bit(x, digits_mag(t))
    case _: HQ.End{}

# A positive magnitude's leading one is implicit in UInt.
def positive_bits(m: HQ.Mag) -> UInt:
  match m:
    case HQ.Bit{False{}, HQ.Bit{x, t}}: LowZero{positive_bits(HQ.Bit{x, t})}
    case HQ.Bit{True{}, HQ.Bit{x, t}}: LowOne{positive_bits(HQ.Bit{x, t})}
    case _: End{}

def signed_bits(negative: Bool, +m: HQ.Mag) -> Signed:
  match m:
    case HQ.End{}: Zed{}
    case HQ.Bit{x, t}: Bool.pick(Signed, negative, Neg{positive_bits(m)}, Pos{positive_bits(m)})

def build_fraction(negative: Bool, n: HQ.Mag, +d: HQ.Mag, width: Nat, a: Ty, b: Ty, +id: Nat) -> EvalResult:
  match d:
    case HQ.End{}: Cut{EqCut{id}, 1n}
    case HQ.Bit{x, xs}:
      +q = {Fraction{signed_bits(negative, n), positive_bits(d)} : Rational}
      port_answer((ty_eq(a, rational_parts_type(width)) && ty_eq(b, TRat{})) && reduced(q), id, VRat{q})

def digit_value(+a: Bool, +b: Bool, +c: Bool) -> Value:
  parity = Bool.xor(Bool.xor(a, b), c)
  majority = (a && b) || (c && (a || b))
  VPair{VBool{parity}, VBool{majority}}

def exact_coordinate(q: Rational) -> HQ.Rat:
  Fraction{+s,d} = q
  HQ.rat_from_parts(signed_negative(s),signed_mag(s),positive_mag(d))

def exact_vector(v: Value) -> HQ.HQ:
  match v:
    case VHQ{w,x,y,z}: HQ.HQ{exact_coordinate(w),exact_coordinate(x),exact_coordinate(y),exact_coordinate(z)}
    case _: HQ.failed_hq(HQ.BadPayload{})

def ratio_parts(s: Bool,n: HQ.Mag,d: HQ.Mag) -> Rational:
  Fraction{signed_bits(s,n),positive_bits(d)}

def exact_answer(q: HQ.HQ) -> EvalResult:
  match q:
    case HQ.HQ{HQ.Frac{a,w,d},HQ.Frac{b,x,e},HQ.Frac{c,y,f},HQ.Frac{h,z,g}}:
      Ok{VHQ{ratio_parts(a,w,d),ratio_parts(b,x,e),ratio_parts(c,y,f),ratio_parts(h,z,g)},1n}
    case _: Cut{BudgetOverflow{},1n}

def vector_operation(op: HQ.HQ -> HQ.HQ -> HQ.HQ,l: Value,r: Value,cod: Ty,id: Nat) -> EvalResult:
  match cod:
    case THQ{}: exact_answer(op(exact_vector(l),exact_vector(r)))
    case _: Cut{MissingPort{id},1n}

type CarryOut is Data:
  CarryOut{word: Value, carry: Bool}

def carry_fold_finish(bit: Bool, next: Maybe<&2, CarryOut>) -> Maybe<&2, CarryOut>:
  match next:
    case None{}: None{}
    case Some{CarryOut{rest, cout}}: Some{CarryOut{VPair{VBool{bit}, rest}, cout}}

def carry_fold_bits(fuel: Nat, a: Value, b: Value, +cin: Bool) -> Maybe<&2, CarryOut>:
  match fuel a b:
    case _ VUnit{} VUnit{}: Some{CarryOut{VUnit{}, cin}}
    case 1n+k VPair{VBool{+x}, xs} VPair{VBool{+y}, ys}:
      parity = Bool.xor(Bool.xor(x, y), cin)
      majority = (x && y) || (cin && (x || y))
      carry_fold_finish(parity, carry_fold_bits(k, xs, ys, majority))
    case _ _ _: None{}

def carry_fold_inc(fuel: Nat, b: Value, +cin: Bool) -> Maybe<&2, CarryOut>:
  match fuel b:
    case _ VUnit{}: Some{CarryOut{VUnit{}, cin}}
    case 1n+k VPair{VBool{+y}, ys}:
      parity = Bool.xor(y, cin)
      majority = y && cin
      carry_fold_finish(parity, carry_fold_inc(k, ys, majority))
    case _ _: None{}

def carry_fold_answer(r: Maybe<&2, CarryOut>, ok: Bool, keep_carry: Bool, id: Nat) -> EvalResult:
  match r:
    case None{}: Cut{EqCut{id}, 1n}
    case Some{CarryOut{+w, cout}}: port_answer(ok, id, Bool.pick(Value, keep_carry, VPair{w, VBool{cout}}, w))

def match_carry_fold(v: Value, domain: Ty, +codomain: Ty, +id: Nat) -> EvalResult:
  match v domain:
    case VPair{x,VPair{y,VBool{cin}}} Prod{+w1,Prod{+w2,TBool{}}}:
      +keep = ty_eq(codomain,Prod{w1,TBool{}})
      ok = (ty_eq(w1,w2) && (keep || ty_eq(codomain,w1))) && is_bounded_word(16n,w1)
      carry_fold_answer(carry_fold_bits(16n,x,y,cin),ok,keep,id)
    case VPair{y,VBool{cin}} Prod{+w1,TBool{}}:
      +keep = ty_eq(codomain,Prod{w1,TBool{}})
      ok = (keep || ty_eq(codomain,w1)) && is_bounded_word(16n,w1)
      carry_fold_answer(carry_fold_inc(16n,y,cin),ok,keep,id)
    case _ _: Cut{EqCut{id}, 1n}

def match_full_add(v: Value, domain: Ty, +codomain: Ty, +id: Nat) -> EvalResult:
  match v domain:
    case VPair{VBool{a},VPair{VBool{b},VBool{c}}} Prod{TBool{},Prod{TBool{},TBool{}}}:
      port_answer(ty_eq(codomain,Prod{TBool{},TBool{}}),id,digit_value(a,b,c))
    case _ _: Cut{EqCut{id}, 1n}

def match_hq_op(op: HQ.HQ -> HQ.HQ -> HQ.HQ, v: Value, domain: Ty, +codomain: Ty, +id: Nat) -> EvalResult:
  match v domain:
    case VPair{l,r} Prod{THQ{},THQ{}}: vector_operation(op,l,r,codomain,id)
    case _ _: Cut{EqCut{id}, 1n}

def algebra_fields(p: Pattern, v: Value, domain: Ty, +codomain: Ty, +id: Nat) -> EvalResult:
  match p:
    case FullAddBit{}: match_full_add(v,domain,codomain,id)
    case HQMul{}: match_hq_op(HQ.mul,v,domain,codomain,id)
    case HQAdd{}: match_hq_op(HQ.add,v,domain,codomain,id)
    case CarryFold{}: match_carry_fold(v,domain,codomain,id)
    case _: Cut{EqCut{id}, 1n}

def pattern_fields(+p: Pattern, +v: Value, +domain: Ty, +codomain: Ty, +id: Nat) -> EvalResult:
  match p:
    case FullAddBit{}: match_full_add(v,domain,codomain,id)
    case HQMul{}: match_hq_op(HQ.mul,v,domain,codomain,id)
    case HQAdd{}: match_hq_op(HQ.add,v,domain,codomain,id)
    case CarryFold{}: match_carry_fold(v,domain,codomain,id)
    case RationalParts{+width}:
      match v domain:
        case VRat{q} TRat{}:
          branch(EvalResult, Nat.is_le(width, 513n), u => expose_fraction(q, width, codomain, id), u => Cut{BudgetOverflow{}, 1n})
        case _ _: Cut{EqCut{id}, 1n}
    case BuildFraction{+width}:
      match v domain:
        case VPair{VBool{neg}, VPair{num, den}} a:
          branch(EvalResult, Nat.is_le(width, 513n), u => build_fraction(neg, digits_mag(num), digits_mag(den), width, a, codomain, id),
              u => Cut{BudgetOverflow{}, 1n})
        case _ _: Cut{EqCut{id}, 1n}
    case HQFields{}:
      match v domain:
        case VHQ{w, x, y, z} THQ{}: port_answer(ty_eq(codomain, four_type(TRat{})), id, coordinates(w, x, y, z))
        case _ _: Cut{EqCut{id}, 1n}
    case HQValue{}:
      match v domain:
        case VPair{VRat{w}, VPair{VRat{x}, VPair{VRat{y}, VRat{z}}}} a:
          port_answer(ty_eq(a, four_type(TRat{})) && ty_eq(codomain, THQ{}), id, VHQ{w, x, y, z})
        case _ _: Cut{EqCut{id}, 1n}
    case EqualTo{+x}: port_answer(ty_eq(domain, codomain) && inhabits(x, domain), id, v)
    case BoolAlternatives{}:
      match v domain:
        case VPair{VBool{bit}, VPair{f, t}} Prod{TBool{}, Prod{+a, b}}:
          port_answer(ty_eq(a, b) && ty_eq(a, codomain), id, Bool.pick(Value, bit, t, f))
        case _ _: Cut{EqCut{id}, 1n}
    case SumAlternatives{}:
      match v domain:
        case VPair{VLeft{x}, VPair{f, t}} Prod{Sum{l, r}, Prod{+a, b}}:
          port_answer(ty_eq(a, b) && ty_eq(a, codomain), id, f)
        case VPair{VRight{x}, VPair{f, t}} Prod{Sum{l, r}, Prod{+a, b}}:
          port_answer(ty_eq(a, b) && ty_eq(a, codomain), id, t)
        case _ _: Cut{EqCut{id}, 1n}
    case RepeatedField{}:
      match v domain:
        case VPair{+x, y} Prod{+a, b}:
          Bool.pick(EvalResult, value_same(x, y), port_answer((ty_eq(a, b) && ty_eq(a, codomain)) && inhabits(x, a), id, x), Cut{EqCut{id}, 1n})
        case _ _: Cut{EqCut{id}, 1n}
    case OnFalse{}:
      match v domain:
        case VBool{False{}} TBool{}: port_answer(ty_eq(codomain, TUnit{}), id, VUnit{})
        case _ _: Cut{EqCut{id}, 1n}
    case OnTrue{}:
      match v domain:
        case VBool{True{}} TBool{}: port_answer(ty_eq(codomain, TUnit{}), id, VUnit{})
        case _ _: Cut{EqCut{id}, 1n}
    case OnLeft{}:
      match v domain:
        case VLeft{x} Sum{a, b}: port_answer(ty_eq(codomain, a), id, x)
        case _ _: Cut{EqCut{id}, 1n}
    case OnRight{}:
      match v domain:
        case VRight{x} Sum{a, b}: port_answer(ty_eq(codomain, b), id, x)
        case _ _: Cut{EqCut{id}, 1n}
    case OnPair{}:
      match v domain:
        case VPair{x, y} Prod{a, b}: port_answer(ty_eq(codomain, domain), id, VPair{x, y})
        case _ _: Cut{EqCut{id}, 1n}
    case OnNil{}:
      match v domain:
        case VNil{} Vec{n, a}: port_answer(ty_eq(codomain, TUnit{}), id, VUnit{})
        case _ _: Cut{EqCut{id}, 1n}
    case OnCons{}:
      match v domain:
        case VCons{x, xs} Vec{1n+k, +a}: port_answer(ty_eq(codomain, Prod{a, Vec{k, a}}), id, VPair{x, xs})
        case _ _: Cut{EqCut{id}, 1n}

def match_offer(+p: Pattern, +v: Value, +domain: Ty, codomain: Ty, +id: Nat) -> EvalResult:
  match p:
    case EqualTo{x}:
      Bool.pick(EvalResult, value_same(x, v), pattern_fields(p, v, domain, codomain, id), Cut{EqCut{id}, 1n})
    case _: pattern_fields(p, v, domain, codomain, id)

def evidence_result(port: Nat, p: EvalResult, input: Value) -> EvalResult:
  match p:
    case Cut{c, b}: Cut{c, b}
    case Ok{v, +b}: Bool.pick(EvalResult, value_same(v, input), Cut{Refuted{port}, b}, Cut{BadArgument{}, b})

def grant_prefix(limit: Nat, gs: List<&2, Grant>, +s: Nat, +t: Nat, +e: Nat) -> Bool:
  match limit gs:
    case 1n+k Con{Successor{a, b, c}, tail}:
      ((Nat.is_eq(s, a) && Nat.is_eq(t, b)) && Nat.is_eq(e, c)) || grant_prefix(k, tail, s, t, e)
    case _ _: False{}

def has_grant(gs: List<&2, Grant>, +s: Nat, +t: Nat, e: Nat) -> Bool:
  Nat.is_lt(s, t) && grant_prefix(16n, gs, s, t, e)

def authorized(h: Header, t: Nat, e: Nat, env: Env) -> Bool:
  match h env:
    case Sig{u, s, a, b} Env{ports, gs}: has_grant(gs, s, t, e)

# Binder order is declaration order on the wire, de Bruijn order in frames.
# Function values have a bounded pool address and a captured lexical frame.
# External inputs and supplied constants use inhabits(), which admits no
# closure (including one hidden inside a product, sum or vector).
def runtime_kind(v: Value, +t: Ty) -> Bool:
  match v t:
    case VClosure{i, a, b, ts, frame} Fun{c, d}: ty_eq(a, c) && ty_eq(b, d)
    case VPair{x, y} Prod{a, b}: runtime_kind(x, a) && runtime_kind(y, b)
    case VLeft{x} Sum{a, b}: runtime_kind(x, a)
    case VRight{x} Sum{a, b}: runtime_kind(x, b)
    case VCons{x, xs} Vec{1n+k, +a}: runtime_kind(x, a) && runtime_kind(xs, Vec{k, a})
    case x a: inhabits(x, a)

def arguments(ts: List<&2, Ty>, v: Value, env: List<&2, Value>) -> Maybe<&2, List<&2, Value>>:
  match ts v:
    case Nil{} VUnit{}: Some{env}
    case Con{t, Nil{}} +x: Bool.pick(Maybe<&2, List<&2, Value>>, runtime_kind(x, t), Some{x <> env}, None{})
    case Con{t, rest} VPair{+x, y}: Bool.pick(Maybe<&2, List<&2, Value>>, runtime_kind(x, t), arguments(rest, y, x <> env), None{})
    case _ _: None{}

# Tensor products own two disjoint fuel accounts. On return, unspent
# reductions rejoin. Cut precedence always follows syntax (left before right).
def product_result(l: EvalResult, r: EvalResult) -> EvalResult:
  match l r:
    case Ok{x, a} Ok{y, b}: Ok{VPair{x, y}, Nat.add(a, b)}
    case Cut{c, a} Ok{y, b}: Cut{c, Nat.add(a, b)}
    case Cut{c, a} Cut{d, b}: Cut{c, Nat.add(a, b)}
    case Ok{x, a} Cut{d, b}: Cut{d, Nat.add(a, b)}

def prepend_seals(s: SealTrace, w: Work) -> Work:
  match w:
    case Meter{r, n}: Transition{s, r, n}
    case Transition{t, r, n}: Transition{InOrder{s, t}, r, n}

def join_work(l: Work, r: Work) -> Work:
  match l r:
    case Meter{x, a} Meter{y, b}: Meter{product_result(x, y), Nat.add(a, b)}
    case Transition{s, x, a} Meter{y, b}: Transition{s, product_result(x, y), Nat.add(a, b)}
    case Meter{x, a} Transition{s, y, b}: Transition{s, product_result(x, y), Nat.add(a, b)}
    case Transition{s, x, a} Transition{t, y, b}: Transition{InOrder{s, t}, product_result(x, y), Nat.add(a, b)}

type Schedule is Data:
  LeftFirst{}
  RightFirst{}

def apply_tensor(order: Schedule, l: Unit -> Work, r: Unit -> Work) -> Work:
  match order:
    case LeftFirst{}:
      a = l(Unit{})
      b = r(Unit{})
      join_work(a, b)
    case RightFirst{}:
      b = r(Unit{})
      a = l(Unit{})
      join_work(a, b)

def Runner() -> Type:
  Nat -> Nat -> List<&2, Value> -> Value -> Work

def split_tensor(qr: Nat & Nat, order: Schedule, run_l: Runner, run_r: Runner, i: Nat, j: Nat, +params: List<&2, Value>, x: Value,
    y: Value) -> Work:
  match qr:
    case Tuple{+half, rem}: apply_tensor(order, u => run_l(Nat.add(half, rem), i, params, x), u => run_r(half, j, params, y))

type Power is Data:
  Power{whole: Nat, half: Nat}

def subtract_powers(table: List<&2, Power>, +remaining: Nat, +q: Nat) -> Nat & Nat:
  match table:
    case Nil{}: (q, remaining)
    case Con{Power{+step, half}, +rs}:
      branch(Nat & Nat, Nat.is_le(step, remaining), u => subtract_powers(rs, Nat.sub(remaining, step), Nat.add(half, q)),
          u => subtract_powers(rs, remaining, q))

def split_ladder(steps: Nat, +budget: Nat, +power: Nat, +half: Nat, +stack: List<&2, Power>) -> Nat & Nat:
  match steps:
    case 0n: subtract_powers(stack, budget, 0n)
    case 1n+k:
      branch(Nat & Nat, Nat.is_le(power, budget), u => split_ladder(k, budget, Nat.add(power, power), power, Power{power, half} <> stack),
          u => subtract_powers(stack, budget, 0n))

def budget_halves(n: Nat) -> Nat & Nat:
  match n:
    case 0n: (0n, 0n)
    case 1n+k: split_ladder(46n, 1n+k, 2n, 1n, [])

def tensor_input(order: Schedule, run_l: Runner, run_r: Runner, i: Nat, j: Nat, +params: List<&2, Value>, v: Value, +budget: Nat) -> Work:
  match v:
    case VPair{x, y}:
      split_tensor(budget_halves(budget), order, run_l, run_r, i, j, params, x, y)
    case _: Meter{Cut{BadArgument{}, 0n}, budget}

def compose_after(r: Work, run: Runner, l: Nat, params: List<&2, Value>) -> Work:
  match r:
    case Meter{Cut{c, bill}, n}: Meter{Cut{c, bill}, n}
    case Meter{Ok{x, bill}, n}: charged(bill, run(n, l, params, x))
    case Transition{s, Cut{c, bill}, n}: Transition{s, Cut{c, bill}, n}
    case Transition{s, Ok{x, bill}, n}: prepend_seals(s, charged(bill, run(n, l, params, x)))

def instantiate(args: Maybe<&2, List<&2, Value>>, run: Runner, +n: Nat, i: Nat, v: Value) -> Work:
  match args:
    case None{}: Meter{Cut{BadArgument{}, 0n}, n}
    case Some{p}: run(n, i, p, v)

# Reserve before forcing work, including failures. A failed reservation
# consumes the remaining account and performs no part of the operation.
def spend(+fuel: Nat, +cost: Nat, action: Nat -> Work) -> Work:
  branch(Work, Nat.is_le(cost, fuel), u => charged(cost, action(Nat.sub(fuel, cost))),
      u => Meter{Cut{OutOfFuel{}, fuel}, 0n})

# The admission envelope allows 65,536 syntax occurrences, 64 nested
# sharing introductions, 16 port bindings and 16 successor grants. A scan
# takes at most 1,048,576 transitions. Siblings share fuel and syntax slots.
# Each tick inspects one item or one bounded packet of constructor tags.
# Operand magnitudes and reduction work incur the additional tariffs below.
type AdmissionItem is Data:
  Syntax{term: DAG, shares_left: Nat}
  Signature{header: Header}
  TypeField{ty: Ty}
  Kinds{kinds: List<&2, Ty>}
  DataValue{value: Value}
  ArgumentKind{value: Value, kind: Ty}
  ClosureKind{domain: Ty, codomain: Ty, required_dom: Ty, required_cod: Ty}
  Magnitude{limbs_left: Nat, magnitude: UInt}
  Integer{value: Signed}
  Ratio{value: Rational}
  Field{number: Nat}
  ExhibitSignature{id: Nat, domain: Ty, codomain: Ty}
  SuppliedValue{kind: Ty, value: Value}
  Ports{slots_left: Nat, seen: U32, entries: List<&2, Binding>}
  Grants{slots_left: Nat, entries: List<&2, Grant>}

type Inspection is Data:
  Inspected{fuel: Nat, nodes: Nat, spent: Nat}
  Rejected{fault: Fault, fuel: Nat, spent: Nat}

type Pending is Data:
  More{items: List<&2, AdmissionItem>, extra: Nat}
  Reject{}
  BadItem{fault: Fault}

def syntax_items(g: DAG, +shares: Nat, +tail: List<&2, AdmissionItem>) -> Pending:
  match g:
    case Top0{h, Literal{v}}: More{Signature{h} <> (DataValue{v} <> tail), 0n}
    case Top0{h, Input{i}}: More{Signature{h} <> (Field{i} <> tail), 0n}
    case Top0{h, _}: More{Signature{h} <> tail, 0n}
    case Bot{h, Refusal{n}}: More{Signature{h} <> (Field{n} <> tail), 0n}
    case Bot{h, Refutation{i, t}}: More{Signature{h} <> (Field{i} <> (TypeField{t} <> tail)), 0n}
    case Tensor{h, l, r}: More{Signature{h} <> (Syntax{l, shares} <> (Syntax{r, shares} <> tail)), 0n}
    case Compose{h, l, r}: More{Signature{h} <> (Syntax{l, shares} <> (Syntax{r, shares} <> tail)), 0n}
    case Stage{h, s, e, g}: More{Signature{h} <> (Field{s} <> (Field{e} <> (Syntax{g, shares} <> tail))), 0n}
    case Lift{Raise{h, u, g}}: More{Signature{h} <> (Field{u} <> (Syntax{g, shares} <> tail)), 0n}
    case Lift{Bind{h, ts, g}}: More{Signature{h} <> (Kinds{ts} <> (Syntax{g, shares} <> tail)), 0n}
    case Lift{ParamRef{h, i}}: More{Signature{h} <> (Field{i} <> tail), 0n}
    case Lift{ShareRef{i}}: More{Field{i} <> tail, 0n}
    case Lift{ShareDef{g}}:
      match shares:
        case 0n: Reject{}
        case 1n+k: More{Syntax{g, k} <> tail, 0n}

def pattern_items(p: Pattern, tail: List<&2, AdmissionItem>) -> Pending:
  match p:
    case EqualTo{x}: More{DataValue{x} <> tail, 0n}
    case _: More{tail, 0n}

def binding_id(b: Binding) -> Nat:
  match b:
    case Supplied{i, _, _}: i
    case Schema{i, _}: i
    case Exhibit{i, _, _, _}: i

def binding_items(b: Binding, +tail: List<&2, AdmissionItem>) -> Pending:
  match b:
    case Supplied{6n, +k, +v}: More{TypeField{k} <> (DataValue{v} <> (SuppliedValue{k,v} <> tail)), 0n}
    case Schema{+i, +p}:
      branch(Pending, release_pattern(i, p), u => pattern_items(p, tail), u => BadItem{InvalidGraph{}})
    case Exhibit{+i, +a, +b, +p}:
      branch(Pending, release_pattern(i, p), u => pattern_items(p, TypeField{a} <> (TypeField{b} <> (ExhibitSignature{i,a,b} <> tail))), u => BadItem{InvalidGraph{}})
    case _: BadItem{InvalidGraph{}}

def insert_port(+mask: U32, +seen: U32, slots: Nat, b: Binding, rest: List<&2,Binding>, tail: List<&2,AdmissionItem>) -> Pending:
  branch(Pending,U32.is_zero(U32.and(mask,seen)),u => binding_items(b,Ports{slots,U32.or(mask,seen),rest} <> tail),u => BadItem{InvalidGraph{}})

def unique_port(+id: Nat, seen: U32, slots: Nat, b: Binding, rest: List<&2,Binding>, tail: List<&2,AdmissionItem>) -> Pending:
  branch(Pending,Nat.is_le(id,14n),u => insert_port(U32.shln(1,id),seen,slots,b,rest,tail),u => BadItem{InvalidGraph{}})

def limb_tariff(k: Nat) -> Nat:
  +width = Nat.sub(256n, k)
  Nat.mul(width, width)

# A metadata quantum may check a small tree of field-free type tags.
# At depth four this inspects at most fifteen constructors. Operand-bearing
# Vec and Port always go through the metered numeric-field path.
def small_type(depth: Nat, t: Ty) -> Bool:
  match depth t:
    case 0n _: False{}
    case 1n+ +d Prod{a,b}: small_type(d,a) && small_type(d,b)
    case 1n+ +d Sum{a,b}: small_type(d,a) && small_type(d,b)
    case 1n+ +d Fun{a,b}: small_type(d,a) && small_type(d,b)
    case _ Vec{_,_}: False{}
    case _ Port{_}: False{}
    case _ _: True{}

def type_items(+t: Ty, +tail: List<&2,AdmissionItem>) -> Pending:
  match t:
    case Prod{+a,+b}: branch(Pending,small_type(4n,t),u => More{tail,0n},u => More{TypeField{a} <> (TypeField{b} <> tail),0n})
    case Sum{+a,+b}: branch(Pending,small_type(4n,t),u => More{tail,0n},u => More{TypeField{a} <> (TypeField{b} <> tail),0n})
    case Fun{+a,+b}: branch(Pending,small_type(4n,t),u => More{tail,0n},u => More{TypeField{a} <> (TypeField{b} <> tail),0n})
    case Vec{n,a}: More{Field{n} <> (TypeField{a} <> tail),0n}
    case Port{+i}: branch(Pending,Nat.is_le(i,10n),u => More{Field{i} <> tail,0n},u => BadItem{InvalidGraph{}})
    case _: More{tail,0n}

# Plain constructor values can likewise be validated in one bounded
# quantum. Numeric reductions, closures and vectors retain their own checks.
def small_argument(depth: Nat, v: Value, t: Ty) -> Bool:
  match depth v t:
    case 0n _ _: False{}
    case _ VUnit{} TUnit{}: True{}
    case _ VBool{_} TBool{}: True{}
    case _ VByte{_} TByte{}: True{}
    case 1n+ +d VPair{x,y} Prod{a,b}: small_argument(d,x,a) && small_argument(d,y,b)
    case 1n+d VLeft{x} Sum{a,b}: small_argument(d,x,a)
    case 1n+d VRight{x} Sum{a,b}: small_argument(d,x,b)
    case _ _ _: False{}

def item_children(item: AdmissionItem, +tail: List<&2, AdmissionItem>) -> Pending:
  match item:
    case Syntax{g, s}: syntax_items(g, s, tail)
    case Signature{Sig{u, s, a, b}}: More{Field{u} <> (Field{s} <> (TypeField{a} <> (TypeField{b} <> tail))), 0n}
    case TypeField{t}: type_items(t,tail)
    case Kinds{Con{x, xs}}: More{TypeField{x} <> (Kinds{xs} <> tail), 0n}
    case ArgumentKind{VUnit{},TUnit{}}: More{tail,0n}
    case ArgumentKind{VBool{_},TBool{}}: More{tail,0n}
    case ArgumentKind{VByte{_},TByte{}}: More{tail,0n}
    case ArgumentKind{VPair{+x,+y},Prod{+a,+b}}:
      branch(Pending,small_argument(3n,x,a) && small_argument(3n,y,b),u => More{tail,0n},
          u => More{ArgumentKind{x,a} <> (ArgumentKind{y,b} <> tail),0n})
    case ArgumentKind{VLeft{x},Sum{a,b}}: More{ArgumentKind{x,a} <> tail,0n}
    case ArgumentKind{VRight{x},Sum{a,b}}: More{ArgumentKind{x,b} <> tail,0n}
    case ArgumentKind{VNil{},Vec{n,t}}: More{tail,0n}
    case ArgumentKind{VCons{x,xs},Vec{1n+n,+a}}: More{ArgumentKind{x,a} <> (ArgumentKind{xs,Vec{n,a}} <> tail),0n}
    case ArgumentKind{VClosure{_,+a,+b,_,_},Fun{+c,+d}}:
      More{TypeField{a} <> (TypeField{b} <> (TypeField{c} <> (TypeField{d} <> (ClosureKind{a,b,c,d} <> tail)))),0n}
    case ClosureKind{a,b,c,d}: branch(Pending,ty_eq(a,c) && ty_eq(b,d),u => More{tail,0n},u => BadItem{BadArgument{}})
    case ArgumentKind{+v,+t}: More{DataValue{v} <> (TypeField{t} <> (SuppliedValue{t,v} <> tail)),0n}
    case DataValue{VClosure{i, a, b, ts, vs}}: BadItem{BadArgument{}}
    case DataValue{VCons{x, xs}}: More{DataValue{x} <> (DataValue{xs} <> tail), 0n}
    case DataValue{VPair{x, y}}: More{DataValue{x} <> (DataValue{y} <> tail), 0n}
    case DataValue{VLeft{x}}: More{DataValue{x} <> tail, 0n}
    case DataValue{VRight{x}}: More{DataValue{x} <> tail, 0n}
    case DataValue{VNat{x}}: More{Magnitude{256n, x} <> tail, 0n}
    case DataValue{VInt{x}}: More{Integer{x} <> tail, 0n}
    case DataValue{VRat{x}}: More{Ratio{x} <> tail, 0n}
    case DataValue{VHQ{w, x, y, z}}: More{Ratio{w} <> (Ratio{x} <> (Ratio{y} <> (Ratio{z} <> tail))), 0n}
    case Ratio{Fraction{n, d}}: More{Integer{n} <> (Magnitude{255n, d} <> tail), 4n}
    case Integer{Pos{x}}: More{Magnitude{255n, x} <> tail, 0n}
    case Integer{Neg{x}}: More{Magnitude{255n, x} <> tail, 0n}
    case Magnitude{1n+ +k, LowOne{x}}: More{Magnitude{k, x} <> tail, limb_tariff(k)}
    case Magnitude{1n+ +k, LowZero{x}}: More{Magnitude{k, x} <> tail, limb_tariff(k)}
    case Magnitude{_, End{}}: More{tail, 0n}
    case Magnitude{_, _}: Reject{}
    case Field{+n}: branch(Pending, metadata_ok(n), u => More{tail, n}, u => Reject{})
    case SuppliedValue{k,v}: branch(Pending,inhabits(v,k),u => More{tail,0n},u => BadItem{BadArgument{}})
    case ExhibitSignature{+i,+a,+b}:
      branch(Pending,positive_port(i,a,b) || (Nat.is_eq(i,10n) && ty_eq(a,b)),u => More{tail,0n},u => BadItem{InvalidGraph{}})
    case Ports{1n+k, seen, Con{+b, rest}}: unique_port(binding_id(b), seen, k, b, rest, tail)
    case Ports{0n, _, Con{_, _}}: Reject{}
    case Grants{1n+k, Con{Successor{+s, +t, e}, rest}}:
      branch(Pending, Nat.is_lt(s, t), u => More{Field{s} <> (Field{t} <> (Field{e} <> (Grants{k, rest} <> tail))), 0n}, u => Reject{})
    case Grants{0n, Con{_, _}}: Reject{}
    case _: More{tail, 0n}

type ScanState is Data:
  Scanning{pending: Pending, fuel: Nat, slots: Nat, nodes: Nat, paid: Nat}
  Finished{report: Inspection}

def scan_step(p: Pending, fuel: Nat, slots: Nat, nodes: Nat, paid: Nat) -> ScanState:
  match p:
    case Reject{}: Finished{Rejected{BudgetOverflow{},fuel,paid}}
    case BadItem{c}: Finished{Rejected{c,fuel,paid}}
    case More{Nil{},0n}: Finished{Inspected{fuel,nodes,paid}}
    case More{xs,1n+ +k}:
      +cost = {1n+k : Nat}
      +left = fuel
      +bill = paid
      branch(ScanState,Nat.is_le(cost,left),u => Scanning{More{xs,0n},Nat.sub(left,cost),slots,nodes,Nat.add(cost,bill)},
          u => Finished{Rejected{OutOfFuel{},0n,Nat.add(left,bill)}})
    case More{Con{Syntax{g,depth},rest},0n}:
      match fuel slots:
        case 0n _: Finished{Rejected{OutOfFuel{},0n,paid}}
        case 1n+k 0n: Finished{Rejected{BudgetOverflow{},k,1n+paid}}
        case 1n+k 1n+s: Scanning{syntax_items(g,depth,rest),k,s,1n+nodes,1n+paid}
    case More{Con{item,rest},0n}:
      match fuel:
        case 0n: Finished{Rejected{OutOfFuel{},0n,paid}}
        case 1n+k: Scanning{item_children(item,rest),k,slots,nodes,1n+paid}

def scan_steps(limit: Nat, state: ScanState) -> ScanState:
  match limit state:
    case 0n s: s
    case 1n+k Finished{r}: Finished{r}
    case 1n+k Scanning{p,f,s,n,b}: scan_steps(k,scan_step(p,f,s,n,b))

def scan_report(state: ScanState) -> Inspection:
  match state:
    case Finished{r}: r
    case Scanning{More{Nil{},0n},fuel,_,n,paid}: Inspected{fuel,n,paid}
    case Scanning{BadItem{c},fuel,_,_,paid}: Rejected{c,fuel,paid}
    case Scanning{_,fuel,_,_,paid}: Rejected{BudgetOverflow{},fuel,paid}

def inspect(limit: Nat, fuel: Nat, queue: List<&2,AdmissionItem>, nodes: Nat, paid: Nat) -> Inspection:
  scan_report(scan_steps(limit,Scanning{More{queue,0n},fuel,65536n,nodes,paid}))

def environment_items(e: Env, v: Value, tail: List<&2, AdmissionItem>) -> List<&2, AdmissionItem>:
  match e:
    case Env{p, gs}: Ports{16n,0, p} <> (Grants{16n, gs} <> (DataValue{v} <> tail))

def index_inspected(r: Inspection, g: DAG) -> Result<&2, &2, Unit, Built(Address)>:
  match r:
    case Rejected{_, _, _}: Fail{Unit{}}
    case Inspected{_, _, _}: index_graph(g, [])(Arena{[], 0n, [], 0n, EmptyKeys{}})

# Offline compilation has no caller fuel account. Use the same scanner
# and keep its cumulative charge within the release ceiling. Grant exactly
# the next local debit, which avoids constructing a maximal activation fuel.
def offline_credit(p: Pending) -> Nat:
  match p:
    case More{Nil{},0n}: 0n
    case More{_,+n}: Nat.max(1n,n)
    case _: 1n

def offline_steps(limit: Nat, +state: ScanState) -> Inspection:
  match limit state:
    case _ Finished{r}: r
    case 0n s: scan_report(s)
    case 1n+k Scanning{+p,_,slots,n,+paid}:
      +credit = offline_credit(p)
      branch(Inspection,Nat.is_le(Nat.add(credit,paid),4294967295n),
          u => offline_steps(k,scan_step(p,credit,slots,n,paid)),u => Rejected{BudgetOverflow{},0n,paid})

def raw_index(+g: DAG) -> Result<&2, &2, Unit, Built(Address)>:
  index_inspected(offline_steps(1048576n,Scanning{More{[Syntax{g,64n}],0n},0n,65536n,0n,0n}),g)

def codec_checks(+g: DAG) -> CodecCheck:
  +n = bit_len(pack(visit(g, [])))
  Both{Test{fits_width(operand(n), 24n)}, graph_checks(1n+n, g)}

# Compare the two numbered DFS traversals by their entire prefix streams.
# Both traversals must have a defined inverse before equality of the streams
# can witness equality of graph syntax (including all literal fields).
def fixed_candidate(g: DAG, result: Result<&2, &2, Unit, DAG>) -> CodecCheck:
  match result:
    case Fail{_}: Impossible{}
    case Done{+c}: Both{codec_checks(c), Test{bits_eq(pack(visit(g, [])), pack(visit(c, [])))}}

def canonical_checks(+g: DAG) -> CodecCheck:
  Both{codec_checks(g), fixed_candidate(g, canonical_root(raw_index(g)))}

def checked_root(r: Result<&2, &2, Unit, DAG>) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Fail{e}: Fail{e}
    case Done{+g}: same_frame(g, passes(canonical_checks(g)))

def retain_index(index: Result<&2, &2, Unit, Built(Address)>, root: Result<&2, &2, Unit, DAG>) -> Result<&2, &2, Unit, Built(Address)>:
  match root:
    case Fail{e}: Fail{e}
    case Done{c}: index

def intern(g: DAG) -> Result<&2, &2, Unit, Built(Address)>:
  +index = raw_index(g)
  retain_index(index, checked_root(canonical_root(index)))

def canonicalize(g: DAG) -> Result<&2, &2, Unit, DAG>:
  checked_root(canonical_root(raw_index(g)))

def printed_bits(r: Result<&2, &2, Unit, DAG>) -> Bits:
  match r:
    case Done{g}: encode_canonical(g)
    case Fail{e}: []

def printed_text(r: Result<&2, &2, Unit, DAG>) -> String:
  match r:
    case Done{g}: spell_canonical(g)
    case Fail{e}: ""

def description(r: Result<&2, &2, Unit, DAG>) -> Nat:
  match r:
    case Done{g}: meaningful_length(g)
    case Fail{e}: 0n

# Empty output denotes a rejected graph. A valid frame always contains a
# version, a positive root length and at least one prefix event. print_bits
# returns individual bits including zero padding to an integral octet.
def print_bits(g: DAG) -> Bits:
  printed_bits(canonicalize(g))

def print_text(g: DAG) -> String:
  printed_text(canonicalize(g))

# Meaningful bit count including the frame header, excluding octet padding.
def desc_bits(g: DAG) -> Nat:
  description(canonicalize(g))

def checked_import(r: Result<&2, &2, Unit, DAG>, agrees: DAG -> Bool) -> Result<&2, &2, Unit, DAG>:
  match r:
    case Fail{e}: Fail{e}
    case Done{+g}: same_frame(g, agrees(g))

def parse_bits(+b: Bits) -> Result<&2, &2, Unit, DAG>:
  checked_import(unframe(b), g => bits_eq(print_bits(g), b))

def parse_text(+s: String) -> Result<&2, &2, Unit, DAG>:
  checked_import(parse_spelling(lex(s, False{}), s), g => String.eq(print_text(g), s))

def print(g: DAG) -> Bits:
  print_bits(g)

def parse(b: Bits) -> Result<&2, &2, Unit, DAG>:
  parse_bits(b)
# Constructor selection costs one transaction. Reduction reserves a cubic
# bit-operation allowance for Euclidean division and canonicality testing.
def pattern_tariff(p: Pattern) -> Nat:
  match p:
    case BuildFraction{+w}: Nat.mul(4n, Nat.mul(1n+w, Nat.mul(1n+w, 1n+w)))
    case RationalParts{+w}: Nat.mul(4n, 1n+w)
    case HQMul{}: 28n
    case HQAdd{}: 4n
    case FullAddBit{}: 1n
    case CarryFold{}: 8n
    case HQFields{}: 4n
    case HQValue{}: 4n
    case _: 0n

def transact(fuel: Nat, extra: Nat, perform: Unit -> EvalResult) -> Work:
  match fuel:
    case 0n: Meter{Cut{OutOfFuel{}, 0n}, 0n}
    case 1n+n: spend(n, extra, left => Meter{perform(Unit{}), left})

def inspected_work(report: Inspection, action: Nat -> Work) -> Work:
  match report:
    case Rejected{fault, n, bill}: Meter{Cut{fault, bill}, n}
    case Inspected{n, _, bill}: charged(bill, action(n))

def check_work(fuel: Nat, items: List<&2, AdmissionItem>, action: Nat -> Work) -> Work:
  inspected_work(inspect(1048576n, fuel, items, 0n, 0n), action)

def pattern_operands(p: Pattern, input: Value) -> List<&2, AdmissionItem>:
  match p:
    case EqualTo{x}: [DataValue{x}, DataValue{input}]
    case RepeatedField{}: [DataValue{input}]
    case RationalParts{_}: [DataValue{input}]
    case BuildFraction{_}: [DataValue{input}]
    case HQMul{}: [DataValue{input}]
    case HQAdd{}: [DataValue{input}]
    case HQFields{}: [DataValue{input}]
    case HQValue{}: [DataValue{input}]
    case _: []

# The static release-table judgment has already unified both alternative
# types with the result. Dispatch inspects only the constructor and fields.
def select_bool(input: Value, id: Nat) -> EvalResult:
  match input:
    case VPair{VBool{bit}, VPair{no,yes}}: Ok{Bool.pick(Value,bit,yes,no),1n}
    case _: Cut{EqCut{id},1n}

def metered_pattern(+p: Pattern, +id: Nat, +h: Header, +input: Value, fuel: Nat) -> Work:
  match p:
    case BoolAlternatives{}: transact(fuel,0n,u => select_bool(input,id))
    case _:
      check_work(fuel,TypeField{header_dom(h)} <> (TypeField{header_cod(h)} <> pattern_operands(p,input)),
          n => transact(n,pattern_tariff(p),skip => match_offer(p,input,header_dom(h),header_cod(h),id)))

def exhibit_entry(ok: Bool, p: Pattern, id: Nat, h: Header, input: Value, n: Nat) -> Work:
  match ok:
    case True{}: metered_pattern(p,id,h,input,n)
    case False{}: Meter{Cut{MissingPort{id},0n},n}

def port_entry(b: Binding, +id: Nat, +h: Header, +input: Value, +fuel: Nat) -> Work:
  match b:
    case Supplied{6n, +t, +x}:
      check_work(fuel, [TypeField{t}, DataValue{x}], n => transact(n, 0n, u => port_answer((Nat.is_eq(id, 6n) && ty_eq(t, header_cod(h))) && inhabits(x, t), id, x)))
    case Schema{i, +p}:
      branch(Work, release_pattern(id, p), u => metered_pattern(p, id, h, input, fuel), u => Meter{Cut{InvalidGraph{}, 0n}, fuel})
    case Exhibit{i,+a,+b,+p}:
      check_work(fuel,[TypeField{a},TypeField{b},TypeField{header_dom(h)},TypeField{header_cod(h)}],
          n => exhibit_entry(release_pattern(id,p) && (ty_eq(a,header_dom(h)) && ty_eq(b,header_cod(h))),p,id,h,input,n))
    case _: Meter{Cut{InvalidGraph{}, 0n}, fuel}

def port_walk(entries: List<&2, Binding>, +id: Nat, +h: Header, +input: Value, fuel: Nat) -> Work:
  match entries fuel:
    case _ 0n: Meter{Cut{OutOfFuel{}, 0n}, 0n}
    case Nil{} 1n+n: Meter{Cut{MissingPort{id}, 1n}, n}
    case Con{+b, rest} 1n+ +n:
      charged(1n, branch(Work, Nat.is_eq(binding_id(b), id), u => port_entry(b, id, h, input, n),
          u => port_walk(rest, id, h, input, n)))

def lookup_checked(ok: Bool, ports: List<&2,Binding>, id: Nat, h: Header, input: Value, n: Nat) -> Work:
  match ok:
    case True{}: port_walk(ports,id,h,input,n)
    case False{}: Meter{Cut{InvalidGraph{},0n},n}

# Compatibility helper for offline callers with no explicit budget.
# It uses the same schema validation, bounded walk and transaction tariffs.
def lookup_port(+ports: List<&2, Binding>, +id: Nat, +h: Header, +input: Value) -> EvalResult:
  settle(check_work(1048576n, [Ports{16n,0,ports}, Signature{h}, DataValue{input}],
      left => lookup_checked(positive_port(id,header_dom(h),header_cod(h)),
          ports,id,h,input,left)))

def source_value(h: Header, src: Source, env: Env, input: Value) -> EvalResult:
  match src env:
    case One{} _: Ok{VUnit{}, 0n}
    case Literal{x} _: Ok{x, 0n}
    case Wire{} _: Ok{input, 0n}
    case Input{id} Env{p, grants}: lookup_port(p, id, h, input)

def denied(c: Negative, e: Env, +v: Value) -> EvalResult:
  match c e:
    case Refusal{n} _: Cut{Refused{n}, 0n}
    case Refutation{+id, +t} Env{+ports, grants}:
      evidence_result(id,settle(check_work(1048576n,[Ports{16n,0,ports},TypeField{t},DataValue{v}],
          n => lookup_checked(Nat.is_eq(id,10n),ports,id,Sig{0n,0n,t,t},v,n))),v)

def checked_refutation(id: Nat, input: Value, w: Work) -> Work:
  match w:
    case Meter{r, n}: Meter{evidence_result(id, r, input), n}
    case Transition{s, r, n}: Transition{s, evidence_result(id, r, input), n}

def bind_arguments(ts: List<&2,Ty>, v: Value, frame: List<&2,Value>, checks: List<&2,AdmissionItem>, next: Runner, fuel: Nat,
    id: Nat, input: Value) -> Work:
  match ts v fuel:
    case _ _ 0n: Meter{Cut{OutOfFuel{},0n},0n}
    case Nil{} VUnit{} 1n+k:
      charged(1n,check_work(k,checks,n => next(n,id,frame,input)))
    case Con{t,Nil{}} +x 1n+k:
      charged(1n,check_work(k,ArgumentKind{x,t} <> checks,n => next(n,id,x <> frame,input)))
    case Con{t,rest} VPair{+x,y} 1n+k:
      charged(1n,bind_arguments(rest,y,x <> frame,ArgumentKind{x,t} <> checks,next,k,id,input))
    case _ _ 1n+k: Meter{Cut{BadArgument{},1n},k}

def checked_arguments(ts: List<&2,Ty>, +v: Value, frame: List<&2,Value>, next: Runner, fuel: Nat, id: Nat) -> Work:
  bind_arguments(ts,v,frame,[],next,fuel,id,v)

def choose_closure(project: Bool, closure: Value, next: Runner, id: Nat, ts: List<&2, Ty>, captured: List<&2, Value>, +v: Value,
    +budget: Nat) -> Work:
  match project:
    case True{}: Meter{Ok{closure, 0n}, budget}
    case False{}: checked_arguments(ts,v,captured,next,budget,id)

def call_reference(found: Maybe<&2, Value>, +h: Header, +index: Nat, run: Runner, input: Value, +budget: Nat) -> Work:
  match found:
    case None{}: Meter{Cut{BadParameter{index}, 0n}, budget}
    case Some{VClosure{+body, +a, +b, +ts, +captured}}:
      check_work(budget,[TypeField{header_cod(h)},TypeField{a},TypeField{b}],
          n => choose_closure(ty_eq(header_cod(h), Fun{a,b}),VClosure{body,a,b,ts,captured},run,body,ts,captured,input,n))
    case Some{x}: Meter{Ok{x, 0n}, budget}

def close_body(is_function: Bool, +ts: List<&2, Ty>, +body: Nat, child_cod: Ty, +p: List<&2, Value>, next: Runner, +input: Value,
    +budget: Nat) -> Work:
  match is_function:
    case True{}: Meter{Ok{VClosure{body, tuple_ty(ts), child_cod, ts, p}, 0n}, budget}
    case False{}: checked_arguments(ts,input,p,next,budget,body)

def binding_mode(+h: Header, +ts: List<&2,Ty>, id: Nat, params: List<&2,Value>, next: Runner, input: Value, +fuel: Nat, +child: Header) -> Work:
  match h:
    case Sig{u,s,TUnit{},Fun{a,b}}:
      check_work(fuel,[Signature{h},Kinds{ts},TypeField{header_cod(child)}],
          n => close_body(abstracts(h,ts,header_cod(child)),ts,id,header_cod(child),params,next,input,n))
    case _: checked_arguments(ts,input,params,next,fuel,id)

def run_bind(child: Maybe<&2, Header>, h: Header, ts: List<&2, Ty>, id: Nat, params: List<&2, Value>, next: Runner, input: Value,
    budget: Nat) -> Work:
  match child:
    case None{}: Meter{Cut{InvalidGraph{},0n},budget}
    case Some{k}: binding_mode(h,ts,id,params,next,input,budget,k)

def select_signature(r: Maybe<&2, Cell>) -> Maybe<&2, Header>:
  match r:
    case None{}: None{}
    case Some{Entry{k, g, h, i, f}}: Some{h}

def cell_signature(cells: List<&2, Cell>, id: Nat) -> Maybe<&2, Header>:
  select_signature(cell_at(cells, id))

# The arena read quantum is one block of sixteen adjacent cell records.
# Charge the number of blocks touched by the list-backed index.
def read_blocks(offset: Nat) -> Nat:
  match offset:
    case 16n+k: 1n+read_blocks(k)
    case _: 1n

def cell_tariff(cells: List<&2, Cell>, id: Nat) -> Nat:
  match cells:
    case Nil{}: 1n
    case Con{Entry{k, g, h, newest, f}, rest}: read_blocks(Nat.sub(newest, id))

def receipt_target(seal: StageSealResult, target: Nat, envelope: Nat) -> Bool:
  match seal:
    case Sealed{Snapshot{s,_,_,_,_,_},+t,e}: Nat.is_lt(s,t) && (Nat.is_eq(t,target) && Nat.is_eq(e,envelope))

def opens_stage(trace: SealTrace, t: Nat, e: Nat) -> Bool:
  match trace:
    case SingleSeal{s}: receipt_target(s,t,e)
    case InOrder{SingleSeal{s},_}: receipt_target(s,t,e)
    case _: False{}

def outcome_bill(r: EvalResult) -> Nat:
  match r:
    case Ok{_,n}: n
    case Cut{_,n}: n

def require_seal(w: Work, +t: Nat, +e: Nat) -> Work:
  match w:
    case Meter{Ok{_,bill},n}: Meter{Cut{NoSuccessor{t,e},bill},n}
    case Meter{Cut{c,bill},n}: Meter{Cut{c,bill},n}
    case Transition{+s,+r,+n}: branch(Work,opens_stage(s,t,e),u => Transition{s,r,n},
        u => Transition{s,Cut{NoSuccessor{t,e},outcome_bill(r)},n})

# Compatibility boundary. A positive grant must be followed by an actual
# checked receipt, including when the successor computation itself cuts.
def on_stage(valid: Bool, next: Runner, fuel: Nat, i: Nat, params: List<&2,Value>, v: Value, t: Nat, e: Nat) -> Work:
  match valid:
    case False{}: Meter{Cut{NoSuccessor{t,e},0n},fuel}
    case True{}: require_seal(next(fuel,i,params,v),t,e)

def seal_checked(valid: Bool, s: Nat, +t: Nat, +envelope: Nat, cells: List<&2,Cell>, env: Env, id: Nat,
    params: List<&2,Value>, input: Value, next: Runner, fuel: Nat) -> Work:
  on_stage(valid, n => +i => +frame => +v => spend(n,1n,k =>
      prepend_seals(SingleSeal{Sealed{Snapshot{s,cells,i,env,frame,v},t,envelope}},next(k,i,frame,v))),
      fuel,id,params,input,t,envelope)

def stage_child(found: Maybe<&2,Header>, +h: Header, +s: Nat, +t: Nat, +envelope: Nat,
    +cells: List<&2,Cell>, +env: Env, +id: Nat, +params: List<&2,Value>, +input: Value, next: Runner, fuel: Nat) -> Work:
  match found:
    case None{}: Meter{Cut{InvalidGraph{},0n},fuel}
    case Some{+child}:
      check_work(fuel,[Signature{h},Signature{child}],n =>
          seal_checked(stage_ok(h,t,child),s,t,envelope,cells,env,id,params,input,next,n))

def stage_grants(gs: List<&2, Grant>, +h: Header, +s: Nat, +t: Nat, +envelope: Nat, +cells: List<&2,Cell>, +env: Env,
    +id: Nat, +params: List<&2,Value>, +input: Value, next: Runner, fuel: Nat) -> Work:
  match gs fuel:
    case _ 0n: Meter{Cut{OutOfFuel{},0n},0n}
    case Nil{} 1n+n: Meter{Cut{NoSuccessor{t,envelope},1n},n}
    case Con{Successor{a,b,c},rest} 1n+ +n:
      valid = (Nat.is_eq(a,s) && Nat.is_eq(b,t)) && (Nat.is_eq(c,envelope) && Nat.is_lt(s,t))
      charged(1n,branch(Runner -> Work, valid,
          u => run => spend(n,cell_tariff(cells,id),k => stage_child(cell_signature(cells,id),h,s,t,envelope,cells,env,id,params,input,run,k)),
          u => run => stage_grants(rest,h,s,t,envelope,cells,env,id,params,input,run,n))(next))

def step_node(found: Maybe<&2, DAG>, +cells: List<&2, Cell>, +budget: Nat, +params: List<&2, Value>, +v: Value, env: Env, order: Schedule,
    first: Runner, second: Runner) -> Work:
  match found:
    case Some{Top0{h, Input{id}}}:
      match env:
        case Env{ports, gs}: port_walk(ports, id, h, v, budget)
    case Some{Top0{h, src}}: Meter{source_value(h, src, env, v), budget}
    case Some{Bot{h, Refutation{+id, +t}}}:
      match env:
        case Env{ports, gs}: checked_refutation(id, v, port_walk(ports, id, Sig{0n, 0n, t, t}, v, budget))
    case Some{Bot{h, Refusal{c}}}: Meter{Cut{Refused{c}, 0n}, budget}
    case Some{Tensor{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}}: tensor_input(order, first, second, i, j, params, v, budget)
    case Some{Compose{h, Lift{ShareRef{i}}, Lift{ShareRef{j}}}}: compose_after(second(budget, j, params, v), first, i, params)
    case Some{Lift{Raise{h, n, Lift{ShareRef{i}}}}}: first(budget, i, params, v)
    case Some{Lift{ParamRef{h, +i}}}: spend(budget, 1n+i, n => call_reference(List.get(&2, Value, params, i), h, i, first, v, n))
    case Some{Lift{Bind{h, ts, Lift{ShareRef{+i}}}}}: spend(budget, cell_tariff(cells, i), n => run_bind(cell_signature(cells, i), h, ts, i, params, first, v, n))
    case Some{Stage{Sig{u, +s, a, b}, +t, +e, Lift{ShareRef{+i}}}}:
      match env:
        case Env{ports, +gs}: stage_grants(gs,Sig{u,s,a,b},s,t,e,cells,Env{ports,gs},i,params,v,first,budget)
    case _: Meter{Cut{InvalidGraph{}, 0n}, budget}

def run(+depth: Nat, fuel: Nat, +cells: List<&2, Cell>, +id: Nat, +env: Env, params: List<&2, Value>, v: Value, +order: Schedule) -> Work:
  match depth fuel:
    case _ 0n: Meter{Cut{OutOfFuel{}, 0n}, 0n}
    case 0n 1n+n: Meter{Cut{InvalidGraph{}, 0n}, 1n+n}
    case 1n+d 1n+n:
      charged(1n, spend(n, cell_tariff(cells, id), left => step_node(lookup_cell(cells, id), cells, left, params, v, env, order, f => i => p => x => run(d, f, cells, i, env, p, x,
          order), f => i => p => x => run(d, f, cells, i, env, p, x, order))))

def evaluate_input(valid: Bool, cells: List<&2, Cell>, id: Nat, e: Env, v: Value, +fuel: Nat, order: Schedule) -> Work:
  match valid:
    case False{}: Meter{Cut{BadArgument{}, 0n}, fuel}
    case True{}: run(fuel, fuel, cells, id, e, [], v, order)

# Only the root address, checked signature and bounded cell pool are live.
type AdmittedDAG is Data:
  Admitted{root: Nat, signature: Header, cells: List<&2, Cell>}

def admitted_index(r: Result<&2, &2, Unit, Built(Address)>) -> Maybe<&2, AdmittedDAG>:
  match r:
    case Fail{err}: None{}
    case Done{Tuple{At{id, h}, Arena{cells, n, refs, next, keys}}}: Some{Admitted{id, h, cells}}

def activate(program: Maybe<&2, AdmittedDAG>, +fuel: Nat, e: Env, +v: Value, order: Schedule) -> Work:
  match program:
    case None{}: Meter{Cut{InvalidGraph{}, 0n}, fuel}
    case Some{Admitted{id, h, cells}}: evaluate_input(inhabits(v, header_dom(h)), cells, id, e, v, fuel, order)

def cached_root(cells: List<&2,Cell>, id: Nat, size: Nat) -> Bool:
  match cells size:
    case Con{Entry{_,_,_,newest,_},_} 1n+ +n: Nat.is_lt(n,65536n) && (Nat.is_eq(newest,n) && Nat.is_le(id,n))
    case _ _: False{}

def cached_input(index: Result<&2,&2,Unit,Built(Address)>, +fuel: Nat, e: Env, +v: Value, order: Schedule) -> Work:
  match index:
    case Fail{_}: Meter{Cut{InvalidGraph{},0n},fuel}
    case Done{Tuple{At{+id,+h},Arena{+cells,size,_,_,_}}}:
      branch(Work,cached_root(cells,id,size),
          u => check_work(fuel,[Signature{h}],n => activate(Some{Admitted{id,h,cells}},n,e,v,order)),
          u => Meter{Cut{InvalidGraph{},0n},fuel})

# Cached arena compatibility entry. Validate the activation's input and
# environment for each request, including requests that eventually cut.
def eval_index(index: Result<&2, &2, Unit, Built(Address)>, +fuel: Nat, +e: Env, +v: Value, order: Schedule) -> Work:
  branch(Work, Nat.is_le(fuel,4294967295n),
      u => check_work(fuel,environment_items(e,v,[]),n => cached_input(index,n,e,v,order)),
      u => Meter{Cut{BudgetOverflow{},0n},0n})

type Reservation is Data:
  Funded{unused: Nat, paid: Nat}
  Unfunded{fault: Fault, unused: Nat, paid: Nat}

def fund_index(+left: Nat, +tariff: Nat, +checked: Nat) -> Reservation:
  branch(Reservation, Nat.is_le(tariff,left), u => Funded{Nat.sub(left,tariff),Nat.add(checked,tariff)},
      u => Unfunded{OutOfFuel{},0n,Nat.add(checked,left)})

# One comparison quantum covers one field against a bounded AVL search
# path. One pool-read quantum covers sixteen links. The census bounds the
# number of full pool sweeps before interning, including rejected inserts.
def interning_tariff(+nodes: Nat, checked: Nat) -> Nat:
  Nat.add(Nat.mul(nodes,read_blocks(Nat.sub(nodes,1n))),checked)

def reserve_index(scan: Inspection) -> Reservation:
  match scan:
    case Rejected{fault, left, paid}: Unfunded{fault,left,paid}
    case Inspected{+left, +nodes, +checked}:
      # List-backed reference and scope work takes at most a pool sweep per
      # syntax node. Field work sizes key construction and comparison.
      fund_index(left,interning_tariff(nodes,checked),checked)

type AdmissionResult is Data:
  AcceptedProgram{program: AdmittedDAG, env: Env, input: Value, fuel: Nat, energy_bill: Nat}
  DeclinedProgram{fault: Fault, fuel: Nat, energy_bill: Nat}

def typed_program(ok: Bool, p: AdmittedDAG, e: Env, v: Value, left: Nat, paid: Nat) -> AdmissionResult:
  match ok:
    case True{}: AcceptedProgram{p,e,v,left,paid}
    case False{}: DeclinedProgram{BadArgument{},left,paid}

def bind_program(p: Maybe<&2, AdmittedDAG>, e: Env, +v: Value, left: Nat, paid: Nat) -> AdmissionResult:
  match p:
    case None{}: DeclinedProgram{InvalidGraph{},left,paid}
    case Some{Admitted{id,+h,cells}}: typed_program(inhabits(v,header_dom(h)),Admitted{id,h,cells},e,v,left,paid)

def prepare(reservation: Reservation, g: DAG, e: Env, v: Value) -> AdmissionResult:
  match reservation:
    case Unfunded{c,n,b}: DeclinedProgram{c,n,b}
    case Funded{n,b}: bind_program(admitted_index(index_graph(g,[])(Arena{[],0n,[],0n,EmptyKeys{}})), e,v,n,b)

def run_admission(admission: AdmissionResult) -> Work:
  match admission:
    case DeclinedProgram{c,n,b}: Meter{Cut{c,b},n}
    case AcceptedProgram{Admitted{id,h,cells},e,v,+n,b}: charged(b,run(n,n,cells,id,e,[],v,LeftFirst{}))

def admission_scan(fuel: Nat, e: Env, v: Value, g: DAG) -> Inspection:
  inspect(1048576n,fuel,Syntax{g,64n} <> environment_items(e,v,[]),0n,0n)

def live_budget(fuel: Nat) -> Bool:
  match fuel:
    case 0n: False{}
    case 1n+n: Nat.is_lt(n,4294967295n)

def budget_fault(fuel: Nat) -> Fault:
  match fuel:
    case 0n: OutOfFuel{}
    case 1n+n: BudgetOverflow{}

def admission_quote(+fuel: Nat, e: Env, v: Value, g: DAG) -> Reservation:
  branch(Reservation,live_budget(fuel),u => reserve_index(admission_scan(fuel,e,v,g)),
      u => Unfunded{budget_fault(fuel),0n,0n})

def admit(fuel: Nat, +e: Env, +v: Value, +g: DAG) -> AdmissionResult:
  prepare(admission_quote(fuel,e,v,g),g,e,v)

def request(fuel: Nat, e: Env, v: Value, g: DAG) -> Work:
  run_admission(admit(fuel,e,v,g))

def eval(fuel: Nat, env: Env, port_val: Value, dag: DAG) -> EvalResult:
  settle(request(fuel, env, port_val, dag))
# Elaborate a declared finite repetition into ordinary ordered compositions.
# LowZero and LowOne extend the binary representation of count+1. Each
# squaring has two equal edges, which the pool merges before wire emission.
def square_transition(sig: Header, +at: Address) -> Builder(Address):
  store_compose(sig, at, at)

def positive_power(count_minus_one: UInt, +sig: Header, +body: Address) -> Builder(Address):
  match count_minus_one:
    case End{}: Builder.pure(Address, body)
    case LowZero{n}:
      Builder.bind(Address, Address, positive_power(n, sig, body), at => square_transition(sig, at))
    case LowOne{n}:
      do Builder<Address>:
        half : Address <- positive_power(n, sig, body)
        square : Address <- square_transition(sig, half)
        store_compose(sig, body, square)

def power_checked(ok: Bool, count: UInt, sig: Header, at: Address) -> Builder(Address):
  match ok count:
    case False{} _: state => Fail{Unit{}}
    case True{} End{}: index_graph(Top0{sig, Wire{}}, [])
    case True{} LowZero{x}: positive_power(uint_pred(LowZero{x}), sig, at)
    case True{} LowOne{x}: positive_power(uint_pred(LowOne{x}), sig, at)

def repeat_at(count: UInt, +sig: Header, +at: Address) -> Builder(Address):
  match at:
    case At{i, h}:
      power_checked(compose_ok(sig, h, h), count, sig, at)

def repeat_transition(count: UInt, sig: Header, body: DAG) -> Result<&2, &2, Unit, DAG>:
  canonical_root(Builder.next(Address, Address, intern(body), at => repeat_at(count, sig, at)))
def definitions(g: DAG) -> Nat:
  match g:
    case Tensor{h, a, b}: Nat.add(definitions(a), definitions(b))
    case Compose{h, a, b}: Nat.add(definitions(a), definitions(b))
    case Stage{h, s, e, x}: definitions(x)
    case Lift{Raise{h, u, x}}: definitions(x)
    case Lift{Bind{h, ts, x}}: definitions(x)
    case Lift{ShareDef{x}}: 1n+definitions(x)
    case _: 0n

def relocate(g: DAG, +offset: Nat) -> DAG:
  match g:
    case Tensor{h, a, b}: Tensor{h, relocate(a, offset), relocate(b, offset)}
    case Compose{h, a, b}: Compose{h, relocate(a, offset), relocate(b, offset)}
    case Stage{h, s, e, x}: Stage{h, s, e, relocate(x, offset)}
    case Lift{Raise{h, u, x}}: Lift{Raise{h, u, relocate(x, offset)}}
    case Lift{Bind{h, ts, x}}: Lift{Bind{h, ts, relocate(x, offset)}}
    case Lift{ShareDef{x}}: Lift{ShareDef{relocate(x, offset)}}
    case Lift{ShareRef{i}}: Lift{ShareRef{Nat.add(offset, i)}}
    case other: other

def rebase(offset: Nat, b: DAG) -> DAG:
  match offset:
    case 0n: b
    case 1n+n: relocate(b, 1n+n)

def linked_tensor(h: Header, +l: DAG, r: DAG) -> DAG:
  Tensor{h, l, rebase(definitions(l), r)}

def linked_compose(h: Header, +l: DAG, r: DAG) -> DAG:
  Compose{h, l, rebase(definitions(l), r)}

def retype(h: Header, dom: Ty, cod: Ty) -> Header:
  match h:
    case Sig{u, s, old_dom, old_cod}: Sig{u, s, dom, cod}

def cases_signature(+h: Header, key: Ty) -> Header:
  +arm = {Fun{header_dom(h), header_cod(h)} : Ty}
  retype(h, Prod{key, Prod{arm, arm}}, arm)

def alternatives_sig(h: Header) -> Header:
  cases_signature(h, TBool{})

def sum_offer(h: Header, a: Ty, b: Ty, id: Nat) -> Binding:
  +sig = cases_signature(h, Sum{a, b})
  Exhibit{id, header_dom(sig), header_cod(sig), SumAlternatives{}}

def alternatives_offer(h: Header, id: Nat) -> Binding:
  +s = alternatives_sig(h)
  Exhibit{id, header_dom(s), header_cod(s), BoolAlternatives{}}

# Both alternatives are closed over one argument of the original domain.
# Tensor constructs two suspended definitions. Structural Bool elimination
# selects one closure. The final composition applies it to the original input.
def constructor_case(+h: Header, +key: Ty, port: Nat, selector: DAG, if_false: DAG, if_true: DAG) -> DAG:
  +a = header_dom(h)
  +z = header_cod(h)
  +arm = {Fun{a, z} : Ty}
  +suspend = retype(h, TUnit{}, arm)
  f = {Lift{Bind{suspend, [a], if_false}} : DAG}
  t = {Lift{Bind{suspend, [a], if_true}} : DAG}
  +units = {Prod{TUnit{}, TUnit{}} : Ty}
  +arms = {Prod{arm, arm} : Ty}
  choices = linked_tensor(retype(h, units, arms), f, t)
  source = {Lift{ParamRef{retype(h, TUnit{}, a), 0n}} : DAG}
  bit = {Compose{retype(h, TUnit{}, key), selector, source} : DAG}
  +skeleton = {Prod{TUnit{}, units} : Ty}
  +offered = {Prod{key, arms} : Ty}
  build = linked_tensor(retype(h, skeleton, offered), bit, choices)
  empty = {Top0{retype(h, a, skeleton), Literal{VPair{VUnit{}, VPair{VUnit{}, VUnit{}}}}} : DAG}
  offer = {Compose{retype(h, a, offered), build, empty} : DAG}
  select = {Compose{retype(h, a, arm), Top0{cases_signature(h, key), Input{port}}, offer} : DAG}
  +invoke = retype(h, arm, z)
  argument = {Lift{ParamRef{retype(h, arm, a), 1n}} : DAG}
  function = {Lift{ParamRef{h, 0n}} : DAG}
  call = {Lift{Bind{invoke, [arm], Compose{invoke, function, argument}}} : DAG}
  Lift{Bind{h, [a], Compose{h, call, select}}}

def bool_case(h: Header, port: Nat, selector: DAG, if_false: DAG, if_true: DAG) -> DAG:
  constructor_case(h, TBool{}, port, selector, if_false, if_true)

def sum_case(h: Header, a: Ty, b: Ty, port: Nat, selector: DAG, on_left: DAG, on_right: DAG) -> DAG:
  constructor_case(h, Sum{a, b}, port, selector, on_left, on_right)

# A field projection is itself a parameterized definition, including its
# full product type. De Bruijn zero denotes the rightmost declared field.
def field_projection(+h: Header, +left: Ty, +right: Ty, +first: Bool) -> DAG:
  +arg = {Prod{left, right} : Ty}
  +out = Bool.pick(Ty, first, left, right)
  +sig = retype(h, arg, out)
  Lift{Bind{sig, [left, right], Lift{ParamRef{sig, Bool.pick(Nat, first, 1n, 0n)}}}}

def carry_alternatives(+a: Bool, +b: Bool) -> Value:
  VPair{digit_value(a, b, False{}), digit_value(a, b, True{})}

# An elimination has exactly two exhibited alternatives. A selector in
# the surrounding three-bit binder chooses a field. The inner binder holds
# the remaining literal alternatives, so previously discarded fields can
# never be read by a later digit.
def digit_choice(+h: Header, +out: Ty, bit_index: Nat, port: Nat) -> DAG:
  +alternatives = {Prod{out, out} : Ty}
  +dom = {Prod{TBool{}, alternatives} : Ty}
  +units = {Prod{TUnit{}, TUnit{}} : Ty}
  +sig = retype(h, alternatives, out)
  test = {Lift{ParamRef{retype(h, TUnit{}, TBool{}), 1n+bit_index}} : DAG}
  choices = {Lift{ParamRef{retype(h, TUnit{}, alternatives), 0n}} : DAG}
  wires = {Tensor{retype(h, units, dom), test, choices} : DAG}
  unit_pair = {Top0{retype(h, alternatives, units), Literal{VPair{VUnit{}, VUnit{}}}} : DAG}
  args = {Compose{retype(h, alternatives, dom), wires, unit_pair} : DAG}
  elim = {Top0{retype(h, dom, out), Input{port}} : DAG}
  Lift{Bind{sig, [alternatives], Compose{sig, elim, args}}}

# The immutable eight Bool alternatives are generated from parity and
# majority, encoded as typed operands, and charged in full. Runtime uses
# three structural selections in operand, operand, incoming-carry order.
def carry_step(+h: Header, +port: Nat) -> DAG:
  +out = {Prod{TBool{}, TBool{}} : Ty}
  +c = {Prod{out, out} : Ty}
  +b = {Prod{c, c} : Ty}
  +a = {Prod{b, b} : Ty}
  +dom = {Prod{TBool{}, out} : Ty}
  +sig = retype(h, dom, out)
  lo = {VPair{carry_alternatives(False{}, False{}), carry_alternatives(False{}, True{})} : Value}
  hi = {VPair{carry_alternatives(True{}, False{}), carry_alternatives(True{}, True{})} : Value}
  basis = {Top0{retype(h, dom, a), Literal{VPair{lo, hi}}} : DAG}
  first = {Compose{retype(h, dom, b), digit_choice(h, b, 2n, port), basis} : DAG}
  second = {Compose{retype(h, dom, c), digit_choice(h, c, 1n, port), first} : DAG}
  Lift{Bind{sig, [TBool{}, TBool{}, TBool{}], Compose{sig, digit_choice(h, out, 0n, port), second}}}

def compose_maps(+grade: Header, a: Ty, z: Ty, after: DAG, before: DAG) -> DAG:
  linked_compose(retype(grade, a, z), after, before)

def identity(+grade: Header, +t: Ty) -> DAG:
  Top0{retype(grade, t, t), Wire{}}

# The parameter is reusable. Each affine tensor arm is supplied its own
# Unit wire, and obtains the closed-over value by lexical substitution.
def pair_maps(+grade: Header, +a: Ty, +b: Ty, +c: Ty, l: DAG, r: DAG) -> DAG:
  +dest = {Prod{b, c} : Ty}
  +sig = retype(grade, a, dest)
  +units = {Prod{TUnit{}, TUnit{}} : Ty}
  +read = {Lift{ParamRef{retype(grade, TUnit{}, a), 0n}} : DAG}
  left = compose_maps(grade, TUnit{}, b, l, read)
  right = compose_maps(grade, TUnit{}, c, r, read)
  paired = linked_tensor(retype(grade, units, dest), left, right)
  split = {Top0{retype(grade, a, units), Literal{VPair{VUnit{}, VUnit{}}}} : DAG}
  Lift{Bind{sig, [a], Compose{sig, paired, split}}}

def word_zero(width: Nat) -> Value:
  match width:
    case 0n: VUnit{}
    case 1n+k: VPair{VBool{False{}}, word_zero(k)}

def carry_dom(+w: Ty) -> Ty:
  Prod{w, Prod{w, TBool{}}}

def full_adder_sig(h: Header) -> Header:
  retype(h, Prod{TBool{}, Prod{TBool{}, TBool{}}}, Prod{TBool{}, TBool{}})

def parameter(h: Header, dom: Ty, cod: Ty, index: Nat) -> DAG:
  Lift{ParamRef{retype(h, dom, cod), index}}

def result_binder(h: Header, cod: Ty, +fields: List<&2,Ty>, body: DAG) -> DAG:
  Lift{Bind{retype(h,tuple_ty(fields),cod),fields,body}}

def bind_result(+h: Header, dom: Ty, +cod: Ty, fields: List<&2,Ty>, produce: DAG, body: DAG) -> DAG:
  linked_compose(retype(h,dom,cod),result_binder(h,cod,fields,body),produce)

# The carry circuit is freshly generated from lexical references. All of
# its wires are local, so composing its pieces requires no DFS-ID rebasing.
def bind_local(+h: Header, dom: Ty, +cod: Ty, fields: List<&2,Ty>, produce: DAG, body: DAG) -> DAG:
  Compose{retype(h,dom,cod),result_binder(h,cod,fields,body),produce}

# Read three lexical operands on separate Unit wires, with the declared
# product association. No original affine input is consumed by both arms.
def register_triple(+h: Header, +dom: Ty, +a: Ty, +b: Ty, +c: Ty, ia: Nat, ib: Nat, ic: Nat, associate_left: Bool) -> DAG:
  match associate_left:
    case False{}:
      +units = {Prod{TUnit{}, TUnit{}} : Ty}
      +input = {Prod{TUnit{}, units} : Ty}
      +bc = {Prod{b, c} : Ty}
      +out = {Prod{a, bc} : Ty}
      right = {Tensor{retype(h, units, bc), parameter(h, TUnit{}, b, ib), parameter(h, TUnit{}, c, ic)} : DAG}
      args = {Tensor{retype(h, input, out), parameter(h, TUnit{}, a, ia), right} : DAG}
      empty = {Top0{retype(h, dom, input), Literal{VPair{VUnit{}, VPair{VUnit{}, VUnit{}}}}} : DAG}
      Compose{retype(h, dom, out), args, empty}
    case True{}:
      +units = {Prod{TUnit{}, TUnit{}} : Ty}
      +input = {Prod{units, TUnit{}} : Ty}
      +ab = {Prod{a, b} : Ty}
      +out = {Prod{ab, c} : Ty}
      left = {Tensor{retype(h, units, ab), parameter(h, TUnit{}, a, ia), parameter(h, TUnit{}, b, ib)} : DAG}
      args = {Tensor{retype(h, input, out), left, parameter(h, TUnit{}, c, ic)} : DAG}
      empty = {Top0{retype(h, dom, input), Literal{VPair{VPair{VUnit{}, VUnit{}}, VUnit{}}}} : DAG}
      Compose{retype(h, dom, out), args, empty}

def carry_fold(+width: Nat, +h: Header, +port: Nat) -> DAG:
  match width:
    case 0n:
      field_projection(h, TUnit{}, Prod{TUnit{}, TBool{}}, False{})
    case 1n+k:
      +tail = word_type(k)
      +word = {Prod{TBool{}, tail} : Ty}
      +dom = carry_dom(word)
      +out = {Prod{word, TBool{}} : Ty}
      +bits = {Prod{TBool{}, TBool{}} : Ty}
      +smaller = {Prod{tail, TBool{}} : Ty}
      # Bind a then b. The inner frame is [tail-b,b0,tail-a,a0,carry,...].
      triple = register_triple(h, word, TBool{}, TBool{}, TBool{}, 3n, 1n, 4n, False{})
      digit = {Compose{retype(h, word, bits), carry_step(h, port), triple} : DAG}
      # After the full adder, [next-carry,sum-bit] precedes those fields.
      tails = register_triple(h, bits, tail, tail, TBool{}, 4n, 2n, 0n, False{})
      fold = {Compose{retype(h, bits, smaller), carry_fold(k, h, port), tails} : DAG}
      # After the tail fold, [overflow,tail-sum,next-carry,sum-bit,...].
      collect = register_triple(h, smaller, TBool{}, tail, TBool{}, 3n, 1n, 0n, True{})
      with_tail = bind_local(h, bits, out, [tail, TBool{}], fold, collect)
      with_digit = bind_local(h, word, out, [TBool{}, TBool{}], digit, with_tail)
      with_b = bind_local(h, word, out, [TBool{}, tail], parameter(h, word, word, 3n), with_digit)
      with_a = bind_local(h, dom, out, [TBool{}, tail], parameter(h, dom, word, 2n), with_b)
      Lift{Bind{retype(h, dom, out), [word, word, TBool{}], with_a}}

def add_words(+width: Nat, +h: Header, port: Nat) -> DAG:
  +word = word_type(width)
  +dom = {Prod{word, word} : Ty}
  a = field_projection(h, word, word, True{})
  b = field_projection(h, word, word, False{})
  cin = {Top0{retype(h, dom, TBool{}), Literal{VBool{False{}}}} : DAG}
  args = pair_maps(h, dom, word, Prod{word, TBool{}}, a, pair_maps(h, dom, word, TBool{}, b, cin))
  compose_maps(h, dom, Prod{word, TBool{}}, carry_fold(width, h, port), args)

def successor(+width: Nat, +h: Header, port: Nat) -> DAG:
  +word = word_type(width)
  zero = {Top0{retype(h, word, word), Literal{word_zero(width)}} : DAG}
  cin = {Top0{retype(h, word, TBool{}), Literal{VBool{True{}}}} : DAG}
  args = pair_maps(h, word, word, Prod{word, TBool{}}, identity(h, word), pair_maps(h, word, word, TBool{}, zero, cin))
  compose_maps(h, word, Prod{word, TBool{}}, carry_fold(width, h, port), args)
def extend_word(+width: Nat, +extra: Nat, +h: Header) -> DAG:
  match width:
    case 0n: Top0{retype(h, TUnit{}, word_type(extra)), Literal{word_zero(extra)}}
    case 1n+k:
      Tensor{retype(h, word_type(1n+k), word_type(1n+Nat.add(k, extra))), identity(h, TBool{}), extend_word(k, extra, h)}

def and_sig(h: Header) -> Header:
  retype(h, Prod{TBool{}, TBool{}}, TBool{})

def mask_word(+width: Nat, +h: Header, +port: Nat) -> DAG:
  match width:
    case 0n: Top0{retype(h, Prod{TBool{}, TUnit{}}, TUnit{}), One{}}
    case 1n+k:
      +tail = word_type(k)
      +word = {Prod{TBool{}, tail} : Ty}
      +dom = {Prod{TBool{}, word} : Ty}
      +control = field_projection(h, TBool{}, word, True{})
      +input = field_projection(h, TBool{}, word, False{})
      low = compose_maps(h, dom, TBool{}, field_projection(h, TBool{}, tail, True{}), input)
      rest = compose_maps(h, dom, tail, field_projection(h, TBool{}, tail, False{}), input)
      +sig = and_sig(h)
      gate = bool_case(sig, port, field_projection(h, TBool{}, TBool{}, True{}), Top0{sig, Literal{VBool{False{}}}}, field_projection(h,
          TBool{}, TBool{}, False{}))
      digit = compose_maps(h, dom, TBool{}, gate, pair_maps(h, dom, TBool{}, TBool{}, control, low))
      more = compose_maps(h, dom, tail, mask_word(k, h, port), pair_maps(h, dom, TBool{}, tail, control, rest))
      pair_maps(h, dom, TBool{}, tail, digit, more)

# Schoolbook multiplication returns all m+n bits, even across a carry chain.
# A low-bit partial product is added to twice the recursively smaller one.
def mul_words(+m: Nat, +n: Nat, +h: Header, +and_port: Nat, +carry_port: Nat) -> DAG:
  match m:
    case 0n:
      +w = word_type(n)
      Top0{retype(h, Prod{TUnit{}, w}, w), Literal{word_zero(n)}}
    case 1n+k:
      +wa = word_type(1n+k)
      +wb = word_type(n)
      +tail = word_type(k)
      +dom = {Prod{wa, wb} : Ty}
      +len = {1n+Nat.add(k, n) : Nat}
      +result = word_type(len)
      +a = field_projection(h, wa, wb, True{})
      +b = field_projection(h, wa, wb, False{})
      lo = compose_maps(h, dom, TBool{}, field_projection(h, TBool{}, tail, True{}), a)
      ar = compose_maps(h, dom, tail, field_projection(h, TBool{}, tail, False{}), a)
      bit_args = pair_maps(h, dom, TBool{}, wb, lo, b)
      masked = compose_maps(h, dom, wb, mask_word(n, h, and_port), bit_args)
      partial = compose_maps(h, dom, result, extend_word(n, 1n+k, h), masked)
      tail_args = pair_maps(h, dom, tail, wb, ar, b)
      +short = word_type(Nat.add(k, n))
      previous = compose_maps(h, dom, short, mul_words(k, n, h, and_port, carry_port), tail_args)
      zero_bit = {Top0{retype(h, dom, TBool{}), Literal{VBool{False{}}}} : DAG}
      shifted = pair_maps(h, dom, TBool{}, short, zero_bit, previous)
      operands = pair_maps(h, dom, result, result, partial, shifted)
      total = compose_maps(h, dom, Prod{result, TBool{}}, add_words(len, h, carry_port), operands)
      compose_maps(h, dom, result, field_projection(h, result, TBool{}, True{}), total)
type Axis is Data:
  W{}
  X{}
  Y{}
  Z{}

def match_axis(index: Axis, +h: Header, +s: Ty, +two: Ty, +three: Ty, +four: Ty) -> DAG:
  match index:
    case W{}: field_projection(h, s, three, True{})
    case X{}: compose_maps(h, four, s, field_projection(h, s, two, True{}), field_projection(h, s, three, False{}))
    case Y{}:
      yz = compose_maps(h, four, two, field_projection(h, s, two, False{}), field_projection(h, s, three, False{}))
      compose_maps(h, four, s, field_projection(h, s, s, True{}), yz)
    case Z{}:
      yz = compose_maps(h, four, two, field_projection(h, s, two, False{}), field_projection(h, s, three, False{}))
      compose_maps(h, four, s, field_projection(h, s, s, False{}), yz)

def coordinate_wire(+h: Header, +s: Ty, index: Axis) -> DAG:
  +two = {Prod{s, s} : Ty}
  +three = {Prod{s, two} : Ty}
  +four = four_type(s)
  match_axis(index, h, s, two, three, four)

def pack_four(+h: Header, +dom: Ty, +s: Ty, w: DAG, x: DAG, y: DAG, z: DAG) -> DAG:
  +two = {Prod{s, s} : Ty}
  yz = pair_maps(h, dom, s, s, y, z)
  xyz = pair_maps(h, dom, s, two, x, yz)
  pair_maps(h, dom, s, Prod{s, two}, w, xyz)

def binary_at(+h: Header, +dom: Ty, +s: Ty, op: DAG, l: DAG, r: DAG) -> DAG:
  compose_maps(h, dom, s, op, pair_maps(h, dom, s, s, l, r))

def hamilton_term(+h: Header, +s: Ty, mul: DAG, left: Axis, right: Axis) -> DAG:
  +q = four_type(s)
  +dom = {Prod{q, q} : Ty}
  a = compose_maps(h, dom, s, coordinate_wire(h, s, left), field_projection(h, q, q, True{}))
  b = compose_maps(h, dom, s, coordinate_wire(h, s, right), field_projection(h, q, q, False{}))
  binary_at(h, dom, s, mul, a, b)

# Scalar operator arguments are ordinary DAGs and remain visible to
# interning, charging and both codecs. No port performs a Hamilton product.
def hamilton_circuit(+h: Header, +s: Ty, +add: DAG, +sub: DAG, +mul: DAG) -> DAG:
  +q = four_type(s)
  +dom = {Prod{q, q} : Ty}
  w0 = hamilton_term(h, s, mul, W{}, W{})
  w1 = binary_at(h, dom, s, sub, w0, hamilton_term(h, s, mul, X{}, X{}))
  w2 = binary_at(h, dom, s, sub, w1, hamilton_term(h, s, mul, Y{}, Y{}))
  w3 = binary_at(h, dom, s, sub, w2, hamilton_term(h, s, mul, Z{}, Z{}))
  x0 = hamilton_term(h, s, mul, W{}, X{})
  x1 = binary_at(h, dom, s, add, x0, hamilton_term(h, s, mul, X{}, W{}))
  x2 = binary_at(h, dom, s, add, x1, hamilton_term(h, s, mul, Y{}, Z{}))
  x3 = binary_at(h, dom, s, sub, x2, hamilton_term(h, s, mul, Z{}, Y{}))
  y0 = hamilton_term(h, s, mul, W{}, Y{})
  y1 = binary_at(h, dom, s, sub, y0, hamilton_term(h, s, mul, X{}, Z{}))
  y2 = binary_at(h, dom, s, add, y1, hamilton_term(h, s, mul, Y{}, W{}))
  y3 = binary_at(h, dom, s, add, y2, hamilton_term(h, s, mul, Z{}, X{}))
  z0 = hamilton_term(h, s, mul, W{}, Z{})
  z1 = binary_at(h, dom, s, add, z0, hamilton_term(h, s, mul, X{}, Y{}))
  z2 = binary_at(h, dom, s, sub, z1, hamilton_term(h, s, mul, Y{}, X{}))
  z3 = binary_at(h, dom, s, add, z2, hamilton_term(h, s, mul, Z{}, W{}))
  pack_four(h, dom, s, w3, x3, y3, z3)

def pointwise_term(+h: Header, +s: Ty, op: DAG, +axis: Axis) -> DAG:
  +q = four_type(s)
  +dom = {Prod{q, q} : Ty}
  +coordinate = coordinate_wire(h, s, axis)
  a = compose_maps(h, dom, s, coordinate, field_projection(h, q, q, True{}))
  b = compose_maps(h, dom, s, coordinate, field_projection(h, q, q, False{}))
  binary_at(h, dom, s, op, a, b)

def add_four(+h: Header, +s: Ty, +add: DAG) -> DAG:
  +q = four_type(s)
  pack_four(h, Prod{q, q}, s, pointwise_term(h, s, add, W{}), pointwise_term(h, s, add, X{}), pointwise_term(h, s, add, Y{}),
      pointwise_term(h, s, add, Z{}))

def negate_signed(x: Signed) -> Signed:
  match x:
    case Zed{}: Zed{}
    case Pos{n}: Neg{n}
    case Neg{n}: Pos{n}

def jet_coeff(gamma: Rational, omega: Value) -> Maybe<&2, Value>:
  match gamma omega:
    case Fraction{Neg{x}, d} _: None{}
    case Fraction{n, d} VHQ{Fraction{Zed{}, End{}}, x, y, z}: Some{coordinates(Fraction{negate_signed(n), d}, x, y, z)}
    case _ _: None{}

def jet_body(coeff: Maybe<&2, Value>, forcing: Value, +h: Header, input_port: Nat, output_port: Nat, +add: DAG, sub: DAG,
    mul: DAG) -> Result<&2, &2, Unit, DAG>:
  match coeff forcing:
    case Some{k} VHQ{w, x, y, z}:
      +q = four_type(TRat{})
      coeff_input = {Top0{retype(h, THQ{}, q), Literal{k}} : DAG}
      velocity = {Top0{retype(h, THQ{}, q), Input{input_port}} : DAG}
      product_args = pair_maps(h, THQ{}, q, q, coeff_input, velocity)
      product = compose_maps(h, THQ{}, q, hamilton_circuit(h, TRat{}, add, sub, mul), product_args)
      anchor = {Top0{retype(h, THQ{}, q), Literal{coordinates(w, x, y, z)}} : DAG}
      shift_args = pair_maps(h, THQ{}, q, q, product, anchor)
      sum = compose_maps(h, THQ{}, q, add_four(h, TRat{}, add), shift_args)
      canonicalize(compose_maps(h, THQ{}, THQ{}, Top0{retype(h, q, THQ{}), Input{output_port}}, sum))
    case _ _: Fail{Unit{}}

def jet(h: Header, gamma: Rational, omega: Value, a0: Value, input_port: Nat, output_port: Nat, add: DAG, sub: DAG,
    mul: DAG) -> Result<&2, &2, Unit, DAG>:
  jet_body(jet_coeff(gamma, omega), a0, h, input_port, output_port, add, sub, mul)
# The following records exist during elaboration only. Every composition
# emits an ordinary DAG and is checked again by the production interner.
type Expression is Data:
  MapExpr{sig: Header, graph: DAG}

def expression(g: Expression) -> DAG:
  match g:
    case MapExpr{sig, body}: body

def variable(+h: Header, +a: Ty) -> Expression:
  MapExpr{retype(h, a, a), identity(h, a)}

def constant(+h: Header, +a: Ty, +b: Ty, v: Value) -> Expression:
  +sig = retype(h, a, b)
  MapExpr{sig, Top0{sig, Literal{v}}}

def after_map(e: Expression, z: Ty, f: DAG) -> Expression:
  match e:
    case MapExpr{+s, g}:
      +sig = retype(s, header_dom(s), z)
      MapExpr{sig, linked_compose(sig, f, g)}

def paired(l: Expression, r: Expression) -> Expression:
  match l r:
    case MapExpr{+a, x} MapExpr{+b, y}:
      +dom = header_dom(a)
      +u = header_cod(a)
      +v = header_cod(b)
      MapExpr{retype(a, dom, Prod{u, v}), pair_maps(a, dom, u, v, x, y)}

def projection(+e: Expression, +left: Bool) -> Expression:
  match e:
    case MapExpr{Sig{+u, +s, +dom, Prod{+a, +b}}, g}:
      +h = {Sig{u, s, dom, Bool.pick(Ty, left, a, b)} : Header}
      MapExpr{h, linked_compose(h, field_projection(h, a, b, left), g)}
    case MapExpr{h, g}: MapExpr{h, Bot{h, Refusal{0n}}}

def fst(e: Expression) -> Expression:
  projection(e, True{})

def snd(e: Expression) -> Expression:
  projection(e, False{})

def conditional(bit: Expression, no: Expression, yes: Expression, port: Nat) -> Expression:
  match bit no yes:
    case MapExpr{c, test} MapExpr{+sig, l} MapExpr{h, r}: MapExpr{sig, bool_case(sig, port, test, l, r)}

def bit_constant(h: Header, dom: Ty, x: Bool) -> Expression:
  constant(h, dom, TBool{}, VBool{x})

def invert_bit(+h: Header, port: Nat) -> DAG:
  expression(conditional(variable(h, TBool{}), bit_constant(h, TBool{}, True{}), bit_constant(h, TBool{}, False{}), port))

def complement_word(+width: Nat, +h: Header, +port: Nat) -> DAG:
  match width:
    case 0n: identity(h, TUnit{})
    case 1n+k:
      +w = word_type(1n+k)
      linked_tensor(retype(h, w, w), invert_bit(h, port), complement_word(k, h, port))

def narrow_word(+width: Nat, +extra: Nat, +h: Header) -> DAG:
  match width:
    case 0n: Top0{retype(h, word_type(extra), TUnit{}), One{}}
    case 1n+k: linked_tensor(retype(h, word_type(1n+Nat.add(k, extra)), word_type(1n+k)), identity(h, TBool{}), narrow_word(k, extra, h))

def zero_test(+width: Nat, +h: Header, +port: Nat) -> DAG:
  match width:
    case 0n: Top0{retype(h, TUnit{}, TBool{}), Literal{VBool{True{}}}}
    case 1n+k:
      +w = word_type(1n+k)
      +arg = variable(h, w)
      tail = after_map(snd(arg), TBool{}, zero_test(k, h, port))
      expression(conditional(fst(arg), tail, bit_constant(h, w, False{}), port))

# The carry bit of a + complement(b) + 1 is the unsigned comparison a>=b.
def subtract_words(+width: Nat, +h: Header, +port: Nat) -> DAG:
  +w = word_type(width)
  +dom = {Prod{w, w} : Ty}
  +arg = variable(h, dom)
  b = after_map(snd(arg), w, complement_word(width, h, port))
  triple = paired(fst(arg), paired(b, bit_constant(h, dom, True{})))
  expression(after_map(triple, Prod{w, TBool{}}, carry_fold(width, h, port)))

# Consume one dividend digit, most significant first. Keep an extra bit
# until the trial subtraction chooses the next Euclidean remainder.
def division_digit(+width: Nat, +qwidth: Nat, +h: Header, +port: Nat) -> DAG:
  +w = word_type(width)
  +wide = word_type(1n+width)
  +qw = word_type(qwidth)
  +state = {Prod{Prod{qw, wide}, Prod{TBool{}, w}} : Ty}
  +arg = variable(h, state)
  +prior = fst(arg)
  +fresh = snd(arg)
  +shifted = paired(fst(fresh), after_map(snd(prior), w, narrow_word(width, 1n, h)))
  denom = after_map(snd(fresh), wide, extend_word(width, 1n, h))
  +preserved = paired(fst(prior), shifted)
  # Store the shifted remainder alongside the comparison result.
  diff = after_map(paired(shifted, denom), Prod{wide, TBool{}}, subtract_words(1n+width, h, port))
  preparation = paired(preserved, diff)
  +ready_type = {Prod{Prod{qw, wide}, Prod{wide, TBool{}}} : Ty}
  +ready = variable(h, ready_type)
  +test = snd(snd(ready))
  qnew = paired(test, fst(fst(ready)))
  rnew = conditional(test, snd(fst(ready)), fst(snd(ready)), port)
  output = paired(qnew, rnew)
  expression(after_map(preparation, Prod{word_type(1n+qwidth), wide}, expression(output)))

def division_scan(+digits: Nat, +width: Nat, +h: Header, +port: Nat) -> DAG:
  match digits:
    case 0n:
      +wide = word_type(1n+width)
      Top0{retype(h, Prod{TUnit{}, word_type(width)}, Prod{TUnit{}, wide}), Literal{VPair{VUnit{}, word_zero(1n+width)}}}
    case 1n+k:
      +w = word_type(width)
      +wide = word_type(1n+width)
      +qw = word_type(k)
      +qnext = word_type(1n+k)
      +dom = {Prod{qnext, w} : Ty}
      +arg = variable(h, dom)
      +dividend = fst(arg)
      +denom = snd(arg)
      old = after_map(paired(snd(dividend), denom), Prod{qw, wide}, division_scan(k, width, h, port))
      frame = paired(old, paired(fst(dividend), denom))
      expression(after_map(frame, Prod{qnext, wide}, division_digit(width, k, h, port)))

def divmod_words(+width: Nat, +h: Header, +port: Nat) -> DAG:
  +w = word_type(width)
  +wide = word_type(1n+width)
  +dom = {Prod{w, w} : Ty}
  +arg = variable(h, dom)
  test = after_map(snd(arg), TBool{}, zero_test(width, h, port))
  +ready = variable(h, Prod{w, wide})
  finish = paired(fst(ready), after_map(snd(ready), w, narrow_word(width, 1n, h)))
  positive = after_map(after_map(arg, Prod{w, wide}, division_scan(width, width, h, port)), dom, expression(finish))
  +sig = retype(h, dom, dom)
  expression(conditional(test, positive, MapExpr{sig, Bot{sig, Refusal{1n}}}, port))

def euclid_step(+width: Nat, +h: Header, +port: Nat) -> DAG:
  +w = word_type(width)
  +dom = {Prod{w, w} : Ty}
  +arg = variable(h, dom)
  +b = snd(arg)
  zero = after_map(b, TBool{}, zero_test(width, h, port))
  remainder = snd(after_map(arg, dom, divmod_words(width, h, port)))
  expression(conditional(zero, paired(b, remainder), arg, port))

def gcd_words(+width: Nat, +h: Header, port: Nat) -> Result<&2, &2, Unit, DAG>:
  +w = word_type(width)
  +dom = {Prod{w, w} : Ty}
  +sig = retype(h, dom, dom)
  # In two nonterminal Euclidean steps the larger magnitude at least halves.
  repeated = repeat_transition(operand(1n+Nat.double(width)), sig, euclid_step(width, h, port))
  Result.map(&2, &2, Unit, DAG, DAG, body => linked_compose(retype(h, dom, w), field_projection(h, w, w, True{}), body), repeated)
type ScalarOperation is Data:
  Addition{}
  Subtraction{}
  Multiplication{}

def rational_input(+width: Nat, +h: Header, port: Nat) -> Expression:
  +parts = rational_parts_type(width)
  +sig = retype(h, TRat{}, parts)
  +view = {Top0{sig, Input{port}} : DAG}
  +source = variable(h, Prod{TRat{}, TRat{}})
  paired(after_map(fst(source), parts, view), after_map(snd(source), parts, view))

def multiply_magnitudes(l: Expression, r: Expression, +width: Nat, +h: Header, +port: Nat) -> Expression:
  +twice = Nat.double(width)
  raw = after_map(paired(l, r), word_type(twice), mul_words(width, width, h, port, port))
  after_map(raw, word_type(1n+twice), extend_word(twice, 1n, h))

def xor_bits(l: Expression, +r: Expression, +h: Header, +port: Nat) -> Expression:
  conditional(l, r, after_map(r, TBool{}, invert_bit(h, port)), port)

def multiplication_parts(+width: Nat, +h: Header, +port: Nat, value_port: Nat) -> DAG:
  +parts = rational_parts_type(width)
  +dom = {Prod{parts, parts} : Ty}
  +arg = variable(h, dom)
  +l = fst(arg)
  +r = snd(arg)
  sign = xor_bits(fst(l), fst(r), h, port)
  numerator = multiply_magnitudes(fst(snd(l)), fst(snd(r)), width, h, port)
  denominator = multiply_magnitudes(snd(snd(l)), snd(snd(r)), width, h, port)
  assembled = paired(sign, paired(numerator, denominator))
  expression(after_map(rational_input(width, h, value_port), rational_parts_type(1n+Nat.double(width)), expression(assembled)))

# State for a signed sum is (left-sign,(right-sign,(a*d,(c*b,b*d)))).
def signed_frame(+width: Nat, +h: Header, +port: Nat, subtract: Bool) -> DAG:
  +part = rational_parts_type(width)
  +dom = {Prod{part, part} : Ty}
  +arg = variable(h, dom)
  +l = fst(arg)
  +r = snd(arg)
  +sign = fst(r)
  sign_b = Bool.pick(Expression, subtract, after_map(sign, TBool{}, invert_bit(h, port)), sign)
  ac = multiply_magnitudes(fst(snd(l)), snd(snd(r)), width, h, port)
  bc = multiply_magnitudes(fst(snd(r)), snd(snd(l)), width, h, port)
  denominator = multiply_magnitudes(snd(snd(l)), snd(snd(r)), width, h, port)
  expression(paired(fst(l), paired(sign_b, paired(ac, paired(bc, denominator)))))

def signed_frame_type(+w: Ty) -> Ty:
  Prod{TBool{}, Prod{TBool{}, Prod{w, Prod{w, w}}}}

def signed_total(+width: Nat, +h: Header, +port: Nat) -> DAG:
  +w = word_type(width)
  +arg = variable(h, signed_frame_type(w))
  +sa = fst(arg)
  +sb = fst(snd(arg))
  +terms = snd(snd(arg))
  +a = fst(terms)
  +b = fst(snd(terms))
  den = snd(snd(terms))
  +pair = {Prod{w, TBool{}} : Ty}
  sum = fst(after_map(paired(a, b), pair, add_words(width, h, port)))
  +ab = after_map(paired(a, b), pair, subtract_words(width, h, port))
  ba = fst(after_map(paired(b, a), pair, subtract_words(width, h, port)))
  +ge = snd(ab)
  magnitude = conditional(ge, ba, fst(ab), port)
  sign = conditional(ge, sb, sa, port)
  differ = xor_bits(sa, sb, h, port)
  +signed = conditional(differ, paired(sa, sum), paired(sign, magnitude), port)
  # Capture the selected sign/magnitude once before attaching the denominator.
  +carry = paired(signed, den)
  +packed = variable(h, Prod{Prod{TBool{}, w}, w})
  result = paired(fst(fst(packed)), paired(snd(fst(packed)), snd(packed)))
  expression(after_map(carry, rational_parts_type(width), expression(result)))

def addition_parts(+width: Nat, +h: Header, +port: Nat, value_port: Nat, subtract: Bool) -> DAG:
  +wide = {1n+Nat.double(width) : Nat}
  raw = rational_input(width, h, value_port)
  frame = after_map(raw, signed_frame_type(word_type(wide)), signed_frame(width, h, port, subtract))
  expression(after_map(frame, rational_parts_type(wide), signed_total(wide, h, port)))

def reduce_parts(+width: Nat, +h: Header, +port: Nat, output_port: Nat, gcd: DAG) -> DAG:
  +w = word_type(width)
  +parts = rational_parts_type(width)
  +arg = variable(h, parts)
  divisor = after_map(snd(arg), w, gcd)
  preparation = paired(arg, divisor)
  +ready = variable(h, Prod{parts, w})
  +source = fst(ready)
  +d = snd(ready)
  +divide = divmod_words(width, h, port)
  +pair = {Prod{w, w} : Ty}
  num = fst(after_map(paired(fst(snd(source)), d), pair, divide))
  den = fst(after_map(paired(snd(snd(source)), d), pair, divide))
  reduced_parts = paired(fst(source), paired(num, den))
  wire = after_map(preparation, parts, expression(reduced_parts))
  expression(after_map(wire, TRat{}, Top0{retype(h, parts, TRat{}), Input{output_port}}))

def scalar_parts(op: ScalarOperation, width: Nat, h: Header, port: Nat, input: Nat) -> DAG:
  match op:
    case Addition{}: addition_parts(width, h, port, input, False{})
    case Subtraction{}: addition_parts(width, h, port, input, True{})
    case Multiplication{}: multiplication_parts(width, h, port, input)

def scalar_circuit(op: ScalarOperation, width: Nat, +h: Header, port: Nat, input: Nat, reduction: DAG) -> DAG:
  linked_compose(retype(h, Prod{TRat{}, TRat{}}, TRat{}), reduction, scalar_parts(op, width, h, port, input))

def scalar_with_gcd(gcd: Result<&2, &2, Unit, DAG>, op: ScalarOperation, +width: Nat, +h: Header, +port: Nat, input: Nat,
    output: Nat) -> Result<&2, &2, Unit, DAG>:
  match gcd:
    case Fail{e}: Fail{e}
    case Done{g}:
      reduction = reduce_parts(1n+Nat.double(width), h, port, output, g)
      canonicalize(scalar_circuit(op, width, h, port, input, reduction))

def scalar_width(width: Nat) -> Bool:
  match width:
    case 0n: False{}
    case 1n+k: Nat.is_lt(k, 256n)

def rational_operator(op: ScalarOperation, +width: Nat, +h: Header, +cases: Nat, input: Nat, output: Nat) -> Result<&2, &2, Unit, DAG>:
  branch(Result<&2, &2, Unit, DAG>, scalar_width(width), u => scalar_with_gcd(gcd_words(1n+Nat.double(width), h, cases), op, width, h, cases,
      input, output), u => Fail{Unit{}})

type Basis is Data:
  Basis{cases: Nat, fraction_view: Nat, fraction_make: Nat, hq_view: Nat, hq_make: Nat, full_add_bit: Nat, hq_mul: Nat, hq_add: Nat}

def numeric_environment(+width: Nat, ids: Basis) -> Env:
  match ids:
    case Basis{p, a, b, x, y, carry, mul, add}:
      Env{[Schema{p, BoolAlternatives{}}, Schema{a, RationalParts{width}}, Schema{b, BuildFraction{1n+Nat.double(width)}}, Schema{x, HQFields{}}, Schema{y, HQValue{}}, Schema{carry, FullAddBit{}}, Schema{mul, HQMul{}}, Schema{add, HQAdd{}}], []}

def compile_jet_ops(gcd: Result<&2, &2, Unit, DAG>, +width: Nat, +h: Header, ids: Basis, gamma: Rational, omega: Value,
    a0: Value) -> Result<&2, &2, Unit, DAG>:
  match gcd ids:
    case Fail{e} _: Fail{e}
    case Done{g} Basis{+p, +a, b, x, y, _, _, _}:
      +reduce = reduce_parts(1n+Nat.double(width), h, p, b, g)
      do Result<&2, &2, Unit, DAG>:
        add : DAG <- canonicalize(scalar_circuit(Addition{}, width, h, p, a, reduce))
        sub : DAG <- canonicalize(scalar_circuit(Subtraction{}, width, h, p, a, reduce))
        mul : DAG <- canonicalize(scalar_circuit(Multiplication{}, width, h, p, a, reduce))
        jet(h, gamma, omega, a0, x, y, add, sub, mul)

def exact_jet(+width: Nat, +h: Header, +ids: Basis, gamma: Rational, omega: Value, a0: Value) -> Result<&2, &2, Unit, DAG>:
  match ids:
    case Basis{p, a, b, x, y, _, _, _}:
      branch(Result<&2, &2, Unit, DAG>, scalar_width(width), u => compile_jet_ops(gcd_words(1n+Nat.double(width), h, p), width, h, ids,
          gamma, omega, a0), u => Fail{Unit{}})
def Bytes() -> Data:
  List<&2, Word(8n)>

def octets(b: Bits) -> Bytes:
  match b:
    case Con{h, Con{g, Con{f, Con{e, Con{d, Con{c, Con{b, Con{a, tail}}}}}}}}: WCon{a, WCon{b, WCon{c, WCon{d, WCon{e, WCon{f, WCon{g, WCon{h, WNil{}}}}}}}}} <> octets(tail)
    case _: []

def octet_bits(bytes: Bytes) -> Bits:
  match bytes:
    case Nil{}: []
    case Con{w, rest}: byte_put(w, octet_bits(rest))

def print_bytes(g: DAG) -> Bytes:
  octets(print_bits(g))

def parse_bytes(bytes: Bytes) -> Result<&2, &2, Unit, DAG>:
  parse_bits(octet_bits(bytes))
type Probe is Data:
  Probe{weight_minus_one: UInt, fuel: Nat, env: Env, input: Value}

def tariff_bill(r: EvalResult) -> Nat:
  outcome_bill(r)

# E(P) uses the same charged result for successes and refusals. Weights
# are positive by construction. The accumulator has the release limb limit.
def weighted_charge(probes: List<&2, Probe>, +g: DAG, total: HQ.Mag) -> Result<&2, &2, Fault, HQ.Mag>:
  match probes:
    case Nil{}: Done{total}
    case Con{Probe{weight, fuel, e, input}, rest}:
      +w = positive_mag(weight)
      amount = HQ.mag_dec(positive_mag(operand(tariff_bill(eval(fuel, e, input, g)))))
      +next = HQ.adc(total, HQ.mag_mul(w, amount), False{})
      branch(Result<&2, &2, Fault, HQ.Mag>, HQ.mag_valid(256n, w) && HQ.mag_valid(256n, next), u => weighted_charge(rest, g, next),
          u => Fail{BudgetOverflow{}})

def energy_bill(g: DAG, probes: List<&2, Probe>) -> Result<&2, &2, Fault, HQ.Mag>:
  weighted_charge(probes, g, HQ.End{})
def word_one(width: Nat) -> Value:
  match width:
    case 0n: VUnit{}
    case 1n+k: VPair{VBool{True{}}, word_zero(k)}

# The request carries its own decreasing binary count. The unselected arm
# stays suspended after zero, including any ports used by the state update.
def counted_step(+width: Nat, +h: Header, +state: Ty, update: DAG, +port: Nat) -> DAG:
  +word = word_type(width)
  +dom = {Prod{word, state} : Ty}
  +arg = variable(h, dom)
  +remaining = fst(arg)
  done = after_map(remaining, TBool{}, zero_test(width, h, port))
  one = constant(h, dom, word, word_one(width))
  difference = after_map(paired(remaining, one), Prod{word, TBool{}}, subtract_words(width, h, port))
  advanced = paired(fst(difference), after_map(snd(arg), state, update))
  expression(conditional(done, advanced, arg, port))

def counted_finish(+width: Nat, +h: Header, +state: Ty, +port: Nat, body: DAG) -> DAG:
  +word = word_type(width)
  +dom = {Prod{word, state} : Ty}
  +arg = variable(h, dom)
  +sig = retype(h, dom, state)
  done = after_map(fst(arg), TBool{}, zero_test(width, h, port))
  deny = {MapExpr{sig, Bot{sig, Refusal{2n}}} : Expression}
  finish = expression(conditional(done, deny, snd(arg), port))
  linked_compose(sig, finish, body)

def counted_transition(+width: Nat, maximum: UInt, +h: Header, +state: Ty, update: DAG, +cases: Nat) -> Result<&2, &2, Unit, DAG>:
  +dom = {Prod{word_type(width), state} : Ty}
  tick = counted_step(width, h, state, update, cases)
  steps = repeat_transition(maximum, retype(h, dom, dom), tick)
  Result.bind(&2, &2, Unit, DAG, DAG, steps, body => canonicalize(counted_finish(width, h, state, cases, body)))
