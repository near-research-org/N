import Base
import ./observed.bend as O

# Little endian. A zero high digit is harmless. Width can grow with carry.
type Bits is Data:
  End{}
  Digit{head: Bool, tail: Bits}

def half(a: Bool, b: Bool) -> Nat:
  match a b:
    case False{} False{}: O.b00()
    case False{} True{}: O.b01()
    case True{} False{}: O.b10()
    case True{} True{}: O.b11()

def low(n: Nat) -> Bool:
  match n:
    case 1n: True{}
    case _: False{}

def high(n: Nat) -> Bool:
  match n:
    case 2n: True{}
    case _: False{}

def sum_bit(a: Bool, b: Bool, c: Bool) -> Bool:
  low(half(low(half(a,b)),c))

def carry(+a: Bool, +b: Bool, c: Bool) -> Bool:
  low(half(high(half(a,b)), high(half(low(half(a,b)),c))))

def bump(+w: Bits, +c: Bool) -> Bits:
  match w:
    case End{}:
      match c:
        case True{}: Digit{True{},End{}}
        case False{}: End{}
    case Digit{a,x}: Digit{low(half(a,c)),bump(x,high(half(a,c)))}

def ripple(+w: Bits, +v: Bits, +c: Bool) -> Bits:
  match w:
    case End{}: bump(v,c)
    case Digit{a,x}:
      match v:
        case End{}: bump(Digit{a,x},c)
        case Digit{b,y}: Digit{sum_bit(a,b,c),ripple(x,y,carry(a,b,c))}

def add(w: Bits, v: Bits) -> Bits:
  ripple(w,v,False{})

def mul(w: Bits, +v: Bits) -> Bits:
  match w:
    case End{}: End{}
    case Digit{a,x}:
      match a:
        case False{}: Digit{False{},mul(x,v)}
        case True{}: add(v,Digit{False{},mul(x,v)})

# Only the boundary conversions and proofs need natural arithmetic.
def encode(n: Nat) -> Bits:
  match n:
    case 0n: End{}
    case 1n+p: bump(encode(p),True{})

def put(b: Bool, n: Nat) -> Nat:
  match b:
    case False{}: n
    case True{}: 1n+n

def value(w: Bits) -> Nat:
  match w:
    case End{}: 0n
    case Digit{a,x}: put(a,Nat.double(value(x)))
