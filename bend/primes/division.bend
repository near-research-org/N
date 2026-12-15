import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O

def trim_head(bit: Bool, xs: B.Bits) -> B.Bits:
  match bit xs:
    case False{} B.End{}: B.End{}
    case b tail: B.Digit{b,tail}

def trim(x: B.Bits) -> B.Bits:
  match x:
    case B.End{}: B.End{}
    case B.Digit{a,xs}: trim_head(a,trim(xs))

def equal(+x: B.Bits, +y: B.Bits) -> Bool:
  O.le(x,y) && O.le(y,x)

# A nonzero divisor has a highest bit. Encode that precondition
# as an extra unit, as for rational denominators.
type QR is Data:
  Divided{q: B.Bits, r: B.Bits}

def choose(q: B.Bits, r: B.Bits, diff: O.Difference) -> QR:
  match diff:
    case O.Short{}: Divided{trim_head(False{},q),r}
    case O.Paid{x}: Divided{B.Digit{True{},q},trim(x)}

def bring_down(state: QR, bit: Bool, den: B.Bits) -> QR:
  match state:
    case Divided{q,r}:
      +x = trim_head(bit,r)
      choose(q,x,O.diff(x,den,False{}))

def divide(n: B.Bits, +pred: B.Bits) -> QR:
  match n:
    case B.End{}: Divided{B.End{},B.End{}}
    case B.Digit{b,x}: bring_down(divide(x,pred),b,B.bump(pred,True{}))

def quotient(pair: QR) -> B.Bits:
  match pair:
    case Divided{q,_}: q

# Accept the divisor itself, including noncanonical zeros.
def checked(x: B.Bits,d: O.Difference) -> Maybe<QR>:
  match d:
    case O.Short{}: None{}
    case O.Paid{p}: Some{divide(x,p)}

def divmod(x: B.Bits,y: B.Bits) -> Maybe<QR>:
  checked(x,O.diff(y,B.Digit{True{},B.End{}},False{}))

def remainder(pair: QR) -> B.Bits:
  match pair:
    case Divided{_,r}: r

def residue(x: B.Bits, pred: B.Bits) -> B.Bits:
  remainder(divide(x,pred))

def reconstruction(pair: QR, n: B.Bits, +pred: B.Bits) -> Bool:
  match pair:
    case Divided{q,+r}: O.le(r,pred) && equal(n,B.add(B.mul(B.bump(pred,True{}),q),r))

def times(x: B.Bits, y: B.Bits, pred: B.Bits) -> B.Bits:
  residue(B.mul(x,y),pred)

def power(exp: B.Bits, +base: B.Bits, +pred: B.Bits) -> B.Bits:
  match exp:
    case B.End{}: residue(B.encode(1n),pred)
    case B.Digit{False{},tail}: power(tail,times(base,base,pred),pred)
    case B.Digit{True{},tail}: times(base,power(tail,times(base,base,pred),pred),pred)
