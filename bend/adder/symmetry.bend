import Base
import ./binary.bend as B

# Symmetry of the actual binary output, including any high zero bits.
def half(+a: Bool,+b: Bool) -> {B.half(a,b) == B.half(b,a) : Nat}:
  match a b:
    case False{} False{}: {==}
    case False{} True{}: {==}
    case True{} False{}: {==}
    case True{} True{}: {==}

def ripple(+u: B.Bits,+v: B.Bits,+c: Bool) -> {B.ripple(u,v,c) == B.ripple(v,u,c) : B.Bits}:
  match u v:
    case B.End{} B.End{}: {==}
    case B.End{} B.Digit{_,_}: {==}
    case B.Digit{_,_} B.End{}: {==}
    case B.Digit{+a,+x} B.Digit{+b,+y}:
      +l: B.Bits = B.Digit{B.sum_bit(a,b,c),B.ripple(x,y,B.carry(a,b,c))}
      %half(a,b) :
        {l == B.Digit{B.low(B.half(B.low(_),c)),B.ripple(y,x,
          B.low(B.half(B.high(_),B.high(B.half(B.low(_),c)))))} : B.Bits}
      %ripple(x,y,B.carry(a,b,c)) : {l == B.Digit{B.sum_bit(a,b,c),_} : B.Bits}
      {==}

def add(+x: B.Bits,+y: B.Bits) -> {B.add(x,y) == B.add(y,x) : B.Bits}: ripple(x,y,False{})
