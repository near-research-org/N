import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O

# 3bf9ddd:nc/nt/grh/rational_slice.n. All three tracks are binary.
# The denominator is always 1 + pred. No representation of infinity.
type Q is Data:
  Ratio{pos: B.Bits, neg: B.Bits, pred: B.Bits}

def frac(p: Nat, n: Nat, pred: Nat) -> Q:
  Ratio{B.encode(p),B.encode(n),B.encode(pred)}

def natural(p: Nat) -> Q:
  frac(p,0n,0n)

def unit(k: Nat) -> Q:
  frac(1n,0n,k)

def neg(x: Q) -> Q:
  match x:
    case Ratio{p,n,d}: Ratio{n,p,d}

def den(d: B.Bits) -> B.Bits:
  B.bump(d,True{})

# (1 + d)(1 + e) - 1. No subtraction or sign test.
def combine(+d: B.Bits,e: B.Bits) -> B.Bits:
  B.add(d,B.mul(den(d),e))

# Keep integral arithmetic integral even at the representation level.
# Without this case each multiplication by 1 pads the denominator.
def both(d: B.Bits,e: B.Bits) -> B.Bits:
  match e:
    case B.End{}: d
    case B.Digit{b,t}: combine(d,B.Digit{b,t})

def add(x: Q, y: Q) -> Q:
  match x y:
    case Ratio{p,n,+d} Ratio{q,m,+e}:
      Ratio{B.add(B.mul(p,den(e)),B.mul(q,den(d))),
            B.add(B.mul(n,den(e)),B.mul(m,den(d))),both(d,e)}

def sub(x: Q, y: Q) -> Q:
  add(x,neg(y))

def mul(x: Q, y: Q) -> Q:
  match x y:
    case Ratio{+p,+n,d} Ratio{+q,+m,e}:
      Ratio{B.add(B.mul(p,q),B.mul(n,m)),
            B.add(B.mul(p,m),B.mul(n,q)),both(d,e)}

def pow(n: Nat, +x: Q) -> Q:
  match n:
    case 0n: natural(1n)
    case 1n+k: mul(x,pow(k,x))

def sign_test(x: Q) -> Bool:
  match x:
    case Ratio{p,n,_}: O.le(n,p)

def le(x: Q, y: Q) -> Bool:
  sign_test(sub(y,x))

def zero_test(x: Q) -> Bool:
  match x:
    case Ratio{+p,+n,_}: O.le(p,n) && O.le(n,p)

def balanced(x: Q) -> Type:
  {zero_test(x) == True{} : Bool}

def same(x: Q, y: Q) -> Type:
  balanced(sub(x,y))

# Invert a signed fraction by canceling the two rails first. Only zero
# has no reciprocal. Encoding the divisor by its predecessor is exact.
def positive_inverse(diff: O.Difference, d: B.Bits) -> Maybe<Q>:
  match diff:
    case O.Short{}: None{}
    case O.Paid{pred}: Some{Ratio{den(d),B.End{},pred}}

def reciprocal_parts(p: B.Bits, n: B.Bits, d: B.Bits, order: O.Difference) -> Maybe<Q>:
  match order:
    case O.Short{}:
      Some{Ratio{B.End{},den(d),O.sub(O.sub(n,p),B.encode(1n))}}
    case O.Paid{x}:
      positive_inverse(O.diff(x,B.encode(1n),False{}),d)

def inverse(x: Q) -> Maybe<Q>:
  match x:
    case Ratio{+p,+n,d}: reciprocal_parts(p,n,d,O.diff(p,n,False{}))

# Divide by a positive integer encoded by its predecessor.
def divide(x: Q,+pred: B.Bits) -> Q:
  match x:
    case Ratio{p,n,d}: Ratio{p,n,both(d,pred)}
