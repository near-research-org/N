import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ./dyadic.bend as D

# The coefficients of the Euler transform after clearing 2^n, in absolute
# value. Append one difference by multiplying by 1-z and adding 2^n.
def step(ws: List<&2,B.Bits>, +last: B.Bits) -> List<&2,B.Bits>:
  match ws:
    case Nil{}: [last]
    case +w <> rest: B.add(last,w) <> step(rest,w)

def weights(+n: Nat) -> List<&2,B.Bits>:
  match n:
    case 0n: []
    case 1n+k: step(weights(k),D.scale(k))

type Sum is Data:
  Total{pos: B.Bits, neg: B.Bits, valid: Bool}

def push(sum: Sum, term: B.Bits, ok: Bool) -> Sum:
  match sum:
    case Total{a,b,valid}: Total{B.add(b,term),a,ok && valid}

def accumulate(ws: List<&2,B.Bits>, +i: Nat, +p: Nat, +q: Nat, +places: Nat) -> Sum:
  match ws:
    case Nil{}: Total{B.End{},B.End{},True{}}
    case w <> rest:
      +factor = D.power(p,B.encode(i))
      +x = D.prefix(places,q,factor)
      ok = D.bounds(q,factor,x,D.power(q,D.scale(places)))
      push(accumulate(rest,1n+i,p,q,places),B.mul(w,x),ok)

def lt(x: B.Bits, y: B.Bits) -> Bool:
  Bool.not(O.le(y,x))

def compare(sum: Sum, +p: Nat, +q: Nat, +num: Nat, +places: Nat, lo: B.Bits, hi: B.Bits, +base: B.Bits) -> Bool:
  match sum:
    case Total{+a,+b,valid}:
      +n = Nat.add(1n,num)
      +unit = D.scale(places)
      +rounding = D.shift(num,B.encode(n))
      small = O.sub(a,B.add(b,rounding))
      large = O.sub(B.add(B.add(a,rounding),unit),b)
      +factor = D.scale(p)
      +v = D.prefix(places,q,factor)
      +twice = D.shift(1n,v)
      ok = D.bounds(q,factor,v,D.power(q,unit))
      low = O.sub(twice,unit)
      high = O.sub(B.add(twice,B.encode(2n)),unit)
      left = lt(B.mul(lo,D.shift(n,high)),B.mul(base,small))
      right = lt(B.mul(base,large),B.mul(hi,D.shift(n,low)))
      valid && ok && lt(unit,twice) && left && right

# Enclose -zeta(p/q) strictly between lo/base and hi/base. The successor
# arguments force 0<p<q, n>=1. See the error proof in README.md.
def enclosure(p0: Nat, gap: Nat, +num: Nat, +places: Nat, lo: B.Bits, hi: B.Bits, +base: B.Bits) -> Bool:
  +p = Nat.add(1n,p0)
  +q = Nat.add(1n,Nat.add(p,gap))
  +n = Nat.add(1n,num)
  compare(accumulate(weights(n),1n,p,q,places),p,q,num,places,lo,hi,base)
