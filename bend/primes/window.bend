import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../math/dyadic.bend as D
import ./division.bend as M
import ./class.bend as A
import ./lucas.bend as L

type Witness is Data:
  Prime{index: Nat, root: Nat, factors: List<&2,Nat>}

def bit_count(p: B.Bits) -> B.Bits:
  match p:
    case B.End{}: B.End{}
    case B.Digit{_,rest}: B.bump(bit_count(rest),True{})

def square(+x: B.Bits) -> B.Bits: B.mul(x,x)
def fourth(x: B.Bits) -> B.Bits: square(square(x))

# After clearing denominators, the test at the far endpoint is
# 25 * 16 N^4 <= 36 * 16 * 960 N^2 + 25 * 30 * 960 * weight.
def budget(+n: B.Bits, weight: B.Bits) -> Bool:
  +factor = B.mul(B.encode(96n),B.encode(10n))
  lhs = D.shift(4n,B.mul(B.encode(25n),fourth(n)))
  base = D.shift(4n,B.mul(B.encode(36n),square(n)))
  gain = B.mul(B.mul(B.encode(25n),B.encode(30n)),weight)
  O.le(lhs,B.mul(factor,B.add(base,gain)))

def check(ws: List<Witness>, last: B.Bits, +cut: B.Bits, n: B.Bits, weight: B.Bits) -> Bool:
  match ws:
    case Nil{}: budget(n,weight)
    case Prime{k,g,fs} <> tail:
      +p = A.candidate(k)
      size = A.predecessor(bit_count(M.trim(p)))
      ordered = Bool.not(O.le(p,last)) && O.le(p,cut)
      eligible = M.equal(A.character(p),A.predecessor(A.d()))
      prime = L.prime(p,B.encode(g),fs)
      ordered && eligible && prime && check(tail,p,cut,n,B.add(weight,size))

# Endpoints are positive fourth roots. The character modulus is 9239.
def interval(+lo: Nat, +hi: Nat, ws: List<Witness>) -> Bool:
  Nat.is_le(1n,lo) && Nat.is_le(lo,hi) &&
    check(ws,B.End{},fourth(B.encode(lo)),B.encode(hi),B.End{})
