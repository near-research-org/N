import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ./division.bend as D

# Factors in a Lucas certificate can be supplied in any order, repeated
# with multiplicity. Each small prime is checked at all possible divisors.
def trial(+fuel: Nat, +p: B.Bits) -> Bool:
  match fuel:
    case 0n: True{}
    case 1n+k:
      +d = B.encode(1n+k)
      hit = D.equal(D.residue(p,d),B.End{})
      (Bool.not(hit) || D.equal(p,B.bump(d,True{}))) && trial(k,p)

def small(+p: B.Bits) -> Bool:
  O.le(B.encode(2n),p) && O.le(p,B.encode(168n)) && trial(11n,p)

def excludes(qr: D.QR, g: B.Bits, pred: B.Bits) -> Bool:
  match qr:
    case D.Divided{q,r}:
      D.equal(r,B.End{}) && Bool.not(D.equal(D.power(q,g,pred),B.encode(1n)))

def check(fs: List<&2,Nat>, +g: B.Bits, +pred: B.Bits, acc: B.Bits, +last: B.Bits) -> Bool:
  match fs:
    case Nil{}: D.equal(acc,pred)
    case h <> tail:
      +p = B.encode(h)
      ok = small(p) && (D.equal(p,last) || excludes(D.divide(pred,O.sub(p,B.encode(1n))),g,pred))
      ok && check(tail,g,pred,B.mul(acc,p),p)

def prime(+n: B.Bits, +g: B.Bits, fs: List<&2,Nat>) -> Bool:
  +pred = O.sub(n,B.encode(1n))
  O.le(B.encode(2n),n) && D.equal(D.power(pred,g,pred),B.encode(1n)) &&
    check(fs,g,pred,B.encode(1n),B.End{})
