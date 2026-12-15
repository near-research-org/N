import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../primes/division.bend as D
import ./rational.bend as Q

def width(x: B.Bits) -> Nat:
  match x:
    case B.End{}: 0n
    case B.Digit{_,tail}: 1n+width(tail)

# Take an exact Euclidean step on positive y. Every two remainders
# at least halve y. The result on fuel exhaustion is a harmless divisor.
def gcd(fuel: Nat, +x: B.Bits, +y: B.Bits) -> B.Bits:
  match fuel y:
    case _ B.End{}: x
    case 0n _: B.encode(1n)
    case 1n+n B.Digit{_,_}:
      gcd(n,y,D.residue(x,O.sub(y,B.encode(1n))))

def quotient(qr: D.QR) -> B.Bits:
  match qr:
    case D.Divided{q,_}: q

def reduce(+p: B.Bits, d: B.Bits) -> Q.Q:
  match p:
    case B.End{}: Q.natural(0n)
    case B.Digit{_,_}:
      +den = D.trim(Q.den(d))
      +one = B.encode(1n)
      +pred = O.sub(gcd(Nat.double(width(den)),p,den),one)
      num = quotient(D.divide(p,pred))
      divisor = quotient(D.divide(den,pred))
      Q.Ratio{num,B.End{},D.trim(O.sub(divisor,one))}

def cancel(diff: O.Difference, p: B.Bits, n: B.Bits, d: B.Bits) -> Q.Q:
  match diff:
    case O.Short{}: Q.neg(reduce(D.trim(O.sub(n,p)),d))
    case O.Paid{r}: reduce(D.trim(r),d)

def normal(x: Q.Q) -> Q.Q:
  match x:
    case Q.Ratio{+p,+n,d}: cancel(O.diff(p,n,False{}),p,n,d)
