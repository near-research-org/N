import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../math/rational.bend as Q
import ../primes/division.bend as D

# The smallest k paying for all the columns in batches of 3d.
def rounded(pair: D.QR) -> B.Bits:
  match pair:
    case D.Divided{q,r}: B.bump(q,Bool.not(O.le(r,B.End{})))

def columns(t: Nat, v: Nat) -> B.Bits: B.mul(B.encode(t),B.encode(v))
def capacity(d: Nat) -> B.Bits: B.mul(B.encode(3n),B.encode(d))

def batches(d: Nat, v: Nat, t: Nat) -> B.Bits:
  rounded(D.divide(columns(t,v),O.sub(capacity(d),B.encode(1n))))

def power(k: Nat) -> B.Bits:
  match k:
    case 0n: B.encode(1n)
    case 1n+n: B.Digit{False{},power(n)}

def fits(d: Nat, v: Nat, t: Nat, k: B.Bits) -> Bool:
  O.le(columns(t,v),B.mul(capacity(d),k))

def within(x: Q.Q, k: B.Bits) -> Bool:
  match x:
    case Q.Ratio{p,n,+e}:
      O.le(B.add(B.mul(power(B.value(k)),Q.den(e)),n),B.add(p,Q.den(e)))

# Check both inequalities on the proposed count. No logarithm or
# trust in the rounding algorithm enters the acceptance predicate.
def accepts(d: Nat, v: Nat, t: Nat, x: Q.Q, +k: B.Bits) -> Bool:
  fits(d,v,t,k) && within(x,k)

def check(+d: Nat, +v: Nat, +t: Nat, +x: Q.Q) -> Bool:
  Nat.is_lt(0n,d) && Nat.is_lt(0n,v) && Bool.not(Q.le(x,Q.natural(0n))) && accepts(d,v,t,x,batches(d,v,t))
