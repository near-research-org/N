import Base
import ../adder/binary.bend as B
import ../adder/order.bend as O
import ../primes/division.bend as D
import ./dyadic.bend as Y
import ./reduce.bend as R

# Positive integers use predecessors. The output unit is 2^(-places).
def prev(x: B.Bits) -> B.Bits: D.trim(O.sub(x,Y.one()))
def next(x: B.Bits) -> B.Bits: B.bump(x,True{})
def quotient(x: B.Bits,pred: B.Bits) -> B.Bits: R.quotient(D.divide(x,pred))
def floor_log2(pred: B.Bits) -> Nat: R.width(O.tail(D.trim(next(pred))))

# z = numerator/denominator lies in [0,1/3]. Evaluate the positive
# odd-power series by Horner's rule, flooring each division.
def horner(n: Nat,+j: Nat,+unit: B.Bits,+top: B.Bits,+bottom: B.Bits) -> B.Bits:
  match n:
    case 0n: B.End{}
    case 1n+k:
      rest = horner(k,1n+j,unit,top,bottom)
      B.add(quotient(unit,B.encode(Nat.double(j))),quotient(B.mul(top,rest),bottom))

def ratio(+places: Nat,+a: B.Bits,+b: B.Bits) -> B.Bits:
  val = horner(1n+Nat.div(places,3n),0n,Y.scale(places),B.mul(a,a),prev(B.mul(b,b)))
  quotient(Y.shift(1n,B.mul(a,val)),prev(b))

def log_two(places: Nat) -> B.Bits: ratio(places,Y.one(),B.encode(3n))

# 3bf9ddd:nc/nt/grh/dirichlet_series.n, logNatApprox. Reduce n to
# [1,2) before expanding. Reuse log 2 across a whole interval.
def scaled(places: Nat,two: B.Bits,+pred: B.Bits) -> B.Bits:
  +exponent = floor_log2(pred)
  +base = Y.scale(exponent)
  +x = next(pred)
  B.add(B.mul(B.encode(exponent),two),ratio(places,D.trim(O.sub(x,base)),B.add(x,base)))

def log(+places: Nat,pred: B.Bits) -> B.Bits:
  scaled(places,log_two(places),pred)
