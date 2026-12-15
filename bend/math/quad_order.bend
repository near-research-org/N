import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ./local.bend as L
import ./rational.bend as Q

# Arithmetic certificates for a + b*s, s² = -D. The modulus p=2+r
# must be prime for the interpretation as a p-adic order. Signed
# orders are compared by adding on opposite sides.
def up(x: Q.Q,r: Nat) -> Nat: L.order(L.numerator(x),r)
def down(x: Q.Q,r: Nat) -> Nat: L.order(L.denominator(x),r)
def Nonzero(x: Q.Q) -> Type: {Q.zero_test(x) == False{} : Bool}

def Matches(+k: Nat,a: Nat,b: Nat,u: Nat,v: Nat) -> Type:
  {Nat.add(Nat.mul(k,a),v) == Nat.add(Nat.mul(k,b),u) : Nat}

# For a simple root mod p the precision is v_p(t² + D).
# One certificate covers both choices of sign.
def Root(+d: Nat,+r: Nat,+t: Nat,+n: Nat) -> Type:
  (M.Le(1n,d) & (M.Le(1n,t) & (M.Le(1n,n) &
   ({L.order(B.encode(Nat.double(t)),r) == 0n : Nat} &
    {L.order(B.add(B.mul(B.encode(t),B.encode(t)),B.encode(d)),r) == n : Nat}))))

def evaluate(a: Q.Q,b: Q.Q,t: Nat,negative: Bool) -> Q.Q:
  match negative:
    case False{}: Q.add(a,Q.mul(b,Q.natural(t)))
    case True{}: Q.sub(a,Q.mul(b,Q.natural(t)))

# If b is nonzero, the valuation of the observed value must be
# strictly below that of the error b*(s - t).
def Accurate(zero: Bool,+b: Q.Q,+x: Q.Q,+r: Nat,n: Nat) -> Type:
  match zero:
    case True{}: {0n == 0n : Nat}
    case False{}:
      M.Le(1n+Nat.add(up(x,r),down(b,r)),Nat.add(down(x,r),Nat.add(n,up(b,r))))

def Split(row: List<&2,Q.Q>,+r: Nat,t: Nat,negative: Bool,n: Nat,k: Nat,u: Nat,v: Nat) -> Type:
  match row:
    case a <> +b <> Nil{}:
      +x = evaluate(a,b,t,negative)
      (Nonzero(x) & (Accurate(Q.zero_test(b),b,x,r,n) & Matches(k,up(x,r),down(x,r),u,v)))
    case _: {False{} == True{} : Bool}

# For v_p(D)=1, use twice the order. The finite candidates for
# a and b*s have opposite parity so there is no leading cancellation.
def Ramifies(d: Nat,r: Nat) -> Type: {L.order(B.encode(d),r) == 1n : Nat}

def smaller(left: Bool,ap: Nat,am: Nat,bp: Nat,bm: Nat,k: Nat,u: Nat,v: Nat) -> Type:
  match left:
    case True{}: Matches(k,ap,am,u,v)
    case False{}: Matches(k,bp,bm,u,v)

def choose(az: Bool,bz: Bool,+ap: Nat,+am: Nat,+bp: Nat,+bm: Nat,k: Nat,u: Nat,v: Nat) -> Type:
  match az bz:
    case True{} True{}: {False{} == True{} : Bool}
    case True{} False{}: Matches(k,bp,bm,u,v)
    case False{} True{}: Matches(k,ap,am,u,v)
    case False{} False{}: smaller(Nat.is_le(Nat.add(ap,bm),Nat.add(bp,am)),ap,am,bp,bm,k,u,v)

def Twice(row: List<&2,Q.Q>,+r: Nat,k: Nat,u: Nat,v: Nat) -> Type:
  match row:
    case +a <> +b <> Nil{}:
      +ap = Nat.double(up(a,r))
      +am = Nat.double(down(a,r))
      +bp = Nat.add(1n,Nat.double(up(b,r)))
      +bm = Nat.double(down(b,r))
      choose(Q.zero_test(a),Q.zero_test(b),ap,am,bp,bm,k,u,v)
    case _: {False{} == True{} : Bool}
