import Base
import ../adder/binary.bend as B
import ./rational.bend as Q

type C is Data:
  Plane{re: Q.Q, im: Q.Q}

def real(r: Q.Q) -> C:
  Plane{r,Q.natural(0n)}

def zero() -> C: real(Q.natural(0n))
def one() -> C: real(Q.natural(1n))
def i() -> C: Plane{Q.natural(0n),Q.natural(1n)}

def conj(z: C) -> C:
  match z:
    case Plane{a,b}: Plane{a,Q.neg(b)}

def neg(z: C) -> C:
  match z:
    case Plane{a,b}: Plane{Q.neg(a),Q.neg(b)}

def add(x: C, y: C) -> C:
  match x y:
    case Plane{a,b} Plane{c,d}: Plane{Q.add(a,c),Q.add(b,d)}

def mul(x: C, y: C) -> C:
  match x y:
    case Plane{+a,+b} Plane{+c,+d}:
      Plane{Q.sub(Q.mul(a,c),Q.mul(b,d)),Q.add(Q.mul(a,d),Q.mul(b,c))}

def norm(z: C) -> Q.Q:
  match z:
    case Plane{+a,+b}: Q.add(Q.mul(a,a),Q.mul(b,b))

def same(x: C, y: C) -> Type:
  Q.balanced(norm(add(x,neg(y))))

# Hermitian inner product, padding omitted trailing coordinates with zero.
def inner(x: List<&2,C>, y: List<&2,C>) -> C:
  match x y:
    case Nil{} _: zero()
    case _ Nil{}: zero()
    case a <> xs b <> ys: add(mul(conj(a),b),inner(xs,ys))

# Clear the two denominators once before iterating a complex step.
# The common positive denominator is stored by its predecessor.
def clear(z: C) -> C:
  match z:
    case Plane{Q.Ratio{a,b,+d},Q.Ratio{p,n,+e}}:
      Plane{Q.Ratio{B.mul(a,Q.den(e)),B.mul(b,Q.den(e)),B.End{}},
            Q.Ratio{B.mul(p,Q.den(d)),B.mul(n,Q.den(d)),B.End{}}}

def divisor(z: C) -> B.Bits:
  match z:
    case Plane{Q.Ratio{_,_,d},Q.Ratio{_,_,e}}: Q.both(d,e)
