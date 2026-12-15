import Base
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
