import Base
import ../math/rational.bend as Q
import ./determinant.bend as D

# Coordinates in Q[T]/(T^d + sum f_i T^i), least degree first.
# The quotient is a number field when the polynomial is irreducible.
def Row() -> Data: List<&2,Q.Q>
def degree(f: Row) -> Nat: List.length(&2,Q.Q,f)

def Shape(f: Row,a: Row) -> Type:
  match f:
    case Nil{}: {False{} == True{} : Bool}
    case _ <> tail: {degree(a) == 1n+degree(tail) : Nat}

def Same(a: Row,b: Row) -> Type:
  match a b:
    case Nil{} Nil{}: {0n == 0n : Nat}
    case x <> xs y <> ys: (Q.same(x,y) & Same(xs,ys))
    case _ _: {False{} == True{} : Bool}

def last(a: Row) -> Q.Q:
  match a:
    case Nil{}: Q.natural(0n)
    case x <> Nil{}: x
    case _ <> y <> ys: last(y <> ys)

# Shift up one coordinate, then replace the overflow T^d by -f.
def adjust(z: Bool,x: Q.Q,c: Q.Q,t: Q.Q) -> Q.Q:
  match z:
    case True{}: x
    case False{}: Q.sub(x,Q.mul(c,t))

def shift(f: Row,a: Row,+t: Q.Q) -> Row:
  match f a:
    case +c <> cs x <> xs: adjust(Q.zero_test(c),x,c,t) <> shift(cs,xs,t)
    case _ _: []

def next(f: Row,+a: Row) -> Row: shift(f,Q.natural(0n) <> a,last(a))

# Row i contains the image of T^i under multiplication by a.
def rows(n: Nat,+f: Row,+a: Row) -> List<&2,Row>:
  match n:
    case 0n: []
    case 1n: [a]
    case 2n+k: a <> rows(1n+k,f,next(f,a))

def matrix(+f: Row,a: Row) -> List<&2,Row>: rows(degree(f),f,a)

def norm(+f: Row,a: Row) -> Q.Q: D.run(matrix(f,a),D.det(degree(f)))

def accumulate(+b: Q.Q,a: Row,rest: Row) -> Row:
  match a rest:
    case x <> xs y <> ys: Q.add(Q.mul(b,x),y) <> accumulate(b,xs,ys)
    case x <> xs Nil{}: Q.mul(b,x) <> accumulate(b,xs,[])
    case Nil{} _: []

def combine(b: Row,m: List<&2,Row>) -> Row:
  match b m:
    case y <> ys a <> tail: accumulate(y,a,combine(ys,tail))
    case _ _: []

def mul(f: Row,a: Row,b: Row) -> Row: combine(b,matrix(f,a))

def quad() -> Row: [Q.natural(2n),Q.natural(0n)]
def root() -> Row: [Q.natural(0n),Q.natural(1n)]
def valid() -> Shape(quad(),root()): {==}
def square() -> Same(mul(quad(),root(),root()),[Q.neg(Q.natural(2n)),Q.natural(0n)]):
  ({==},({==},{==}))

def half_root() -> Q.same(norm(quad(),[Q.natural(1n),Q.unit(1n)]),Q.frac(3n,0n,1n)): {==}

def cube() -> Row: [Q.neg(Q.natural(2n)),Q.natural(0n),Q.natural(0n)]
def cubic() -> Q.same(norm(cube(),[Q.natural(0n),Q.natural(1n),Q.natural(0n)]),Q.natural(2n)): {==}
def signed() -> Q.same(norm(cube(),[Q.natural(1n),Q.neg(Q.natural(1n)),Q.natural(0n)]),Q.neg(Q.natural(1n))): {==}

# T² + T + 1 tests reduction into both coordinates.
def cyclotomic() -> Same(mul([Q.natural(1n),Q.natural(1n)],root(),root()),[Q.neg(Q.natural(1n)),Q.neg(Q.natural(1n))]):
  ({==},({==},{==}))
