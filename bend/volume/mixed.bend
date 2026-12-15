import Base
import ../math/rational.bend as Q
import ../math/reduce.bend as R

def Row() -> Data: List<&2,Q.Q>
def Matrix() -> Data: List<&2,Row>

def dot(a: Row,b: Row) -> Q.Q:
  match a b:
    case x <> xs y <> ys: Q.add(Q.mul(x,y),dot(xs,ys))
    case _ _: Q.natural(0n)

def against(+a: Row,rows: Matrix) -> Row:
  match rows:
    case Nil{}: []
    case b <> tail: R.normal(dot(a,b)) <> against(a,tail)

# Each pair of rows contributes once. The result is a times b-transpose.
def pairs(a: Matrix,+b: Matrix) -> Matrix:
  match a:
    case Nil{}: []
    case x <> tail: against(x,b) <> pairs(tail,b)

# For rational entries, conjugation is the identity. Right change first.
def gram(left: Matrix,base: Matrix,right: Matrix) -> Matrix:
  pairs(left,pairs(right,base))
