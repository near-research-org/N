import Base
import ../math/rational.bend as Q
import ../math/complex.bend as C
import ./fill.bend as F

# Total frame energy is the sum over all ordered column pairs, including
# pairs across blocks. Evaluate it directly without forming a dense matrix.
def one_block(+a: F.Column, block: F.Block) -> Q.Q:
  match block:
    case Nil{}: Q.natural(0n)
    case b <> cols: Q.add(C.norm(C.inner(a,b)),one_block(a,cols))

def one_column(+a: F.Column, blocks: F.Family) -> Q.Q:
  match blocks:
    case Nil{}: Q.natural(0n)
    case cols <> rest: Q.add(one_block(a,cols),one_column(a,rest))

def against(cols: F.Block, +all: F.Family) -> Q.Q:
  match cols:
    case Nil{}: Q.natural(0n)
    case a <> rest: Q.add(one_column(a,all),against(rest,all))

def cross(blocks: F.Family, +all: F.Family) -> Q.Q:
  match blocks:
    case Nil{}: Q.natural(0n)
    case cols <> rest: Q.add(against(cols,all),cross(rest,all))

def energy(+blocks: F.Family) -> Q.Q: cross(blocks,blocks)

def parts(positive: Bool, x: Q.Q, y: Q.Q) -> Q.Q:
  match positive:
    case False{}: y
    case True{}: x

def absolute(+x: Q.Q) -> Q.Q: parts(Q.sign_test(x),x,Q.neg(x))
def above(+x: Q.Q) -> Q.Q: parts(Q.sign_test(x),x,Q.natural(0n))

def bound(a: C.C) -> Q.Q:
  match a:
    case C.Plane{p,q}: Q.add(absolute(p),absolute(q))

def diagonal_entry(z: C.C) -> Q.Q:
  match z:
    case C.Plane{p,_}: p

# With Pi any orthogonal projection in the domain of a single block A,
# bound tr Pi (1 - A* A) using 0 <= diagonal <= 1 and |Pi_ij| <= 1.
def off_diagonal(+a: F.Column, cols: F.Block) -> Q.Q:
  match cols:
    case Nil{}: Q.natural(0n)
    case b <> tail: Q.add(bound(C.inner(a,b)),off_diagonal(a,tail))

def defect(cols: F.Block) -> Q.Q:
  match cols:
    case Nil{}: Q.natural(0n)
    case +a <> +tail:
      diagonal = above(Q.sub(Q.natural(1n),diagonal_entry(C.inner(a,a))))
      Q.add(diagonal,Q.add(Q.mul(Q.natural(2n),off_diagonal(a,tail)),defect(tail)))

def loss(blocks: F.Family) -> Q.Q:
  match blocks:
    case Nil{}: Q.natural(0n)
    case cols <> tail: Q.add(defect(cols),loss(tail))

# For N columns and inverse tolerance x require
# x (D * energy + 2 N * loss) <= (x + 2) N^2.
def test(d: Nat, +n: Q.Q, +x: Q.Q, +blocks: F.Family) -> Bool:
  cost = Q.mul(Q.natural(d),energy(blocks))
  error = Q.mul(Q.mul(Q.natural(2n),n),loss(blocks))
  Q.le(Q.mul(x,Q.add(cost,error)),Q.mul(Q.add(x,Q.natural(2n)),Q.mul(n,n)))

def check(+d: Nat, +v: Nat, +x: Q.Q, +blocks: F.Family) -> Bool:
  +g = List.length(&2,F.Block,blocks)
  Nat.is_lt(0n,d) && Nat.is_lt(0n,v) && Nat.is_lt(0n,g) &&
    Bool.not(Q.le(x,Q.natural(0n))) && F.shape(d,v,blocks) &&
    test(d,Q.mul(Q.natural(g),Q.natural(v)),x,blocks)
