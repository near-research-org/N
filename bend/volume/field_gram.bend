import Base
import ../math/rational.bend as Q
import ../math/reduce.bend as R
import ./power_basis.bend as P
import ./mixed.bend as G
import ./determinant.bend as D

# Input axes are coordinate, family member, power. In a Gram matrix
# the first two axes instead index the two changed family members.
def Family() -> Data: List<&2,G.Matrix>

def normal(a: P.Row) -> P.Row:
  match a:
    case Nil{}: []
    case x <> xs: R.normal(x) <> normal(xs)

# A common rational factor preserves the coordinate-first layout.
def scaled_column(+q: Q.Q,xs: G.Matrix) -> G.Matrix:
  match xs:
    case Nil{}: []
    case a <> tail: normal(P.accumulate(q,a,[])) <> scaled_column(q,tail)

def scale(+q: Q.Q,cs: Family) -> Family:
  match cs:
    case Nil{}: []
    case col <> tail: scaled_column(q,col) <> scale(q,tail)

def constant(f: P.Row,x: Q.Q) -> P.Row:
  match f:
    case Nil{}: []
    case _ <> fs: x <> constant(fs,Q.natural(0n))

def vector(cs: Family,+a: P.Row) -> G.Matrix:
  match cs:
    case Nil{}: []
    case c <> tail: normal(P.combine(a,c)) <> vector(tail,a)

def change(+cs: Family,u: G.Matrix) -> Family:
  match u:
    case Nil{}: []
    case a <> tail: vector(cs,a) <> change(cs,tail)

# No conjugation. The same product works for any monic relation f.
def dot(+f: P.Row,a: G.Matrix,b: G.Matrix) -> P.Row:
  match a b:
    case x <> xs y <> ys: normal(P.accumulate(Q.natural(1n),P.mul(f,x,y),dot(f,xs,ys)))
    case _ _: constant(f,Q.natural(0n))

def against(+f: P.Row,+a: G.Matrix,bs: Family) -> G.Matrix:
  match bs:
    case Nil{}: []
    case b <> tail: dot(f,a,b) <> against(f,a,tail)

def pairs(+f: P.Row,rows: Family,+bs: Family) -> Family:
  match rows:
    case Nil{}: []
    case a <> tail: against(f,a,bs) <> pairs(f,tail,bs)

def gram(f: P.Row,cs: Family,u: G.Matrix) -> Family:
  +rows = change(cs,u)
  pairs(f,rows,rows)

def row(xs: Family,i: Nat) -> G.Matrix:
  match xs i:
    case Nil{} _: []
    case a <> _ 0n: a
    case _ <> tail 1n+k: row(tail,k)

def entry(xs: G.Matrix,i: Nat) -> P.Row:
  match xs i:
    case Nil{} _: []
    case a <> _ 0n: a
    case _ <> tail 1n+k: entry(tail,k)

# Interpret the same division-free determinant expression over Q[T]/(f).
def run(+f: P.Row,+xs: Family,t: D.Term) -> P.Row:
  match t:
    case D.Null{}: constant(f,Q.natural(0n))
    case D.UnitTerm{}: constant(f,Q.natural(1n))
    case D.Cell{i,j}: entry(row(xs,i),j)
    case D.Sub{x,y}: normal(P.accumulate(Q.neg(Q.natural(1n)),run(f,xs,y),run(f,xs,x)))
    case D.Mul{x,y}: normal(P.mul(f,run(f,xs,x),run(f,xs,y)))

def det(+f: P.Row,d: Nat,xs: Family) -> P.Row: run(f,xs,D.det(d))

def sample() -> Family:
  +z = Q.natural(0n)
  o = Q.natural(1n)
  +a = Q.unit(2n)
  [[[a,Q.neg(a)],[z,z]],[[z,z],[o,z]]]

def example(n: Nat) -> P.Row:
  +z = Q.natural(0n)
  det(P.quad(),2n,gram(P.quad(),sample(),[[Q.natural(n),z],[z,Q.natural(1n)]]))

def original() -> P.Same(example(1n),[Q.frac(0n,1n,8n),Q.frac(0n,2n,8n)]):
  ({==},({==},{==}))

def scaled() -> P.Same(example(3n),[Q.frac(0n,1n,0n),Q.frac(0n,2n,0n)]):
  ({==},({==},{==}))

# Adding the first vector to the second produces a nonzero cross term.
def shear() -> Family:
  +o = Q.natural(1n)
  gram(P.quad(),sample(),[[o,Q.natural(0n)],[o,o]])

def cross() -> P.Same(entry(row(shear(),0n),1n),[Q.frac(0n,1n,8n),Q.frac(0n,2n,8n)]):
  ({==},({==},{==}))

def unchanged() -> P.Same(det(P.quad(),2n,shear()),example(1n)):
  ({==},({==},{==}))

# Substitute -s for s. For the imaginary quadratic presentation
# s² = -D this is complex conjugation.
def flip(odd: Bool,x: Q.Q) -> Q.Q:
  match odd:
    case False{}: x
    case True{}: Q.neg(x)

def reflect(a: P.Row,+odd: Bool) -> P.Row:
  match a:
    case Nil{}: []
    case x <> tail: flip(odd,x) <> reflect(tail,Bool.not(odd))

def reflected(xs: G.Matrix) -> G.Matrix:
  match xs:
    case Nil{}: []
    case a <> rest: reflect(a,False{}) <> reflected(rest)

def mirror(cs: Family) -> Family:
  match cs:
    case Nil{}: []
    case col <> rest: reflected(col) <> mirror(rest)
