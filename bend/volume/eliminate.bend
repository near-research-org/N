import Base
import ../math/rational.bend as Q
import ../math/reduce.bend as R
import ../math/local.bend as L
import ./mixed.bend as G

# The input lists coordinates. Each coordinate has one entry for
# each member of the family. Rows of the result are combinations
# of family members. At the start these are the identity.
def unit(equal: Bool) -> Q.Q:
  match equal:
    case True{}: Q.natural(1n)
    case False{}: Q.natural(0n)

def row(n: Nat,+i: Nat,+j: Nat) -> G.Row:
  match n:
    case 0n: []
    case 1n+k: unit(Nat.is_eq(i,j)) <> row(k,i,1n+j)

def basis(n: Nat,+i: Nat,+d: Nat) -> G.Matrix:
  match n:
    case 0n: []
    case 1n+k: row(d,i,0n) <> basis(k,1n+i,d)

def identity(+d: Nat) -> G.Matrix: basis(d,0n,d)

# A zero coordinate never needs clearing, even if its stored
# denominator is divisible by p. Otherwise subtract the two orders.
def pole(zero: Bool,+x: Q.Q,+r: Nat) -> Nat:
  match zero:
    case True{}: 0n
    case False{}: Nat.sub(L.order(L.denominator(x),r),L.order(L.numerator(x),r))

def depth(+x: Q.Q,r: Nat) -> Nat: pole(Q.zero_test(x),x,r)

type Pivot is Data:
  Best{k: Nat,i: Nat,value: Q.Q,vector: G.Row}

def choose(keep: Bool,old: Pivot,k: Nat,i: Nat,x: Q.Q,a: G.Row) -> Pivot:
  match keep:
    case True{}: old
    case False{}: Best{k,i,x,a}

def compare(old: Pivot,+k: Nat,i: Nat,x: Q.Q,a: G.Row) -> Pivot:
  match old:
    case Best{+m,j,y,b}: choose(Nat.is_le(k,m),Best{m,j,y,b},k,i,x,a)

def find(+r: Nat,+c: G.Row,rows: G.Matrix,+i: Nat,old: Pivot) -> Pivot:
  match rows:
    case Nil{}: old
    case +a <> rest:
      +x = G.dot(a,c)
      find(r,c,rest,1n+i,compare(old,depth(x,r),i,x,a))

def scale(+u: Q.Q,a: G.Row) -> G.Row:
  match a:
    case Nil{}: []
    case x <> tail: R.normal(Q.mul(u,x)) <> scale(u,tail)

def subtract(a: G.Row,+u: Q.Q,b: G.Row) -> G.Row:
  match a b:
    case x <> rest y <> tail:
      R.normal(Q.sub(x,Q.mul(u,y))) <> subtract(rest,u,tail)
    case _ _: []

# On a pivot of depth k, p^k clears its pole. Every multiplier
# x_i/x_pivot is integral at p. Clear all other entries in parallel
# against the old pivot, before multiplying it by p^k.
def change(pivot: Bool,+a: G.Row,c: G.Row,b: G.Row,factor: Q.Q,inv: Q.Q) -> G.Row:
  match pivot:
    case True{}: scale(factor,a)
    case False{}: subtract(a,Q.mul(G.dot(a,c),inv),b)

def apply(rows: G.Matrix,+j: Nat,+i: Nat,+c: G.Row,+b: G.Row,+factor: Q.Q,+inv: Q.Q) -> G.Matrix:
  match rows:
    case Nil{}: []
    case a <> rest:
      change(Nat.is_eq(i,j),a,c,b,factor,inv) <> apply(rest,1n+j,i,c,b,factor,inv)

def clear(rows: G.Matrix,i: Nat,c: G.Row,b: G.Row,factor: Q.Q,inv: Maybe<Q.Q>) -> G.Matrix:
  match inv:
    case None{}: []
    case Some{v}: apply(rows,0n,i,c,b,factor,v)

def step(r: Nat,c: G.Row,rows: G.Matrix,pivot: Pivot) -> G.Matrix:
  match pivot:
    case Best{0n,_,_,_}: rows
    case Best{1n+k,i,x,b}: clear(rows,i,c,b,Q.pow(1n+k,Q.natural(2n+r)),Q.inverse(x))

def solve(+r: Nat,cs: G.Matrix,+rows: G.Matrix) -> G.Matrix:
  match cs:
    case Nil{}: rows
    case +c <> tail:
      solve(r,tail,step(r,c,rows,find(r,c,rows,0n,Best{0n,0n,Q.natural(0n),[]})))

def run(r: Nat,d: Nat,cs: G.Matrix) -> G.Matrix:
  solve(r,cs,identity(d))
