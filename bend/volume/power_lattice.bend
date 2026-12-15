import Base
import ../math/polynomial_place.bend as H
import ../math/quad_order.bend as O
import ../math/rational.bend as Q
import ../math/reduce.bend as R
import ./power_basis.bend as P
import ./mixed.bend as G
import ./lattice.bend as V
import ./inverses.bend as U
import ./determinant.bend as D
import ./eliminate.bend as E

# A coordinate column has d entries. Each entry has degree(f)
# coefficients in the power basis, constant first.
def Family() -> Data: List<&2,G.Matrix>

type View is Data:
  Coefficients{}
  RootAt{t: Q.Q,n: Nat}

def domain(f: P.Row,r: Nat,v: View) -> Bool:
  match v:
    case Coefficients{}: H.integral(f,r)
    case RootAt{t,n}: H.check(f,r,t,n)

# A root representative t with precision n gives an error of order
# at least n+ord(b) in b*s^j for j>0. Require at least k on every
# term separately. Exact zeros never consume precision.
def accuracy(+r: Nat,+n: Nat,+k: Nat,a: P.Row) -> Bool:
  match a:
    case Nil{}: True{}
    case +b <> bs:
      (Q.zero_test(b) || Nat.is_le(Nat.add(k,O.down(b,r)),Nat.add(n,O.up(b,r)))) &&
        accuracy(r,n,k,bs)

def safe(r: Nat,n: Nat,k: Nat,a: P.Row) -> Bool:
  match a:
    case Nil{}: False{}
    case _ <> tail: accuracy(r,n,k,tail)

def permitted(+r: Nat,+n: Nat,xs: G.Matrix) -> Bool:
  match xs:
    case Nil{}: True{}
    case a <> rest: safe(r,n,0n,a) && permitted(r,n,rest)

def accurate(r: Nat,v: View,xs: G.Matrix) -> Bool:
  match v:
    case Coefficients{}: True{}
    case RootAt{_,n}: permitted(r,n,xs)

def blocks(+m: Nat,+r: Nat,+v: View,+d: Nat,cs: Family) -> Bool:
  match cs:
    case Nil{}: True{}
    case +col <> rest: V.shape(col,d,m) && accurate(r,v,col) && blocks(m,r,v,d,rest)

def accepts(+f: P.Row,+r: Nat,+v: View,d: Nat,cs: Family) -> Bool:
  Nat.is_le(1n,P.degree(f)) && domain(f,r,v) && blocks(P.degree(f),r,v,d,cs)

def values(col: G.Matrix,+t: Q.Q) -> G.Row:
  match col:
    case Nil{}: []
    case a <> rest: R.normal(H.eval(a,t)) <> values(rest,t)

def coefficients(col: G.Matrix,+i: Nat) -> G.Row:
  match col:
    case Nil{}: []
    case a <> rest: D.column(a,i) <> coefficients(rest,i)

def expand(n: Nat,+i: Nat,+col: G.Matrix,tail: G.Matrix) -> G.Matrix:
  match n:
    case 0n: tail
    case 1n+j: coefficients(col,i) <> expand(j,1n+i,col,tail)

def column(m: Nat,v: View,col: G.Matrix,tail: G.Matrix) -> G.Matrix:
  match v:
    case Coefficients{}: expand(m,0n,col,tail)
    case RootAt{t,_}: values(col,t) <> tail

def project(+m: Nat,+v: View,cs: Family) -> G.Matrix:
  match cs:
    case Nil{}: []
    case col <> cols: column(m,v,col,project(m,v,cols))

def run(f: P.Row,r: Nat,v: View,d: Nat,cs: Family) -> G.Matrix:
  E.run(r,d,project(P.degree(f),v,cs))

def Solution(+f: P.Row,+r: Nat,+v: View,+d: Nat,+cs: Family,u: G.Matrix,k: Nat) -> Type:
  ({accepts(f,r,v,d,cs) == True{} : Bool} &
   V.Solution(r,d,project(P.degree(f),v,cs),u,k))

def test(+f: P.Row,+r: Nat,+v: View,+d: Nat,+cs: Family,u: G.Matrix,k: Nat) -> Bool:
  accepts(f,r,v,d,cs) && V.test(r,d,project(P.degree(f),v,cs),u,k)

def certify(+f: P.Row,+r: Nat,+v: View,+d: Nat,+cs: Family,+u: G.Matrix,+k: Nat,
            h: {test(f,r,v,d,cs,u,k) == True{} : Bool}) -> Solution(f,r,v,d,cs,u,k):
  +ys = project(P.degree(f),v,cs)
  U.both(accepts(f,r,v,d,cs),V.test(r,d,ys,u,k),h,Solution(f,r,v,d,cs,u,k),
    good => verified => (good,V.certify(r,d,ys,u,k,verified)))

def check(+f: P.Row,+r: Nat,+v: View,+d: Nat,+cs: Family,k: Nat) -> Bool:
  test(f,r,v,d,cs,run(f,r,v,d,cs),k)

def found(+f: P.Row,+r: Nat,+v: View,+d: Nat,+cs: Family,+k: Nat,
          h: {check(f,r,v,d,cs,k) == True{} : Bool}) -> Solution(f,r,v,d,cs,run(f,r,v,d,cs),k):
  certify(f,r,v,d,cs,run(f,r,v,d,cs),k,h)

# An integral field determinant can have positive order. Divide out
# the reported power before testing for a unit in the entire order.
def divide(+p: Q.Q,a: P.Row) -> P.Row:
  match a:
    case Nil{}: []
    case x <> xs: R.normal(Q.mul(p,x)) <> divide(p,xs)

def unit(f: P.Row,+r: Nat,+xs: P.Row) -> Bool:
  H.integral(xs,r) && H.unit(P.norm(f,xs),r)

def exact(+r: Nat,+j: Nat,+x: Q.Q) -> Bool:
  Bool.not(Q.zero_test(x)) && Nat.is_eq(O.up(x,r),Nat.add(j,O.down(x,r)))

def reading(f: P.Row,+r: Nat,v: View,+a: P.Row,+j: Nat) -> Bool:
  match v:
    case Coefficients{}: unit(f,r,divide(Q.pow(j,Q.unit(1n+r)),a))
    case RootAt{+t,+n}: safe(r,n,1n+j,a) && exact(r,j,H.eval(a,t))

def order(+f: P.Row,+r: Nat,+v: View,+a: P.Row,j: Nat) -> Bool:
  Nat.is_le(1n,P.degree(f)) && Nat.is_eq(P.degree(a),P.degree(f)) &&
    domain(f,r,v) && reading(f,r,v,a,j)
