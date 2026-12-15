import Base
import ../adder/monotone.bend as M
import ../math/local.bend as L
import ../math/rational.bend as Q
import ./determinant.bend as D
import ./eliminate.bend as E
import ./integral.bend as I
import ./inverses.bend as U
import ./mixed.bend as G

# Check all dimensions before relying on a dot product. A missing
# coordinate must never be silently accepted as a zero.
def count(xs: G.Matrix) -> Nat: List.length(&2,G.Row,xs)
def width(xs: G.Row) -> Nat: List.length(&2,Q.Q,xs)
def shape(xs: G.Matrix,n: Nat,+d: Nat) -> Bool:
  match xs n:
    case Nil{} 0n: True{}
    case row <> tail 1n+k: Nat.is_eq(width(row),d) && shape(tail,k,d)
    case _ _: False{}

def equal(+a: Nat,+b: Nat,h: {Nat.is_eq(a,b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n: {==}
    case 0n 1n+j: M.impossible({0n == 1n+j : Nat},h)
    case 1n+i 0n: M.impossible({1n+i == 0n : Nat},h)
    case 1n+i 1n+j: Equal.cong(Nat,Nat,k => 1n+k,i,j,equal(i,j,h))

def dimensions(+xs: G.Matrix,+n: Nat,+d: Nat,h: {shape(xs,n,d) == True{} : Bool}) -> I.Shape(xs,n,d):
  match xs n:
    case Nil{} 0n: {==}
    case Nil{} 1n+j: M.impossible(I.Shape([],1n+j,d),h)
    case +a <> +rest 0n: M.impossible(I.Shape(a <> rest,0n,d),h)
    case +a <> +rest 1n+j:
      U.both(Nat.is_eq(width(a),d),shape(rest,j,d),h,I.Shape(a <> rest,1n+j,d),
        x => y => (equal(width(a),d,x),dimensions(rest,j,d,y)))

def valid(+xs: G.Matrix,r: Nat,n: Nat,d: Nat) -> Bool:
  shape(xs,n,d) && U.check(xs,r)

def Integral(+xs: G.Matrix,r: Nat,n: Nat,d: Nat) -> Type:
  (I.Shape(xs,n,d) & I.Matrix(xs,2n+r))

def entries(+xs: G.Matrix,+r: Nat,+n: Nat,+d: Nat,h: {valid(xs,r,n,d) == True{} : Bool}) ->
  Integral(xs,r,n,d):
  U.both(shape(xs,n,d),U.check(xs,r),h,Integral(xs,r,n,d),
    a => b => (dimensions(xs,n,d,a),U.certify(xs,r,b)))

def det(d: Nat,xs: G.Matrix) -> Q.Q: D.run(xs,D.det(d))
def exponent(r: Nat,q: Q.Q) -> Nat: L.order(L.numerator(q),r)
def admit(r: Nat,k: Nat,q: Q.Q,zero: Bool) -> Bool:
  match zero:
    case True{}: False{}
    case False{}: Nat.is_le(exponent(r,q),k)

def Price(r: Nat,k: Nat,+q: Q.Q) -> Type:
  ({Q.zero_test(q) == False{} : Bool} & M.Le(exponent(r,q),k))

def price(+r: Nat,+k: Nat,+q: Q.Q,+zero: Bool,h: {Q.zero_test(q) == zero : Bool},
          paid: {admit(r,k,q,zero) == True{} : Bool}) -> Price(r,k,q):
  match zero:
    case True{}: M.impossible(Price(r,k,q),paid)
    case False{}: (h,paid)

# For n coordinates of d vectors a solution is a d by d local
# matrix with nonzero determinant and d by n integral output.
def test(+r: Nat,+d: Nat,+cs: G.Matrix,+u: G.Matrix,k: Nat) -> Bool:
  +n = count(cs)
  +q = det(d,u)
  shape(cs,n,d) && (valid(u,r,d,d) &&
    (valid(G.pairs(u,cs),r,d,n) && admit(r,k,q,Q.zero_test(q))))

def Solution(+r: Nat,+d: Nat,+cs: G.Matrix,+u: G.Matrix,k: Nat) -> Type:
  (I.Shape(cs,count(cs),d) & (Integral(u,r,d,d) &
    (Integral(G.pairs(u,cs),r,d,count(cs)) & Price(r,k,det(d,u)))))

def certify(+r: Nat,+d: Nat,+cs: G.Matrix,+u: G.Matrix,+k: Nat,
            h: {test(r,d,cs,u,k) == True{} : Bool}) -> Solution(r,d,cs,u,k):
  +n = count(cs)
  +q = det(d,u)
  +y = G.pairs(u,cs)
  +b = valid(u,r,d,d)
  +c = valid(y,r,d,n)
  +f = admit(r,k,q,Q.zero_test(q))
  U.both(shape(cs,n,d),b && (c && f),h,Solution(r,d,cs,u,k),a => rest =>
    U.both(b,c && f,rest,Solution(r,d,cs,u,k),x => later =>
      U.both(c,f,later,Solution(r,d,cs,u,k),z => e =>
        (dimensions(cs,n,d,a),(entries(u,r,d,d,x),
          (entries(y,r,d,n,z),price(r,k,q,Q.zero_test(q),{==},e)))))))

def check(+r: Nat,+d: Nat,+cs: G.Matrix,k: Nat) -> Bool:
  test(r,d,cs,E.run(r,d,cs),k)

def found(+r: Nat,+d: Nat,+cs: G.Matrix,+k: Nat,h: {check(r,d,cs,k) == True{} : Bool}) ->
  Solution(r,d,cs,E.run(r,d,cs),k):
  certify(r,d,cs,E.run(r,d,cs),k,h)

def regular(+r: Nat,+d: Nat,+cs: G.Matrix,+u: G.Matrix,+k: Nat,h: Solution(r,d,cs,u,k)) ->
  {L.order(L.denominator(det(d,u)),r) == 0n : Nat}:
  (_,rest) = h
  (coeff,_) = rest
  (_,local) = coeff
  I.regular(u,r,D.det(d),local)

def relax(+r: Nat,+d: Nat,+cs: G.Matrix,+u: G.Matrix,+k: Nat,+b: Nat,
          data: Solution(r,d,cs,u,k),h: M.Le(k,b)) -> Solution(r,d,cs,u,b):
  (shape,rest) = data
  (matrix,both) = rest
  (output,price) = both
  (nz,le) = price
  (shape,(matrix,(output,(nz,M.trans(exponent(r,det(d,u)),k,b,le,h)))))
