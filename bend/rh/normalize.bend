import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/products.bend as A
import ../math/profile.bend as F
import ../math/rational.bend as Q
import ../math/local.bend as O
import ../math/log_formula.bend as D
import ../math/tails.bend as T
import ../math/product_log.bend as L
import ../math/copowers.bend as C
import ../math/signed_floor.bend as S
import ../math/scale_product.bend as G
import ./height.bend as V

# One rational normalization for the short rows and their index.
# At modulus 2+r, a and b are the numerators of the allowed loss
# and gain, both in units 1/(1+t). No log weight enters the floor.
type Term is Data:
  At{r: Nat,a: Nat,b: Nat}

def Plan() -> Data: List<&2,Term>
def bases(xs: Plan) -> F.Sites:
  match xs:
    case Nil{}: []
    case At{r,_,_} <> tail: F.At{r,0n} <> bases(tail)

def exponent(positive: Bool,a: Nat,b: Nat,t: Nat) -> Nat:
  match positive:
    case True{}: S.up(a,b,t)
    case False{}: S.down(a,b,t)

def factors(+positive: Bool,+t: Nat,xs: Plan) -> F.Powers:
  match xs:
    case Nil{}: []
    case At{_,a,b} <> tail: exponent(positive,a,b,t) <> factors(positive,t,tail)

def up(t: Nat,xs: Plan) -> F.Powers: factors(True{},t,xs)
def down(t: Nat,xs: Plan) -> F.Powers: factors(False{},t,xs)
def scale(+t: Nat,+xs: Plan) -> Q.Q: G.scale(bases(xs),up(t,xs),down(t,xs))

def aligned(+pos: Bool,+t: Nat,+xs: Plan) -> C.Aligned(bases(xs),factors(pos,t,xs)):
  match xs:
    case Nil{}: {==}
    case At{_,_,_} <> +tail: aligned(pos,t,tail)

def complete(+t: Nat,+xs: Plan,h: C.Pairwise(bases(xs))) ->
  G.Complete(bases(xs),scale(t,xs),up(t,xs),down(t,xs)):
  G.complete(bases(xs),up(t,xs),down(t,xs),h,aligned(True{},t,xs),aligned(False{},t,xs))

def exact(+t: Nat,+xs: Plan,h: C.Pairwise(bases(xs))) ->
  G.Orders(bases(xs),scale(t,xs),up(t,xs),down(t,xs)):
  G.orders(bases(xs),scale(t,xs),up(t,xs),down(t,xs),complete(t,xs,h))

def log(+t: Nat,+xs: Plan,+k: Nat,h: C.Pairwise(bases(xs))) ->
  D.Formula(bases(xs),O.numerator(scale(t,xs)),O.denominator(scale(t,xs)),k):
  G.logarithm(bases(xs),scale(t,xs),up(t,xs),down(t,xs),k,complete(t,xs,h))

def sites(+i: Nat,xs: Plan) -> F.Sites: L.primes(i,1n+i,bases(xs))

def amount(loss: Bool,a: Nat,b: Nat) -> Nat:
  match loss:
    case True{}: a
    case False{}: b

def amounts(+loss: Bool,xs: Plan) -> F.Powers:
  match xs:
    case Nil{}: []
    case At{_,a,b} <> tail: amount(loss,a,b) <> amounts(loss,tail)

def loss(i: Nat,+xs: Plan) -> Nat: F.weight(sites(i,xs),amounts(True{},xs))
def gain(i: Nat,+xs: Plan) -> Nat: F.weight(sites(i,xs),amounts(False{},xs))

def plus(i: Nat,+xs: Plan,q: Q.Q) -> Nat: D.local(i,bases(xs),O.numerator(q))
def minus(i: Nat,+xs: Plan,q: Q.Q) -> Nat: D.local(i,bases(xs),O.denominator(q))

# A fixed scale q works at every precision i. Reading q here means
# dividing its actual numerator and denominator at every modulus.
def Floor(+i: Nat,+xs: Plan,+d: Nat,+q: Q.Q) -> Type:
  M.Le(Nat.add(Nat.mul(d,plus(i,xs,q)),gain(i,xs)),
       Nat.add(Nat.mul(d,minus(i,xs,q)),loss(i,xs)))

def weighted(+w: Nat,+t: Nat,+a: Nat,+b: Nat,+u: Nat,+v: Nat,h: S.Floor(a,b,t,u,v)) ->
  M.Le(Nat.add(Nat.mul(1n+t,Nat.mul(w,u)),Nat.mul(w,b)),
       Nat.add(Nat.mul(1n+t,Nat.mul(w,v)),Nat.mul(w,a))):
  (lower,_) = h
  +d = Nat.add(1n,t)
  +x = Nat.mul(d,u)
  +y = Nat.mul(d,v)
  %A.swap(w,d,u) : M.Le(Nat.add(_,Nat.mul(w,b)),Nat.add(Nat.mul(d,Nat.mul(w,v)),Nat.mul(w,a)))
  %A.swap(w,d,v) : M.Le(Nat.add(Nat.mul(w,x),Nat.mul(w,b)),Nat.add(_,Nat.mul(w,a)))
  %P.add_right(w,x,b) : M.Le(_,Nat.add(Nat.mul(w,y),Nat.mul(w,a)))
  %P.add_right(w,y,a) : M.Le(Nat.mul(w,Nat.add(x,b)),_)
  A.left(w,Nat.add(x,b),Nat.add(y,a),lower)

def pool(+d: Nat,+u: Nat,+v: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+p: Nat,+q: Nat,
         first: M.Le(Nat.add(Nat.mul(d,u),b),Nat.add(Nat.mul(d,v),a)),
         later: M.Le(Nat.add(Nat.mul(d,x),q),Nat.add(Nat.mul(d,y),p))) ->
  M.Le(Nat.add(Nat.mul(d,Nat.add(u,x)),Nat.add(b,q)),Nat.add(Nat.mul(d,Nat.add(v,y)),Nat.add(a,p))):
  %Equal.sym(Nat,Nat.mul(d,Nat.add(u,x)),Nat.add(Nat.mul(d,u),Nat.mul(d,x)),P.add_right(d,u,x)) :
    M.Le(Nat.add(_,Nat.add(b,q)),Nat.add(Nat.mul(d,Nat.add(v,y)),Nat.add(a,p)))
  %Equal.sym(Nat,Nat.mul(d,Nat.add(v,y)),Nat.add(Nat.mul(d,v),Nat.mul(d,y)),P.add_right(d,v,y)) :
    M.Le(Nat.add(Nat.add(Nat.mul(d,u),Nat.mul(d,x)),Nat.add(b,q)),Nat.add(_,Nat.add(a,p)))
  V.pool(Nat.mul(d,u),Nat.mul(d,v),b,a,Nat.mul(d,x),Nat.mul(d,y),q,p,first,later)

def sum(+i: Nat,+t: Nat,+xs: Plan) ->
  M.Le(Nat.add(Nat.mul(1n+t,F.weight(sites(i,xs),up(t,xs))),gain(i,xs)),
       Nat.add(Nat.mul(1n+t,F.weight(sites(i,xs),down(t,xs))),loss(i,xs))):
  match xs:
    case Nil{}: M.same(Nat.add(Nat.mul(1n+t,0n),0n))
    case At{+r,+a,+b} <> +tail:
      +w = L.reading(i,2n+r)
      +u = S.up(a,b,t)
      +v = S.down(a,b,t)
      +s = sites(i,tail)
      pool(1n+t,Nat.mul(w,u),Nat.mul(w,v),Nat.mul(w,a),Nat.mul(w,b),
        F.weight(s,up(t,tail)),F.weight(s,down(t,tail)),loss(i,tail),gain(i,tail),
        weighted(w,t,a,b,u,v,S.exact(a,b,t)),sum(i,t,tail))

def observed(+i: Nat,+t: Nat,+xs: Plan,+q: Q.Q,h: G.Orders(bases(xs),q,up(t,xs),down(t,xs))) ->
  Floor(i,xs,1n+t,q):
  (a,b) = h
  +s = sites(i,xs)
  +d = Nat.add(1n,t)
  %Equal.sym(F.Powers,F.read(bases(xs),O.numerator(q)),up(t,xs),a) :
    M.Le(Nat.add(Nat.mul(d,F.weight(s,_)),gain(i,xs)),Nat.add(Nat.mul(d,minus(i,xs,q)),loss(i,xs)))
  %Equal.sym(F.Powers,F.read(bases(xs),O.denominator(q)),down(t,xs),b) :
    M.Le(Nat.add(Nat.mul(d,F.weight(s,up(t,xs))),gain(i,xs)),Nat.add(Nat.mul(d,F.weight(s,_)),loss(i,xs)))
  sum(i,t,xs)

def floor(+i: Nat,+t: Nat,+xs: Plan,h: C.Pairwise(bases(xs))) -> Floor(i,xs,1n+t,scale(t,xs)):
  observed(i,t,xs,scale(t,xs),exact(t,xs,h))

def expand(+k: Nat,+d: Nat,+a: Nat,+b: Nat) ->
  {Nat.mul(d,Nat.mul(k,Nat.add(a,b))) ==
   Nat.add(Nat.mul(k,Nat.mul(d,a)),Nat.mul(k,Nat.mul(d,b))) : Nat}:
  +x = Nat.mul(d,a)
  +y = Nat.mul(d,b)
  %P.add_right(k,x,y) : {Nat.mul(d,Nat.mul(k,Nat.add(a,b))) == _ : Nat}
  %P.add_right(d,a,b) : {Nat.mul(d,Nat.mul(k,Nat.add(a,b))) == Nat.mul(k,_) : Nat}
  A.swap(d,k,Nat.add(a,b))

def combine(+k: Nat,+d: Nat,+r: Nat,+x: Nat,+y: Nat,+u: Nat,+v: Nat,
            h: L.Upper(k,r,Nat.add(x,v),Nat.add(y,u))) ->
  M.Le(Nat.add(Nat.mul(1n+k,Nat.mul(d,v)),Nat.mul(1n+k,Nat.mul(d,x))),
       Nat.add(Nat.mul(1n+k,Nat.mul(d,u)),Nat.add(Nat.mul(d,r),Nat.mul(1n+k,Nat.mul(d,y))))):
  +m = Nat.add(1n,k)
  +a = Nat.mul(m,Nat.mul(d,x))
  +b = Nat.mul(m,Nat.mul(d,y))
  +c = Nat.mul(m,Nat.mul(d,u))
  +e = Nat.mul(m,Nat.mul(d,v))
  +s = Nat.mul(d,r)
  +p = Nat.mul(m,Nat.add(x,v))
  +q = Nat.mul(m,Nat.add(y,u))
  %P.comm(a,e) : M.Le(_,Nat.add(c,Nat.add(s,b)))
  %P.swap(s,c,b) : M.Le(Nat.add(a,e),_)
  %P.comm(b,c) : M.Le(Nat.add(a,e),Nat.add(s,_))
  %expand(m,d,x,v) : M.Le(_,Nat.add(s,Nat.add(b,c)))
  %expand(m,d,y,u) : M.Le(Nat.mul(d,p),Nat.add(s,_))
  %P.add_right(d,r,q) : M.Le(Nat.mul(d,p),_)
  A.left(d,p,Nat.add(r,q),h)

# Upper bound on the direct logarithm of q, up to 1/(k+1).
# Here r is the log denominator and d the common local denominator.
def transfer(+k: Nat,+d: Nat,+r: Nat,+x: Nat,+y: Nat,+u: Nat,+v: Nat,+a: Nat,+b: Nat,
             local: M.Le(Nat.add(Nat.mul(d,u),b),Nat.add(Nat.mul(d,v),a)),
             gap: L.Upper(k,r,Nat.add(x,v),Nat.add(y,u))) ->
  L.Upper(k,Nat.mul(d,r),Nat.add(Nat.mul(d,x),b),Nat.add(Nat.mul(d,y),a)):
  +m = Nat.add(1n,k)
  +p = Nat.mul(d,x)
  +q = Nat.mul(d,y)
  +s = Nat.mul(d,u)
  +t = Nat.mul(d,v)
  +l = Nat.mul(m,b)
  +g = Nat.mul(m,a)
  +z = Nat.mul(d,r)
  %P.comm(b,p) : L.Upper(k,z,_,Nat.add(q,a))
  %P.comm(a,q) : L.Upper(k,z,Nat.add(b,p),_)
  %Equal.sym(Nat,Nat.mul(m,Nat.add(b,p)),Nat.add(l,Nat.mul(m,p)),P.add_right(m,b,p)) :
    M.Le(_,Nat.add(z,Nat.mul(m,Nat.add(a,q))))
  %Equal.sym(Nat,Nat.mul(m,Nat.add(a,q)),Nat.add(g,Nat.mul(m,q)),P.add_right(m,a,q)) :
    M.Le(Nat.add(l,Nat.mul(m,p)),Nat.add(z,_))
  %P.swap(g,z,Nat.mul(m,q)) : M.Le(Nat.add(l,Nat.mul(m,p)),_)
  V.cancel(l,g,Nat.mul(m,s),Nat.mul(m,t),Nat.mul(m,p),Nat.add(z,Nat.mul(m,q)),
    %P.comm(Nat.mul(m,s),l) : M.Le(_,Nat.add(g,Nat.mul(m,t)))
    %P.comm(Nat.mul(m,t),g) : M.Le(Nat.add(Nat.mul(m,s),l),_)
    %P.add_right(m,s,b) : M.Le(_,Nat.add(Nat.mul(m,t),g))
    %P.add_right(m,t,a) : M.Le(Nat.mul(m,Nat.add(s,b)),_)
    A.left(m,Nat.add(s,b),Nat.add(t,a),local),
    combine(k,d,r,x,y,u,v,gap))

def Direct(+i: Nat,+t: Nat,+xs: Plan,+q: Q.Q,k: Nat) -> Type:
  L.Upper(k,Nat.mul(1n+t,L.denominator(i)),
    Nat.add(Nat.mul(1n+t,D.direct(i,O.numerator(q))),gain(i,xs)),
    Nat.add(Nat.mul(1n+t,D.direct(i,O.denominator(q))),loss(i,xs)))

def direct(+i: Nat,+t: Nat,+xs: Plan,+k: Nat,h: C.Pairwise(bases(xs)),
           g: D.test(k,i,bases(xs),O.numerator(scale(t,xs)),O.denominator(scale(t,xs)))) ->
  Direct(i,t,xs,scale(t,xs),k):
  (upper,_) = g
  +q = scale(t,xs)
  transfer(k,1n+t,L.denominator(i),D.direct(i,O.numerator(q)),D.direct(i,O.denominator(q)),
           plus(i,xs,q),minus(i,xs,q),loss(i,xs),gain(i,xs),floor(i,t,xs,h),upper)

def Limit(+t: Nat,+xs: Plan,k: Nat) -> Type:
  T.Tail(i => Direct(i,t,xs,scale(t,xs),k))

def lift(+t: Nat,+xs: Plan,+k: Nat,h: C.Pairwise(bases(xs)),
         g: D.Formula(bases(xs),O.numerator(scale(t,xs)),O.denominator(scale(t,xs)),k)) ->
  Limit(t,xs,k):
  +q = scale(t,xs)
  T.map(i => D.test(k,i,bases(xs),O.numerator(q),O.denominator(q)),
        i => Direct(i,t,xs,q,k),g,i => a => direct(i,t,xs,k,h,a))

def eventually(+t: Nat,+xs: Plan,+k: Nat,h: C.Pairwise(bases(xs))) -> Limit(t,xs,k):
  C.twice(Limit(t,xs,k),bases(xs),h,a => b => lift(t,xs,k,a,log(t,xs,k,b)))

# The index argument also needs the other end of the interval.
# If beta is minus the order of q, then F-A <= beta < F-A+1.
def Windows(+t: Nat,xs: Plan,us: F.Powers,vs: F.Powers) -> Type:
  match xs us vs:
    case Nil{} Nil{} Nil{}: {0n == 0n : Nat}
    case At{_,a,b} <> tail u <> up1 v <> down1:
      (S.Floor(a,b,t,u,v) & Windows(t,tail,up1,down1))
    case _ _ _: {False{} == True{} : Bool}

def Bounds(+t: Nat,+xs: Plan,+q: Q.Q) -> Type:
  Windows(t,xs,F.read(bases(xs),O.numerator(q)),F.read(bases(xs),O.denominator(q)))

def windows(+t: Nat,+xs: Plan) -> Windows(t,xs,up(t,xs),down(t,xs)):
  match xs:
    case Nil{}: {==}
    case At{_,+a,+b} <> +tail: (S.exact(a,b,t),windows(t,tail))

def bounds(+t: Nat,+xs: Plan,+q: Q.Q,h: G.Orders(bases(xs),q,up(t,xs),down(t,xs))) ->
  Bounds(t,xs,q):
  (a,b) = h
  +u = F.read(bases(xs),O.numerator(q))
  +v = F.read(bases(xs),O.denominator(q))
  %Equal.sym(F.Powers,u,up(t,xs),a) : Windows(t,xs,_,v)
  %Equal.sym(F.Powers,v,down(t,xs),b) : Windows(t,xs,up(t,xs),_)
  windows(t,xs)

def measured(+t: Nat,+xs: Plan,h: C.Pairwise(bases(xs))) -> Bounds(t,xs,scale(t,xs)):
  bounds(t,xs,scale(t,xs),exact(t,xs,h))
