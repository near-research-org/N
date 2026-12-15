import Base
import ../adder/binary.bend as B
import ../adder/monotone.bend as M
import ../adder/proof.bend as P
import ../math/local.bend as O
import ../math/profile.bend as F
import ../math/rational.bend as Q
import ../math/products.bend as A
import ../math/positive.bend as N
import ../math/product_log.bend as L
import ../math/log_formula.bend as D
import ./places.bend as Z
import ./height.bend as V
import ./embeddings.bend as E

def sites(+i: Nat,xs: F.Sites) -> F.Sites: L.primes(i,1n+i,xs)

# Reweighting a prime cannot change the underlying integer.
def value(+i: Nat,+xs: F.Sites,+ns: F.Powers) ->
  {F.value(sites(i,xs),ns) == F.value(xs,ns) : Nat}:
  match xs ns:
    case Nil{} _: {==}
    case F.At{_,_} <> _ Nil{}: {==}
    case F.At{+r,+w} <> +tail +n <> +rest:
      %value(i,tail,rest) :
        {F.value(sites(i,F.At{r,w} <> tail),n <> rest) == Nat.mul(N.repeat(2n+r,n),_) : Nat}
      {==}

def multiple(+k: Nat,+xs: F.Sites,+ns: F.Powers) ->
  {E.weight(k,xs,ns) == Nat.mul(k,F.weight(xs,ns)) : Nat}:
  match xs ns:
    case Nil{} _: Equal.sym(Nat,Nat.mul(k,0n),0n,A.zero(k))
    case F.At{_,_} <> _ Nil{}: Equal.sym(Nat,Nat.mul(k,0n),0n,A.zero(k))
    case F.At{+r,+w} <> +tail +n <> +rest:
      +x = Nat.mul(w,n)
      +y = F.weight(tail,rest)
      +z = E.weight(k,F.At{r,w} <> tail,n <> rest)
      %Equal.sym(Nat,Nat.mul(k,Nat.add(x,y)),Nat.add(Nat.mul(k,x),Nat.mul(k,y)),P.add_right(k,x,y)) :
        {z == _ : Nat}
      %multiple(k,tail,rest) : {z == Nat.add(Nat.mul(k,x),_) : Nat}
      {==}

def Prepared(+i: Nat,+xs: F.Sites,+x: B.Bits,+ns: F.Powers) -> Type:
  (F.Complete(sites(i,xs),x,ns) & L.Gap(L.total(i,xs,ns),D.direct(i,x),L.width(i,ns)))

def prepare(+i: Nat,+xs: F.Sites,+x: B.Bits,+ns: F.Powers,h: F.Complete(sites(i,xs),x,ns)) ->
  Prepared(i,xs,x,ns):
  (pos,pair) = h
  (eq,units) = pair
  +v = B.value(x)
  +w = F.value(sites(i,xs),ns)
  M.twice(Nat.is_le(1n,v),pos,Prepared(i,xs,x,ns),a => b =>
    P.duplicate(v,w,eq,Prepared(i,xs,x,ns),c => d =>
      ((a,(c,units)),D.from_product(i,xs,x,ns,b,
        %value(i,xs,ns) : {_ == v : Nat}
        Equal.sym(Nat,v,w,d)))))

# a <= x and y <= b+d imply a-b <= x-y+d. Only the denominator
# of the auxiliary norm contributes to the one-sided rounding margin.
def cover(+k: Nat,+a: Nat,+b: Nat,+x: Nat,+y: Nat,+d: Nat,lo: M.Le(a,x),hi: M.Le(y,Nat.add(b,d))) ->
  M.Le(Nat.add(Nat.mul(k,a),Nat.mul(k,y)),Nat.add(Nat.mul(k,b),Nat.mul(k,Nat.add(x,d)))):
  %P.add_right(k,a,y) : M.Le(_,Nat.add(Nat.mul(k,b),Nat.mul(k,Nat.add(x,d))))
  %P.add_right(k,b,Nat.add(x,d)) : M.Le(Nat.mul(k,Nat.add(a,y)),_)
  A.left(k,Nat.add(a,y),Nat.add(b,Nat.add(x,d)),
    %P.swap(x,b,d) : M.Le(Nat.add(a,y),_)
    M.sum(a,x,y,Nat.add(b,d),lo,hi))

def affordable(+i: Nat,+q: Q.Q,+k: Nat,ds: F.Powers,+es: V.Fees,l: Nat,r: Nat) -> Bool:
  Nat.is_le(Nat.add(Nat.mul(k,Nat.add(D.direct(i,O.numerator(q)),L.width(i,ds))),Nat.add(E.fees(True{},es),l)),
       Nat.add(Nat.mul(k,D.direct(i,O.denominator(q))),Nat.add(E.fees(False{},es),r)))

def Budget(i: Nat,q: Q.Q,k: Nat,ds: F.Powers,es: V.Fees,l: Nat,r: Nat) -> Type:
  {affordable(i,q,k,ds,es,l,r) == True{} : Bool}

def use_price(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
              +i: Nat,+xs: F.Sites,+rows: V.Rows,+l: Nat,+r: Nat,
              +q: Q.Q,+k: Nat,+ns: F.Powers,+ds: F.Powers,+es: V.Fees,
              u: Prepared(i,xs,O.numerator(q),ns),v: Prepared(i,xs,O.denominator(q),ds),
              local: V.Local(~a,~b,sites(i,xs),rows,es,q,k),
              an: E.Aligned(sites(i,xs),ns,es),ad: E.Aligned(sites(i,xs),ds,es),
              budget: Budget(i,q,k,ds,es,l,r)) ->
  V.Height(~a,~b,sites(i,xs),rows,l,r):
  (num,top) = u
  (lo,_) = top
  (den,bottom) = v
  (_,hi) = bottom
  +s = sites(i,xs)
  +x = D.direct(i,O.numerator(q))
  +y = D.direct(i,O.denominator(q))
  +d = L.width(i,ds)
  +p = F.weight(s,ns)
  +m = F.weight(s,ds)
  +c = Nat.add(E.fees(True{},es),l)
  +e = Nat.add(E.fees(False{},es),r)
  (q,k,ns,ds,es,(num,(den,(local,E.settle(s,k,ns,ds,es,l,r,an,ad,
    %Equal.sym(Nat,E.weight(k,s,ns),Nat.mul(k,p),multiple(k,s,ns)) :
      M.Le(Nat.add(_,c),Nat.add(E.weight(k,s,ds),e))
    %Equal.sym(Nat,E.weight(k,s,ds),Nat.mul(k,m),multiple(k,s,ds)) :
      M.Le(Nat.add(Nat.mul(k,p),c),Nat.add(_,e))
    V.cancel(Nat.mul(k,p),Nat.mul(k,m),Nat.mul(k,y),Nat.mul(k,Nat.add(x,d)),c,e,
      cover(k,p,m,x,y,d,lo,hi),budget))))))

def height(~a: @+x:Z.Place -> Nat,~b: @+x:Z.Place -> Nat,
           +i: Nat,+xs: F.Sites,+rows: V.Rows,+l: Nat,+r: Nat,
           +q: Q.Q,+k: Nat,+ns: F.Powers,+ds: F.Powers,+es: V.Fees,
           num: F.Complete(sites(i,xs),O.numerator(q),ns),
           den: F.Complete(sites(i,xs),O.denominator(q),ds),
           local: V.Local(~a,~b,sites(i,xs),rows,es,q,k),
           an: E.Aligned(sites(i,xs),ns,es),ad: E.Aligned(sites(i,xs),ds,es),
           budget: Budget(i,q,k,ds,es,l,r)) ->
  V.Height(~a,~b,sites(i,xs),rows,l,r):
  use_price(~a,~b,i,xs,rows,l,r,q,k,ns,ds,es,
    prepare(i,xs,O.numerator(q),ns,num),prepare(i,xs,O.denominator(q),ds,den),
    local,an,ad,budget)
